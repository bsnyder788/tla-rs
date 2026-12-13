//! Port of `tla2tex.TLA` (the `tla2tex.TLA` main class).

use crate::debug::{self, println, report_error};
use crate::error::{throw, Thrown};
use crate::find_alignments::find_alignments;
use crate::format_comments;
use crate::jstr::{jchar, jindex_of, jlast_index_of, jlen, jsub, jsub_from, parse_int_opt};
use crate::latex_output::Ctx;
use crate::misc::{float_to_string, string_to_float};
use crate::params::{self, Params};
use crate::token::{find_pf_step_tokens, process_comments};
use crate::tokenize_spec::{self, CharReader};
use crate::write_tla;

const LAST_MODIFIED: &str = "last modified on Wed  12 Apr 2013 at 16:06:38 PST by lamport";

pub fn version() -> String {
    format!("tla2tex.TLA Version 1.0 created {}", &LAST_MODIFIED[21..33])
}

/// `java tla2tex.TLA args...`: returns the process exit status.
pub fn main_with_args(args: &[String]) -> i32 {
    let _g = crate::error::silence_panics();
    match crate::error::catch(|| run_translation(args)) {
        Ok(()) => 0,
        Err(t) => crate::error::report_uncaught(&t),
    }
}

struct Timer {
    debug: bool,
    start: i64,
}

impl Timer {
    fn starting(&mut self, name: &str) {
        if self.debug {
            self.start = debug::now();
            println(&format!("Starting {}", name));
        }
    }
    fn finished(&self, name: &str) {
        if self.debug {
            debug::print_elapsed_time(self.start, &format!("{} finished in", name));
        }
    }
}

/// `TLA.runTranslation`.
pub fn run_translation(args: &[String]) {
    let start_time = debug::now();
    let class_init = debug::now();
    println(&version());
    let p = get_arguments(args);
    let mut ctx = Ctx::new(p);
    let mut t = Timer {
        debug: ctx.p.debug,
        start: class_init,
    };

    t.starting("BuiltInSymbols.Initialize");
    t.finished("BuiltInSymbols.Initialize");

    let mut reader = CharReader::from_file(&ctx.p.tla_input_file);
    t.starting("TokenizeSpec.Tokenize");
    let mut spec = ctx.ts.tokenize(&mut reader, tokenize_spec::MODULE);
    find_pf_step_tokens(&mut spec);
    t.finished("TokenizeSpec.Tokenize");

    t.starting("TokenizeSpec.FixPlusCal");
    ctx.ts.fix_pluscal(&mut spec, false, &ctx.p);
    t.finished("TokenizeSpec.FixPlusCal");

    t.starting("CommentToken.ProcessComments");
    process_comments(&mut spec);
    t.finished("CommentToken.ProcessComments");

    t.starting("FormatComments.Initialize");
    format_comments::initialize();
    t.finished("FormatComments.Initialize");

    t.starting("FindAlignments.FindAlignments");
    find_alignments(&mut spec, &ctx.ts);
    t.finished("FindAlignments.FindAlignments");

    if ctx.p.tla_out {
        write_tla::write(&spec, &ctx.p.tla_out_file);
        println(&format!("Wrote -tlaOut file {}", ctx.p.tla_out_file));
    }

    t.starting("LaTeXOutput.WriteAlignmentFile");
    ctx.write_alignment_file(&spec);
    t.finished("LaTeXOutput.WriteAlignmentFile");

    t.starting("LaTeXOutput.RunLaTeX");
    let af = ctx.p.latex_alignment_file.clone();
    ctx.run_latex(&af);
    t.finished("LaTeXOutput.RunLaTeX");

    t.starting("LaTeXOutput.SetDimensions");
    ctx.set_dimensions(&mut spec);
    t.finished("LaTeXOutput.SetDimensions");

    t.starting("LaTeXOutput.WriteLaTeXFile");
    ctx.write_latex_file(&spec);
    t.finished("LaTeXOutput.WriteLaTeXFile");

    t.starting("LaTeXOutput.RunLaTeX");
    let of = ctx.p.latex_output_file.clone();
    ctx.run_latex(&of);
    t.finished("LaTeXOutput.RunLaTeX");

    let p = &ctx.p;
    println(&format!(
        "TLATeX {} output written on {}.{}{}.",
        p.latex_output_ext,
        p.latex_output_file,
        p.latex_output_ext,
        if p.meta_dir.is_empty() {
            String::new()
        } else {
            format!(", from {}", p.meta_dir)
        }
    ));

    if p.ps_output {
        t.starting("MakePSFile");
        let cmd = format!("{} {}.dvi", p.ps_command, p.latex_output_file);
        crate::exec::execute_command(&cmd, p);
        t.finished("MakePSFile");
        println(&format!(
            "TLATeX Postscript (or pdf) output written on {}.ps (or {}.pdf).",
            p.latex_output_file, p.latex_output_file
        ));
    }
    if !p.meta_dir.is_empty() {
        let src = ctx.prepend_meta_dir(&format!("{}.{}", p.latex_output_file, p.latex_output_ext));
        let inp = &p.tla_input_file;
        let dst = format!(
            "{}{}",
            jsub(inp, 0, jlen(inp).saturating_sub(3)),
            p.latex_output_ext
        );
        if let Err(msg) = nio_copy(&src, &dst) {
            report_error(&format!(
                "Trying to copy output from metadir produced the error:\n{}",
                msg
            ));
        }
    }
    debug::print_elapsed_time(start_time, "Total execution time:");
}

/// `Files.copy(source, target, REPLACE_EXISTING)` as Java's
/// `FileUtil.copyFile` calls it (JDK `UnixCopyFile.copy`); on failure the
/// result is the message of the `IOException` it throws.
fn nio_copy(source: &str, target: &str) -> Result<(), String> {
    use std::io::ErrorKind;
    let src_attrs = std::fs::metadata(source).map_err(|e| nio_message(source, None, &e))?;
    match std::fs::symlink_metadata(target) {
        Ok(t) => {
            if same_file(&src_attrs, &t) {
                return Ok(());
            }
            let r = if t.is_dir() {
                std::fs::remove_dir(target)
            } else {
                std::fs::remove_file(target)
            };
            if let Err(e) = r {
                // EEXIST/ENOTEMPTY: DirectoryNotEmptyException(target).
                if e.raw_os_error() == Some(17) || e.kind() == ErrorKind::DirectoryNotEmpty {
                    return Err(target.to_string());
                }
                return Err(nio_message(target, None, &e));
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => return Err(nio_message(target, None, &e)),
    }
    if src_attrs.is_dir() {
        return std::fs::create_dir(target).map_err(|e| nio_message(target, None, &e));
    }
    let mut from = std::fs::File::open(source).map_err(|e| nio_message(source, None, &e))?;
    let mut to = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(target)
        .map_err(|e| nio_message(target, None, &e))?;
    std::io::copy(&mut from, &mut to).map_err(|e| nio_message(source, Some(target), &e))?;
    let _ = to.set_permissions(src_attrs.permissions());
    Ok(())
}

#[cfg(unix)]
fn same_file(a: &std::fs::Metadata, b: &std::fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    a.dev() == b.dev() && a.ino() == b.ino()
}

#[cfg(not(unix))]
fn same_file(_: &std::fs::Metadata, _: &std::fs::Metadata) -> bool {
    false
}

/// The message of the `java.nio.file.FileSystemException` that JDK's
/// `UnixException.translateToIOException(file, other)` makes of `e`:
/// `file[ -> other][: reason]`, where `AccessDeniedException` (EACCES),
/// `NoSuchFileException` (ENOENT) and `FileAlreadyExistsException`
/// (EEXIST) have no reason and everything else has strerror's text.
fn nio_message(file: &str, other: Option<&str>, e: &std::io::Error) -> String {
    let t = e.to_string();
    let strerror = match t.rfind(" (os error ") {
        Some(i) => t[..i].to_string(),
        None => t,
    };
    let reason = match e.raw_os_error() {
        Some(13) | Some(2) | Some(17) => None, // EACCES, ENOENT, EEXIST
        Some(62) if cfg!(target_os = "macos") => Some(format!(
            "{} or unable to access attributes of symbolic link",
            strerror
        )),
        Some(40) if cfg!(target_os = "linux") => Some(format!(
            "{} or unable to access attributes of symbolic link",
            strerror
        )),
        _ => Some(strerror),
    };
    let mut m = file.to_string();
    if let Some(o) = other {
        m.push_str(" -> ");
        m.push_str(o);
    }
    if let Some(r) = reason {
        m.push_str(": ");
        m.push_str(&r);
    }
    m
}

/// `TLA.CommandLineError`.
pub(crate) fn command_line_error(msg: &str) -> ! {
    println(&format!("TLATeX command-line error: {}.", msg));
    println("Use -help option for more information.");
    throw(Thrown::Tla2Tex(format!(
        "TLATeX command-line error: {}.Use -help option for more information.",
        msg
    )))
}

/// `TLA.OutputMessageFile`.
pub(crate) fn output_message_file(name: &str) {
    for l in crate::jstr::java_lines(crate::resources::get(name)) {
        println(&l);
    }
}

pub(crate) fn remove_extension(f: &str) -> String {
    let i = jindex_of(f, ".");
    if i == -1 {
        f.to_string()
    } else {
        jsub(f, 0, i as usize)
    }
}

pub(crate) fn remove_path_prefix(s: &str) -> String {
    let mut r = s.to_string();
    for sep in [":", "/", "\\"] {
        if jindex_of(&r, sep) != -1 {
            r = jsub_from(&r, jlast_index_of(&r, sep) as usize + 1);
        }
    }
    r
}

pub(crate) fn has_path_prefix(s: &str) -> bool {
    s.contains(':') || s.contains('/') || s.contains('\\')
}

fn get_int_arg(s: &str, option: &str) -> i32 {
    match parse_int_opt(s) {
        Some(v) => v,
        None => command_line_error(&format!("{} option must specify an integer value", option)),
    }
}

/// `TLA.GetArguments`.
fn get_arguments(args: &[String]) -> Params {
    let mut p = Params::default();
    let mut out_option = false;
    let mut align_out_option = false;
    let mut ps_option = false;
    let mut nops_option = false;
    p.comment_shading = false;
    p.print_line_numbers = false;

    let mut next_arg: usize = 0;
    if args.is_empty() {
        command_line_error("No arguments specified");
    }
    let mut max_arg = args.len() - 1;
    if !args[max_arg].is_empty() && jchar(&args[max_arg], 0) == '-' {
        max_arg += 1;
    }
    let need = |next: usize| {
        if next >= args.len() {
            command_line_error("No input file specified");
        }
    };
    while next_arg < max_arg {
        let option = args[next_arg].as_str();
        match option {
            "-help" => {
                output_message_file(params::HELP_FILE);
                throw(Thrown::Exit(0));
            }
            "-info" => {
                output_message_file(params::INFO_FILE);
                throw(Thrown::Exit(0));
            }
            "-grayLevel" => {
                next_arg += 1;
                need(next_arg);
                let a = &args[next_arg];
                match crate::error::catch(|| string_to_float(a)) {
                    Ok(v) => p.ps_gray_level = v,
                    Err(t) if t.is_exception() => {
                        command_line_error(&format!("Bad -grayLevel value {}", a))
                    }
                    Err(t) => throw(t),
                }
                if p.ps_gray_level > 1.0 || p.ps_gray_level < 0.0 {
                    command_line_error(&format!(
                        "-grayLevel value should be between 0 and 1, not {}",
                        float_to_string(p.ps_gray_level, 3)
                    ));
                }
            }
            "-ps" => ps_option = true,
            "-nops" => nops_option = true,
            "-psCommand" => {
                next_arg += 1;
                need(next_arg);
                p.ps_command = args[next_arg].clone();
            }
            "-latexCommand" => {
                next_arg += 1;
                need(next_arg);
                p.latex_command = args[next_arg].clone();
            }
            "-out" => {
                out_option = true;
                next_arg += 1;
                need(next_arg);
                p.latex_output_file = remove_extension(&args[next_arg]);
                if has_path_prefix(&p.latex_output_file) {
                    command_line_error(
                        "-out file contains a path specifier.\nIt must be a file in the current directory.",
                    );
                }
            }
            "-tlaOut" => {
                p.tla_out = true;
                next_arg += 1;
                need(next_arg);
                p.tla_out_file = args[next_arg].clone();
                if !p.tla_out_file.contains('.') {
                    p.tla_out_file.push_str(".tla");
                }
                if has_path_prefix(&p.tla_out_file) {
                    command_line_error(
                        "-tlaOut file contains a path specifier.\nIt must be a file in the current directory.",
                    );
                }
            }
            "-alignOut" => {
                align_out_option = true;
                next_arg += 1;
                need(next_arg);
                p.latex_alignment_file = remove_extension(&args[next_arg]);
                if has_path_prefix(&p.latex_alignment_file) {
                    command_line_error(
                        "-alignOut file contains a path specifier.\nIt must be a file in the current directory.",
                    );
                }
            }
            "-debug" => p.debug = true,
            "-tlaComment" => p.tla_comment_option = true,
            "-shade" => p.comment_shading = true,
            "-noPcalShade" => p.no_pluscal_shading = true,
            "-noProlog" => p.print_prolog = false,
            "-noEpilog" => p.print_epilog = false,
            "-number" => p.print_line_numbers = true,
            "-style" => {
                next_arg += 1;
                need(next_arg);
                let a = &args[next_arg];
                p.user_style_file = remove_extension(a);
                if p.user_style_file != *a && jindex_of(a, ".sty") != jlen(a) as i32 - 4 {
                    command_line_error("-style file must have extension `.sty'");
                }
            }
            "-ptSize" => {
                next_arg += 1;
                need(next_arg);
                p.latex_pt_size = get_int_arg(&args[next_arg], option);
                if p.latex_pt_size < 10 || p.latex_pt_size > 12 {
                    command_line_error("-ptSize option must be 10, 11, or 12");
                }
            }
            "-textwidth" => {
                next_arg += 1;
                need(next_arg);
                p.latex_textwidth = get_int_arg(&args[next_arg], option);
                if p.latex_textwidth < 100 || p.latex_textwidth > 1000 {
                    command_line_error(&format!(
                        "-textwidth value of {} points is implausible",
                        p.latex_textwidth
                    ));
                }
            }
            "-textheight" => {
                next_arg += 1;
                need(next_arg);
                p.latex_textheight = get_int_arg(&args[next_arg], option);
                if p.latex_textheight < 75 || p.latex_textheight > 1500 {
                    command_line_error(&format!(
                        "-textheight value of {} points is implausible",
                        p.latex_textheight
                    ));
                }
            }
            "-hoffset" => {
                next_arg += 1;
                need(next_arg);
                p.latex_hoffset = get_int_arg(&args[next_arg], option);
                if p.latex_hoffset < -250 || p.latex_hoffset > 250 {
                    command_line_error(&format!(
                        "-hoffset value of {} points is implausible",
                        p.latex_hoffset
                    ));
                }
            }
            "-voffset" => {
                next_arg += 1;
                need(next_arg);
                p.latex_voffset = get_int_arg(&args[next_arg], option);
                if p.latex_voffset < -250 || p.latex_voffset > 250 {
                    command_line_error(&format!(
                        "-voffset value of {} points is implausible",
                        p.latex_voffset
                    ));
                }
            }
            "-metadir" => {
                next_arg += 1;
                need(next_arg);
                p.meta_dir = args[next_arg].clone();
                if !std::path::Path::new(&p.meta_dir).exists() {
                    command_line_error(&format!("Specified metdir {} does not exist.", p.meta_dir));
                }
            }
            "-latexOutputExt" => {
                next_arg += 1;
                need(next_arg);
                p.latex_output_ext = args[next_arg].clone();
            }
            _ => command_line_error(&format!("Unknown option: {}", option)),
        }
        next_arg += 1;
    }
    if next_arg > max_arg {
        command_line_error("No input file specified");
    }
    let last = &args[max_arg];
    p.tla_input_file = if !last.contains('.') {
        format!("{}.tla", last)
    } else {
        last.clone()
    };
    if p.tla_out_file == p.tla_input_file {
        command_line_error(
            "\n  -tlaOut file the same as the tla input file.\n  This would overwrite your input file, so I won't do it",
        );
    }
    if !out_option {
        p.latex_output_file = remove_extension(&remove_path_prefix(&p.tla_input_file));
    }
    if !align_out_option {
        p.latex_alignment_file = p.latex_output_file.clone();
    }
    if ps_option || (p.comment_shading && !nops_option) {
        p.ps_output = true;
    }
    p
}
