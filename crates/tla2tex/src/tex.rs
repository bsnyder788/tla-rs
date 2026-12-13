//! Port of `tla2tex.TeX` (the `tla2tex.TeX` main class), which typesets
//! the `tla`, `pcal` and `ppcal` environments of a LaTeX document.

use crate::debug::{self, println, report_error};
use crate::error::{catch, throw, Thrown};
use crate::find_alignments::find_alignments;
use crate::format_comments;
use crate::jstr::{jchar, jindex_of, jindex_of_from, jlen, jsub};
use crate::latex_output::Ctx;
use crate::misc::{string_to_float, OutputFileWriter};
use crate::params::{self, Params};
use crate::tla::{
    command_line_error, has_path_prefix, output_message_file, remove_extension, remove_path_prefix,
};
use crate::token::{find_pf_step_tokens, process_comments};
use crate::tokenize_spec::{self, CharReader};

const LAST_MODIFIED: &str = "last modified on Wed 12 Apr 2013 at 16:08:49 PST by lamport";

pub fn version() -> String {
    format!("tla2tex.TeX Version 1.0 created {}", &LAST_MODIFIED[21..33])
}

/// `java tla2tex.TeX args...`: returns the process exit status.
pub fn main_with_args(args: &[String]) -> i32 {
    let _g = crate::error::silence_panics();
    match catch(|| run(args)) {
        Ok(()) => 0,
        Err(t) => crate::error::report_uncaught(&t),
    }
}

/// `catch (Exception e) { Debug.ReportError(prefix + e.getMessage()); }`
fn rewrap<T>(r: Result<T, Thrown>, msg: impl FnOnce(&Thrown) -> String) -> T {
    match r {
        Ok(v) => v,
        Err(t) if t.is_exception() => report_error(&msg(&t)),
        Err(t) => throw(t),
    }
}

/// A `BufferedReader` over the input file's lines.
struct LineReader {
    lines: std::vec::IntoIter<String>,
}

impl LineReader {
    fn read_line(&mut self) -> Option<String> {
        self.lines.next()
    }
}

fn run(args: &[String]) {
    let start_time = debug::now();
    println(&version());
    let p = get_arguments(args);
    let dbg = p.debug;
    let mut start = start_time;
    let starting = |start: &mut i64, name: &str| {
        if dbg {
            *start = debug::now();
            println(&format!("Starting {}", name));
        }
    };
    let finished = |start: i64, name: &str| {
        if dbg {
            debug::print_elapsed_time(start, &format!("{} finished in", name));
        }
    };
    let mut ctx = Ctx::new(p);

    starting(&mut start, "BuiltInSymbols.Initialize");
    finished(start, "BuiltInSymbols.Initialize");
    starting(&mut start, "FormatComments.Initialize");
    format_comments::initialize();
    finished(start, "FormatComments.Initialize");

    let line_widths = read_log_file(&ctx.p);

    let mut infile = match std::fs::read(&ctx.p.tla_input_file) {
        Ok(b) => LineReader {
            lines: crate::jstr::java_lines(&crate::jstr::decode(&b)).into_iter(),
        },
        Err(_) => report_error(&format!("Can't open input file {}", ctx.p.tla_input_file)),
    };
    let new_name = format!("{}.new", ctx.p.latex_output_file);
    let mut outfile = rewrap(catch(|| OutputFileWriter::new(&new_name)), |_| {
        format!("Can't open output file {}", new_name)
    });

    let mut preamble: Vec<String> = Vec::new();
    let mut line: Option<String> = None;
    let mut line_num: usize = 0;
    rewrap(
        catch(|| {
            line = infile.read_line();
            while let Some(l) = &line {
                if l.contains("\\begin{document}") {
                    break;
                }
                line_num += 1;
                outfile.put_line(l);
                preamble.push(l.clone());
                line = infile.read_line();
            }
        }),
        |t| format!("I/O error: {}", t.message()),
    );
    let Some(first) = line else {
        report_error("Input file has no \\begin{document}");
    };
    line_num += 1;
    outfile.put_line(&first);
    let begindoc = jindex_of(&first, "\\begin{document}");
    if begindoc != 0 {
        preamble.push(jsub(&first, 0, begindoc as usize));
    }

    let r = catch(|| {
        let mut line = infile.read_line();
        let mut env_num: usize = 0;
        while let Some(l) = line.clone() {
            line_num += 1;
            outfile.put_line(&l);
            let (mode, env) = if l.contains("\\begin{tla}") {
                (tokenize_spec::TLA, "tla")
            } else if l.contains("\\begin{pcal}") {
                (tokenize_spec::PLUSCAL, "pcal")
            } else if l.contains("\\begin{ppcal}") {
                (tokenize_spec::P_PLUSCAL, "ppcal")
            } else {
                (-1, "")
            };
            if mode == -1 {
                line = infile.read_line();
                continue;
            }
            starting(
                &mut start,
                &format!(
                    "{} environment number {} on line {}",
                    env,
                    env_num + 1,
                    line_num + 1
                ),
            );
            let mut tla: Vec<String> = Vec::new();
            let tla_line_num = line_num;
            line = infile.read_line();
            let end_tag = format!("\\end{{{}}}", env);
            while let Some(l) = &line {
                if l.contains(&end_tag) {
                    break;
                }
                line_num += 1;
                outfile.put_line(l);
                tla.push(l.clone());
                line = infile.read_line();
            }
            let Some(endl) = line.clone() else {
                report_error(&format!(
                    "Unmatched \\begin{{{}}} on line {}",
                    env,
                    tla_line_num + 1
                ));
            };
            line_num += 1;
            outfile.put_line(&endl);
            line = infile.read_line();
            let Some(after) = line.clone() else {
                report_error("Missing \\end{document}");
            };
            if after.contains("\\begin{tlatex}") {
                line_num += 1;
                line = infile.read_line();
                while let Some(l) = &line {
                    if l.contains("\\end{tlatex}") {
                        break;
                    }
                    line_num += 1;
                    line = infile.read_line();
                }
                if line.is_none() {
                    report_error(&format!(
                        "Unmatched \\begin{{tlatex}} on line {}",
                        tla_line_num + tla.len() + 2
                    ));
                }
                line_num += 1;
                line = infile.read_line();
            }

            let mut rdr = CharReader::from_lines(tla, tla_line_num as i32);
            let mut spec = ctx.ts.tokenize(&mut rdr, mode);
            find_pf_step_tokens(&mut spec);
            ctx.ts.fix_pluscal(&mut spec, true, &ctx.p);
            process_comments(&mut spec);
            find_alignments(&mut spec, &ctx.ts);

            let mut linewidth: f32 = -1.0;
            if env_num < line_widths.len() {
                linewidth = line_widths[env_num];
            } else if env_num == line_widths.len() {
                println("More tla/pcal/ppcal environments than the last time file\n    run through LaTeX");
            }
            ctx.p.latex_textwidth = linewidth as i32;

            ctx.write_tex_alignment_file(&spec, &preamble, linewidth);
            starting(&mut start, "to LaTeX alignment file.");
            let af = ctx.p.latex_alignment_file.clone();
            ctx.run_latex(&af);
            finished(start, "LaTeXing alignment file");
            ctx.set_dimensions(&mut spec);
            ctx.write_tlatex_environment(&spec, &mut outfile);
            finished(
                start,
                &format!("tla/pcal/ppcal environment number {}", env_num + 1),
            );
            env_num += 1;
        }
        if env_num < line_widths.len() {
            println(
                "Fewer tla/pcal/ppcal environments than the last time file\n    run through LaTeX",
            );
        }
        outfile.close();
        let base = ctx.p.latex_output_file.clone();
        let ifile = format!("{}.tex", base);
        let ofile = format!("{}.new", base);
        let moved = (|| -> std::io::Result<()> {
            if std::path::Path::new(&ifile).exists() {
                std::fs::rename(&ifile, format!("{}.old", base))?;
            }
            std::fs::rename(&ofile, &ifile)?;
            Ok(())
        })();
        if moved.is_err() {
            report_error("Error while renaming files");
        }
    });
    rewrap(r, |t| format!("I/O error: {}", t.message()));
    debug::print_elapsed_time(start_time, "Total execution time:");
}

/// `TeX.ReadLogFile`: the `\%{<linewidth>pt}` lines of the document's
/// `.log` file.
fn read_log_file(p: &Params) -> Vec<f32> {
    let name = format!("{}.log", p.latex_output_file);
    let bytes = match std::fs::read(&name) {
        Ok(b) => b,
        Err(_) => {
            println(&format!("No file {}", name));
            return Vec::new();
        }
    };
    let mut vals = Vec::new();
    let r = catch(|| {
        for l in crate::jstr::java_lines(&crate::jstr::decode(&bytes)) {
            if jlen(&l) > 2 && jsub(&l, 0, 3) == "\\%{" {
                let after = jindex_of_from(&l, "}", 3) - 2;
                if after < 3 {
                    crate::error::throw_java(format!(
                        "java.lang.StringIndexOutOfBoundsException: begin 3, end {}, length {}",
                        after,
                        jlen(&l)
                    ));
                }
                vals.push(jsub(&l, 3, after as usize));
            }
        }
    });
    rewrap(r, |_| format!("Error reading file {}", name));
    vals.iter().map(|s| string_to_float(s)).collect()
}

/// `TeX.GetArguments`.
fn get_arguments(args: &[String]) -> Params {
    let mut p = Params::default();
    let mut out_option = false;
    let mut align_out_option = false;
    if args.is_empty() {
        command_line_error("No arguments specified");
    }
    let mut max_arg = args.len() - 1;
    if !args[max_arg].is_empty() && jchar(&args[max_arg], 0) == '-' {
        max_arg += 1;
    }
    let mut next_arg = 0usize;
    let need = |next: usize| {
        if next >= args.len() {
            command_line_error("No input file specified");
        }
    };
    while next_arg < max_arg {
        let option = args[next_arg].as_str();
        match option {
            "-help" => {
                output_message_file(params::TEX_HELP_FILE);
                throw(Thrown::Exit(0));
            }
            "-info" => {
                output_message_file(params::TEX_INFO_FILE);
                throw(Thrown::Exit(0));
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
            _ => command_line_error(&format!("Unknown option: {}", option)),
        }
        next_arg += 1;
    }
    if next_arg > max_arg {
        command_line_error("No input file specified");
    }
    let last = &args[max_arg];
    p.tla_input_file = if !last.contains('.') {
        format!("{}.tex", last)
    } else {
        last.clone()
    };
    if !out_option {
        p.latex_output_file = remove_extension(&remove_path_prefix(&p.tla_input_file));
        if has_path_prefix(&p.tla_input_file) {
            println("Warning: Output file being written to a different directory\n         than input file.");
        }
    }
    if !align_out_option {
        p.latex_alignment_file = "tlatex".into();
    }
    // psOption / nopsOption are never set by tla2tex.TeX; CommentShading is
    // false, so PSOutput stays false.
    p
}
