//! Port of `tla2tex.Parameters`.

use crate::misc::string_to_float;

#[derive(Debug, Clone)]
pub struct Params {
    pub debug: bool,
    pub tla_out: bool,
    pub tla_out_file: String,
    pub tla_comment_option: bool,
    pub comment_shading: bool,
    pub no_pluscal_shading: bool,
    pub print_prolog: bool,
    pub print_epilog: bool,
    pub print_line_numbers: bool,
    pub ps_gray_level: f32,
    pub ps_command: String,
    pub ps_output: bool,
    pub user_style_file: String,
    pub tla_input_file: String,
    pub latex_output_file: String,
    pub latex_alignment_file: String,
    pub meta_dir: String,
    pub latex_output_ext: String,
    pub latex_command: String,
    pub latex_pt_size: i32,
    pub latex_textwidth: i32,
    pub latex_textheight: i32,
    pub latex_hoffset: i32,
    pub latex_voffset: i32,
}

pub const MAX_OUTPUT_LINE_LENGTH: usize = 78;
pub const WORD_FILE: &str = "words.all";
pub const LATEX_STYLE_FILE: &str = "tlatex.sty";
pub const HELP_FILE: &str = "help.txt";
pub const INFO_FILE: &str = "info.txt";
pub const TEX_HELP_FILE: &str = "texhelp.txt";
pub const TEX_INFO_FILE: &str = "texinfo.txt";

pub const LATEX_COMMENT_VSPACE_CMD: &str = "\\vshade";
pub const LATEX_START_LINE: &str = "\\@x";
pub const LATEX_CONTINUE_LINE: &str = "\\@xx";
pub const LATEX_START_ALIGN_LINE: &str = "\\fl";
pub const LATEX_ALIGN_POINT: &str = "\\al";
pub const LATEX_STRING_COMMAND: &str = "\\@w";
pub const LATEX_PF_STEP_NUM_COMMAND: &str = "\\@pfstepnum";
pub const LATEX_SPACE_COMMAND: &str = "\\@s";
pub const LATEX_ONE_LINE_COMMENT_COMMAND: &str = "\\@y";
pub const LATEX_ZERO_WIDTH_COMMENT_COMMAND: &str = "\\@z";
pub const LATEX_LEFT_DASH: &str = "\\moduleLeftDash\\@xx";
pub const LATEX_RIGHT_DASH: &str = "\\moduleRightDash\\@xx";
pub const LATEX_DASH: &str = "\\midbar\\@xx";
pub const LATEX_END_MODULE: &str = "\\bottombar\\@xx";
pub const LATEX_ALIGN_LEFT_DASH: &str = "\\moduleLeftDash\\cl";
pub const LATEX_ALIGN_RIGHT_DASH: &str = "\\moduleRightDash\\cl";
pub const LATEX_ALIGN_DASH: &str = "\\midbar\\cl";
pub const LATEX_ALIGN_END_MODULE: &str = "\\bottombar\\cl";
pub const LATEX_COMMENT_PAR: &str = "cpar";
pub const LATEX_RIGHT_MULTI_LINE_COMMENT: &str = "mcom";
pub const LATEX_LEFT_MULTI_LINE_COMMENT: &str = "lcom";
pub const LATEX_END_MULTI_LINE_VSPACE: &str = "\\multivspace";

impl Default for Params {
    fn default() -> Self {
        Params {
            debug: false,
            tla_out: false,
            tla_out_file: String::new(),
            tla_comment_option: false,
            comment_shading: false,
            no_pluscal_shading: false,
            print_prolog: true,
            print_epilog: true,
            print_line_numbers: false,
            ps_gray_level: string_to_float(".85"),
            ps_command: "dvips".into(),
            ps_output: false,
            user_style_file: String::new(),
            tla_input_file: String::new(),
            latex_output_file: String::new(),
            latex_alignment_file: String::new(),
            meta_dir: String::new(),
            latex_output_ext: "dvi".into(),
            latex_command: "latex".into(),
            latex_pt_size: 10,
            latex_textwidth: 360,
            latex_textheight: 541,
            latex_hoffset: 0,
            latex_voffset: 0,
        }
    }
}

impl Params {
    pub fn latex_left_space(&self, n: i32) -> f32 {
        string_to_float("4.1") * n as f32 * self.latex_pt_size as f32 / 10.0
    }
    pub fn latex_comment_left_space(&self, n: i32) -> f32 {
        string_to_float("2.5") * n as f32 * self.latex_pt_size as f32 / 10.0
    }
    pub fn latex_vspace(&self, n: i32) -> f32 {
        string_to_float("8.0") * n as f32
    }
    pub fn latex_comment_vspace(&self, n: i32) -> f32 {
        string_to_float("5.0") * n as f32
    }
}
