//! The resource files shipped in `tla2tools.jar` under `tla2tex/`.

pub fn get(name: &str) -> &'static str {
    match name {
        "help.txt" => include_str!("../resources/help.txt"),
        "info.txt" => include_str!("../resources/info.txt"),
        "texhelp.txt" => include_str!("../resources/texhelp.txt"),
        "texinfo.txt" => include_str!("../resources/texinfo.txt"),
        "tlatex.sty" => include_str!("../resources/tlatex.sty"),
        "words.all" => include_str!("../resources/words.all"),
        _ => crate::debug::report_error(&format!(
            "TLATeX could not find its resource file {}.\n    There is probably something wrong with the way\n    TLA2TeX is installed",
            name
        )),
    }
}
