//! Hand ports of the Java JUnit tests of the model configuration parser and
//! the monolith spec extractor:
//! `test/tlc2/tool/impl/Github1455ModelConfigTest.java` (`tlc::config`, the
//! port of `tlc2.tool.impl.ModelConfig`) and
//! `test/util/MonolithSpecExtractorTest.java` (`tlc::config::monolith_config`
//! and `get_config`, `tla_front::extract_monolith_module`).

use tlc::config::{CfgValue, ConfigError, ConfigErrorKind, ModelConfig};
use tlc::ec;

// ============================================== Github1455ModelConfigTest

mod github1455_model_config_test {
    use super::*;

    /// `TemporaryFolder.newFile()` with `contents`, then
    /// `new ModelConfig(cfg.getAbsolutePath(), null).parse()`.
    fn parse(contents: &str) -> Result<ModelConfig, ConfigError> {
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let f =
            std::env::temp_dir().join(format!("junit-github1455-{}-{}.cfg", std::process::id(), n));
        std::fs::write(&f, contents.as_bytes()).unwrap();
        let r = tlc::config::parse_file(&f.to_string_lossy());
        let _ = std::fs::remove_file(&f);
        r
    }

    #[track_caller]
    fn parse_ok(contents: &str) -> ModelConfig {
        parse(contents).unwrap_or_else(|e| panic!("{}", e.message()))
    }

    /// A `ConfigFileException` with `EC.CFG_LEXICAL_ERROR`.
    #[track_caller]
    fn lexical_error(contents: &str) -> ConfigError {
        match parse(contents) {
            Ok(_) => panic!(
                "Expected a ConfigFileException for a configuration with a lexical error:\n{}",
                contents
            ),
            Err(e) => {
                assert_eq!(ConfigErrorKind::ConfigFile, e.kind, "{}", e.message());
                assert_eq!(ec::CFG_LEXICAL_ERROR, e.code, "{}", e.message());
                e
            }
        }
    }

    #[track_caller]
    fn assert_lexical_error(contents: &str) {
        lexical_error(contents);
    }

    #[track_caller]
    fn assert_lexical_error_at(contents: &str, line: usize) {
        let e = lexical_error(contents);
        assert!(
            e.message().contains(&format!("at line {}", line)),
            "Expected the error to be reported at line {}, but got: {}",
            line,
            e.message()
        );
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testControlWithoutLexicalError`
    #[test]
    fn test_control_without_lexical_error() {
        let config = parse_ok("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Never\n");
        assert_eq!("Init", config.get_init());
        assert_eq!("Next", config.get_next());
        let invariants = config.get_invariants();
        assert_eq!(1, invariants.len());
        assert_eq!("Never", invariants[0]);
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testControlTerminatedStringConstant`
    #[test]
    fn test_control_terminated_string_constant() {
        let config = parse_ok("INIT Init\nNEXT Next\nCONSTANT N = \"abc\"\nINVARIANT Never\n");
        assert_eq!(1, config.get_constants().len());
        assert_eq!(1, config.get_invariants().len());
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testControlLineCommentWithoutTrailingNewline`
    #[test]
    fn test_control_line_comment_without_trailing_newline() {
        let config = parse_ok("INIT Init\nNEXT Next\nINVARIANT Never\n\\* INVARIANT Other");
        assert_eq!(1, config.get_invariants().len());
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testUnterminatedStringBeforeInvariant`
    #[test]
    fn test_unterminated_string_before_invariant() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n\"unterminated\nINVARIANT Never\n",
            4,
        );
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testUnterminatedStringAtEndOfFile`
    #[test]
    fn test_unterminated_string_at_end_of_file() {
        assert_lexical_error("INIT Init\nNEXT Next\nINVARIANT Never\n\"unterminated\n");
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testUnterminatedStringInsideInvariantList`
    #[test]
    fn test_unterminated_string_inside_invariant_list() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nINVARIANT Inv \"unterminated\nPROPERTY Prop\n",
            3,
        );
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testUnterminatedStringBeforeInit`
    #[test]
    fn test_unterminated_string_before_init() {
        assert_lexical_error_at("\"unterminated\nINIT Init\nNEXT Next\n", 1);
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testIllegalCharacterBeforeInvariant`
    #[test]
    fn test_illegal_character_before_invariant() {
        assert_lexical_error_at("INIT Init\nNEXT Next\n`\nINVARIANT Never\n", 3);
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testUnterminatedBlockCommentBeforeInvariant`
    #[test]
    fn test_unterminated_block_comment_before_invariant() {
        assert_lexical_error("INIT Init\nNEXT Next\n(* unterminated\nINVARIANT Never\n");
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testUnterminatedStringConstantValue`
    #[test]
    fn test_unterminated_string_constant_value() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nCONSTANT N = \"abc\nINVARIANT Never\n",
            3,
        );
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testUnterminatedStringInConstantSet`
    #[test]
    fn test_unterminated_string_in_constant_set() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nCONSTANT N = {1, \"a\nINVARIANT Never\n",
            3,
        );
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testIllegalCharacterAfterConstant`
    #[test]
    fn test_illegal_character_after_constant() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nCONSTANT N = 1\n`\nINVARIANT Never\n",
            4,
        );
    }

    /// `constantValue(literal)`: the value of `CONSTANT C = <literal>`, a
    /// `StringValue`.
    fn constant_value(literal: &str) -> String {
        let config = parse_ok(&format!(
            "INIT Init\nNEXT Next\nCONSTANT C = {}\nINVARIANT Never\n",
            literal
        ));
        let constants = config.get_constants();
        assert_eq!(1, constants.len());
        match &constants[0].value {
            CfgValue::Str(s) => s.clone(),
            v => panic!("not a StringValue: {:?}", v),
        }
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testPlainStringConstantValue`
    #[test]
    fn test_plain_string_constant_value() {
        assert_eq!("abc", constant_value("\"abc\""));
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testEscapeSequencesRejected`
    #[test]
    fn test_escape_sequences_rejected() {
        for escape in ["\\\"", "\\\\", "\\t", "\\n", "\\r", "\\f", "\\q"] {
            assert_lexical_error_at(
                &format!(
                    "INIT Init\nNEXT Next\nCONSTANT C = \"a{}b\"\nINVARIANT Never\n",
                    escape
                ),
                3,
            );
        }
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testEscapeSequenceInNestedSetRejected`
    #[test]
    fn test_escape_sequence_in_nested_set_rejected() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nCONSTANT C = {\"ok\", {\"a\\nb\"}}\nINVARIANT Never\n",
            3,
        );
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testEscapeSequenceInModuleConstantRejected`
    #[test]
    fn test_escape_sequence_in_module_constant_rejected() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nCONSTANT C = [M] \"a\\nb\"\nINVARIANT Never\n",
            3,
        );
    }

    /// Java: `tlc2.tool.impl.Github1455ModelConfigTest#testEscapeSequenceInParameterizedConstantRejected`
    #[test]
    fn test_escape_sequence_in_parameterized_constant_rejected() {
        assert_lexical_error_at(
            "INIT Init\nNEXT Next\nCONSTANT C(\"a\\nb\") = 1\nINVARIANT Never\n",
            3,
        );
    }
}

// ============================================== MonolithSpecExtractorTest

mod monolith_spec_extractor_test {
    const MONOLITH_SPEC: &str = "D:\\software\\TLA+\\Specs\\Scratch\\Scratch.tla\n\n\n---- MODULE Scratch ----\nEXTENDS TLC\nSpec == TRUE /\\ [][TRUE]_TRUE\n======\n\n---- CONFIG Scratch ----\nSPECIFICATION Spec\n=====\n";

    /// `new BufferedReader(new InputStreamReader(in)).lines().collect(joining("\n"))`.
    fn lines_joined(s: &str) -> String {
        s.lines().collect::<Vec<_>>().join("\n")
    }

    /// A temporary `.tla` file with the monolith spec (deleted on drop).
    struct TmpFile(std::path::PathBuf);
    impl TmpFile {
        fn new() -> TmpFile {
            static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!(
                "MonolithSpecExtractorTest{}-{}.tla",
                std::process::id(),
                n
            ));
            std::fs::write(&p, MONOLITH_SPEC).unwrap();
            TmpFile(p)
        }
        /// `MonolithSpecExtractor.module(file, name)`: the module's text
        /// (`NamedInputStream`), or None.
        fn module(&self, name: &str) -> Option<String> {
            let text = std::fs::read_to_string(&self.0).unwrap();
            tla_front::extract_monolith_module(&text, name)
        }
    }
    impl Drop for TmpFile {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }

    /// Java: `util.MonolithSpecExtractorTest#testExtractConfig`
    #[test]
    fn test_extract_config() {
        let config = tlc::config::monolith_config(MONOLITH_SPEC, "Scratch");
        assert_eq!("SPECIFICATION Spec", lines_joined(&config));
    }

    /// Java: `util.MonolithSpecExtractorTest#testExtractModule`
    #[test]
    fn test_extract_module() {
        let tmp = TmpFile::new();
        let nis = tmp.module("Scratch");
        let module = nis.expect("module() should find the MODULE Scratch section");
        // nis.getModuleName(): the module of the extracted text.
        let parsed = tla_front::parse_source(&module, "Scratch.tla").unwrap();
        assert_eq!("Scratch", parsed.name.to_string());
        assert_eq!(
            "---- MODULE Scratch ----\nEXTENDS TLC\nSpec == TRUE /\\ [][TRUE]_TRUE\n======",
            lines_joined(&module)
        );
    }

    /// Java: `util.MonolithSpecExtractorTest#testConfigWithWindowsPathAsName`
    #[test]
    fn test_config_with_windows_path_as_name() {
        let windows_path = "d:\\software\\TLA+\\Specs\\Scratch\\Scratch";
        // Must not throw PatternSyntaxException due to unescaped regex
        // metacharacters (\, +) in the config name.
        let config = tlc::config::monolith_config(MONOLITH_SPEC, windows_path);
        assert_eq!("", lines_joined(&config));
    }

    /// Java: `util.MonolithSpecExtractorTest#testModuleWithWindowsPathAsName`
    #[test]
    fn test_module_with_windows_path_as_name() {
        let windows_path = "d:\\software\\TLA+\\Specs\\Scratch\\Scratch";
        let tmp = TmpFile::new();
        // Must not throw PatternSyntaxException due to unescaped regex
        // metacharacters (\, +) in the module name.
        assert_eq!(None, tmp.module(windows_path));
    }

    /// Java: `util.MonolithSpecExtractorTest#testGetConfig`
    #[test]
    fn test_get_config() {
        assert_eq!("Scratch.tla", tlc::config::get_config("Scratch.tla"));
        assert_eq!("Scratch.cfg", tlc::config::get_config("Scratch"));
    }
}
