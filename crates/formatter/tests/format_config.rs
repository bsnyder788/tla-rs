//! Hand port of `test/formatter/FormatConfigTest.java`.
use formatter::config::{FormatConfig, DEFAULT_INDENT_SIZE, DEFAULT_LINE_WIDTH};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

fn hash(c: &FormatConfig) -> u64 {
    let mut h = DefaultHasher::new();
    c.hash(&mut h);
    h.finish()
}

/// Java: `formatter.FormatConfigTest#testDefaultConstructor`
#[test]
fn test_default_constructor() {
    let config = FormatConfig::default();
    assert_eq!(DEFAULT_LINE_WIDTH, config.line_width());
    assert_eq!(DEFAULT_INDENT_SIZE, config.indent_size());
    assert_eq!(80, config.line_width());
    assert_eq!(2, config.indent_size());
}

/// Java: `formatter.FormatConfigTest#testParameterizedConstructor`
#[test]
fn test_parameterized_constructor() {
    let config = FormatConfig::new(120, 2).unwrap();
    assert_eq!(120, config.line_width());
    assert_eq!(2, config.indent_size());
}

/// Java: `formatter.FormatConfigTest#testInvalidLineWidth`
#[test]
fn test_invalid_line_width() {
    for w in [0, -1, -100] {
        assert!(
            FormatConfig::new(w, 4).is_err(),
            "Expected IllegalArgumentException"
        );
    }
}

/// Java: `formatter.FormatConfigTest#testInvalidIndentSize`
#[test]
fn test_invalid_indent_size() {
    for i in [-1, -5] {
        assert!(
            FormatConfig::new(80, i).is_err(),
            "Expected IllegalArgumentException"
        );
    }
}

/// Java: `formatter.FormatConfigTest#testValidEdgeCases`
#[test]
fn test_valid_edge_cases() {
    // Minimum valid values — should not throw
    let config = FormatConfig::new(1, 0).unwrap();
    assert_eq!(1, config.line_width());
    assert_eq!(0, config.indent_size());
}

/// Java: `formatter.FormatConfigTest#testLargeValues`
#[test]
fn test_large_values() {
    let config = FormatConfig::new(1000, 16).unwrap();
    assert_eq!(1000, config.line_width());
    assert_eq!(16, config.indent_size());
}

/// Java: `formatter.FormatConfigTest#testEquals`
#[test]
fn test_equals() {
    let config1 = FormatConfig::new(80, 4).unwrap();
    let config2 = FormatConfig::new(80, 4).unwrap();
    let config3 = FormatConfig::new(100, 4).unwrap();
    let config4 = FormatConfig::new(80, 2).unwrap();
    assert_eq!(config1, config2);
    assert_ne!(config1, config3);
    assert_ne!(config1, config4);
    assert_ne!(config3, config4);
}

/// Java: `formatter.FormatConfigTest#testEqualsWithSelf`
#[test]
fn test_equals_with_self() {
    let config = FormatConfig::new(80, 4).unwrap();
    assert_eq!(config, config);
}

/// Java: `formatter.FormatConfigTest#testEqualsWithNull`
#[test]
fn test_equals_with_null() {
    let config = FormatConfig::new(80, 4).unwrap();
    assert_ne!(None, Some(config));
}

/// Java: `formatter.FormatConfigTest#testHashCode`
#[test]
fn test_hash_code() {
    let config1 = FormatConfig::new(80, 4).unwrap();
    let config2 = FormatConfig::new(80, 4).unwrap();
    let config3 = FormatConfig::new(100, 4).unwrap();
    assert_eq!(hash(&config1), hash(&config2));
    assert_ne!(hash(&config1), hash(&config3));
}

/// Java: `formatter.FormatConfigTest#testToString`
#[test]
fn test_to_string() {
    let config = FormatConfig::new(80, 4).unwrap();
    let s = config.to_string();
    assert!(s.contains("FormatConfig"));
    assert!(s.contains("lineWidth=80"));
    assert!(s.contains("indentSize=4"));
}

/// Java: `formatter.FormatConfigTest#testToStringWithDifferentValues`
#[test]
fn test_to_string_with_different_values() {
    let config = FormatConfig::new(120, 2).unwrap();
    let s = config.to_string();
    assert!(s.contains("lineWidth=120"));
    assert!(s.contains("indentSize=2"));
}
