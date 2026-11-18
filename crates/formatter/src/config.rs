//! `formatter.FormatConfig` and `formatter.constructs.ListFormatStrategy`.

/// `ListFormatStrategy`: how a comma-separated declaration list is broken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ListFormatStrategy {
    SingleLine,
    SmartBreak,
    AlwaysBreak,
}

/// A construct setting value (Java stores them as `Object`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Setting {
    Int(i32),
    Strategy(ListFormatStrategy),
}

/// Formatting preferences: line width, indentation and construct-specific
/// settings (`FormatConfig`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FormatConfig {
    line_width: i32,
    indent_size: i32,
    /// `constructName.settingName` -> value, in insertion order.
    settings: Vec<(String, Setting)>,
}

pub const DEFAULT_LINE_WIDTH: i32 = 80;
pub const DEFAULT_INDENT_SIZE: i32 = 2;

impl Default for FormatConfig {
    fn default() -> Self {
        FormatConfig::new(DEFAULT_LINE_WIDTH, DEFAULT_INDENT_SIZE).unwrap()
    }
}

impl FormatConfig {
    /// `new FormatConfig(lineWidth, indentSize)`; the error is the message of
    /// Java's `IllegalArgumentException`.
    pub fn new(line_width: i32, indent_size: i32) -> Result<FormatConfig, String> {
        if line_width <= 0 {
            return Err(format!("Line width must be positive, got: {}", line_width));
        }
        if indent_size < 0 {
            return Err(format!(
                "Indent size must be non-negative, got: {}",
                indent_size
            ));
        }
        let mut c = FormatConfig {
            line_width,
            indent_size,
            settings: vec![],
        };
        c.set("EXTENDS", "maxModulesPerLine", Setting::Int(8));
        c.set(
            "EXTENDS",
            "breakStrategy",
            Setting::Strategy(ListFormatStrategy::SmartBreak),
        );
        c.set(
            "VARIABLES",
            "breakStrategy",
            Setting::Strategy(ListFormatStrategy::SmartBreak),
        );
        c.set(
            "OPERATOR",
            "maxLineLength",
            Setting::Int(std::cmp::max(40, line_width - 4)),
        );
        c.set(
            "OPERATOR",
            "breakStrategy",
            Setting::Strategy(ListFormatStrategy::SmartBreak),
        );
        c.set(
            "THEOREM",
            "breakStrategy",
            Setting::Strategy(ListFormatStrategy::SmartBreak),
        );
        Ok(c)
    }

    fn set(&mut self, construct: &str, setting: &str, v: Setting) {
        let key = format!("{}.{}", construct, setting);
        match self.settings.iter_mut().find(|(k, _)| *k == key) {
            Some(e) => e.1 = v,
            None => self.settings.push((key, v)),
        }
    }

    pub fn line_width(&self) -> i32 {
        self.line_width
    }
    pub fn indent_size(&self) -> i32 {
        self.indent_size
    }

    /// `getConstructSetting(construct, setting, default)`.
    pub fn construct_setting(&self, construct: &str, setting: &str, default: Setting) -> Setting {
        let key = format!("{}.{}", construct, setting);
        self.settings
            .iter()
            .find(|(k, _)| *k == key)
            .map(|(_, v)| v.clone())
            .unwrap_or(default)
    }

    /// `getConstructSetting` for a strategy-valued setting.
    pub fn strategy_setting(
        &self,
        construct: &str,
        setting: &str,
        default: ListFormatStrategy,
    ) -> ListFormatStrategy {
        match self.construct_setting(construct, setting, Setting::Strategy(default)) {
            Setting::Strategy(s) => s,
            Setting::Int(_) => default,
        }
    }

    /// `getConstructSetting` for an int-valued setting.
    pub fn int_setting(&self, construct: &str, setting: &str, default: i32) -> i32 {
        match self.construct_setting(construct, setting, Setting::Int(default)) {
            Setting::Int(i) => i,
            Setting::Strategy(_) => default,
        }
    }

    /// `copy()`.
    pub fn copy(&self) -> FormatConfig {
        self.clone()
    }
}

/// `toString()`.
impl std::fmt::Display for FormatConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "FormatConfig{{lineWidth={}, indentSize={}, constructSettings={} items}}",
            self.line_width,
            self.indent_size,
            self.settings.len()
        )
    }
}
