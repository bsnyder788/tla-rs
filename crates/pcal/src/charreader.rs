//! Port of `pcal.PcalCharReader`. End of input is signalled by returning
//! `'\t'` (the input has had its tabs removed).

pub const EOF_CHAR: char = '\t';

pub struct PcalCharReader {
    vec: Vec<Vec<char>>,
    current_line: Option<Vec<char>>,
    pub line: i32,
    column: i32,
    vcolumn: i32,
    last_line: i32,
    last_column: i32,
    tab_to_spaces: bool,
}

impl PcalCharReader {
    pub fn new(
        vector: &[String],
        first_line: i32,
        first_col: i32,
        last_line: i32,
        last_col: i32,
    ) -> Self {
        let vec: Vec<Vec<char>> = vector.iter().map(|s| s.chars().collect()).collect();
        let mut r = PcalCharReader {
            vec,
            current_line: None,
            line: first_line,
            column: first_col,
            vcolumn: 0,
            last_line,
            last_column: last_col,
            tab_to_spaces: false,
        };
        if (first_line as usize) < r.vec.len() {
            let ln = &r.vec[first_line as usize];
            let mut i = 0;
            while i < first_col {
                if ln[i as usize] == '\t' {
                    r.vcolumn = ((r.vcolumn / 8) + 1) * 8;
                } else {
                    r.vcolumn += 1;
                }
                i += 1;
            }
            r.current_line = Some(r.vec[first_line as usize].clone());
        }
        r
    }

    pub fn get_line_number(&self) -> i32 {
        self.line
    }

    pub fn get_column_number(&self) -> i32 {
        self.vcolumn
    }

    pub fn get_next_char(&mut self) -> char {
        let cur_len = match &self.current_line {
            None => return EOF_CHAR,
            Some(l) => l.len() as i32,
        };
        if self.tab_to_spaces {
            self.vcolumn += 1;
            if self.vcolumn % 8 == 0 {
                self.tab_to_spaces = false;
            }
            return ' ';
        }
        if self.line > self.last_line
            || (self.line == self.last_line && self.column >= self.last_column)
        {
            return EOF_CHAR;
        }
        if cur_len == self.column {
            self.line += 1;
            self.column = 0;
            self.vcolumn = 0;
            if self.line as usize >= self.vec.len() {
                self.current_line = None;
            } else {
                self.current_line = Some(self.vec[self.line as usize].clone());
            }
            return '\n';
        }
        let read_char = self.current_line.as_ref().unwrap()[self.column as usize];
        self.column += 1;
        self.vcolumn += 1;
        if read_char == '\t' {
            if self.vcolumn % 8 != 0 {
                self.tab_to_spaces = true;
            }
            return ' ';
        }
        read_char
    }

    pub fn backspace(&mut self) {
        if self.column == 0 {
            if self.line == 0 {
                crate::debug::report_bug(
                    "PcalCharReader.backspace trying to move past beginning of reader",
                );
            }
            self.line -= 1;
            self.current_line = Some(self.vec[self.line as usize].clone());
            self.column = 0;
            self.vcolumn = 0;
            let len = self.current_line.as_ref().unwrap().len() as i32;
            while self.column < len - 1 {
                self.get_next_char();
            }
        } else {
            self.column -= 1;
            self.vcolumn -= 1;
        }
    }

    /// Returns the rest of the line starting at the next non-space
    /// character (with a trailing `'\n'`), or `"\t"` at end of input.
    pub fn peek(&mut self) -> String {
        let mut next = self.get_next_char();
        while next == ' ' || next == '\n' {
            next = self.get_next_char();
        }
        if next == EOF_CHAR {
            return "\t".into();
        }
        self.backspace();
        let cl = self.current_line.as_ref().unwrap();
        let mut s: String = cl[self.column as usize..].iter().collect();
        s.push('\n');
        s
    }
}
