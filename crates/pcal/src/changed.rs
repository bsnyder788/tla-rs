//! Port of `pcal.Changed`: tracks which variables an action modifies.

use crate::expr::jlen;
use std::rc::Rc;

#[derive(Clone)]
pub struct Changed {
    pub count: Vec<i32>,
    pub vars: Rc<Vec<String>>,
}

impl Changed {
    pub fn new(vars: Rc<Vec<String>>) -> Self {
        Changed {
            count: vec![0; vars.len()],
            vars,
        }
    }

    pub fn copy(c: &Changed) -> Self {
        let mut count = vec![0; c.vars.len()];
        count[..].copy_from_slice(&c.count[..c.vars.len()]);
        Changed {
            count,
            vars: c.vars.clone(),
        }
    }

    pub fn is_changed(&self, s: &str) -> bool {
        for i in 0..self.count.len() {
            if self.vars[i] == s {
                return self.count[i] > 0;
            }
        }
        false
    }

    pub fn merge(&mut self, c: &Changed) {
        crate::debug::assert(self.count.len() == c.count.len());
        for i in 0..self.count.len() {
            self.count[i] = self.count[i].max(c.count[i]);
        }
    }

    pub fn set(&mut self, v: &str) -> i32 {
        for i in 0..self.count.len() {
            if self.vars[i] == v {
                self.count[i] += 1;
                return self.count[i];
            }
        }
        0
    }

    pub fn unchanged(&self) -> String {
        let mut s = String::new();
        for i in 0..self.count.len() {
            if self.count[i] == 0 {
                if !s.is_empty() {
                    s.push_str(", ");
                }
                s.push_str(&self.vars[i]);
            }
        }
        s
    }

    pub fn unchanged_rel(&self, c: &Changed) -> String {
        let mut s = String::new();
        for i in 0..self.count.len() {
            if self.count[i] == 0 && c.count[i] > 0 {
                if !s.is_empty() {
                    s.push_str(", ");
                }
                s.push_str(&self.vars[i]);
            }
        }
        s
    }

    fn unchanged_wrap(&self, ch: i32, pred: impl Fn(usize) -> bool) -> Vec<String> {
        let mut sv = Vec::new();
        let mut s = String::new();
        let mut have_one = false;
        for i in 0..self.count.len() {
            if pred(i) {
                let one = &self.vars[i];
                if have_one {
                    s.push_str(", ");
                } else {
                    have_one = true;
                }
                if jlen(&s) + jlen(one) > ch {
                    if !s.is_empty() {
                        sv.push(s.clone());
                    }
                    s = one.clone();
                } else {
                    s.push_str(one);
                }
            }
        }
        if !s.is_empty() {
            sv.push(s);
        }
        sv
    }

    /// `Changed.Unchanged(int ch)`
    pub fn unchanged_vec(&self, ch: i32) -> Vec<String> {
        self.unchanged_wrap(ch, |i| self.count[i] == 0)
    }

    /// `Changed.Unchanged(Changed c, int ch)`
    pub fn unchanged_rel_vec(&self, c: &Changed, ch: i32) -> Vec<String> {
        self.unchanged_wrap(ch, |i| self.count[i] == 0 && c.count[i] > 0)
    }

    pub fn num_unchanged(&self) -> i32 {
        self.count.iter().filter(|c| **c == 0).count() as i32
    }

    pub fn num_unchanged_rel(&self, c: &Changed) -> i32 {
        let mut ct = 0;
        for i in 0..self.count.len() {
            if self.count[i] == 0 && c.count[i] > 0 {
                ct += 1;
            }
        }
        ct
    }
}
