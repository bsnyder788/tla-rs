//! Rust ports of the Java override classes on the classpath of Java's test
//! build (`customBuild.xml`): `test-model/` (whose `UserModuleOverride.class`
//! TLC finds next to the spec), `test-model/UserModuleOverrideFromJar.jar`,
//! and `-Dtlc2.overrides.TLCOverrides=tlc2.overrides.TLCOverrides:
//! tlc2.overrides.TLCTestOverrides` (`test-model/tlc2/overrides/
//! TLCTestOverrides.java`, which lists `tlc2.tool.EvaluatingValueTest` and
//! `tlc2.overrides.UserModuleOverrideAnnotationImpl`).
//!
//! The generator (`scripts/port_java_tests.py`, `JAVA_OVERRIDE_TESTS`) has
//! the tests that need these classes call `Setup::java_overrides()`, which
//! registers all of them, like Java's build does for every test. Signatures
//! are Java's `Method.toString()` and the methods are listed in the order
//! `Class.getDeclaredMethods()` returned them for the reference run.

use std::path::PathBuf;
use std::sync::Arc;
use tlc::overrides::{Evaluation, ModuleOverride, OverrideSet, TlaPlusOperator, UserOverrides};
use tlc::value::{Value, FALSE, TRUE};

const V: &str = "tlc2.value.impl.Value";

fn url(p: PathBuf) -> String {
    format!("file:{}", p.display())
}

/// `tlc2.tool.EvaluatingValueTest#action` (the `@Evaluation` of the test
/// class): `s1.bind(UniqueString.of("x"), IntValue.gen(42)); return TRUE`.
pub fn evaluating_value_test() -> OverrideSet {
    OverrideSet::new("tlc2.tool.EvaluatingValueTest")
        // Java: the class file in the test classes directory.
        .resource(&url(
            super::base_path()
                .join("tlc2")
                .join("tool")
                .join("EvaluatingValueTest.class"),
        ))
        .evaluation(
            Evaluation::new("A", "EvaluatingValueTest", |ctx| {
                ctx.bind("x", Value::Int(42))?;
                Ok(Some(TRUE))
            })
            .signature(&format!(
                "public static synchronized {V} tlc2.tool.EvaluatingValueTest.action(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel)"
            )),
        )
}

/// `test-model/tlc2/overrides/UserModuleOverrideAnnotationImpl.java`.
pub fn user_module_override_annotation_impl() -> OverrideSet {
    let c = "tlc2.overrides.UserModuleOverrideAnnotationImpl";
    let sig = |m: &str, params: &str| format!("public static {V} {c}.{m}({params})");
    OverrideSet::new(c)
        .resource(&url(super::base_path()
            .join("tlc2")
            .join("overrides")
            .join("UserModuleOverrideAnnotationImpl.class")))
        .operator(
            TlaPlusOperator::new("Get", "UserModuleOverrideAnnotation", 0, |_| Ok(TRUE))
                .signature(&sig("getNumberOne", "")),
        )
        // The ones below cause warnings because they don't match.
        .operator(
            TlaPlusOperator::new("Get2", "UserModuleOverrideAnnotation", 1, |_| Ok(FALSE))
                .signature(&sig("Get2", V)),
        )
        .operator(
            TlaPlusOperator::new("Get2", "UserModuleOverrideAnnotation", 0, |_| Ok(TRUE))
                .signature(&sig("Get2", "")),
        )
        .operator(
            TlaPlusOperator::new(
                "NoSuchIdentifier",
                "UserModuleOverrideAnnotation",
                0,
                |_| Ok(FALSE),
            )
            .signature(&sig("noSuchIdentifier", "")),
        )
        .operator(
            TlaPlusOperator::new("Get", "NoSuchModule", 0, |_| Ok(FALSE))
                .signature(&sig("noSuchModule", "")),
        )
}

/// `tlc2.overrides.TLCTestOverrides` (an `ITLCOverrides`).
pub fn tlc_test_overrides() -> UserOverrides {
    UserOverrides::new()
        .set(evaluating_value_test())
        .set(user_module_override_annotation_impl())
}

/// `Get`, `Get2(Value)` and `Get3` of `UserModuleOverride.java` and
/// `UserModuleOverrideFromJar` (a class named like the module).
fn module_class(module: &str, resource: String) -> ModuleOverride {
    ModuleOverride::new(module)
        .resource(&resource)
        .method(
            "Get",
            0,
            Some(&format!("public static {V} {module}.Get()")),
            |_| Ok(TRUE),
        )
        .method(
            "Get2",
            1,
            Some(&format!("public static {V} {module}.Get2({V})")),
            |_| Ok(FALSE),
        )
        .method(
            "Get3",
            0,
            Some(&format!("public static {V} {module}.Get3()")),
            |_| Ok(FALSE),
        )
}

/// The jar of `UserModuleOverrideFromJar` (its `.tla` module is a classpath
/// resource in Java: the harness extracts the jar and adds the directory to
/// the module search path).
pub fn from_jar() -> PathBuf {
    super::base_path().join("UserModuleOverrideFromJar.jar")
}

/// All override classes of Java's test classpath.
pub fn java_test_classpath() -> Arc<UserOverrides> {
    let base = super::base_path();
    let mut u = UserOverrides::new()
        .module(module_class(
            "UserModuleOverride",
            url(base.join("UserModuleOverride.class")),
        ))
        .module(module_class(
            "UserModuleOverrideFromJar",
            format!("jar:{}!/UserModuleOverrideFromJar.class", url(from_jar())),
        ));
    u.extend(tlc_test_overrides());
    Arc::new(u)
}
