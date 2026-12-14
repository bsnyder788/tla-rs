//! Hand ports of Java's liveness-internals unit tests
//! (`tlc2.tool.liveness.TBParTest`, `tlc2.tool.liveness.LiveExprNodeTest`):
//! the tableau particle closure and the `LiveExprNode` rewriting rules
//! (`pushNeg`, `toDNF`, `isPositiveForm`) against the port's
//! `tlc::liveness::{tableau, expr}`.

use std::sync::atomic::AtomicI32;
use std::sync::Arc;
use tla_front::ast::Span;
use tlc::eval::Env;
use tlc::ir::{Ir, IrKind};
use tlc::liveness::expr::*;
use tlc::liveness::tableau::particle_closure;

/// Java's `new LNStateAST(new DummyOpApplNode(name), Context.Empty)`: an
/// untagged state atom (tag 0, Java's field default). The port's atoms carry
/// no name; `java_to_string` takes the name to print.
fn state_atom() -> P {
    mk(LE::State(Arc::new(StateAtom {
        kind: StateKind::Ast {
            ir: Ir::new(IrKind::Var(0), Span::default(), 0),
            env: Env::empty(),
        },
        tag: AtomicI32::new(0),
    })))
}

/// `LiveExprNode.toString()` for the unary forms the Java tests print
/// (`LNBool`, `LNNeg`, `LNAll`, `LNEven`, `LNNext`, and a state atom
/// printing as `atom`).
fn java_to_string(e: &P, atom: &str) -> String {
    match &**e {
        LE::Bool(b) => (if *b { "TRUE" } else { "FALSE" }).to_string(),
        LE::State(_) => atom.to_string(),
        LE::Neg(b) => format!("-{}", java_to_string(b, atom)),
        LE::All(b) => format!("[]{}", java_to_string(b, atom)),
        LE::Even(b) => format!("<>{}", java_to_string(b, atom)),
        LE::Next(b) => format!("(){}", java_to_string(b, atom)),
        _ => unreachable!("not printed by the Java tests"),
    }
}

fn eq(a: &P, b: &P) -> bool {
    a.equals(b)
}

/// Java: `tlc2.tool.liveness.TBParTest#testParticleClosureInconsistentConstantLevel`
#[test]
fn tbpar_particle_closure_inconsistent_constant_level() {
    // Positive form (negation pushed down), and, thus, locally inconsistent.
    let tb = vec![tt(false), neg(tt(false))];
    assert_eq!(0, particle_closure(&tb).unwrap().len());
}

/// Java: `tlc2.tool.liveness.TBParTest#testParticleClosureInconsistentStateLevel`
#[test]
fn tbpar_particle_closure_inconsistent_state_level() {
    let p = state_atom();
    let tb = vec![p.clone(), neg(p)];
    assert_eq!(0, particle_closure(&tb).unwrap().len());
}

/// Java: `tlc2.tool.liveness.TBParTest#testParticleClosureConsistentConstantLevel`
#[test]
fn tbpar_particle_closure_consistent_constant_level() {
    let tb = vec![tt(false), neg(tt(true))];
    assert_eq!(1, particle_closure(&tb).unwrap().len());
}

/// Java: `tlc2.tool.liveness.TBParTest#testParticleClosureConsistentStateLevel`
#[test]
fn tbpar_particle_closure_consistent_state_level() {
    let p = state_atom();
    let tb = vec![p.clone(), neg(neg(p))];
    assert_eq!(1, particle_closure(&tb).unwrap().len());
}

/// `<>p \/ []~p` from page 454 of Manna & Pnueli; the expected particles.
fn particle_closure_example(p: P, name: &str) {
    let even_p = even(p.clone());
    let phi = disj2(even_p.clone(), all(neg(p.clone())));
    let pc = particle_closure(&vec![phi.clone()]).unwrap();
    assert_eq!(3, pc.len());

    // <>p \/ []~p, <>p, p
    assert!(eq(&phi, &pc[0][0]));
    assert!(eq(&even_p, &pc[0][1]));
    assert!(eq(&p, &pc[0][2]));

    // <>p \/ []~p, <>p, ()<>p
    assert!(eq(&phi, &pc[1][0]));
    assert!(eq(&even_p, &pc[1][1]));
    match &*pc[1][2] {
        LE::Next(b) => assert!(eq(&even_p, b)),
        _ => panic!("expected ()<>p"),
    }

    // <>p \/ []~p, []~p, ~p, ()[]~p
    assert!(eq(&phi, &pc[2][0]));
    match &*pc[2][1] {
        LE::All(b) => match &**b {
            LE::Neg(x) => assert!(eq(&p, x)),
            _ => panic!("expected []~p"),
        },
        _ => panic!("expected []~p"),
    }
    assert_eq!(format!("[]-{name}"), java_to_string(&pc[2][1], name));
    match &*pc[2][2] {
        LE::Neg(x) => assert!(eq(&p, x)),
        _ => panic!("expected ~p"),
    }
    assert_eq!(format!("-{name}"), java_to_string(&pc[2][2], name));
    match &*pc[2][3] {
        LE::Next(b) => match &**b {
            LE::All(x) => assert!(matches!(&**x, LE::Neg(_))),
            _ => panic!("expected ()[]~p"),
        },
        _ => panic!("expected ()[]~p"),
    }
    assert_eq!(format!("()[]-{name}"), java_to_string(&pc[2][3], name));
}

/// Java: `tlc2.tool.liveness.TBParTest#testParticleClosureExampleConstLevel`
#[test]
fn tbpar_particle_closure_example_const_level() {
    particle_closure_example(tt(true), "TRUE");
}

/// Java: `tlc2.tool.liveness.TBParTest#testParticleClosureExampleStateLevel`
#[test]
fn tbpar_particle_closure_example_state_level() {
    particle_closure_example(state_atom(), "p");
}

/// The rewriting rules of page 452 (Manna & Pnueli), shared by
/// `testLNBool` (`p`, `q` = TRUE, `np`, `nq` = FALSE) and `testLNState`
/// (`np` = ~p, `nq` = ~q).
fn rewriting_rules(p: P, q: P, np: P, nq: P) {
    // ~~p -> p
    let tf = neg(neg(p.clone()));
    assert!(!tf.is_positive_form());
    assert!(push_neg0(&tf).is_positive_form());
    assert!(eq(&p, &to_dnf(&tf).unwrap()));

    // ~<>p -> []~p
    let tf = neg(even(p.clone()));
    assert!(!tf.is_positive_form());
    assert!(push_neg0(&tf).is_positive_form());
    assert!(eq(&all(np.clone()), &to_dnf(&tf).unwrap()));

    // ~[]p -> <>~p
    let tf = neg(all(p.clone()));
    assert!(!tf.is_positive_form());
    assert!(push_neg0(&tf).is_positive_form());
    assert!(eq(&even(np.clone()), &to_dnf(&tf).unwrap()));

    // ~()p: Java only asserts it is not in positive form (its pushNeg
    // overflows the stack, a TODO in the Java test).
    let tf = neg(next(p.clone()));
    assert!(!tf.is_positive_form());

    // ~(p /\ q) -> ~p \/ ~q
    let tf = neg(conj2(p.clone(), q.clone()));
    assert!(!tf.is_positive_form());
    assert!(push_neg0(&tf).is_positive_form());
    assert!(eq(&disj2(np.clone(), nq.clone()), &to_dnf(&tf).unwrap()));

    // ~(p \/ q) -> ~p /\ ~q
    let tf = neg(disj2(p.clone(), q.clone()));
    assert!(!tf.is_positive_form());
    assert!(push_neg0(&tf).is_positive_form());
    assert!(eq(&conj2(np, nq), &to_dnf(&tf).unwrap()));
}

/// Java: `tlc2.tool.liveness.LiveExprNodeTest#testLNBool`
#[test]
fn live_expr_node_ln_bool() {
    rewriting_rules(tt(true), tt(true), tt(false), tt(false));
}

/// Java: `tlc2.tool.liveness.LiveExprNodeTest#testLNState`
#[test]
fn live_expr_node_ln_state() {
    let p = state_atom();
    let q = state_atom();
    rewriting_rules(p.clone(), q.clone(), neg(p), neg(q));
}

// ---------------------------------------------------------------------------
// DiskGraphTest / TableauDiskGraphTest: the behavior graph's node lookup,
// update, path reconstruction and done-marking semantics, against the port's
// in-memory `BGraph` (Java's `DiskGraph`/`TableauDiskGraph` keep the nodes in
// a disk file indexed by a node-pointer table). Java's `getPath` throws a
// `RuntimeException` where the port's `get_path` returns `None` (its caller
// raises the same "Couldn't re-create liveness trace" error). File pointers
// (`addNode`'s return value, `getLink` before the SCC search) have no
// counterpart: the port rewrites a node in place instead of appending it.

use tlc::liveness::graph::{BGraph, GNode};

/// `getDiskGraph()` / `getTableauIndex()` of the two Java classes.
fn disk_graph(tableau: bool) -> (BGraph, i32) {
    (BGraph::new(tableau, 0), if tableau { 0 } else { -1 })
}

/// `new GraphNode(fp, tidx)` with transitions to `succ`
/// (`NUMBER_OF_ACTIONS` = 0, `NO_ACTIONS`).
fn gnode(succ: &[(u64, i32)]) -> GNode {
    let mut n = GNode::new(0);
    for &(fp, t) in succ {
        n.add_transition(fp, t, None);
    }
    n
}

/// `beginChkpt(); commitChkpt(); recover()`: rebuild the graph from its
/// written nodes, as the port's checkpoint recovery does.
fn checkpoint_recover(dg: &BGraph) -> BGraph {
    let mut g = BGraph::new(dg.tableau, dg.alen);
    let nodes = dg
        .written_nodes()
        .into_iter()
        .map(|(fp, t, i)| (fp, t, dg.arena[i].clone()))
        .collect();
    g.recover_nodes(nodes);
    g.init_nodes = dg.init_nodes.clone();
    g
}

fn get_path_without_init(tableau: bool) {
    // No init node: getPath finds no path.
    let (mut dg, tidx) = disk_graph(tableau);
    dg.add_node(1, tidx, gnode(&[]));
    assert_eq!(None, dg.get_path(1, -1));
}

fn get_minimal_path(tableau: bool) {
    let (mut dg, tidx) = disk_graph(tableau);
    dg.add_init_node(1, tidx);
    dg.add_node(2, tidx, gnode(&[]));
    dg.add_node(1, tidx, gnode(&[(2, tidx)]));
    assert_eq!(2, dg.get_path(2, tidx).unwrap().len());
}

fn path_with_two_init_nodes(tableau: bool) {
    // Two init nodes, one of them never added and without successors
    // (Bug #293).
    let (mut dg, tidx) = disk_graph(tableau);
    dg.add_init_node(1, tidx);
    dg.add_init_node(2, tidx);
    dg.add_node(2, tidx, gnode(&[(3, tidx)]));
    dg.add_node(3, tidx, gnode(&[]));
    assert_eq!(Some(vec![3, 2]), dg.get_path(3, tidx));
    assert_eq!(Some(vec![1]), dg.get_path(1, tidx));
}

fn add_same_graph_node_twice(tableau: bool) {
    let (mut dg, _) = disk_graph(tableau);
    dg.add_node(1, 1, gnode(&[]));
    dg.add_node(1, 1, gnode(&[]));
    assert_eq!(1, dg.size());
}

/// `testLookupExistingNode` (`tidx` = the class's tableau index) and
/// `testLookupExistingNodeWithTidx` (node tidx 1, successors (2,2), (3,3)).
fn lookup_existing_node(tableau: bool, tidx: i32, s2: (u64, i32), s3: (u64, i32)) {
    let (mut dg, _) = disk_graph(tableau);
    let node = dg.get_node(1, tidx);
    assert_eq!(0, node.succ_size());
    dg.add_node(1, tidx, node);
    dg.make_node_ptr_tbl();
    let mut node = dg.get_node(1, tidx);
    dg.add_node(1, tidx, node.clone());
    assert_eq!(0, node.succ_size());
    node.add_transition(s2.0, s2.1, None);
    dg.add_node(1, tidx, node.clone());
    assert_eq!(1, node.succ_size());
    assert!(node.trans_exists(s2.0, s2.1));
    dg.make_node_ptr_tbl();
    let mut node = dg.get_node(1, tidx);
    assert_eq!(1, node.succ_size());
    node.add_transition(s3.0, s3.1, None);
    dg.add_node(1, tidx, node.clone());
    assert_eq!(2, node.succ_size());
    assert!(node.trans_exists(s2.0, s2.1));
    assert!(node.trans_exists(s3.0, s3.1));
    let dg = checkpoint_recover(&dg);
    let node = dg.get_node(1, tidx);
    assert_eq!(2, node.succ_size());
    assert!(node.trans_exists(s2.0, s2.1));
    assert!(node.trans_exists(s3.0, s3.1));
}

fn add_same_graph_node_twice_correct_successors(tableau: bool) {
    let (mut dg, tidx) = disk_graph(tableau);
    let mut n = dg.get_node(1, tidx);
    n.add_transition(2, tidx, None);
    dg.add_node(1, tidx, n);
    let mut n2 = dg.get_node(1, tidx);
    n2.add_transition(3, tidx, None);
    dg.add_node(1, tidx, n2);
    assert_eq!(1, dg.size());
    let node = dg.get_node(1, tidx);
    assert_eq!(2, node.succ_size());
    assert!(node.trans_exists(2, tidx));
    assert!(node.trans_exists(3, tidx));
    dg.make_node_ptr_tbl();
    let n = dg.node_ref(1, tidx).unwrap();
    assert_eq!(2, n.succ_size());
    assert!(n.trans_exists(2, tidx));
    assert!(n.trans_exists(3, tidx));
}

fn get_path_partial_graph(tableau: bool) {
    // A dangling (recorded but never added) successor: the search over the
    // partial graph ends without a path instead of failing.
    let (mut dg, tidx) = disk_graph(tableau);
    dg.add_init_node(2, tidx);
    dg.add_node(2, tidx, gnode(&[(3, tidx)]));
    assert_eq!(None, dg.get_path(5, tidx));
}

/// Java: `tlc2.tool.liveness.DiskGraphTest#testGetPathWithoutInitNoTableau`
#[test]
fn disk_graph_get_path_without_init() {
    get_path_without_init(false);
}

/// Java: `tlc2.tool.liveness.DiskGraphTest#testGetMinimalPathWithoutTableau`
#[test]
fn disk_graph_get_minimal_path() {
    get_minimal_path(false);
}

/// Java: `tlc2.tool.liveness.DiskGraphTest#testPathWithTwoInitNodes`
#[test]
fn disk_graph_path_with_two_init_nodes() {
    path_with_two_init_nodes(false);
}

/// Java: `tlc2.tool.liveness.DiskGraphTest#testAddSameGraphNodeTwice`
#[test]
fn disk_graph_add_same_graph_node_twice() {
    add_same_graph_node_twice(false);
}

/// Java: `tlc2.tool.liveness.DiskGraphTest#testLookupExistingNode`
#[test]
fn disk_graph_lookup_existing_node() {
    lookup_existing_node(false, -1, (2, -1), (3, -1));
}

/// Java: `tlc2.tool.liveness.DiskGraphTest#testAddSameGraphNodeTwiceCorrectSuccessors`
#[test]
fn disk_graph_add_same_graph_node_twice_correct_successors() {
    add_same_graph_node_twice_correct_successors(false);
}

/// Java: `tlc2.tool.liveness.DiskGraphTest#testGetPathPartialGraph`
#[test]
fn disk_graph_get_path_partial_graph() {
    get_path_partial_graph(false);
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testGetPathWithoutInitNoTableau`
#[test]
fn tableau_disk_graph_get_path_without_init() {
    get_path_without_init(true);
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testGetMinimalPathWithoutTableau`
#[test]
fn tableau_disk_graph_get_minimal_path() {
    get_minimal_path(true);
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testPathWithTwoInitNodes`
#[test]
fn tableau_disk_graph_path_with_two_init_nodes() {
    path_with_two_init_nodes(true);
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testAddSameGraphNodeTwice`
#[test]
fn tableau_disk_graph_add_same_graph_node_twice() {
    add_same_graph_node_twice(true);
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testLookupExistingNode`
#[test]
fn tableau_disk_graph_lookup_existing_node() {
    lookup_existing_node(true, 0, (2, 0), (3, 0));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testAddSameGraphNodeTwiceCorrectSuccessors`
#[test]
fn tableau_disk_graph_add_same_graph_node_twice_correct_successors() {
    add_same_graph_node_twice_correct_successors(true);
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testGetPathPartialGraph`
#[test]
fn tableau_disk_graph_get_path_partial_graph() {
    get_path_partial_graph(true);
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testGetShortestPath`
#[test]
fn tableau_disk_graph_get_shortest_path() {
    // Init nodes (1,0) and (2,1): the shortest path to (4,0) starts at the
    // second init node.
    let (mut dg, _) = disk_graph(true);
    dg.add_init_node(1, 0);
    dg.add_init_node(2, 1);
    dg.add_node(1, 0, gnode(&[(2, 0), (2, 2)]));
    dg.add_node(2, 0, gnode(&[(3, 0)]));
    dg.add_node(2, 1, gnode(&[(3, 0)]));
    dg.add_node(2, 2, gnode(&[(3, 0)]));
    dg.add_node(3, 0, gnode(&[(4, 0)]));
    dg.add_node(4, 0, gnode(&[]));
    assert_eq!(Some(vec![4, 3, 2]), dg.get_path(4, 0));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testUnifyingNodeInPath`
#[test]
fn tableau_disk_graph_unifying_node_in_path() {
    // Two equally long paths 1->2->4 and 1->3->4: the first one found.
    let (mut dg, _) = disk_graph(true);
    dg.add_init_node(1, 0);
    dg.add_node(1, 0, gnode(&[(2, 0), (3, 0)]));
    dg.add_node(2, 0, gnode(&[(4, 0)]));
    dg.add_node(3, 0, gnode(&[(4, 0)]));
    dg.add_node(4, 0, gnode(&[]));
    assert_eq!(Some(vec![4, 2, 1]), dg.get_path(4, 0));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testUnifyingNodeShortestPath`
#[test]
fn tableau_disk_graph_unifying_node_shortest_path() {
    // 1->5->2->4 and 1->3->4: the shorter one.
    let (mut dg, _) = disk_graph(true);
    dg.add_init_node(1, 0);
    dg.add_node(1, 0, gnode(&[(5, 0), (3, 0)]));
    dg.add_node(5, 0, gnode(&[(2, 0)]));
    dg.add_node(2, 0, gnode(&[(4, 0)]));
    dg.add_node(3, 0, gnode(&[(4, 0)]));
    dg.add_node(4, 0, gnode(&[]));
    assert_eq!(Some(vec![4, 3, 1]), dg.get_path(4, 0));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testPathWithTwoInitNodesWithTableau`
#[test]
fn tableau_disk_graph_path_with_two_init_nodes_with_tableau() {
    let (mut dg, _) = disk_graph(true);
    dg.add_init_node(1, 0);
    dg.add_init_node(2, 0);
    dg.add_node(2, 0, gnode(&[(3, 0)]));
    dg.add_node(3, 0, gnode(&[]));
    assert_eq!(Some(vec![3, 2]), dg.get_path(3, 0));
    assert_eq!(Some(vec![1]), dg.get_path(1, 0));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testGetPathWithTwoInits`
#[test]
fn tableau_disk_graph_get_path_with_two_inits() {
    // (1,2) is not an init node (yet): no path.
    let (mut dg, _) = disk_graph(true);
    dg.add_init_node(1, 0);
    dg.add_init_node(1, 1);
    assert_eq!(None, dg.get_path(1, 2));
    dg.add_init_node(1, 2);
    assert_eq!(Some(vec![1]), dg.get_path(1, 2));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testNodeSetDone`
#[test]
fn tableau_disk_graph_node_set_done() {
    // Writing the state's first tableau node marks the state done.
    let (mut dg, _) = disk_graph(true);
    dg.add_init_node(1, 0);
    assert!(!dg.is_done(1));
    dg.add_node(1, 0, gnode(&[(1, 1)]));
    assert!(dg.is_done(1));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testGetPathWithTwoNodesWithSameFingerprint`
#[test]
fn tableau_disk_graph_get_path_with_two_nodes_with_same_fingerprint() {
    let (mut dg, _) = disk_graph(true);
    dg.add_init_node(1, 0);
    dg.add_node(1, 0, gnode(&[(1, 1)]));
    dg.add_node(1, 1, gnode(&[]));
    assert_eq!(Some(vec![1, 1]), dg.get_path(1, 1));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testLookupExistingNodeWithTidx`
#[test]
fn tableau_disk_graph_lookup_existing_node_with_tidx() {
    lookup_existing_node(true, 1, (2, 2), (3, 3));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testWhatsDoneIsDoneRRS`
#[test]
fn tableau_disk_graph_whats_done_is_done_rrs() {
    let (mut dg, _) = disk_graph(true);
    dg.record_node(42, 1);
    assert!(!dg.is_done(42));
    dg.record_node(42, 2);
    assert!(!dg.is_done(42));
    dg.set_done(42);
    assert!(dg.is_done(42));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testWhatsDoneIsDoneRSR`
#[test]
fn tableau_disk_graph_whats_done_is_done_rsr() {
    let (mut dg, _) = disk_graph(true);
    dg.record_node(42, 1);
    assert!(!dg.is_done(42));
    dg.set_done(42);
    assert!(dg.is_done(42));
    dg.record_node(42, 2);
    assert!(dg.is_done(42));
}

/// Java: `tlc2.tool.liveness.TableauDiskGraphTest#testWhatsDoneIsDoneSRR`
#[test]
fn tableau_disk_graph_whats_done_is_done_srr() {
    let (mut dg, _) = disk_graph(true);
    dg.set_done(42);
    assert!(dg.is_done(42));
    dg.record_node(42, 1);
    assert!(dg.is_done(42));
    dg.record_node(42, 2);
    assert!(dg.is_done(42));
}
