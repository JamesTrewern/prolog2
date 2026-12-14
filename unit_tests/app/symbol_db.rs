use super::SymbolDB;

#[test]
fn invented_ids_follow_the_interned_constants() {
    let symbols = &SymbolDB::new();
    let last = symbols.set_const("invented_ids_last_constant");

    assert_eq!(symbols.next_inv(), last + 1);
    assert_eq!(symbols.next_inv(), last + 2);
    assert_eq!(symbols.next_inv(), last + 3);
}

#[test]
fn an_invented_symbol_is_named_by_its_number() {
    let symbols = &SymbolDB::new();
    let first = symbols.next_inv();
    let second = symbols.next_inv();

    assert_eq!(&*symbols.get_const(first), "pred_0");
    assert_eq!(&*symbols.get_const(second), "pred_1");
}

#[test]
fn an_interned_constant_can_still_be_looked_up_after_inventing() {
    let symbols = &SymbolDB::new();
    let id = symbols.set_const("looked_up_after_inventing");
    symbols.next_inv();

    assert_eq!(symbols.set_const("looked_up_after_inventing"), id);
    assert_eq!(&*symbols.get_const(id), "looked_up_after_inventing");
}

#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "would reuse an invented id")]
fn interning_a_new_constant_after_inventing_is_refused() {
    let symbols = &SymbolDB::new();
    symbols.next_inv();
    symbols.set_const("interned_after_inventing");
}

#[test]
fn a_variable_is_named_per_heap() {
    let symbols = &SymbolDB::new();
    symbols.set_var_symbol(0, 3, "X");

    assert_eq!(symbols.var_symbol(0, 3).as_deref(), Some("X"));
    assert_eq!(symbols.var_symbol(0, 4), None, "same id on another heap");
    assert_eq!(symbols.var_symbol(1, 3), None);
}
