use super::SymbolDB;

#[test]
fn invented_ids_follow_the_interned_constants() {
    let symbols = &SymbolDB::new();
    let last = symbols.insert_const("invented_ids_last_constant");

    assert_eq!(symbols.next_inv(), last + 1);
    assert_eq!(symbols.next_inv(), last + 2);
    assert_eq!(symbols.next_inv(), last + 3);
}

#[test]
fn an_invented_symbol_has_a_number_and_no_name() {
    let symbols = &SymbolDB::new();
    let constant = symbols.insert_const("has_a_name");
    let first = symbols.next_inv();
    let second = symbols.next_inv();

    assert_eq!(symbols.const_symbol(first), None);
    assert_eq!(symbols.invented_number(first), Some(0));
    assert_eq!(symbols.invented_number(second), Some(1));
    assert_eq!(symbols.invented_number(constant), None);
}

#[test]
fn an_interned_constant_can_still_be_looked_up_after_inventing() {
    let symbols = &SymbolDB::new();
    let id = symbols.insert_const("looked_up_after_inventing");
    symbols.next_inv();

    assert_eq!(symbols.insert_const("looked_up_after_inventing"), id);
    assert_eq!(symbols.const_symbol(id), Some("looked_up_after_inventing"));
}

#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "would reuse an invented id")]
fn interning_a_new_constant_after_inventing_is_refused() {
    let symbols = &SymbolDB::new();
    symbols.next_inv();
    symbols.insert_const("interned_after_inventing");
}

#[test]
fn a_variable_is_named_per_heap() {
    let symbols = &SymbolDB::new();
    symbols.set_var_symbol(0, 3, "X");

    assert_eq!(symbols.var_symbol(0, 3), Some("X"));
    assert_eq!(symbols.var_symbol(0, 4), None, "same id on another heap");
    assert_eq!(symbols.var_symbol(1, 3), None);
}

#[test]
fn a_name_outlives_growth_and_replacement() {
    let symbols = &SymbolDB::new();
    let id = symbols.insert_const("kept_constant");
    let index = symbols.insert_string("kept string");
    symbols.set_arg_symbol(7, "Kept");
    symbols.set_var_symbol(0, 9, "Old");
    let held = (
        symbols.const_symbol(id).unwrap(),
        symbols.string(index),
        symbols.arg_symbol(7).unwrap(),
        symbols.var_symbol(0, 9).unwrap(),
    );

    // Enough to reallocate every collection, and both names are replaced.
    for i in 0..1000 {
        symbols.insert_const(format!("growth_constant_{i}"));
        symbols.insert_string(format!("growth string {i}"));
        symbols.set_arg_symbol(100 + i, "Other");
        symbols.set_var_symbol(1 + i, 9, "Other");
    }
    symbols.set_arg_symbol(7, "Replaced");
    symbols.set_var_symbol(0, 9, "New");

    assert_eq!(held, ("kept_constant", "kept string", "Kept", "Old"));
    assert_eq!(symbols.arg_symbol(7), Some("Replaced"));
    assert_eq!(symbols.var_symbol(0, 9), Some("New"));
}
