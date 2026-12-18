use super::{
    super::{term::CompoundKind::*, tokeniser::tokenise, ParserError},
    {Term::*, TokenStream, TreeClause},
};
#[test]
fn parse_number_term() {
    //Positive Integer
    let text = tokenise("10").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Int(10));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Int(10));

    //Negative Integer
    let text = tokenise("-10").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Int(-10));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Int(-10));

    //Positive Float
    let text = tokenise("1.01").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Float(1.01));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Float(1.01));

    //Negative Float
    let text = tokenise("-1.01").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Float(-1.01));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Float(-1.01));
}

#[test]
fn parse_constant_term() {
    let text = tokenise("constant").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Constant("constant".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Constant("constant".into()));

    let text = tokenise("constant_1").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Constant("constant_1".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Constant("constant_1".into()));

    let text = tokenise("'file/path'").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Constant("file/path".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Constant("file/path".into()));

    let text = tokenise("'c*o/n\"s-t'").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Constant("c*o/n\"s-t".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Constant("c*o/n\"s-t".into()));
}

#[test]
fn parse_variable_term() {
    let text = tokenise("Var").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Variable("Var".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Variable("Var".into()));

    let text = tokenise("VAR_Under").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Variable("VAR_Under".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Variable("VAR_Under".into()));

    let text = tokenise("VAR10").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Variable("VAR10".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Variable("VAR10".into()));

    let text = tokenise("VAR_Under2").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Variable("VAR_Under2".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Variable("VAR_Under2".into()));
}

#[test]
fn parse_string_term() {
    let text = tokenise("\"A String\"").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Text("A String".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Text("A String".into()));

    let text = tokenise("\"A \\\"String\"").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Text("A \"String".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Text("A \"String".into()));

    let text = tokenise("\"A *+-=: String\"").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Text("A *+-=: String".into()));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Text("A *+-=: String".into()));
}

#[test]
fn parse_atom_term() {
    let p = Constant("p".into());
    let q = Variable("Q".into());
    let x = Variable("X".into());
    let y = Variable("Y".into());
    let a = Constant("a".into());
    let b = Constant("b".into());

    let text = tokenise("p(X,a)").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Compound(Func, vec![p.clone(), x.clone(), a.clone()]));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Func, vec![p.clone(), x.clone(), a.clone()]));

    let text = tokenise("Q(b,Y)").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Compound(Func, vec![q.clone(), b.clone(), y.clone()]));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Func, vec![q.clone(), b.clone(), y.clone()]));
}

#[test]
fn parse_list_term() {
    let a = Constant("a".into());
    let b = Constant("b".into());
    let c = Constant("c".into());
    let t = Variable("T".into());
    let p = Constant("p".into());

    let text = tokenise("[a,b,c]").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(
        term,
        List(vec![a.clone(), b.clone(), c.clone()], Box::new(EmptyList))
    );
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(
        term,
        List(vec![a.clone(), b.clone(), c.clone()], Box::new(EmptyList))
    );

    let text = tokenise("[a,b,c|[]]").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(
        term,
        List(vec![a.clone(), b.clone(), c.clone()], Box::new(EmptyList))
    );
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(
        term,
        List(vec![a.clone(), b.clone(), c.clone()], Box::new(EmptyList))
    );

    let text = tokenise("[a|T]").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, List(vec![a.clone()], Box::new(t.clone())));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, List(vec![a.clone()], Box::new(t.clone())));

    let text = tokenise("[a,[b,c]]").unwrap();
    let sub_list = List(vec![b.clone(), c.clone()], Box::new(EmptyList));
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(
        term,
        List(vec![a.clone(), sub_list.clone()], Box::new(EmptyList))
    );
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(
        term,
        List(vec![a.clone(), sub_list.clone()], Box::new(EmptyList))
    );

    let text = tokenise("p([a,[b,c|T]])").unwrap();
    let sub_list = List(vec![b.clone(), c.clone()], Box::new(t.clone()));
    let list = List(vec![a.clone(), sub_list.clone()], Box::new(EmptyList));
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Compound(Func, vec![p.clone(), list.clone()]));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Func, vec![p.clone(), list]));

    let text = tokenise("[]").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, EmptyList);
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, EmptyList);
}

#[test]
fn parse_set_term() {
    let a = Constant("a".into());
    let b = Constant("b".into());
    let c = Constant("c".into());
    let p = Constant("p".into());

    let abc = Compound(Set, vec![a.clone(), b.clone(), c.clone()]);

    let text = tokenise("{a,b,c}").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, abc.clone());
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, abc.clone());

    let text = tokenise("p({a,b,c})").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Compound(Func, vec![p.clone(), abc.clone()]));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Func, vec![p.clone(), abc.clone()]));

    let text = tokenise("{a,{b,c}}").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(
        term,
        Compound(
            Set,
            vec![a.clone(), Compound(Set, vec![b.clone(), c.clone()])]
        )
    );
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(
        term,
        Compound(
            Set,
            vec![a.clone(), Compound(Set, vec![b.clone(), c.clone()])]
        )
    );

    let text = tokenise("{a,{}}").unwrap();
    let term = TokenStream::new(text.clone()).parse_term().unwrap();
    assert_eq!(term, Compound(Set, vec![a.clone(), EmptySet]));
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Set, vec![a.clone(), EmptySet]));
}

#[test]
fn parse_tuple() {
    let a = Constant("a".into());
    let b = Constant("b".into());
    let c = Constant("c".into());
    let p = Constant("p".into());

    let abc = Compound(Tup, vec![a.clone(), b.clone(), c.clone()]);
    let bc = Compound(Tup, vec![b.clone(), c.clone()]);

    let text = tokenise("(a,b,c)").unwrap();
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, abc.clone());

    let text = tokenise("(a,(b,c))").unwrap();
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Tup, vec![a.clone(), bc.clone()]));

    //This test fails
    let text = tokenise("(a,())").unwrap();
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Tup, vec![a.clone(), Compound(Tup, vec![])]));

    let text = tokenise("p((a,b,c))").unwrap();
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(term, Compound(Func, vec![p, abc.clone()]));
}

// TODO: Improve error messaging for unclosed compound terms
#[test]
fn unclosed_atom() {
    let mut tokens = TokenStream::new(tokenise("p(X,Y").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("p(X,Y.").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }

    let mut tokens = TokenStream::new(tokenise("p(X,(Y)").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("p(X,(Y).").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }
}

#[test]
fn unclosed_list() {
    let mut tokens = TokenStream::new(tokenise("[X,Y").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("[X,Y.").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }

    let mut tokens = TokenStream::new(tokenise("[X,[Y]").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("[X,[Y].").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }
}

#[test]
fn unclosed_set() {
    let mut tokens = TokenStream::new(tokenise("{X,Y").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("{X,Y.").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }

    let mut tokens = TokenStream::new(tokenise("{X,{Y}").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("{X,{Y}.").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }
}

#[test]
fn unclosed_tuple() {
    let mut tokens = TokenStream::new(tokenise("(X,Y").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("(X,Y.").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }

    let mut tokens = TokenStream::new(tokenise("(X,(Y)").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => assert!(matches!(message, ParserError::UnexpectedEof)),
    }

    let mut tokens = TokenStream::new(tokenise("(X,(Y).").unwrap());
    match tokens.parse_expression() {
        Ok(_) => panic!("Should have thrown error"),
        Err(message) => {
            assert!(matches!(message, ParserError::UnexpectedToken { token } if token == "."))
        }
    }
}

#[test]
fn infix_order() {
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let one = Int(1);
    let two = Int(2);
    let three = Int(3);
    let one_and_half = Float(1.5);
    let plus = Constant("+".into());
    let _minus = Constant("-".into());
    let divide = Constant("/".into());
    let _times = Constant("*".into());
    let power = Constant("**".into());
    let eqauls = Constant("=:=".into());

    let text = tokenise("X =:= 1 + 2 / 1.5**3").unwrap();
    let term = TokenStream::new(text).parse_expression().unwrap();
    assert_eq!(
        term,
        Compound(
            Func,
            vec![
                eqauls,
                x.clone(),
                Compound(
                    Func,
                    vec![
                        plus.clone(),
                        one.clone(),
                        Compound(
                            Func,
                            vec![
                                divide.clone(),
                                two.clone(),
                                Compound(
                                    Func,
                                    vec![power.clone(), one_and_half.clone(), three.clone()]
                                )
                            ]
                        )
                    ]
                )
            ]
        )
    );
}

#[test]
fn grouped_expression() {
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let one = Int(1);
    let two = Int(2);
    let three = Int(3);
    let one_and_half = Float(1.5);
    let plus = Constant("+".into());
    let _minus = Constant("-".into());
    let divide = Constant("/".into());
    let _times = Constant("*".into());
    let power = Constant("**".into());
    let equals = Constant("=:=".into());

    let text = tokenise("X =:= 1 + (2 / 1.5)**3").unwrap();
    let term = TokenStream::new(text).parse_expression().unwrap();

    assert_eq!(
        term,
        Compound(
            Func,
            vec![
                equals,
                x,
                Compound(
                    Func,
                    vec![
                        plus,
                        one,
                        Compound(
                            Func,
                            vec![
                                power,
                                Compound(Func, vec![divide, two, one_and_half]),
                                three
                            ]
                        )
                    ]
                )
            ]
        )
    );
}

#[test]
fn tuple_or_grouped_expression() {
    let x = Variable("X".into());
    let y = Variable("Y".into());
    let a = Constant("a".into());
    let one = Int(1);
    let two = Int(2);
    let three = Int(3);
    let one_and_half = Float(1.5);
    let plus = Constant("+".into());
    let _minus = Constant("-".into());
    let divide = Constant("/".into());
    let _times = Constant("*".into());
    let power = Constant("**".into());
    let equals = Constant("=:=".into());

    let text = tokenise("(a,X =:= 1 + (2 / 1.5)**(3,Y))").unwrap();
    let term = TokenStream::new(text).parse_expression().unwrap();

    assert_eq!(
        term,
        Compound(
            Tup,
            vec![
                a,
                Compound(
                    Func,
                    vec![
                        equals,
                        x,
                        Compound(
                            Func,
                            vec![
                                plus,
                                one,
                                Compound(
                                    Func,
                                    vec![
                                        power,
                                        Compound(Func, vec![divide, two, one_and_half]),
                                        Compound(Tup, vec![three, y])
                                    ]
                                )
                            ]
                        )
                    ]
                )
            ]
        )
    );
}

#[test]
fn parse_rule() {
    let mut token_stream = TokenStream::new(tokenise("gt1(X):-X>1.").unwrap());
    let clause = token_stream.parse_clause().unwrap().unwrap();
    let head = Compound(Func, vec![Constant("gt1".into()), Variable("X".into())]);
    let body = Compound(
        Func,
        vec![Constant(">".into()), Variable("X".into()), Int(1)],
    );

    assert_eq!(clause, TreeClause::Rule(vec![head, body]));
    // assert_eq!(token_stream.parse_clause().unwrap(),None);
}

#[test]
fn parse_fact() {
    let mut token_stream = TokenStream::new(tokenise("man(plato).").unwrap());
    let clause = token_stream.parse_clause().unwrap().unwrap();
    let head = Compound(Func, vec![Constant("man".into()), Constant("plato".into())]);

    assert_eq!(clause, TreeClause::Fact(head));
    assert_eq!(token_stream.parse_clause().unwrap(), None);
}

#[test]
fn parse_meta_rule() {
    let mut token_stream = TokenStream::new(tokenise("P(X,Y):-Q(X,Y),{P,Q}.").unwrap());
    let clause = token_stream.parse_clause().unwrap().unwrap();
    let head = Compound(
        Func,
        vec![
            Variable("P".into()),
            Variable("X".into()),
            Variable("Y".into()),
        ],
    );
    let body = Compound(
        Func,
        vec![
            Variable("Q".into()),
            Variable("X".into()),
            Variable("Y".into()),
        ],
    );
    let meta_data = Compound(Set, vec![Variable("P".into()), Variable("Q".into())]);

    assert_eq!(clause, TreeClause::MetaRule(vec![head, body, meta_data]));
    assert_eq!(token_stream.parse_clause().unwrap(), None);
}

#[test]
fn parse_meta_rule_with_unconstrained_list() {
    // {El},[Q1,Q2] — El is constrained, Q1 and Q2 are unconstrained
    let mut token_stream =
        TokenStream::new(tokenise("edge(El,Q1,Q2):-q(Q1),q(Q2),{El},[Q1,Q2].").unwrap());
    let clause = token_stream.parse_clause().unwrap().unwrap();
    let head = Compound(
        Func,
        vec![
            Constant("edge".into()),
            Variable("El".into()),
            Variable("Q1".into()),
            Variable("Q2".into()),
        ],
    );
    let body1 = Compound(Func, vec![Constant("q".into()), Variable("Q1".into())]);
    let body2 = Compound(Func, vec![Constant("q".into()), Variable("Q2".into())]);
    let constrained = Compound(Set, vec![Variable("El".into())]);
    let unconstrained = List(
        vec![Variable("Q1".into()), Variable("Q2".into())],
        Box::new(EmptyList),
    );

    assert_eq!(
        clause,
        TreeClause::MetaRule(vec![head, body1, body2, constrained, unconstrained])
    );
    assert_eq!(token_stream.parse_clause().unwrap(), None);
}

#[test]
fn parse_meta_rule_list_only() {
    // [Q1,Q2] only — no constrained variables
    let mut token_stream =
        TokenStream::new(tokenise("edge(El,Q1,Q2):-q(Q1),q(Q2),[El,Q1,Q2].").unwrap());
    let clause = token_stream.parse_clause().unwrap().unwrap();
    let head = Compound(
        Func,
        vec![
            Constant("edge".into()),
            Variable("El".into()),
            Variable("Q1".into()),
            Variable("Q2".into()),
        ],
    );
    let body1 = Compound(Func, vec![Constant("q".into()), Variable("Q1".into())]);
    let body2 = Compound(Func, vec![Constant("q".into()), Variable("Q2".into())]);
    let unconstrained = List(
        vec![
            Variable("El".into()),
            Variable("Q1".into()),
            Variable("Q2".into()),
        ],
        Box::new(EmptyList),
    );

    assert_eq!(
        clause,
        TreeClause::MetaRule(vec![head, body1, body2, unconstrained])
    );
    assert_eq!(token_stream.parse_clause().unwrap(), None);
}

#[test]
fn parse_meta_fact() {
    let mut token_stream = TokenStream::new(tokenise("Map([],[],X),{Map}.").unwrap());
    let clause = token_stream.parse_clause().unwrap().unwrap();
    let head = Compound(
        Func,
        vec![
            Variable("Map".into()),
            EmptyList,
            EmptyList,
            Variable("X".into()),
        ],
    );
    let meta_data = Compound(Set, vec![Variable("Map".into())]);

    assert_eq!(clause, TreeClause::MetaFact(head, meta_data));
    assert_eq!(token_stream.parse_clause().unwrap(), None);
}

#[test]
fn parse_directive() {
    let mut token_stream = TokenStream::new(tokenise("test(a),goal([_|T],1).").unwrap());
    let clause = token_stream.parse_goals().unwrap();
    let body = Compound(Func, vec![Constant("test".into()), Constant("a".into())]);
    let body2 = Compound(
        Func,
        vec![
            Constant("goal".into()),
            List(vec![AnonVar], Box::new(Variable("T".into()))),
            Int(1),
        ],
    );

    assert_eq!(clause, vec![body, body2]);
    assert_eq!(token_stream.parse_clause().unwrap(), None);
}

#[test]
fn parse_all_clauses() {
    let text = "gt1(X):-X>1.\nman(plato).\nP(X,Y):-\n\tQ(X,Y),\n\t{P,Q}.".to_string();
    let mut token_stream = TokenStream::new(tokenise(text).unwrap());
    let clauses = token_stream.parse_all().unwrap();

    let head = Compound(Func, vec![Constant("gt1".into()), Variable("X".into())]);
    let body = Compound(
        Func,
        vec![Constant(">".into()), Variable("X".into()), Int(1)],
    );
    assert_eq!(clauses[0], TreeClause::Rule(vec![head, body]));

    let head = Compound(Func, vec![Constant("man".into()), Constant("plato".into())]);
    assert_eq!(clauses[1], TreeClause::Fact(head));

    let head = Compound(
        Func,
        vec![
            Variable("P".into()),
            Variable("X".into()),
            Variable("Y".into()),
        ],
    );
    let body = Compound(
        Func,
        vec![
            Variable("Q".into()),
            Variable("X".into()),
            Variable("Y".into()),
        ],
    );
    let meta_data = Compound(Set, vec![Variable("P".into()), Variable("Q".into())]);
    assert_eq!(
        clauses[2],
        TreeClause::MetaRule(vec![head, body, meta_data])
    );
}
