use super::App;
use crate::{ParallelConfig, ResolutionConfig};

#[test]
fn app_resolution_updates_the_configuration_so_far() {
    let app = App::default()
        .resolution(|resolution| resolution.max_depth(7))
        .resolution(|resolution| resolution.max_clause(2));
    assert_eq!(
        (app.resolution.max_depth, app.resolution.max_clause),
        (7, 2)
    );
    // The rest is as it was.
    assert_eq!(app.resolution.debug, ResolutionConfig::default().debug);
}

#[test]
fn app_parallel_updates_the_settings_so_far() {
    // From the defaults when none are set, which also turns it on.
    let app = App::default().parallel(|parallel| parallel.pos_noise(1));
    let parallel = app.parallel.expect("parallel learning is on");
    assert_eq!(parallel.pos_noise, 1);
    assert_eq!(
        parallel.hypothesis_count,
        ParallelConfig::default().hypothesis_count
    );

    // A second call builds on the first.
    let app = App::default()
        .parallel(|parallel| parallel.pos_noise(1))
        .parallel(|parallel| parallel.neg_noise(2));
    let parallel = app.parallel.unwrap();
    assert_eq!((parallel.pos_noise, parallel.neg_noise), (1, 2));
}

#[test]
fn loading_a_module_twice_is_an_error() {
    use crate::{predicate_modules::MATHS, Error};

    // `App::default` has already loaded it.
    let result = App::default().load_module(&MATHS);
    assert!(
        matches!(result, Err(Error::Module(_))),
        "MATHS loaded twice"
    );
    assert!(App::new().load_module(&MATHS).is_ok());
}

#[test]
fn source_with_no_clauses_loads() {
    for code in ["", "\n", "% only a comment", "/* only a comment */"] {
        assert!(App::default().load_code(code).is_ok(), "{code:?}");
    }
}

#[test]
fn an_unknown_body_predicate_is_an_error() {
    use crate::Error;

    let app = || App::default().load_code("q(a).").unwrap();
    assert!(app().add_body_predicates(["q/1"]).is_ok());
    for unknown in ["missing/1", "q/2"] {
        let Err(Error::BodyPred(message)) = app().add_body_predicates([unknown]) else {
            panic!("{unknown} is not defined");
        };
        assert!(message.contains(unknown), "{message}");
    }
}

#[test]
fn a_clause_with_as_many_variables_as_inline_registers_resolves() {
    let app = App::default()
        .load_code(
            "p(1,2,3,4,5,6,7,8).\n\
             q(A,B,C,D,E,F,G,H):-p(A,B,C,D,E,F,G,H).",
        )
        .unwrap();
    let solutions: Vec<_> = app.query_session("q(1,2,3,4,5,6,7,X).").unwrap().collect();
    assert_eq!(solutions.len(), 1);
    assert_eq!(solutions[0].bindings[0].1, "8");
    assert_eq!(app.query_session("q(1,2,3,4,5,6,7,9).").unwrap().count(), 0);
}

mod run_parallel_error_tests {
    use super::App;
    use crate::Error;

    fn learner(examples: (&[&str], &[&str])) -> App {
        App::default()
            .load_code("q(a).\nP(X):-Q(X),{P,Q}.")
            .unwrap()
            .examples(examples)
            .unwrap()
            .parallel(|parallel| parallel)
    }

    #[test]
    fn no_examples() {
        let result = App::default().run_parallel();
        assert!(matches!(result, Err(Error::Query(_))), "{result:?}");
    }

    #[test]
    fn an_example_with_a_variable() {
        for examples in [(&["p(X)"][..], &[][..]), (&["p(a)"], &["p(Y)"])] {
            let Err(Error::Example(message)) = learner(examples).run_parallel() else {
                panic!("{examples:?} are not ground");
            };
            assert!(message.contains("variable"), "{message}");
        }
    }

    #[test]
    fn an_example_set_without_being_checked() {
        let mut app = learner((&["p(a)"], &[]));
        app.examples.as_mut().unwrap().pos = vec!["p(a".into()];
        let result = app.run_parallel();
        assert!(matches!(result, Err(Error::Example(_))), "{result:?}");
    }

    #[test]
    fn more_clauses_than_the_learner_supports() {
        let mut app =
            learner((&["p(a)"], &[])).resolution(|resolution| resolution.max_clause(1000));
        let Err(Error::Setting(message)) = app.run_parallel() else {
            panic!("max_clause is over the limit");
        };
        assert!(message.contains("max_clause"), "{message}");
    }
}
