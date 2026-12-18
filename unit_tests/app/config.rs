mod example_tests {
    use super::super::{ExampleSource, Examples};
    use crate::Error;

    const POS_FILE: &str = "examples/colreg/pos/avoid.pl";
    const NEG_FILE: &str = "examples/colreg/neg/avoid.pl";

    fn from_json(pos: &str, neg: &str) -> serde_json::Result<Examples> {
        serde_json::from_str(&format!(r#"{{"pos":{pos},"neg":{neg}}}"#))
    }

    #[test]
    fn lists_are_taken_as_the_literals() {
        let examples = (["p(a)", "p(b)"], ["p(c)"]).into_examples().unwrap();
        assert_eq!(examples.pos, ["p(a)", "p(b)"]);
        assert_eq!(examples.neg, ["p(c)"]);

        // Slices, array references and vectors of any string type.
        let (pos, neg) = (vec!["p(a)".to_string()], ["p(c)"]);
        let examples = (pos.as_slice(), &neg).into_examples().unwrap();
        assert_eq!(examples.pos, pos);
        assert_eq!(examples.neg, ["p(c)"]);
        assert_eq!((pos.clone(), neg).into_examples().unwrap().pos, pos);
    }

    #[test]
    fn one_source_is_the_positives_alone() {
        let examples = ["p(a)", "p(b)"].into_examples().unwrap();
        assert_eq!(examples.pos, ["p(a)", "p(b)"]);
        assert!(examples.neg.is_empty());

        let examples = POS_FILE.into_examples().unwrap();
        assert!(!examples.pos.is_empty() && examples.neg.is_empty());
    }

    #[test]
    fn paths_load_what_the_config_file_loads() {
        let expected = from_json(&format!("{POS_FILE:?}"), &format!("{NEG_FILE:?}")).unwrap();
        assert!(!expected.pos.is_empty() && !expected.neg.is_empty());

        let examples = (POS_FILE, NEG_FILE).into_examples().unwrap();
        assert_eq!(
            (&examples.pos, &examples.neg),
            (&expected.pos, &expected.neg)
        );

        // Owned paths, and a path beside a list.
        let examples = (POS_FILE.to_string(), ["p(c)"]).into_examples().unwrap();
        assert_eq!(examples.pos, expected.pos);
        assert_eq!(examples.neg, ["p(c)"]);
    }

    /// However an example is written, it is kept as the literal alone.
    #[test]
    fn examples_are_normalised_to_the_literal() {
        let examples = (["p(a).", " p(b) .\n", "q(1.5)"], ["p(c)."])
            .into_examples()
            .unwrap();
        assert_eq!(examples.pos, ["p(a)", "p(b)", "q(1.5)"]);
        assert_eq!(examples.neg, ["p(c)"]);

        // From a config file and from a file of examples alike.
        let examples = from_json(r#"["p(a).", "p(b)"]"#, r#"[" p(c). "]"#).unwrap();
        assert_eq!(examples.pos, ["p(a)", "p(b)"]);
        assert_eq!(examples.neg, ["p(c)"]);
        let from_file = POS_FILE.into_examples().unwrap();
        assert!(from_file.pos.iter().all(|example| !example.ends_with('.')));

        // And when the struct is filled in by hand.
        let by_hand = Examples {
            pos: vec!["p(a).".into()],
            neg: vec![],
        };
        assert_eq!(by_hand.into_examples().unwrap().pos, ["p(a)"]);
    }

    #[test]
    fn what_is_not_one_literal_is_an_error() {
        for bad in ["p(a", "p(a), p(b)", "p(a). p(b)", "", "p(a) :- q(a)"] {
            let result = [bad].into_examples();
            assert!(
                matches!(result, Err(Error::Example(_))),
                "{bad:?} gave {result:?}"
            );
        }
        // The same from a config file.
        assert!(from_json(r#"["p(a"]"#, "[]").is_err());
    }

    #[test]
    fn a_missing_file_is_an_io_error_naming_it() {
        let error = "no/such/examples.pl".into_examples().unwrap_err();
        assert!(matches!(error, Error::IO(_)), "{error:?}");
        assert!(error.to_string().contains("no/such/examples.pl"));
    }

    #[test]
    fn a_pair_inside_a_pair_is_an_error() {
        let result = ((["p(a)"], ["p(b)"]), ["p(c)"]).into_examples();
        assert!(matches!(result, Err(Error::Example(_))));
    }
}

mod builder_tests {
    use super::super::{ParallelConfig, ResolutionConfig};

    #[test]
    fn each_resolution_field_has_a_builder() {
        let config = ResolutionConfig::default()
            .max_depth(7)
            .max_clause(2)
            .debug(true)
            .protect_inv_preds(false);
        assert_eq!((config.max_depth, config.max_clause), (7, 2));
        assert!(config.debug && !config.protect_inv_preds);
    }

    #[test]
    fn each_parallel_field_has_a_builder() {
        let parallel = ParallelConfig::default()
            .reduce(true)
            .tie_break_by_literals(true)
            .hypothesis_count(3)
            .neg_noise(2)
            .pos_noise(1);
        assert!(parallel.reduce && parallel.tie_break_by_literals);
        assert_eq!(
            (
                parallel.hypothesis_count,
                parallel.neg_noise,
                parallel.pos_noise
            ),
            (3, 2, 1)
        );
    }
}

mod unknown_key_tests {
    use super::super::Config;

    fn parse(resolution: &str, rest: &str) -> Result<Config, serde_json::Error> {
        serde_json::from_str(&format!(
            r#"{{"resolution":{resolution},"body_predicates":[],"files":[]{rest}}}"#
        ))
    }

    const RESOLUTION: &str = r#"{"max_depth":5,"max_clause":2}"#;

    #[test]
    fn a_config_of_known_keys_parses() {
        parse(
            RESOLUTION,
            r#","parallel":{"reduce":true},"examples":{"pos":[],"neg":[]}"#,
        )
        .expect("every key is known");
    }

    #[test]
    fn an_unknown_key_in_a_nested_block_is_an_error() {
        let cases = [
            (
                r#"{"max_depth":5,"max_clause":2,"protect_h_pred":false}"#,
                "",
                "protect_h_pred",
            ),
            (RESOLUTION, r#","parallel":{"reduse":true}"#, "reduse"),
            (
                RESOLUTION,
                r#","examples":{"pos":[],"neg":[],"negs":[]}"#,
                "negs",
            ),
        ];
        for (resolution, rest, key) in cases {
            let error = parse(resolution, rest).expect_err(key);
            assert!(error.to_string().contains(key), "{error}");
        }
    }
}
