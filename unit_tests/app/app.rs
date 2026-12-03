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
        parallel.final_h_count,
        ParallelConfig::default().final_h_count
    );

    // A second call builds on the first.
    let app = App::default()
        .parallel(|parallel| parallel.pos_noise(1))
        .parallel(|parallel| parallel.neg_noise(2));
    let parallel = app.parallel.unwrap();
    assert_eq!((parallel.pos_noise, parallel.neg_noise), (1, 2));
}
