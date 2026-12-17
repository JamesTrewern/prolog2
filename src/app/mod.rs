//! The engine: its configuration, how it is built and how it is run.

// `app::app` keeps `App` in a file of its own name.
mod app_state;
#[allow(clippy::module_inception)]
mod builder;
mod config;
mod run;
mod symbol_db;

pub use app_state::AppState;
pub use builder::App;
pub use config::{
    BodyPred, Config, ExampleSource, Examples, ParallelConfig, ResolutionConfig, TryIntoBodyPred,
};
pub use run::{QuerySession, Solution};
pub use symbol_db::SymbolDB;
