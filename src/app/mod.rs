//! The engine: its configuration, how it is built and how it is run.

mod app_state;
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
