// Regression tests use only the unmodified pin. The same scenarios run through Pair in diff.rs.
mod host;
mod scenarios;

mod trial {
    use crate::host::{say::*, *};
    use malachitebft_core_driver::{Driver, Error, Input, Output, ThresholdParams};

    pub type Subject = Driver<Ctx>;
    pub fn new(me: N) -> Subject { Driver::new(Ctx, H, four(), me, ThresholdParams::default()) }
    pub fn view(d: &Subject) -> &Subject { d }
    pub fn process(d: &mut Subject, i: Input<Ctx>) -> Result<Vec<Output<Ctx>>, Error<Ctx>> { d.process(i) }
    // Compare explicit fractions with the named upstream constants and exact integer products.
    pub fn threshold(n: u64, total: u64, least: u64) -> (u64, bool, bool) {
        let p = malachitebft_core_types::ThresholdParam::new(n, 3);
        (p.min_expected(total), p.is_met(least - 1, total), p.is_met(least, total))
    }
}

fn main() {
    scenarios::run();
    println!("All 13 upstream regression groups passed.");
}
