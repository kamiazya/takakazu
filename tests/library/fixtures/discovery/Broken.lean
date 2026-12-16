/-! A fixture of `tests/library/discovery-test.sh` (see `Good.lean`): a module that no module
imports and that does not compile. -/
namespace Evidentc.DiscoveryFixture

theorem fixture_broken : 1 = 2 := rfl

end Evidentc.DiscoveryFixture
