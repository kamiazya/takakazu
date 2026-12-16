/-! A fixture of `tests/library/discovery-test.sh` (see `Good.lean`): a theorem that depends on
an axiom outside the allowed set, in a module that no module imports. -/
namespace Evidentc.DiscoveryFixture

axiom fixture_unsound : False

theorem fixture_from_unsound : 1 = 2 := fixture_unsound.elim

end Evidentc.DiscoveryFixture
