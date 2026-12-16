/-! A fixture of `tests/library/discovery-test.sh`, copied into a scratch copy of the repository
as `Evidentc/DiscoveryFixture/Good.lean`; it is never part of the library. No module imports it,
not even the root module `Evidentc`. -/
namespace Evidentc.DiscoveryFixture

theorem fixture_discovered : 2 + 2 = 4 := rfl

end Evidentc.DiscoveryFixture
