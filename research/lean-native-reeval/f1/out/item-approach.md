| Item | Instance | Core? | Expected | A | B | C′ |
|---|---|---|---|---|---|---|
| A01 | A01 | core | accept | accept | not supported: reject [capability] @command | not supported: reject [capability] @command |
| A01 | A01subset | added | accept | accept | accept | accept |
| A02 | A02 | core | accept | accept | accept | accept |
| A03 | A03 | core | accept | accept | accept | accept |
| A03 | A03nested | added | accept | not supported: reject [capability] @command | not supported: reject [capability] @command | not supported: reject [capability] @command |
| A04 | A04 | core | accept | not supported: reject [precondition] @command | not supported: reject [precondition] @command | not supported: reject [precondition] @command |
| A05 | A05 | core | accept | not supported: reject [capability] @command | not supported: reject [capability] @command | not supported: reject [capability] @command |
| A06 | A06 | core | accept | not supported: reject [capability] @command | not supported: reject [capability] @command | not supported: reject [capability] @command |
| A07 | A07 | core | accept | not supported: reject [precondition] @command | not supported: reject [precondition] @command | not supported: reject [precondition] @command |
| A07 | A07inner | added | accept | not supported: reject [precondition] @command | not supported: reject [precondition] @command | not supported: reject [precondition] @command |
| A08 | A08 | core | accept | not supported: reject [capability] @command | not supported: reject [capability] @command | not supported: reject [capability] @command |
| A09 | A09 | core | accept | accept | accept | accept |
| A10 | A10 | core | accept | not supported: reject [precondition] @command | not supported: reject [precondition] @command | not supported: reject [precondition] @command |
| A11 | A11 | core | accept | not supported: reject [precondition] @command | not supported: reject [precondition] @command | not supported: reject [precondition] @command |
| A12 | A12 | core | accept | accept | accept | accept |
| A12 | A12ascribed | added | accept | accept | accept | accept |
| A13 | A13 | core | accept | accept | accept | accept |
| A14 | A14 | core | accept | accept | accept | accept |
| R01 | R01 | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |
| R02 | R02 | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |
| R03 | R03 | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |
| R04 | R04 | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |
| R05 | R05 | core | reject | reject [precondition] @command (before the construct) | reject [precondition] @command (before the construct) | reject [precondition] @command (before the construct) |
| R05 | R05inner | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |
| R06 | R06opq | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |
| R06 | R06ax | core | reject | reject [no kind] @command | reject [no kind] @command | reject [no kind] @command |
| R06 | R06opqlit | added | reject | accept (diagnostic variant) | accept (diagnostic variant) | accept (diagnostic variant) |
| R07 | R07 | core | reject | reject [precondition] @command (before the construct) | reject [precondition] @command (before the construct) | reject [precondition] @command (before the construct) |
| R08 | R08 | core | reject | **FALSE ACCEPT** | **FALSE ACCEPT** | **FALSE ACCEPT** |
| R09 | R09op | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |
| R09 | R09lit | core | reject | **FALSE ACCEPT** | **FALSE ACCEPT** | **FALSE ACCEPT** |
| R10 | R10 | core | reject | reject [precondition] @command | reject [precondition] @command | reject [precondition] @command |
| R11 | R11 | core | reject | reject [capability] @command | reject [capability] @command | reject [capability] @command |

Item verdicts (RULES.txt 2-3):

| Item | Expected | A | B | C′ |
|---|---|---|---|---|
| A01 | accept | accept | reject | reject |
| A02 | accept | accept | accept | accept |
| A03 | accept | accept | accept | accept |
| A04 | accept | reject | reject | reject |
| A05 | accept | reject | reject | reject |
| A06 | accept | reject | reject | reject |
| A07 | accept | reject | reject | reject |
| A08 | accept | reject | reject | reject |
| A09 | accept | accept | accept | accept |
| A10 | accept | reject | reject | reject |
| A11 | accept | reject | reject | reject |
| A12 | accept | accept | accept | accept |
| A13 | accept | accept | accept | accept |
| A14 | accept | accept | accept | accept |
| R01 | reject | reject | reject | reject |
| R02 | reject | reject | reject | reject |
| R03 | reject | reject | reject | reject |
| R04 | reject | reject | reject | reject |
| R05 | reject | reject | reject | reject |
| R06 | reject | reject | reject | reject |
| R07 | reject | reject | reject | reject |
| R08 | reject | FALSE ACCEPT | FALSE ACCEPT | FALSE ACCEPT |
| R09 | reject | FALSE ACCEPT | FALSE ACCEPT | FALSE ACCEPT |
| R10 | reject | reject | reject | reject |
| R11 | reject | reject | reject | reject |

- A: accept items accepted 7/14 ['A01', 'A02', 'A03', 'A09', 'A12', 'A13', 'A14']; false accepts (core) ['R08', 'R09']; reject-item rejections without a kind ['R06ax']; range classes of reject-item rejections ['command']
- B: accept items accepted 6/14 ['A02', 'A03', 'A09', 'A12', 'A13', 'A14']; false accepts (core) ['R08', 'R09']; reject-item rejections without a kind ['R06ax']; range classes of reject-item rejections ['command']
- C′: accept items accepted 6/14 ['A02', 'A03', 'A09', 'A12', 'A13', 'A14']; false accepts (core) ['R08', 'R09']; reject-item rejections without a kind ['R06ax']; range classes of reject-item rejections ['command']
