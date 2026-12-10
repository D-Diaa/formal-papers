module

public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.AdaptiveEve
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BMFail
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BMFailBound
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BMState
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BMTruncated
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BarakMahmoody
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BipartiteGraph
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.HeavyQuery
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.MerklePuzzles
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.Model
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.OneRoundAttack
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.OracleLog
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.Witnesses

/-!
# Impagliazzo–Rudich '89 / Barak–Mahmoody '09: Black-Box Separation of Key Agreement in the ROM

This hub module re-exports the complete formalization of the black-box separation between
key agreement and random oracles (Impagliazzo–Rudich '89), the optimal quadratic attack
(Barak–Mahmoody '09 Theorem 1.1), the matching optimality witness via Merkle's puzzles
(Merkle '78), and concrete non-vacuity witnesses:

- `OracleLog`: Random-oracle query logs, intrinsic oracle-free weights, disjoint-log
  factorization (`roAgreesLog_prod_factorization`), and `HasIntersection`.
- `Model`: Interactive ROM key-agreement model (`ROMKeyAgreement`, `IsSeminormal`), bridge to
  `Cslib.Crypto.KeyExchange`, exact disjoint-run factorization (`posterior_eq_prod_on_disjoint`),
  and key-recovery inequality (`eve_key_recovery_ge`).
- `AdaptiveEve`: Deterministic adaptive eavesdropper framework, query-bounded truncation
  (`eveTruncatedOracleComp_isQueryBounded`), potential-function submartingale, and single-phase
  Impagliazzo–Rudich stopping-time lemma.
- `HeavyQuery`: `heavyQueryEve δ`, expected query bound `≤ q / δ`
  (`heavyQueryEve_expected_queries_le`, `heavyQueryEve_expected_queries_quad`), Markov tail
  truncation loss, and unconditional independent-intersection bound.
- `OneRoundAttack`: Direct one-round `IdenticalUntilBad` attack
  (`heavyQueryEve_oneRound_success_ge`, `heavyQueryEve_oneRound_truncated_attack`).
- `BipartiteGraph`: Weighted bipartite minimum-degree and conditioning lemmas
  (`bmGraph_minDegree_ge`, `bmGraph_query_cond_left_le`, `bmGraph_query_cond_right_le`,
  `bmGraph_dist_filter_le`) and oracle-independent first-query law
  (`roRunLog_hit_toReal_of_isQueryBounded_one`).
- `BMState` & `BMTruncated`: Stop-on-red heavy-query eavesdropper `bmHeavyQueryEve`, expected
  query bound `≤ 2 * q / δ` (`bmHeavyQueryEve_expected_queries_le`), and strict
  `ProbOracleComp.IsQueryBounded` realization `bmTruncatedOracleComp`.
- `BMFail`, `BMFailBound`, & `BarakMahmoody`: Arbitrary-round Barak–Mahmoody '09 Theorem 1.1
  (`bmHeavyQueryEve_abort_le`, `bmHeavyQueryEve_fail_le`, `barakMahmoody_success_ge`,
  `barakMahmoody_attack`, `barakMahmoody_attack_of_pos`).
- `MerklePuzzles`: Merkle's puzzles protocol, agreement `≥ 1 - (1 - 1 / N) ^ (q ^ 2) ≥ 1 / 2`,
  `t / N` Eve query resistance (`merklePuzzles_eve_hit_le`, `merklePuzzles_eve_distinguish_le`),
  and concrete witness `merklePuzzles_concrete_16_4`.
- `Witnesses`: Concrete 1-round seminormal protocol `concreteOneRoundROKA` (`agreementProb = 1`)
  with non-trivial attack bounds strictly exceeding `1 / 2`.

## References

- R. C. Merkle, *Secure communications over insecure channels*, Communications of the ACM,
  21(4):294–299, 1978, doi:10.1145/359460.359473, OpenAlex:W2047925852.
- R. Impagliazzo and S. Rudich, *Limits on the provable consequences of one-way permutations*,
  STOC 1989, pp. 44–61, doi:10.1145/73007.73012, OpenAlex:W2004881597.
- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/
