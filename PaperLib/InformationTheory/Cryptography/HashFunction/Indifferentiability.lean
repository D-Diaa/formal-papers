module

public import PaperLib.InformationTheory.Cryptography.HashFunction.Indifferentiability.Basic
public import PaperLib.InformationTheory.Cryptography.HashFunction.Indifferentiability.PlainMD
public import PaperLib.InformationTheory.Cryptography.HashFunction.Indifferentiability.PrefixFreeMD
public import PaperLib.InformationTheory.Cryptography.HashFunction.Indifferentiability.Sponge

import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Indifferentiability of Prefix-Free Merkle–Damgård and the Sponge Construction

This hub module re-exports the complete formalization of:

1. **MRH '04 Indifferentiability Framework & Composition** (`Indifferentiability.Basic`):
   `IndiffSpec`, stateful `IndiffSimulator`, `indiffRealGame`, `indiffIdealGame`,
   `indiffAdvantage`, and the single-stage composition theorem `indiff_composition`.
2. **CDMP '05 Theorem 1 — Plain Merkle–Damgård Length-Extension Attack**
   (`Indifferentiability.PlainMD`): randomized distinguisher `mdIndiffLenExtDistinguisher`
   sampling `m₁ ← U_B` uniformly and universal lower bound `plainMD_not_indifferentiable`
   (`1 - qS / |B| - 1 / |H|`) against every `qS`-query simulator.
3. **CDMP '05 Theorem 2 — Prefix-Free Merkle–Damgård Indifferentiability**
   (`Indifferentiability.PrefixFreeMD`): tree-tracking simulator `simPrefixFreeMD`, bound
   `Q² / |H|` (`prefixFreeMD_indifferentiable`), and concrete `stopBitEncode` instantiation
   (`prefixFreeMD_stopBitEncode_indifferentiable`).
4. **BDPVA '08 Theorems 1 & 2 — Sponge Indifferentiability** (`Indifferentiability.Sponge`):
   capacity-tree simulators `simSpongeRF` and `simSpongeRP` over non-prefix-free `IsSpongePadding`
   (instantiated with `pad10star`), proving `Q² / |C|` (`spongeRF_indifferentiable`) and
   `Q² / |C| + Q (Q - 1) / (2 |R| |C|)` (`spongeRP_indifferentiable`).

It also provides concrete non-vacuous parameter witnesses (`witness_plainMD_attack_b8_n8`,
`witness_sponge_r4_c8_Q4`, `witness_spongeRP_r4_c8_Q4`, and
`witness_prefixFreeMD_stopBit_b8_n8_Q4`).

## References

* [U. M. Maurer, R. Renner, C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle Methodology*, TCC 2004, LNCS 2951, pp. 21–39].
* [J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, *Merkle–Damgård Revisited: How to Construct a
  Hash Function*, CRYPTO 2005, LNCS 3621, pp. 430–448].
* [G. Bertoni, J. Daemen, M. Peeters, G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*, EUROCRYPT 2008, LNCS 4965, pp. 181–197].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.HashFunction

open Cslib Cslib.OracleComp Cslib.Crypto.PRF Cslib.RandomPermutation

private theorem indiff_card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete CDMP '05 Theorem 1 witness: on 8-bit blocks and 8-bit chaining values (`|B| = |H| =
256`), every simulator making at most `qS = 10` random-oracle queries suffers distinguishing
advantage at least `1 - 11 / 256 > 1 / 2` against `mdIndiffLenExtDistinguisher`. -/
theorem witness_plainMD_attack_b8_n8
    (S : IndiffSimulator (List (BitString 8)) (BitString 8)
      (BitString 8 × BitString 8) (BitString 8))
    (hS : S.QueryBounded 10) :
    (1 : ℝ) - 11 / 256 ≤
        indiffAdvantage (mdIter (0 : BitString 8))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) S
          (mdIndiffLenExtDistinguisher (0 : BitString 8)) ∧
      (1 : ℝ) / 2 <
        indiffAdvantage (mdIter (0 : BitString 8))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) S
          (mdIndiffLenExtDistinguisher (0 : BitString 8)) := by
  have h := plainMD_not_indifferentiable (0 : BitString 8) (0 : BitString 8) S 10 hS
  rw [indiff_card_bitString] at h
  norm_num at h
  exact ⟨by linarith, by linarith⟩

/-- Concrete BDPVA '08 Theorem 1 witness: Sponge RF with `pad10star`, rate `r = 4`, capacity
`c = 8` (`2^c = 256`), 2-block squeeze (`k = 1`), and budget `Q = 4` has indifferentiability
advantage at most `16 / 256 = 1 / 16 < 1`. -/
theorem witness_sponge_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRFCost (spongePad10Star 4) 1) 4) :
    indiffAdvantage (spongeRFConstruction (spongePad10Star 4) 1)
      (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
      (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
      (simSpongeRF 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 ∧
      ((1 : ℝ) / 16 < 1) := by
  have h := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  rw [indiff_card_bitString] at h
  norm_num at h
  exact ⟨h, by norm_num⟩

/-- Concrete BDPVA '08 Theorem 2 witness: Sponge RP over an invertible random permutation on
`BitString 4 × BitString 8` (`r = 4`, `c = 8`) with `pad10star`, 2-block squeeze (`k = 1`), and
budget `Q = 4` has indifferentiability advantage at most `1 / 16 + 3 / 2048 < 1`. -/
theorem witness_spongeRP_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRPCost (spongePad10Star 4) 1) 4) :
    indiffAdvantage (spongeRPConstruction (spongePad10Star 4) 1)
      (indiffEagerUniformPerm (BitString 4 × BitString 8))
      (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
      (simSpongeRP 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 + 3 / 2048 ∧
      ((1 : ℝ) / 16 + 3 / 2048 < 1) := by
  have h := spongeRP_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  rw [indiff_card_bitString, indiff_card_bitString] at h
  norm_num at h
  exact ⟨by linarith, by norm_num⟩

/-- Concrete CDMP '05 Theorem 2 witness: prefix-free Merkle–Damgård with `stopBitEncode` on
7-bit payload blocks (8-bit encoded blocks), 8-bit chaining values (`|H| = 256`), and budget
`qH = 1`, `L = 2`, `qF = 2` (`Q = 4`) has indifferentiability advantage at most `1 / 16 < 1`. -/
theorem witness_prefixFreeMD_stopBit_b8_n8_Q4
    (D : IndiffDistinguisher {m : List (BitString 7) // m ≠ []} (BitString 8)
      (BitString 8 × BitString 8) (BitString 8))
    (hH : IsCostBounded mdIndiffCountH D 1)
    (hLen : QueriesSatisfy (mdIndiffPayloadLenLe 2) D)
    (hF : IsCostBounded mdIndiffCountP D 2) :
    indiffAdvantage
      (prefixFreeMDConstruction (0 : BitString 8)
        (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.1))
      (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
      (indiffLazyUniformRO {m : List (BitString 7) // m ≠ []} (BitString 8))
      (simPrefixFreeMD (0 : BitString 8) stopBitDecode) D ≤ 1 / 16 ∧
      ((1 : ℝ) / 16 < 1) := by
  have h := prefixFreeMD_stopBitEncode_indifferentiable (n := 7) (0 : BitString 8) D 1 2 2
    hH hLen hF
  rw [indiff_card_bitString] at h
  norm_num at h
  exact ⟨h, by norm_num⟩

end PaperLib.InformationTheory.Cryptography.HashFunction
