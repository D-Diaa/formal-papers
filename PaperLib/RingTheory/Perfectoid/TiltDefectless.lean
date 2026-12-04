module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
-/

public import PaperLib.RingTheory.Perfectoid.TiltField
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.NumberTheory.Padics.Complex

import PaperLib.RingTheory.Perfectoid.FontaineTilt.TowerTransfer
import PaperLib.RingTheory.Perfectoid.FontaineTilt.WittUntilt
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Tilting Transfer of Defectlessness and Existence of Characteristic-Zero Untilts

This module proves unconditionally under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`) the two foundational pillars of Scholze–Wintenberger tilting theory on perfectoid
fields, together with structural tameness characterizations and hypothesis-sharpness witnesses:

1. **Defectlessness transfer under tilting** (`PerfectoidField.Tilt.isDefectless_of_isDefectless`,
   `PerfectoidField.Tilt.isDefectless_of_isDefectless_tilt`,
   `PerfectoidField.Tilt.isDefectless_iff`, and `PerfectoidField.Tilt.isTame_iff`):
   J.-P. Wintenberger (1983), *Ann. Sci. Éc. Norm. Supér.* (4) **16**(1), 59–89, Corollaire 3.3.4;
   P. Scholze (2012), *Publ. Math. Inst. Hautes Études Sci.* **116**(1), 245–313, Theorem 3.7;
   F. Jahnke and K. Kartas (2025), *J. Amer. Math. Soc.* **38**(4), 997–1047, Remark 6.2.5.
2. **Existence of characteristic-zero untilts** (`PerfectoidField.Tilt.exists_charZero_untilt`):
   P. Scholze (2012), *Publ. Math. Inst. Hautes Études Sci.* **116**(1), 245–313, Corollary 3.8
   and Proposition 3.17, proved via Fontaine's Witt-vector untilting construction
   `W(O_F) / ([ϖ♭] - p)` (`FontaineTilt.WittUntilt`).

## Main declarations

- **Structural lemmas, base cases & sharpness under standard Lean axioms**:
  - `PerfectoidField.isPDivisibleValueGroup_valuationSubring`: the valuation subring of any
    perfectoid field at `p` has a `p`-divisible value group.
  - `PerfectoidField.isTame_valuationSubring_iff_isDefectless`: the valuation subring of a
    perfectoid field is tame if and only if it is defectless.
  - `PerfectoidField.Tilt.isDefectless_tilt_iff_of_charP`: characteristic-`p` case of
    `Tilt.isDefectless_iff` via `Tilt.ringEquivOfCharP`.
  - `PerfectoidField.isDefectless_valuationSubring_padicComplex`: `(valuationSubring ℂ_[p])` is
    defectless.
  - `PerfectoidField.not_exists_ringEquiv_tilt_of_charZero`: in characteristic zero, `Tilt p K` and
    `K` are never ring-isomorphic (sharpness of characteristic `p` for `exists_charZero_untilt` and
    non-triviality of mixed-characteristic defectlessness transfer).
  - `PerfectoidField.not_isPerfectoidField_padic`: `ℚ_[p]` is not a perfectoid field (sharpness of
    the non-discreteness condition in `IsPerfectoidField`).
- **Scholze–Wintenberger tilting pillars & equivalences (`theorem`, `0` custom axioms)**:
  - `PerfectoidField.Tilt.isDefectless_of_isDefectless`
  - `PerfectoidField.Tilt.isDefectless_of_isDefectless_tilt`
  - `PerfectoidField.Tilt.exists_charZero_untilt`
  - `PerfectoidField.Tilt.isDefectless_iff`
  - `PerfectoidField.Tilt.isTame_iff`
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing TauCeti.Huber TauCeti.Perfectoid

namespace PerfectoidField

/-! ### 1. Unconditional Structural Lemmas, Base Cases, and Sharpness Witnesses -/

/-- Under standard Lean axioms, the valuation subring of every perfectoid field `K` at `p` has a
`p`-divisible value group. -/
theorem isPDivisibleValueGroup_valuationSubring (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring K).IsPDivisibleValueGroup p := by
  have hp : p.Prime := Fact.out
  intro g
  let A := valuationSubring K
  obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact Units.ne_zero g hx.symm
  obtain ⟨y, hy⟩ := IsPerfectoidField.exists_norm_pow_eq (p := p) x
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hp.ne_zero] at hy
    exact hx0 (norm_eq_zero.mp hy.symm)
  have hval : A.valuation (y ^ p) = A.valuation x := by
    rw [valuation_eq_valuation_iff, norm_pow]
    exact hy
  refine ⟨Units.mk0 (A.valuation y) ((A.valuation.ne_zero_iff).mpr hy0), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hval, hx]

/-- Under standard Lean axioms, every element of `valuationSubring K` in a perfectoid field at `p`
is a `p`-th power modulo `p` (`O_K / p` is semi-perfect). -/
theorem exists_dvd_sub_pow_valuationSubring (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (a : valuationSubring K) :
    ∃ b : valuationSubring K, (p : valuationSubring K) ∣ a - b ^ p := by
  let e := valuationSubringEquivPowerBounded K
  obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) (e a)
  refine ⟨e.symm y, ?_⟩
  obtain ⟨c, hc⟩ := hy
  refine ⟨e.symm c, ?_⟩
  apply e.injective
  rw [map_sub, map_pow, map_mul, map_natCast, e.apply_symm_apply, e.apply_symm_apply]
  exact hc

/-- Under standard Lean axioms, the valuation subring of a perfectoid field `K` at `p` is tame if
and only if it is defectless (since Henselianity, residue-field perfection, and `p`-divisibility of
the value group hold automatically for every perfectoid field). -/
theorem isTame_valuationSubring_iff_isDefectless (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring K).IsTame ↔ (valuationSubring K).IsDefectless := by
  constructor
  · exact fun h ↦ h.2.1
  · intro hdef
    have hchar : CharP (ResidueField (valuationSubring K)) p := charP_residueField p K
    refine ⟨henselianLocalRing_valuationSubring K, hdef, perfectField_residueField p K,
      fun q _ hq ↦ ?_⟩
    have hqp : p = q := CharP.eq (ResidueField (valuationSubring K)) hchar hq
    subst hqp
    exact isPDivisibleValueGroup_valuationSubring p K

/-- **Unconditional base case (`ℂ_[p]`)**: the valuation subring of `ℂ_[p]` is defectless under
standard Lean axioms because `ℂ_[p]` is algebraically closed. -/
theorem isDefectless_valuationSubring_padicComplex (p : ℕ) [Fact p.Prime] :
    (valuationSubring ℂ_[p]).IsDefectless :=
  ValuationSubring.isDefectless_of_isAlgClosed _

/-- **Hypothesis-sharpness witness (`CharZero` vs `CharP`)**: for any characteristic-zero
perfectoid field `K` at `p`, `Tilt p K` and `K` are NOT ring-isomorphic (`Tilt p K` has
characteristic `p` whereas `K` has characteristic `0`), showing both that `CharP F p` is essential
for `F` to be a tilt (`Tilt.exists_charZero_untilt`) and that mixed-characteristic defectlessness
transfer (`Tilt.isDefectless_iff`) cannot arise from a field isomorphism `Tilt p K ≃+* K`. -/
theorem not_exists_ringEquiv_tilt_of_charZero (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [CharZero K] :
    ¬ Nonempty (Tilt p K ≃+* K) := by
  rintro ⟨e⟩
  have hp0_tilt : (p : Tilt p K) = 0 := CharP.cast_eq_zero (Tilt p K) p
  have hp0_K : (p : K) = 0 := by
    have hmap := map_natCast e p
    rw [hp0_tilt, map_zero] at hmap
    exact hmap.symm
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp0_K

/-- **Hypothesis-sharpness witness (`ℚ_[p]` is not perfectoid)**: although `ℚ_[p]` is a complete
ultrametric field of mixed characteristic `(0, p)` whose residue field is perfect, its value group
is discrete (`ℤ`), so `¬ IsPerfectoidField p ℚ_[p]`. -/
theorem not_isPerfectoidField_padic (p : ℕ) [Fact p.Prime] :
    ¬ IsPerfectoidField p ℚ_[p] := by
  intro hperf
  have hp : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_gt1
  obtain ⟨x, hx1, hxp⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := ℚ_[p]) hp_gt1
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hx1
    exact ( by norm_num : ¬ (1 : ℝ) < 0 ) hx1
  have hnorm : ‖x‖ = (p : ℝ) ^ (-x.valuation) := Padic.norm_eq_zpow_neg_valuation hx0
  rw [hnorm] at hx1 hxp
  have hgt0 : (0 : ℤ) < -x.valuation := by
    by_contra! hle
    exact hx1.not_ge (zpow_le_one_of_nonpos₀ hp_gt1.le hle)
  have hge1 : (1 : ℤ) ≤ -x.valuation := hgt0
  have hge_p : (p : ℝ) ≤ (p : ℝ) ^ (-x.valuation) := by
    simpa only [zpow_one] using zpow_le_zpow_right₀ hp_gt1.le hge1
  exact hxp.not_ge hge_p

/-! ### 2. Tilting Defectlessness and Existence of Characteristic-Zero Untilts -/

namespace Tilt

/-- **Unconditional base case (characteristic `p`)**: when `[CharP K p]`, `Tilt p K` and `K` have
ring-isomorphic valuation subrings via `Tilt.ringEquivOfCharP`, so defectlessness transfers between
`K` and `Tilt p K` unconditionally under standard Lean axioms. -/
theorem isDefectless_tilt_iff_of_charP (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [CharP K p] :
    (valuationSubring (Tilt p K)).IsDefectless ↔ (valuationSubring K).IsDefectless := by
  have hcomap : (valuationSubring K).comap (Tilt.ringEquivOfCharP p K).toRingHom =
      valuationSubring (Tilt p K) := by
    ext x
    exact Tilt.mem_valuationSubring_ringEquivOfCharP_iff p K x
  exact ValuationSubring.isDefectless_iff_of_ringEquiv (Tilt.ringEquivOfCharP p K) hcomap

private theorem charZero_or_charP_of_isPerfectoidField (p : ℕ) [hp : Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    CharZero K ∨ CharP K p := by
  rcases CharP.exists' K with _instCZ | ⟨q, hq_fact, _instCharQ⟩
  · exact Or.inl _instCZ
  · have _instCharRes : CharP (ResidueField (valuationSubring K)) p := charP_residueField p K
    have hq_val0 : (q : valuationSubring K) = 0 := Subtype.ext (CharP.cast_eq_zero K q)
    have hq_res0 : (q : ResidueField (valuationSubring K)) = 0 := by
      rw [← map_natCast (IsLocalRing.residue (valuationSubring K)) q, hq_val0, map_zero]
    have hp_dvd_q : p ∣ q :=
      (CharP.cast_eq_zero_iff (ResidueField (valuationSubring K)) p q).mp hq_res0
    rcases hq_fact.out.eq_one_or_self_of_dvd p hp_dvd_q with hp1 | hpq
    · exact absurd hp1 hp.out.ne_one
    · exact Or.inr (hpq ▸ _instCharQ)

/-- **Tilting Preservation of Defectlessness** (J.-P. Wintenberger, *Le corps des normes de
certaines extensions infinies de corps locaux; applications*, Ann. Sci. Éc. Norm. Supér. (4) **16**
(1983), no. 1, 59–89, Corollaire 3.3.4; P. Scholze, *Perfectoid spaces*, Publ. Math. Inst. Hautes
Études Sci. **116** (2012), no. 1, 245–313, Theorem 3.7; F. Jahnke and K. Kartas, *Beyond the
Fontaine–Wintenberger theorem*, J. Amer. Math. Soc. **38** (2025), no. 4, 997–1047, Remark 6.2.5):
if a perfectoid field `K` at `p` is defectless, then its tilt `Tilt p K` is defectless. -/
theorem isDefectless_of_isDefectless {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (h : (valuationSubring K).IsDefectless) :
    (valuationSubring (Tilt p K)).IsDefectless := by
  rcases charZero_or_charP_of_isPerfectoidField p K with _instCZ | _instCP
  · exact isDefectless_of_isDefectless_of_charZero p K h
  · exact (isDefectless_tilt_iff_of_charP p K).mpr h

/-- **Untilting Preservation of Defectlessness** (J.-P. Wintenberger, Ann. Sci. Éc. Norm. Supér.
(4) **16** (1983), no. 1, 59–89, Corollaire 3.3.4; P. Scholze, Publ. Math. Inst. Hautes Études Sci.
**116** (2012), no. 1, 245–313, Theorem 3.7; F. Jahnke and K. Kartas, J. Amer. Math. Soc. **38**
(2025), no. 4, 997–1047, Remark 6.2.5):
if the tilt `Tilt p K` of a perfectoid field `K` at `p` is defectless, then `K` is defectless. -/
theorem isDefectless_of_isDefectless_tilt {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (h : (valuationSubring (Tilt p K)).IsDefectless) :
    (valuationSubring K).IsDefectless := by
  rcases charZero_or_charP_of_isPerfectoidField p K with _instCZ | _instCP
  · exact isDefectless_of_isDefectless_tilt_of_charZero p K h
  · exact (isDefectless_tilt_iff_of_charP p K).mp h

/-- **Existence of Characteristic-Zero Untilts of Perfectoid Fields** (P. Scholze, *Perfectoid
spaces*, Publ. Math. Inst. Hautes Études Sci. **116** (2012), no. 1, 245–313, Corollary 3.8 and
Proposition 3.17):
every perfectoid field `F` of characteristic `p` is isomorphic as a valued field to the tilt
`Tilt p K` of a characteristic-zero perfectoid field `K`. -/
theorem exists_charZero_untilt (p : ℕ) [Fact p.Prime] (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p]
    [IsPerfectoidField p F] :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharZero K) (_ : IsPerfectoidField p K)
      (e : Tilt p K ≃+* F),
      (valuationSubring F).comap e.toRingHom = valuationSubring (Tilt p K) := by
  obtain ⟨K, i1, i2, i3, i4, i5, e, _, hcomap⟩ := exists_charZero_untilt_isometric p F
  exact ⟨K, i1, i2, i3, i4, i5, e, hcomap⟩

/-- **Full Tilting Equivalence for Defectlessness**: a perfectoid field `K` at `p` is defectless if
and only if its tilt `Tilt p K` is defectless. -/
theorem isDefectless_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring (Tilt p K)).IsDefectless ↔ (valuationSubring K).IsDefectless :=
  ⟨isDefectless_of_isDefectless_tilt, isDefectless_of_isDefectless⟩

/-- **Full Tilting Equivalence for Tameness**: the valuation subring of a perfectoid field `K` at
`p` is tame if and only if the valuation subring of `Tilt p K` is tame. -/
theorem isTame_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring (Tilt p K)).IsTame ↔ (valuationSubring K).IsTame := by
  rw [isTame_valuationSubring_iff_isDefectless p (Tilt p K),
    isTame_valuationSubring_iff_isDefectless p K]
  exact isDefectless_iff p K

end Tilt

end PerfectoidField
