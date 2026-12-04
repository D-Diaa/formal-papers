/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RankOneAutomorphism
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Measure-Preserving Transport of Rank-One Automorphisms to `(ℝ, volume)`

Explicit piecewise-translation Borel isomorphism `PaperLib.RankOne.halfLineToRealEquiv` between
`([0, ∞), RankOne.halfLineVolume)` and `(ℝ, volume)` via Mathlib's `Equiv.intEquivNat`, its
unitary `L²` equivalence `PaperLib.RankOne.halfLineLpEquivRealLp`, the conjugated
Lebesgue-preserving ergodic automorphism `PaperLib.RankOne.Tower.realAut`, Koopman intertwining,
base autocorrelation preservation, and the concrete witness
`PaperLib.RankOne.ergodic_exampleTower_realAut`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RankOne.halfLineToReal`, `PaperLib.RankOne.realToHalfLine`,
  `PaperLib.RankOne.halfLineToRealEquiv`: piecewise-translation Borel isomorphism between
  `[0, ∞)` and `ℝ`.
- `PaperLib.RankOne.halfLineLpEquivRealLp`: unitary `L²` equivalence between `halfLineVolume` and
  Lebesgue `volume` on `ℝ`.
- `PaperLib.RankOne.Tower.realAut`: rank-one cutting-and-stacking automorphism transported to `ℝ`.

## Main results

- `PaperLib.RankOne.halfLineToReal_of_neg`, `PaperLib.RankOne.halfLineToReal_eq_self_of_mem_Ico`,
  `PaperLib.RankOne.halfLineToReal_of_mem_Ico_even`,
  `PaperLib.RankOne.halfLineToReal_of_mem_Ico_odd`: piecewise translation formulas.
- `PaperLib.RankOne.measurePreserving_halfLineToReal`,
  `PaperLib.RankOne.measurePreserving_realToHalfLine`: measure preservation between
  `halfLineVolume` and `volume`.
- `PaperLib.RankOne.norm_halfLineLpEquivRealLp`,
  `PaperLib.RankOne.inner_halfLineLpEquivRealLp`: preservation of `L²` norms and inner products.
- `PaperLib.RankOne.Tower.measurePreserving_realAut`,
  `PaperLib.RankOne.Tower.measurePreserving_realAut_symm`,
  `PaperLib.RankOne.Tower.ergodic_realAut`: measure preservation and ergodicity of `Tower.realAut`.
- `PaperLib.RankOne.Tower.halfLineLpEquivRealLp_koopman`,
  `PaperLib.RankOne.Tower.halfLineLpEquivRealLp_koopman_symm`: forward and inverse Koopman
  intertwining.
- `PaperLib.RankOne.Tower.volume_base_inter_iterate_realAut_eq`: preservation of base
  autocorrelations under transport.
- `PaperLib.RankOne.ergodic_exampleTower_realAut`: concrete ergodic automorphism on `(ℝ, volume)`.

## References

- S. Ferenczi, *Systems of finite rank*, Colloq. Math. **73** (1997), no. 1, 35–65,
  `doi:10.4064/cm-73-1-35-65`.
- J. Aaronson, *An Introduction to Infinite Ergodic Theory*, Mathematical Surveys and Monographs,
  vol. 50, American Mathematical Society, Providence, RI, 1997, `doi:10.1090/surv/050`.

## Tags

ergodic theory, rank-one transformation, cutting and stacking, Koopman operator, Lebesgue space
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace PaperLib.RankOne

open _root_.RankOne

private lemma intEquivNat_zero : Equiv.intEquivNat 0 = 0 := rfl

private lemma intEquivNat_symm_zero : Equiv.intEquivNat.symm 0 = 0 := rfl

private lemma intEquivNat_symm_two_mul (n : ℕ) : Equiv.intEquivNat.symm (2 * n) = (n : ℤ) := by
  rw [Equiv.symm_apply_eq]
  change Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n
  simp [Equiv.natSumNatEquivNat, Equiv.boolProdNatEquivNat, Nat.bit]

private lemma intEquivNat_symm_two_mul_add_one (n : ℕ) :
    Equiv.intEquivNat.symm (2 * n + 1) = -((n + 1 : ℕ) : ℤ) := by
  rw [Equiv.symm_apply_eq]
  change Equiv.natSumNatEquivNat (Sum.inr n) = 2 * n + 1
  simp [Equiv.natSumNatEquivNat, Equiv.boolProdNatEquivNat, Nat.bit]

/-- Piecewise-translation map from `[0, ∞)` onto `ℝ` sending `[2n, 2n + 1) ↦ [n, n + 1)` and
`[2n + 1, 2n + 2) ↦ [-(n + 1), -n)` (extended by `0` on `(-∞, 0)`). -/
noncomputable def halfLineToReal (x : ℝ) : ℝ :=
  if 0 ≤ x then x - (⌊x⌋₊ : ℝ) + (Equiv.intEquivNat.symm ⌊x⌋₊ : ℝ) else 0

/-- On negative reals, `halfLineToReal` takes the default value `0`. -/
theorem halfLineToReal_of_neg {x : ℝ} (hx : x < 0) : halfLineToReal x = 0 := by
  simp [halfLineToReal, hx.not_ge]

/-- `halfLineToReal` fixes `0`. -/
@[simp] theorem halfLineToReal_zero : halfLineToReal 0 = 0 := by
  simp [halfLineToReal, intEquivNat_symm_zero]

/-- On `[0, 1)`, `halfLineToReal` is the identity. -/
theorem halfLineToReal_eq_self_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    halfLineToReal x = x := by
  have hfl : ⌊x⌋₊ = 0 := (Nat.floor_eq_iff hx.1).mpr ⟨by simpa using hx.1, by simpa using hx.2⟩
  simp [halfLineToReal, hx.1, hfl, intEquivNat_symm_zero]

/-- Explicit translation on even unit intervals `[2n, 2n + 1)`. -/
theorem halfLineToReal_of_mem_Ico_even (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico ((2 * n : ℕ) : ℝ) ((2 * n : ℕ) + 1 : ℝ)) :
    halfLineToReal x = x - (n : ℝ) := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx.1
  have hfl : ⌊x⌋₊ = 2 * n := (Nat.floor_eq_iff hx0).mpr hx
  rw [halfLineToReal]
  simp only [hx0, ↓reduceIte, hfl, intEquivNat_symm_two_mul, Int.cast_natCast]
  push_cast
  ring

/-- Explicit translation on odd unit intervals `[2n + 1, 2n + 2)`. -/
theorem halfLineToReal_of_mem_Ico_odd (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico ((2 * n + 1 : ℕ) : ℝ) ((2 * n + 1 : ℕ) + 1 : ℝ)) :
    halfLineToReal x = x - ((3 * n + 2 : ℕ) : ℝ) := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx.1
  have hfl : ⌊x⌋₊ = 2 * n + 1 := (Nat.floor_eq_iff hx0).mpr hx
  rw [halfLineToReal]
  simp only [hx0, ↓reduceIte, hfl, intEquivNat_symm_two_mul_add_one]
  push_cast
  ring

/-- Inverse piecewise-translation map from `ℝ` onto `[0, ∞)` sending `[n, n + 1) ↦ [2n, 2n + 1)`
and `[-(n + 1), -n) ↦ [2n + 1, 2n + 2)`. -/
noncomputable def realToHalfLine (y : ℝ) : ℝ :=
  y - (⌊y⌋ : ℝ) + (Equiv.intEquivNat ⌊y⌋ : ℝ)

/-- `realToHalfLine` fixes `0`. -/
@[simp] theorem realToHalfLine_zero : realToHalfLine 0 = 0 := by
  simp [realToHalfLine, intEquivNat_zero]

/-- `realToHalfLine` takes values in `[0, ∞)`. -/
lemma realToHalfLine_nonneg (y : ℝ) : 0 ≤ realToHalfLine y := by
  rw [realToHalfLine]
  have := Int.floor_le y
  have : (0 : ℝ) ≤ (Equiv.intEquivNat ⌊y⌋ : ℝ) := Nat.cast_nonneg _
  linarith

/-- `realToHalfLine` is a left inverse to `halfLineToReal` on `[0, ∞)`. -/
lemma realToHalfLine_halfLineToReal {x : ℝ} (hx : 0 ≤ x) :
    realToHalfLine (halfLineToReal x) = x := by
  have hfl : ⌊halfLineToReal x⌋ = Equiv.intEquivNat.symm ⌊x⌋₊ := by
    rw [Int.floor_eq_iff, halfLineToReal]
    simp only [hx, ↓reduceIte]
    have := Nat.floor_le hx
    have := Nat.lt_floor_add_one x
    exact ⟨by linarith, by linarith⟩
  rw [realToHalfLine, hfl, Equiv.apply_symm_apply, halfLineToReal]
  simp only [hx, ↓reduceIte]
  ring

/-- `realToHalfLine` is a right inverse to `halfLineToReal` on `ℝ`. -/
lemma halfLineToReal_realToHalfLine (y : ℝ) : halfLineToReal (realToHalfLine y) = y := by
  have hnn := realToHalfLine_nonneg y
  have hfl : ⌊realToHalfLine y⌋₊ = Equiv.intEquivNat ⌊y⌋ := by
    rw [Nat.floor_eq_iff hnn, realToHalfLine]
    have := Int.floor_le y
    have := Int.lt_floor_add_one y
    exact ⟨by linarith, by linarith⟩
  rw [halfLineToReal]
  simp only [hnn, ↓reduceIte, hfl, Equiv.symm_apply_apply]
  rw [realToHalfLine]
  ring

/-- `halfLineToReal` is Borel measurable. -/
@[fun_prop]
lemma measurable_halfLineToReal : Measurable halfLineToReal :=
  Measurable.ite measurableSet_Ici
    ((measurable_id.sub ((measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp
      Nat.measurable_floor)).add
      ((measurable_of_countable (fun m : ℕ ↦ (Equiv.intEquivNat.symm m : ℝ))).comp
        Nat.measurable_floor))
    measurable_const

/-- `realToHalfLine` is Borel measurable. -/
@[fun_prop]
lemma measurable_realToHalfLine : Measurable realToHalfLine :=
  (measurable_id.sub ((measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp
    Int.measurable_floor)).add
    ((measurable_of_countable (fun k : ℤ ↦ (Equiv.intEquivNat k : ℝ))).comp Int.measurable_floor)

/-- Explicit measurable equivalence between `[0, ∞)` and `ℝ` realizing the piecewise-translation
bijection `[2n, 2n + 1) ↦ [n, n + 1)` and `[2n + 1, 2n + 2) ↦ [-(n + 1), -n)`. -/
noncomputable def halfLineToRealEquiv : Set.Ici (0 : ℝ) ≃ᵐ ℝ where
  toFun x := halfLineToReal x.1
  invFun y := ⟨realToHalfLine y, realToHalfLine_nonneg y⟩
  left_inv x := Subtype.ext (realToHalfLine_halfLineToReal x.2)
  right_inv y := halfLineToReal_realToHalfLine y
  measurable_toFun := measurable_halfLineToReal.comp measurable_subtype_coe
  measurable_invFun := measurable_realToHalfLine.subtype_mk

/-- Forward application formula for `halfLineToRealEquiv`. -/
@[simp] lemma halfLineToRealEquiv_apply (x : Set.Ici (0 : ℝ)) :
    halfLineToRealEquiv x = halfLineToReal x.1 := by rfl

/-- Inverse application formula for `halfLineToRealEquiv`. -/
@[simp] lemma halfLineToRealEquiv_symm_apply (y : ℝ) :
    (halfLineToRealEquiv.symm y : ℝ) = realToHalfLine y := by rfl

/-- The piecewise translation `halfLineToReal` maps `halfLineVolume` onto Lebesgue `volume`. -/
theorem measurePreserving_halfLineToReal :
    MeasurePreserving halfLineToReal halfLineVolume volume := by
  refine ⟨measurable_halfLineToReal, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_halfLineToReal hs, halfLineVolume_def,
    Measure.restrict_apply (measurable_halfLineToReal hs)]
  -- Step 1: Partition `[0, ∞)` and `ℝ` into disjoint unit intervals `[m, m + 1)` and `[k, k + 1)`.
  have hIci : Set.Ici (0 : ℝ) = ⋃ m : ℕ, Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
    ext x
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩,
      fun ⟨m, hm, _⟩ ↦ le_trans (Nat.cast_nonneg m) hm⟩
  have hUniv : (Set.univ : Set ℝ) = ⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext y
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ico, true_iff]
    exact ⟨⌊y⌋, Int.floor_le y, Int.lt_floor_add_one y⟩
  have hdis_int : Pairwise fun k₁ k₂ : ℤ ↦
      Disjoint (Set.Ico (k₁ : ℝ) ((k₁ : ℝ) + 1)) (Set.Ico (k₂ : ℝ) ((k₂ : ℝ) + 1)) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith [h₁.2, h₂.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith [h₂.2, h₁.1]
  have hdis_nat : Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint (Set.Ico (m₁ : ℝ) ((m₁ : ℝ) + 1)) (Set.Ico (m₂ : ℝ) ((m₂ : ℝ) + 1)) :=
    fun _ _ hne ↦ by simpa using hdis_int (Nat.cast_injective.ne hne)
  -- Step 2: Relate Lebesgue measure on each piece via translation invariance.
  have hpiece : ∀ m : ℕ,
      volume (halfLineToReal ⁻¹' s ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)) =
        volume (s ∩ Set.Ico (Equiv.intEquivNat.symm m : ℝ)
          ((Equiv.intEquivNat.symm m : ℝ) + 1)) := fun m ↦ by
    let c : ℝ := (Equiv.intEquivNat.symm m : ℝ) - (m : ℝ)
    have hval : ∀ x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), halfLineToReal x = x + c := fun x hx ↦ by
      have hx0 := le_trans (Nat.cast_nonneg m) hx.1
      rw [halfLineToReal]
      simp only [hx0, ↓reduceIte, (Nat.floor_eq_iff hx0).mpr hx]
      dsimp [c]
      ring
    have hset : halfLineToReal ⁻¹' s ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1) =
        (fun x ↦ x + c) ⁻¹'
          (s ∩ Set.Ico (Equiv.intEquivNat.symm m : ℝ)
            ((Equiv.intEquivNat.symm m : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
      refine ⟨fun ⟨hxs, h₁, h₂⟩ ↦ ⟨by rwa [← hval x ⟨h₁, h₂⟩],
          by dsimp [c]; linarith, by dsimp [c]; linarith⟩,
        fun ⟨hxs, h₁, h₂⟩ ↦ by
          have hxI : x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) :=
            ⟨by dsimp [c] at h₁; linarith, by dsimp [c] at h₂; linarith⟩
          exact ⟨by rwa [hval x hxI], hxI.1, hxI.2⟩⟩
    rw [hset]
    exact (measurePreserving_add_right volume c).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet
  -- Step 3: Reindex the countable sum via `Equiv.intEquivNat.symm` and reassemble `volume s`.
  calc volume (halfLineToReal ⁻¹' s ∩ Set.Ici 0)
      = volume (⋃ m : ℕ, (halfLineToReal ⁻¹' s ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1))) := by
        rw [hIci, Set.inter_iUnion]
    _ = ∑' m : ℕ, volume (halfLineToReal ⁻¹' s ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)) :=
        measure_iUnion (fun _ _ hne ↦ (hdis_nat hne).mono
          Set.inter_subset_right Set.inter_subset_right)
          fun _ ↦ (measurable_halfLineToReal hs).inter measurableSet_Ico
    _ = ∑' m : ℕ, volume (s ∩ Set.Ico (Equiv.intEquivNat.symm m : ℝ)
          ((Equiv.intEquivNat.symm m : ℝ) + 1)) := by
        simp_rw [hpiece]
    _ = ∑' k : ℤ, volume (s ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) :=
        Equiv.intEquivNat.symm.tsum_eq fun k ↦ volume (s ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1))
    _ = volume (⋃ k : ℤ, (s ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1))) :=
        (measure_iUnion (fun _ _ hne ↦ (hdis_int hne).mono
          Set.inter_subset_right Set.inter_subset_right) fun _ ↦ hs.inter measurableSet_Ico).symm
    _ = volume s := by rw [← Set.inter_iUnion, ← hUniv, Set.inter_univ]

/-- The inverse map `realToHalfLine` maps Lebesgue `volume` onto `halfLineVolume`. -/
theorem measurePreserving_realToHalfLine :
    MeasurePreserving realToHalfLine volume halfLineVolume := by
  refine ⟨measurable_realToHalfLine, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_realToHalfLine hs,
    ← measurePreserving_halfLineToReal.measure_preimage
      (measurable_realToHalfLine hs).nullMeasurableSet,
    halfLineVolume_def, Measure.restrict_apply (measurable_halfLineToReal
      (measurable_realToHalfLine hs)), Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
  exact ⟨fun ⟨hx, hx0⟩ ↦ ⟨by rwa [realToHalfLine_halfLineToReal hx0] at hx, hx0⟩,
    fun ⟨hx, hx0⟩ ↦ ⟨by rwa [realToHalfLine_halfLineToReal hx0], hx0⟩⟩

/-- Unitary `L²` equivalence between `halfLineVolume` and Lebesgue `volume` on `ℝ`, given by
precomposition with `realToHalfLine`. -/
noncomputable def halfLineLpEquivRealLp :
    Lp ℂ 2 halfLineVolume ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_realToHalfLine
    measurePreserving_halfLineToReal <| by
      rw [halfLineVolume_def, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ici]
      exact Eventually.of_forall fun _ hx ↦ realToHalfLine_halfLineToReal hx

/-- Forward formula for `halfLineLpEquivRealLp` in terms of `Lp.compMeasurePreserving`. -/
lemma halfLineLpEquivRealLp_apply (u : Lp ℂ 2 halfLineVolume) :
    halfLineLpEquivRealLp u =
      Lp.compMeasurePreserving realToHalfLine measurePreserving_realToHalfLine u :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℂ _ _ _ u

/-- Inverse formula for `halfLineLpEquivRealLp` in terms of `Lp.compMeasurePreserving`. -/
lemma halfLineLpEquivRealLp_symm_apply (v : Lp ℂ 2 (volume : Measure ℝ)) :
    halfLineLpEquivRealLp.symm v =
      Lp.compMeasurePreserving halfLineToReal measurePreserving_halfLineToReal v :=
  Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ _ _ _ v

/-- The unitary transport `halfLineLpEquivRealLp` preserves `L²` norms. -/
theorem norm_halfLineLpEquivRealLp (u : Lp ℂ 2 halfLineVolume) :
    ‖halfLineLpEquivRealLp u‖ = ‖u‖ :=
  halfLineLpEquivRealLp.norm_map u

/-- The unitary transport `halfLineLpEquivRealLp` preserves `L²` inner products. -/
theorem inner_halfLineLpEquivRealLp (u v : Lp ℂ 2 halfLineVolume) :
    ⟪halfLineLpEquivRealLp u, halfLineLpEquivRealLp v⟫_ℂ = ⟪u, v⟫_ℂ :=
  halfLineLpEquivRealLp.inner_map_map u v

namespace Tower

private noncomputable def halfLineAut (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    Set.Ici (0 : ℝ) ≃ᵐ Set.Ici (0 : ℝ) where
  toFun x := ⟨T.aut hInf x.1, T.aut_nonneg hInf x.2⟩
  invFun y := ⟨(T.aut hInf).symm y.1, T.aut_symm_nonneg hInf y.2⟩
  left_inv x := Subtype.ext ((T.aut hInf).left_inv x.1)
  right_inv y := Subtype.ext ((T.aut hInf).right_inv y.1)
  measurable_toFun := ((T.aut hInf).measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((T.aut hInf).symm.measurable.comp measurable_subtype_coe).subtype_mk

/-- Conjugation of `T.aut hInf` by `halfLineToRealEquiv`, yielding a Borel automorphism of `ℝ`
preserving Lebesgue `volume`. -/
noncomputable def realAut (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) : ℝ ≃ᵐ ℝ :=
  halfLineToRealEquiv.symm.trans ((halfLineAut T hInf).trans halfLineToRealEquiv)

/-- Pointwise forward evaluation of `realAut T hInf`. -/
lemma realAut_apply (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (y : ℝ) :
    realAut T hInf y = halfLineToReal (T.aut hInf (realToHalfLine y)) := by rfl

/-- Pointwise inverse evaluation of `realAut T hInf`. -/
lemma realAut_symm_apply (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (y : ℝ) :
    (realAut T hInf).symm y = halfLineToReal ((T.aut hInf).symm (realToHalfLine y)) := by rfl

private lemma realAut_comp_halfLineToReal (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    Semiconj halfLineToReal (T.aut hInf) (realAut T hInf) := fun x ↦ by
  rw [realAut_apply]
  by_cases hx : 0 ≤ x
  · rw [realToHalfLine_halfLineToReal hx]
  · rw [T.aut_apply_of_notMem hInf (fun h ↦ hx h.1), halfLineToReal_of_neg (not_le.mp hx),
      realToHalfLine_zero, T.aut_zero hInf, halfLineToReal_zero]

private lemma realToHalfLine_comp_realAut (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    Semiconj realToHalfLine (realAut T hInf) (T.aut hInf) := fun y ↦ by
  rw [realAut_apply,
    realToHalfLine_halfLineToReal (T.aut_nonneg hInf (realToHalfLine_nonneg y))]

private lemma realToHalfLine_comp_realAut_symm (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    Semiconj realToHalfLine (realAut T hInf).symm (T.aut hInf).symm := fun y ↦ by
  rw [realAut_symm_apply,
    realToHalfLine_halfLineToReal (T.aut_symm_nonneg hInf (realToHalfLine_nonneg y))]

/-- The conjugated automorphism `realAut T hInf` preserves Lebesgue measure `volume` on `ℝ`. -/
theorem measurePreserving_realAut (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    MeasurePreserving (realAut T hInf) volume volume :=
  measurePreserving_halfLineToReal.comp
    ((T.measurePreserving_aut hInf).comp measurePreserving_realToHalfLine)

/-- The inverse `(realAut T hInf).symm` preserves Lebesgue measure `volume` on `ℝ`. -/
theorem measurePreserving_realAut_symm (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    MeasurePreserving (realAut T hInf).symm volume volume :=
  (measurePreserving_realAut T hInf).symm

/-- Ergodicity of the cutting-and-stacking automorphism `realAut T hInf` on `(ℝ, volume)`. -/
theorem ergodic_realAut (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) :
    Ergodic (realAut T hInf) volume :=
  measurePreserving_halfLineToReal.ergodic_of_ergodic_semiconj (T.ergodic_aut hInf)
    (realAut T hInf).measurable (realAut_comp_halfLineToReal T hInf)

private lemma halfLineLpEquivRealLp_comp_eq {f g : ℝ → ℝ}
    (hf : MeasurePreserving f halfLineVolume halfLineVolume)
    (hg : MeasurePreserving g volume volume)
    (hsemi : Semiconj realToHalfLine g f) (u : Lp ℂ 2 halfLineVolume) :
    halfLineLpEquivRealLp (Lp.compMeasurePreservingₗᵢ ℂ f hf u) =
      Lp.compMeasurePreservingₗᵢ ℂ g hg (halfLineLpEquivRealLp u) := by
  rw [halfLineLpEquivRealLp_apply, halfLineLpEquivRealLp_apply,
    Lp.compMeasurePreservingₗᵢ_apply, Lp.compMeasurePreservingₗᵢ_apply,
    ← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (hf.comp measurePreserving_realToHalfLine),
    Lp.coeFn_compMeasurePreserving u (measurePreserving_realToHalfLine.comp hg)] with y hy1 hy2
  rw [hy1, hy2]
  exact congrArg u (hsemi y).symm

/-- The unitary equivalence `halfLineLpEquivRealLp` intertwines the Koopman operators of
`T.aut hInf` on `Lp ℂ 2 halfLineVolume` and `realAut T hInf` on `Lp ℂ 2 volume`. -/
theorem halfLineLpEquivRealLp_koopman (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (u : Lp ℂ 2 halfLineVolume) :
    halfLineLpEquivRealLp
        (Lp.compMeasurePreservingₗᵢ ℂ (T.aut hInf) (T.measurePreserving_aut hInf) u) =
      Lp.compMeasurePreservingₗᵢ ℂ (realAut T hInf) (measurePreserving_realAut T hInf)
        (halfLineLpEquivRealLp u) :=
  halfLineLpEquivRealLp_comp_eq (T.measurePreserving_aut hInf)
    (measurePreserving_realAut T hInf) (realToHalfLine_comp_realAut T hInf) u

/-- The unitary equivalence `halfLineLpEquivRealLp` intertwines the inverse Koopman operators of
`(T.aut hInf).symm` and `(realAut T hInf).symm`. -/
theorem halfLineLpEquivRealLp_koopman_symm (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (u : Lp ℂ 2 halfLineVolume) :
    halfLineLpEquivRealLp
        (Lp.compMeasurePreservingₗᵢ ℂ (T.aut hInf).symm
          (T.measurePreserving_aut_symm hInf) u) =
      Lp.compMeasurePreservingₗᵢ ℂ (realAut T hInf).symm
        (measurePreserving_realAut_symm T hInf) (halfLineLpEquivRealLp u) :=
  halfLineLpEquivRealLp_comp_eq (T.measurePreserving_aut_symm hInf)
    (measurePreserving_realAut_symm T hInf) (realToHalfLine_comp_realAut_symm T hInf) u

private lemma realToHalfLine_preimage_base (T : _root_.RankOne.Tower) (J : ℕ) :
    realToHalfLine ⁻¹' T.base J = T.base J := by
  ext y
  have hw_le : T.width J ≤ 1 := by
    rw [T.width_def]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast T.cutProd_pos J)
  rw [Set.mem_preimage, T.base_eq_Ico, Set.mem_Ico, Set.mem_Ico]
  have hfl : realToHalfLine y ∈ Set.Ico (0 : ℝ) 1 ↔ ⌊y⌋ = 0 := by
    rw [realToHalfLine, Set.mem_Ico]
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    constructor
    · intro ⟨_, hlt⟩
      have hint0 : Equiv.intEquivNat ⌊y⌋ = 0 := by
        by_contra hne
        have h1' : (1 : ℝ) ≤ (Equiv.intEquivNat ⌊y⌋ : ℝ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith
      exact (Equiv.intEquivNat.symm_apply_apply ⌊y⌋).symm.trans
        (by simp [hint0, intEquivNat_symm_zero])
    · intro h0
      have hint0 : Equiv.intEquivNat ⌊y⌋ = 0 := by simp [h0, intEquivNat_zero]
      simp only [h0, Int.cast_zero, zero_add] at h1 h2
      rw [hint0, h0, Int.cast_zero, sub_zero, Nat.cast_zero, add_zero]
      exact ⟨h1, h2⟩
  constructor
  · intro ⟨h0, hlt⟩
    have hfloor0 : ⌊y⌋ = 0 := hfl.mp ⟨h0, lt_of_lt_of_le hlt hw_le⟩
    have hy0 : realToHalfLine y = y := by rw [realToHalfLine, hfloor0]; simp [intEquivNat_zero]
    rw [← hy0]
    exact ⟨h0, hlt⟩
  · intro ⟨h0, hlt⟩
    have hfloor0 : ⌊y⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simp [h0], by simpa using lt_of_lt_of_le hlt hw_le⟩
    have hy0 : realToHalfLine y = y := by rw [realToHalfLine, hfloor0]; simp [intEquivNat_zero]
    rw [hy0]
    exact ⟨h0, hlt⟩

/-- Base autocorrelations are preserved under transport to `(ℝ, volume)`: `T.base J ⊆ [0, 1)` is
fixed pointwise by `halfLineToReal`, so its autocorrelation under `realAut T hInf` equals its
`halfLineVolume`-autocorrelation under `T.aut hInf`. -/
theorem volume_base_inter_iterate_realAut_eq (T : _root_.RankOne.Tower)
    (hInf : Tendsto T.towerMeasure atTop atTop) (J k : ℕ) :
    volume (T.base J ∩ ((realAut T hInf)^[k]) '' T.base J) =
      halfLineVolume (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J) := by
  -- Step 1: Rewrite `(e^[k]) '' s` as `(e.symm^[k]) ⁻¹' s` via permutation powers.
  have himg_eq : ∀ (e : ℝ ≃ᵐ ℝ) (s : Set ℝ), (e^[k]) '' s = (e.symm^[k]) ⁻¹' s := fun e s ↦ by
    have hpow := Equiv.image_eq_preimage_symm ((e.toEquiv : Equiv.Perm ℝ) ^ k) s
    change ((e.toEquiv : Equiv.Perm ℝ) ^ k) '' s = (((e.toEquiv : Equiv.Perm ℝ) ^ k)⁻¹ :
      Equiv.Perm ℝ) ⁻¹' s at hpow
    simpa [Equiv.Perm.coe_pow, ← inv_pow] using hpow
  -- Step 2: Pull back `T.base J ∩ ((T.aut hInf)^[k]) '' T.base J` along `realToHalfLine`.
  have hpre_base := realToHalfLine_preimage_base T J
  have hsemi : Semiconj realToHalfLine ((realAut T hInf).symm^[k]) ((T.aut hInf).symm^[k]) :=
    (realToHalfLine_comp_realAut_symm T hInf).iterate_right k
  have hpre_inter :
      realToHalfLine ⁻¹' (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J) =
        T.base J ∩ ((realAut T hInf)^[k]) '' T.base J := by
    rw [Set.preimage_inter, hpre_base, himg_eq (T.aut hInf), himg_eq (realAut T hInf),
      ← Set.preimage_comp]
    congr 1
    ext y
    simp only [Set.mem_preimage, Function.comp_apply]
    rw [← hsemi y, ← Set.mem_preimage (f := realToHalfLine), hpre_base]
  -- Step 3: Apply measure preservation of `realToHalfLine`.
  have hmeas_inter : MeasurableSet (T.base J ∩ ((T.aut hInf)^[k]) '' T.base J) := by
    rw [T.aut_iterate_image_eq_preimage hInf k]
    exact (T.measurableSet_base J).inter
      (((T.aut hInf).symm.measurable.iterate k) (T.measurableSet_base J))
  rw [← hpre_inter]
  exact measurePreserving_realToHalfLine.measure_preimage hmeas_inter.nullMeasurableSet

end Tower

/-- The concrete rank-one automorphism `Tower.realAut exampleTower` is ergodic on
`(ℝ, volume)`. -/
theorem ergodic_exampleTower_realAut :
    Ergodic (Tower.realAut exampleTower tendsto_exampleTower_towerMeasure) volume :=
  Tower.ergodic_realAut exampleTower tendsto_exampleTower_towerMeasure

end PaperLib.RankOne
