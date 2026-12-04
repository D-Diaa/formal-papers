/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.CrystallineOrdinarity
public import PaperLib.AlgebraicGeometry.Moduli.FieldOfModuli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases

/-!
# Explicit Ramified `f = 2, n = 2` Ordinarity Counterexample over `ℚ(i)`

Under standard Lean axioms, this module constructs the unramified $3$-adic valuation
`gaussianRatThreeValuation` on `QuadraticAlgebra.GaussianRat` ($\mathbb{Q}(i)$) and the
explicit $f = 2, n = 2$ labeled filtered $(\varphi, N)$-module
`ramifiedTwoByTwoOrdinarityCounterexample` with Frobenius $\mathrm{diag}(3, 3^5)$ and Hodge jumps
$(0, 10)$ and $(0, 2)$, proving (`not_isOrdinary_ramifiedTwoByTwoOrdinarityCounterexample`) that it
is weakly admissible and admits a complete weakly admissible flag without being ordinary.

## Main declarations

* `PaperLib.PadicHodge.gaussianRatThreeValuation`,
  `PaperLib.PadicHodge.isUnramifiedPadicValuation_gaussianRatThreeValuation`.
* `PaperLib.PadicHodge.ramifiedTwoByTwoOrdinarityCounterexample`,
  `PaperLib.PadicHodge.not_isOrdinary_ramifiedTwoByTwoOrdinarityCounterexample`.

## References

* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*,
  Astérisque 223 (1994), 321–347.
* H. Hida, *Galois representations into $\mathrm{GL}_2(\mathbb{Z}_p[[X]])$ attached to ordinary
  cusp forms*, Invent. Math. 85 (1986), 545–613.
* D. Geraghty, *Modularity lifting theorems for ordinary Galois representations*,
  Math. Ann. 373 (2019), 1341–1427.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
open scoped TensorProduct QuadraticAlgebra
namespace PaperLib.PadicHodge

open PaperLib.FilteredPhiNModule (LabeledFilteredPhiModule)
open Module (finrank finrank_baseChange)
open Finset (sum_congr)
open Submodule (IsAdaptedZBasis isExhaustiveSeparatedDecreasing_stepZFiltration)

/-! ### 1. Ramified `f = 2, n = 2` Counterexample over `ℚ(i)` at `p = 3` -/
section RamifiedCounterexample

open QuadraticAlgebra (GaussianRat starAlgEquiv omega)

private noncomputable def v3Rat : AddValuation ℚ (WithTop ℤ) :=
  (Padic.addValuation (p := 3)).comap (algebraMap ℚ ℚ_[3])

private lemma v3Rat_apply (r : ℚ) : v3Rat r = Padic.addValuation (p := 3) (r : ℚ_[3]) := rfl

private lemma v3Rat_three : v3Rat 3 = ((1 : ℤ) : WithTop ℤ) := by
  rw [v3Rat_apply]
  have hne : ((3 : ℚ) : ℚ_[3]) ≠ 0 := by norm_num
  rw [Padic.addValuation.apply hne]
  simp

private lemma v3Rat_nonneg_iff_norm (r : ℚ) : (0 : WithTop ℤ) ≤ v3Rat r ↔ ‖(r : ℚ_[3])‖ ≤ 1 := by
  rw [v3Rat_apply]
  by_cases hr : (r : ℚ_[3]) = 0
  · simp [hr]
  · rw [Padic.addValuation.apply hr, WithTop.coe_nonneg, Padic.norm_le_one_iff_val_nonneg]

private lemma v3Rat_pos_iff_toZMod_zero {r : ℚ} (hr : ‖(r : ℚ_[3])‖ ≤ 1) :
    ((1 : ℤ) : WithTop ℤ) ≤ v3Rat r ↔ PadicInt.toZMod (⟨(r : ℚ_[3]), hr⟩ : ℤ_[3]) = 0 := by
  rw [v3Rat_apply]
  let r₃ : ℤ_[3] := ⟨(r : ℚ_[3]), hr⟩
  by_cases h0 : (r : ℚ_[3]) = 0
  · have hz : r₃ = 0 := Subtype.ext h0
    have hzr : PadicInt.toZMod r₃ = 0 := by rw [hz, map_zero]
    change ((1 : ℤ) : WithTop ℤ) ≤ Padic.addValuation (p := 3) (r : ℚ_[3]) ↔
      PadicInt.toZMod r₃ = 0
    rw [h0, (Padic.addValuation (p := 3)).map_zero, hzr]
    exact ⟨fun _ ↦ rfl, fun _ ↦ le_top⟩
  · rw [Padic.addValuation.apply h0, WithTop.coe_le_coe]
    have hval := PadicInt.val_toZMod_eq_zmodRepr r₃
    have hzmod : PadicInt.toZMod r₃ = 0 ↔ PadicInt.zmodRepr r₃ = 0 := by
      rw [← ZMod.val_eq_zero, hval]
    rw [hzmod, PadicInt.zmodRepr_eq_zero_iff_dvd]
    constructor
    · intro h1
      have hnorm : ‖r₃‖ < 1 := by
        change ‖(r : ℚ_[3])‖ < 1
        rw [Padic.norm_eq_zpow_neg_valuation h0]
        exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      exact (PadicInt.norm_lt_one_iff_dvd r₃).mp hnorm
    · intro hdvd
      have hnorm : ‖(r : ℚ_[3])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd r₃).mpr hdvd
      rw [Padic.norm_eq_zpow_neg_valuation h0] at hnorm
      by_contra hlt
      push Not at hlt
      have hge1 : 1 ≤ ((3 : ℝ) ^ (-(r : ℚ_[3]).valuation)) :=
        one_le_zpow₀ (by norm_num) (by omega)
      push_cast at hnorm
      linarith

private lemma v3Rat_norm_gaussian (z : GaussianRat) :
    2 • min (v3Rat z.re) (v3Rat z.im) = v3Rat z.norm := by
  by_cases hz : z = 0
  · subst hz; simp [QuadraticAlgebra.norm_zero, two_nsmul]
  have hnot_top : min (v3Rat z.re) (v3Rat z.im) ≠ ⊤ := by
    intro htop
    rcases min_eq_top.mp htop with ⟨hre, him⟩
    have hre0 : z.re = 0 := by
      by_contra h
      have hne : ((z.re : ℚ) : ℚ_[3]) ≠ 0 := Rat.cast_ne_zero.mpr h
      rw [v3Rat_apply, Padic.addValuation.apply hne] at hre
      exact absurd hre WithTop.coe_ne_top
    have him0 : z.im = 0 := by
      by_contra h
      have hne : ((z.im : ℚ) : ℚ_[3]) ≠ 0 := Rat.cast_ne_zero.mpr h
      rw [v3Rat_apply, Padic.addValuation.apply hne] at him
      exact absurd him WithTop.coe_ne_top
    exact hz (QuadraticAlgebra.ext hre0 him0)
  let m : ℤ := (min (v3Rat z.re) (v3Rat z.im)).untop hnot_top
  have hm_eq : (m : WithTop ℤ) = min (v3Rat z.re) (v3Rat z.im) := WithTop.coe_untop _ hnot_top
  let c : ℚ := (3 : ℚ) ^ (-m)
  let r : ℚ := c * z.re
  let s : ℚ := c * z.im
  have hc_val : v3Rat c = ((-m : ℤ) : WithTop ℤ) := by
    rw [show c = (3 : ℚ) ^ (-m) from rfl, v3Rat_apply]
    push_cast
    have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
    rw [Padic.addValuation.apply (zpow_ne_zero _ h3), Padic.valuation_zpow 3 (-m),
      show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.valuation_p, mul_one]
    simp
  have hvr : v3Rat r = ((-m : ℤ) : WithTop ℤ) + v3Rat z.re := by
    rw [show r = c * z.re from rfl, v3Rat.map_mul, hc_val]
  have hvs : v3Rat s = ((-m : ℤ) : WithTop ℤ) + v3Rat z.im := by
    rw [show s = c * z.im from rfl, v3Rat.map_mul, hc_val]
  have hr0 : (0 : WithTop ℤ) ≤ v3Rat r := by
    have : (m : WithTop ℤ) ≤ v3Rat z.re := hm_eq ▸ min_le_left _ _
    rw [hvr]
    cases h : v3Rat z.re with
    | top => simp
    | coe a =>
      rw [h, WithTop.coe_le_coe] at this
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      omega
  have hs0 : (0 : WithTop ℤ) ≤ v3Rat s := by
    have : (m : WithTop ℤ) ≤ v3Rat z.im := hm_eq ▸ min_le_right _ _
    rw [hvs]
    cases h : v3Rat z.im with
    | top => simp
    | coe a =>
      rw [h, WithTop.coe_le_coe] at this
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      omega
  have hnot_both : ¬ (((1 : ℤ) : WithTop ℤ) ≤ v3Rat r ∧ ((1 : ℤ) : WithTop ℤ) ≤ v3Rat s) := by
    rintro ⟨hr1, hs1⟩
    have hm1 : ((m + 1 : ℤ) : WithTop ℤ) ≤ min (v3Rat z.re) (v3Rat z.im) := by
      refine le_min ?_ ?_
      · rw [hvr] at hr1
        cases h : v3Rat z.re with
        | top => simp
        | coe a =>
          rw [h, ← WithTop.coe_add, WithTop.coe_le_coe] at hr1
          exact WithTop.coe_le_coe.mpr (by omega)
      · rw [hvs] at hs1
        cases h : v3Rat z.im with
        | top => simp
        | coe a =>
          rw [h, ← WithTop.coe_add, WithTop.coe_le_coe] at hs1
          exact WithTop.coe_le_coe.mpr (by omega)
    rw [← hm_eq] at hm1
    exact absurd (WithTop.coe_le_coe.mp hm1) (by omega)
  have hr_norm := (v3Rat_nonneg_iff_norm r).mp hr0
  have hs_norm := (v3Rat_nonneg_iff_norm s).mp hs0
  have hsum_0 : v3Rat (r * r + s * s) = 0 := by
    have hsum_nonneg : (0 : WithTop ℤ) ≤ v3Rat (r * r + s * s) :=
      le_trans (le_min (by rw [v3Rat.map_mul]; exact add_nonneg hr0 hr0)
        (by rw [v3Rat.map_mul]; exact add_nonneg hs0 hs0)) (v3Rat.map_add _ _)
    have hsum_not1 : ¬ ((1 : ℤ) : WithTop ℤ) ≤ v3Rat (r * r + s * s) := by
      intro h1
      have hnorm_sum := (v3Rat_nonneg_iff_norm (r * r + s * s)).mp hsum_nonneg
      have hzmod_sum := (v3Rat_pos_iff_toZMod_zero hnorm_sum).mp h1
      let r₃ : ℤ_[3] := ⟨(r : ℚ_[3]), hr_norm⟩
      let s₃ : ℤ_[3] := ⟨(s : ℚ_[3]), hs_norm⟩
      have heq : (⟨((r * r + s * s : ℚ) : ℚ_[3]), hnorm_sum⟩ : ℤ_[3]) = r₃ * r₃ + s₃ * s₃ :=
        Subtype.ext (by push_cast; rfl)
      rw [heq, map_add, map_mul, map_mul] at hzmod_sum
      have hzmod_pair : PadicInt.toZMod r₃ = 0 ∧ PadicInt.toZMod s₃ = 0 := by
        revert hzmod_sum
        generalize PadicInt.toZMod r₃ = a
        generalize PadicInt.toZMod s₃ = b
        decide +revert
      exact hnot_both ⟨(v3Rat_pos_iff_toZMod_zero hr_norm).mpr hzmod_pair.1,
        (v3Rat_pos_iff_toZMod_zero hs_norm).mpr hzmod_pair.2⟩
    rcases le_or_gt ((1 : ℤ) : WithTop ℤ) (v3Rat (r * r + s * s)) with h | h
    · exact absurd h hsum_not1
    · cases hval : v3Rat (r * r + s * s) with
      | top => rw [hval] at h; exact absurd h (not_lt_of_ge le_top)
      | coe n =>
        rw [hval] at hsum_nonneg h
        have h0 : n = 0 := by
          have := WithTop.coe_le_coe.mp hsum_nonneg
          have := WithTop.coe_lt_coe.mp h
          omega
        simp [h0]
  have hnorm_eq : z.norm = (3 : ℚ) ^ (2 * m) * (r * r + s * s) := by
    rw [QuadraticAlgebra.norm_def]
    simp only [zero_mul, add_zero]
    have hpow : (3 : ℚ) ^ (2 * m) * ((3 : ℚ) ^ (-m) * (3 : ℚ) ^ (-m)) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
        show 2 * m + (-m + -m) = 0 by ring, zpow_zero]
    calc z.re * z.re - (-1 : ℚ) * z.im * z.im
        = 1 * (z.re * z.re + z.im * z.im) := by ring
      _ = ((3 : ℚ) ^ (2 * m) * ((3 : ℚ) ^ (-m) * (3 : ℚ) ^ (-m))) *
          (z.re * z.re + z.im * z.im) := by rw [hpow]
      _ = (3 : ℚ) ^ (2 * m) * (r * r + s * s) := by simp only [r, s, c]; ring
  rw [← hm_eq, hnorm_eq, v3Rat.map_mul, hsum_0, add_zero, v3Rat_apply]
  push_cast
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  rw [Padic.addValuation.apply (zpow_ne_zero _ h3), Padic.valuation_zpow 3 (2 * m),
    show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.valuation_p, mul_one]
  simp [two_nsmul, two_mul]

/-- The 3-adic valuation on `ℚ(i)` (`GaussianRat`), unramified with `v(3) = 1`
and invariant under conjugation. -/
noncomputable def gaussianRatThreeValuation : AddValuation GaussianRat (WithTop ℤ) :=
  AddValuation.of
    (fun z : GaussianRat ↦ min (v3Rat z.re) (v3Rat z.im))
    (by simp [v3Rat.map_zero])
    (by simp [v3Rat.map_one, v3Rat.map_zero])
    (fun x y ↦ le_min
      (le_trans (min_le_min (min_le_left _ _) (min_le_left _ _)) (v3Rat.map_add x.re y.re))
      (le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) (v3Rat.map_add x.im y.im)))
    (fun x y ↦ by
      have hmul := v3Rat.map_mul x.norm y.norm
      rw [← QuadraticAlgebra.norm.map_mul, ← v3Rat_norm_gaussian, ← v3Rat_norm_gaussian,
        ← v3Rat_norm_gaussian, ← nsmul_add] at hmul
      cases a : min (v3Rat (x * y).re) (v3Rat (x * y).im) <;>
        cases b : min (v3Rat x.re) (v3Rat x.im) <;>
        cases c : min (v3Rat y.re) (v3Rat y.im) <;>
        simp_all only [two_nsmul, WithTop.top_add, WithTop.add_top] <;>
        first
        | exact absurd hmul WithTop.coe_ne_top
        | exact absurd hmul WithTop.top_ne_coe
        | (simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hmul ⊢; omega))

/-- Unfolded definition of `gaussianRatThreeValuation`. -/
theorem gaussianRatThreeValuation_def :
    (gaussianRatThreeValuation : GaussianRat → WithTop ℤ) = fun z ↦
      min (Padic.addValuation (p := 3) (z.re : ℚ_[3]))
        (Padic.addValuation (p := 3) (z.im : ℚ_[3])) := by
  ext z
  rw [gaussianRatThreeValuation, AddValuation.of_apply]
  rfl

@[simp, grind =]
theorem gaussianRatThreeValuation_apply (z : GaussianRat) :
    gaussianRatThreeValuation z =
      min (Padic.addValuation (p := 3) (z.re : ℚ_[3]))
        (Padic.addValuation (p := 3) (z.im : ℚ_[3])) := by
  rw [gaussianRatThreeValuation, AddValuation.of_apply]
  rfl

/-- `gaussianRatThreeValuation` is an unramified `3`-adic valuation for `conj`. -/
theorem isUnramifiedPadicValuation_gaussianRatThreeValuation :
    gaussianRatThreeValuation.IsUnramifiedPadicValuation 3
      (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toRingHom := by
  rw [AddValuation.isUnramifiedPadicValuation_iff, AddValuation.isSigmaInvariant_iff]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [gaussianRatThreeValuation_apply]
    change min (v3Rat (3 : GaussianRat).re) (v3Rat (3 : GaussianRat).im) = ((1 : ℤ) : WithTop ℤ)
    simp [v3Rat_three, v3Rat.map_zero]
  · rw [gaussianRatThreeValuation_apply, gaussianRatThreeValuation_apply]
    change min (v3Rat (star z).re) (v3Rat (star z).im) = min (v3Rat z.re) (v3Rat z.im)
    simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, v3Rat.map_neg]

private noncomputable def weightedTensorFiltration (K₀ K : Type*) [Field K₀] [Field K]
    [Algebra K₀ K] {n : ℕ} (w : Fin n → ℤ) : ℤ → Submodule K (K ⊗[K₀] (Fin n → K₀)) :=
  let b := (Pi.basisFun K₀ (Fin n)).baseChange K
  fun i ↦ Submodule.span K (b '' {j : Fin n | i ≤ w j})

private lemma isAdaptedZBasis_weightedTensorFiltration (K₀ K : Type*) [Field K₀] [Field K]
    [Algebra K₀ K] {n : ℕ} (w : Fin n → ℤ) :
    IsAdaptedZBasis (weightedTensorFiltration K₀ K w)
      ((Pi.basisFun K₀ (Fin n)).baseChange K) w :=
  fun _ ↦ rfl

private noncomputable def counterexampleFrob :
    (Fin 2 → GaussianRat) ≃ₛₗ[(starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toRingHom]
      (Fin 2 → GaussianRat) where
  toFun v := ![3 * starAlgEquiv (v 0), (3 ^ 5) * starAlgEquiv (v 1)]
  invFun v := ![(3 : GaussianRat)⁻¹ * starAlgEquiv (v 0),
    ((3 : GaussianRat) ^ 5)⁻¹ * starAlgEquiv (v 1)]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by
    funext i; fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

private lemma counterexampleFrob_apply (v : Fin 2 → GaussianRat) :
    counterexampleFrob v = ![3 * starAlgEquiv (v 0), (3 ^ 5) * starAlgEquiv (v 1)] := rfl

/-- Explicit `f = 2, n = 2` labeled module over `ℚ(i)` at `p = 3` with Frobenius
`diag(3, 3^5)` and Hodge jumps `(0, 10)` and `(0, 2)`. -/
noncomputable def ramifiedTwoByTwoOrdinarityCounterexample :
    LabeledFilteredPhiModule 3 GaussianRat
      (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toRingEquiv
      ℚ GaussianRat (Fin 2 → GaussianRat) :=
  { frobenius := counterexampleFrob,
    monodromy := 0,
    filTau τ :=
      if (τ omega).im = 1 then
        weightedTensorFiltration GaussianRat (TauScalar τ.toRingHom) ![0, 10]
      else
        weightedTensorFiltration GaussianRat (TauScalar τ.toRingHom) ![2, 0],
    monodromy_nilpotent := IsNilpotent.zero,
    monodromy_frobenius x := by
      rw [LinearMap.zero_apply, LinearMap.zero_apply, counterexampleFrob.map_zero, smul_zero],
    filTau_esd τ := by
      split_ifs
      · exact (isAdaptedZBasis_weightedTensorFiltration GaussianRat (TauScalar τ.toRingHom)
          ![0, 10]).isExhaustiveSeparatedDecreasing
      · exact (isAdaptedZBasis_weightedTensorFiltration GaussianRat (TauScalar τ.toRingHom)
          ![2, 0]).isExhaustiveSeparatedDecreasing }

private lemma ramifiedCounterexample_filTau_id :
    ramifiedTwoByTwoOrdinarityCounterexample.filTau (AlgHom.id ℚ GaussianRat) =
      weightedTensorFiltration GaussianRat (TauScalar (AlgHom.id ℚ GaussianRat).toRingHom)
        ![0, 10] := by
  dsimp only [ramifiedTwoByTwoOrdinarityCounterexample]
  split_ifs with h
  · rfl
  · exfalso; exact h (by simp [QuadraticAlgebra.im_omega])

private lemma gaussianRat_star_im_ne_one :
    ((starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom omega).im ≠ 1 := by
  intro h
  have h1 : (-1 : ℚ) = 1 := h
  norm_num at h1

private lemma ramifiedCounterexample_filTau_star :
    ramifiedTwoByTwoOrdinarityCounterexample.filTau
      (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom =
      weightedTensorFiltration GaussianRat
        (TauScalar (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom.toRingHom)
        ![2, 0] := by
  dsimp only [ramifiedTwoByTwoOrdinarityCounterexample]
  split_ifs with h
  · exact absurd h gaussianRat_star_im_ne_one
  · rfl

private lemma gaussianRat_eq_re_add_im_omega (z : GaussianRat) :
    z = algebraMap ℚ GaussianRat z.re + algebraMap ℚ GaussianRat z.im * omega := by
  apply QuadraticAlgebra.ext <;> simp

private lemma gaussianRat_algHom_eq_id_or_star (τ : GaussianRat →ₐ[ℚ] GaussianRat) :
    τ = AlgHom.id ℚ GaussianRat ∨
      τ = (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom := by
  have hsq : (τ omega) ^ 2 = -1 := by
    rw [← map_pow, QuadraticAlgebra.omega_sq_gaussianRat, map_neg, map_one]
  have hre : (τ omega).re ^ 2 - (τ omega).im ^ 2 = -1 := by
    have h1 := congrArg QuadraticAlgebra.re hsq
    simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at h1
    linarith
  have him : (τ omega).re * (τ omega).im = 0 := by
    have h1 := congrArg QuadraticAlgebra.im hsq
    simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one,
      neg_zero] at h1
    linarith
  have him_sq : (τ omega).im ^ 2 = 1 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · rw [h0] at hre; linarith
    · rw [h0] at hre; nlinarith [sq_nonneg (τ omega).re]
  have hre0 : (τ omega).re = 0 := by
    rw [him_sq] at hre; nlinarith [sq_nonneg (τ omega).re]
  have heq_of : ∀ (τ₁ τ₂ : GaussianRat →ₐ[ℚ] GaussianRat), τ₁ omega = τ₂ omega → τ₁ = τ₂ := by
    intro τ₁ τ₂ hω
    refine AlgHom.ext fun z ↦ ?_
    conv_lhs => rw [gaussianRat_eq_re_add_im_omega z]
    conv_rhs => rw [gaussianRat_eq_re_add_im_omega z]
    simp [hω]
  rcases sq_eq_one_iff.mp him_sq with h1 | hm1
  · left; exact heq_of τ (AlgHom.id ℚ GaussianRat) (QuadraticAlgebra.ext hre0 h1)
  · right
    refine heq_of τ (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom
      (QuadraticAlgebra.ext
        (by simpa [QuadraticAlgebra.re_star] using hre0)
        (by simpa [QuadraticAlgebra.im_star] using hm1))

private noncomputable def gaussianRatAlgHomEquivBool :
    (GaussianRat →ₐ[ℚ] GaussianRat) ≃ Bool where
  toFun τ := if (τ omega).im = 1 then true else false
  invFun b := if b then AlgHom.id ℚ GaussianRat else
    (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom
  left_inv τ := by
    rcases gaussianRat_algHom_eq_id_or_star τ with rfl | rfl
    · dsimp
    · dsimp; norm_num
  right_inv b := by
    cases b
    · dsimp; norm_num
    · dsimp

private lemma card_gaussianRat_algHom :
    Fintype.card (GaussianRat →ₐ[ℚ] GaussianRat) = 2 := by
  rw [Fintype.card_congr gaussianRatAlgHomEquivBool, Fintype.card_bool]

private lemma sum_gaussianRat_algHom {M : Type*} [AddCommMonoid M]
    (f : (GaussianRat →ₐ[ℚ] GaussianRat) → M) :
    ∑ τ : GaussianRat →ₐ[ℚ] GaussianRat, f τ =
      f (AlgHom.id ℚ GaussianRat) +
        f (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom := by
  rw [← Equiv.sum_comp gaussianRatAlgHomEquivBool.symm f, Fintype.sum_bool]
  simp [gaussianRatAlgHomEquivBool]

private lemma gaussianRatThreeValuation_eq_top_iff (z : GaussianRat) :
    gaussianRatThreeValuation z = ⊤ ↔ z = 0 := by
  rw [gaussianRatThreeValuation_apply, min_eq_top]
  constructor
  · rintro ⟨hre, him⟩
    have hre0 : z.re = 0 := by
      by_contra h
      have hne : ((z.re : ℚ) : ℚ_[3]) ≠ 0 := Rat.cast_ne_zero.mpr h
      rw [Padic.addValuation.apply hne] at hre
      exact absurd hre WithTop.coe_ne_top
    have him0 : z.im = 0 := by
      by_contra h
      have hne : ((z.im : ℚ) : ℚ_[3]) ≠ 0 := Rat.cast_ne_zero.mpr h
      rw [Padic.addValuation.apply hne] at him
      exact absurd him WithTop.coe_ne_top
    exact QuadraticAlgebra.ext hre0 him0
  · rintro rfl
    simp [(Padic.addValuation (p := 3)).map_zero]

private lemma gaussianRatThreeValuation_three :
    gaussianRatThreeValuation (3 : GaussianRat) = ((1 : ℤ) : WithTop ℤ) := by
  rw [gaussianRatThreeValuation_apply]
  change min (v3Rat (3 : GaussianRat).re) (v3Rat (3 : GaussianRat).im) = ((1 : ℤ) : WithTop ℤ)
  simp [v3Rat_three, v3Rat.map_zero]

private lemma gaussianRatThreeValuation_three_pow (k : ℕ) :
    gaussianRatThreeValuation ((3 : GaussianRat) ^ k) = ((k : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simp [gaussianRatThreeValuation.map_one]
  | succ n ih =>
    rw [pow_succ, gaussianRatThreeValuation.map_mul, ih, gaussianRatThreeValuation_three,
      ← WithTop.coe_add]
    push_cast; ring_nf

private lemma gaussianRatThreeValuation_intVal_three_pow (k : ℕ) :
    gaussianRatThreeValuation.intVal ((3 : GaussianRat) ^ k) = (k : ℤ) := by
  rw [AddValuation.intVal_def, gaussianRatThreeValuation_three_pow, WithTop.untopD_coe]

private lemma starRingEquiv_sq :
    (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toRingEquiv ^ 2 = 1 := by
  refine RingEquiv.ext fun z ↦ ?_
  have h := congrArg (fun σ ↦ σ z) QuadraticAlgebra.starAlgEquiv_gaussianRat_mul_self
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply] at h
  exact h

private lemma counterexampleFrob_sq_apply (v : Fin 2 → GaussianRat) :
    (ramifiedTwoByTwoOrdinarityCounterexample.linearizedFrobenius 2 starRingEquiv_sq) v =
      ![(3 : GaussianRat) ^ 2 * v 0, (3 : GaussianRat) ^ 10 * v 1] := by
  rw [LabeledFilteredPhiModule.linearizedFrobenius_apply,
    LabeledFilteredPhiModule.semilinearPow_succ,
    LabeledFilteredPhiModule.semilinearPow_succ,
    LabeledFilteredPhiModule.semilinearPow_zero]
  change counterexampleFrob (counterexampleFrob v) = _
  funext i
  fin_cases i
  · rw [counterexampleFrob_apply, counterexampleFrob_apply]
    simp; ring
  · rw [counterexampleFrob_apply, counterexampleFrob_apply]
    simp; ring

private lemma ramifiedCounterexample_hodgeSlopes_id
    (r : Fin (Module.finrank GaussianRat (Fin 2 → GaussianRat))) :
    ramifiedTwoByTwoOrdinarityCounterexample.hodgeSlopesAtTau (AlgHom.id ℚ GaussianRat) r =
      (![0, 10] : Fin 2 → ℤ) (r.cast (Module.finrank_fin_fun GaussianRat (n := 2))) := by
  let τ := AlgHom.id ℚ GaussianRat
  have hr : Module.finrank (TauScalar τ.toRingHom)
      (TauScalar τ.toRingHom ⊗[GaussianRat] (Fin 2 → GaussianRat)) = 2 := by
    rw [finrank_baseChange, Module.finrank_fin_fun]
  have hsorted : hodgeSlopesSorted
      (ramifiedTwoByTwoOrdinarityCounterexample.filTau τ) =
      ((![0, 10] : Fin 2 → ℤ) ∘ (finCongr hr)) ∘
        Tuple.sort ((![0, 10] : Fin 2 → ℤ) ∘ (finCongr hr)) := by
    rw [ramifiedCounterexample_filTau_id]
    exact hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv
      (isAdaptedZBasis_weightedTensorFiltration GaussianRat (TauScalar τ.toRingHom) ![0, 10])
      (finCongr hr)
  have hmono : Monotone ((![0, 10] : Fin 2 → ℤ) ∘ (finCongr hr)) := by
    have hsw : Monotone (![0, 10] : Fin 2 → ℤ) := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    exact hsw.comp (fun _ _ h ↦ h)
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at hsorted
  rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def]
  have hcast := congrFun hsorted
    (r.cast (by rw [finrank_baseChange, Module.finrank_fin_fun]))
  dsimp only [τ, Function.comp_apply, Equiv.refl_apply, finCongr_apply] at hcast
  exact hcast.trans (congrArg (![0, 10] : Fin 2 → ℤ) (Fin.ext rfl))

private lemma ramifiedCounterexample_hodgeSlopes_star
    (r : Fin (Module.finrank GaussianRat (Fin 2 → GaussianRat))) :
    ramifiedTwoByTwoOrdinarityCounterexample.hodgeSlopesAtTau
      (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom r =
      (![0, 2] : Fin 2 → ℤ) (r.cast (Module.finrank_fin_fun GaussianRat (n := 2))) := by
  let τ := (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom
  have hr : Module.finrank (TauScalar τ.toRingHom)
      (TauScalar τ.toRingHom ⊗[GaussianRat] (Fin 2 → GaussianRat)) = 2 := by
    rw [finrank_baseChange, Module.finrank_fin_fun]
  let e : Fin (Module.finrank (TauScalar τ.toRingHom)
      (TauScalar τ.toRingHom ⊗[GaussianRat] (Fin 2 → GaussianRat))) ≃ Fin 2 :=
    (finCongr hr).trans (Equiv.swap 0 1)
  have hsorted : hodgeSlopesSorted
      (ramifiedTwoByTwoOrdinarityCounterexample.filTau τ) =
      ((![2, 0] : Fin 2 → ℤ) ∘ e) ∘ Tuple.sort ((![2, 0] : Fin 2 → ℤ) ∘ e) := by
    rw [ramifiedCounterexample_filTau_star]
    exact hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv
      (isAdaptedZBasis_weightedTensorFiltration GaussianRat (TauScalar τ.toRingHom) ![2, 0]) e
  have hmono : Monotone ((![2, 0] : Fin 2 → ℤ) ∘ e) := by
    have hsw : Monotone ((![2, 0] : Fin 2 → ℤ) ∘ Equiv.swap 0 1) := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all
    exact hsw.comp (fun _ _ h ↦ h)
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at hsorted
  rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def]
  have hcast := congrFun hsorted
    (r.cast (by rw [finrank_baseChange, Module.finrank_fin_fun]))
  dsimp only [τ, Function.comp_apply, Equiv.refl_apply, e, Equiv.trans_apply] at hcast
  rcases r with ⟨rv, hrv⟩
  have hrc : rv < 2 := Nat.lt_of_lt_of_eq hrv (Module.finrank_fin_fun GaussianRat (n := 2))
  interval_cases rv
  · have hc : (finCongr hr) (Fin.cast (by rw [finrank_baseChange, Module.finrank_fin_fun])
        ⟨0, hrv⟩) = (0 : Fin 2) := Fin.ext rfl
    have hc2 : Fin.cast (Module.finrank_fin_fun GaussianRat (n := 2)) ⟨0, hrv⟩ = (0 : Fin 2) :=
      Fin.ext rfl
    rw [hc] at hcast
    rw [hc2]
    exact hcast.trans (by decide : (![2, 0] : Fin 2 → ℤ) (Equiv.swap 0 1 0) = (![0, 2] : Fin 2 →
      ℤ) 0)
  · have hc : (finCongr hr) (Fin.cast (by rw [finrank_baseChange, Module.finrank_fin_fun])
        ⟨1, hrv⟩) = (1 : Fin 2) := Fin.ext rfl
    have hc2 : Fin.cast (Module.finrank_fin_fun GaussianRat (n := 2)) ⟨1, hrv⟩ = (1 : Fin 2) :=
      Fin.ext rfl
    rw [hc] at hcast
    rw [hc2]
    exact hcast.trans (by decide : (![2, 0] : Fin 2 → ℤ) (Equiv.swap 0 1 1) = (![0, 2] : Fin 2 →
      ℤ) 1)

private lemma ramifiedCounterexample_span_e0_stable :
    ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable
      (Submodule.span GaussianRat {(Pi.single (0 : Fin 2) (1 : GaussianRat) : Fin 2 →
        GaussianRat)}) := by
  rw [LabeledFilteredPhiModule.isPhiNStable_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨3 * starAlgEquiv c, ?_⟩
    funext i
    change ((3 * starAlgEquiv c) • Pi.single (0 : Fin 2) (1 : GaussianRat)) i =
      (counterexampleFrob (c • Pi.single 0 1)) i
    fin_cases i
    · rw [counterexampleFrob_apply]; simp [mul_comm]
    · rw [counterexampleFrob_apply]; simp
  · change (0 : Fin 2 → GaussianRat) ∈ _
    exact Submodule.zero_mem _

private lemma ramifiedCounterexample_span_e1_stable :
    ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable
      (Submodule.span GaussianRat {(Pi.single (1 : Fin 2) (1 : GaussianRat) : Fin 2 →
        GaussianRat)}) := by
  rw [LabeledFilteredPhiModule.isPhiNStable_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨3 ^ 5 * starAlgEquiv c, ?_⟩
    funext i
    change ((3 ^ 5 * starAlgEquiv c) • Pi.single (1 : Fin 2) (1 : GaussianRat)) i =
      (counterexampleFrob (c • Pi.single 1 1)) i
    fin_cases i
    · rw [counterexampleFrob_apply]; simp
    · rw [counterexampleFrob_apply]; simp [mul_comm]
  · change (0 : Fin 2 → GaussianRat) ∈ _
    exact Submodule.zero_mem _

private lemma mem_weightedTensorFiltration_iff (K₀ K : Type*) [Field K₀] [Field K]
    [Algebra K₀ K] {n : ℕ} (w : Fin n → ℤ) (i : ℤ) (y : K ⊗[K₀] (Fin n → K₀)) :
    y ∈ weightedTensorFiltration K₀ K w i ↔
      ∀ j : Fin n, ((Pi.basisFun K₀ (Fin n)).baseChange K).repr y j ≠ 0 → i ≤ w j := by
  let b := (Pi.basisFun K₀ (Fin n)).baseChange K
  change y ∈ Submodule.span K (b '' {j : Fin n | i ≤ w j}) ↔ _
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, hk, rfl⟩
      intro j hj
      have hrep : b.repr (b k) j = if k = j then 1 else 0 := by
        rw [b.repr_self, Finsupp.single_apply]
      rw [hrep] at hj
      split_ifs at hj with hkj
      · exact hkj ▸ hk
      · exact absurd rfl hj
    | zero =>
      intro j hj
      simp at hj
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      intro j hj
      rw [map_add, Finsupp.coe_add, Pi.add_apply] at hj
      by_cases h1 : b.repr x₁ j = 0
      · exact hx₂ j (fun h2 ↦ hj (by dsimp only [b] at h1; rw [h1, h2, add_zero]))
      · exact hx₁ j h1
    | smul c x _ hx =>
      intro j hj
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hj
      exact hx j (right_ne_zero_of_mul hj)
  · intro hy
    rw [← b.sum_repr y]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : b.repr y j = 0
    · simp [hj]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hy j hj, rfl⟩)

private noncomputable def spanSingleEquiv (K₀ : Type*) [Field K₀] {n : ℕ} (j : Fin n) :
    (Fin 1 → K₀) ≃ₗ[K₀] Submodule.span K₀ {(Pi.single j (1 : K₀) : Fin n → K₀)} where
  toFun c := ⟨c 0 • Pi.single j (1 : K₀),
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
  invFun v := ![((Pi.basisFun K₀ (Fin n)).repr v.1) j]
  left_inv c := by
    funext k
    fin_cases k
    change (Pi.basisFun K₀ (Fin n)).repr (c 0 • Pi.single j (1 : K₀)) j = c 0
    have hsingle : (Pi.single j (1 : K₀) : Fin n → K₀) = Pi.basisFun K₀ (Fin n) j := by
      ext m; simp [Pi.basisFun_apply, Pi.single_apply]
    rw [map_smul, hsingle, (Pi.basisFun K₀ (Fin n)).repr_self, Finsupp.smul_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  right_inv v := by
    ext1
    rcases Submodule.mem_span_singleton.mp v.2 with ⟨c, hc⟩
    have hsingle : (Pi.single j (1 : K₀) : Fin n → K₀) = Pi.basisFun K₀ (Fin n) j := by
      ext m; simp [Pi.basisFun_apply, Pi.single_apply]
    change (((Pi.basisFun K₀ (Fin n)).repr (v : Fin n → K₀)) j) • Pi.single j (1 : K₀) = v.1
    rw [← hc, map_smul, hsingle, (Pi.basisFun K₀ (Fin n)).repr_self, Finsupp.smul_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  map_add' x y := by ext1; simp [add_smul]
  map_smul' r x := by ext1; simp [smul_smul]

private lemma pullback_weightedTensorFiltration_spanSingle {K₀ K : Type*} [Field K₀] [Field K]
    [Algebra K₀ K] {n : ℕ} (w : Fin n → ℤ) (j : Fin n) (i : ℤ) :
    Submodule.pullbackZFiltration
      (((Submodule.span K₀ {(Pi.single j (1 : K₀) : Fin n → K₀)}).subtype.comp
        (spanSingleEquiv K₀ j).toLinearMap).baseChange K)
      (weightedTensorFiltration K₀ K w) i =
      weightedTensorFiltration K₀ K (fun _ : Fin 1 ↦ w j) i := by
  let b1 := (Pi.basisFun K₀ (Fin 1)).baseChange K
  let bn := (Pi.basisFun K₀ (Fin n)).baseChange K
  let ι := ((Submodule.span K₀ {(Pi.single j (1 : K₀) : Fin n → K₀)}).subtype.comp
    (spanSingleEquiv K₀ j).toLinearMap).baseChange K
  have hι_basis : ι (b1 0) = bn j := by
    dsimp only [b1, bn, ι]
    rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
      LinearMap.comp_apply, Submodule.coe_subtype]
    have h0 : Pi.basisFun K₀ (Fin 1) 0 = ![1] := by
      ext k; fin_cases k; simp [Pi.basisFun_apply]
    have hj : Pi.basisFun K₀ (Fin n) j = (Pi.single j (1 : K₀) : Fin n → K₀) := by
      ext k; simp [Pi.basisFun_apply, Pi.single_apply]
    rw [h0, hj]
    simp [spanSingleEquiv]
  have hrepr : ∀ (x : K ⊗[K₀] (Fin 1 → K₀)) (k : Fin n),
      bn.repr (ι x) k = if k = j then b1.repr x 0 else 0 := by
    intro x k
    have hx : x = b1.repr x 0 • b1 0 := by
      conv_lhs => rw [← b1.sum_repr x]
      simp
    conv_lhs => rw [hx, map_smul, hι_basis, map_smul, bn.repr_self, Finsupp.smul_single,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  ext x
  rw [Submodule.pullbackZFiltration_def]
  change ι x ∈ weightedTensorFiltration K₀ K w i ↔
    x ∈ weightedTensorFiltration K₀ K (fun _ : Fin 1 ↦ w j) i
  rw [mem_weightedTensorFiltration_iff, mem_weightedTensorFiltration_iff]
  constructor
  · intro h k hk
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    have hj : bn.repr (ι x) j ≠ 0 := by
      rw [hrepr x j]
      simp only [↓reduceIte]
      exact hk
    exact h j hj
  · intro h k hk
    rw [hrepr x k] at hk
    split_ifs at hk with hkj
    · subst hkj; exact h 0 hk
    · exact absurd rfl hk

private lemma isExhaustiveSeparatedDecreasing_pullback_equiv {K U V : Type*} [DivisionRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (e : U ≃ₗ[K] V) {F : ℤ → Submodule K V} (hF : Submodule.IsExhaustiveSeparatedDecreasing F) :
    Submodule.IsExhaustiveSeparatedDecreasing (Submodule.pullbackZFiltration e.toLinearMap F) := by
  rw [Submodule.isExhaustiveSeparatedDecreasing_iff] at hF ⊢
  refine ⟨fun i j hij ↦ Submodule.comap_mono (hF.1 hij), ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hmap : ∀ i : ℤ, Submodule.comap e.toLinearMap (F i) =
        Submodule.map e.symm.toLinearMap (F i) :=
      fun i ↦ Submodule.comap_equiv_eq_map_symm e (F i)
    simp_rw [Submodule.pullbackZFiltration_def, hmap, ← Submodule.map_iSup, hF.2.1]
    exact Submodule.mem_map.mpr ⟨e x, trivial, e.symm_apply_apply x⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hex : e x ∈ ⨅ i, F i := by rw [Submodule.mem_iInf]; exact hx
    rw [hF.2.2, Submodule.mem_bot] at hex
    exact e.injective (by simpa using hex)

private lemma hodgeEndpoint_pullback_linearEquiv {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (e : U ≃ₗ[K] V) {F : ℤ → Submodule K V} (hF : Submodule.IsExhaustiveSeparatedDecreasing F) :
    Submodule.hodgeEndpoint (Submodule.pullbackZFiltration e.toLinearMap F) =
      Submodule.hodgeEndpoint F := by
  have hFe : Submodule.IsExhaustiveSeparatedDecreasing
      (Submodule.pullbackZFiltration e.toLinearMap F) :=
    isExhaustiveSeparatedDecreasing_pullback_equiv e hF
  rw [← sum_hodgeSlopesSorted (hF := hFe), ← sum_hodgeSlopesSorted (hF := hF)]
  have heq : Module.finrank K U = Module.finrank K V := e.finrank_eq
  rw [← Equiv.sum_comp (finCongr heq) (hodgeSlopesSorted F)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hodgeSlopesSorted_pullback_linearEquiv e hF r]
  rfl

private lemma hodgeEndpoint_weightedTensorFiltration_const {K₀ K : Type*} [Field K₀] [Field K]
    [Algebra K₀ K] (c : ℤ) :
    Submodule.hodgeEndpoint (weightedTensorFiltration K₀ K (fun _ : Fin 1 ↦ c)) = c := by
  have hr : Module.finrank K (K ⊗[K₀] (Fin 1 → K₀)) = 1 := by
    rw [finrank_baseChange, Module.finrank_fin_fun]
  have hsorted : hodgeSlopesSorted (weightedTensorFiltration K₀ K (fun _ : Fin 1 ↦ c)) =
      ((fun _ : Fin 1 ↦ c) ∘ (finCongr hr)) ∘
        Tuple.sort ((fun _ : Fin 1 ↦ c) ∘ (finCongr hr)) :=
    hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv
      (isAdaptedZBasis_weightedTensorFiltration K₀ K (fun _ : Fin 1 ↦ c)) (finCongr hr)
  have hmono : Monotone ((fun _ : Fin 1 ↦ c) ∘ (finCongr hr)) := fun _ _ _ ↦ le_rfl
  have hF := (isAdaptedZBasis_weightedTensorFiltration K₀ K
    (fun _ : Fin 1 ↦ c)).isExhaustiveSeparatedDecreasing
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono] at hsorted
  rw [← sum_hodgeSlopesSorted (hF := hF), hsorted]
  simp [hr]

private lemma toFilteredPhiNModule_semilinearPow_apply {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L]
    {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (τ : K₀ →ₐ[E] L) (k : ℕ) (x : D) :
    PaperLib.FilteredPhiNModule.semilinearPow (M.toFilteredPhiNModule τ) k x =
      M.semilinearPow k x := by
  induction k with
  | zero =>
    rw [PaperLib.FilteredPhiNModule.semilinearPow_zero,
      LabeledFilteredPhiModule.semilinearPow_zero]
  | succ k ih =>
    rw [PaperLib.FilteredPhiNModule.semilinearPow_succ,
      LabeledFilteredPhiModule.semilinearPow_succ,
      M.toFilteredPhiNModule_frobenius, ih]

private lemma toFilteredPhiNModule_linearizedFrobenius_apply {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L]
    {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (τ : K₀ →ₐ[E] L)
    (f : ℕ) (hσ : σ ^ f = 1) (x : D) :
    PaperLib.FilteredPhiNModule.linearizedFrobenius (M.toFilteredPhiNModule τ) f hσ x =
      M.linearizedFrobenius f hσ x := by
  rw [PaperLib.FilteredPhiNModule.linearizedFrobenius_apply,
    LabeledFilteredPhiModule.linearizedFrobenius_apply,
    toFilteredPhiNModule_semilinearPow_apply]

private lemma ramifiedCounterexample_span_subobject_endpoints (j : Fin 2)
    (hD' : ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable
      (Submodule.span GaussianRat {(Pi.single j (1 : GaussianRat) : Fin 2 → GaussianRat)})) :
    (ramifiedTwoByTwoOrdinarityCounterexample.subobject
      (Submodule.span GaussianRat {(Pi.single j (1 : GaussianRat) : Fin 2 → GaussianRat)})
      hD').totalHodgeEndpoint = (if j = 0 then 2 else 10) ∧
    (ramifiedTwoByTwoOrdinarityCounterexample.subobject
      (Submodule.span GaussianRat {(Pi.single j (1 : GaussianRat) : Fin 2 → GaussianRat)})
      hD').totalNewtonEndpoint gaussianRatThreeValuation = (if j = 0 then 2 else 10) := by
  let D' := Submodule.span GaussianRat {(Pi.single j (1 : GaussianRat) : Fin 2 → GaussianRat)}
  let M' := ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD'
  have h_tau : ∀ (τ : GaussianRat →ₐ[ℚ] GaussianRat),
      Submodule.hodgeEndpoint (M'.filTau τ) =
        if (τ omega).im = 1 then (if j = 0 then 0 else 10)
        else (if j = 0 then 2 else 0) := by
    intro τ
    let K := TauScalar τ.toRingHom
    let e : (K ⊗[GaussianRat] (Fin 1 → GaussianRat)) ≃ₗ[K] (K ⊗[GaussianRat] D') :=
      (spanSingleEquiv GaussianRat j).baseChange GaussianRat K _ _
    have hp : ∀ (w : Fin 2 → ℤ),
        Submodule.pullbackZFiltration e.toLinearMap
          (Submodule.pullbackZFiltration (D'.subtype.baseChange K)
            (weightedTensorFiltration GaussianRat K w)) =
          weightedTensorFiltration GaussianRat K (fun _ : Fin 1 ↦ w j) := by
      intro w
      ext i x
      rw [Submodule.pullbackZFiltration_def, Submodule.pullbackZFiltration_def,
        Submodule.mem_comap, Submodule.mem_comap]
      have hmem := congrArg (fun F ↦ x ∈ F)
        (pullback_weightedTensorFiltration_spanSingle (K := K) w j i)
      rw [Submodule.pullbackZFiltration_def, Submodule.mem_comap] at hmem
      change ((D'.subtype.baseChange K) ((e.toLinearMap) x) ∈ _) ↔ _
      have hcomp : ((D'.subtype.baseChange K).comp e.toLinearMap) =
          ((D'.subtype.comp (spanSingleEquiv GaussianRat j).toLinearMap).baseChange K) := by
        rw [LinearMap.baseChange_comp]; rfl
      rw [← LinearMap.comp_apply, hcomp]
      exact hmem.to_iff
    have hes : ∀ (w : Fin 2 → ℤ),
        Submodule.IsExhaustiveSeparatedDecreasing
          (Submodule.pullbackZFiltration (D'.subtype.baseChange K)
            (weightedTensorFiltration GaussianRat K w)) →
        Submodule.hodgeEndpoint
          (Submodule.pullbackZFiltration (D'.subtype.baseChange K)
            (weightedTensorFiltration GaussianRat K w)) = w j := by
      intro w hF
      rw [← hodgeEndpoint_pullback_linearEquiv e hF, hp w,
        hodgeEndpoint_weightedTensorFiltration_const]
    rw [LabeledFilteredPhiModule.subobject_filTau]
    rcases gaussianRat_algHom_eq_id_or_star τ with rfl | rfl
    · simp only [AlgHom.coe_id, id_eq, QuadraticAlgebra.im_omega, ↓reduceIte]
      have hfil : ramifiedTwoByTwoOrdinarityCounterexample.filTau (AlgHom.id ℚ GaussianRat) =
          weightedTensorFiltration GaussianRat K ![0, 10] := ramifiedCounterexample_filTau_id
      have hes_tau : Submodule.IsExhaustiveSeparatedDecreasing
          (M'.filTau (AlgHom.id ℚ GaussianRat)) :=
        M'.filTau_esd (AlgHom.id ℚ GaussianRat)
      rw [LabeledFilteredPhiModule.subobject_filTau, hfil] at hes_tau
      rw [hfil, hes ![0, 10] hes_tau]
      fin_cases j <;> simp
    · simp only [gaussianRat_star_im_ne_one, ↓reduceIte]
      have hfil : ramifiedTwoByTwoOrdinarityCounterexample.filTau
          (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom =
          weightedTensorFiltration GaussianRat K ![2, 0] := ramifiedCounterexample_filTau_star
      have hes_tau : Submodule.IsExhaustiveSeparatedDecreasing
          (M'.filTau (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom) :=
        M'.filTau_esd _
      rw [LabeledFilteredPhiModule.subobject_filTau, hfil] at hes_tau
      rw [hfil, hes ![2, 0] hes_tau]
      fin_cases j <;> simp
  have h_hodge : M'.totalHodgeEndpoint = if j = 0 then 2 else 10 := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def, sum_gaussianRat_algHom,
      h_tau (AlgHom.id ℚ GaussianRat),
      h_tau (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toAlgHom]
    simp only [AlgHom.coe_id, id_eq, QuadraticAlgebra.im_omega,
      gaussianRat_star_im_ne_one, ↓reduceIte]
    fin_cases j <;> norm_num
  have hsigma := (AddValuation.isUnramifiedPadicValuation_iff.mp
    isUnramifiedPadicValuation_gaussianRatThreeValuation).2
  let M₀ := M'.toFilteredPhiNModule (AlgHom.id ℚ GaussianRat)
  have hdet_eq := PaperLib.FilteredPhiNModule.intVal_det_linearizedFrobenius M₀ 2 starRingEquiv_sq
    hsigma
  let b' := (Pi.basisFun GaussianRat (Fin 1)).map (spanSingleEquiv GaussianRat j)
  let c_eig : GaussianRat := if j = 0 then (3 : GaussianRat) ^ 2 else (3 : GaussianRat) ^ 10
  have hlin_act : (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2
      starRingEquiv_sq).toLinearMap (b' 0) =
      c_eig • (b' 0) := by
    apply Subtype.ext
    change ((PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2 starRingEquiv_sq) (b' 0) :
        Fin 2 → GaussianRat) =
      (c_eig • (b' 0) : Fin 2 → GaussianRat)
    rw [toFilteredPhiNModule_linearizedFrobenius_apply,
      LabeledFilteredPhiModule.coe_subobject_linearizedFrobenius]
    have hb0 : ((b' 0 : D') : Fin 2 → GaussianRat) = Pi.single j 1 := by
      simp [b', spanSingleEquiv, Pi.basisFun_apply]
    rw [hb0, counterexampleFrob_sq_apply]
    fin_cases j
    · funext k; fin_cases k <;> simp [c_eig]
    · funext k; fin_cases k <;> simp [c_eig]
  have hmat : LinearMap.toMatrix b' b'
      (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2 starRingEquiv_sq).toLinearMap =
      Matrix.of fun _ _ ↦ c_eig := by
    refine Matrix.ext fun k m ↦ ?_
    fin_cases k; fin_cases m
    rw [LinearMap.toMatrix_apply]
    change (b'.repr ((PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2
      starRingEquiv_sq).toLinearMap (b' 0))) 0 = c_eig
    rw [hlin_act, map_smul, b'.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hdet : LinearMap.det (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2
      starRingEquiv_sq).toLinearMap = c_eig := by
    rw [← LinearMap.det_toMatrix b', hmat, Matrix.det_fin_one]
    rfl
  rw [hdet] at hdet_eq
  have hval_ceig : gaussianRatThreeValuation.intVal c_eig = if j = 0 then 2 else 10 := by
    fin_cases j
    · simpa [c_eig] using gaussianRatThreeValuation_intVal_three_pow 2
    · simpa [c_eig] using gaussianRatThreeValuation_intVal_three_pow 10
  have h_ne : M'.frobenius.newtonEndpoint gaussianRatThreeValuation = if j = 0 then 1 else 5 := by
    rw [← M'.toFilteredPhiNModule_frobenius (AlgHom.id ℚ GaussianRat)]
    change M₀.newtonEndpoint gaussianRatThreeValuation = _
    rw [hval_ceig] at hdet_eq
    fin_cases j <;> simp at hdet_eq ⊢ <;> omega
  have h_newton : M'.totalNewtonEndpoint gaussianRatThreeValuation = if j = 0 then 2 else 10 := by
    rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def, card_gaussianRat_algHom, h_ne]
    fin_cases j <;> simp
  exact ⟨h_hodge, h_newton⟩

private lemma ramifiedCounterexample_subobject_finrank_one
    (D' : Submodule GaussianRat (Fin 2 → GaussianRat))
    (hD' : ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable D')
    (hdim : Module.finrank GaussianRat D' = 1) :
    D' = Submodule.span GaussianRat
        {(Pi.single (0 : Fin 2) (1 : GaussianRat) : Fin 2 → GaussianRat)} ∨
      D' = Submodule.span GaussianRat
        {(Pi.single (1 : Fin 2) (1 : GaussianRat) : Fin 2 → GaussianRat)} := by
  have hne_bot : D' ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨u, hu_mem, hu_ne⟩
  have hspan : Submodule.span GaussianRat {u} = D' := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)) ?_
    rw [finrank_span_singleton hu_ne, hdim]
  have hfrob_mem : ramifiedTwoByTwoOrdinarityCounterexample.frobenius u ∈ D' :=
    (LabeledFilteredPhiModule.isPhiNStable_iff.mp hD').1 u hu_mem
  rw [← hspan, Submodule.mem_span_singleton] at hfrob_mem
  rcases hfrob_mem with ⟨c, hc⟩
  have hsigma := (AddValuation.isUnramifiedPadicValuation_iff.mp
    isUnramifiedPadicValuation_gaussianRatThreeValuation).2
  have hc0 : u 0 ≠ 0 → gaussianRatThreeValuation c = ((1 : ℤ) : WithTop ℤ) := by
    intro hu0
    have hcoord := (congrFun hc 0).symm
    change (ramifiedTwoByTwoOrdinarityCounterexample.frobenius u) 0 = (c • u) 0 at hcoord
    change 3 * starAlgEquiv (u 0) = c * u 0 at hcoord
    have hv_eq := congrArg gaussianRatThreeValuation hcoord
    have hsig0 := (AddValuation.isSigmaInvariant_iff.mp hsigma) (u 0)
    change gaussianRatThreeValuation (starAlgEquiv (u 0)) =
      gaussianRatThreeValuation (u 0) at hsig0
    rw [gaussianRatThreeValuation.map_mul, gaussianRatThreeValuation.map_mul,
      gaussianRatThreeValuation_three, hsig0] at hv_eq
    have hvu0 : gaussianRatThreeValuation (u 0) ≠ ⊤ := by
      rw [ne_eq, gaussianRatThreeValuation_eq_top_iff]; exact hu0
    cases hvc : gaussianRatThreeValuation c with
    | top =>
      rw [hvc, WithTop.top_add] at hv_eq
      cases hvu : gaussianRatThreeValuation (u 0) with
      | top => exact absurd hvu hvu0
      | coe a =>
        rw [hvu, ← WithTop.coe_add] at hv_eq
        exact absurd hv_eq WithTop.coe_ne_top
    | coe kc =>
      cases hvu : gaussianRatThreeValuation (u 0) with
      | top => exact absurd hvu hvu0
      | coe a =>
        rw [hvc, hvu, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv_eq
        rw [WithTop.coe_eq_coe]; omega
  have hc1 : u 1 ≠ 0 → gaussianRatThreeValuation c = ((5 : ℤ) : WithTop ℤ) := by
    intro hu1
    have hcoord := (congrFun hc 1).symm
    change (ramifiedTwoByTwoOrdinarityCounterexample.frobenius u) 1 = (c • u) 1 at hcoord
    change 3 ^ 5 * starAlgEquiv (u 1) = c * u 1 at hcoord
    have hv_eq := congrArg gaussianRatThreeValuation hcoord
    have hsig1 := (AddValuation.isSigmaInvariant_iff.mp hsigma) (u 1)
    change gaussianRatThreeValuation (starAlgEquiv (u 1)) =
      gaussianRatThreeValuation (u 1) at hsig1
    rw [gaussianRatThreeValuation.map_mul, gaussianRatThreeValuation.map_mul,
      gaussianRatThreeValuation_three_pow 5, hsig1] at hv_eq
    have hvu1 : gaussianRatThreeValuation (u 1) ≠ ⊤ := by
      rw [ne_eq, gaussianRatThreeValuation_eq_top_iff]; exact hu1
    cases hvc : gaussianRatThreeValuation c with
    | top =>
      rw [hvc, WithTop.top_add] at hv_eq
      cases hvu : gaussianRatThreeValuation (u 1) with
      | top => exact absurd hvu hvu1
      | coe a =>
        rw [hvu, ← WithTop.coe_add] at hv_eq
        exact absurd hv_eq WithTop.coe_ne_top
    | coe kc =>
      cases hvu : gaussianRatThreeValuation (u 1) with
      | top => exact absurd hvu hvu1
      | coe a =>
        rw [hvc, hvu, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv_eq
        rw [WithTop.coe_eq_coe]; omega
  by_cases hu1 : u 1 = 0
  · left
    have hu0 : u 0 ≠ 0 := by
      intro h0
      exact hu_ne (by funext i; fin_cases i <;> simp [h0, hu1])
    have hu_eq : u = u 0 • (Pi.single (0 : Fin 2) (1 : GaussianRat) : Fin 2 → GaussianRat) := by
      funext i; fin_cases i <;> simp [hu1]
    rw [← hspan, hu_eq, Submodule.span_singleton_smul_eq (IsUnit.mk0 (u 0) hu0)]
  · right
    have hu0 : u 0 = 0 := by
      by_contra h0
      have h1 := hc0 h0
      have h5 := hc1 hu1
      rw [h1, WithTop.coe_eq_coe] at h5
      omega
    have hu_eq : u = u 1 • (Pi.single (1 : Fin 2) (1 : GaussianRat) : Fin 2 → GaussianRat) := by
      funext i; fin_cases i <;> simp [hu0]
    rw [← hspan, hu_eq, Submodule.span_singleton_smul_eq (IsUnit.mk0 (u 1) hu1)]

private lemma ramifiedCounterexample_total_endpoints :
    ramifiedTwoByTwoOrdinarityCounterexample.totalHodgeEndpoint = 12 ∧
      ramifiedTwoByTwoOrdinarityCounterexample.totalNewtonEndpoint gaussianRatThreeValuation =
        12 := by
  have hhodge : ramifiedTwoByTwoOrdinarityCounterexample.totalHodgeEndpoint = 12 := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def, sum_gaussianRat_algHom,
      ← LabeledFilteredPhiModule.sum_hodgeSlopesAtTau,
      ← LabeledFilteredPhiModule.sum_hodgeSlopesAtTau]
    have hsum : ∀ (f : Fin (Module.finrank GaussianRat (Fin 2 → GaussianRat)) → ℤ),
        (∑ r, f r) = f ⟨0, by rw [Module.finrank_fin_fun]; decide⟩ +
          f ⟨1, by rw [Module.finrank_fin_fun]; decide⟩ := by
      intro f
      rw [← Equiv.sum_comp (finCongr (Module.finrank_fin_fun GaussianRat (n := 2))).symm f,
        Fin.sum_univ_two]
      rfl
    rw [hsum, hsum, ramifiedCounterexample_hodgeSlopes_id, ramifiedCounterexample_hodgeSlopes_id,
      ramifiedCounterexample_hodgeSlopes_star, ramifiedCounterexample_hodgeSlopes_star]
    norm_num
  have hsigma := (AddValuation.isUnramifiedPadicValuation_iff.mp
    isUnramifiedPadicValuation_gaussianRatThreeValuation).2
  let M₀ := ramifiedTwoByTwoOrdinarityCounterexample.toFilteredPhiNModule (AlgHom.id ℚ GaussianRat)
  have hdet_eq := PaperLib.FilteredPhiNModule.intVal_det_linearizedFrobenius M₀ 2 starRingEquiv_sq
    hsigma
  let b := Pi.basisFun GaussianRat (Fin 2)
  have hmat : LinearMap.toMatrix b b
      (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2 starRingEquiv_sq).toLinearMap =
      Matrix.diagonal ![(3 : GaussianRat) ^ 2, (3 : GaussianRat) ^ 10] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix_apply]
    change (b.repr ((PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2
      starRingEquiv_sq) (b j))) i = _
    rw [toFilteredPhiNModule_linearizedFrobenius_apply, counterexampleFrob_sq_apply]
    fin_cases i <;> fin_cases j <;> simp [b, Pi.basisFun_apply]
  have hdet : LinearMap.det (PaperLib.FilteredPhiNModule.linearizedFrobenius M₀ 2
      starRingEquiv_sq).toLinearMap =
      (3 : GaussianRat) ^ 12 := by
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
    simp; ring
  rw [hdet, gaussianRatThreeValuation_intVal_three_pow 12] at hdet_eq
  have hne : ramifiedTwoByTwoOrdinarityCounterexample.frobenius.newtonEndpoint
      gaussianRatThreeValuation = 6 := by
    rw [← ramifiedTwoByTwoOrdinarityCounterexample.toFilteredPhiNModule_frobenius
      (AlgHom.id ℚ GaussianRat)]
    change M₀.newtonEndpoint gaussianRatThreeValuation = 6
    omega
  have hnewton : ramifiedTwoByTwoOrdinarityCounterexample.totalNewtonEndpoint
      gaussianRatThreeValuation = 12 := by
    rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def, card_gaussianRat_algHom, hne]
    norm_num
  exact ⟨hhodge, hnewton⟩

private lemma totalEndpoints_subsingleton {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (hdim : Module.finrank K₀ D = 0)
    (M : LabeledFilteredPhiModule p K₀ σ E L D)
    {σ_inv : AddValuation K₀ (WithTop ℤ)} :
    M.totalHodgeEndpoint = 0 ∧ M.totalNewtonEndpoint σ_inv = 0 := by
  let _hsub : Subsingleton D := Module.finrank_zero_iff.mp hdim
  have hh : M.totalHodgeEndpoint = 0 := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [← M.sum_hodgeSlopesAtTau τ]
    refine Finset.sum_eq_zero fun r _ ↦ absurd r.2 (by omega)
  have hn : M.frobenius.newtonEndpoint σ_inv = 0 := by
    rw [LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
    have hdet : ((Module.finBasis K₀ D).semilinearToMatrix M.frobenius.toLinearMap).det = 1 := by
      let _hEmpty : IsEmpty (Fin (Module.finrank K₀ D)) := by rw [hdim]; exact Fin.isEmpty
      exact Matrix.det_isEmpty
    rw [hdet, AddValuation.intVal_one]
  refine ⟨hh, ?_⟩
  rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def, hn, mul_zero]

private lemma totalEndpoints_subobject_top {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D)
    (hT : M.IsPhiNStable ⊤)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    (M.subobject ⊤ hT).totalHodgeEndpoint = M.totalHodgeEndpoint ∧
      (M.subobject ⊤ hT).totalNewtonEndpoint v = M.totalNewtonEndpoint v := by
  have hh : (M.subobject ⊤ hT).totalHodgeEndpoint = M.totalHodgeEndpoint := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def,
      LabeledFilteredPhiModule.totalHodgeEndpoint_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [LabeledFilteredPhiModule.subobject_filTau]
    have heq : (⊤ : Submodule K₀ D).subtype.baseChange (TauScalar τ.toRingHom) =
        ((Submodule.topEquiv : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D).baseChange K₀
          (TauScalar τ.toRingHom) _ _).toLinearMap := by
      ext x; rfl
    rw [heq]
    exact hodgeEndpoint_pullback_linearEquiv
      ((Submodule.topEquiv : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D).baseChange K₀
        (TauScalar τ.toRingHom) _ _) (M.filTau_esd τ)
  have hn : (M.subobject ⊤ hT).frobenius.newtonEndpoint v = M.frobenius.newtonEndpoint v :=
    (PaperLib.FilteredPhiNModule.newtonEndpoint_eq_of_equiv hv
      (Submodule.topEquiv : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D)
      (M.subobject ⊤ hT).frobenius M.frobenius
      (fun x ↦ (M.coe_subobject_frobenius ⊤ hT x).symm)).symm
  refine ⟨hh, ?_⟩
  rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def,
    LabeledFilteredPhiModule.totalNewtonEndpoint_def, hn]

/-- `ramifiedTwoByTwoOrdinarityCounterexample` is weakly admissible with a flag but not ordinary. -/
theorem not_isOrdinary_ramifiedTwoByTwoOrdinarityCounterexample :
    ramifiedTwoByTwoOrdinarityCounterexample.IsWeaklyAdmissible gaussianRatThreeValuation ∧
      HasWeaklyAdmissibleFlag ramifiedTwoByTwoOrdinarityCounterexample gaussianRatThreeValuation ∧
        ∃ (hσ2 : (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toRingEquiv ^ 2 = 1)
          (hsplit : ((ramifiedTwoByTwoOrdinarityCounterexample.linearizedFrobenius 2
            hσ2).toLinearMap.charpoly).Splits),
          ¬ IsOrdinaryLabeledFilteredPhiModule ramifiedTwoByTwoOrdinarityCounterexample 2
            hσ2 gaussianRatThreeValuation hsplit := by
  have hsigma := (AddValuation.isUnramifiedPadicValuation_iff.mp
    isUnramifiedPadicValuation_gaussianRatThreeValuation).2
  have htot := ramifiedCounterexample_total_endpoints
  have hWA : ramifiedTwoByTwoOrdinarityCounterexample.IsWeaklyAdmissible
      gaussianRatThreeValuation := by
    rw [LabeledFilteredPhiModule.isWeaklyAdmissible_iff]
    refine ⟨htot.1.trans htot.2.symm, fun D' hD' ↦ ?_⟩
    have hle2 : Module.finrank GaussianRat D' ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le D'
    rcases lt_or_eq_of_le hle2 with hlt2 | heq2
    · have h01 : Module.finrank GaussianRat D' = 0 ∨ Module.finrank GaussianRat D' = 1 := by omega
      rcases h01 with h0 | h1
      · rcases totalEndpoints_subsingleton h0
          (ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD') with ⟨hh0, hn0⟩
        rw [hh0, hn0]
      · rcases ramifiedCounterexample_subobject_finrank_one D' hD' h1 with rfl | rfl
        · rcases ramifiedCounterexample_span_subobject_endpoints 0 hD' with ⟨hh, hn⟩
          rw [hh, hn]
        · rcases ramifiedCounterexample_span_subobject_endpoints 1 hD' with ⟨hh, hn⟩
          rw [hh, hn]
    · have htop : D' = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [heq2, Module.finrank_fin_fun])
      subst htop
      rcases totalEndpoints_subobject_top ramifiedTwoByTwoOrdinarityCounterexample hD' hsigma
        with ⟨hhT, hnT⟩
      rw [hhT, hnT, htot.1, htot.2]
  have hbot_stable : ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable ⊥ := by
    rw [LabeledFilteredPhiModule.isPhiNStable_iff]
    exact ⟨fun x hx ↦ by simp only [Submodule.mem_bot] at hx; subst hx; exact map_zero _,
      fun x hx ↦ by simp only [Submodule.mem_bot] at hx; subst hx; exact map_zero _⟩
  have htop_stable : ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable ⊤ := by
    rw [LabeledFilteredPhiModule.isPhiNStable_iff]
    exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  let e0Sub := Submodule.span GaussianRat
    {(Pi.single (0 : Fin 2) (1 : GaussianRat) : Fin 2 → GaussianRat)}
  have hflag : HasWeaklyAdmissibleFlag ramifiedTwoByTwoOrdinarityCounterexample
      gaussianRatThreeValuation := by
    rw [hasWeaklyAdmissibleFlag_iff]
    let U : Fin (Module.finrank GaussianRat (Fin 2 → GaussianRat) + 1) →
        Submodule GaussianRat (Fin 2 → GaussianRat) :=
      fun j ↦ if j.1 = 0 then ⊥ else if j.1 = 1 then e0Sub else ⊤
    have hU : ∀ j, ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable (U j) := by
      intro j
      dsimp only [U]
      split_ifs
      · exact hbot_stable
      · exact ramifiedCounterexample_span_e0_stable
      · exact htop_stable
    have h_bot : ∀ (D' : Submodule GaussianRat (Fin 2 → GaussianRat))
        (hD' : ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable D'),
        D' = ⊥ →
        (ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD').totalHodgeEndpoint =
          (ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD').totalNewtonEndpoint
            gaussianRatThreeValuation := by
      rintro D' hD' rfl
      rcases totalEndpoints_subsingleton (by simp)
        (ramifiedTwoByTwoOrdinarityCounterexample.subobject ⊥ hD') with ⟨h0, h1⟩
      exact h0.trans h1.symm
    have h_e0 : ∀ (D' : Submodule GaussianRat (Fin 2 → GaussianRat))
        (hD' : ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable D'),
        D' = e0Sub →
        (ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD').totalHodgeEndpoint =
          (ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD').totalNewtonEndpoint
            gaussianRatThreeValuation := by
      rintro D' hD' rfl
      exact (ramifiedCounterexample_span_subobject_endpoints 0 hD').1.trans
        (ramifiedCounterexample_span_subobject_endpoints 0 hD').2.symm
    have h_top : ∀ (D' : Submodule GaussianRat (Fin 2 → GaussianRat))
        (hD' : ramifiedTwoByTwoOrdinarityCounterexample.IsPhiNStable D'),
        D' = ⊤ →
        (ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD').totalHodgeEndpoint =
          (ramifiedTwoByTwoOrdinarityCounterexample.subobject D' hD').totalNewtonEndpoint
            gaussianRatThreeValuation := by
      rintro D' hD' rfl
      rcases totalEndpoints_subobject_top ramifiedTwoByTwoOrdinarityCounterexample hD' hsigma
        with ⟨h0, h1⟩
      rw [h0, h1, htot.1, htot.2]
    refine ⟨U, hU, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only [U]
      have hlast : (Fin.last (Module.finrank GaussianRat (Fin 2 → GaussianRat))).1 = 2 := by
        rw [Fin.val_last, Module.finrank_fin_fun]
      rw [hlast]
      simp
    · intro i j hij
      dsimp only [U]
      split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top |
        (exfalso; have := Fin.le_def.mp hij; omega)
    · intro j
      refine isWeaklyAdmissible_subobject_of_totalEndpoints_eq hsigma hWA (hU j) ?_
      have hj : j.1 ≤ 2 :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq j.2 (by rw [Module.finrank_fin_fun]))
      interval_cases hjj : j.1
      · exact h_bot (U j) (hU j) (by dsimp only [U]; simp [hjj])
      · exact h_e0 (U j) (hU j) (by dsimp only [U]; simp [hjj])
      · exact h_top (U j) (hU j) (by dsimp only [U]; simp [hjj])
    · intro j
      have hj : j.1 < 2 := Nat.lt_of_lt_of_eq j.2 (Module.finrank_fin_fun GaussianRat (n := 2))
      interval_cases hjj : j.1
      · have hUc : U j.castSucc = ⊥ := by
          dsimp only [U]; simp [hjj]
        have hUs : U j.succ = e0Sub := by
          dsimp only [U]; simp [hjj]
        rw [hUc, hUs, finrank_bot, zero_add]
        exact finrank_span_singleton (by intro h; have := congrFun h 0; simp at this)
      · have hUc : U j.castSucc = e0Sub := by
          dsimp only [U]; simp [hjj]
        have hUs : U j.succ = ⊤ := by
          dsimp only [U]; simp [hjj]
        rw [hUc, hUs, finrank_span_singleton (by intro h; have := congrFun h 0; simp at this),
          finrank_top, Module.finrank_fin_fun]
  have hcp : (ramifiedTwoByTwoOrdinarityCounterexample.linearizedFrobenius 2
      starRingEquiv_sq).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C ((3 : GaussianRat) ^ 2)) *
        (Polynomial.X - Polynomial.C ((3 : GaussianRat) ^ 10)) := by
    have hlin : (ramifiedTwoByTwoOrdinarityCounterexample.linearizedFrobenius 2
        starRingEquiv_sq).toLinearMap =
        Matrix.toLin' (Matrix.diagonal ![(3 : GaussianRat) ^ 2, (3 : GaussianRat) ^ 10]) := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      rw [LinearEquiv.coe_coe, counterexampleFrob_sq_apply, Matrix.toLin'_apply,
        Matrix.mulVec_diagonal]
      fin_cases i <;> simp
    rw [hlin, Matrix.charpoly_toLin', Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hsplit : (ramifiedTwoByTwoOrdinarityCounterexample.linearizedFrobenius 2
      starRingEquiv_sq).toLinearMap.charpoly.Splits := by
    rw [hcp]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _) (Polynomial.Splits.X_sub_C _)
  refine ⟨hWA, hflag, starRingEquiv_sq, hsplit, fun hord ↦ ?_⟩
  rw [isOrdinaryLabeledFilteredPhiModule_iff] at hord
  have h0 := hord ⟨0, by rw [Module.finrank_fin_fun]; decide⟩
  have havg : ramifiedTwoByTwoOrdinarityCounterexample.avgHodgeSlopes
      ⟨0, by rw [Module.finrank_fin_fun]; decide⟩ = 0 := by
    rw [LabeledFilteredPhiModule.avgHodgeSlopes_def]
    dsimp only
    rw [sum_gaussianRat_algHom, ramifiedCounterexample_hodgeSlopes_id,
      ramifiedCounterexample_hodgeSlopes_star, card_gaussianRat_algHom]
    simp
  have hnewt : ramifiedTwoByTwoOrdinarityCounterexample.linearizedNewtonSlopes 2
      starRingEquiv_sq gaussianRatThreeValuation hsplit
      ⟨0, by rw [Module.finrank_fin_fun]; decide⟩ = 1 := by
    have hroots : ((ramifiedTwoByTwoOrdinarityCounterexample.linearizedFrobenius 2
        starRingEquiv_sq).toLinearMap.charpoly).roots =
        {(3 : GaussianRat) ^ 2, (3 : GaussianRat) ^ 10} := by
      rw [hcp, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hsort : (({(3 : GaussianRat) ^ 2, (3 : GaussianRat) ^ 10} : Multiset GaussianRat).map
        fun α ↦ (gaussianRatThreeValuation.intVal α : ℚ) / ((2 : ℕ) : ℚ)).sort (· ≤ ·) =
        [1, 5] := by
      have hm : (({(3 : GaussianRat) ^ 2, (3 : GaussianRat) ^ 10} : Multiset GaussianRat).map
          fun α ↦ (gaussianRatThreeValuation.intVal α : ℚ) / ((2 : ℕ) : ℚ)) =
          (1 ::ₘ ({5} : Multiset ℚ)) := by
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          gaussianRatThreeValuation_intVal_three_pow]
        norm_num
      rw [hm, Multiset.sort_cons (1 : ℚ) ({5} : Multiset ℚ) (· ≤ ·) (fun b hb ↦ by
        simp only [Multiset.mem_singleton] at hb; subst hb; norm_num),
        Multiset.sort_singleton]
    rw [LabeledFilteredPhiModule.linearizedNewtonSlopes_def]
    simp only [hroots, hsort]
    rfl
  rw [havg, hnewt] at h0
  norm_num at h0

end RamifiedCounterexample
end PaperLib.PadicHodge
