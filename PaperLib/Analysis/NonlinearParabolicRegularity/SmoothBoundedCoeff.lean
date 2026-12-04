module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceSeeley
public import TauCeti.Analysis.PDE.Regularity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# Smooth Bounded-Derivative Multipliers and Half-Space Difference Quotients

This module provides reusable analytic primitives for higher-order elliptic boundary regularity:

1. **Smooth globally bounded-derivative functions** (`HasBoundedDerivs`): closure under constants,
   ring operations, directional derivatives, and positive reciprocals, plus global multiplication on
   `W^{k,2}(Ω)` for any open set `Ω ⊆ ℝⁿ` (`exists_wkp_mul_of_hasBoundedDerivs`).
2. **Smooth uniformly elliptic coefficient fields** (`IsSmoothEllipticCoeff`): global Lipschitz
   bound, `L∞` energy integrand, and bounded-derivative reciprocal diagonal entries.
3. **Half-space tangential difference quotients**: the general `H¹(H)` difference-quotient norm
   bound without zero boundary values (`norm_value_differenceQuotient_halfSpaceN_le`), weak `L²(H)`
   convergence `D^t_τ u ⇀ ∂_τ u`, `H¹₀(H)` preservation under tangential differentiation, and the
   general interior normal-direction second-derivative lemma.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace BigOperators

namespace TauCeti.PDE

/-! ### Section 1: Smooth bounded-derivative functions and `W^{k,2}` multiplication -/

/-- A smooth scalar function on `ℝⁿ` whose iterated Fréchet derivatives of every order are
globally bounded. -/
def HasBoundedDerivs {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ r : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ r g x‖ ≤ M

@[simp]
theorem hasBoundedDerivs_const {n : ℕ} (c : ℝ) :
    HasBoundedDerivs (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  refine ⟨contDiff_const, fun r ↦ ?_⟩
  cases r with
  | zero =>
    refine ⟨|c|, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ r =>
    refine ⟨0, fun x ↦ ?_⟩
    simp [iteratedFDeriv_succ_const]

theorem HasBoundedDerivs.contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) : ContDiff ℝ ∞ g :=
  hg.1

theorem HasBoundedDerivs.bound_nonneg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ r g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg.2 r
  exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩

theorem HasBoundedDerivs.bound_zero {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hg.bound_nonneg 0
  refine ⟨M, hM0, fun x ↦ ?_⟩
  simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM x

theorem HasBoundedDerivs.memLp_top {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    MemLp g ⊤ μ := by
  obtain ⟨M, _, hM⟩ := hg.bound_zero
  exact memLp_top_of_bound hg.1.continuous.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

theorem HasBoundedDerivs.lipschitzWith {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) :
    ∃ K : ℝ≥0, LipschitzWith K g := by
  obtain ⟨M, hM0, hM⟩ := hg.bound_nonneg 1
  let K : ℝ≥0 := ⟨M, hM0⟩
  refine ⟨K, lipschitzWith_of_nnNorm_fderiv_le (hg.1.differentiable (by simp)) fun x ↦ ?_⟩
  change (‖fderiv ℝ g x‖₊ : ℝ) ≤ (K : ℝ)
  rw [coe_nnNorm, ← norm_iteratedFDeriv_one]
  exact hM x

theorem HasBoundedDerivs.of_hasCompactSupport {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) : HasBoundedDerivs g := by
  refine ⟨hg, fun r ↦ ?_⟩
  have hcont : Continuous (iteratedFDeriv ℝ r g) :=
    hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hM x hx).trans (le_max_left _ _)
  · have h0 : iteratedFDeriv ℝ r g x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_iteratedFDeriv_subset r h)
    rw [h0, norm_zero]
    exact le_max_right _ _

theorem HasBoundedDerivs.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasBoundedDerivs f) (hg : HasBoundedDerivs g) :
    HasBoundedDerivs (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun r ↦ ?_⟩
  obtain ⟨Mf, hMf⟩ := hf.2 r
  obtain ⟨Mg, hMg⟩ := hg.2 r
  refine ⟨Mf + Mg, fun x ↦ ?_⟩
  have h1 : ContDiffAt ℝ r f x := (hf.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have h2 : ContDiffAt ℝ r g x := (hg.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [show (fun y ↦ f y + g y) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hMf x) (hMg x))

theorem HasBoundedDerivs.neg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) : HasBoundedDerivs (fun x ↦ -g x) := by
  refine ⟨hg.1.neg, fun r ↦ ?_⟩
  obtain ⟨M, hM⟩ := hg.2 r
  refine ⟨M, fun x ↦ ?_⟩
  rw [show (fun y ↦ -g y) = -g from rfl, iteratedFDeriv_neg_apply, norm_neg]
  exact hM x

theorem HasBoundedDerivs.sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasBoundedDerivs f) (hg : HasBoundedDerivs g) :
    HasBoundedDerivs (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasBoundedDerivs.mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasBoundedDerivs f) (hg : HasBoundedDerivs g) :
    HasBoundedDerivs (fun x ↦ f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun r ↦ ?_⟩
  choose Mf hMf0 hMf using fun i ↦ hf.bound_nonneg i
  choose Mg hMg0 hMg using fun i ↦ hg.bound_nonneg i
  refine ⟨∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * Mf i * Mg (r - i), fun x ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (WithTop.coe_le_coe.mpr le_top)).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := hMf i x
  have h2 := hMg (r - i) x
  have h02 := norm_nonneg (iteratedFDeriv ℝ (r - i) g x)
  have hch : (0 : ℝ) ≤ (r.choose i : ℝ) := Nat.cast_nonneg _
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h02 (hMf0 i)) hch

theorem HasBoundedDerivs.fderiv_apply {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) (v : EuclideanSpace ℝ (Fin n)) :
    HasBoundedDerivs (fun x ↦ fderiv ℝ g x v) := by
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hfg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.1.fderiv_right (by simp)
  have hcomp : (fun x ↦ fderiv ℝ g x v) = ev ∘ fderiv ℝ g := rfl
  refine ⟨hcomp ▸ ev.contDiff.comp hfg, fun r ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := hg.bound_nonneg (r + 1)
  refine ⟨‖ev‖ * M, fun x ↦ ?_⟩
  rw [hcomp]
  calc ‖iteratedFDeriv ℝ r (ev ∘ fderiv ℝ g) x‖
      ≤ ‖ev‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ g) x‖ :=
        ev.norm_iteratedFDeriv_comp_left hfg.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _ = ‖ev‖ * ‖iteratedFDeriv ℝ (r + 1) g x‖ := by rw [norm_iteratedFDeriv_fderiv]
    _ ≤ ‖ev‖ * M := mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

theorem HasBoundedDerivs.inv_of_pos_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : ℝ} (hc : 0 < c) (hge : ∀ x, c ≤ g x) (hg : HasBoundedDerivs g) :
    HasBoundedDerivs (fun x ↦ (g x)⁻¹) := by
  have hne : ∀ x, g x ≠ 0 := fun x ↦ (hc.trans_le (hge x)).ne'
  have hcd : ContDiff ℝ ∞ (fun x ↦ (g x)⁻¹) := hg.1.inv hne
  have hfg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.1.fderiv_right (by simp)
  have hfd_inv : fderiv ℝ (fun y ↦ (g y)⁻¹) =
      fun y ↦ (-((g y)⁻¹ * (g y)⁻¹)) • fderiv ℝ g y := by
    funext y
    have hd : HasFDerivAt (fun z ↦ (g z)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(g y ^ 2)⁻¹)).comp (fderiv ℝ g y)) y :=
      (hasFDerivAt_inv (hne y)).comp y (hg.1.differentiable (by simp) y).hasFDerivAt
    rw [hd.fderiv]
    ext v
    simp [sq, mul_comm]
  have hmain : ∀ m : ℕ, ∀ r ≤ m,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ r (fun y ↦ (g y)⁻¹) x‖ ≤ M := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun x ↦ ?_⟩
      have hpos : 0 < (g x)⁻¹ := inv_pos.mpr (hc.trans_le (hge x))
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpos]
      exact inv_anti₀ hc (hge x)
    | succ m ih =>
      intro r hr
      cases r with
      | zero => exact ih 0 (Nat.zero_le m)
      | succ r =>
        have hrm : r ≤ m := Nat.le_of_succ_le_succ hr
        choose Mi hMi0 hMi using fun i (hi : i ≤ r) ↦ ih i (hi.trans hrm)
        have hsq_bd : ∀ j ≤ r, ∃ B : ℝ, 0 ≤ B ∧
            ∀ x, ‖iteratedFDeriv ℝ j (fun y ↦ -((g y)⁻¹ * (g y)⁻¹)) x‖ ≤ B := by
          intro j hj
          refine ⟨∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (if hi : i ≤ r then Mi i hi else 0) *
                (if hji : j - i ≤ r then Mi (j - i) hji else 0),
              Finset.sum_nonneg fun i _ ↦ ?_, fun x ↦ ?_⟩
          · have h1 : 0 ≤ if hi : i ≤ r then Mi i hi else 0 := by
              split_ifs with hi
              · exact hMi0 i hi
              · exact le_rfl
            have h2 : 0 ≤ if hji : j - i ≤ r then Mi (j - i) hji else 0 := by
              split_ifs with hji
              · exact hMi0 (j - i) hji
              · exact le_rfl
            positivity
          · rw [show (fun y ↦ -((g y)⁻¹ * (g y)⁻¹)) = -(fun y ↦ (g y)⁻¹ * (g y)⁻¹) from rfl,
              iteratedFDeriv_neg_apply, norm_neg]
            refine (norm_iteratedFDeriv_mul_le hcd hcd x (WithTop.coe_le_coe.mpr le_top)).trans ?_
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hir : i ≤ r := hij.trans hj
            have hjir : j - i ≤ r := (Nat.sub_le j i).trans hj
            simp only [hir, hjir, ↓reduceDIte]
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hMi i hir x) (hMi (j - i) hjir x) (norm_nonneg _) (hMi0 i hir))
              (Nat.cast_nonneg _)
        choose B hB0 hB using hsq_bd
        choose Mg hMg0 hMg using fun j ↦ hg.bound_nonneg (j + 1)
        refine ⟨∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * (if hi : i ≤ r then B i hi else 0) * Mg (r - i),
            Finset.sum_nonneg fun i _ ↦ ?_, fun x ↦ ?_⟩
        · have h1 : 0 ≤ if hi : i ≤ r then B i hi else 0 := by
            split_ifs with hi
            · exact hB0 i hi
            · exact le_rfl
          have h2 := hMg0 (r - i)
          positivity
        · rw [← norm_iteratedFDeriv_fderiv, hfd_inv]
          have hsq_cd : ContDiff ℝ ∞ (fun y ↦ -((g y)⁻¹ * (g y)⁻¹)) := (hcd.mul hcd).neg
          refine (norm_iteratedFDeriv_smul_le hsq_cd hfg x
            (WithTop.coe_le_coe.mpr le_top)).trans ?_
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp only [hir, ↓reduceDIte]
          rw [norm_iteratedFDeriv_fderiv, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hB i hir x) (hMg (r - i) x) (norm_nonneg _) (hB0 i hir))
            (Nat.cast_nonneg _)
  exact ⟨hcd, fun r ↦ let ⟨M, _, hM⟩ := hmain r r le_rfl; ⟨M, hM⟩⟩

theorem hasBoundedDerivs_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasBoundedDerivs g ↔
      ContDiff ℝ ∞ g ∧ ∀ r : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ r g x‖ ≤ M :=
  Iff.rfl

theorem HasBoundedDerivs.sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, HasBoundedDerivs (f i)) :
    HasBoundedDerivs (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Coordinate entries of `fderiv ℝ Φ` have `HasBoundedDerivs` when all derivatives of `Φ` of
order `≥ 1` are globally bounded. -/
theorem hasBoundedDerivs_inner_fderiv_of_bounded_derivs {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bd : ∀ i : ℕ, 1 ≤ i → ∃ L : ℝ, ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (v w : EuclideanSpace ℝ (Fin n)) :
    HasBoundedDerivs (fun x ↦ ⟪w, fderiv ℝ Φ x v⟫_ℝ) := by
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ_cd.fderiv_right (by simp)
  have hcomp : (fun x ↦ ⟪w, fderiv ℝ Φ x v⟫_ℝ) = ev ∘ fderiv ℝ Φ := rfl
  refine ⟨hcomp ▸ ev.contDiff.comp hfd, fun r ↦ ?_⟩
  obtain ⟨L, hL⟩ := hΦ_bd (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
  refine ⟨‖ev‖ * max L 0, fun x ↦ ?_⟩
  rw [hcomp]
  calc ‖iteratedFDeriv ℝ r (ev ∘ fderiv ℝ Φ) x‖
      ≤ ‖ev‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ Φ) x‖ :=
        ev.norm_iteratedFDeriv_comp_left hfd.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _ = ‖ev‖ * ‖iteratedFDeriv ℝ (r + 1) Φ x‖ := by rw [norm_iteratedFDeriv_fderiv]
    _ ≤ ‖ev‖ * max L 0 :=
        mul_le_mul_of_nonneg_left ((hL x).trans (le_max_left _ _)) (norm_nonneg _)

/-- Closure of `HasBoundedDerivs` under composition with a globally smooth map whose derivatives
of all orders `≥ 1` are globally bounded. -/
theorem HasBoundedDerivs.comp_of_bounded_derivs {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bd : ∀ i : ℕ, 1 ≤ i → ∃ L : ℝ, ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HasBoundedDerivs h) :
    HasBoundedDerivs (fun x ↦ h (Φ x)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmain : ∀ m : ℕ, ∀ r ≤ m, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, HasBoundedDerivs g →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ r (fun y ↦ g (Φ y)) x‖ ≤ M := by
    intro m
    induction m with
    | zero =>
      intro r hr g hg
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      obtain ⟨M, hM0, hM⟩ := hg.bound_zero
      refine ⟨M, hM0, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hM (Φ x)
    | succ m ih =>
      intro r hr g hg
      cases r with
      | zero => exact ih 0 (Nat.zero_le m) g hg
      | succ r =>
        have hrm : r ≤ m := Nat.le_of_succ_le_succ hr
        have hgΦ_cd : ContDiff ℝ ∞ (fun y ↦ g (Φ y)) := hg.1.comp hΦ_cd
        have hcomp_bd : ∀ s : Fin n, ∃ Bs : ℝ, 0 ≤ Bs ∧
            ∀ x, ‖iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) x‖ ≤ Bs := by
          intro s
          have hrew : (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) =
              fun y ↦ ∑ p : Fin n, ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p) := by
            funext y
            have h1 : HasFDerivAt (fun z ↦ g (Φ z)) ((fderiv ℝ g (Φ y)).comp (fderiv ℝ Φ y)) y :=
              ((hg.1.differentiable (by simp) (Φ y)).hasFDerivAt).comp y
                (hΦ_cd.differentiable (by simp) y).hasFDerivAt
            rw [h1.fderiv, ContinuousLinearMap.comp_apply]
            have hvec : fderiv ℝ Φ y (b s) =
                ∑ p : Fin n, ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ • b p := (b.sum_repr' _).symm
            conv_lhs => rw [hvec]
            rw [map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          have hterm_bd : ∀ p : Fin n, ∃ Bp : ℝ, 0 ≤ Bp ∧
              ∀ x, ‖iteratedFDeriv ℝ r
                (fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p)) x‖ ≤ Bp := by
            intro p
            have hA : HasBoundedDerivs (fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ) :=
              hasBoundedDerivs_inner_fderiv_of_bounded_derivs hΦ_cd hΦ_bd (b s) (b p)
            have hB : HasBoundedDerivs (fun z ↦ fderiv ℝ g z (b p)) := hg.fderiv_apply (b p)
            choose MA hMA0 hMA using fun i ↦ hA.bound_nonneg i
            choose MB hMB0 hMB using fun i (hi : i ≤ r) ↦
              ih i (hi.trans hrm) (fun z ↦ fderiv ℝ g z (b p)) hB
            refine ⟨∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * MA i *
                (if hri : r - i ≤ r then MB (r - i) hri else 0),
              Finset.sum_nonneg fun i _ ↦ ?_, fun x ↦ ?_⟩
            · have h2 : 0 ≤ if hri : r - i ≤ r then MB (r - i) hri else 0 := by
                split_ifs with hri
                · exact hMB0 (r - i) hri
                · exact le_rfl
              have h1 := hMA0 i
              positivity
            · refine (norm_iteratedFDeriv_mul_le hA.1 (hB.1.comp hΦ_cd) x
                (WithTop.coe_le_coe.mpr le_top)).trans ?_
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hri : r - i ≤ r := Nat.sub_le r i
              simp only [hri, ↓reduceDIte]
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hMA i x) (hMB (r - i) hri x) (norm_nonneg _) (hMA0 i))
                (Nat.cast_nonneg _)
          choose Bp hBp0 hBp using hterm_bd
          refine ⟨∑ p : Fin n, Bp p, Finset.sum_nonneg fun p _ ↦ hBp0 p, fun x ↦ ?_⟩
          rw [hrew]
          have hcd_p : ∀ p ∈ (Finset.univ : Finset (Fin n)), ContDiffAt ℝ r
              (fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p)) x := fun p _ ↦ by
            have h1 := (hasBoundedDerivs_inner_fderiv_of_bounded_derivs hΦ_cd hΦ_bd
              (b s) (b p)).1
            have h2 := (hg.fderiv_apply (b p)).1.comp hΦ_cd
            exact ((h1.mul h2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          have hsum_fn : (fun y ↦ ∑ p : Fin n,
              ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p)) =
              ∑ p : Fin n, fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p) := by
            funext y; simp
          rw [hsum_fn, iteratedFDeriv_sum_apply hcd_p]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ hBp p x)
        choose Bs hBs0 hBs using hcomp_bd
        let toCLM : Fin n → (ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
          fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (b s))
        have hfd_decomp : fderiv ℝ (fun z ↦ g (Φ z)) =
            ∑ s : Fin n, fun y ↦ toCLM s (fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) := by
          funext y
          ext v
          rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
          have hv : v = ∑ s : Fin n, ⟪b s, v⟫_ℝ • b s := (b.sum_repr' v).symm
          conv_lhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [toCLM, smul_eq_mul, mul_comm]
        refine ⟨∑ s : Fin n, ‖toCLM s‖ * Bs s,
          Finset.sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (hBs0 s), fun x ↦ ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, hfd_decomp]
        have hcd_s : ∀ s ∈ (Finset.univ : Finset (Fin n)), ContDiffAt ℝ r
            (fun y ↦ toCLM s (fderiv ℝ (fun z ↦ g (Φ z)) y (b s))) x := fun s _ ↦ by
          have h1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) :=
            (ContinuousLinearMap.apply ℝ ℝ (b s)).contDiff.comp (hgΦ_cd.fderiv_right (by simp))
          exact (((toCLM s).contDiff.comp h1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        rw [iteratedFDeriv_sum_apply hcd_s]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        have hcd_inner : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) x :=
          ((ContinuousLinearMap.apply ℝ ℝ (b s)).contDiff.comp
            (hgΦ_cd.fderiv_right (by simp))).contDiffAt
        exact ((toCLM s).norm_iteratedFDeriv_comp_left hcd_inner
          (WithTop.coe_le_coe.mpr le_top)).trans
          (mul_le_mul_of_nonneg_left (hBs s x) (norm_nonneg _))
  exact ⟨hh.1.comp hΦ_cd, fun r ↦ let ⟨M, _, hM⟩ := hmain r r le_rfl h hh; ⟨M, hM⟩⟩

theorem HasBoundedDerivs.exists_diffQuot_sub_fderiv_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasBoundedDerivs g) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → ∀ x,
      |t⁻¹ * (g (x + t • v) - g x) - fderiv ℝ g x v| ≤ C * |t| := by
  obtain ⟨L, hL⟩ := (hg.fderiv_apply v).lipschitzWith
  refine ⟨(L : ℝ) * ‖v‖, by positivity, fun t ht x ↦ ?_⟩
  let φ : ℝ → ℝ := fun s ↦ g (x + s • v) - s * fderiv ℝ g x v
  have hderiv : ∀ s : ℝ, HasDerivAt φ (fderiv ℝ g (x + s • v) v - fderiv ℝ g x v) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have h2 : HasDerivAt (fun r : ℝ ↦ g (x + r • v)) (fderiv ℝ g (x + s • v) v) s :=
      ((hg.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun r : ℝ ↦ r * fderiv ℝ g x v) (fderiv ℝ g x v) s := by
      simpa using (hasDerivAt_id s).mul_const (fderiv ℝ g x v)
    exact h2.sub h3
  have hbound : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|,
      ‖fderiv ℝ g (x + s • v) v - fderiv ℝ g x v‖ ≤ (L : ℝ) * ‖v‖ * |t| := fun s hs ↦ by
    have hs' : |s| ≤ |t| := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
    have h1 : ‖fderiv ℝ g (x + s • v) v - fderiv ℝ g x v‖ ≤ (L : ℝ) * ‖(x + s • v) - x‖ := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using hL.dist_le_mul (x + s • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
    calc ‖fderiv ℝ g (x + s • v) v - fderiv ℝ g x v‖
        ≤ (L : ℝ) * (|s| * ‖v‖) := h1
      _ ≤ (L : ℝ) * (|t| * ‖v‖) := by gcongr
      _ = (L : ℝ) * ‖v‖ * |t| := by ring
  have hconv : Convex ℝ (Metric.closedBall (0 : ℝ) |t|) := convex_closedBall 0 |t|
  have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := t)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound
    (Metric.mem_closedBall_self (abs_nonneg t))
    (by simp [Metric.mem_closedBall, dist_zero_right])
  have hphi0 : φ 0 = g x := by simp [φ]
  rw [hphi0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmv
  have hrew : t⁻¹ * (g (x + t • v) - g x) - fderiv ℝ g x v = t⁻¹ * (φ t - g x) := by
    simp only [φ]
    field_simp [ht]
    ring
  rw [hrew, abs_mul, abs_inv]
  calc |t|⁻¹ * |φ t - g x|
      ≤ |t|⁻¹ * ((L : ℝ) * ‖v‖ * |t| * |t|) := by gcongr
    _ = (L : ℝ) * ‖v‖ * |t| := by field_simp [abs_ne_zero.mpr ht]

/-- Multiplying any element of `W^{k,2}(Ω)` by a smooth function with globally bounded derivatives
yields an element of `W^{k,2}(Ω)` on ANY open set `Ω ⊆ ℝⁿ`. -/
theorem exists_wkp_mul_of_hasBoundedDerivs {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasBoundedDerivs g) :
    ∀ (k : ℕ) (w : Wkp volume Ω 2 k),
      ∃ w' : Wkp volume Ω 2 k,
        Wkp.value k w' =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ g x * Wkp.value k w x
  | 0, w => by
    obtain ⟨M, _, hM⟩ := hg.bound_zero
    have hg_top : MemLp g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      memLp_top_of_bound hg.1.continuous.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
    have hm : MemLp (fun x ↦ g x * Wkp.value 0 w x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      hg_top.mul (Lp.memLp (Wkp.value 0 w))
    exact ⟨hm.toLp _, by rw [Wkp.value_zero]; exact hm.coeFn_toLp⟩
  | k + 1, w => by
    obtain ⟨M, _, hM⟩ := hg.bound_zero
    have hg_top : MemLp g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      memLp_top_of_bound hg.1.continuous.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
    have hm : MemLp (fun x ↦ g x * Wkp.value (k + 1) w x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      hg_top.mul (Lp.memLp (Wkp.value (k + 1) w))
    let u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hm.toLp _
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hdir : ∀ i : Fin n, ∃ d : Wkp volume Ω 2 k,
        HasWeakLineDerivOn volume Ω u (Wkp.value k d) (b i) := fun i ↦ by
      obtain ⟨dw, hdw⟩ := Wkp.exists_hasWeakLineDerivOn_value k w (b i)
      obtain ⟨p1, hp1⟩ := exists_wkp_mul_of_hasBoundedDerivs hg k dw
      obtain ⟨p2, hp2⟩ := exists_wkp_mul_of_hasBoundedDerivs (hg.fderiv_apply (b i)) k
        (Wkp.lowerOrder k w)
      refine ⟨p1 + p2, ?_⟩
      have hleib := hdw.contDiff_smul hg.1
      refine (hleib.congr_ae hm.coeFn_toLp.symm).congr_ae_deriv ?_
      have hval_add : Wkp.value k (p1 + p2) = Wkp.value k p1 + Wkp.value k p2 := by
        rw [← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
      rw [hval_add]
      filter_upwards [hp1, hp2, Lp.coeFn_add (Wkp.value k p1) (Wkp.value k p2)] with x h1 h2 h3
      rw [h3, Pi.add_apply, h1, h2, ← Wkp.value_succ k w]
      simp [smul_eq_mul]
    obtain ⟨W, hW⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b u k hdir
    exact ⟨W, hW ▸ hm.coeFn_toLp⟩

/-! ### Section 2: Smooth elliptic coefficient fields -/

/-- A globally smooth, uniformly elliptic matrix coefficient field on `ℝⁿ` whose entries have
globally bounded derivatives of all orders. -/
structure IsSmoothEllipticCoeff {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam Lam : ℝ) : Prop where
  elliptic : UniformlyEllipticOn Set.univ a lam Lam
  entry_bounded : ∀ i j, HasBoundedDerivs (fun x ↦ a x i j)

theorem IsSmoothEllipticCoeff.elliptic_on {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) (s : Set (EuclideanSpace ℝ (Fin n))) :
    UniformlyEllipticOn s a lam Lam :=
  uniformlyEllipticOn_iff.mpr ⟨ha.elliptic.pos, ha.elliptic.le, fun x _ ↦
    ⟨ha.elliptic.lower_bound (mem_univ x), ha.elliptic.upper_bound (mem_univ x)⟩⟩

theorem IsSmoothEllipticCoeff.exists_lipschitzWith {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ matrixBilinearForm (a x)) := by
  choose Kij hKij using fun i j ↦ (ha.entry_bounded i j).lipschitzWith
  refine ⟨∑ i : Fin n, ∑ j : Fin n, Kij i j, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  have hpt : ((matrixBilinearForm (a x) - matrixBilinearForm (a y)) η) ξ =
      ∑ i : Fin n, ∑ j : Fin n, η i * ((a x i j - a y i j) * ξ j) := by
    simp only [sub_apply, matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpt, Real.norm_eq_abs]
  calc |∑ i : Fin n, ∑ j : Fin n, η i * ((a x i j - a y i j) * ξ j)|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |η i * ((a x i j - a y i j) * ξ j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((Kij i j : ℝ) * dist x y) * ‖η‖ * ‖ξ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hη : |η i| ≤ ‖η‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
        have hξ : |ξ j| ≤ ‖ξ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
        have ha_d : |a x i j - a y i j| ≤ (Kij i j : ℝ) * dist x y := by
          simpa [Real.dist_eq] using (hKij i j).dist_le_mul x y
        rw [abs_mul, abs_mul]
        calc |η i| * (|a x i j - a y i j| * |ξ j|)
            ≤ ‖η‖ * (((Kij i j : ℝ) * dist x y) * ‖ξ‖) := by gcongr
          _ = ((Kij i j : ℝ) * dist x y) * ‖η‖ * ‖ξ‖ := by ring
    _ = ↑(∑ i : Fin n, ∑ j : Fin n, Kij i j) * dist x y * ‖η‖ * ‖ξ‖ := by
        simp [Finset.sum_mul]

theorem IsSmoothEllipticCoeff.memLp_energyIntegrand {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨K, hK⟩ := ha.exists_lipschitzWith
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
  have hcont_a : ContinuousOn a (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    continuousOn_of_continuousOn_matrixBilinearForm hK.continuous.continuousOn
  have hmeas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hcont_a.aestronglyMeasurable Ω.isOpen.measurableSet
  exact memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) ha.elliptic.upper_nonneg hmeas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ ↦ ha.elliptic.upper_bound (mem_univ x))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

theorem IsSmoothEllipticCoeff.hasBoundedDerivs_inv_diag {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) (i : Fin n) :
    HasBoundedDerivs (fun x ↦ (a x i i)⁻¹) := by
  refine (ha.entry_bounded i i).inv_of_pos_le ha.elliptic.pos fun x ↦ ?_
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hlb := ha.elliptic.lower_bound (mem_univ x) (b i)
  have hbn : ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  have hq : (a x).toQuadraticForm' (b i) = a x i i := by
    rw [Matrix.toQuadraticForm'_apply]
    simp [b, dotProduct, Matrix.mulVec]
  rw [hbn, one_pow, mul_one, hq] at hlb
  exact hlb

/-! ### Section 3: Half-space tangential difference quotients and weak `L²` convergence -/

theorem mapsTo_halfSpaceN_of_coord0_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ) :
    MapsTo (· + t • τ) (halfSpaceN hn) (halfSpaceN hn) := by
  intro x hx
  have h1 : 0 < coord0 hn x := (mem_halfSpaceN_iff hn).mp hx
  refine (mem_halfSpaceN_iff hn).mpr ?_
  rw [map_add, map_smul, hτ, smul_zero, add_zero]
  exact h1

theorem preimage_halfSpaceN_of_coord0_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ) :
    (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))) = (· + t • τ) ⁻¹' (halfSpaceN hn) := by
  ext x
  simp only [SetLike.mem_coe, mem_preimage, mem_halfSpaceN_iff, map_add, map_smul, hτ,
    smul_zero, add_zero]

/-- General `H¹(H)` tangential difference-quotient bound on the upper half-space `H`, valid
WITHOUT zero boundary values (so applicable to both Dirichlet and Neumann solutions and data). -/
theorem norm_value_differenceQuotient_halfSpaceN_le {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ)
    (u : W1p volume (halfSpaceN hn) 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl τ t
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u)‖ ≤ ‖τ‖ * ‖W1p.gradient u‖ := by
  let H := halfSpaceN hn
  let q := W1p.differenceQuotient le_rfl τ t
    (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    Metric.closedBall 0 ((m : ℝ) + 1) ∩ {x | ((m : ℝ) + 1)⁻¹ ≤ coord0 hn x}
  have hK_compact : ∀ m, IsCompact (K m) := fun m ↦
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)).inter_right
      (isClosed_le continuous_const (coord0 hn).continuous)
  have hK_sub : ∀ m, K m ⊆ (H : Set (EuclideanSpace ℝ (Fin n))) := fun m x hx ↦
    (mem_halfSpaceN_iff hn).mpr (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hx.2)
  have hK_mono : Monotone K := fun m₁ m₂ hm x hx ↦ by
    have hm' : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    refine ⟨Metric.closedBall_subset_closedBall hm' hx.1, ?_⟩
    exact (inv_anti₀ (by positivity) hm').trans hx.2
  have hK_union : (⋃ m : ℕ, K m) = (H : Set (EuclideanSpace ℝ (Fin n))) := by
    refine Subset.antisymm (iUnion_subset hK_sub) fun x hx ↦ ?_
    have hx0 : 0 < coord0 hn x := (mem_halfSpaceN_iff hn).mp hx
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt ‖x‖
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (coord0 hn x)⁻¹
    let m : ℕ := max m₁ m₂
    refine mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₁ m₂
      linarith
    · change ((m : ℝ) + 1)⁻¹ ≤ coord0 hn x
      have h2 : (m₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right m₁ m₂
      have h3 : (coord0 hn x)⁻¹ ≤ (m : ℝ) + 1 := by linarith
      rw [inv_le_comm₀ (by positivity) hx0]
      exact h3
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ t⁻¹ * (W1p.value u (x + t • τ) - W1p.value u x)
  have hB_inner : eLpNorm (fun x ↦ ⟪τ, W1p.gradient u x⟫_ℝ) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪τ, W1p.gradient u x⟫_ℝ)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable (W1p.gradient u))
    calc eLpNorm (fun x ↦ ⟪τ, W1p.gradient u x⟫_ℝ) 2
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))
        ≤ eLpNorm (‖τ‖ • (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
            2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
          eLpNorm_mono_ae hmeas (Eventually.of_forall fun x ↦ by
            rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
            exact abs_real_inner_le_norm τ _)
      _ = ‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
          rw [eLpNorm_const_smul, eNorm_norm]
  let B : ℝ≥0∞ := ‖τ‖ₑ *
    eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))
  have hKm_bd : ∀ m, eLpNorm f 2 (volume.restrict (K m)) ≤ B := fun m ↦ by
    refine (W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le ENNReal.ofNat_ne_top u τ t
      (hK_compact m) subset_rfl fun x hx s _ ↦ ?_).trans hB_inner
    have hxH : 0 < coord0 hn x := (mem_halfSpaceN_iff hn).mp (hK_sub m hx)
    refine (mem_halfSpaceN_iff hn).mpr ?_
    rw [map_add, map_smul, map_smul, hτ, smul_zero, smul_zero, add_zero]
    exact hxH
  have hfq_ae : (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))] f :=
    W1p.value_differenceQuotient_ae le_rfl τ t
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u
  have hKm_int : ∀ m, ∫⁻ x in K m, ‖W1p.value q x‖ₑ ^ (2 : ℝ) ∂volume ≤ B ^ (2 : ℝ) := fun m ↦ by
    have h1 : eLpNorm (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict (K m)) ≤
        B := by
      have hae : (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (K m)] f :=
        ae_restrict_of_ae_restrict_of_subset (hK_sub m) hfq_ae
      rw [eLpNorm_congr_ae hae]
      exact hKm_bd m
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      ((Lp.aestronglyMeasurable (W1p.value q)).mono_measure
        (Measure.restrict_mono (hK_sub m) le_rfl))] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h2
    exact h2
  have hH_int : ∫⁻ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.value q x‖ₑ ^ (2 : ℝ) ∂volume ≤ B ^ (2 : ℝ) := by
    let g := (Lp.aestronglyMeasurable (W1p.value q)).mk (W1p.value q)
    have hg_meas : Measurable (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) :=
      ((Lp.aestronglyMeasurable (W1p.value q)).stronglyMeasurable_mk.measurable.eNorm).pow_const _
    have hg_ae : (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))] g :=
      (Lp.aestronglyMeasurable (W1p.value q)).ae_eq_mk
    have hrew_H : ∫⁻ x in (H : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value q x‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ x, (H : Set (EuclideanSpace ℝ (Fin n))).indicator
          (fun y ↦ ‖g y‖ₑ ^ (2 : ℝ)) x ∂volume := by
      rw [lintegral_indicator H.isOpen.measurableSet]
      exact lintegral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hrew_sup : (H : Set (EuclideanSpace ℝ (Fin n))).indicator (fun y ↦ ‖g y‖ₑ ^ (2 : ℝ)) =
        fun x ↦ ⨆ m : ℕ, (K m).indicator (fun y ↦ ‖g y‖ₑ ^ (2 : ℝ)) x := by
      funext x
      by_cases hx : x ∈ (H : Set (EuclideanSpace ℝ (Fin n)))
      · rw [indicator_of_mem hx]
        rw [← hK_union, mem_iUnion] at hx
        obtain ⟨m₀, hm₀⟩ := hx
        refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
        · exact le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀])
        · by_cases hxm : x ∈ K m
          · rw [indicator_of_mem hxm]
          · rw [indicator_of_notMem hxm]; exact bot_le
      · rw [indicator_of_notMem hx]
        symm
        refine iSup_eq_bot.mpr fun m ↦ indicator_of_notMem (fun hxm ↦ hx (hK_sub m hxm)) _
    rw [hrew_H, hrew_sup, lintegral_iSup
      (fun m ↦ hg_meas.indicator (hK_compact m).measurableSet)
      (fun m₁ m₂ hm x ↦ indicator_le_indicator_of_subset (hK_mono hm) (fun _ ↦ bot_le) x)]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator (hK_compact m).measurableSet]
    have hae_m : (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (K m)] g :=
      ae_restrict_of_ae_restrict_of_subset (hK_sub m) hg_ae
    have heq_m : ∫⁻ x in K m, ‖g x‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ x in K m, ‖W1p.value q x‖ₑ ^ (2 : ℝ) ∂volume :=
      lintegral_congr_ae (hae_m.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq_m]
    exact hKm_int m
  have hquot : eLpNorm (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) ≤ B := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable (W1p.value q)), ENNReal.toReal_ofNat]
    have h2 := ENNReal.rpow_le_rpow hH_int (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at h2
    exact h2
  have hfin : B ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top _)
  have hB_eq : B.toReal = ‖τ‖ * ‖W1p.gradient u‖ := by
    change (‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))).toReal =
      ‖τ‖ * ‖W1p.gradient u‖
    rw [ENNReal.toReal_mul, ← Lp.norm_def]
    simp
  calc ‖W1p.value q‖ = (eLpNorm (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) 2
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))).toReal := Lp.norm_def _
    _ ≤ B.toReal := ENNReal.toReal_mono hfin hquot
    _ = ‖τ‖ * ‖W1p.gradient u‖ := hB_eq

theorem denseRange_testFunctionLp_two {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    DenseRange (testFunctionLp (mu := volume) (Omega := Ω) 2) := by
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨w, hw⟩ := (Metric.denseRange_iff.mp
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω))) v (ε / 2) (half_pos hε)
  have hw_mem : (w : W1p volume Ω 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]
    exact w.2
  rw [Metric.mem_closure_range_iff] at hw_mem
  obtain ⟨φ, hφ⟩ := hw_mem (ε / 2) (half_pos hε)
  refine ⟨φ, ?_⟩
  have h1 : dist (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) (W1p0.valueL w) < ε / 2 := by
    rw [W1p0.valueL_apply, dist_eq_norm, ← W1p.valueL_apply, ← W1p.valueL_apply, ← map_sub,
      W1p.valueL_apply]
    have hle : ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ - (w : W1p volume Ω 2))‖ ≤
        ‖W1p.ofTestFunctionₗ volume Ω 2 φ - (w : W1p volume Ω 2)‖ := by
      have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (W1p.ofTestFunctionₗ volume Ω 2 φ - (w : W1p volume Ω 2))
      nlinarith [norm_nonneg (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ - (w : W1p volume Ω 2))),
        norm_nonneg (W1p.ofTestFunctionₗ volume Ω 2 φ - (w : W1p volume Ω 2)),
        sq_nonneg ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ - (w : W1p volume Ω 2))‖]
    have hφ' : ‖W1p.ofTestFunctionₗ volume Ω 2 φ - (w : W1p volume Ω 2)‖ < ε / 2 := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using hφ
    exact hle.trans_lt hφ'
  rw [W1p.value_ofTestFunctionₗ] at h1
  calc dist v (testFunctionLp (mu := volume) (Omega := Ω) 2 φ)
      ≤ dist v (W1p0.valueL w) +
          dist (W1p0.valueL w) (testFunctionLp (mu := volume) (Omega := Ω) 2 φ) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw (by rwa [dist_comm])
    _ = ε := add_halves ε

/-- Weak `L²(H)` convergence of tangential difference quotients `D^t_τ g ⇀ ∂_τ g` as `t → 0`. -/
theorem tendsto_inner_value_differenceQuotient_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    (g : W1p volume (halfSpaceN hn) 2)
    {d : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))}
    (hd : HasWeakLineDerivOn volume (halfSpaceN hn) (W1p.value g) d τ)
    (v : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun t : ℝ ↦
      ⟪W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g), v⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪d, v⟫_ℝ) := by
  let H := halfSpaceN hn
  have htest : ∀ φ : 𝓓(H, ℝ),
      Tendsto (fun t : ℝ ↦
        ⟪W1p.value (W1p.differenceQuotient le_rfl τ t
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g),
          testFunctionLp (mu := volume) (Omega := H) 2 φ⟫_ℝ)
        (𝓝[≠] 0) (𝓝 ⟪d, testFunctionLp (mu := volume) (Omega := H) 2 φ⟫_ℝ) := fun φ ↦ by
    have heq : ∀ t : ℝ,
        ⟪W1p.value (W1p.differenceQuotient le_rfl τ t
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g),
          testFunctionLp (mu := volume) (Omega := H) 2 φ⟫_ℝ =
        ∫ x, t⁻¹ * (W1p.value g (x + t • τ) - W1p.value g x) * φ x ∂volume := fun t ↦ by
      rw [L2.inner_def]
      calc ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
              ⟪W1p.value (W1p.differenceQuotient le_rfl τ t
                  (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g) x,
                testFunctionLp (mu := volume) (Omega := H) 2 φ x⟫_ℝ ∂volume
          = ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
              t⁻¹ * (W1p.value g (x + t • τ) - W1p.value g x) * φ x ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := H) 2 φ,
              W1p.value_differenceQuotient_ae le_rfl τ t
                (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g] with x hφ hq
            rw [hφ, hq, RCLike.inner_apply, conj_trivial, mul_comm]
        _ = ∫ x, t⁻¹ * (W1p.value g (x + t • τ) - W1p.value g x) * φ x ∂volume := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
            have h0 : φ x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
            rw [h0, mul_zero]
    have hlim_eq : ⟪d, testFunctionLp (mu := volume) (Omega := H) 2 φ⟫_ℝ =
        -∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x τ * W1p.value g x ∂volume := by
      have hibp := hd.integral_lineDeriv_smul_eq_neg_integral_smul φ
      simp only [smul_eq_mul] at hibp
      rw [hibp, neg_neg, L2.inner_def]
      calc ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
              ⟪d x, testFunctionLp (mu := volume) (Omega := H) 2 φ x⟫_ℝ ∂volume
          = ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
              (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * d x ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := H) 2 φ] with x hφ
            rw [hφ, RCLike.inner_apply, conj_trivial]
        _ = ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * d x ∂volume := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
            have h0 : φ x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
            rw [h0, zero_mul]
    simp_rw [heq, hlim_eq]
    exact integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul
      (Lp.locallyIntegrableOn (W1p.value g) (by norm_num)) φ τ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖τ‖ * ‖W1p.gradient g‖ + ‖d‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp (denseRange_testFunctionLp_two H) v
    (ε / (3 * M)) (div_pos hε (by positivity))
  have hφ_lim := Metric.tendsto_nhds.mp (htest φ) (ε / 3) (by positivity)
  filter_upwards [hφ_lim] with t ht
  let qt := W1p.value (W1p.differenceQuotient le_rfl τ t
    (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g)
  let φLp := testFunctionLp (mu := volume) (Omega := H) 2 φ
  have hq_norm : ‖qt‖ ≤ ‖τ‖ * ‖W1p.gradient g‖ :=
    norm_value_differenceQuotient_halfSpaceN_le hn hτ t g
  have h1 : |⟪qt, v - φLp⟫_ℝ| ≤ ‖τ‖ * ‖W1p.gradient g‖ * ‖v - φLp‖ :=
    (abs_real_inner_le_norm qt (v - φLp)).trans (by gcongr)
  have h2 : |⟪d, φLp - v⟫_ℝ| ≤ ‖d‖ * ‖v - φLp‖ := by
    rw [norm_sub_rev]
    exact abs_real_inner_le_norm d (φLp - v)
  have h3 : |⟪qt, φLp⟫_ℝ - ⟪d, φLp⟫_ℝ| < ε / 3 := by simpa [Real.dist_eq] using ht
  have hdist : ‖v - φLp‖ < ε / (3 * M) := by
    rw [dist_eq_norm] at hφ
    exact hφ
  have hsplit : ⟪qt, v⟫_ℝ - ⟪d, v⟫_ℝ =
      ⟪qt, v - φLp⟫_ℝ + (⟪qt, φLp⟫_ℝ - ⟪d, φLp⟫_ℝ) + ⟪d, φLp - v⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [Real.dist_eq, hsplit]
  have htri : |⟪qt, v - φLp⟫_ℝ + (⟪qt, φLp⟫_ℝ - ⟪d, φLp⟫_ℝ) + ⟪d, φLp - v⟫_ℝ| ≤
      |⟪qt, v - φLp⟫_ℝ| + |⟪qt, φLp⟫_ℝ - ⟪d, φLp⟫_ℝ| + |⟪d, φLp - v⟫_ℝ| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hmul : (‖τ‖ * ‖W1p.gradient g‖ + ‖d‖) * ‖v - φLp‖ ≤ M * (ε / (3 * M)) := by
    have hle1 : ‖τ‖ * ‖W1p.gradient g‖ + ‖d‖ ≤ M := by simp [M]
    exact mul_le_mul hle1 hdist.le (norm_nonneg _) hM.le
  have hsimp : M * (ε / (3 * M)) = ε / 3 := by field_simp [hM.ne']
  linarith

theorem tendsto_inner_gradient_differenceQuotient_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    (U : Wkp volume (halfSpaceN hn) 2 2)
    {d : W1p volume (halfSpaceN hn) 2}
    (hd : HasWeakLineDerivOn volume (halfSpaceN hn) (Wkp.value 2 U) (W1p.value d) τ)
    (V : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun t : ℝ ↦
      ⟪W1p.gradient (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U)), V⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪W1p.gradient d, V⟫_ℝ) := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hinner_decomp : ∀ (W : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))),
      ⟪W, V⟫_ℝ = ∑ j : Fin n,
        ⟪(innerSL ℝ (b j)).compLp W, (innerSL ℝ (b j)).compLp V⟫_ℝ := fun W ↦ by
    rw [L2.inner_def]
    have hsum : ∑ j : Fin n, ⟪(innerSL ℝ (b j)).compLp W, (innerSL ℝ (b j)).compLp V⟫_ℝ =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          ∑ j : Fin n, ⟪V x, b j⟫_ℝ * ⟪W x, b j⟫_ℝ ∂volume := by
      have hint : ∀ j : Fin n, Integrable (fun x ↦ ⟪V x, b j⟫_ℝ * ⟪W x, b j⟫_ℝ)
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := fun j ↦
        ((Lp.memLp V).inner_const (b j)).integrable_mul ((Lp.memLp W).inner_const (b j))
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(innerSL ℝ (b j)).coeFn_compLp W,
        (innerSL ℝ (b j)).coeFn_compLp V] with x hW hV
      rw [hW, hV, innerSL_apply_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        real_inner_comm (b j), real_inner_comm (b j)]
    rw [hsum]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_comm (V x) (W x)]
    have hb := b.sum_inner_mul_inner (V x) (W x)
    simpa [real_inner_comm (b _)] using hb.symm
  have hcomp : ∀ j : Fin n,
      Tendsto (fun t : ℝ ↦
        ⟪(innerSL ℝ (b j)).compLp (W1p.gradient (W1p.differenceQuotient le_rfl τ t
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U))),
          (innerSL ℝ (b j)).compLp V⟫_ℝ)
        (𝓝[≠] 0)
        (𝓝 ⟪(innerSL ℝ (b j)).compLp (W1p.gradient d), (innerSL ℝ (b j)).compLp V⟫_ℝ) := fun j ↦ by
    obtain ⟨Dj, hDj, -⟩ :=
      Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (b j)
    have hDj_ae : W1p.value Dj =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ ⟪W1p.gradient (Wkp.lowerOrder 1 U) x, b j⟫_ℝ := by
      have h1 := ((W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 U)).hasWeakLineDerivOn (b j))
      have h2 : HasWeakLineDerivOn volume H (W1p.value (Wkp.lowerOrder 1 U))
          (W1p.value Dj) (b j) := by
        simpa [Wkp.value_lowerOrder_one] using hDj
      refine (h2.ae_eq h1).mono fun x hx ↦ ?_
      simpa [innerSL_apply_apply] using hx
    have hd_j : HasWeakLineDerivOn volume H (W1p.value Dj)
        ((innerSL ℝ (b j)).compLp (W1p.gradient d)) τ := by
      have h1 : HasWeakLineDerivOn volume H (W1p.value (Wkp.lowerOrder 1 U))
          (W1p.value d) τ := by simpa [Wkp.value_lowerOrder_one] using hd
      have h2 : HasWeakLineDerivOn volume H (W1p.value (Wkp.lowerOrder 1 U))
          (W1p.value Dj) (b j) := by simpa [Wkp.value_lowerOrder_one] using hDj
      have h3 := (W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (b j)
      have h4 := h1.comm h3 h2
      refine h4.congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ (b j)).coeFn_compLp (W1p.gradient d)] with x hx
      rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    have hlim := tendsto_inner_value_differenceQuotient_halfSpaceN hn hτ Dj hd_j
      ((innerSL ℝ (b j)).compLp V)
    refine hlim.congr fun t ↦ ?_
    congr 1
    refine Lp.ext ?_
    have hmp : MeasurePreserving (· + t • τ)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hpre := preimage_halfSpaceN_of_coord0_eq_zero hn hτ t
      have hm := (measurePreserving_add_right volume (t • τ)).restrict_preimage
        H.isOpen.measurableSet
      rwa [← hpre] at hm
    filter_upwards [W1p.value_differenceQuotient_ae le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) Dj,
      (innerSL ℝ (b j)).coeFn_compLp (W1p.gradient (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U))),
      W1p.gradient_differenceQuotient_ae le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U),
      hDj_ae, hmp.quasiMeasurePreserving.ae_eq_comp hDj_ae] with x h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h5
    rw [h1, h2, innerSL_apply_apply, h3, inner_smul_right, inner_sub_right, h4, h5,
      real_inner_comm (b j), real_inner_comm (b j)]
  simp_rw [hinner_decomp]
  have hsum_tend : ∀ s : Finset (Fin n),
      Tendsto (fun t : ℝ ↦ ∑ j ∈ s,
        ⟪(innerSL ℝ (b j)).compLp (W1p.gradient (W1p.differenceQuotient le_rfl τ t
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U))),
          (innerSL ℝ (b j)).compLp V⟫_ℝ)
        (𝓝[≠] 0)
        (𝓝 (∑ j ∈ s,
          ⟪(innerSL ℝ (b j)).compLp (W1p.gradient d), (innerSL ℝ (b j)).compLp V⟫_ℝ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hcomp a).add ih
  exact hsum_tend Finset.univ

theorem w1p_inner_eq_value_add_gradient {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u v : W1p volume Ω 2) :
    ⟪u, v⟫_ℝ = ⟪W1p.value u, W1p.value v⟫_ℝ + ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  have h1 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + v)
  have h2 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have h3 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v
  have hval : W1p.value (u + v) = W1p.value u + W1p.value v := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  have hgrad : W1p.gradient (u + v) = W1p.gradient u + W1p.gradient v := by
    rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  rw [hval, hgrad, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
  linarith

/-- Tangential derivatives of a `W^{2,2}(H) ∩ H¹₀(H)` function remain in `H¹₀(H)`. -/
theorem mem_w1p0Submodule_of_hasWeakLineDerivOn_tangential {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    (U : Wkp volume (halfSpaceN hn) 2 2)
    (hU0 : Wkp.lowerOrder 1 U ∈ w1p0Submodule volume (halfSpaceN hn) 2)
    {d : W1p volume (halfSpaceN hn) 2}
    (hd : HasWeakLineDerivOn volume (halfSpaceN hn) (Wkp.value 2 U) (W1p.value d) τ) :
    d ∈ w1p0Submodule volume (halfSpaceN hn) 2 := by
  let H := halfSpaceN hn
  let K : Submodule ℝ (W1p volume H 2) := (w1p0Submodule volume H 2).toSubmodule
  have hK_eq : Kᗮᗮ = K := by
    rw [K.orthogonal_orthogonal_eq_closure]
    exact (w1p0Submodule volume H 2).isClosed.submodule_topologicalClosure_eq
  change d ∈ K
  rw [← hK_eq]
  intro w hw
  have hrev : ∀ s : ℝ, ∀ x, x + s • τ ∈ H → x ∈ H := fun s x hx ↦ by
    have h := (mem_halfSpaceN_iff hn).mp (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s) hx)
    refine (mem_halfSpaceN_iff hn).mpr ?_
    simpa [neg_smul, add_assoc] using h
  have h0 : ∀ t : ℝ, ⟪W1p.differenceQuotient le_rfl τ t
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U), w⟫_ℝ = 0 := fun t ↦
    hw _ (W1p.differenceQuotient_mem_w1p0Submodule
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (hrev t) hU0)
  have hlim_val : Tendsto (fun t : ℝ ↦
      ⟪W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U)), W1p.value w⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪W1p.value d, W1p.value w⟫_ℝ) :=
    tendsto_inner_value_differenceQuotient_halfSpaceN hn hτ (Wkp.lowerOrder 1 U)
      (by simpa [Wkp.value_lowerOrder_one] using hd) (W1p.value w)
  have hlim_grad := tendsto_inner_gradient_differenceQuotient_halfSpaceN hn hτ U hd (W1p.gradient w)
  have hlim := hlim_val.add hlim_grad
  have hlim0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds
  have heq : (fun t : ℝ ↦
      ⟪W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U)), W1p.value w⟫_ℝ +
      ⟪W1p.gradient (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U)),
        W1p.gradient w⟫_ℝ) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
    rw [← w1p_inner_eq_value_add_gradient, h0 t]
  rw [heq] at hlim
  have hzero : ⟪W1p.value d, W1p.value w⟫_ℝ + ⟪W1p.gradient d, W1p.gradient w⟫_ℝ = 0 :=
    tendsto_nhds_unique hlim hlim0
  rw [real_inner_comm, w1p_inner_eq_value_add_gradient]
  exact hzero

theorem measurePreserving_add_smul_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ) :
    MeasurePreserving (· + t • τ)
      (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))) := by
  let H := halfSpaceN hn
  have hpre := preimage_halfSpaceN_of_coord0_eq_zero hn hτ t
  have hm := (measurePreserving_add_right volume (t • τ)).restrict_preimage H.isOpen.measurableSet
  rwa [← hpre] at hm

theorem norm_innerSL_basisFun_compLp_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    (W : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) :
    ‖(innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).compLp W‖ ≤ ‖W‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hbn : ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  calc ‖(innerSL ℝ (b i)).compLp W‖ ≤ ‖innerSL ℝ (b i)‖ * ‖W‖ :=
        ContinuousLinearMap.norm_compLp_le _ _
    _ ≤ ‖b i‖ * ‖W‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
          simpa [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm (b i) y
    _ = ‖W‖ := by rw [hbn, one_mul]

/-- Discrete integration by parts on the upper half-space `H` for `L²(H)` functions along a
tangential vector `τ`. -/
theorem setIntegral_mul_diffQuot_neg_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ)
    (p q : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
      p x * ((-t)⁻¹ * (q (x + (-t) • τ) - q x)) =
    -∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
      (t⁻¹ * (p (x + t • τ) - p x)) * q x := by
  let H := halfSpaceN hn
  have hmp_p := measurePreserving_add_smul_halfSpaceN hn hτ t
  have hmp_m := measurePreserving_add_smul_halfSpaceN hn hτ (-t)
  have hmem_p : MemLp (fun x ↦ p (x + t • τ)) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp p).comp_measurePreserving hmp_p
  have hmem_q : MemLp (fun x ↦ q (x + (-t) • τ)) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp q).comp_measurePreserving hmp_m
  have hint1 : Integrable (fun x ↦ p x * q (x + (-t) • τ))
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp p).integrable_mul hmem_q
  have hint2 : Integrable (fun x ↦ p x * q x)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp p).integrable_mul (Lp.memLp q)
  have hint3 : Integrable (fun x ↦ p (x + t • τ) * q x)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    hmem_p.integrable_mul (Lp.memLp q)
  have hshift : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p (x + t • τ) * q x =
      ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q (x + (-t) • τ) := by
    have h := hmp_p.integral_comp (Homeomorph.addRight (t • τ)).measurableEmbedding
      (fun y ↦ p y * q (y + (-t) • τ))
    have hc : ∀ x : EuclideanSpace ℝ (Fin n), x + t • τ + (-t) • τ = x := fun x ↦ by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    simpa [hc] using h
  have hL : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        p x * ((-t)⁻¹ * (q (x + (-t) • τ) - q x)) =
      (-t)⁻¹ * ((∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q (x + (-t) • τ)) -
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q x) := by
    rw [← integral_sub hint1 hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hR : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        (t⁻¹ * (p (x + t • τ) - p x)) * q x =
      t⁻¹ * ((∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p (x + t • τ) * q x) -
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q x) := by
    rw [← integral_sub hint3 hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hL, hR, hshift, inv_neg]
  ring

/-- Normal-direction weak second derivative from the interior weak equation on an open set `Ω`,
without requiring zero Dirichlet boundary values. -/
theorem exists_hasWeakLineDerivOn_inner_gradient_normal' {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} {U : W1p volume Ω 2}
    (hU : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume)
    (htan : ∀ y τ, ⟪τ, ν⟫_ℝ = 0 →
      ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, y⟫_ℝ) G τ) :
    ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, ν⟫_ℝ) G ν := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ν' : EuclideanSpace ℝ (Fin n) := (‖ν‖ ^ 2)⁻¹ • ν
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  have hN : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.mpr hν) 2
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  have hP : ∀ z, ⟪P z, ν⟫_ℝ = 0 := fun z ↦ real_inner_sub_div_norm_sq_smul_self_eq_zero z ν
  have hswap : ∀ τ, ⟪τ, ν⟫_ℝ = 0 →
      ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, τ⟫_ℝ) G ν := fun τ hτ ↦ by
    obtain ⟨G, hG⟩ := htan ν τ hτ
    exact ⟨G, W1p.hasWeakLineDerivOn_inner_gradient_comm hG⟩
  let β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p q x ↦ matrixBilinearForm (a x) p q
  have hβL := lipschitzOnWith_matrixBilinearForm_apply_apply hK
  have hgrad : ∀ z, MemLp (fun x ↦ ⟪W1p.gradient U x, z⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun z ↦
    (Lp.memLp (W1p.gradient U)).inner_const z
  have hprod : ∀ p q z v,
      (∃ G₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, z⟫_ℝ) G₀ v) →
      ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ β p q x • ⟪W1p.gradient U x, z⟫_ℝ) G v := by
    rintro p q z v ⟨G₀, hG₀⟩
    exact hG₀.exists_lp_lipschitzOnWith_smul (hβL p q)
      (fun _ hx ↦ ha.norm_point_matrixBilinearForm_le hx p q) (hgrad z) (Lp.memLp G₀)
  choose G hG using fun i j ↦ hprod (b i) (b j) (b j) (P (b i)) (htan (b j) (P (b i)) (hP (b i)))
  have hloc : ∀ p j, LocallyIntegrableOn
      (fun x ↦ β p (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) Ω volume := fun p j ↦ by
    have h := ((W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv
    simp only [innerSL_apply_apply] at h
    exact h.continuousOn_smul Ω.isOpen.isLocallyClosed (hβL p (b j)).continuousOn
  have hW_loc := locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ hloc ν' j
  have hG_loc : LocallyIntegrableOn (fun x ↦ ∑ i, ∑ j, G i j x) Ω volume :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦
      locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ (hG i j).locallyIntegrableOn_deriv
  have hf_loc : LocallyIntegrableOn (f : EuclideanSpace ℝ (Fin n) → ℝ) Ω volume :=
    Lp.locallyIntegrableOn f (by norm_num)
  have hW : HasWeakLineDerivOn volume Ω
      (fun x ↦ ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ)
      (fun x ↦ -(f x + ∑ i, ∑ j, G i j x)) ν := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hW_loc, (hf_loc.add hG_loc).neg,
      fun φ ↦ ?_⟩
    have hφ : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      φ.contDiff.differentiable (by simp)
    have hI : ∀ (v p : EuclideanSpace ℝ (Fin n)) j, Integrable (fun x ↦
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v •
          (β p (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ)) volume :=
      fun v p j ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc p j) φ v
    have hIW : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ν •
        ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hW_loc φ ν
    have hsplit : ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ν •
          ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ ∂volume +
        ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (P (b i)) •
          (β (b i) (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) ∂volume =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume := by
      have hpt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), matrixBilinearForm (a x)
            (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient U x) ∂volume =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ν •
              ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ +
            ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (P (b i)) •
              (β (b i) (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ)) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx,
          b.bilin_eq_inner_mul_sum_add_sum_sum (matrixBilinearForm (a x)) ν]
        simp only [inner_gradient_left, (hφ x).lineDeriv_eq_fderiv, smul_eq_mul, Finset.mul_sum,
          P, ν', β]
      rw [← hU φ, energyFormH1_zero_zero_eq_setIntegral, hpt,
        integral_add hIW.integrableOn (integrable_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn),
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hI (P (b i)) (b i) j).integrableOn,
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ν]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn]
      exact Finset.sum_congr rfl fun j _ ↦
        (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (P (b i))).symm
    have htan_eq : ∀ i j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (P (b i)) •
        (β (b i) (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) ∂volume =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • G i j x ∂volume := fun i j ↦
      (hG i j).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hIG : ∀ i j,
        Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • G i j x) volume :=
      fun i j ↦ φ.integrable_smul (hG i j).locallyIntegrableOn_deriv
    have hR := TestFunction.neg_integral_smul_neg_add_eq φ hf_loc hIG
    rw [hR, ← hsplit]
    simp only [htan_eq, Finset.sum_neg_distrib]
    ring
  choose T hT using fun j ↦ hprod ν' (b j) (P (b j)) ν (hswap (P (b j)) (hP (b j)))
  have hR := hW.sub (HasWeakLineDerivOn.sum Finset.univ fun j _ ↦ hT j)
  have hRc : ∀ x, (∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) -
      ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, P (b j)⟫_ℝ =
        β ν' ν' x * ⟪W1p.gradient U x, ν⟫_ℝ := fun x ↦
    b.sum_smul_inner_sub_sum_smul_inner_proj (matrixBilinearForm (a x)) ν (W1p.gradient U x)
  obtain ⟨L, B, hrL, hrb, hne⟩ := exists_lipschitzOnWith_inv_matrixBilinearForm_self ha hK
    (smul_ne_zero (inv_ne_zero hN.ne') hν)
  have hRm : MemLp (fun x ↦ (∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) -
      ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, P (b j)⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    simp only [hRc]
    exact (memLp_top_of_bound ((hβL ν' ν').continuousOn.aestronglyMeasurable hΩm)
      (Lam * ‖ν'‖ * ‖ν'‖) ((ae_restrict_mem hΩm).mono fun x hx ↦
        ha.norm_point_matrixBilinearForm_le hx ν' ν')).mul (hgrad ν)
  have hR'm : MemLp (fun x ↦ -(f x + ∑ i, ∑ j, G i j x) - ∑ j, T j x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((Lp.memLp f).add (memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
      Lp.memLp (G i j))).neg.sub (memLp_finsetSum _ fun j _ ↦ Lp.memLp (T j))
  obtain ⟨G', hG'⟩ := hR.exists_lp_lipschitzOnWith_smul hrL hrb hRm hR'm
  refine ⟨G', hG'.congr_ae ?_⟩
  filter_upwards [ae_restrict_mem hΩm] with x hx
  refine (congrArg (fun t ↦ (β ν' ν' x)⁻¹ • t) (hRc x)).trans ?_
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne x hx), one_mul]

end TauCeti.PDE
