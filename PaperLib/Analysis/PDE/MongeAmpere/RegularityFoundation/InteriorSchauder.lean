module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.PDE.MongeAmpere.RegularityFoundation.PogorelovInterior
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

import PaperLib.Analysis.PDE.MongeAmpere.Sb.EvansKrylovInterior
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior Aleksandrov–Bakelman–Pucci and Evans–Krylov `C^{2,γ}` Regularity for Monge–Ampère

This module establishes two core interior regularity pillars for classical convex solutions of the
real Monge–Ampère equation on bounded open domains `Ω ⊆ ℝⁿ` (`n ≥ 1`):

1. **Aleksandrov–Bakelman–Pucci (ABP) estimates, maximum principle, and comparison** for the
   linearized Monge–Ampère cofactor operator `L_u w = tr(cof(D² u) D² w)` expressed via
   `TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w`.
2. **Unconditional interior `C^{2,γ}` oscillation decay and Hölder estimates** obtained by
   combining the interior Pogorelov `C²` uniform-ellipticity estimate
   (`PogorelovInterior.uniformlyEllipticOn_subSection_of_pogorelov`) with the interior
   Evans–Krylov theorem (`TauCeti.PDE.exists_evansKrylov_interior_holder`), both on strictly
   interior convex sections `S_θ` and on interior sublevel sets `{x ∈ Ω | u x < -δ}` of
   boundary-vanishing solutions.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.MongeAmpere.Regularity.abp_mongeAmpere_cofactor_bound`: explicit ABP `Lⁿ` upper bound
  for the Monge–Ampère cofactor operator with weight `(det D² u)^((n - 1) / n)`.
- `PaperLib.MongeAmpere.Regularity.abp_mongeAmpere_cofactor_maximum_principle`: maximum principle
  for cofactor subsolutions `L_u w ≥ 0` on `Ω`.
- `PaperLib.MongeAmpere.Regularity.abp_mongeAmpere_cofactor_comparison`: comparison principle for
  `L_u w₁ ≥ L_u w₂` on `Ω` with `w₁ ≤ w₂` on `frontier Ω`.
- `PaperLib.MongeAmpere.Regularity.evansKrylov_interior_c2gamma_subSection`: unconditional
  Pogorelov + Evans–Krylov interior `C^{2,γ₀}` oscillation decay on strictly interior sub-sections
  `S_θ`.
- `PaperLib.MongeAmpere.Regularity.evansKrylov_interior_holderOn_ball`: explicit `HolderOnWith`
  bound on `iteratedFDeriv ℝ 2 u` on half-radius balls `ball x₀ (R / 2)` inside `S_θ`.
- `PaperLib.MongeAmpere.Regularity.evansKrylov_interior_c2gamma_of_eq_zero_frontier`: uniform
  ellipticity and interior `C^{2,γ₀}` oscillation decay on sublevel sets `{x ∈ Ω | u x < -δ}` for
  `u ∈ C⁴(Ω) ∩ C⁰(closure Ω)` vanishing on `frontier Ω`.

## References

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, 2001, §§9.1, 17.4–17.6.
- C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Birkhäuser, 2016, Chapters 1, 4, and 6.
- A. Figalli, *The Monge–Ampère Equation and Its Applications*, European Mathematical Society,
  2017, Chapters 2–3.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Real

namespace PaperLib.MongeAmpere.Regularity

section PrivateHelpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- On an open set `Ω`, a convex `C²` function with positive Monge–Ampère determinant has
positive-definite Hessian and cofactor matrices everywhere on `Ω`. -/
private lemma cofactor_posDef_of_convexOn_det_pos {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : E} (hx : x ∈ Ω) (hdet : 0 < PaperLib.PDE.mongeAmpereDet u x) :
    (PaperLib.PDE.mongeAmpereCofactor u x).PosDef := by
  have hpsd := PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hx
  have hH_pd : (PaperLib.PDE.mongeAmpereHessian u x).PosDef := by
    rw [hpsd.posDef_iff_det_ne_zero, PaperLib.PDE.det_mongeAmpereHessian]
    exact hdet.ne'
  exact PaperLib.PDE.mongeAmpereCofactor_posDef hH_pd

/-- On a point with `0 < mongeAmpereDet u y`, the `n`-th root of `det (cof D² u)` equals
`(det D² u) ^ ((n - 1) / n)`. -/
private lemma det_cofactor_rpow_inv_eq (hn : 1 ≤ n) {u : E → ℝ} {y : E}
    (hdet : 0 < PaperLib.PDE.mongeAmpereDet u y) :
    (PaperLib.PDE.mongeAmpereCofactor u y).det ^ (n : ℝ)⁻¹ =
      (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  rw [PaperLib.PDE.det_mongeAmpereCofactor, ← Real.rpow_natCast,
    ← Real.rpow_mul hdet.le, Nat.cast_sub hn, Nat.cast_one, div_eq_mul_inv]

/-- Bounding the bilinear form `|D² f(x)(v, v)|` by `‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ ^ 2`. -/
private lemma abs_fderiv_fderiv_self_le_norm_iteratedFDeriv_two {f : E → ℝ} {x v : E} :
    |fderiv ℝ (fderiv ℝ f) x v v| ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ ^ 2 := by
  have h1 : fderiv ℝ (fderiv ℝ f) x v v = iteratedFDeriv ℝ 2 f x ![v, v] := by
    simpa using (iteratedFDeriv_two_apply f x ![v, v]).symm
  rw [h1]
  calc |iteratedFDeriv ℝ 2 f x ![v, v]|
      = ‖iteratedFDeriv ℝ 2 f x ![v, v]‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ∏ k : Fin 2, ‖(![v, v] : Fin 2 → E) k‖ :=
        (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, v]
    _ = ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ ^ 2 := by simp [Fin.prod_univ_two, sq]

/-- Operator-norm comparison between `iteratedFDeriv ℝ 2 u` and `fderiv ℝ (fderiv ℝ u)`. -/
private lemma norm_iteratedFDeriv_two_sub_le {u : E → ℝ} (z₁ z₂ : E) :
    ‖iteratedFDeriv ℝ 2 u z₁ - iteratedFDeriv ℝ 2 u z₂‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) z₁ - fderiv ℝ (fderiv ℝ u) z₂‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm, sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, Fin.prod_univ_two]
  change ‖(fderiv ℝ (fderiv ℝ u) z₁ - fderiv ℝ (fderiv ℝ u) z₂) (m 0) (m 1)‖ ≤ _
  calc ‖(fderiv ℝ (fderiv ℝ u) z₁ - fderiv ℝ (fderiv ℝ u) z₂) (m 0) (m 1)‖
      ≤ ‖(fderiv ℝ (fderiv ℝ u) z₁ - fderiv ℝ (fderiv ℝ u) z₂) (m 0)‖ * ‖m 1‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ u) z₁ - fderiv ℝ (fderiv ℝ u) z₂‖ * ‖m 0‖) * ‖m 1‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ u) z₁ - fderiv ℝ (fderiv ℝ u) z₂‖ *
          (‖![m 0, m 1] 0‖ * ‖![m 0, m 1] 1‖) := by simp [mul_assoc]

/-- Quadratic-form bound on `fderiv ℝ (∇ u) x` implies the same operator-norm bound on
`iteratedFDeriv ℝ 2 u x`. -/
private lemma norm_iteratedFDeriv_two_le_of_inner_hessian_le {u : E → ℝ} {x : E} {C : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hC : 0 ≤ C)
    (hnn : ∀ w : E, 0 ≤ ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hle : ∀ w : E, ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤ C * ‖w‖ ^ 2) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ C := by
  have hgrad_fderiv : fderiv ℝ (∇ u) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
  have hbilin : ∀ a b : E, ⟪fderiv ℝ (∇ u) x a, b⟫_ℝ = fderiv ℝ (fderiv ℝ u) x a b := fun a b ↦ by
    simp [hgrad_fderiv, InnerProductSpace.toDual_symm_apply]
  have hsym : ∀ a b : E, fderiv ℝ (fderiv ℝ u) x a b = fderiv ℝ (fderiv ℝ u) x b a :=
    (hu.isSymmSndFDerivAt (by norm_num)).eq
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm, iteratedFDeriv_two_apply, Real.norm_eq_abs, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : m 0 = 0
  · simp [h0]
  by_cases h1 : m 1 = 0
  · simp [h1]
  have hn0 : 0 < ‖m 0‖ := norm_pos_iff.mpr h0
  have hn1 : 0 < ‖m 1‖ := norm_pos_iff.mpr h1
  let e₀ : E := ‖m 0‖⁻¹ • m 0
  let e₁ : E := ‖m 1‖⁻¹ • m 1
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn1.ne']
  have hquad_le : ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ u) x v v ∧
      fderiv ℝ (fderiv ℝ u) x v v ≤ C * ‖v‖ ^ 2 := fun v ↦ by
    rw [← hbilin v v]; exact ⟨hnn v, hle v⟩
  have hpol : ∀ s : ℝ, s = 1 ∨ s = -1 →
      4 * (s * fderiv ℝ (fderiv ℝ u) x e₀ e₁) ≤
        C * (‖e₀ + s • e₁‖ ^ 2 + ‖e₀ - s • e₁‖ ^ 2) := fun s hs ↦ by
    have hadd : fderiv ℝ (fderiv ℝ u) x (e₀ + s • e₁) (e₀ + s • e₁) =
        fderiv ℝ (fderiv ℝ u) x e₀ e₀ + 2 * (s * fderiv ℝ (fderiv ℝ u) x e₀ e₁) +
          s ^ 2 * fderiv ℝ (fderiv ℝ u) x e₁ e₁ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym e₁ e₀]; ring
    have hsub : fderiv ℝ (fderiv ℝ u) x (e₀ - s • e₁) (e₀ - s • e₁) =
        fderiv ℝ (fderiv ℝ u) x e₀ e₀ - 2 * (s * fderiv ℝ (fderiv ℝ u) x e₀ e₁) +
          s ^ 2 * fderiv ℝ (fderiv ℝ u) x e₁ e₁ := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym e₁ e₀]; ring
    have h1 := (hquad_le (e₀ + s • e₁)).2
    have h2 := (hquad_le (e₀ - s • e₁)).1
    have h3 : 0 ≤ C * ‖e₀ - s • e₁‖ ^ 2 := mul_nonneg hC (sq_nonneg _)
    rcases hs with rfl | rfl <;> linarith
  have hpar : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖e₀ + s • e₁‖ ^ 2 + ‖e₀ - s • e₁‖ ^ 2 = 4 := fun s hs ↦ by
    have h := parallelogram_law_with_norm ℝ e₀ (s • e₁)
    have hnorm_s : ‖s • e₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, he₁, mul_one]
      rcases hs with rfl | rfl <;> simp
    rw [he₀, hnorm_s] at h
    nlinarith
  have habs_e : |fderiv ℝ (fderiv ℝ u) x e₀ e₁| ≤ C := by
    rw [abs_le]
    have hpos := hpol 1 (Or.inl rfl)
    have hneg := hpol (-1) (Or.inr rfl)
    rw [hpar 1 (Or.inl rfl)] at hpos
    rw [hpar (-1) (Or.inr rfl)] at hneg
    constructor <;> linarith
  have hscale : fderiv ℝ (fderiv ℝ u) x (m 0) (m 1) =
      (‖m 0‖ * ‖m 1‖) * fderiv ℝ (fderiv ℝ u) x e₀ e₁ := by
    have hm0 : m 0 = ‖m 0‖ • e₀ := by
      simp [e₀, smul_smul, mul_inv_cancel₀ hn0.ne']
    have hm1 : m 1 = ‖m 1‖ • e₁ := by
      simp [e₁, smul_smul, mul_inv_cancel₀ hn1.ne']
    conv_lhs => rw [hm0, hm1]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [hscale, abs_mul, abs_of_pos (mul_pos hn0 hn1)]
  calc ‖m 0‖ * ‖m 1‖ * |fderiv ℝ (fderiv ℝ u) x e₀ e₁|
      ≤ ‖m 0‖ * ‖m 1‖ * C := mul_le_mul_of_nonneg_left habs_e (mul_pos hn0 hn1).le
    _ = C * (‖m 0‖ * ‖m 1‖) := by ring

/-- Convexity of the radial bowl `TauCeti.mongeAmpereBowl α x₀ R` for `0 ≤ α`. -/
private lemma convexOn_mongeAmpereBowl {α R : ℝ} (hα : 0 ≤ α) (x₀ : E) (s : Set E)
    (hs : Convex ℝ s) : ConvexOn ℝ s (TauCeti.mongeAmpereBowl α x₀ R) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [TauCeti.mongeAmpereBowl_apply, smul_eq_mul]
  have hdiff : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm_sq : ‖a • (x - x₀) + b • (y - x₀)‖ ^ 2 ≤
      a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 := by
    have h1 := norm_add_sq_real (a • (x - x₀)) (b • (y - x₀))
    have h2 := norm_sub_sq_real (x - x₀) (y - x₀)
    have h3 : 0 ≤ a * b * ‖(x - x₀) - (y - x₀)‖ ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right] at h1
    have hiden : a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 - ‖a • (x - x₀) + b • (y - x₀)‖ ^ 2 =
        a * b * ‖(x - x₀) - (y - x₀)‖ ^ 2 := by
      rw [h1, h2]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    linarith
  rw [hdiff]
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hnorm_sq (R ^ 2))
    (div_nonneg hα zero_le_two)
  have hrhs : α / 2 * (a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 - R ^ 2) =
      a * (α / 2 * (‖x - x₀‖ ^ 2 - R ^ 2)) + b * (α / 2 * (‖y - x₀‖ ^ 2 - R ^ 2)) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]; ring
  linarith

/-- Determinant upper bound `det (D² u(x)) ≤ M₂ ^ n` at any point where `‖D² u(x)‖ ≤ M₂`. -/
private lemma mongeAmpereDet_le_pow_of_norm_iteratedFDeriv_le {u : E → ℝ} {x : E} {M₂ : ℝ}
    (hpsd : (PaperLib.PDE.mongeAmpereHessian u x).PosSemidef)
    (hnorm : ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂) :
    PaperLib.PDE.mongeAmpereDet u x ≤ M₂ ^ n := by
  set A := PaperLib.PDE.mongeAmpereHessian u x
  have hA : A.IsHermitian := hpsd.isHermitian
  have heig_le : ∀ i : Fin n, hA.eigenvalues i ≤ M₂ := fun i ↦ by
    let v : E := hA.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hquad : hA.eigenvalues i = iteratedFDeriv ℝ 2 u x ![v, v] := by
      have h1 : ⟪v, A.toEuclideanLin v⟫_ℝ = hA.eigenvalues i := by
        rw [hA.toEuclideanLin_eigenvectorBasis]
        change ⟪v, hA.eigenvalues i • v⟫_ℝ = hA.eigenvalues i
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
      rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm, PaperLib.PDE.dotProduct_mongeAmpereHessian_mulVec,
        iteratedFDeriv_two_apply]
      rfl
    rw [hquad]
    calc iteratedFDeriv ℝ 2 u x ![v, v]
        ≤ ‖iteratedFDeriv ℝ 2 u x ![v, v]‖ := le_abs_self _
      _ ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ∏ k : Fin 2, ‖(![v, v] : Fin 2 → E) k‖ :=
          (iteratedFDeriv ℝ 2 u x).le_opNorm ![v, v]
      _ = ‖iteratedFDeriv ℝ 2 u x‖ := by simp [Fin.prod_univ_two, hv]
      _ ≤ M₂ := hnorm
  rw [← PaperLib.PDE.det_mongeAmpereHessian, hA.det_eq_prod_eigenvalues]
  exact (Finset.prod_le_prod₀ (fun i _ ↦ hpsd.eigenvalues_nonneg i)
    (fun i _ ↦ heig_le i)).trans_eq (by simp)

end PrivateHelpers

section CofactorABP

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Aleksandrov–Bakelman–Pucci (ABP) estimate for the Monge–Ampère cofactor operator.**
Let `1 ≤ n`, let `Ω ⊆ ℝⁿ` be bounded and open, and let `u ∈ C²(Ω)` be convex with strictly positive
Monge–Ampère determinant `0 < mongeAmpereDet u` on `Ω`. If `w ∈ C²(Ω) ∩ C⁰(closure Ω)` satisfies
`f y ≤ L_u w(y)` on the upper contact set `Γ⁺ = upperContactSet w Ω` (where
`L_u w = nonDivergenceOp (mongeAmpereCofactor u) 0 0 w`), `w ≤ m` on `frontier Ω`, and
`f⁻ / (det D² u)^((n - 1) / n) ∈ Lⁿ(Γ⁺)`, then for every `x ∈ Ω`,
`w x ≤ m + diam Ω / (n ωₙ^(1 / n)) ‖f⁻ / (det D² u)^((n - 1) / n)‖_{Lⁿ(Γ⁺)}`. -/
theorem abp_mongeAmpere_cofactor_bound (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    {u w f : E → ℝ} {m : ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hdet_pos : ∀ y ∈ Ω, 0 < PaperLib.PDE.mongeAmpereDet u y)
    (hw_cont : ContinuousOn w (closure Ω)) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hf : ∀ y ∈ TauCeti.PDE.upperContactSet w Ω,
      f y ≤ TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w y)
    (hg : MemLp (fun y ↦ (f y)⁻ /
        (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ)))
      n (volume.restrict (TauCeti.PDE.upperContactSet w Ω)))
    (hm : ∀ z ∈ frontier Ω, w z ≤ m) {x : E} (hx : x ∈ Ω) :
    w x ≤ m + Metric.diam Ω / ((n : ℝ) *
        (volume (ball (0 : E) 1)).toReal ^ (n : ℝ)⁻¹) *
      (eLpNorm (fun y ↦ (f y)⁻ /
          (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ)))
        n (volume.restrict (TauCeti.PDE.upperContactSet w Ω))).toReal := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ha : ∀ y ∈ TauCeti.PDE.upperContactSet w Ω, (PaperLib.PDE.mongeAmpereCofactor u y).PosDef :=
    fun y hy ↦ cofactor_posDef_of_convexOn_det_pos hΩ hu_conv hu_cd
      (TauCeti.PDE.upperContactSet_subset hy) (hdet_pos y (TauCeti.PDE.upperContactSet_subset hy))
  have hf' : ∀ y ∈ TauCeti.PDE.upperContactSet w Ω, f y ≤ ∑ i : Fin n, ∑ j : Fin n,
      PaperLib.PDE.mongeAmpereCofactor u y i j *
        fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro y hy
    simpa [TauCeti.PDE.nonDivergenceOp_apply] using hf y hy
  have hae : (fun y ↦ (f y)⁻ / (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ))) =ᵐ[
        volume.restrict (TauCeti.PDE.upperContactSet w Ω)]
      (fun y ↦ (f y)⁻ / (PaperLib.PDE.mongeAmpereCofactor u y).det ^ (n : ℝ)⁻¹) := by
    have hmeas := TauCeti.PDE.measurableSet_upperContactSet hΩ (hw_cd.of_le (by norm_num))
    filter_upwards [ae_restrict_mem hmeas] with y hy
    rw [det_cofactor_rpow_inv_eq hn (hdet_pos y (TauCeti.PDE.upperContactSet_subset hy))]
  have hg' : MemLp (fun y ↦ (f y)⁻ /
        (PaperLib.PDE.mongeAmpereCofactor u y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
      (Fintype.card (Fin n)) (volume.restrict (TauCeti.PDE.upperContactSet w Ω)) := by
    rw [Fintype.card_fin]
    exact hg.ae_eq hae
  have hmain := TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow hΩ_bdd hΩ hw_cont hw_cd
    ha hf' hg' hm hx
  rw [Fintype.card_fin] at hmain
  rwa [eLpNorm_congr_ae hae.symm] at hmain

/-- **Maximum principle for the Monge–Ampère cofactor operator.**
If `1 ≤ n`, `Ω ⊆ ℝⁿ` is bounded and open, `u ∈ C²(Ω)` is convex with `0 < mongeAmpereDet u` on `Ω`,
and `w ∈ C²(Ω) ∩ C⁰(closure Ω)` satisfies `0 ≤ L_u w` on `Ω`, then
`w x ≤ sSup (w '' frontier Ω)` for every `x ∈ Ω`. -/
theorem abp_mongeAmpere_cofactor_maximum_principle (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    {u w : E → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hdet_pos : ∀ y ∈ Ω, 0 < PaperLib.PDE.mongeAmpereDet u y)
    (hw_cont : ContinuousOn w (closure Ω)) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hsub : ∀ y ∈ Ω,
      0 ≤ TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w y)
    {x : E} (hx : x ∈ Ω) :
    w x ≤ sSup (w '' frontier Ω) := by
  have hcomp_fr : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd : BddAbove (w '' frontier Ω) :=
    (hcomp_fr.image_of_continuousOn (hw_cont.mono frontier_subset_closure)).bddAbove
  have hm : ∀ z ∈ frontier Ω, w z ≤ sSup (w '' frontier Ω) := fun z hz ↦
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hzero_fn : (fun y : E ↦ ((0 : E → ℝ) y)⁻ /
      (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ))) = 0 := by
    ext y; simp
  have hg : MemLp (fun y : E ↦ ((0 : E → ℝ) y)⁻ /
        (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ)))
      n (volume.restrict (TauCeti.PDE.upperContactSet w Ω)) := by
    rw [hzero_fn]; exact MemLp.zero
  have habp := abp_mongeAmpere_cofactor_bound hn hΩ_bdd hΩ hu_conv hu_cd hdet_pos hw_cont hw_cd
    (f := 0) (fun y hy ↦ hsub y (TauCeti.PDE.upperContactSet_subset hy)) hg hm hx
  rw [hzero_fn, eLpNorm_zero] at habp
  simpa using habp

/-- **Comparison principle for the Monge–Ampère cofactor operator.**
If `1 ≤ n`, `Ω ⊆ ℝⁿ` is bounded and open, `u ∈ C²(Ω)` is convex with `0 < mongeAmpereDet u` on `Ω`,
and `w₁, w₂ ∈ C²(Ω) ∩ C⁰(closure Ω)` satisfy `L_u w₂ ≤ L_u w₁` on `Ω` and `w₁ ≤ w₂` on
`frontier Ω`, then `w₁ x ≤ w₂ x` for every `x ∈ Ω`. -/
theorem abp_mongeAmpere_cofactor_comparison (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    {u w₁ w₂ : E → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hdet_pos : ∀ y ∈ Ω, 0 < PaperLib.PDE.mongeAmpereDet u y)
    (hw₁_cont : ContinuousOn w₁ (closure Ω)) (hw₁_cd : ContDiffOn ℝ 2 w₁ Ω)
    (hw₂_cont : ContinuousOn w₂ (closure Ω)) (hw₂_cd : ContDiffOn ℝ 2 w₂ Ω)
    (hop : ∀ y ∈ Ω,
      TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w₂ y ≤
        TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w₁ y)
    (hbdr : ∀ z ∈ frontier Ω, w₁ z ≤ w₂ z) {x : E} (hx : x ∈ Ω) :
    w₁ x ≤ w₂ x := by
  have hsub : ∀ y ∈ Ω, 0 ≤ TauCeti.PDE.nonDivergenceOp
      (PaperLib.PDE.mongeAmpereCofactor u) 0 0 (w₁ - w₂) y := fun y hy ↦ by
    rw [TauCeti.PDE.nonDivergenceOp_sub _ _ _
      (hw₁_cd.contDiffAt (hΩ.mem_nhds hy)) (hw₂_cd.contDiffAt (hΩ.mem_nhds hy))]
    linarith [hop y hy]
  have hzero_fn : (fun y : E ↦ ((0 : E → ℝ) y)⁻ /
      (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ))) = 0 := by
    ext y; simp
  have hg : MemLp (fun y : E ↦ ((0 : E → ℝ) y)⁻ /
        (PaperLib.PDE.mongeAmpereDet u y) ^ (((n : ℝ) - 1) / (n : ℝ)))
      n (volume.restrict (TauCeti.PDE.upperContactSet (w₁ - w₂) Ω)) := by
    rw [hzero_fn]; exact MemLp.zero
  have habp := abp_mongeAmpere_cofactor_bound hn hΩ_bdd hΩ hu_conv hu_cd hdet_pos
    (hw₁_cont.sub hw₂_cont) (hw₁_cd.sub hw₂_cd) (f := 0) (m := 0)
    (fun y hy ↦ hsub y (TauCeti.PDE.upperContactSet_subset hy)) hg
    (fun z hz ↦ by simp only [Pi.sub_apply]; linarith [hbdr z hz]) hx
  rw [hzero_fn, eLpNorm_zero] at habp
  simp only [Pi.sub_apply, ENNReal.toReal_zero, mul_zero, add_zero] at habp
  linarith

end CofactorABP

section InteriorEvansKrylov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Unconditional Pogorelov + Evans–Krylov interior `C^{2,γ₀}` oscillation decay on strictly
interior sub-sections.**
Given `1 ≤ n` and positive parameters `(h, θ, lam, M₁, K₁, K₂)` with `0 < θ < 1`, there exist
universal constants `γ₀ ∈ (0, 1)` and `C_ek > 0` depending only on `(n, lam, h, θ, M₁, K₁, K₂)`
such that for every open `Ω ⊆ ℝⁿ`, every convex `u ∈ C⁴(Ω)`, and every `g ∈ C²(Ω)` satisfying
`det (D² u) = exp g ≥ lam` with gradient and `g`-derivative bounds `(M₁, K₁, K₂)` on a bounded
strictly interior convex section `S = convexSection Ω u y (innerₗ E (∇ u y)) h` (`closure S ⊆ Ω`),
on every ball `closedBall x₀ R ⊆ S_θ` (`R > 0`) and `z ∈ ball x₀ R`,
`‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x₀‖ ≤
  C_ek * (dist z x₀ / R) ^ γ₀ * (M₂ + K₁ * R + K₂ * R ^ 2)`
where `M₂ = pogorelovInteriorConst n h M₁ K₁ K₂ / ((1 - θ) * h) ^ 2`. -/
theorem evansKrylov_interior_c2gamma_subSection (hn : 1 ≤ n)
    {h θ lam M₁ K₁ K₂ : ℝ} (hh : 0 < h) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam : 0 < lam) (hM₁ : 0 ≤ M₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    let M₂ : ℝ := pogorelovInteriorConst n h M₁ K₁ K₂ / ((1 - θ) * h) ^ 2
    ∃ (γ₀ C_ek : ℝ), 0 < γ₀ ∧ γ₀ < 1 ∧ 0 < C_ek ∧
      ∀ {Ω : Set E}, IsOpen Ω →
      ∀ {u g : E → ℝ} {y : E},
        ConvexOn ℝ Ω u → ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω → y ∈ Ω →
        Bornology.IsBounded (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h) →
        closure (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h) ⊆ Ω →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
          lam ≤ PaperLib.PDE.mongeAmpereDet u x) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
          PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x)) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖∇ u x - ∇ u y‖ ≤ M₁) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖fderiv ℝ g x‖ ≤ K₁) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
          ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) →
        ∀ {x₀ z : E} {R : ℝ}, 0 < R →
          closedBall x₀ R ⊆ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h) →
          z ∈ ball x₀ R →
          ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x₀‖ ≤
            C_ek * (dist z x₀ / R) ^ γ₀ * (M₂ + K₁ * R + K₂ * R ^ 2) := by
  intro M₂
  have hM₂_pos : 0 < M₂ :=
    div_pos (pogorelovInteriorConst_pos n hh.le hM₁ hK₁ hK₂)
      (sq_pos_of_pos (mul_pos (by linarith) hh))
  let lam_H : ℝ := min (lam / M₂ ^ (n - 1)) M₂
  have hlam_H : 0 < lam_H := lt_min (div_pos hlam (pow_pos hM₂_pos _)) hM₂_pos
  obtain ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hC_ek_pos, hEK⟩ :=
    TauCeti.PDE.exists_evansKrylov_interior_holder (n := n) hn hlam_H (min_le_right _ _)
  refine ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hC_ek_pos, ?_⟩
  intro Ω hΩ u g y hu_conv hu_cd hg_cd hy hS_bdd hS_cl hdet_low hpde hbd₁ hbd_g1 hbd_g2
    x₀ z R hR hball hz
  let Sθ : Set E := TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h)
  have hℓ_cont : Continuous (innerₗ E (∇ u y)) := by
    have : (innerₗ E (∇ u y) : E → ℝ) = fun p ↦ ⟪∇ u y, p⟫_ℝ :=
      funext fun _ ↦ innerₗ_apply_apply _ _
    rw [this]; exact (innerSL ℝ (∇ u y)).continuous
  have hSθ_open : IsOpen Sθ := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn hℓ_cont
  have hSθ_subS : Sθ ⊆ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h :=
    TauCeti.convexSection_mono_height (by nlinarith)
  have hSθ_subΩ : Sθ ⊆ Ω := fun _ hx ↦ TauCeti.convexSection_subset hx
  have hc2 := pogorelov_convexSection_c2_bound hn hΩ hu_conv hu_cd hg_cd hy hh hθ1
    hS_bdd hS_cl hpde hbd₁ hbd_g1 hbd_g2
  have hell := (uniformlyEllipticOn_subSection_of_pogorelov hn hΩ hu_conv hu_cd hg_cd hy hh hθ0 hθ1
    hlam hS_bdd hS_cl hdet_low hpde hbd₁ hbd_g1 hbd_g2).1
  have hlam_eq : lam_H = lam / M₂ ^ (n - 1) := min_eq_left hell.le
  have hlog_eq : (fun p : E ↦ Real.log (Real.exp (g p))) = g := funext fun p ↦ Real.log_exp (g p)
  exact hEK hSθ_open hK₁ hK₂ hM₂_pos.le
    (hu_conv.subset hSθ_subΩ (TauCeti.convex_convexSection hu_conv))
    (hu_cd.mono hSθ_subΩ)
    ((hg_cd.mono hSθ_subΩ).exp)
    (fun x _ ↦ Real.exp_pos (g x))
    (fun x hx ↦ hpde x (hSθ_subS hx))
    (hlam_eq ▸ hell)
    (fun x hx ↦ by rw [hlog_eq]; exact hbd_g1 x (hSθ_subS hx))
    (fun x hx v ↦ by
      rw [hlog_eq]
      have h1 := abs_fderiv_fderiv_self_le_norm_iteratedFDeriv_two (f := g) (x := x) (v := v)
      have h2 := mul_le_mul_of_nonneg_right (hbd_g2 x (hSθ_subS hx)) (sq_nonneg ‖v‖)
      linarith [(abs_le.mp (h1.trans h2)).1])
    (fun x hx v ↦
      (abs_fderiv_fderiv_self_le_norm_iteratedFDeriv_two (f := u) (x := x) (v := v)).trans
        (mul_le_mul_of_nonneg_right (hc2 x hx) (sq_nonneg ‖v‖)))
    hR hball hz

/-- **Explicit `HolderOnWith` interior `C^{2,γ}` bound on half-radius balls inside `S_θ`.**
Under the hypotheses of `evansKrylov_interior_c2gamma_subSection`, there exist universal constants
`γ : ℝ≥0` (`0 < γ < 1`) and `C_h > 0` depending only on `(n, lam, h, θ, M₁, K₁, K₂)` such that
whenever `closedBall x₀ R ⊆ S_θ` (`R > 0`), the second derivative `iteratedFDeriv ℝ 2 u` satisfies
`HolderOnWith (Real.toNNReal (C_h * (2 / R) ^ (γ : ℝ) * (M₂ + K₁ * R + K₂ * R ^ 2))) γ
  (iteratedFDeriv ℝ 2 u) (ball x₀ (R / 2))`. -/
theorem evansKrylov_interior_holderOn_ball (hn : 1 ≤ n)
    {h θ lam M₁ K₁ K₂ : ℝ} (hh : 0 < h) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam : 0 < lam) (hM₁ : 0 ≤ M₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    let M₂ : ℝ := pogorelovInteriorConst n h M₁ K₁ K₂ / ((1 - θ) * h) ^ 2
    ∃ (γ : ℝ≥0) (C_h : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_h ∧
      ∀ {Ω : Set E}, IsOpen Ω →
      ∀ {u g : E → ℝ} {y : E},
        ConvexOn ℝ Ω u → ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω → y ∈ Ω →
        Bornology.IsBounded (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h) →
        closure (TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h) ⊆ Ω →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
          lam ≤ PaperLib.PDE.mongeAmpereDet u x) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
          PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x)) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖∇ u x - ∇ u y‖ ≤ M₁) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h, ‖fderiv ℝ g x‖ ≤ K₁) →
        (∀ x ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) h,
          ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) →
        ∀ {x₀ : E} {R : ℝ}, 0 < R →
          closedBall x₀ R ⊆ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h) →
          HolderOnWith
            (Real.toNNReal (C_h * (2 / R) ^ (γ : ℝ) * (M₂ + K₁ * R + K₂ * R ^ 2)))
            γ (iteratedFDeriv ℝ 2 u) (ball x₀ (R / 2)) := by
  intro M₂
  have hM₂_pos : 0 < M₂ :=
    div_pos (pogorelovInteriorConst_pos n hh.le hM₁ hK₁ hK₂)
      (sq_pos_of_pos (mul_pos (by linarith) hh))
  obtain ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hC_ek_pos, hEK⟩ :=
    evansKrylov_interior_c2gamma_subSection hn hh hθ0 hθ1 hlam hM₁ hK₁ hK₂
  let γ : ℝ≥0 := ⟨γ₀, hγ₀_pos.le⟩
  let C_h : ℝ := max C_ek 2
  have hγ_pos : 0 < γ := by exact_mod_cast hγ₀_pos
  have hγ_lt1 : γ < 1 := by exact_mod_cast hγ₀_lt1
  have hCh_pos : 0 < C_h := lt_of_lt_of_le hC_ek_pos (le_max_left _ _)
  refine ⟨γ, C_h, hγ_pos, hγ_lt1, hCh_pos, ?_⟩
  intro Ω hΩ u g y hu_conv hu_cd hg_cd hy hS_bdd hS_cl hdet_low hpde hbd₁ hbd_g1 hbd_g2
    x₀ R hR hball
  have hc2 := pogorelov_convexSection_c2_bound hn hΩ hu_conv hu_cd hg_cd hy hh hθ1
    hS_bdd hS_cl hpde hbd₁ hbd_g1 hbd_g2
  have hconst_nn : 0 ≤ C_h * (2 / R) ^ (γ : ℝ) * (M₂ + K₁ * R + K₂ * R ^ 2) := by positivity
  rw [holderOnWith_iff_dist_le]
  intro z₁ hz₁ z₂ hz₂
  rw [Real.coe_toNNReal _ hconst_nn, dist_eq_norm]
  have hR2 : 0 < R / 2 := half_pos hR
  have hratio_eq : (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) = (2 / R) ^ (γ : ℝ) * dist z₁ z₂ ^ (γ : ℝ) := by
    rw [show dist z₁ z₂ / (R / 2) = (2 / R) * dist z₁ z₂ by field_simp [hR.ne']]
    exact Real.mul_rpow (by positivity) dist_nonneg
  by_cases hclose : dist z₁ z₂ < R / 2
  · have hsub_z₂ : closedBall z₂ (R / 2) ⊆
        TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h) := fun p hp ↦ by
      refine hball (mem_closedBall.mpr ?_)
      have h1 : dist p z₂ ≤ R / 2 := mem_closedBall.mp hp
      have h2 : dist z₂ x₀ < R / 2 := mem_ball.mp hz₂
      linarith [dist_triangle p z₂ x₀]
    have hosc := hEK hΩ hu_conv hu_cd hg_cd hy hS_bdd hS_cl hdet_low hpde hbd₁ hbd_g1 hbd_g2
      hR2 hsub_z₂ (mem_ball.mpr hclose)
    have hbrack : M₂ + K₁ * (R / 2) + K₂ * (R / 2) ^ 2 ≤ M₂ + K₁ * R + K₂ * R ^ 2 := by
      nlinarith [mul_nonneg hK₁ hR.le, mul_nonneg hK₂ (sq_nonneg R)]
    have hmain : ‖iteratedFDeriv ℝ 2 u z₁ - iteratedFDeriv ℝ 2 u z₂‖ ≤
        C_h * (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) * (M₂ + K₁ * R + K₂ * R ^ 2) :=
      (norm_iteratedFDeriv_two_sub_le z₁ z₂).trans <| hosc.trans <| by
        have h1 : C_ek ≤ C_h := le_max_left _ _
        have h2 : 0 ≤ (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) := by positivity
        have h3 : 0 ≤ M₂ + K₁ * (R / 2) + K₂ * (R / 2) ^ 2 := by positivity
        change C_ek * (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) * (M₂ + K₁ * (R / 2) + K₂ * (R / 2) ^ 2) ≤ _
        calc C_ek * (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) * (M₂ + K₁ * (R / 2) + K₂ * (R / 2) ^ 2)
            ≤ C_h * (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) * (M₂ + K₁ * (R / 2) + K₂ * (R / 2) ^ 2) := by
              gcongr
          _ ≤ C_h * (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) * (M₂ + K₁ * R + K₂ * R ^ 2) := by
              gcongr
    rw [hratio_eq] at hmain
    linarith
  · push Not at hclose
    have hz₁_S : z₁ ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h) :=
      hball (mem_closedBall.mpr (by linarith [mem_ball.mp hz₁]))
    have hz₂_S : z₂ ∈ TauCeti.convexSection Ω u y (innerₗ E (∇ u y)) (θ * h) :=
      hball (mem_closedBall.mpr (by linarith [mem_ball.mp hz₂]))
    have htri : ‖iteratedFDeriv ℝ 2 u z₁ - iteratedFDeriv ℝ 2 u z₂‖ ≤ 2 * M₂ :=
      (norm_sub_le _ _).trans (by linarith [hc2 z₁ hz₁_S, hc2 z₂ hz₂_S])
    have hone_le : (1 : ℝ) ≤ (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) :=
      Real.one_le_rpow ((one_le_div hR2).mpr hclose) γ.coe_nonneg
    have hbrack : 2 * M₂ ≤ C_h * (M₂ + K₁ * R + K₂ * R ^ 2) := by
      have h2le : (2 : ℝ) ≤ C_h := le_max_right _ _
      have hMle : M₂ ≤ M₂ + K₁ * R + K₂ * R ^ 2 := by
        nlinarith [mul_nonneg hK₁ hR.le, mul_nonneg hK₂ (sq_nonneg R)]
      nlinarith
    calc ‖iteratedFDeriv ℝ 2 u z₁ - iteratedFDeriv ℝ 2 u z₂‖
        ≤ 2 * M₂ := htri
      _ ≤ C_h * (M₂ + K₁ * R + K₂ * R ^ 2) * 1 := by linarith
      _ ≤ C_h * (M₂ + K₁ * R + K₂ * R ^ 2) * (dist z₁ z₂ / (R / 2)) ^ (γ : ℝ) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = C_h * (2 / R) ^ (γ : ℝ) * (M₂ + K₁ * R + K₂ * R ^ 2) * dist z₁ z₂ ^ (γ : ℝ) := by
          rw [hratio_eq]; ring

/-- **Uniform ellipticity and interior `C^{2,γ₀}` oscillation decay on sublevel sets for
boundary-vanishing solutions (`u = 0` on `frontier Ω`).**
Given `1 ≤ n` and parameters `(M₀, M₁, K₁, K₂, lam, δ)` with `lam, δ > 0`, there exist universal
constants `γ₀ ∈ (0, 1)` and `C_ek > 0` depending only on `(n, M₀, M₁, K₁, K₂, lam, δ)` such that
for every bounded open `Ω ⊆ ℝⁿ`, every convex `u ∈ C⁴(Ω) ∩ C⁰(closure Ω)` with `u < 0` on `Ω`,
`u = 0` on `frontier Ω`, and every `g ∈ C²(Ω)` with `det (D² u) = exp g ≥ lam` on `Ω` and bounds
`(M₀, M₁, K₁, K₂)`, whenever the sublevel set `U_δ = {x ∈ Ω | u x < -δ}` is nonempty, both
`mongeAmpereHessian u` and `mongeAmpereCofactor u` are uniformly elliptic on `U_δ` and every ball
`closedBall x₀ R ⊆ U_δ` (`R > 0`) obeys the interior `C^{2,γ₀}` oscillation decay bound with
`M₂ = pogorelovInteriorConst n M₀ M₁ K₁ K₂ / δ ^ 2`. -/
theorem evansKrylov_interior_c2gamma_of_eq_zero_frontier (hn : 1 ≤ n)
    {M₀ M₁ K₁ K₂ lam δ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hlam : 0 < lam) (hδ : 0 < δ) :
    let M₂ : ℝ := pogorelovInteriorConst n M₀ M₁ K₁ K₂ / δ ^ 2
    ∃ (γ₀ C_ek : ℝ), 0 < γ₀ ∧ γ₀ < 1 ∧ 0 < C_ek ∧
      ∀ {Ω : Set E}, IsOpen Ω → Bornology.IsBounded Ω →
      ∀ {u g : E → ℝ},
        ConvexOn ℝ Ω u → ContDiffOn ℝ 4 u Ω → ContinuousOn u (closure Ω) →
        ContDiffOn ℝ 2 g Ω →
        (∀ x ∈ Ω, u x < 0) → (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ Ω, lam ≤ PaperLib.PDE.mongeAmpereDet u x) →
        (∀ x ∈ Ω, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x)) →
        (∀ x ∈ Ω, -u x ≤ M₀) → (∀ x ∈ Ω, ‖∇ u x‖ ≤ M₁) →
        (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K₁) → (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K₂) →
        ({x ∈ Ω | u x < -δ}).Nonempty →
        let Uδ : Set E := {x ∈ Ω | u x < -δ}
        TauCeti.PDE.UniformlyEllipticOn Uδ (PaperLib.PDE.mongeAmpereHessian u)
            (lam / M₂ ^ (n - 1)) M₂ ∧
          TauCeti.PDE.UniformlyEllipticOn Uδ (PaperLib.PDE.mongeAmpereCofactor u)
            (lam / M₂) (M₂ ^ (n - 1)) ∧
          ∀ {x₀ z : E} {R : ℝ}, 0 < R → closedBall x₀ R ⊆ Uδ → z ∈ ball x₀ R →
            ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x₀‖ ≤
              C_ek * (dist z x₀ / R) ^ γ₀ * (M₂ + K₁ * R + K₂ * R ^ 2) := by
  intro M₂
  have hM₂_pos : 0 < M₂ :=
    div_pos (pogorelovInteriorConst_pos n hM₀ hM₁ hK₁ hK₂) (sq_pos_of_pos hδ)
  let lam_H : ℝ := min (lam / M₂ ^ (n - 1)) M₂
  have hlam_H : 0 < lam_H := lt_min (div_pos hlam (pow_pos hM₂_pos _)) hM₂_pos
  obtain ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hC_ek_pos, hEK⟩ :=
    TauCeti.PDE.exists_evansKrylov_interior_holder (n := n) hn hlam_H (min_le_right _ _)
  refine ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hC_ek_pos, ?_⟩
  intro Ω hΩ hΩ_bdd u g hu_conv hu_cd hu_cont hg_cd hu_neg hu_fr hdet_low hpde
    hbd₀ hbd₁ hbd_g1 hbd_g2 hUδ_ne Uδ
  have hpd : ∀ x ∈ Ω, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ := fun x hx w hw ↦ by
    have hpsd := PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv
      (hu_cd.of_le (by norm_num)) hx
    have hH_pd : (PaperLib.PDE.mongeAmpereHessian u x).PosDef := by
      rw [hpsd.posDef_iff_det_ne_zero, PaperLib.PDE.det_mongeAmpereHessian, hpde x hx]
      exact (Real.exp_pos _).ne'
    have hgrad_fderiv : fderiv ℝ (∇ u) x =
        (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ u) x) := by
      have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
        ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
      exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
        hdiff.hasFDerivAt).fderiv
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH_pd).2 (x := WithLp.ofLp w)
      (fun h0 ↦ hw (WithLp.ofLp_injective 2 (by simpa using h0)))
    rw [star_trivial, PaperLib.PDE.dotProduct_mongeAmpereHessian_mulVec] at hpos
    simpa [hgrad_fderiv, InnerProductSpace.toDual_symm_apply] using hpos
  have hpog := pogorelov_interior_c2_bound_of_eq_zero_frontier hn hΩ hΩ_bdd hu_cd hu_cont hg_cd
    hu_neg hu_fr hpd hpde hbd₀ hbd₁ hbd_g1 hbd_g2
  have hc2 : ∀ x ∈ Uδ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂ := fun x hx ↦ by
    have hsq_ge : δ ^ 2 ≤ (-u x) ^ 2 := by nlinarith [hx.2, hδ]
    refine norm_iteratedFDeriv_two_le_of_inner_hessian_le
      ((hu_cd.contDiffAt (hΩ.mem_nhds hx.1)).of_le (by norm_num)) hM₂_pos.le
      (fun w ↦ if hw : w = 0 then by simp [hw] else (hpd x hx.1 w hw).le) (fun w ↦ ?_)
    have hnn : 0 ≤ ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ :=
      if hw : w = 0 then by simp [hw] else (hpd x hx.1 w hw).le
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
    exact (mul_le_mul_of_nonneg_right hsq_ge hnn).trans (hpog x hx.1 w)
  have hpsd : ∀ x ∈ Uδ, (PaperLib.PDE.mongeAmpereHessian u x).PosSemidef := fun x hx ↦
    PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv
      (hu_cd.of_le (by norm_num)) hx.1
  obtain ⟨x₁, hx₁⟩ := hUδ_ne
  have hlamM : lam ≤ M₂ ^ n :=
    (hdet_low x₁ hx₁.1).trans (mongeAmpereDet_le_pow_of_norm_iteratedFDeriv_le (hpsd x₁ hx₁)
      (hc2 x₁ hx₁))
  obtain ⟨hH_ell, hcof_ell⟩ := PaperLib.PDE.uniformlyEllipticOn_hessian_and_cofactor_of_bounds
    hn hlam hM₂_pos hlamM hpsd (fun x hx ↦ hdet_low x hx.1) hc2
  have hUδ_open : IsOpen Uδ := hu_cd.continuousOn.isOpen_inter_preimage hΩ isOpen_Iio
  have hUδ_conv : Convex ℝ Uδ := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨hu_conv.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hle := hu_conv.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hle
    have hlt : a * u x + b * u y < a * (-δ) + b * (-δ) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hy.2]
      · have h1 : a * u x < a * (-δ) := mul_lt_mul_of_pos_left hx.2 ha'
        have h2 : b * u y ≤ b * (-δ) := mul_le_mul_of_nonneg_left hy.2.le hb
        linarith
    linarith [show a * (-δ) + b * (-δ) = -δ by rw [← add_mul, hab, one_mul]]
  have hlam_eq : lam_H = lam / M₂ ^ (n - 1) := min_eq_left hH_ell.le
  have hlog_eq : (fun p : E ↦ Real.log (Real.exp (g p))) = g := funext fun p ↦ Real.log_exp (g p)
  have hUδ_subΩ : Uδ ⊆ Ω := fun _ hx ↦ hx.1
  refine ⟨hH_ell, hcof_ell, fun {x₀ z R} hR hball hz ↦ ?_⟩
  exact hEK hUδ_open hK₁ hK₂ hM₂_pos.le
    (hu_conv.subset hUδ_subΩ hUδ_conv)
    (hu_cd.mono hUδ_subΩ)
    ((hg_cd.mono hUδ_subΩ).exp)
    (fun x _ ↦ Real.exp_pos (g x))
    (fun x hx ↦ hpde x hx.1)
    (hlam_eq ▸ hH_ell)
    (fun x hx ↦ by rw [hlog_eq]; exact hbd_g1 x hx.1)
    (fun x hx v ↦ by
      rw [hlog_eq]
      have h1 := abs_fderiv_fderiv_self_le_norm_iteratedFDeriv_two (f := g) (x := x) (v := v)
      have h2 := mul_le_mul_of_nonneg_right (hbd_g2 x hx.1) (sq_nonneg ‖v‖)
      linarith [(abs_le.mp (h1.trans h2)).1])
    (fun x hx v ↦
      (abs_fderiv_fderiv_self_le_norm_iteratedFDeriv_two (f := u) (x := x) (v := v)).trans
        (mul_le_mul_of_nonneg_right (hc2 x hx) (sq_nonneg ‖v‖)))
    hR hball hz

end InteriorEvansKrylov

section Witnesses

/-- **Non-degenerate radial bowl witness.**
For every `1 ≤ n`, `x₀ ∈ ℝⁿ`, `α > 0`, and `R > 0`, the radial bowl
`u(x) = (α / 2) (‖x - x₀‖² - R²)` on `ball x₀ R` satisfies `mongeAmpereDet u = α ^ n`, obeys the
ABP cofactor maximum principle `u x ≤ sSup (u '' frontier (ball x₀ R))` with `L_u u = n α^n > 0`,
and exhibits uniform ellipticity, interior `C^{2,γ₀}` oscillation decay, and an explicit
`HolderOnWith` bound on `iteratedFDeriv ℝ 2 u`. -/
private theorem interiorSchauder_radialBowl_witness {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    let E := EuclideanSpace ℝ (Fin n)
    let u := TauCeti.mongeAmpereBowl α x₀ R
    let δ : ℝ := α / 4 * R ^ 2
    let M₂ : ℝ := pogorelovInteriorConst n (α / 2 * R ^ 2) (α * R) 0 0 / δ ^ 2
    let Uδ : Set E := {x ∈ ball x₀ R | u x < -δ}
    (∀ x ∈ ball x₀ R, PaperLib.PDE.mongeAmpereDet u x = α ^ n) ∧
    (∀ x ∈ ball x₀ R,
      TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 u x =
        (n : ℝ) * α ^ n) ∧
    (∀ x ∈ ball x₀ R, u x ≤ sSup (u '' frontier (ball x₀ R))) ∧
    (∃ (γ₀ C_ek : ℝ), 0 < γ₀ ∧ γ₀ < 1 ∧ 0 < C_ek ∧
      TauCeti.PDE.UniformlyEllipticOn Uδ (PaperLib.PDE.mongeAmpereHessian u)
          (α ^ n / M₂ ^ (n - 1)) M₂ ∧
        ∀ {x₁ z : E} {r : ℝ}, 0 < r → closedBall x₁ r ⊆ Uδ → z ∈ ball x₁ r →
          ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x₁‖ ≤
            C_ek * (dist z x₁ / r) ^ γ₀ * M₂) ∧
    (∃ (γ : ℝ≥0) (C_h : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_h ∧
      HolderOnWith
        (Real.toNNReal (C_h * (2 / (R / 2)) ^ (γ : ℝ) *
          (pogorelovInteriorConst n (α / 2 * R ^ 2) (α * R) 0 0 /
            ((1 - (1 / 2 : ℝ)) * (α / 2 * R ^ 2)) ^ 2)))
        γ (iteratedFDeriv ℝ 2 u) (ball x₀ (R / 4))) := by
  intro E u δ M₂ Uδ
  have hu_eq : u = TauCeti.mongeAmpereParaboloid α x₀ 0 (-(α / 2 * R ^ 2)) :=
    TauCeti.mongeAmpereBowl_eq_mongeAmpereParaboloid α x₀ R
  have hu_cd_univ : ContDiffOn ℝ 4 u univ :=
    ((hu_eq ▸ TauCeti.contDiff_mongeAmpereParaboloid α x₀ 0 _).of_le le_top).contDiffOn
  have hu_cd : ContDiffOn ℝ 4 u (ball x₀ R) := hu_cd_univ.mono (subset_univ _)
  have hu_cont : ContinuousOn u (closure (ball x₀ R)) :=
    hu_cd_univ.continuousOn.mono (subset_univ _)
  have hu_conv_univ : ConvexOn ℝ univ u := convexOn_mongeAmpereBowl hα.le x₀ univ convex_univ
  have hu_conv : ConvexOn ℝ (ball x₀ R) u :=
    convexOn_mongeAmpereBowl hα.le x₀ (ball x₀ R) (convex_ball x₀ R)
  have hdet : ∀ x, PaperLib.PDE.mongeAmpereDet u x = α ^ n := fun x ↦
    PaperLib.PDE.mongeAmpereDet_mongeAmpereBowl α x₀ R x
  have hLu : ∀ x, TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 u x =
      (n : ℝ) * α ^ n := fun x ↦ by
    rw [TauCeti.PDE.nonDivergenceOp_apply]
    simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
    have hterm : ∀ i j : Fin n, PaperLib.PDE.mongeAmpereCofactor u x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        if i = j then α ^ n else 0 := fun i j ↦ by
      rw [← PaperLib.PDE.mongeAmpereHessian_apply, PaperLib.PDE.mongeAmpereCofactor_mongeAmpereBowl,
        PaperLib.PDE.mongeAmpereHessian_mongeAmpereBowl, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, smul_eq_mul]
      split_ifs with hij
      · rw [mul_one, mul_one, ← pow_succ, Nat.sub_add_cancel hn]
      · simp
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have habp : ∀ x ∈ ball x₀ R, u x ≤ sSup (u '' frontier (ball x₀ R)) := fun x hx ↦
    abp_mongeAmpere_cofactor_maximum_principle hn isBounded_ball isOpen_ball hu_conv
      (hu_cd.of_le (by norm_num)) (fun y _ ↦ by rw [hdet y]; exact pow_pos hα n)
      hu_cont (hu_cd.of_le (by norm_num)) (fun y _ ↦ by rw [hLu y]; positivity) hx
  let g : E → ℝ := fun _ ↦ (n : ℝ) * Real.log α
  have hg_cd : ContDiffOn ℝ 2 g univ := contDiffOn_const
  have hpde : ∀ x, PaperLib.PDE.mongeAmpereDet u x = Real.exp (g x) := fun x ↦ by
    rw [hdet x]; simp [g, Real.exp_nat_mul, Real.exp_log hα]
  have hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ 0 := fun _ ↦ by simp [g]
  have hg2 : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ 0 := fun _ ↦ by
    simp [g, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
  have hM₀_nn : 0 ≤ α / 2 * R ^ 2 := by positivity
  have hM₁_nn : 0 ≤ α * R := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hu_neg : ∀ x ∈ ball x₀ R, u x < 0 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    simp only [u, TauCeti.mongeAmpereBowl_apply]
    have hsq : ‖x - x₀‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    nlinarith
  have hu_fr : ∀ x ∈ frontier (ball x₀ R), u x = 0 := fun x hx ↦ by
    rw [frontier_ball x₀ hR.ne'] at hx
    simpa [u] using TauCeti.mongeAmpereBowl_eq_zero_of_mem_sphere (α := α) hx
  have hbd₀ : ∀ x ∈ ball x₀ R, -u x ≤ α / 2 * R ^ 2 := fun x _ ↦ by
    simp only [u, TauCeti.mongeAmpereBowl_apply]; nlinarith [sq_nonneg ‖x - x₀‖]
  have hbd₁ : ∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ α * R := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [hu_eq, TauCeti.gradient_mongeAmpereParaboloid]
    simp only [map_zero, add_zero, norm_smul, Real.norm_of_nonneg hα.le]; nlinarith
  have hUδ_ne : Uδ.Nonempty := ⟨x₀, mem_ball_self hR, by
    simp only [u, δ, TauCeti.mongeAmpereBowl_apply, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_sub]
    nlinarith [sq_pos_of_pos hR]⟩
  obtain ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hC_ek_pos, hEK⟩ :=
    evansKrylov_interior_c2gamma_of_eq_zero_frontier hn hM₀_nn hM₁_nn le_rfl le_rfl
      (pow_pos hα n) hδ_pos
  obtain ⟨hH_ell, -, hosc⟩ := hEK isOpen_ball isBounded_ball hu_conv hu_cd hu_cont
    (hg_cd.mono (subset_univ _)) hu_neg hu_fr (fun x _ ↦ by rw [hdet x])
    (fun x _ ↦ hpde x) hbd₀ hbd₁ (fun x _ ↦ hg1 x) (fun x _ ↦ hg2 x) hUδ_ne
  -- Also apply `evansKrylov_interior_holderOn_ball` on `Ω = univ` with `h = α / 2 * R ^ 2, θ = 1 /
  -- 2`.
  let h_sec : ℝ := α / 2 * R ^ 2
  have hh_sec : 0 < h_sec := by dsimp [h_sec]; positivity
  have hgrad0 : ∇ u x₀ = 0 := by
    rw [hu_eq, TauCeti.gradient_mongeAmpereParaboloid]; simp
  have hS_eq : TauCeti.convexSection univ u x₀ (innerₗ E (∇ u x₀)) h_sec = ball x₀ R := by
    ext x
    rw [TauCeti.mem_convexSection_iff, hgrad0, mem_ball, dist_eq_norm]
    simp only [mem_univ, true_and, u, h_sec, TauCeti.mongeAmpereBowl_apply, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_sub, map_zero, LinearMap.zero_apply, add_zero]
    constructor <;> intro hx
    · have hsq : ‖x - x₀‖ ^ 2 < R ^ 2 := by nlinarith
      nlinarith [norm_nonneg (x - x₀)]
    · have hsq : ‖x - x₀‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
      nlinarith
  have hSθ_sub : closedBall x₀ (R / 2) ⊆
      TauCeti.convexSection univ u x₀ (innerₗ E (∇ u x₀)) ((1 / 2 : ℝ) * h_sec) := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [TauCeti.mem_convexSection_iff, hgrad0]
    refine ⟨mem_univ _, ?_⟩
    simp only [u, h_sec, TauCeti.mongeAmpereBowl_apply, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_sub, map_zero, LinearMap.zero_apply, add_zero]
    have hsq : ‖x - x₀‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    nlinarith [sq_pos_of_pos hR]
  obtain ⟨γ, C_h, hγ_pos, hγ_lt1, hCh_pos, hHold⟩ :=
    evansKrylov_interior_holderOn_ball hn hh_sec (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (pow_pos hα n) hM₁_nn le_rfl le_rfl
  have hHold_ball := hHold isOpen_univ hu_conv_univ hu_cd_univ hg_cd (mem_univ x₀)
    (hS_eq ▸ isBounded_ball) (subset_univ _)
    (fun x _ ↦ by rw [hdet x]) (fun x _ ↦ hpde x)
    (fun x hx ↦ by rw [hgrad0, sub_zero]; exact hbd₁ x (hS_eq ▸ hx))
    (fun x _ ↦ hg1 x) (fun x _ ↦ hg2 x) (half_pos hR) hSθ_sub
  have hball_eq : R / 2 / 2 = R / 4 := by ring
  rw [hball_eq] at hHold_ball
  refine ⟨fun x _ ↦ hdet x, fun x _ ↦ hLu x, habp,
    ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hC_ek_pos, hH_ell, fun {x₁ z r} hr hsub hz ↦ by
      simpa using hosc hr hsub hz⟩,
    ⟨γ, C_h, hγ_pos, hγ_lt1, hCh_pos, by simpa [h_sec] using hHold_ball⟩⟩

/-- **ABP sharpness witness.**
For `1 ≤ n` and `u(x) = (1 / 2) ‖x‖²` on `ball 0 1 ⊆ ℝⁿ`, we have `mongeAmpereCofactor u = I`.
The superharmonic function `w(x) = 1 - ‖x‖²` vanishes identically on `frontier (ball 0 1)` yet
satisfies `w 0 = 1 > 0 = sSup (w '' frontier (ball 0 1))`, demonstrating the necessity of the
subsolution sign condition `0 ≤ L_u w` since `L_u w = -2 n < 0`. -/
private theorem interiorSchauder_abp_sharpness_witness {n : ℕ} (hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin n)
    let u : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let w : E → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    (∀ x : E, PaperLib.PDE.mongeAmpereCofactor u x = 1) ∧
    (∀ x : E,
      TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w x =
        -2 * (n : ℝ)) ∧
    (∀ x : E,
      TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w x < 0) ∧
    (∀ z ∈ frontier (ball (0 : E) 1), w z = 0) ∧
    sSup (w '' frontier (ball (0 : E) 1)) = 0 ∧
    w 0 = 1 ∧ sSup (w '' frontier (ball (0 : E) 1)) < w 0 := by
  intro E u w
  have hu_eq : u = TauCeti.mongeAmpereParaboloid 1 (0 : E) 0 0 := by
    ext x; simp [u, TauCeti.mongeAmpereParaboloid_apply]
  have hcof : ∀ x : E, PaperLib.PDE.mongeAmpereCofactor u x = 1 := fun x ↦ by
    rw [hu_eq, PaperLib.PDE.mongeAmpereCofactor_mongeAmpereParaboloid]; simp
  have hu_cd : ContDiff ℝ 2 u :=
    (hu_eq ▸ TauCeti.contDiff_mongeAmpereParaboloid 1 (0 : E) 0 0).of_le le_top
  have hw_eq : w = (fun _ : E ↦ (1 : ℝ)) - (2 : ℝ) • u := by
    ext x; simp [w, u]
  have hLw : ∀ x : E,
      TauCeti.PDE.nonDivergenceOp (PaperLib.PDE.mongeAmpereCofactor u) 0 0 w x =
        -2 * (n : ℝ) := fun x ↦ by
    have hfun : PaperLib.PDE.mongeAmpereCofactor u = fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) :=
      funext hcof
    have h2u : ContDiffAt ℝ 2 ((2 : ℝ) • u) x := hu_cd.contDiffAt.const_smul (2 : ℝ)
    rw [hfun, hw_eq, TauCeti.PDE.nonDivergenceOp_sub _ _ _ contDiffAt_const h2u,
      TauCeti.PDE.nonDivergenceOp_const, TauCeti.PDE.nonDivergenceOp_smul,
      TauCeti.PDE.nonDivergenceOp_one_zero_zero_half_norm_sq]
    simp only [Pi.zero_apply, zero_mul, zero_sub]
    ring
  have hfr_zero : ∀ z ∈ frontier (ball (0 : E) 1), w z = 0 := fun z hz ↦ by
    rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hz
    simp [w, hz]
  have hfr_ne : (frontier (ball (0 : E) 1)).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
    rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm, PiLp.norm_single]
    simp
  have himg : w '' frontier (ball (0 : E) 1) = {0} := by
    ext r
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hfr_zero z hz
    · rintro rfl; obtain ⟨z, hz⟩ := hfr_ne; exact ⟨z, hz, hfr_zero z hz⟩
  have hsup : sSup (w '' frontier (ball (0 : E) 1)) = 0 := by
    rw [himg, csSup_singleton]
  have hw0 : w 0 = 1 := by simp [w]
  refine ⟨hcof, hLw, fun x ↦ ?_, hfr_zero, hsup, hw0, by linarith⟩
  rw [hLw x]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith

end Witnesses

end PaperLib.MongeAmpere.Regularity
