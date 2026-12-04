/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.HighOrder.Taylor

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Second-Order Taylor Remainders, Regularized Surrogates, and Norm Powers

Reusable theory extending `PaperLib.Optimization.HighOrder.Taylor`:

1. **Second-order Taylor remainder bound**: for `2 ≤ p` and `C^p` functions `g : E → ℝ` with
   `L_p`-Lipschitz `p`-th derivative,
   `‖D²g(y) - D²(Φ_g^p(·; z))(y)‖ ≤ (L_p / (p - 1)!) * ‖y - z‖ ^ (p - 1)`.
2. **Nesterov's convexity of regularized Taylor surrogates**: for any `p ≥ 1`, any `C^p` convex
   `g : E → ℝ` with `L_p`-Lipschitz `p`-th directional derivative on a real inner product space `E`,
   and any `M_p ≥ p * L_p`, `y ↦ Φ_g^p(y; z) + (M_p / (p + 1)!) * ‖y - z‖ ^ (p + 1)` is convex on
   `Set.univ`.
3. **High-order smoothness of norm powers**: on any real inner product space `E`, for `p ≥ 1` and
   `x₀ : E`, `x ↦ ‖x - x₀‖ ^ (p + 1)` is `C^p` with `(p + 1)!`-Lipschitz `p`-th directional and
   Fréchet derivative.
4. **Positive and sharpness witnesses** on `[Nontrivial E]`.

## Main declarations

- `Optimization.HasLipschitzIteratedFDeriv.hasLipschitzIteratedFDeriv_fderiv`,
  `Optimization.HasLipschitzIteratedFDeriv.norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le`,
  `Optimization.HasLipschitzIteratedDeriv.norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le`.
- `Optimization.HasLipschitzIteratedDeriv.convexOn_highOrderTaylorPoly_add_norm_pow`,
  `Optimization.HasLipschitzIteratedDeriv.convexOn_regularizedTaylorModel`.
- `Optimization.contDiff_norm_sub_pow`,
  `Optimization.hasLipschitzIteratedDeriv_norm_sub_pow`,
  `Optimization.hasLipschitzIteratedFDeriv_norm_sub_pow`.
- `Optimization.exists_norm_pow_lipschitz_witness`,
  `Optimization.not_hasLipschitzIteratedDeriv_cube_five`.
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Second-Order Taylor Remainder Bound -/

section SecondOrderTaylorRem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → ℝ` is `C^p` (`p ≥ 1`) with `L_p`-Lipschitz `p`-th iterated Fréchet derivative, then
for every `u : E`, `y ↦ Dg(y) u` has `(L_p * ‖u‖)`-Lipschitz `(p - 1)`-th iterated Fréchet
derivative. -/
theorem HasLipschitzIteratedFDeriv.hasLipschitzIteratedFDeriv_fderiv {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedFDeriv g p L_p)
    (u : E) :
    HasLipschitzIteratedFDeriv (fun y ↦ fderiv ℝ g y u) (p - 1) (L_p * ‖u‖) := by
  refine ⟨mul_nonneg hg.nonneg (norm_nonneg u), fun x y ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hq_sub : q + 1 - 1 = q := Nat.add_sub_cancel q 1
  rw [hq_sub, hcd.iteratedFDeriv_fderiv_apply (by simp) u x,
    hcd.iteratedFDeriv_fderiv_apply (by simp) u y]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg hg.nonneg (norm_nonneg u)) (norm_nonneg _)) fun m ↦ ?_
  let m' : Fin (q + 1) → E := Fin.cons u m
  have heq : (fderiv ℝ (iteratedFDeriv ℝ q g) x u - fderiv ℝ (iteratedFDeriv ℝ q g) y u) m =
      (iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y) m' := by
    simp only [sub_apply, m', iteratedFDeriv_succ_apply_left]; rfl
  rw [heq]
  calc ‖(iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y) m'‖
      ≤ ‖iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y‖ *
          ∏ i : Fin (q + 1), ‖m' i‖ :=
        (iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y).le_opNorm m'
    _ ≤ (L_p * ‖x - y‖) * (‖u‖ * ∏ i : Fin q, ‖m i‖) := by
        refine mul_le_mul (hg.norm_sub_le x y) ?_
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg hg.nonneg (norm_nonneg _))
        rw [Fin.prod_univ_succ]; simp [m']
    _ = L_p * ‖u‖ * ‖x - y‖ * ∏ i : Fin q, ‖m i‖ := by ring

private lemma contDiff_highOrderTaylorPoly (g : E → ℝ) (p : ℕ) (z : E) :
    ContDiff ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) := by
  have hpoly_eq : (fun w ↦ highOrderTaylorPoly g p z w) =
      fun w ↦ ∑ i ∈ Finset.range (p + 1),
        (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv g i z (w - z) :=
    funext fun w ↦ highOrderTaylorPoly_eq_sum_range g p z w
  rw [hpoly_eq]
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
  change ContDiff ℝ 2 fun w ↦ (iteratedFDeriv ℝ i g z) (fun _ : Fin i ↦ w - z)
  exact ((iteratedFDeriv ℝ i g z).contDiff).comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const)

/-- **Second-order Taylor remainder bound (in operator norm)**: for `p ≥ 2` and `C^p` `g : E → ℝ`
with `L_p`-Lipschitz `p`-th iterated Fréchet derivative,
`‖D²g(y) - D²(Φ_g^p(·; z))(y)‖ ≤ (L_p / (p - 1)!) * ‖y - z‖ ^ (p - 1)`. -/
theorem HasLipschitzIteratedFDeriv.norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le {g : E → ℝ}
    {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedFDeriv g p L_p) (z y : E) :
    ‖iteratedFDeriv ℝ 2 g y -
        iteratedFDeriv ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) := by
  have hp1 : 1 ≤ p := by omega
  have hPoly_cd : ContDiff ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) :=
    contDiff_highOrderTaylorPoly g p z
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (div_nonneg hg.nonneg (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) _))
    fun m ↦ ?_
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm, sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hcd1 : ContDiff ℝ (p - 1) (fun w ↦ fderiv ℝ g w (m 0)) := by
    have hp_eq : ((p - 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (p : WithTop ℕ∞) := by
      exact_mod_cast (by omega : p - 1 + 1 ≤ p)
    exact (hcd.fderiv_right hp_eq).clm_apply contDiff_const
  have hlip1 := hg.hasLipschitzIteratedFDeriv_fderiv hp1 hcd (m 0)
  have hrem := hlip1.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le (by omega : 1 ≤ p - 1)
    hcd1 z y
  have hfg : fderiv ℝ (fderiv ℝ g) y (m 0) (m 1) =
      fderiv ℝ (fun w ↦ fderiv ℝ g w (m 0)) y (m 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
      ((hcd.fderiv_right (by exact_mod_cast (by omega : (1 : ℕ) + 1 ≤ p))).differentiable
        one_ne_zero) y
    have hclm : HasFDerivAt (fun w ↦ fderiv ℝ g w (m 0))
        ((fderiv ℝ (fderiv ℝ g) y).flip (m 0)) y := by
      convert hd.hasFDerivAt.clm_apply (hasFDerivAt_const (m 0) y) using 1
      simp
    rw [hclm.fderiv, ContinuousLinearMap.flip_apply]
    exact (hcd.contDiffAt.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast hp) (m 1) (m 0)).symm
  have hfpoly : fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y (m 0) (m 1) =
      fderiv ℝ (fun w ↦ highOrderTaylorPoly (fun t ↦ fderiv ℝ g t (m 0)) (p - 1) z w) y
        (m 1) := by
    have heq_fn : (fun w ↦ fderiv ℝ (fun t ↦ highOrderTaylorPoly g p z t) w (m 0)) =
        fun w ↦ highOrderTaylorPoly (fun t ↦ fderiv ℝ g t (m 0)) (p - 1) z w :=
      funext fun w ↦ fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv hp1 hcd w (m 0)
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y :=
      ((hPoly_cd.fderiv_right (by norm_num)).differentiable one_ne_zero) y
    have hclm : HasFDerivAt (fun w ↦ fderiv ℝ (fun t ↦ highOrderTaylorPoly g p z t) w (m 0))
        ((fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y).flip (m 0)) y := by
      convert hd.hasFDerivAt.clm_apply (hasFDerivAt_const (m 0) y) using 1
      simp
    rw [← heq_fn, hclm.fderiv, ContinuousLinearMap.flip_apply]
    exact (hPoly_cd.contDiffAt.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]) (m 1) (m 0)).symm
  rw [hfg, hfpoly, ← sub_apply]
  calc ‖(fderiv ℝ (fun w ↦ fderiv ℝ g w (m 0)) y -
          fderiv ℝ (fun w ↦ highOrderTaylorPoly (fun t ↦ fderiv ℝ g t (m 0)) (p - 1) z w) y)
          (m 1)‖
      ≤ ‖fderiv ℝ (fun w ↦ fderiv ℝ g w (m 0)) y -
          fderiv ℝ (fun w ↦ highOrderTaylorPoly (fun t ↦ fderiv ℝ g t (m 0)) (p - 1) z w) y‖ *
          ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((L_p * ‖m 0‖ / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1)) * ‖m 1‖ :=
        mul_le_mul_of_nonneg_right hrem (norm_nonneg _)
    _ = (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) * ∏ i : Fin 2, ‖m i‖ := by
        rw [Fin.prod_univ_two]; ring

end SecondOrderTaylorRem

section SecondOrderTaylorRemInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order Taylor remainder bound directly from directional `HasLipschitzIteratedDeriv` on
any real inner product space (via Banach's theorem). -/
theorem HasLipschitzIteratedDeriv.norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le {g : E → ℝ}
    {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedDeriv g p L_p) (z y : E) :
    ‖iteratedFDeriv ℝ 2 g y -
        iteratedFDeriv ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) :=
  (hg.hasLipschitzIteratedFDeriv hcd).norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le hp hcd z y

end SecondOrderTaylorRemInner

/-! ### Section 2: Nesterov's Convexity of Regularized Taylor Surrogates -/

section RegularizedTaylorConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_of_iteratedFDeriv_two_nonneg {φ : E → ℝ} (hcd : ContDiff ℝ 2 φ)
    (hnonneg : ∀ y h : E, 0 ≤ iteratedFDeriv ℝ 2 φ y ![h, h]) : ConvexOn ℝ Set.univ φ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let ψ : ℝ → ℝ := φ ∘ γ
  have hγ_cd : ContDiff ℝ 2 γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hψ_cd : ContDiff ℝ 2 ψ := hcd.comp hγ_cd
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x + s • y)
        (((-1 : ℝ) • x) + (1 : ℝ) • y) t :=
      (((hasDerivAt_id t).const_sub 1).smul_const x).add ((hasDerivAt_id t).smul_const y)
    convert h1 using 1
    rw [neg_one_smul, one_smul]; abel
  have hψ_d1 : ∀ t : ℝ, HasDerivAt ψ (fderiv ℝ φ (γ t) (y - x)) t := fun t ↦
    ((hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (hγ_deriv t)
  have hψ_d2 : ∀ t : ℝ, HasDerivAt (fun s ↦ fderiv ℝ φ (γ s) (y - x))
      (iteratedFDeriv ℝ 2 φ (γ t) ![y - x, y - x]) t := fun t ↦ by
    have hfd : DifferentiableAt ℝ (fderiv ℝ φ) (γ t) :=
      ((hcd.fderiv_right (by norm_num)).differentiable one_ne_zero) (γ t)
    have hd : HasFDerivAt (fun z : E ↦ fderiv ℝ φ z (y - x))
        ((fderiv ℝ (fderiv ℝ φ) (γ t)).flip (y - x)) (γ t) := by
      convert hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (y - x) (γ t)) using 1
      simp
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ φ (γ s) (y - x))
        (((fderiv ℝ (fderiv ℝ φ) (γ t)).flip (y - x)) (y - x)) t :=
      hd.comp_hasDerivAt t (hγ_deriv t)
    rw [iteratedFDeriv_two_apply]
    exact hcomp
  have hconv_ψ : ConvexOn ℝ Set.univ ψ :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ hψ_cd.continuous.continuousOn
      (fun t _ ↦ (hψ_d1 t).hasDerivWithinAt) (fun t _ ↦ (hψ_d2 t).hasDerivWithinAt)
      (fun t _ ↦ hnonneg (γ t) (y - x))
  have hval := hconv_ψ.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have h0 : φ (γ 0) = φ x := by simp [γ]
  have h1 : φ (γ 1) = φ y := by simp [γ]
  have hcomb : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    simp only [γ, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [show 1 - b = a by linarith]
  dsimp only [ψ, Function.comp_def] at hval
  rw [hcomb, h0, h1] at hval
  exact hval

private lemma zero_le_iteratedFDeriv_two_of_convexOn {g : E → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    (hcd : ContDiff ℝ 2 g) (y h : E) : 0 ≤ iteratedFDeriv ℝ 2 g y ![h, h] := by
  let ψ : ℝ → ℝ := fun t ↦ g (y + t • h)
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ y + s • h) h t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const h).const_add y
  have hψ_d1 : ∀ t : ℝ, HasDerivAt ψ (fderiv ℝ g (y + t • h) h) t := fun t ↦
    ((hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hpath t)
  have hψ_d2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (y + t • h) h)
      (iteratedFDeriv ℝ 2 g y ![h, h]) 0 := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ g) y :=
      ((hcd.fderiv_right (by norm_num)).differentiable one_ne_zero) y
    have hd : HasFDerivAt (fun z : E ↦ fderiv ℝ g z h) ((fderiv ℝ (fderiv ℝ g) y).flip h)
        (y + (0 : ℝ) • h) := by
      rw [zero_smul, add_zero]
      convert hfd.hasFDerivAt.clm_apply (hasFDerivAt_const h y) using 1
      simp
    have hcomp : HasDerivAt (fun t ↦ fderiv ℝ g (y + t • h) h)
        (((fderiv ℝ (fderiv ℝ g) y).flip h) h) (0 : ℝ) := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt (0 : ℝ) (hpath (0 : ℝ))
    rw [iteratedFDeriv_two_apply]
    exact hcomp
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : y + (a * t₁ + b * t₂) • h = a • (y + t₁ • h) + b • (y + t₂ • h) := by
      calc y + (a * t₁ + b * t₂) • h
          = (a + b) • y + ((a * t₁) • h + (b * t₂) • h) := by rw [hab, one_smul, add_smul]
        _ = (a • y + a • (t₁ • h)) + (b • y + b • (t₂ • h)) := by
            rw [add_smul, smul_smul, smul_smul]; abel
        _ = a • (y + t₁ • h) + b • (y + t₂ • h) := by rw [smul_add, smul_add]
    simpa [ψ, hpt, smul_eq_mul] using
      hconv.2 (Set.mem_univ (y + t₁ • h)) (Set.mem_univ (y + t₂ • h)) ha hb hab
  have hmono := hψ_conv.monotoneOn_derivWithin
    (fun t _ ↦ (hψ_d1 t).differentiableAt.differentiableWithinAt)
  have hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ (fderiv ℝ g (y + t • h) h - fderiv ℝ g y h) / t :=
    fun t ht ↦ by
      have hm := hmono (Set.mem_univ 0) (Set.mem_univ t) ht.le
      simp only [derivWithin_univ] at hm
      rw [(hψ_d1 0).deriv, (hψ_d1 t).deriv, zero_smul, add_zero] at hm
      exact div_nonneg (sub_nonneg.mpr hm) ht.le
  have htend : Tendsto (fun t : ℝ ↦ (fderiv ℝ g (y + t • h) h - fderiv ℝ g y h) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (iteratedFDeriv ℝ 2 g y ![h, h])) := by
    have hslope := hψ_d2.tendsto_slope_zero_right
    refine hslope.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hnonneg))

private lemma iteratedFDeriv_two_norm_sub_pow_ge {p : ℕ} (hp : 2 ≤ p) (z y h : E) :
    ((p : ℝ) + 1) * ‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2 ≤
      iteratedFDeriv ℝ 2 (fun w : E ↦ ‖w - z‖ ^ (p + 1)) y ![h, h] := by
  have heq_fn : (fun w : E ↦ ‖w - z‖ ^ (p + 1)) =
      fun w : E ↦ ‖w - z‖ ^ ((p + 1 : ℕ) : ℝ) := by
    ext w; exact (Real.rpow_natCast _ _).symm
  rw [heq_fn]
  by_cases hyz : y = z
  · subst hyz
    have hpow_pos : 0 < p - 1 := by omega
    rw [sub_self, norm_zero, zero_pow hpow_pos.ne', mul_zero, zero_mul]
    have hcd : ContDiff ℝ 2 (fun w : E ↦ ‖w - y‖ ^ ((p + 1 : ℕ) : ℝ)) :=
      (TauCeti.contDiff_norm_rpow_of_lt (by exact_mod_cast (by omega : 2 < p + 1))).comp
        (contDiff_id.sub contDiff_const)
    have hconv : ConvexOn ℝ Set.univ (fun w : E ↦ ‖w - y‖ ^ ((p + 1 : ℕ) : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p + 1)
      refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
      have htri : ‖(s • a + t • b) - y‖ ≤ s * ‖a - y‖ + t * ‖b - y‖ := by
        rw [show (s • a + t • b) - y = s • (a - y) + t • (b - y) by
          conv_lhs => rw [show y = (s + t) • y by rw [hst, one_smul]]
          rw [add_smul, smul_sub, smul_sub]; abel]
        exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
      have hr := (convexOn_rpow hp1).2 (Set.mem_Ici.mpr (norm_nonneg (a - y)))
        (Set.mem_Ici.mpr (norm_nonneg (b - y))) hs ht hst
      simp only [smul_eq_mul] at hr ⊢
      exact (Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)).trans hr
    exact zero_le_iteratedFDeriv_two_of_convexOn hconv hcd y h
  · have hne : y - z ≠ 0 := sub_ne_zero.mpr hyz
    have hshift : iteratedFDeriv ℝ 2 (fun w : E ↦ ‖w - z‖ ^ ((p + 1 : ℕ) : ℝ)) y ![h, h] =
        iteratedFDeriv ℝ 2 (fun w : E ↦ ‖w‖ ^ ((p + 1 : ℕ) : ℝ)) (y - z) ![h, h] := by
      rw [iteratedFDeriv_comp_sub (f := fun w : E ↦ ‖w‖ ^ ((p + 1 : ℕ) : ℝ)) 2 z y]
    rw [hshift, TauCeti.iteratedFDeriv_two_norm_rpow_apply _ hne h h]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    have hsub_eq : 2 + q - 1 = q + 1 := by omega
    have hcast1 : ((2 + q + 1 : ℕ) : ℝ) - 2 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
    have h1 : 0 ≤ ((2 + q + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
    have hterm1 : 0 ≤ ((2 + q + 1 : ℕ) : ℝ) * (((2 + q + 1 : ℕ) : ℝ) - 2) *
        ‖y - z‖ ^ (((2 + q + 1 : ℕ) : ℝ) - 4) * ⟪y - z, h⟫ * ⟪y - z, h⟫ := by
      have h2 : 0 ≤ ‖y - z‖ ^ (((2 + q + 1 : ℕ) : ℝ) - 4) := Real.rpow_nonneg (norm_nonneg _) _
      have hsq : 0 ≤ ⟪y - z, h⟫ * ⟪y - z, h⟫ := mul_self_nonneg _
      have ha : 0 ≤ ((2 + q + 1 : ℕ) : ℝ) * (((2 + q + 1 : ℕ) : ℝ) - 2) :=
        mul_nonneg (Nat.cast_nonneg _) h1
      have hb : 0 ≤ ((2 + q + 1 : ℕ) : ℝ) * (((2 + q + 1 : ℕ) : ℝ) - 2) *
          ‖y - z‖ ^ (((2 + q + 1 : ℕ) : ℝ) - 4) := mul_nonneg ha h2
      nlinarith
    rw [hcast1, Real.rpow_natCast, hsub_eq, real_inner_self_eq_norm_sq]
    push_cast at hterm1 ⊢
    linarith

/-- **Nesterov's theorem on convexity of regularized Taylor models**: on any real inner product
space `E`, if `p ≥ 1`, `g : E → ℝ` is `C^p`, convex on `Set.univ`, has `L_p`-Lipschitz `p`-th
directional derivative, and `(p : ℝ) * L_p ≤ M_p`, then for any anchor `z : E`, the regularized
Taylor model `y ↦ Φ_g^p(y; z) + (M_p / (p + 1)!) * ‖y - z‖ ^ (p + 1)` is convex on `Set.univ`. -/
theorem HasLipschitzIteratedDeriv.convexOn_highOrderTaylorPoly_add_norm_pow {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p M_p : ℝ} (hcd : ContDiff ℝ p g) (hconv : ConvexOn ℝ Set.univ g)
    (hg : HasLipschitzIteratedDeriv g p L_p) (hLM : (p : ℝ) * L_p ≤ M_p) (z : E) :
    ConvexOn ℝ Set.univ
      (fun y ↦ highOrderTaylorPoly g p z y +
        (M_p / ((p + 1).factorial : ℝ)) * ‖y - z‖ ^ (p + 1)) := by
  have hMp_nonneg : 0 ≤ M_p :=
    (mul_nonneg (Nat.cast_nonneg p) hg.nonneg).trans hLM
  rcases eq_or_lt_of_le hp with rfl | hgt
  · have hquad : ConvexOn ℝ Set.univ (fun y : E ↦ (M_p / 2) * ‖y - z‖ ^ 2) := by
      refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
      have htri : ‖(s • a + t • b) - z‖ ≤ s * ‖a - z‖ + t * ‖b - z‖ := by
        rw [show (s • a + t • b) - z = s • (a - z) + t • (b - z) by
          conv_lhs => rw [show z = (s + t) • z by rw [hst, one_smul]]
          rw [add_smul, smul_sub, smul_sub]; abel]
        exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
      have hsq : ‖(s • a + t • b) - z‖ ^ 2 ≤ s * ‖a - z‖ ^ 2 + t * ‖b - z‖ ^ 2 := by
        have : s * ‖a - z‖ ^ 2 + t * ‖b - z‖ ^ 2 =
            (s + t) * (s * ‖a - z‖ ^ 2 + t * ‖b - z‖ ^ 2) := by rw [hst, one_mul]
        nlinarith [norm_nonneg ((s • a + t • b) - z),
          mul_nonneg (mul_nonneg hs ht) (sq_nonneg (‖a - z‖ - ‖b - z‖))]
      simp only [smul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hMp_nonneg (by norm_num : (0 : ℝ) ≤ 2))
      linarith
    have haff : ConvexOn ℝ Set.univ (fun y : E ↦ highOrderTaylorPoly g 1 z y) := by
      have heq : (fun y : E ↦ highOrderTaylorPoly g 1 z y) =
          fun y ↦ g z + fderiv ℝ g z (y - z) := by
        ext y
        simp [highOrderTaylorPoly_eq_sum_range, Finset.sum_range_succ, iteratedDirectionalDeriv_one]
      rw [heq]
      refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
      have hsub : (s • a + t • b) - z = s • (a - z) + t • (b - z) := by
        conv_lhs => rw [show z = (s + t) • z by rw [hst, one_smul]]
        rw [add_smul, smul_sub, smul_sub]; abel
      simp only [hsub, map_add, map_smul, smul_eq_mul]
      have hgz : s * g z + t * g z = g z := by
        calc s * g z + t * g z = (s + t) * g z := by ring
          _ = g z := by rw [hst, one_mul]
      linarith
    have hsum := haff.add hquad
    simpa [Pi.add_def, Nat.factorial_succ] using hsum
  · have hp2 : 2 ≤ p := hgt
    have hPoly_cd : ContDiff ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) :=
      contDiff_highOrderTaylorPoly g p z
    have hNorm_cd : ContDiff ℝ 2 (fun w : E ↦ ‖w - z‖ ^ (p + 1)) := by
      have heq : (fun w : E ↦ ‖w - z‖ ^ (p + 1)) =
          fun w : E ↦ ‖w - z‖ ^ ((p + 1 : ℕ) : ℝ) := funext fun w ↦ (Real.rpow_natCast _ _).symm
      rw [heq]
      exact (TauCeti.contDiff_norm_rpow_of_lt (by exact_mod_cast (by omega : 2 < p + 1))).comp
        (contDiff_id.sub contDiff_const)
    have hφ_cd : ContDiff ℝ 2 (fun y ↦ highOrderTaylorPoly g p z y +
        (M_p / ((p + 1).factorial : ℝ)) * ‖y - z‖ ^ (p + 1)) :=
      hPoly_cd.add (contDiff_const.mul hNorm_cd)
    refine convexOn_of_iteratedFDeriv_two_nonneg hφ_cd fun y h ↦ ?_
    have hadd : iteratedFDeriv ℝ 2
        (fun w ↦ highOrderTaylorPoly g p z w +
          (M_p / ((p + 1).factorial : ℝ)) * ‖w - z‖ ^ (p + 1)) y ![h, h] =
        iteratedFDeriv ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) y ![h, h] +
          (M_p / ((p + 1).factorial : ℝ)) *
            iteratedFDeriv ℝ 2 (fun w ↦ ‖w - z‖ ^ (p + 1)) y ![h, h] := by
      rw [fun_iteratedFDeriv_add_apply hPoly_cd.contDiffAt
          (contDiffAt_const.mul hNorm_cd.contDiffAt)]
      simp_rw [← smul_eq_mul (M_p / ((p + 1).factorial : ℝ))]
      rw [add_apply,
        iteratedFDeriv_const_smul_apply' (a := M_p / ((p + 1).factorial : ℝ)) hNorm_cd.contDiffAt]
      simp [smul_eq_mul]
    rw [hadd]
    have hg2 := zero_le_iteratedFDeriv_two_of_convexOn hconv
      (hcd.of_le (by exact_mod_cast hp2)) y h
    have hrem := hg.norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le hp2 hcd z y
    have hrem_apply : iteratedFDeriv ℝ 2 g y ![h, h] -
        iteratedFDeriv ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) y ![h, h] ≤
        (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2 := by
      have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 g y - iteratedFDeriv ℝ 2 (fun w ↦ highOrderTaylorPoly g p z w) y)
        ![h, h]
      rw [sub_apply, Real.norm_eq_abs, Fin.prod_univ_two] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      exact (le_abs_self _).trans (h1.trans <| (mul_le_mul_of_nonneg_right hrem
        (mul_nonneg (norm_nonneg h) (norm_nonneg h))).trans_eq (by ring))
    have hnorm2 := iteratedFDeriv_two_norm_sub_pow_ge hp2 z y h
    have hfac : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * (p : ℝ) * ((p - 1).factorial : ℝ) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [show q + 1 - 1 = q by omega, Nat.factorial_succ (q + 1), Nat.factorial_succ q]
      push_cast; ring
    have hcoeff : (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2 ≤
        (M_p / ((p + 1).factorial : ℝ)) * (((p : ℝ) + 1) * ‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2) := by
      rw [hfac]
      have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) := by positivity
      have hnonneg : 0 ≤ ‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2 := by positivity
      calc (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2
          = ((p : ℝ) * L_p / ((p : ℝ) * ((p - 1).factorial : ℝ))) *
              (‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2) := by
              field_simp [hp_pos.ne', hfac_pos.ne']
        _ ≤ (M_p / ((p : ℝ) * ((p - 1).factorial : ℝ))) * (‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2) := by
              gcongr
        _ = (M_p / (((p : ℝ) + 1) * (p : ℝ) * ((p - 1).factorial : ℝ))) *
              (((p : ℝ) + 1) * ‖y - z‖ ^ (p - 1) * ‖h‖ ^ 2) := by
              field_simp [hp1_pos.ne', hp_pos.ne', hfac_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hnorm2
      (div_nonneg hMp_nonneg (Nat.cast_nonneg ((p + 1).factorial)))
    linarith

/-- Convexity of `regularizedTaylorModel g p M z` whenever `p ≥ 1`, `g` is `C^p` convex with
`L_p`-Lipschitz `p`-th directional derivative, and `L_p ≤ M`. -/
theorem HasLipschitzIteratedDeriv.convexOn_regularizedTaylorModel {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p M : ℝ} (hcd : ContDiff ℝ p g) (hconv : ConvexOn ℝ Set.univ g)
    (hg : HasLipschitzIteratedDeriv g p L_p) (hLM : L_p ≤ M) (z : E) :
    ConvexOn ℝ Set.univ (fun y ↦ regularizedTaylorModel g p M z y) := by
  simpa [regularizedTaylorModel_def] using
    hg.convexOn_highOrderTaylorPoly_add_norm_pow hp hcd hconv
      (mul_le_mul_of_nonneg_left hLM (Nat.cast_nonneg p)) z

end RegularizedTaylorConvex

/-! ### Section 3: High-Order Smoothness of Norm Powers -/

section NormPowLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffAt_norm_pow_of_ne {p : ℕ} {z : E} (hz : z ≠ 0) :
    ContDiffAt ℝ (↑(p + 1) : ℕ∞) (fun w : E ↦ ‖w‖ ^ (p + 1)) z := by
  have heq : (fun w : E ↦ ‖w‖ ^ (p + 1)) = fun w : E ↦ ‖w‖ ^ ((p + 1 : ℕ) : ℝ) :=
    funext fun w ↦ (Real.rpow_natCast _ _).symm
  rw [heq]
  exact (contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)

private lemma iteratedDeriv_comp_line_eq {f : E → ℝ} {n : ℕ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (z u : E) :
    ∀ k ≤ n, ∀ t : ℝ, z + t • u ∈ U →
      iteratedDeriv k (fun s : ℝ ↦ f (z + s • u)) t =
        iteratedFDeriv ℝ k f (z + t • u) (fun _ ↦ u) := by
  intro k
  induction k with
  | zero => intro _ t _; simp
  | succ k ih =>
    intro hk t ht
    have hlt : (k : WithTop ℕ∞) < n := by exact_mod_cast hk
    have hnhds : ∀ᶠ s in 𝓝 t, z + s • u ∈ U :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt).eventually_mem
        (hU.mem_nhds ht)
    have hev : iteratedDeriv k (fun s : ℝ ↦ f (z + s • u)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ iteratedFDeriv ℝ k f (z + s • u) (fun _ ↦ u) :=
      hnhds.mono fun s hs ↦ ih (Nat.le_of_lt hk) s hs
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (z + t • u) :=
      (hf.contDiffAt (hU.mem_nhds ht)).differentiableAt_iteratedFDeriv hlt
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add z
    have hdrv := (hd.hasFDerivAt.continuousMultilinear_apply_const
      (fun _ : Fin k ↦ u)).comp_hasDerivAt t hline
    have hdrv_fn : deriv (fun s : ℝ ↦ iteratedFDeriv ℝ k f (z + s • u) (fun _ ↦ u)) t =
        iteratedFDeriv ℝ (k + 1) f (z + t • u) (fun _ ↦ u) := by
      change deriv ((fun y ↦ (iteratedFDeriv ℝ k f y) fun _ ↦ u) ∘ fun s ↦ z + s • u) t = _
      rw [hdrv.deriv, ContinuousLinearMap.flipMultilinear_apply_apply,
        iteratedFDeriv_succ_apply_left]
      rfl
    rw [iteratedDeriv_succ, hev.deriv_eq, hdrv_fn]

private noncomputable def polyD (α : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C (2 * α) * Polynomial.X
  | n + 2 => Polynomial.C (2 * α) * Polynomial.X * polyD (α - 1) (n + 1) +
      Polynomial.C (2 * α * ((n : ℝ) + 1)) * polyD (α - 1) n

private lemma polyD_derivative (α : ℝ) (n : ℕ) :
    (polyD α (n + 1)).derivative =
      Polynomial.C (2 * α * ((n : ℝ) + 1)) * polyD (α - 1) n := by
  induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    cases n with
    | zero => simp [polyD]
    | succ k =>
      simp only [polyD, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add, mul_one]
      have ih1 := ih k (Nat.lt_succ_self k) (α - 1)
      rcases k with _ | m
      · simp [polyD]; ring
      · have ih0 := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1))) (α - 1)
        rw [ih1, ih0]
        rw [show polyD (α - 1) (m + 1 + 1) =
            Polynomial.C (2 * (α - 1)) * Polynomial.X * polyD (α - 1 - 1) (m + 1) +
              Polynomial.C (2 * (α - 1) * ((m : ℝ) + 1)) * polyD (α - 1 - 1) m from rfl]
        push_cast
        simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one]
        ring

private lemma hasDerivAt_quad_rpow (c α : ℝ) {t : ℝ} (ht : 0 < 1 + 2 * c * t + t ^ 2) :
    HasDerivAt (fun s : ℝ ↦ (1 + 2 * c * s + s ^ 2) ^ α)
      ((2 * α * (c + t)) * (1 + 2 * c * t + t ^ 2) ^ (α - 1)) t := by
  have hq : HasDerivAt (fun s : ℝ ↦ 1 + 2 * c * s + s ^ 2) (2 * c + 2 * t) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * c))).fun_add
      (hasDerivAt_pow 2 t)
    exact h1.congr_deriv (by simp)
  convert (hq.rpow_const (Or.inl ht.ne')) using 1; ring

private lemma contDiffAt_quad_rpow (c α : ℝ) {t : ℝ} (ht : 0 < 1 + 2 * c * t + t ^ 2) :
    ContDiffAt ℝ ⊤ (fun s : ℝ ↦ (1 + 2 * c * s + s ^ 2) ^ α) t := by
  have hq : ContDiff ℝ ⊤ (fun s : ℝ ↦ 1 + 2 * c * s + s ^ 2) := by fun_prop
  exact (Real.contDiffAt_rpow_const_of_ne ht.ne').comp t hq.contDiffAt

private lemma iteratedDeriv_quad_rpow_zero (n : ℕ) :
    ∀ α c : ℝ, iteratedDeriv n (fun t : ℝ ↦ (1 + 2 * c * t + t ^ 2) ^ α) 0 =
      (polyD α n).eval c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α c
    rcases n with _ | _ | k
    · simp [polyD]
    · simp [polyD, (hasDerivAt_quad_rpow c α (t := 0) (by norm_num)).deriv]
    · have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + 2 * c * t + t ^ 2 := by
        have hcont : ContinuousAt (fun t : ℝ ↦ 1 + 2 * c * t + t ^ 2) 0 := by fun_prop
        exact hcont.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 2 * c * 0 + 0 ^ 2))
      have hev : deriv (fun t : ℝ ↦ (1 + 2 * c * t + t ^ 2) ^ α) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ ↦ (2 * α * c) * (1 + 2 * c * t + t ^ 2) ^ (α - 1) +
            (2 * α) * (t * (1 + 2 * c * t + t ^ 2) ^ (α - 1)) :=
        hnhds.mono fun t ht ↦ by
          rw [(hasDerivAt_quad_rpow c α ht).deriv]; ring
      have hcdG : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ (1 + 2 * c * t + t ^ 2) ^ (α - 1)) 0 :=
        (contDiffAt_quad_rpow c (α - 1) (by norm_num)).of_le le_top
      have hcdmul : ContDiffAt ℝ (k + 1)
          (fun t : ℝ ↦ t * (1 + 2 * c * t + t ^ 2) ^ (α - 1)) 0 :=
        contDiffAt_id.mul hcdG
      have hmul : iteratedDeriv (k + 1)
          (fun t : ℝ ↦ t * (1 + 2 * c * t + t ^ 2) ^ (α - 1)) 0 =
          ((k + 1 : ℕ) : ℝ) *
            iteratedDeriv k (fun t : ℝ ↦ (1 + 2 * c * t + t ^ 2) ^ (α - 1)) 0 := by
        rw [iteratedDeriv_fun_mul (f := fun t : ℝ ↦ t) contDiffAt_id hcdG]
        simp_rw [iteratedDeriv_fun_id_zero]
        have h1mem : 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single_of_mem 1 h1mem]
        · simp [Nat.choose_one_right]
        · intro i _ hi
          simp [hi]
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq (k + 1),
        iteratedDeriv_fun_add (contDiffAt_const.mul hcdG) (contDiffAt_const.mul hcdmul),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hmul,
        ih (k + 1) (Nat.lt_succ_self _) (α - 1) c, ih k (by omega) (α - 1) c]
      simp [polyD]; ring

private lemma polyD_eval_at_one_eq_factorial (m : ℕ) :
    (polyD ((m : ℝ) + 1 / 2) (2 * m + 1)).eval 1 = ((2 * m + 1).factorial : ℝ) := by
  rw [← iteratedDeriv_quad_rpow_zero (2 * m + 1) ((m : ℝ) + 1 / 2) 1]
  have hball : (fun t : ℝ ↦ (1 + 2 * (1 : ℝ) * t + t ^ 2) ^ ((m : ℝ) + 1 / 2)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (1 + t) ^ (2 * m + 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at ht
    have ht1 : 0 < 1 + t := by linarith
    rw [show 1 + 2 * (1 : ℝ) * t + t ^ 2 = (1 + t) ^ 2 by ring, ← Real.rpow_natCast (1 + t) 2,
      ← Real.rpow_mul ht1.le, ← Real.rpow_natCast (1 + t) (2 * m + 1)]
    congr 1; push_cast; ring
  have hpoly : (fun t : ℝ ↦ (1 + t) ^ (2 * m + 1)) =
      fun t : ℝ ↦ ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (2 * m + 1)).eval t := by
    ext t; simp [add_comm]
  rw [hball.iteratedDeriv_eq (2 * m + 1), hpoly]
  have hev : ∀ (P : Polynomial ℝ) (n : ℕ) (t : ℝ),
      iteratedDeriv n (fun s ↦ P.eval s) t = (Polynomial.derivative^[n] P).eval t := by
    intro P n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      simp_rw [iteratedDeriv_succ, funext ih, Polynomial.deriv, Function.iterate_succ_apply']
  rw [hev, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add]
  have hcoeff : ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (2 * m + 1)).coeff (2 * m + 1) = 1 := by
    have hm : ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (2 * m + 1)).Monic :=
      (Polynomial.monic_X_add_C 1).pow (2 * m + 1)
    have hdeg : ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (2 * m + 1)).natDegree = 2 * m + 1 := by
      rw [(Polynomial.monic_X_add_C (1 : ℝ)).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    nth_rw 2 [← hdeg]
    exact hm.leadingCoeff
  rw [hcoeff, nsmul_eq_mul, mul_one, Nat.descFactorial_self]

private lemma polyD_eval_at_neg_one_eq_neg_factorial (m : ℕ) :
    (polyD ((m : ℝ) + 1 / 2) (2 * m + 1)).eval (-1) = -((2 * m + 1).factorial : ℝ) := by
  rw [← iteratedDeriv_quad_rpow_zero (2 * m + 1) ((m : ℝ) + 1 / 2) (-1)]
  have hball : (fun t : ℝ ↦ (1 + 2 * (-1 : ℝ) * t + t ^ 2) ^ ((m : ℝ) + 1 / 2)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (1 - t) ^ (2 * m + 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at ht
    have ht1 : 0 < 1 - t := by linarith
    rw [show 1 + 2 * (-1 : ℝ) * t + t ^ 2 = (1 - t) ^ 2 by ring, ← Real.rpow_natCast (1 - t) 2,
      ← Real.rpow_mul ht1.le, ← Real.rpow_natCast (1 - t) (2 * m + 1)]
    congr 1; push_cast; ring
  rw [hball.iteratedDeriv_eq (2 * m + 1),
    congrFun (iteratedDeriv_comp_const_sub (2 * m + 1) (fun s : ℝ ↦ s ^ (2 * m + 1)) 1) 0,
    iteratedDeriv_pow, sub_zero, one_pow, mul_one, Nat.descFactorial_self]
  simp [pow_add, pow_mul]

private lemma ode_radial_iteratedDeriv (m : ℕ) {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k)
    (u : ℝ) :
    let y : ℝ → ℝ := fun t ↦ (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2)
    (u ^ 2 + a ^ 2) * iteratedDeriv (k + 1) y u +
        (2 * (k : ℝ) + 1 - 2 * (m : ℝ)) * u * iteratedDeriv k y u +
        (k : ℝ) * ((k : ℝ) - 2 * (m : ℝ)) * iteratedDeriv (k - 1) y u = 0 := by
  intro y
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + a ^ 2 := fun t ↦ by positivity
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞) y := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (Real.contDiffAt_rpow_const_of_ne (hpos t).ne').comp t
      ((contDiff_id.pow 2).add contDiff_const).contDiffAt
  have hquad_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 + a ^ 2) (2 * t) t := fun t ↦
    ((hasDerivAt_pow 2 t).add (hasDerivAt_const t (a ^ 2))).congr_deriv (by simp)
  have hode : (fun t : ℝ ↦ (t ^ 2 + a ^ 2) * deriv y t) =
      fun t : ℝ ↦ (2 * (m : ℝ) - 1) * t * y t := by
    ext t
    have hy1 : HasDerivAt y (((m : ℝ) - 1 / 2) * (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 3 / 2) * (2 * t))
        t := by
      convert (hquad_deriv t).rpow_const (Or.inl (hpos t).ne') using 1; ring_nf
    rw [hy1.deriv]
    have hpow : (t ^ 2 + a ^ 2) * (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 3 / 2) =
        (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2) := by
      nth_rw 1 [← Real.rpow_one (t ^ 2 + a ^ 2)]
      rw [← Real.rpow_add (hpos t)]; congr 1; ring
    calc (t ^ 2 + a ^ 2) * (((m : ℝ) - 1 / 2) * (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 3 / 2) * (2 * t))
        = (2 * (m : ℝ) - 1) * t * ((t ^ 2 + a ^ 2) * (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 3 / 2)) := by
            ring
      _ = (2 * (m : ℝ) - 1) * t * y t := by rw [hpow]
  have heq := congrFun (congrArg (iteratedDeriv k) hode) u
  have hcd_q : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ 2 + a ^ 2) u := by fun_prop
  have hcd_dy : ContDiffAt ℝ k (deriv y) u := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv y) := (contDiff_infty_iff_deriv (𝕜 := ℝ)).mp hy_cd |>.2
    exact (h1.of_le (by exact_mod_cast le_top)).contDiffAt
  have hcd_lin : ContDiffAt ℝ k (fun t : ℝ ↦ (2 * (m : ℝ) - 1) * t) u := by fun_prop
  have hcd_y : ContDiffAt ℝ k y u := (hy_cd.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_fun_mul hcd_q hcd_dy, iteratedDeriv_fun_mul hcd_lin hcd_y] at heq
  have hquad_fn : deriv (fun t : ℝ ↦ t ^ 2 + a ^ 2) = fun t ↦ 2 * t :=
    funext fun t ↦ (hquad_deriv t).deriv
  have hderiv_q : ∀ i, iteratedDeriv i (fun t : ℝ ↦ t ^ 2 + a ^ 2) u =
      if i = 0 then u ^ 2 + a ^ 2 else if i = 1 then 2 * u else if i = 2 then 2 else 0 := by
    intro i
    rcases i with _ | _ | _ | j
    · simp
    · simp [(hquad_deriv u).deriv]
    · rw [iteratedDeriv_succ', hquad_fn]; simp [iteratedDeriv_one]
    · rw [iteratedDeriv_succ', hquad_fn, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
      simp
  have hq0 : iteratedDeriv 0 (fun t : ℝ ↦ t ^ 2 + a ^ 2) u = u ^ 2 + a ^ 2 := by rw [hderiv_q]; simp
  have hq1 : iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2 + a ^ 2) u = 2 * u := by rw [hderiv_q]; simp
  have hq2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 + a ^ 2) u = 2 := by rw [hderiv_q]; simp
  have hderiv_lin : ∀ i, iteratedDeriv i (fun t : ℝ ↦ (2 * (m : ℝ) - 1) * t) u =
      if i = 0 then (2 * (m : ℝ) - 1) * u else if i = 1 then 2 * (m : ℝ) - 1 else 0 := by
    intro i
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
    split_ifs <;> simp
  have hl0 : iteratedDeriv 0 (fun t : ℝ ↦ (2 * (m : ℝ) - 1) * t) u =
      (2 * (m : ℝ) - 1) * u := by rw [hderiv_lin]; simp
  have hl1 : iteratedDeriv 1 (fun t : ℝ ↦ (2 * (m : ℝ) - 1) * t) u = 2 * (m : ℝ) - 1 := by
    rw [hderiv_lin]; simp
  have hLHS : ∑ i ∈ Finset.range (k + 1),
      ↑(k.choose i) * iteratedDeriv i (fun t ↦ t ^ 2 + a ^ 2) u *
        iteratedDeriv (k - i) (deriv y) u =
      (u ^ 2 + a ^ 2) * iteratedDeriv (k + 1) y u +
        2 * (k : ℝ) * u * iteratedDeriv k y u +
        (k : ℝ) * ((k : ℝ) - 1) * iteratedDeriv (k - 1) y u := by
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · omega
    · simp [Finset.sum_range_succ, hq0, hq1, ← iteratedDeriv_succ']
    · obtain ⟨j, hj_eq⟩ := Nat.exists_eq_add_of_le hk2
      have hk_eq : k = j + 2 := by omega
      subst hk_eq
      have hc2 : (((j + 2).choose 2 : ℕ) : ℝ) * 2 =
          ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) := by
        rw [Nat.choose_two_right]; push_cast
        have hd : 2 ∣ (j + 2) * (j + 1) := by
          simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (j + 1)).two_dvd
        have hcast : (((j + 2) * (j + 1) / 2 : ℕ) : ℝ) * 2 =
            ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd
        push_cast at hcast ⊢
        linarith
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range j,
          ↑((j + 2).choose (x + 1 + 1 + 1)) *
            iteratedDeriv (x + 1 + 1 + 1) (fun t ↦ t ^ 2 + a ^ 2) u *
            iteratedDeriv (j + 2 - (x + 1 + 1 + 1)) (deriv y) u = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hderiv_q]; simp
      rw [htail, zero_add]
      simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
        one_mul, Nat.sub_zero, show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
        hq0, hq1, hq2, ← iteratedDeriv_succ']
      rw [show (1 + 1 : ℕ) = 2 from rfl, hc2]
      push_cast; ring
  have hRHS : ∑ i ∈ Finset.range (k + 1),
      ↑(k.choose i) * iteratedDeriv i (fun t ↦ (2 * (m : ℝ) - 1) * t) u *
        iteratedDeriv (k - i) y u =
      (2 * (m : ℝ) - 1) * u * iteratedDeriv k y u +
        (k : ℝ) * (2 * (m : ℝ) - 1) * iteratedDeriv (k - 1) y u := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range j,
        ↑((j + 1).choose (x + 1 + 1)) *
          iteratedDeriv (x + 1 + 1) (fun t ↦ (2 * (m : ℝ) - 1) * t) u *
          iteratedDeriv (j + 1 - (x + 1 + 1)) y u = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hderiv_lin]
    rw [htail, zero_add]
    simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      one_mul, Nat.sub_zero, hl0, hl1, show j + 1 - 1 = j by omega]
    push_cast; ring
  rw [hLHS, hRHS] at heq
  linarith

private lemma polyD_even_nonneg (m : ℕ) (hm : 1 ≤ m) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (polyD ((m : ℝ) - 1 / 2) (2 * m)).eval c := by
  have hclosed : IsClosed {x : ℝ | 0 ≤ (polyD ((m : ℝ) - 1 / 2) (2 * m)).eval x} :=
    isClosed_le continuous_const (Polynomial.continuous _)
  suffices hIoo : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ (polyD ((m : ℝ) - 1 / 2) (2 * m)).eval x by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {x : ℝ | 0 ≤ (polyD ((m : ℝ) - 1 / 2) (2 * m)).eval x} := by
      rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      exact closure_minimal hIoo hclosed
    exact hsub hc
  intro x hx
  set a : ℝ := Real.sqrt (1 - x ^ 2)
  have ha_sq : a ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  let y : ℝ → ℝ := fun t ↦ (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2)
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + a ^ 2 := fun t ↦ by positivity
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞) y := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (Real.contDiffAt_rpow_const_of_ne (hpos t).ne').comp t
      ((contDiff_id.pow 2).add contDiff_const).contDiffAt
  have hquad_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 + a ^ 2) (2 * t) t := fun t ↦
    ((hasDerivAt_pow 2 t).add (hasDerivAt_const t (a ^ 2))).congr_deriv (by simp)
  have hshift : (polyD ((m : ℝ) - 1 / 2) (2 * m)).eval x = iteratedDeriv (2 * m) y x := by
    rw [← iteratedDeriv_quad_rpow_zero (2 * m) ((m : ℝ) - 1 / 2) x]
    have hfn : (fun t : ℝ ↦ (1 + 2 * x * t + t ^ 2) ^ ((m : ℝ) - 1 / 2)) =
        fun t : ℝ ↦ y (t + x) := by
      ext t; simp only [y, ha_sq]; congr 1; ring
    have htr := congrFun (iteratedDeriv_comp_add_const (2 * m) y x) 0
    rw [hfn]
    simpa using htr
  have hconst_fn : ∀ u : ℝ,
      (u ^ 2 + a ^ 2) ^ ((m : ℝ) + 1 / 2) * iteratedDeriv (2 * m) y u =
        (a ^ 2) ^ ((m : ℝ) + 1 / 2) * iteratedDeriv (2 * m) y 0 := by
    refine fun u ↦ is_const_of_deriv_eq_zero (f := fun t ↦
        (t ^ 2 + a ^ 2) ^ ((m : ℝ) + 1 / 2) * iteratedDeriv (2 * m) y t) ?_ ?_ u 0 |>.trans
      (by simp)
    · intro t
      have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ (s ^ 2 + a ^ 2) ^ ((m : ℝ) + 1 / 2)) t :=
        ((hquad_deriv t).rpow_const (Or.inl (hpos t).ne')).differentiableAt
      have h2 : DifferentiableAt ℝ (iteratedDeriv (2 * m) y) t :=
        ((hy_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_iteratedDeriv' (2 * m)) t
      exact h1.mul h2
    · intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + a ^ 2) ^ ((m : ℝ) + 1 / 2))
          (((m : ℝ) + 1 / 2) * (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2) * (2 * t)) t := by
        convert (hquad_deriv t).rpow_const (Or.inl (hpos t).ne') using 1; ring_nf
      have h2 : HasDerivAt (iteratedDeriv (2 * m) y) (iteratedDeriv (2 * m + 1) y t) t := by
        have hdiff :=
          ((hy_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_iteratedDeriv' (2 * m)) t
        simpa [iteratedDeriv_succ] using hdiff.hasDerivAt
      rw [(h1.fun_mul h2).deriv]
      have hpow : (t ^ 2 + a ^ 2) ^ ((m : ℝ) + 1 / 2) =
          (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2) * (t ^ 2 + a ^ 2) := by
        rw [show (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2) * (t ^ 2 + a ^ 2) =
          (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2) * (t ^ 2 + a ^ 2) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (hpos t)]
        congr 1; ring
      have hode2m := ode_radial_iteratedDeriv m ha_pos (2 * m) (by omega) t
      have heq0 : (t ^ 2 + a ^ 2) * iteratedDeriv (2 * m + 1) y t +
          (2 * (m : ℝ) + 1) * t * iteratedDeriv (2 * m) y t = 0 := by
        dsimp only [y] at hode2m ⊢; push_cast at hode2m ⊢; linarith
      calc ((m : ℝ) + 1 / 2) * (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2) * (2 * t) *
              iteratedDeriv (2 * m) y t +
            (t ^ 2 + a ^ 2) ^ ((m : ℝ) + 1 / 2) * iteratedDeriv (2 * m + 1) y t
          = (t ^ 2 + a ^ 2) ^ ((m : ℝ) - 1 / 2) *
              ((t ^ 2 + a ^ 2) * iteratedDeriv (2 * m + 1) y t +
                (2 * (m : ℝ) + 1) * t * iteratedDeriv (2 * m) y t) := by
            rw [hpow]; ring
        _ = 0 := by rw [heq0, mul_zero]
  have hzero_nonneg : ∀ j ≤ m, 0 ≤ iteratedDeriv (2 * j) y 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [mul_zero, iteratedDeriv_zero, y, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      exact Real.rpow_nonneg (sq_nonneg a) _
    | succ j ih =>
      intro hj
      have hodej := ode_radial_iteratedDeriv m ha_pos (2 * j + 1) (by omega) 0
      rw [show (2 * j + 1) + 1 = 2 * (j + 1) by omega,
        show 2 * j + 1 - 1 = 2 * j by omega] at hodej
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero]
        at hodej
      have hpos_a2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have hcoeff : 0 ≤ (((2 * j + 1 : ℕ) : ℝ)) * (2 * (m : ℝ) - ((2 * j + 1 : ℕ) : ℝ)) := by
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hle : 2 * j + 1 ≤ 2 * m := by omega
        exact sub_nonneg.mpr (by exact_mod_cast hle)
      have hprod : a ^ 2 * iteratedDeriv (2 * (j + 1)) y 0 =
          (((2 * j + 1 : ℕ) : ℝ)) * (2 * (m : ℝ) - ((2 * j + 1 : ℕ) : ℝ)) *
            iteratedDeriv (2 * j) y 0 := by
        dsimp only [y] at hodej ⊢; push_cast at hodej ⊢; linarith
      have hnonneg : 0 ≤ a ^ 2 * iteratedDeriv (2 * (j + 1)) y 0 := by
        rw [hprod]; exact mul_nonneg hcoeff (ih (by omega))
      exact nonneg_of_mul_nonneg_right hnonneg hpos_a2
  have hspec := hconst_fn x
  rw [show x ^ 2 + a ^ 2 = 1 by rw [ha_sq]; ring, Real.one_rpow, one_mul] at hspec
  rw [hshift, hspec]
  exact mul_nonneg (Real.rpow_nonneg (sq_nonneg a) _) (hzero_nonneg m le_rfl)

private lemma abs_iteratedDeriv_quad_rpow_unit_le (p : ℕ) (hp : 1 ≤ p) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    |iteratedDeriv (p + 1) (fun t : ℝ ↦ (1 + 2 * c * t + t ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) 0| ≤
      ((p + 1).factorial : ℝ) := by
  rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by omega]
    have hexp : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    rw [hexp, iteratedDeriv_quad_rpow_zero]
    let Q : Polynomial ℝ := polyD ((m : ℝ) + 1 / 2) (2 * m + 1)
    have hmono : MonotoneOn (fun x : ℝ ↦ Q.eval x) (Set.Icc (-1 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) 1)
        (Polynomial.continuous Q).continuousOn
        (fun x _ ↦ (Polynomial.differentiableAt Q).differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [Polynomial.deriv]
      change 0 ≤ (polyD ((m : ℝ) + 1 / 2) (2 * m + 1)).derivative.eval x
      rw [polyD_derivative]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      have hcast : ((m : ℝ) + 1 / 2 - 1) = (m : ℝ) - 1 / 2 := by ring
      rw [hcast]
      refine mul_nonneg (by positivity) (polyD_even_nonneg m hm (Set.Ioo_subset_Icc_self hx))
    have hlo : -((2 * m + 1).factorial : ℝ) ≤ Q.eval c := by
      have h := hmono (Set.left_mem_Icc.mpr (by norm_num)) hc hc.1
      dsimp only [Q] at h ⊢
      rwa [polyD_eval_at_neg_one_eq_neg_factorial] at h
    have hhi : Q.eval c ≤ ((2 * m + 1).factorial : ℝ) := by
      have h := hmono hc (Set.right_mem_Icc.mpr (by norm_num)) hc.2
      dsimp only [Q] at h ⊢
      rwa [polyD_eval_at_one_eq_factorial] at h
    exact abs_le.mpr ⟨hlo, hhi⟩
  · have hexp : ((2 * k + 1 + 1 : ℕ) : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]
    simp_rw [Real.rpow_natCast]
    let P : Polynomial ℝ := (Polynomial.X ^ 2 + Polynomial.C (2 * c) * Polynomial.X + 1) ^ (k + 1)
    have hfn : (fun t : ℝ ↦ (1 + 2 * c * t + t ^ 2) ^ (k + 1)) = fun t : ℝ ↦ P.eval t := by
      ext t; simp [P]; ring_nf
    have hev : ∀ (Q : Polynomial ℝ) (n : ℕ) (t : ℝ),
        iteratedDeriv n (fun s ↦ Q.eval s) t = (Polynomial.derivative^[n] Q).eval t := by
      intro Q n
      induction n with
      | zero => intro t; simp
      | succ n ih =>
        intro t; simp_rw [iteratedDeriv_succ, funext ih, Polynomial.deriv,
          Function.iterate_succ_apply']
    rw [hfn, hev, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      zero_add, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    have hm1 : (Polynomial.X ^ 2 + Polynomial.C (2 * c) * Polynomial.X + 1).Monic := by
      have hdeg2 : (Polynomial.C (2 * c) * Polynomial.X + 1).degree <
          (Polynomial.X ^ 2 : Polynomial ℝ).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
        have h1 : (Polynomial.C (2 * c) * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
          (Polynomial.degree_C_mul_X_le _).trans_eq (by simp)
        have h2 : (1 : Polynomial ℝ).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_one_le
        exact max_lt (lt_of_le_of_lt h1 (by decide)) (lt_of_le_of_lt h2 (by decide))
      rw [add_assoc]
      exact (Polynomial.monic_X_pow 2).add_of_left hdeg2
    have hdeg1 : (Polynomial.X ^ 2 + Polynomial.C (2 * c) * Polynomial.X + 1).natDegree = 2 := by
      have hdeg2 : (Polynomial.C (2 * c) * Polynomial.X + 1).natDegree <
          (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have h1 : (Polynomial.C (2 * c) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        have h2 : (1 : Polynomial ℝ).natDegree = 0 := Polynomial.natDegree_one
        exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2,
        Polynomial.natDegree_X_pow]
    have hcoeff : P.coeff (2 * (k + 1)) = 1 := by
      have hdegP : P.natDegree = 2 * (k + 1) := by
        rw [Polynomial.Monic.natDegree_pow hm1, hdeg1, mul_comm]
      rw [← hdegP]
      exact (hm1.pow (k + 1)).leadingCoeff
    rw [hcoeff, nsmul_eq_mul, mul_one, Nat.descFactorial_self, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma norm_iteratedFDeriv_norm_pow_le {p : ℕ} (hp : 1 ≤ p) {z : E} (hz : z ≠ 0) :
    ‖iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z‖ ≤ ((p + 1).factorial : ℝ) := by
  have hcd : ContDiffAt ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z := contDiffAt_norm_pow_of_ne hz
  refine norm_le_of_symmetric_diag_bound _ (fun σ v ↦ iteratedFDeriv_perm_eq hcd σ v)
    (Nat.cast_nonneg _) fun h ↦ ?_
  by_cases hh : h = 0
  · subst hh
    have hzero : iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z (fun _ ↦ 0) = 0 := by
      simpa using (iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z).map_coord_zero 0 rfl
    rw [hzero, abs_zero]
    positivity
  · let u : E := ‖h‖⁻¹ • h
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hh]
    have hscale : iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z (fun _ ↦ h) =
        ‖h‖ ^ (p + 1) * iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z (fun _ ↦ u) := by
      rw [show (fun _ : Fin (p + 1) ↦ h) = fun _ ↦ ‖h‖ • u from funext fun _ ↦ by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh)]]
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z).map_smul_univ
          (fun _ : Fin (p + 1) ↦ ‖h‖) (fun _ : Fin (p + 1) ↦ u)
    rw [hscale, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg h) _)]
    have hU : IsOpen ({0}ᶜ : Set E) := isOpen_ne
    have hcdOn : ContDiffOn ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) ({0}ᶜ) := fun w hw ↦
      (contDiffAt_norm_pow_of_ne hw).contDiffWithinAt
    have hline := iteratedDeriv_comp_line_eq hU hcdOn z u (p + 1) le_rfl 0 (by simpa using hz)
    rw [zero_smul, add_zero] at hline
    set r : ℝ := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hz
    set c : ℝ := ⟪r⁻¹ • z, u⟫
    have hc : c ∈ Set.Icc (-1 : ℝ) 1 := by
      have hcs : |c| ≤ 1 := by
        refine (abs_real_inner_le_norm (r⁻¹ • z) u).trans_eq ?_
        simp [r, norm_smul, inv_mul_cancel₀ hr.ne', hu]
      exact abs_le.mp hcs
    have hc_sq : c ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
      have h2 : 0 ≤ 1 + c := by linarith [hc.1]
      nlinarith [mul_nonneg h1 h2]
    have hball : (fun s : ℝ ↦ (fun w : E ↦ ‖w‖ ^ (p + 1)) (z + s • u)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦
          r ^ (p + 1) * (1 + 2 * c * (r⁻¹ * s) + (r⁻¹ * s) ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s _
      have hsq : ‖z + s • u‖ ^ 2 = r ^ 2 * (1 + 2 * c * (r⁻¹ * s) + (r⁻¹ * s) ^ 2) := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu, Real.norm_eq_abs, mul_one,
          sq_abs]
        have hzc : ⟪z, u⟫ = r * c := by
          simp [c, real_inner_smul_left, mul_inv_cancel_left₀ hr.ne']
        rw [hzc]
        field_simp [hr.ne']
        ring
      have hnonneg : 0 ≤ ‖z + s • u‖ := norm_nonneg _
      have h1 : ‖z + s • u‖ ^ (p + 1) = (‖z + s • u‖ ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_natCast ‖z + s • u‖ 2, ← Real.rpow_mul hnonneg,
          ← Real.rpow_natCast ‖z + s • u‖ (p + 1)]
        congr 1; ring
      rw [h1, hsq, Real.mul_rpow (sq_nonneg r) (by
        have hsq' : (r⁻¹ * s + c) ^ 2 + (1 - c ^ 2) = 1 + 2 * c * (r⁻¹ * s) + (r⁻¹ * s) ^ 2 := by
          ring
        linarith [sq_nonneg (r⁻¹ * s + c)])]
      congr 1
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (p + 1)]
      congr 1; ring
    have hpos_unit : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < 1 + 2 * c * t + t ^ 2 := by
      intro t ht
      have ht_sq : t ^ 2 < 1 := by
        nlinarith [mul_pos (by linarith [ht.2] : 0 < 1 - t) (by linarith [ht.1] : 0 < 1 + t)]
      have hsq' : (t + c) ^ 2 + (1 - c ^ 2) = 1 + 2 * c * t + t ^ 2 := by ring
      by_cases h0 : 1 + 2 * c * t + t ^ 2 = 0
      · exfalso
        have htc : t + c = 0 := by nlinarith [sq_nonneg (t + c)]
        have hc1 : c ^ 2 = 1 := by
          have hsum : (t + c) ^ 2 + (1 - c ^ 2) = 0 := hsq'.trans h0
          rw [htc, zero_pow two_ne_zero, zero_add] at hsum
          linarith
        have htc2 : t ^ 2 = c ^ 2 := by rw [show t = -c by linarith, neg_sq]
        linarith
      · exact lt_of_le_of_ne (by linarith [sq_nonneg (t + c)]) (Ne.symm h0)
    have hcd_q : ContDiffOn ℝ (p + 1)
        (fun t : ℝ ↦ (1 + 2 * c * t + t ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) (Set.Ioo (-1) 1) :=
      fun t ht ↦ ((contDiffAt_quad_rpow c (((p + 1 : ℕ) : ℝ) / 2)
        (hpos_unit t ht)).of_le le_top).contDiffWithinAt
    have hscale_unit : ∀ k ≤ p + 1, ∀ s : ℝ, r⁻¹ * s ∈ Set.Ioo (-1 : ℝ) 1 →
        iteratedDeriv k (fun t : ℝ ↦
            (1 + 2 * c * (r⁻¹ * t) + (r⁻¹ * t) ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) s =
          (r⁻¹) ^ k * iteratedDeriv k (fun t : ℝ ↦
            (1 + 2 * c * t + t ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) (r⁻¹ * s) := by
      intro k
      induction k with
      | zero => intro _ s _; simp
      | succ k ih =>
        intro hk s hs
        have hopen : IsOpen {x : ℝ | r⁻¹ * x ∈ Set.Ioo (-1 : ℝ) 1} :=
          isOpen_Ioo.preimage (continuous_const.mul continuous_id)
        have hev : iteratedDeriv k (fun t : ℝ ↦
              (1 + 2 * c * (r⁻¹ * t) + (r⁻¹ * t) ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) =ᶠ[𝓝 s]
            fun x : ℝ ↦ (r⁻¹) ^ k * iteratedDeriv k (fun t : ℝ ↦
              (1 + 2 * c * t + t ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) (r⁻¹ * x) :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) fun x hx ↦ ih (Nat.le_of_lt hk) x hx
        have hcdAt := hcd_q.contDiffAt (isOpen_Ioo.mem_nhds hs)
        have hdiff : DifferentiableAt ℝ (iteratedDeriv k (fun t : ℝ ↦
            (1 + 2 * c * t + t ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2))) (r⁻¹ * s) := by
          have hd := (hcdAt.differentiableAt_iteratedFDeriv
            (by exact_mod_cast hk)).hasFDerivAt.continuousMultilinear_apply_const
            (fun _ : Fin k ↦ (1 : ℝ)) |>.differentiableAt
          simpa only [← iteratedDeriv_eq_iteratedFDeriv] using hd
        have hcomp : HasDerivAt (fun x : ℝ ↦ (r⁻¹) ^ k * iteratedDeriv k (fun t : ℝ ↦
              (1 + 2 * c * t + t ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) (r⁻¹ * x))
            ((r⁻¹) ^ (k + 1) * iteratedDeriv (k + 1) (fun t : ℝ ↦
              (1 + 2 * c * t + t ^ 2) ^ (((p + 1 : ℕ) : ℝ) / 2)) (r⁻¹ * s)) s := by
          have hl : HasDerivAt (fun x : ℝ ↦ r⁻¹ * x) r⁻¹ s := by
            simpa using (hasDerivAt_id s).const_mul r⁻¹
          exact ((hdiff.hasDerivAt.comp s hl).const_mul ((r⁻¹) ^ k)).congr_deriv <| by
            rw [iteratedDeriv_succ, pow_succ]; ring
        rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv]
    have hunit : |iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) z (fun _ ↦ u)| ≤
        ((p + 1).factorial : ℝ) := by
      rw [← hline, hball.iteratedDeriv_eq (p + 1), iteratedDeriv_const_mul_field]
      rw [hscale_unit (p + 1) le_rfl 0 (by simp)]
      simp only [mul_zero]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
      exact abs_iteratedDeriv_quad_rpow_unit_le p hp hc
    exact (mul_le_mul_of_nonneg_left hunit (pow_nonneg (norm_nonneg h) _)).trans_eq (mul_comm _ _)

/-- For every `p : ℕ` and `x₀ : E` on any real inner product space `E`,
`x ↦ ‖x - x₀‖ ^ (p + 1)` is globally `C^p`. -/
theorem contDiff_norm_sub_pow (p : ℕ) (x₀ : E) :
    ContDiff ℝ p (fun x : E ↦ ‖x - x₀‖ ^ (p + 1)) := by
  have heq : (fun x : E ↦ ‖x - x₀‖ ^ (p + 1)) =
      fun x : E ↦ ‖x - x₀‖ ^ ((p + 1 : ℕ) : ℝ) := funext fun x ↦ (Real.rpow_natCast _ _).symm
  rw [heq]
  exact (TauCeti.contDiff_norm_rpow_of_lt (by exact_mod_cast Nat.lt_succ_self p)).comp
    (contDiff_id.sub contDiff_const)

private lemma iteratedFDeriv_norm_sub_pow_eq (p : ℕ) (x₀ x : E) :
    iteratedFDeriv ℝ p (fun w : E ↦ ‖w - x₀‖ ^ (p + 1)) x =
      iteratedFDeriv ℝ p (fun w : E ↦ ‖w‖ ^ (p + 1)) (x - x₀) := by
  simpa using iteratedFDeriv_comp_sub (f := fun w : E ↦ ‖w‖ ^ (p + 1)) p x₀ x

/-- On any real inner product space `E`, for `p ≥ 1` and `x₀ : E`, the function
`x ↦ ‖x - x₀‖ ^ (p + 1)` has `(p + 1)!`-Lipschitz `p`-th directional derivative. -/
theorem hasLipschitzIteratedDeriv_norm_sub_pow {p : ℕ} (hp : 1 ≤ p) (x₀ : E) :
    HasLipschitzIteratedDeriv (fun x : E ↦ ‖x - x₀‖ ^ (p + 1)) p ((p + 1).factorial : ℝ) := by
  refine ⟨Nat.cast_nonneg _, fun x y h hh ↦ ?_⟩
  rw [iteratedDirectionalDeriv_def, iteratedDirectionalDeriv_def,
    iteratedFDeriv_norm_sub_pow_eq p x₀ x, iteratedFDeriv_norm_sub_pow_eq p x₀ y]
  set x' := x - x₀
  set y' := y - x₀
  rw [show x - y = x' - y' by simp [x', y']]
  by_cases hxy : x' = y'
  · simp [hxy]
  let φ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ p (fun w : E ↦ ‖w‖ ^ (p + 1))
    (y' + t • (x' - y')) (fun _ ↦ h)
  let φ' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1))
    (y' + t • (x' - y')) (Fin.cons (x' - y') (fun _ ↦ h))
  have hcont : Continuous φ := by
    have hc := ((contDiff_norm_sub_pow (E := E) p 0).continuous_iteratedFDeriv').comp
      (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous fun t : ℝ ↦ y' + t • (x' - y'))
    simpa [φ] using hc.eval_const (fun _ : Fin p ↦ h)
  have hderiv_pt : ∀ t : ℝ, y' + t • (x' - y') ≠ 0 → HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y' + s • (x' - y')) (x' - y') t := by
      simpa using ((hasDerivAt_id t).smul_const (x' - y')).const_add y'
    have hcd : ContDiffAt ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) (y' + t • (x' - y')) :=
      contDiffAt_norm_pow_of_ne ht
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ p (fun w : E ↦ ‖w‖ ^ (p + 1)))
        (y' + t • (x' - y')) :=
      hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self p)
    have hclm := (hd.hasFDerivAt.continuousMultilinear_apply_const
      (fun _ : Fin p ↦ h)).comp_hasDerivAt t hline
    exact hclm.congr_deriv <| by
      rw [ContinuousLinearMap.flipMultilinear_apply_apply]
      simp only [φ', iteratedFDeriv_succ_apply_left]
      rfl
  have hbound : ∀ t : ℝ, y' + t • (x' - y') ≠ 0 →
      |φ' t| ≤ ((p + 1).factorial : ℝ) * ‖x' - y'‖ := fun t ht ↦ by
    let L := iteratedFDeriv ℝ (p + 1) (fun w : E ↦ ‖w‖ ^ (p + 1)) (y' + t • (x' - y'))
    let m : Fin (p + 1) → E := Fin.cons (x' - y') (fun _ ↦ h)
    have hle := L.le_opNorm m
    rw [Fin.prod_univ_succ] at hle
    have hprod : (∏ i : Fin p, ‖m i.succ‖) ≤ 1 := by
      simp only [m, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg h) hh
    have hn : ‖L‖ ≤ ((p + 1).factorial : ℝ) := norm_iteratedFDeriv_norm_pow_le hp ht
    rw [Real.norm_eq_abs] at hle
    have hzero : ‖m 0‖ ≤ ‖x' - y'‖ := by simp [m]
    have htail_bound : ‖m 0‖ * ∏ i : Fin p, ‖m i.succ‖ ≤ ‖x' - y'‖ * 1 :=
      mul_le_mul hzero hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
    have htot_bound : ‖L‖ * (‖m 0‖ * ∏ i : Fin p, ‖m i.succ‖) ≤
        ((p + 1).factorial : ℝ) * (‖x' - y'‖ * 1) :=
      mul_le_mul hn htail_bound
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        (Nat.cast_nonneg _)
    exact hle.trans (htot_bound.trans_eq (by ring))
  have hseg_bound : ∀ {a b : ℝ}, a < b →
      (∀ t ∈ Set.Ioo a b, y' + t • (x' - y') ≠ 0) →
      |φ b - φ a| ≤ (((p + 1).factorial : ℝ) * ‖x' - y'‖) * (b - a) := by
    intro a b hab hne
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont.continuousOn
      fun t ht ↦ hderiv_pt t (hne t ht)
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [show φ b - φ a = φ' c * (b - a) by rw [hslope, div_mul_cancel₀ _ hba.ne'],
      abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right (hbound c (hne c hc)) hba.le
  have hphi_10 : |φ 1 - φ 0| ≤ ((p + 1).factorial : ℝ) * ‖x' - y'‖ := by
    by_cases hhit : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, y' + t₀ • (x' - y') = 0
    · obtain ⟨t₀, ht₀, hz₀⟩ := hhit
      have hne_diff : x' - y' ≠ 0 := sub_ne_zero.mpr hxy
      have hne_of_ne : ∀ t : ℝ, t ≠ t₀ → y' + t • (x' - y') ≠ 0 := fun t ht h0 ↦ by
        have hsub : (t - t₀) • (x' - y') = 0 := by
          calc (t - t₀) • (x' - y') = (y' + t • (x' - y')) - (y' + t₀ • (x' - y')) := by
                rw [sub_smul]; abel
            _ = 0 := by rw [h0, hz₀, sub_self]
        rcases smul_eq_zero.mp hsub with hdt | hdx
        · exact ht (sub_eq_zero.mp hdt)
        · exact hne_diff hdx
      have h1 := hseg_bound ht₀.1 fun t ht ↦ hne_of_ne t ht.2.ne
      have h2 := hseg_bound ht₀.2 fun t ht ↦ hne_of_ne t ht.1.ne'
      calc |φ 1 - φ 0| = |(φ 1 - φ t₀) + (φ t₀ - φ 0)| := by ring_nf
        _ ≤ |φ 1 - φ t₀| + |φ t₀ - φ 0| := abs_add_le _ _
        _ ≤ (((p + 1).factorial : ℝ) * ‖x' - y'‖) * (1 - t₀) +
              (((p + 1).factorial : ℝ) * ‖x' - y'‖) * (t₀ - 0) := add_le_add h2 h1
        _ = ((p + 1).factorial : ℝ) * ‖x' - y'‖ := by ring
    · push Not at hhit
      simpa using hseg_bound zero_lt_one hhit
  simpa [φ] using hphi_10

/-- On any real inner product space `E`, for `p ≥ 1` and `x₀ : E`, the function
`x ↦ ‖x - x₀‖ ^ (p + 1)` has `(p + 1)!`-Lipschitz `p`-th iterated Fréchet derivative. -/
theorem hasLipschitzIteratedFDeriv_norm_sub_pow {p : ℕ} (hp : 1 ≤ p) (x₀ : E) :
    HasLipschitzIteratedFDeriv (fun x : E ↦ ‖x - x₀‖ ^ (p + 1)) p ((p + 1).factorial : ℝ) :=
  (hasLipschitzIteratedDeriv_norm_sub_pow hp x₀).hasLipschitzIteratedFDeriv
    (contDiff_norm_sub_pow p x₀)

end NormPowLipschitz

/-! ### Section 4: Positive and Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

omit [Nontrivial E] in
/-- Positive witness on any real inner product space: `x ↦ ‖x‖ ^ 3` is `C^2` with
`6`-Lipschitz second directional derivative. -/
theorem exists_norm_pow_lipschitz_witness :
    ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 3) ∧
      HasLipschitzIteratedDeriv (fun x : E ↦ ‖x‖ ^ 3) 2 6 := by
  refine ⟨by simpa using contDiff_norm_sub_pow (E := E) 2 0, ?_⟩
  simpa [Nat.factorial] using
    hasLipschitzIteratedDeriv_norm_sub_pow (E := E) (p := 2) (by omega) 0

/-- Sharpness witness: on any nontrivial real inner product space, the Lipschitz constant `6` for
the second derivative of `x ↦ ‖x‖ ^ 3` cannot be tightened to `5`. -/
theorem not_hasLipschitzIteratedDeriv_cube_five :
    ¬ HasLipschitzIteratedDeriv (fun x : E ↦ ‖x‖ ^ 3) 2 5 := by
  intro hg
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  have hray : ∀ {t : ℝ}, 0 < t →
      iteratedDirectionalDeriv (fun x : E ↦ ‖x‖ ^ 3) 2 (t • u) u = 6 * t := fun {t} ht ↦ by
    rw [iteratedDirectionalDeriv_def]
    have hU : IsOpen ({0}ᶜ : Set E) := isOpen_ne
    have hcdOn : ContDiffOn ℝ 2 (fun w : E ↦ ‖w‖ ^ 3) ({0}ᶜ) := fun w hw ↦
      ((contDiffAt_norm_pow_of_ne (p := 2) hw).of_le (by norm_num)).contDiffWithinAt
    have hline := iteratedDeriv_comp_line_eq hU hcdOn (0 : E) u 2 le_rfl t (by
      simpa [smul_eq_zero, ht.ne'] using hu_ne)
    rw [zero_add] at hline
    rw [← hline]
    have hev : (fun s : ℝ ↦ ‖(0 : E) + s • u‖ ^ 3) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 3 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [norm_smul, hu_norm, Real.norm_of_nonneg hs.le]
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_pow]
    norm_num
  have h1 := hray (t := 1) zero_lt_one
  have h2 := hray (t := 1 / 10) (by norm_num)
  have hbound := hg.2 ((1 : ℝ) • u) ((1 / 10 : ℝ) • u) u hu_norm.le
  rw [h1, h2] at hbound
  have hdist : ‖(1 : ℝ) • u - (1 / 10 : ℝ) • u‖ = 9 / 10 := by
    rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    norm_num
  rw [hdist] at hbound
  norm_num at hbound

end Witnesses

end Optimization
