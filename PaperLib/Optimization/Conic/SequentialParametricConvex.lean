/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Mul

/-!
# Sequential Parametric Convex Approximation for Product Constraints

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
the foundational AM–GM convex majorization of bilinear products
`x * y ≤ (γ / 2) * x ^ 2 + (1 / (2 * γ)) * y ^ 2` (`γ > 0`) from Beck, Ben-Tal, and
Tetruashvili (2010), together with:

1. **AM–GM product surrogate**: exact completion-of-squares upper bound, equality characterization
   at `γ * x = y`, joint convexity on `Set.univ : Set (ℝ × ℝ)`, and Fréchet derivative matching at
   `γ * x = y`.
2. **Conic fixed-point KKT transfer**: transfer of conic KKT pairs `(xBar, lamBar)` from a
   parametric convex surrogate problem `(f₀, gSurr)` to a target smooth problem `(f₀, gTarget)` on a
   convex set `C` under tight value and derivative agreement.
3. **Sequential parametric convergence**: convergence of a sequence `(x i)` of parametric convex
   program minimizers for `(f₀, g i)` to a global minimizer and KKT pair of the limit convex
   problem `(f₀, gStar)` under Slater regularity and eventual interior feasibility.

## Main definitions

* `Optimization.spcaProdUpper`: convex quadratic product upper bound
  `(γ / 2) * x ^ 2 + (1 / (2 * γ)) * y ^ 2`.

## Main results

* `Optimization.spcaProdUpper_def`, `Optimization.mul_le_spcaProdUpper`,
  `Optimization.spcaProdUpper_eq_mul_iff`, `Optimization.spcaProdUpper_div_eq_mul`: definitional
  formula, AM–GM upper bound, exact tightness characterization, and ratio substitution.
* `Optimization.convexOn_spcaProdUpper`, `Optimization.hasFDerivAt_spcaProdUpper`,
  `Optimization.hasFDerivAt_spcaProdUpper_eq_prod`: joint convexity on `ℝ × ℝ` and Fréchet
  derivative formula and matching at `γ * x = y`.
* `Optimization.spcaConicFixedPoint_kkt_transfer`: conic KKT pair transfer from convex surrogate
  constraints to target smooth constraints.
* `Optimization.spcaSequence_limit_isOptimal_and_kkt`: subsequential global optimality and KKT
  multiplier existence for limits of parametric convex subproblem minimizers under Slater's
  condition.

## References

* A. Beck, A. Ben-Tal, and L. Tetruashvili, *A sequential parametric convex approximation method
  with applications to nonconvex truss topology design problems*, J. Global Optim. **47** (2010),
  no. 1, 29–51, `doi:10.1007/s10898-009-9456-5`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  ISBN 978-0-521-83378-3, `doi:10.1017/cbo9780511804441`.
* A. Ben-Tal and A. Nemirovski, *Lectures on Modern Convex Optimization*, SIAM (2001),
  ISBN 9780898714913, `doi:10.1137/1.9780898718829`.

## Tags

sequential parametric convex approximation, AM-GM majorization, conic optimization, KKT transfer,
Slater condition
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

section ProdSurrogate

/-- Convex quadratic upper approximation `(γ / 2) * x ^ 2 + (1 / (2 * γ)) * y ^ 2` of the
bilinear product `x * y` for parameter `γ > 0`. -/
@[expose] noncomputable def spcaProdUpper (γ x y : ℝ) : ℝ :=
  (γ / 2) * x ^ 2 + (1 / (2 * γ)) * y ^ 2

/-- Definitional formula for `Optimization.spcaProdUpper`. -/
theorem spcaProdUpper_def (γ x y : ℝ) :
    spcaProdUpper γ x y = (γ / 2) * x ^ 2 + (1 / (2 * γ)) * y ^ 2 := rfl

private lemma spcaProdUpper_sub_mul {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    spcaProdUpper γ x y - x * y = (1 / (2 * γ)) * (γ * x - y) ^ 2 := by
  rw [spcaProdUpper_def]
  field_simp
  ring

/-- **AM-GM product upper bound**: for `γ > 0` and any `x, y : ℝ`,
`x * y ≤ spcaProdUpper γ x y`. -/
theorem mul_le_spcaProdUpper {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    x * y ≤ spcaProdUpper γ x y := by
  rw [← sub_nonneg, spcaProdUpper_sub_mul hγ]
  positivity

/-- **Exact tightness characterization**: for `γ > 0`, `spcaProdUpper γ x y = x * y` if and only
if `γ * x = y`. -/
theorem spcaProdUpper_eq_mul_iff {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    spcaProdUpper γ x y = x * y ↔ γ * x = y := by
  rw [← sub_eq_zero, spcaProdUpper_sub_mul hγ]
  simp [hγ.ne', sub_eq_zero]

/-- When `x ≠ 0` and `γ = y / x`, `spcaProdUpper (y / x) x y = x * y`. -/
theorem spcaProdUpper_div_eq_mul {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    spcaProdUpper (y / x) x y = x * y := by
  rw [spcaProdUpper_def]
  by_cases hy : y = 0
  · subst hy
    simp
  · field_simp
    ring

private lemma convexOn_univ_coord_sq {c : ℝ} (hc : 0 ≤ c) (proj : ℝ × ℝ →ₗ[ℝ] ℝ) :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ ↦ c * (proj p) ^ 2) := by
  have h := (((even_two : Even 2).convexOn_pow (𝕜 := ℝ)).comp_linearMap proj).smul hc
  simpa only [Function.comp_def, smul_eq_mul, preimage_univ] using h

/-- Joint convexity of `p ↦ spcaProdUpper γ p.1 p.2` on `Set.univ : Set (ℝ × ℝ)` for `γ ≥ 0`. -/
theorem convexOn_spcaProdUpper {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ ↦ spcaProdUpper γ p.1 p.2) :=
  (convexOn_univ_coord_sq (by positivity) (LinearMap.fst ℝ ℝ ℝ)).add
    (convexOn_univ_coord_sq (by positivity) (LinearMap.snd ℝ ℝ ℝ))

private lemma hasFDerivAt_coord_sq_mul (c : ℝ) (proj : ℝ × ℝ →L[ℝ] ℝ) (p₀ : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ c * (proj p) ^ 2) ((2 * c * proj p₀) • proj) p₀ := by
  have hp := ((proj.hasFDerivAt (x := p₀)).pow 2).const_mul c
  rwa [show c • (2 • proj p₀ ^ (2 - 1)) • proj = (2 * c * proj p₀) • proj by
    rw [smul_smul]; congr 1; simp; ring] at hp

/-- Fréchet derivative of `p ↦ spcaProdUpper γ p.1 p.2` on `ℝ × ℝ`. -/
theorem hasFDerivAt_spcaProdUpper (γ x y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ spcaProdUpper γ p.1 p.2)
      ((γ * x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / γ) * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have h1 := hasFDerivAt_coord_sq_mul (γ / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y)
  have h2 := hasFDerivAt_coord_sq_mul (1 / (2 * γ)) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)
  rw [ContinuousLinearMap.coe_fst', show 2 * (γ / 2) * x = γ * x by ring] at h1
  rw [ContinuousLinearMap.coe_snd', show 2 * (1 / (2 * γ)) * y = (1 / γ) * y by ring] at h2
  exact h1.fun_add h2

/-- **Value and derivative matching for SPCA**: when `γ > 0` and `γ * x = y`, the
convex surrogate `spcaProdUpper γ p.1 p.2` has the exact same Fréchet derivative at `(x, y)` as the
bilinear product `p.1 * p.2`. -/
theorem hasFDerivAt_spcaProdUpper_eq_prod {γ x y : ℝ} (hγ : 0 < γ) (hxy : γ * x = y) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ spcaProdUpper γ p.1 p.2)
      (y • ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have h1 : (1 / γ) * y = x := by
    rw [← hxy]
    field_simp
  have hres := hasFDerivAt_spcaProdUpper γ x y
  rwa [hxy, h1] at hres

end ProdSurrogate

section ConicSPCA

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- **Conic SPCA fixed-point KKT transfer**: if `(xBar, lamBar)` is a conic KKT pair on a convex
set `C` for the parametric convex surrogate problem `(f₀, gSurr)` with `gTarget i ≤ gSurr i` on `C`
(so `gTarget i xBar ≤ 0` and `(xBar, lamBar)` satisfies value and derivative matching at `xBar`
for each `i`), then `(xBar, lamBar)` is a conic KKT pair on `C` for `(f₀, gTarget)`. -/
theorem spcaConicFixedPoint_kkt_transfer
    {C : Set E} {f₀ : E → ℝ} {gTarget gSurr : ι → E → ℝ}
    {f₀' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E}
    {xBar : E} {lamBar : ι → ℝ}
    (hkkt : TauCeti.IsKKTPairOn C f₀ gSurr f₀' g' xBar lamBar)
    (hle : ∀ i, gTarget i xBar ≤ gSurr i xBar)
    (heq : ∀ i, lamBar i ≠ 0 → gTarget i xBar = gSurr i xBar)
    (hderiv : ∀ i, HasFDerivWithinAt (gTarget i) (g' i) C xBar) :
    TauCeti.IsKKTPairOn C f₀ gTarget f₀' g' xBar lamBar := by
  rw [TauCeti.isKKTPairOn_iff] at hkkt ⊢
  rcases hkkt with ⟨hxfeas, hf₀', _, hlam_nn, hcompl, hstat⟩
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hxfeas
  rcases hxfeas with ⟨hxC, hgSurr_le⟩
  refine ⟨TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨hxC, fun i ↦ (hle i).trans (hgSurr_le i)⟩,
    hf₀', hderiv, hlam_nn, fun i ↦ ?_, hstat⟩
  by_cases hlam : lamBar i = 0
  · simp [hlam]
  · rw [heq i hlam, hcompl i]

/-- **Conic SPCA sequential convergence to KKT**: suppose a sequence `x : ℕ → E` minimizes convex
surrogate objectives `(f₀, g i)` over `C` and converges to `xStar ∈ C`, where the surrogates
`g i` converge to convex functions `gStar` along `(x i)` and eventually dominate strict Slater
points negatively on `C`. If `(C, gStar)` satisfies Slater's condition and `(f₀, gStar)` admit
Fréchet derivatives within `C` at `xStar`, then `xStar` is a global minimizer of `f₀` on
`TauCeti.ineqFeasibleSet C gStar` and admits a KKT multiplier `lamStar`. -/
theorem spcaSequence_limit_isOptimal_and_kkt
    {C : Set E} {f₀ : E → ℝ} {g : ℕ → ι → E → ℝ} {gStar : ι → E → ℝ}
    {f₀' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E}
    {x : ℕ → E} {xStar : E}
    (hC : Convex ℝ C) (hf₀_conv : ConvexOn ℝ C f₀) (hf₀_cont : ContinuousOn f₀ C)
    (hgStar_conv : ∀ j, ConvexOn ℝ C (gStar j))
    (hfeas_i : ∀ i, x i ∈ TauCeti.ineqFeasibleSet C (g i))
    (hmin_i : ∀ i, IsMinOn f₀ (TauCeti.ineqFeasibleSet C (g i)) (x i))
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hxStarC : xStar ∈ C)
    (hg_tight : ∀ j, Tendsto (fun i ↦ g i j (x i)) atTop (𝓝 (gStar j xStar)))
    (hg_upper : ∀ y ∈ C, (∀ j, gStar j y < 0) → ∃ N : ℕ, ∀ i ≥ N, ∀ j, g i j y ≤ 0)
    (hsl : TauCeti.HasSlaterCondition C gStar)
    (hf₀' : HasFDerivWithinAt f₀ f₀' C xStar)
    (hg' : ∀ j, HasFDerivWithinAt (gStar j) (g' j) C xStar) :
    xStar ∈ TauCeti.ineqFeasibleSet C gStar ∧
      IsMinOn f₀ (TauCeti.ineqFeasibleSet C gStar) xStar ∧
      ∃ lamStar : ι → ℝ, TauCeti.IsKKTPairOn C f₀ gStar f₀' g' xStar lamStar := by
  -- Step 1: Establish limit feasibility of `xStar` and objective convergence `f₀ (x i) → f₀ xStar`.
  have hxStar_feas : xStar ∈ TauCeti.ineqFeasibleSet C gStar := by
    rw [TauCeti.mem_ineqFeasibleSet_iff]
    refine ⟨hxStarC, fun j ↦ le_of_tendsto (hg_tight j)
      (Eventually.of_forall fun i ↦ (TauCeti.mem_ineqFeasibleSet_iff.mp (hfeas_i i)).2 j)⟩
  have hf_x_lim : Tendsto (fun i ↦ f₀ (x i)) atTop (𝓝 (f₀ xStar)) :=
    (hf₀_cont xStar hxStarC).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall fun i ↦ (TauCeti.mem_ineqFeasibleSet_iff.mp (hfeas_i i)).1))
  -- Step 2: Unpack a strict Slater point `xHat` and prove `xStar` minimizes `f₀` on the limit set.
  obtain ⟨xHat, hxHatC, hxHat_sl⟩ := TauCeti.hasSlaterCondition_iff.mp hsl
  have hminStar : IsMinOn f₀ (TauCeti.ineqFeasibleSet C gStar) xStar := by
    rw [isMinOn_iff]
    intro y hy
    rw [TauCeti.mem_ineqFeasibleSet_iff] at hy
    by_contra! hlt
    have hdiff_pos : 0 < f₀ xStar - f₀ y := sub_pos.mpr hlt
    let M : ℝ := max 0 (f₀ xHat - f₀ y)
    let t : ℝ := min (1 / 2) ((f₀ xStar - f₀ y) / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hdiff_pos (by positivity))
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let yt : E := (1 - t) • y + t • xHat
    have hytC : yt ∈ C := hC hy.1 hxHatC (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
    have hyt_sl : ∀ j, gStar j yt < 0 := fun j ↦ by
      have hconv_j := (hgStar_conv j).2 hy.1 hxHatC (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
      simp only [smul_eq_mul] at hconv_j
      have h1 : (1 - t) * gStar j y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_le_one) (hy.2 j)
      have h2 : t * gStar j xHat < 0 := mul_neg_of_pos_of_neg ht_pos (hxHat_sl j)
      linarith
    have hf_yt_lt : f₀ yt < f₀ xStar := by
      have hconv₀ := hf₀_conv.2 hy.1 hxHatC (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
      simp only [smul_eq_mul] at hconv₀
      have hle_M : f₀ xHat - f₀ y ≤ M := le_max_right _ _
      have ht_bound : t ≤ (f₀ xStar - f₀ y) / (2 * (M + 1)) := min_le_right _ _
      have hmul_bound : t * (f₀ xHat - f₀ y) ≤ t * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have hmul_lt : t * (M + 1) ≤ (f₀ xStar - f₀ y) / 2 := by
        rw [le_div_iff₀ (by positivity)] at ht_bound
        linarith
      linarith
    obtain ⟨N, hN⟩ := hg_upper yt hytC hyt_sl
    have hle_seq : ∀ i ≥ N, f₀ (x i) ≤ f₀ yt := fun i hi ↦
      hmin_i i (TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨hytC, hN i hi⟩)
    have hlim_le : f₀ xStar ≤ f₀ yt :=
      le_of_tendsto hf_x_lim (eventually_atTop.mpr ⟨N, hle_seq⟩)
    linarith
  -- Step 3: Deduce KKT multiplier existence from Slater regularity on `C`.
  exact ⟨hxStar_feas, hminStar,
    (TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn hC hf₀_conv hgStar_conv
      hf₀' hg' hsl).mp ⟨hxStar_feas, hminStar⟩⟩

end ConicSPCA

end Optimization
