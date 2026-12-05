module

public import PaperLib.Probability.RoughPath.Sewing
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise

import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Topology.MetricSpace.Holder

/-!
# Zero-Quadratic-Variation Perturbations, Scalar Young Integrals, and Young Substitution

Deterministic pathwise calculus for superposing persistent fractional / Hölder trajectories
($\gamma > 1 / 2$) and Young integrals ($\beta + \gamma > 1$) onto Föllmer pathwise quadratic
variation trajectories on compact intervals $[a, b] \subset \mathbb{R}$, proved unconditionally
under standard Lean axioms: symmetric midpoint Riemann–Stieltjes sums and the scalar Young
integral, vanishing quadratic variation above Hurst exponent $1 / 2$, perturbation invariance of
`HasPathwiseQuadVarAlong`, convergence of left and midpoint Riemann–Stieltjes sums, the $C^2$
first-order Young chain rule, associative Young substitution, and $[0, 1]$ positive and
critical-threshold witnesses.

## Main definitions

* `PaperLib.ProbabilityTheory.midpointRiemannSum`: symmetric midpoint Riemann–Stieltjes sum
  along a finite partition.
* `PaperLib.ProbabilityTheory.scalarYoungIntegral`: scalar pathwise Young integral increment
  $\int_s^t Y_u\,\mathrm{d}X_u$ defined via `RoughPath.youngIntegral`.

## Main results

* `PaperLib.ProbabilityTheory.leftItoSum_eq_partitionGermSum_youngGerm`,
  `PaperLib.ProbabilityTheory.scalarYoungIntegral_add_adjacent`,
  `PaperLib.ProbabilityTheory.abs_scalarYoungIntegral_sub_mul_sub_le`,
  `PaperLib.ProbabilityTheory.abs_scalarYoungIntegral_le`: left-sum germ bridge, full Chasles
  additivity, local sewing remainder bound, and increment estimate.
* `PaperLib.ProbabilityTheory.covariationSum_self_le_of_holder`,
  `PaperLib.ProbabilityTheory.hasPathwiseQuadVarAlong_const_zero_of_holder`,
  `PaperLib.ProbabilityTheory.hasPathwiseQuadVarAlong_const_zero_of_holderOnWith`: vanishing
  pathwise quadratic variation for $\gamma$-Hölder paths with $\gamma > 1 / 2$.
* `PaperLib.ProbabilityTheory.tendsto_covariationSum_of_zero_quadVar_right`,
  `PaperLib.ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_clipped_covariationSum_zero`,
  `PaperLib.ProbabilityTheory.HasPathwiseQuadVarAlong.add_of_tendsto_covariationSum_zero`,
  `PaperLib.ProbabilityTheory.HasPathwiseQuadVarAlong.add_of_holder`,
  `PaperLib.ProbabilityTheory.HasPathwiseQuadVarAlong.add_of_holderOnWith`: perturbation
  invariance of Föllmer pathwise quadratic variation under zero-quadratic-variation shifts.
* `PaperLib.ProbabilityTheory.abs_midpointRiemannSum_sub_leftItoSum_le`,
  `PaperLib.ProbabilityTheory.tendsto_leftItoSum_scalarYoungIntegral`,
  `PaperLib.ProbabilityTheory.tendsto_midpointRiemannSum_scalarYoungIntegral`,
  `PaperLib.ProbabilityTheory.scalarYoungIntegral_deriv_comp`: convergence of left and midpoint
  Riemann–Stieltjes sums and the $C^2$ first-order Young chain rule.
* `PaperLib.ProbabilityTheory.holder_indefinite_scalarYoungIntegral`,
  `PaperLib.ProbabilityTheory.holder_mul_on_Icc`,
  `PaperLib.ProbabilityTheory.scalarYoungIntegral_indefinite_eq_mul`,
  `PaperLib.ProbabilityTheory.scalarYoungIntegral_indefinite_eq_mul_of_holderOnWith`: indefinite
  Young integral regularity, Hölder products, and associative Young substitution.
* `PaperLib.ProbabilityTheory.holderOnWith_rpow_three_quarters_unit`,
  `PaperLib.ProbabilityTheory.hasPathwiseQuadVarAlong_rpow_three_quarters_const_zero`,
  `PaperLib.ProbabilityTheory.scalarYoungIntegral_rpow_three_quarters_self_zero_one`,
  `PaperLib.ProbabilityTheory.exists_hasPathwiseQuadVarAlong_id_not_const_zero`: $[0, 1]$
  persistent-regime and critical-threshold sharpness witnesses.

## References

* L. C. Young, *An inequality of the Hölder type, connected with Stieltjes integration*, Acta
  Mathematica 67 (1936), 251–282, doi:10.1007/bf02401743.
* T. E. Duncan, Y. Hu, and B. Pasik-Duncan, *Stochastic calculus for fractional Brownian motion
  I. Theory*, SIAM Journal on Control and Optimization 38(2) (2000), 582–612,
  doi:10.1137/s036301299834171x.
* Y. S. Mishura, *Stochastic Calculus for Fractional Brownian Motion and Related Processes*,
  Springer, 2008, doi:10.1007/978-3-540-75873-0.
* D. Nualart, *The Malliavin Calculus and Related Topics*, Springer, 2006,
  doi:10.1007/3-540-28329-3.

## Tags

fractional calculus, Young integral, quadratic variation, Föllmer Itô calculus, Hölder paths
-/

public section

open Filter MeasureTheory Set Finset _root_.ProbabilityTheory
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

private abbrev scalarCLM (y : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) y

private lemma youngGerm_scalarCLM_apply (Y X : ℝ → ℝ) (u v : ℝ) :
    RoughPath.youngGerm (fun r ↦ scalarCLM (Y r)) X (u, v) = Y u * (X v - X u) := by
  rw [RoughPath.youngGerm_apply]; simp [scalarCLM, mul_comm]

private lemma holderOnWith_abs_sub_le {C r : ℝ≥0} {f : ℝ → ℝ} {S : Set ℝ}
    (hf : HolderOnWith C r f S) :
    ∀ ⦃u v : ℝ⦄, u ∈ S → v ∈ S → |f v - f u| ≤ (C : ℝ) * |v - u| ^ (r : ℝ) := fun _ _ hu hv ↦ by
  simpa only [Real.dist_eq] using hf.dist_le hv hu

private lemma tendsto_max_zero_rpow {κ : Type*} {l : Filter κ} {δ : κ → ℝ} {p : ℝ}
    (hp : 0 < p) (hδ : Tendsto δ l (𝓝 0)) : Tendsto (fun k ↦ max (δ k) 0 ^ p) l (𝓝 0) := by
  have hδ0 : Tendsto (fun k ↦ max (δ k) 0) l (𝓝 0) := by
    simpa only [max_self] using hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hδ0

section MidpointAndScalarYoung
@[simp] theorem leftItoSum_add_right {ι : Type*} {n : ℕ} (g X₁ X₂ : ι → ℝ) (τ : Fin (n + 1) → ι) :
    leftItoSum g (X₁ + X₂) τ = leftItoSum g X₁ τ + leftItoSum g X₂ τ := by
  rw [leftItoSum_def, leftItoSum_def, leftItoSum_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

@[simp] theorem leftItoSum_smul_right {ι : Type*} {n : ℕ} (c : ℝ) (g X : ι → ℝ)
    (τ : Fin (n + 1) → ι) : leftItoSum g (c • X) τ = c * leftItoSum g X τ := by
  rw [leftItoSum_def, leftItoSum_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem leftItoSum_sub_left {ι : Type*} {n : ℕ} (g₁ g₂ X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    leftItoSum (g₁ - g₂) X τ = leftItoSum g₁ X τ - leftItoSum g₂ X τ := by
  rw [leftItoSum_def, leftItoSum_def, leftItoSum_def, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

@[simp] theorem leftItoSum_sub_right {ι : Type*} {n : ℕ} (g X₁ X₂ : ι → ℝ) (τ : Fin (n + 1) → ι) :
    leftItoSum g (X₁ - X₂) τ = leftItoSum g X₁ τ - leftItoSum g X₂ τ := by
  rw [leftItoSum_def, leftItoSum_def, leftItoSum_def, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

/-- Symmetric midpoint Riemann–Stieltjes sum of `Y` against `X` along `π : Fin (n + 1) → ℝ`. -/
noncomputable def midpointRiemannSum (Y X : ℝ → ℝ) {n : ℕ} (π : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, Y ((π i.castSucc + π i.succ) / 2) * (X (π i.succ) - X (π i.castSucc))

/-- Explicit equational unfolding of `PaperLib.ProbabilityTheory.midpointRiemannSum`. -/
theorem midpointRiemannSum_def (Y X : ℝ → ℝ) {n : ℕ} (π : Fin (n + 1) → ℝ) :
    midpointRiemannSum Y X π =
      ∑ i : Fin n, Y ((π i.castSucc + π i.succ) / 2) * (X (π i.succ) - X (π i.castSucc)) := by
  rfl

@[simp, grind =] theorem midpointRiemannSum_zero (Y X : ℝ → ℝ) (π : Fin 1 → ℝ) :
    midpointRiemannSum Y X π = 0 := by simp [midpointRiemannSum_def]

@[simp] theorem midpointRiemannSum_add_left (Y₁ Y₂ X : ℝ → ℝ) {n : ℕ} (π : Fin (n + 1) → ℝ) :
    midpointRiemannSum (Y₁ + Y₂) X π = midpointRiemannSum Y₁ X π + midpointRiemannSum Y₂ X π := by
  rw [midpointRiemannSum_def, midpointRiemannSum_def, midpointRiemannSum_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

@[simp] theorem midpointRiemannSum_smul_left (c : ℝ) (Y X : ℝ → ℝ) {n : ℕ} (π : Fin (n + 1) → ℝ) :
    midpointRiemannSum (c • Y) X π = c * midpointRiemannSum Y X π := by
  rw [midpointRiemannSum_def, midpointRiemannSum_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem midpointRiemannSum_add_right (Y X₁ X₂ : ℝ → ℝ) {n : ℕ} (π : Fin (n + 1) → ℝ) :
    midpointRiemannSum Y (X₁ + X₂) π = midpointRiemannSum Y X₁ π + midpointRiemannSum Y X₂ π := by
  rw [midpointRiemannSum_def, midpointRiemannSum_def, midpointRiemannSum_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

@[simp] theorem midpointRiemannSum_smul_right (c : ℝ) (Y X : ℝ → ℝ) {n : ℕ} (π : Fin (n + 1) → ℝ) :
    midpointRiemannSum Y (c • X) π = c * midpointRiemannSum Y X π := by
  rw [midpointRiemannSum_def, midpointRiemannSum_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar Young integral increment $\int_s^t Y_u\,\mathrm{d}X_u$ via `RoughPath.youngIntegral`. -/
noncomputable def scalarYoungIntegral (Y X : ℝ → ℝ) (s t : ℝ) : ℝ :=
  RoughPath.youngIntegral
    (fun u ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Y u)) X (s, t)

/-- Explicit equational unfolding of `PaperLib.ProbabilityTheory.scalarYoungIntegral`. -/
theorem scalarYoungIntegral_def (Y X : ℝ → ℝ) : scalarYoungIntegral Y X = fun s t ↦
    RoughPath.youngIntegral
      (fun u ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Y u)) X (s, t) := by
  rfl

@[grind =] theorem scalarYoungIntegral_apply (Y X : ℝ → ℝ) (s t : ℝ) :
    scalarYoungIntegral Y X s t = RoughPath.youngIntegral
      (fun u ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Y u)) X (s, t) := by
  rfl

/-- Bridge identifying `leftItoSum Y X π` with `RoughPath.partitionGermSum` of `youngGerm`. -/
theorem leftItoSum_eq_partitionGermSum_youngGerm (Y X : ℝ → ℝ) {n : ℕ} (π : Fin (n + 1) → ℝ) :
    leftItoSum Y X π = RoughPath.partitionGermSum (RoughPath.youngGerm
      (fun u ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Y u)) X) π := by
  rw [leftItoSum_def, RoughPath.partitionGermSum_def]
  exact sum_congr rfl fun i _ ↦ (youngGerm_scalarCLM_apply Y X _ _).symm

private lemma norm_scalarCLM (z : ℝ) : ‖scalarCLM z‖ = |z| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg z) fun x ↦ ?_) ?_
  · simp [scalarCLM, mul_comm]
  · simp [scalarCLM]

private lemma holder_scalarCLM {a b β C_Y : ℝ} {Y : ℝ → ℝ}
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β) :
    ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → ‖scalarCLM (Y v) - scalarCLM (Y u)‖ ≤
      C_Y * |v - u| ^ β := fun u v hu hv ↦ by
  have heq : scalarCLM (Y v) - scalarCLM (Y u) = scalarCLM (Y v - Y u) := by
    ext; simp [scalarCLM, mul_sub]
  rw [heq, norm_scalarCLM]; exact hY hu hv

private lemma coboundary_scalar_youngGerm_le {a b β γ C_Y C_X s u t : ℝ} {Y X : ℝ → ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) (hsu : s ≤ u) (hut : u ≤ t) :
    ‖RoughPath.germCoboundary (RoughPath.youngGerm (fun r ↦ scalarCLM (Y r)) X) (s, u, t)‖ ≤
      C_Y * C_X * (RoughPath.timeControl (s, t) : ℝ) ^ (β + γ) := by
  rw [RoughPath.timeControl_of_le (hsu.trans hut), add_comm β γ]
  exact RoughPath.norm_germCoboundary_youngGerm_le hγ hβ hCX hCY
    (fun _ _ hp hq ↦ by simpa only [Real.norm_eq_abs] using hX hp hq)
    (holder_scalarCLM hY) hs hu ht hsu hut

/-- Diagonal vanishing $\int_t^t Y_u\,\mathrm{d}X_u = 0$ for all paths `Y, X` and `t : ℝ`. -/
@[simp, grind =] theorem scalarYoungIntegral_self (Y X : ℝ → ℝ) (t : ℝ) :
    scalarYoungIntegral Y X t t = 0 := by
  rw [scalarYoungIntegral_apply, RoughPath.youngIntegral_apply]
  refine RoughPath.sewingMap_of_tendsto_of_le le_rfl ?_
  have hzero (n : ℕ) : RoughPath.dyadicGermSum n
      (RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) X) (t, t) = 0 := by
    rw [RoughPath.dyadicGermSum_apply, RoughPath.partitionGermSum_def]
    refine sum_eq_zero fun i _ ↦ ?_
    have hnode (k : Fin (2 ^ n + 1)) : RoughPath.dyadicInterpNode n t t k = t := by
      rw [RoughPath.dyadicInterpNode_apply]; ring
    rw [hnode, hnode, youngGerm_scalarCLM_apply, sub_self, mul_zero]
  simp_rw [hzero]; exact tendsto_const_nhds

/-- Endpoint antisymmetry $\int_t^s Y_u\,\mathrm{d}X_u = -\int_s^t Y_u\,\mathrm{d}X_u$. -/
theorem scalarYoungIntegral_swap (Y X : ℝ → ℝ) (s t : ℝ) :
    scalarYoungIntegral Y X t s = -scalarYoungIntegral Y X s t := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [scalarYoungIntegral_apply, scalarYoungIntegral_apply, RoughPath.youngIntegral_apply,
      RoughPath.youngIntegral_apply]; exact RoughPath.sewingMap_swap_of_lt _ hst
  · simp
  · rw [scalarYoungIntegral_apply, scalarYoungIntegral_apply, RoughPath.youngIntegral_apply,
      RoughPath.youngIntegral_apply, RoughPath.sewingMap_swap_of_lt _ hts, neg_neg]

/-- Constant integrand evaluation $\int_s^t c\,\mathrm{d}X_u = c (X(t) - X(s))$. -/
@[simp] theorem scalarYoungIntegral_const_left (c : ℝ) (X : ℝ → ℝ) (s t : ℝ) :
    scalarYoungIntegral (fun _ ↦ c) X s t = c * (X t - X s) := by
  rw [scalarYoungIntegral_apply, RoughPath.youngIntegral_apply]
  have hgerm : RoughPath.youngGerm (fun _ ↦ scalarCLM c) X =
      RoughPath.chordalIncrement (fun u ↦ c * X u) := by
    ext ⟨u, v⟩; rw [youngGerm_scalarCLM_apply, RoughPath.chordalIncrement_apply]; ring
  rw [hgerm, RoughPath.sewingMap_chordalIncrement]; ring

/-- Constant driver evaluation $\int_s^t Y_u\,\mathrm{d}c = 0$. -/
@[simp] theorem scalarYoungIntegral_const_right (Y : ℝ → ℝ) (c s t : ℝ) :
    scalarYoungIntegral Y (fun _ ↦ c) s t = 0 := by
  rw [scalarYoungIntegral_apply, RoughPath.youngIntegral_apply]
  have hgerm : RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) (fun _ ↦ c) =
      RoughPath.chordalIncrement (fun _ ↦ (0 : ℝ)) := by
    ext ⟨u, v⟩; simp [RoughPath.chordalIncrement_apply]
  rw [hgerm, RoughPath.sewingMap_chordalIncrement, sub_self]

private lemma sewingMap_const_smul (c : ℝ) (Ξ : ℝ × ℝ → ℝ) (s t : ℝ) :
    RoughPath.sewingMap (c • Ξ) (s, t) = c * RoughPath.sewingMap Ξ (s, t) := by
  have hle : ∀ {p q : ℝ}, p ≤ q →
      RoughPath.sewingMap (c • Ξ) (p, q) = c * RoughPath.sewingMap Ξ (p, q) := fun {p q} hpq ↦ by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, zero_mul]; refine RoughPath.sewingMap_of_tendsto_of_le hpq ?_
      have h0 (n : ℕ) : RoughPath.dyadicGermSum n (0 : ℝ × ℝ → ℝ) (p, q) = 0 := by
        simp [RoughPath.dyadicGermSum_apply, RoughPath.partitionGermSum_def]
      simp_rw [h0]; exact tendsto_const_nhds
    · by_cases hex : ∃ L, Tendsto (fun n ↦ RoughPath.dyadicGermSum n Ξ (p, q)) atTop (𝓝 L)
      · obtain ⟨L, hL⟩ := hex; rw [RoughPath.sewingMap_of_tendsto_of_le hpq hL]
        refine RoughPath.sewingMap_of_tendsto_of_le hpq ?_
        simp_rw [RoughPath.dyadicGermSum_smul, smul_eq_mul]; exact hL.const_mul c
      · rw [RoughPath.sewingMap_of_not_tendsto_of_le hpq hex, mul_zero]
        refine RoughPath.sewingMap_of_not_tendsto_of_le hpq fun ⟨M, hM⟩ ↦ hex ⟨c⁻¹ * M, ?_⟩
        refine (hM.const_mul c⁻¹).congr fun n ↦ ?_
        rw [RoughPath.dyadicGermSum_smul, smul_eq_mul, inv_mul_cancel_left₀ hc]
  rcases le_or_gt s t with hst | hts
  · exact hle hst
  · rw [RoughPath.sewingMap_swap_of_lt _ hts, RoughPath.sewingMap_swap_of_lt _ hts, hle hts.le,
      mul_neg]

@[simp] theorem scalarYoungIntegral_smul_left (c : ℝ) (Y X : ℝ → ℝ) (s t : ℝ) :
    scalarYoungIntegral (c • Y) X s t = c * scalarYoungIntegral Y X s t := by
  rw [scalarYoungIntegral_apply, scalarYoungIntegral_apply, RoughPath.youngIntegral_apply,
    RoughPath.youngIntegral_apply]
  have hgerm : RoughPath.youngGerm (fun u ↦ scalarCLM ((c • Y) u)) X =
      c • RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) X := by
    ext ⟨u, v⟩; simp only [Pi.smul_apply, youngGerm_scalarCLM_apply, smul_eq_mul]; ring
  rw [hgerm, sewingMap_const_smul]

@[simp] theorem scalarYoungIntegral_neg_left (Y X : ℝ → ℝ) (s t : ℝ) :
    scalarYoungIntegral (-Y) X s t = -scalarYoungIntegral Y X s t := by
  simpa using scalarYoungIntegral_smul_left (-1) Y X s t

@[simp] theorem scalarYoungIntegral_smul_right (c : ℝ) (Y X : ℝ → ℝ) (s t : ℝ) :
    scalarYoungIntegral Y (c • X) s t = c * scalarYoungIntegral Y X s t := by
  rw [scalarYoungIntegral_apply, scalarYoungIntegral_apply, RoughPath.youngIntegral_apply,
    RoughPath.youngIntegral_apply]
  have hgerm : RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) (c • X) =
      c • RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) X := by
    ext ⟨u, v⟩; simp only [youngGerm_scalarCLM_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hgerm, sewingMap_const_smul]

@[simp] theorem scalarYoungIntegral_neg_right (Y X : ℝ → ℝ) (s t : ℝ) :
    scalarYoungIntegral Y (-X) s t = -scalarYoungIntegral Y X s t := by
  simpa using scalarYoungIntegral_smul_right (-1) Y X s t

private lemma sewingMap_add_of_timeControl {a b θ₁ θ₂ K₁ K₂ s t : ℝ} {Ξ₁ Ξ₂ : ℝ × ℝ → ℝ}
    (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hcob₁ : ∀ ⦃p u q : ℝ⦄, p ∈ Icc a b → u ∈ Icc a b → q ∈ Icc a b → p ≤ u → u ≤ q →
      ‖RoughPath.germCoboundary Ξ₁ (p, u, q)‖ ≤ K₁ * (RoughPath.timeControl (p, q) : ℝ) ^ θ₁)
    (hcob₂ : ∀ ⦃p u q : ℝ⦄, p ∈ Icc a b → u ∈ Icc a b → q ∈ Icc a b → p ≤ u → u ≤ q →
      ‖RoughPath.germCoboundary Ξ₂ (p, u, q)‖ ≤ K₂ * (RoughPath.timeControl (p, q) : ℝ) ^ θ₂)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    RoughPath.sewingMap (Ξ₁ + Ξ₂) (s, t) =
      RoughPath.sewingMap Ξ₁ (s, t) + RoughPath.sewingMap Ξ₂ (s, t) := by
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Icc a b → q ∈ Icc a b → p ≤ q → RoughPath.sewingMap (Ξ₁ + Ξ₂) (p, q) =
      RoughPath.sewingMap Ξ₁ (p, q) + RoughPath.sewingMap Ξ₂ (p, q) := fun p q hp hq hpq ↦ by
    have ht₁ := RoughPath.tendsto_dyadicGermSum_sewingMap (RoughPath.isControlOn_timeControl _)
      RoughPath.continuous_timeControl.continuousOn hθ₁ hK₁ hcob₁ hp hq hpq
    have ht₂ := RoughPath.tendsto_dyadicGermSum_sewingMap (RoughPath.isControlOn_timeControl _)
      RoughPath.continuous_timeControl.continuousOn hθ₂ hK₂ hcob₂ hp hq hpq
    refine RoughPath.sewingMap_of_tendsto_of_le hpq ?_
    simp_rw [RoughPath.dyadicGermSum_add]; exact ht₁.add ht₂
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [RoughPath.sewingMap_swap_of_lt _ hts, RoughPath.sewingMap_swap_of_lt _ hts,
      RoughPath.sewingMap_swap_of_lt _ hts, hle ht hs hts.le]; abel
section YoungExplicit
variable {a b β β₁ β₂ γ γ₁ γ₂ C_Y C_Y₁ C_Y₂ C_X C_X₁ C_X₂ : ℝ} {Y Y₁ Y₂ X X₁ X₂ : ℝ → ℝ}
/-- Full Chasles additivity $\int_s^u Y\,\mathrm{d}X + \int_u^t Y\,\mathrm{d}X =
\int_s^t Y\,\mathrm{d}X$ across all $s, u, t \in [a, b]$ when $\beta, \gamma > 0$ and
$\beta + \gamma > 1$. -/
theorem scalarYoungIntegral_add_adjacent (hβ : 0 < β) (hγ : 0 < γ) (hβγ : 1 < β + γ)
    (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    {s u t : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral Y X s u + scalarYoungIntegral Y X u t = scalarYoungIntegral Y X s t :=
  (RoughPath.isChaslesAdditiveOn_youngIntegral hγ hβ (by linarith : 1 < γ + β) hCX hCY
    (fun _ _ hp hq ↦ by simpa only [Real.norm_eq_abs] using hX hp hq)
    (holder_scalarCLM hY) hs hu ht).symm

/-- Additivity of `scalarYoungIntegral` in the integrand across $Y_1 \in C^{\beta_1}$ and
$Y_2 \in C^{\beta_2}$. -/
theorem scalarYoungIntegral_add_left (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ : 0 < γ)
    (hβ₁γ : 1 < β₁ + γ) (hβ₂γ : 1 < β₂ + γ) (hCY₁ : 0 ≤ C_Y₁) (hCY₂ : 0 ≤ C_Y₂) (hCX : 0 ≤ C_X)
    (hY₁ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y₁ v - Y₁ u| ≤ C_Y₁ * |v - u| ^ β₁)
    (hY₂ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y₂ v - Y₂ u| ≤ C_Y₂ * |v - u| ^ β₂)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral (Y₁ + Y₂) X s t =
      scalarYoungIntegral Y₁ X s t + scalarYoungIntegral Y₂ X s t := by
  have hgerm : RoughPath.youngGerm (fun u ↦ scalarCLM ((Y₁ + Y₂) u)) X =
      RoughPath.youngGerm (fun u ↦ scalarCLM (Y₁ u)) X +
      RoughPath.youngGerm (fun u ↦ scalarCLM (Y₂ u)) X := by
    ext ⟨u, v⟩; simp only [youngGerm_scalarCLM_apply, Pi.add_apply]; ring
  rw [scalarYoungIntegral_apply, scalarYoungIntegral_apply, scalarYoungIntegral_apply,
    RoughPath.youngIntegral_apply, RoughPath.youngIntegral_apply, RoughPath.youngIntegral_apply]
  exact hgerm ▸ sewingMap_add_of_timeControl hβ₁γ hβ₂γ (mul_nonneg hCY₁ hCX) (mul_nonneg hCY₂ hCX)
    (fun _ _ _ ↦ coboundary_scalar_youngGerm_le hβ₁.le hγ.le hCY₁ hCX hY₁ hX)
    (fun _ _ _ ↦ coboundary_scalar_youngGerm_le hβ₂.le hγ.le hCY₂ hCX hY₂ hX) hs ht

/-- Subtraction linearity of `scalarYoungIntegral` in the integrand argument. -/
theorem scalarYoungIntegral_sub_left (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ : 0 < γ)
    (hβ₁γ : 1 < β₁ + γ) (hβ₂γ : 1 < β₂ + γ) (hCY₁ : 0 ≤ C_Y₁) (hCY₂ : 0 ≤ C_Y₂) (hCX : 0 ≤ C_X)
    (hY₁ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y₁ v - Y₁ u| ≤ C_Y₁ * |v - u| ^ β₁)
    (hY₂ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y₂ v - Y₂ u| ≤ C_Y₂ * |v - u| ^ β₂)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral (Y₁ - Y₂) X s t =
      scalarYoungIntegral Y₁ X s t - scalarYoungIntegral Y₂ X s t := by
  have hY₂_neg : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      |(-Y₂) v - (-Y₂) u| ≤ C_Y₂ * |v - u| ^ β₂ := fun _ _ hu hv ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hY₂ hu hv
  rw [sub_eq_add_neg, scalarYoungIntegral_add_left hβ₁ hβ₂ hγ hβ₁γ hβ₂γ hCY₁ hCY₂ hCX
    hY₁ hY₂_neg hX hs ht, scalarYoungIntegral_neg_left, ← sub_eq_add_neg]

/-- Additivity of `scalarYoungIntegral` in the driver across $X_1 \in C^{\gamma_1}$ and
$X_2 \in C^{\gamma_2}$. -/
theorem scalarYoungIntegral_add_right (hβ : 0 < β) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβγ₁ : 1 < β + γ₁) (hβγ₂ : 1 < β + γ₂) (hCY : 0 ≤ C_Y) (hCX₁ : 0 ≤ C_X₁) (hCX₂ : 0 ≤ C_X₂)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX₁ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X₁ v - X₁ u| ≤ C_X₁ * |v - u| ^ γ₁)
    (hX₂ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X₂ v - X₂ u| ≤ C_X₂ * |v - u| ^ γ₂)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral Y (X₁ + X₂) s t =
      scalarYoungIntegral Y X₁ s t + scalarYoungIntegral Y X₂ s t := by
  have hgerm : RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) (X₁ + X₂) =
      RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) X₁ +
      RoughPath.youngGerm (fun u ↦ scalarCLM (Y u)) X₂ := by
    ext ⟨u, v⟩; simp only [youngGerm_scalarCLM_apply, Pi.add_apply]; ring
  rw [scalarYoungIntegral_apply, scalarYoungIntegral_apply, scalarYoungIntegral_apply,
    RoughPath.youngIntegral_apply, RoughPath.youngIntegral_apply, RoughPath.youngIntegral_apply]
  exact hgerm ▸ sewingMap_add_of_timeControl hβγ₁ hβγ₂ (mul_nonneg hCY hCX₁) (mul_nonneg hCY hCX₂)
    (fun _ _ _ ↦ coboundary_scalar_youngGerm_le hβ.le hγ₁.le hCY hCX₁ hY hX₁)
    (fun _ _ _ ↦ coboundary_scalar_youngGerm_le hβ.le hγ₂.le hCY hCX₂ hY hX₂) hs ht

/-- Subtraction linearity of `scalarYoungIntegral` in the driving path argument. -/
theorem scalarYoungIntegral_sub_right (hβ : 0 < β) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβγ₁ : 1 < β + γ₁) (hβγ₂ : 1 < β + γ₂) (hCY : 0 ≤ C_Y) (hCX₁ : 0 ≤ C_X₁) (hCX₂ : 0 ≤ C_X₂)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX₁ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X₁ v - X₁ u| ≤ C_X₁ * |v - u| ^ γ₁)
    (hX₂ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X₂ v - X₂ u| ≤ C_X₂ * |v - u| ^ γ₂)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral Y (X₁ - X₂) s t =
      scalarYoungIntegral Y X₁ s t - scalarYoungIntegral Y X₂ s t := by
  have hX₂_neg : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      |(-X₂) v - (-X₂) u| ≤ C_X₂ * |v - u| ^ γ₂ := fun _ _ hu hv ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hX₂ hu hv
  rw [sub_eq_add_neg, scalarYoungIntegral_add_right hβ hγ₁ hγ₂ hβγ₁ hβγ₂ hCY hCX₁ hCX₂
    hY hX₁ hX₂_neg hs ht, scalarYoungIntegral_neg_right, ← sub_eq_add_neg]

/-- Local sewing remainder bound for `scalarYoungIntegral` over $s \le t$ in $[a, b]$. -/
theorem abs_scalarYoungIntegral_sub_mul_sub_le (hβ : 0 < β) (hγ : 0 < γ) (hβγ : 1 < β + γ)
    (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |scalarYoungIntegral Y X s t - Y s * (X t - X s)| ≤
      (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - β - γ))) * (t - s) ^ (β + γ) := by
  have hb := RoughPath.norm_youngIntegral_sub_youngGerm_le hγ hβ (by linarith : 1 < γ + β)
    hCX hCY (fun _ _ hp hq ↦ by simpa only [Real.norm_eq_abs] using hX hp hq)
    (holder_scalarCLM hY) hs ht hst
  simpa only [scalarYoungIntegral_apply, scalarCLM, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, mul_comm (X t - X s) (Y s),
    show 1 - γ - β = 1 - β - γ by ring, add_comm γ β] using hb

/-- Total increment bound for `scalarYoungIntegral` over $s \le t$ in $[a, b]$. -/
theorem abs_scalarYoungIntegral_le (hβ : 0 < β) (hγ : 0 < γ) (hβγ : 1 < β + γ)
    (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |scalarYoungIntegral Y X s t| ≤ |Y s| * C_X * (t - s) ^ γ +
      (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - β - γ))) * (t - s) ^ (β + γ) := by
  have hb := RoughPath.norm_youngIntegral_le hγ hβ (by linarith : 1 < γ + β)
    hCX hCY (fun _ _ hp hq ↦ by simpa only [Real.norm_eq_abs] using hX hp hq)
    (holder_scalarCLM hY) hs ht hst
  simpa only [scalarYoungIntegral_apply, norm_scalarCLM, Real.norm_eq_abs,
    show 1 - γ - β = 1 - β - γ by ring, add_comm γ β] using hb
end YoungExplicit
section YoungHolder
variable {a b : ℝ} {β γ C_Y C_X : ℝ≥0} {Y X : ℝ → ℝ}
/-- `HolderOnWith` companion to `scalarYoungIntegral_add_adjacent`. -/
theorem scalarYoungIntegral_add_adjacent_of_holderOnWith (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : 1 < (β : ℝ) + (γ : ℝ)) (hY : HolderOnWith C_Y β Y (Icc a b))
    (hX : HolderOnWith C_X γ X (Icc a b)) {s u t : ℝ}
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral Y X s u + scalarYoungIntegral Y X u t = scalarYoungIntegral Y X s t :=
  scalarYoungIntegral_add_adjacent (NNReal.coe_pos.mpr hβ) (NNReal.coe_pos.mpr hγ) hβγ
    C_Y.coe_nonneg C_X.coe_nonneg (holderOnWith_abs_sub_le hY) (holderOnWith_abs_sub_le hX) hs hu ht

/-- `HolderOnWith` companion to `abs_scalarYoungIntegral_sub_mul_sub_le`. -/
theorem abs_scalarYoungIntegral_sub_mul_sub_le_of_holderOnWith (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : 1 < (β : ℝ) + (γ : ℝ)) (hY : HolderOnWith C_Y β Y (Icc a b))
    (hX : HolderOnWith C_X γ X (Icc a b)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |scalarYoungIntegral Y X s t - Y s * (X t - X s)| ≤
      ((C_Y : ℝ) * (C_X : ℝ) / (1 - (2 : ℝ) ^ (1 - (β : ℝ) - (γ : ℝ)))) *
        (t - s) ^ ((β : ℝ) + (γ : ℝ)) :=
  abs_scalarYoungIntegral_sub_mul_sub_le (NNReal.coe_pos.mpr hβ) (NNReal.coe_pos.mpr hγ) hβγ
    C_Y.coe_nonneg C_X.coe_nonneg (holderOnWith_abs_sub_le hY) (holderOnWith_abs_sub_le hX)
    hs ht hst

/-- `HolderOnWith` companion to `abs_scalarYoungIntegral_le`. -/
theorem abs_scalarYoungIntegral_le_of_holderOnWith (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : 1 < (β : ℝ) + (γ : ℝ)) (hY : HolderOnWith C_Y β Y (Icc a b))
    (hX : HolderOnWith C_X γ X (Icc a b)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |scalarYoungIntegral Y X s t| ≤ |Y s| * (C_X : ℝ) * (t - s) ^ (γ : ℝ) +
      ((C_Y : ℝ) * (C_X : ℝ) / (1 - (2 : ℝ) ^ (1 - (β : ℝ) - (γ : ℝ)))) *
        (t - s) ^ ((β : ℝ) + (γ : ℝ)) :=
  abs_scalarYoungIntegral_le (NNReal.coe_pos.mpr hβ) (NNReal.coe_pos.mpr hγ) hβγ
    C_Y.coe_nonneg C_X.coe_nonneg (holderOnWith_abs_sub_le hY) (holderOnWith_abs_sub_le hX)
    hs ht hst
end YoungHolder
end MidpointAndScalarYoung

section HolderZeroQuadVar
variable {A : ℝ → ℝ} {a b γ C δ : ℝ} {κ : Type*} {l : Filter κ} {N : κ → ℕ}
  {τ : ∀ k, Fin (N k + 1) → ℝ} {δ_k : κ → ℝ}
private lemma continuousOn_of_holder_bound {S : Set ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hA : ∀ ⦃u v : ℝ⦄, u ∈ S → v ∈ S → |A v - A u| ≤ C * |v - u| ^ γ) : ContinuousOn A S :=
  (HolderOnWith.of_dist_le (C := Real.toNNReal C) (r := Real.toNNReal γ) fun _ hv _ hu ↦ by
    simpa only [Real.dist_eq, Real.coe_toNNReal C hC, Real.coe_toNNReal γ hγ.le] using
      hA hu hv).continuousOn (Real.toNNReal_pos.mpr hγ)

private lemma clipped_real_mesh {n : ℕ} {π : Fin (n + 1) → ℝ} (hmono : Monotone π)
    (hmesh : ∀ i : Fin n, π i.succ - π i.castSucc ≤ δ) (t : ℝ) (i : Fin n) :
    min (π i.succ) t - min (π i.castSucc) t ≤ δ := by
  have hle : π i.castSucc ≤ π i.succ := hmono (Fin.castSucc_le_succ i)
  refine (?_ : min (π i.succ) t - min (π i.castSucc) t ≤ π i.succ - π i.castSucc).trans (hmesh i)
  rcases le_total (π i.succ) t with h₁ | h₁
  · rw [min_eq_left h₁, min_eq_left (hle.trans h₁)]
  · rcases le_total (π i.castSucc) t with h₂ | h₂ <;>
      [rw [min_eq_right h₁, min_eq_left h₂]; rw [min_eq_right h₁, min_eq_right h₂]] <;> linarith

/-- Explicit quadratic-variation bound `covariationSum A A π ≤ C ^ 2 * (b - a) * δ ^ (2 * γ - 1)`
for $\gamma$-Hölder paths with $\gamma > 1 / 2$ along a monotone partition `π` of `[a, b]`. -/
theorem covariationSum_self_le_of_holder {n : ℕ} {π : Fin (n + 1) → ℝ} (hγ : 1 / 2 < γ)
    (hA : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |A v - A u| ≤ C * |v - u| ^ γ)
    (hmono : Monotone π) (h0 : π 0 = a) (hlast : π (Fin.last n) = b)
    (hmesh : ∀ i : Fin n, π i.succ - π i.castSucc ≤ δ) :
    covariationSum A A π ≤ C ^ 2 * (b - a) * δ ^ (2 * γ - 1) := by
  have hmem (j : Fin (n + 1)) : π j ∈ Icc a b :=
    ⟨h0 ▸ hmono (Fin.zero_le j), hlast ▸ hmono (Fin.le_last j)⟩
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  rw [covariationSum_self]
  have hterm (i : Fin n) : (A (π i.succ) - A (π i.castSucc)) ^ 2 ≤
      C ^ 2 * (π i.succ - π i.castSucc) * δ ^ (2 * γ - 1) := by
    set dt : ℝ := π i.succ - π i.castSucc
    have hdt_nn : 0 ≤ dt := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
    have hA_i : |A (π i.succ) - A (π i.castSucc)| ≤ C * dt ^ γ := by
      simpa only [dt, abs_of_nonneg hdt_nn] using hA (hmem i.castSucc) (hmem i.succ)
    have hsq : (A (π i.succ) - A (π i.castSucc)) ^ 2 ≤ C ^ 2 * (dt ^ γ) ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hA_i 2).trans_eq (by ring)
    have hrpow : (dt ^ γ) ^ 2 ≤ dt * δ ^ (2 * γ - 1) := by
      rcases eq_or_lt_of_le hdt_nn with hdt0 | hdt_pos
      · rw [← hdt0, Real.zero_rpow (by linarith : γ ≠ 0), zero_pow two_ne_zero, zero_mul]
      · rw [← Real.rpow_natCast (dt ^ γ) 2, ← Real.rpow_mul hdt_nn,
          show γ * (2 : ℕ) = 1 + (2 * γ - 1) by push_cast; ring, Real.rpow_add hdt_pos,
          Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdt_nn (hmesh i) h2γ1.le) hdt_nn
    exact hsq.trans ((mul_le_mul_of_nonneg_left hrpow (sq_nonneg C)).trans_eq (by ring))
  exact (sum_le_sum fun i _ ↦ hterm i).trans_eq
    (by rw [← sum_mul, ← mul_sum, Fin.sum_univ_succ_sub_castSucc, hlast, h0])

/-- Vanishing of `covariationSum A A (τ k)` along any vanishing-mesh monotone partition family of
`[a, b]` when `A` is $\gamma$-Hölder with $\gamma > 1 / 2$. -/
theorem tendsto_covariationSum_self_of_holder (hγ : 1 / 2 < γ)
    (hA : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |A v - A u| ≤ C * |v - u| ^ γ)
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) : Tendsto (fun k ↦ covariationSum A A (τ k)) l (𝓝 0) :=
  squeeze_zero (fun k ↦ covariationSum_self_nonneg A (τ k))
    (fun k ↦ covariationSum_self_le_of_holder hγ hA
      (hτ_mono k) (hτ_zero k) (hτ_last k) fun i ↦ (hmesh k i).trans (le_max_left _ _))
    (by simpa only [mul_zero] using
      (tendsto_max_zero_rpow (by linarith : 0 < 2 * γ - 1) hδ).const_mul (C ^ 2 * (b - a)))

/-- Vanishing of clipped prefix quadratic variation `covariationSum A A (fun i ↦ min (τ k i) t)`
for $t \in [a, b]$ when `A` is $\gamma$-Hölder with $\gamma > 1 / 2$. -/
theorem tendsto_clipped_covariationSum_self_of_holder (hγ : 1 / 2 < γ)
    (hA : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |A v - A u| ≤ C * |v - u| ^ γ)
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun k ↦ covariationSum A A (fun i ↦ min (τ k i) t)) l (𝓝 0) :=
  tendsto_covariationSum_self_of_holder (a := a) (b := t) hγ
    (fun _ _ hu hv ↦ hA ⟨hu.1, hu.2.trans ht.2⟩ ⟨hv.1, hv.2.trans ht.2⟩)
    (fun k _ _ hij ↦ min_le_min_right t (hτ_mono k hij))
    (fun k ↦ by rw [hτ_zero k, min_eq_left ht.1]) (fun k ↦ by rw [hτ_last k, min_eq_right ht.2])
    (fun k i ↦ clipped_real_mesh (hτ_mono k) (hmesh k) t i) hδ

/-- Any continuous path `A` on `[a, b]` with `covariationSum A A (τ k) → 0` along a vanishing-mesh
monotone partition family has zero Föllmer pathwise quadratic variation. -/
theorem hasPathwiseQuadVarAlong_const_zero_of_tendsto_zero (hA_cont : ContinuousOn A (Icc a b))
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ_k k) (hδ : Tendsto δ_k l (𝓝 0))
    (hAA : Tendsto (fun k ↦ covariationSum A A (τ k)) l (𝓝 0)) :
    HasPathwiseQuadVarAlong A (StieltjesFunction.const ℝ 0) a b l τ := by
  rw [hasPathwiseQuadVarAlong_iff]
  refine ⟨hA_cont, continuousOn_const, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ_k, hmesh, hδ⟩, fun h hh ↦ ?_⟩
  rw [StieltjesFunction.measure_const, Measure.restrict_zero, integral_zero_measure]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (by simpa only [mul_zero] using hAA.const_mul (max M 0))
  rw [Real.norm_eq_abs, covariationSum_self]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)).trans_eq (mul_sum _ _ _).symm
  rw [abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right
    ((by simpa only [Real.norm_eq_abs] using hM _ (hmem k i.castSucc) :
      |h (τ k i.castSucc)| ≤ M).trans (le_max_left _ _)) (sq_nonneg _)

/-- Every $\gamma$-Hölder path on `[a, b]` with $\gamma > 1 / 2$ has zero Föllmer pathwise quadratic
variation (`StieltjesFunction.const ℝ 0`) along any vanishing-mesh monotone partition family. -/
theorem hasPathwiseQuadVarAlong_const_zero_of_holder (hγ : 1 / 2 < γ) (hC : 0 ≤ C)
    (hA : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |A v - A u| ≤ C * |v - u| ^ γ)
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) : HasPathwiseQuadVarAlong A (StieltjesFunction.const ℝ 0) a b l τ :=
  hasPathwiseQuadVarAlong_const_zero_of_tendsto_zero
    (continuousOn_of_holder_bound (by linarith) hC hA) hτ_mono hτ_zero hτ_last hmesh hδ
    (tendsto_covariationSum_self_of_holder hγ hA hτ_mono hτ_zero hτ_last hmesh hδ)

/-- `HolderOnWith` wrapper for `hasPathwiseQuadVarAlong_const_zero_of_holder`. -/
theorem hasPathwiseQuadVarAlong_const_zero_of_holderOnWith {γ' C' : ℝ≥0}
    (hγ : (1 / 2 : ℝ) < (γ' : ℝ)) (hA : HolderOnWith C' γ' A (Icc a b))
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) : HasPathwiseQuadVarAlong A (StieltjesFunction.const ℝ 0) a b l τ :=
  hasPathwiseQuadVarAlong_const_zero_of_holder hγ C'.coe_nonneg (holderOnWith_abs_sub_le hA)
    hτ_mono hτ_zero hτ_last hmesh hδ
end HolderZeroQuadVar

section PerturbationInvariance
private lemma tendsto_zero_of_sq_le_mul {κ : Type*} {l : Filter κ} {f g r : κ → ℝ} {L : ℝ}
    (hf : ∀ k, f k ^ 2 ≤ g k * r k) (hg : Tendsto g l (𝓝 L)) (hr : Tendsto r l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have hprod : Tendsto (fun k ↦ g k * r k) l (𝓝 0) := by simpa only [mul_zero] using hg.mul hr
  have hsq : Tendsto (fun k ↦ f k ^ 2) l (𝓝 0) := squeeze_zero (fun _ ↦ sq_nonneg _) hf hprod
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt)

/-- Discrete Kunita–Watanabe / Cauchy–Schwarz vanishing of `covariationSum X A (τ k)`. -/
theorem tendsto_covariationSum_of_zero_quadVar_right {ι κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {X A : ι → ℝ} {τ : ∀ k, Fin (N k + 1) → ι} {L : ℝ}
    (hX : Tendsto (fun k ↦ covariationSum X X (τ k)) l (𝓝 L))
    (hA : Tendsto (fun k ↦ covariationSum A A (τ k)) l (𝓝 0)) :
    Tendsto (fun k ↦ covariationSum X A (τ k)) l (𝓝 0) :=
  tendsto_zero_of_sq_le_mul (fun k ↦ sq_covariationSum_le X A (τ k)) hX hA
section IntervalPerturbation
variable {X A : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
  {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ} {δ : κ → ℝ}
private lemma exists_clipped_self_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc a b) : ∃ B : κ → ℝ, Tendsto B l (𝓝 0) ∧
      ∀ k, covariationSum f f (fun i ↦ min (τ k i) t) ≤ covariationSum f f (τ k) + B k := by
  obtain ⟨B, hB_nn, hB_bd, hB_lim⟩ := exists_max_sq_oscillation (a := a) (b := t)
    (hf.mono (Icc_subset_Icc_right ht.2)) (fun k _ _ hij ↦ min_le_min_right t (hτ_mono k hij))
    (fun k ↦ by rw [hτ_zero k, min_eq_left ht.1]) (fun k ↦ by rw [hτ_last k, min_eq_right ht.2])
    (fun k i ↦ clipped_real_mesh (hτ_mono k) (hmesh k) t i) hδ
  refine ⟨B, hB_lim, fun k ↦ ?_⟩
  have hstrad : covariationSum f f (fun i ↦ min (τ k i) t) ≤ covariationSum f f (τ k) +
      ∑ i : Fin (N k), if τ k i.castSucc ≤ t ∧ t < τ k i.succ then
        (f (min (τ k i.succ) t) - f (min (τ k i.castSucc) t)) ^ 2 else 0 := by
    rw [covariationSum_self, covariationSum_self, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have hle : τ k i.castSucc ≤ τ k i.succ := hτ_mono k (Fin.castSucc_le_succ i)
    rcases le_or_gt (τ k i.succ) t with h₁ | h₁
    · simp [min_eq_left h₁, min_eq_left (hle.trans h₁),
        show ¬ (τ k i.castSucc ≤ t ∧ t < τ k i.succ) from fun hc ↦ not_lt_of_ge h₁ hc.2]
    · rcases le_or_gt (τ k i.castSucc) t with h₂ | h₂
      · simp only [h₂, h₁, and_self, ↓reduceIte]; exact le_add_of_nonneg_left (sq_nonneg _)
      · simp [min_eq_right h₁.le, min_eq_right h₂.le, sq_nonneg,
          show ¬ (τ k i.castSucc ≤ t ∧ t < τ k i.succ) from fun hc ↦ not_lt_of_ge hc.1 h₂]
  exact hstrad.trans (add_le_add_right
    (sum_straddle_le (hτ_mono k) (hB_nn k) (fun i ↦ ⟨sq_nonneg _, hB_bd k i⟩) t) _)

/-- Clipped prefix quadratic variation `covariationSum A A (fun i ↦ min (τ k i) t)` converges to `0`
for $t \in [a, b]$ whenever `A` is continuous on `[a, b]` and `covariationSum A A (τ k) → 0`. -/
theorem tendsto_clipped_covariationSum_self_of_zero_quadVar (hA_cont : ContinuousOn A (Icc a b))
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    (hAA : Tendsto (fun k ↦ covariationSum A A (τ k)) l (𝓝 0)) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun k ↦ covariationSum A A (fun i ↦ min (τ k i) t)) l (𝓝 0) := by
  obtain ⟨B, hB_lim, hB_le⟩ :=
    exists_clipped_self_bound hA_cont hτ_mono hτ_zero hτ_last hmesh hδ ht
  exact squeeze_zero (fun _ ↦ covariationSum_self_nonneg A _) hB_le
    (by simpa only [add_zero] using hAA.add hB_lim)

/-- Clipped prefix cross-covariation `covariationSum X A (fun i ↦ min (τ k i) t)` vanishes for
$t \in [a, b]$ whenever `HasPathwiseQuadVarAlong X V a b l τ`, `A` is continuous, and
`covariationSum A A (τ k) → 0`. -/
theorem HasPathwiseQuadVarAlong.tendsto_clipped_covariationSum_zero
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hA_cont : ContinuousOn A (Icc a b))
    (hAA : Tendsto (fun k ↦ covariationSum A A (τ k)) l (𝓝 0)) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun k ↦ covariationSum X A (fun i ↦ min (τ k i) t)) l (𝓝 0) := by
  have htot := hX.tendsto_covariationSum_self (ht.1.trans ht.2)
  obtain ⟨hX_cont, _, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ', hmesh, hδ⟩, _⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  obtain ⟨B, hB_lim, hB_le⟩ :=
    exists_clipped_self_bound hX_cont hτ_mono hτ_zero hτ_last hmesh hδ ht
  exact tendsto_zero_of_sq_le_mul (fun k ↦ (sq_covariationSum_le X A _).trans
    (mul_le_mul_of_nonneg_right (hB_le k) (covariationSum_self_nonneg A _))) (htot.add hB_lim)
    (tendsto_clipped_covariationSum_self_of_zero_quadVar hA_cont hτ_mono hτ_zero hτ_last
      hmesh hδ hAA ht)

/-- **Perturbation invariance of Föllmer pathwise quadratic variation**: if
`HasPathwiseQuadVarAlong X V a b l τ` ($a \le b$), `A` is continuous on `[a, b]`, and
`covariationSum A A (τ k) → 0`, then `HasPathwiseQuadVarAlong (X + A) V a b l τ`. -/
theorem HasPathwiseQuadVarAlong.add_of_tendsto_covariationSum_zero
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b) (hA_cont : ContinuousOn A (Icc a b))
    (hAA : Tendsto (fun k ↦ covariationSum A A (τ k)) l (𝓝 0)) :
    HasPathwiseQuadVarAlong (X + A) V a b l τ := by
  have htot := hX.tendsto_covariationSum_self hab
  obtain ⟨hX_cont, hV_cont, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ', hmesh, hδ⟩, hqv⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  rw [hasPathwiseQuadVarAlong_iff]
  refine ⟨hX_cont.add hA_cont, hV_cont, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ', hmesh, hδ⟩, fun h hh ↦ ?_⟩
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hcross := tendsto_zero_of_sq_le_mul
    (fun k ↦ sq_sum_abs_mul_le_covariationSum X A (τ k)) htot hAA
  have herr : Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
      (2 * (X (τ k i.succ) - X (τ k i.castSucc)) * (A (τ k i.succ) - A (τ k i.castSucc)) +
        (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2)) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using ((hcross.const_mul 2).add hAA).const_mul (max C 0))
    rw [Real.norm_eq_abs, covariationSum_self, mul_add, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have hCi : |h (τ k i.castSucc)| ≤ max C 0 :=
      (by simpa only [Real.norm_eq_abs] using hC _ (hmem k i.castSucc) :
        |h (τ k i.castSucc)| ≤ C).trans (le_max_left _ _)
    calc |h (τ k i.castSucc)| *
            |2 * (X (τ k i.succ) - X (τ k i.castSucc)) * (A (τ k i.succ) - A (τ k i.castSucc)) +
              (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2|
        ≤ max C 0 * (2 * (|X (τ k i.succ) - X (τ k i.castSucc)| *
            |A (τ k i.succ) - A (τ k i.castSucc)|) +
              (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2) := by
          refine mul_le_mul hCi ((abs_add_le _ _).trans ?_) (abs_nonneg _) (le_max_right _ _)
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sq, mul_assoc]
      _ = _ := by ring
  have hsplit (k : κ) : (∑ i : Fin (N k), h (τ k i.castSucc) *
        ((X + A) (τ k i.succ) - (X + A) (τ k i.castSucc)) ^ 2) =
      (∑ i : Fin (N k), h (τ k i.castSucc) * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) +
      (∑ i : Fin (N k), h (τ k i.castSucc) *
        (2 * (X (τ k i.succ) - X (τ k i.castSucc)) * (A (τ k i.succ) - A (τ k i.castSucc)) +
          (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring
  simp_rw [hsplit]; simpa only [add_zero] using (hqv h hh).add herr

/-- Perturbation invariance of `HasPathwiseQuadVarAlong` under adding any $\gamma$-Hölder path `A`
on `[a, b]` with $\gamma > 1 / 2$. -/
theorem HasPathwiseQuadVarAlong.add_of_holder {γ C : ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b) (hγ : 1 / 2 < γ) (hC : 0 ≤ C)
    (hA : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |A v - A u| ≤ C * |v - u| ^ γ) :
    HasPathwiseQuadVarAlong (X + A) V a b l τ := by
  obtain ⟨_, _, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ', hmesh, hδ⟩, _⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  exact HasPathwiseQuadVarAlong.add_of_tendsto_covariationSum_zero hX hab
    (continuousOn_of_holder_bound (by linarith) hC hA)
    (tendsto_covariationSum_self_of_holder hγ hA hτ_mono hτ_zero hτ_last hmesh hδ)

/-- `HolderOnWith` companion to `HasPathwiseQuadVarAlong.add_of_holder`. -/
theorem HasPathwiseQuadVarAlong.add_of_holderOnWith {γ C : ℝ≥0}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    (hγ : (1 / 2 : ℝ) < (γ : ℝ)) (hA : HolderOnWith C γ A (Icc a b)) :
    HasPathwiseQuadVarAlong (X + A) V a b l τ :=
  HasPathwiseQuadVarAlong.add_of_holder hX hab hγ C.coe_nonneg (holderOnWith_abs_sub_le hA)
end IntervalPerturbation
end PerturbationInvariance

section MidpointConvergenceAndChainRule
variable {a b s t β γ C_Y C_X δ : ℝ} {Y X F : ℝ → ℝ} {κ : Type*} {l : Filter κ} {m : κ → ℕ}
  {π_k : ∀ k, Fin (m k + 1) → ℝ} {δ_k : κ → ℝ}
/-- Uniform mesh comparison `|midpointRiemannSum Y X π - leftItoSum Y X π| ≤
2 ^ (-β) * C_Y * C_X * (t - s) * δ ^ (β + γ - 1)` when $\beta > 0$ and $\beta + \gamma > 1$. -/
theorem abs_midpointRiemannSum_sub_leftItoSum_le {n : ℕ} {π : Fin (n + 1) → ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hβ : 0 < β) (hβγ : 1 < β + γ)
    (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    (hmono : Monotone π) (h0 : π 0 = s) (hlast : π (Fin.last n) = t)
    (hmesh : ∀ i : Fin n, π i.succ - π i.castSucc ≤ δ) :
    |midpointRiemannSum Y X π - leftItoSum Y X π| ≤
      (2 : ℝ) ^ (-β) * C_Y * C_X * (t - s) * δ ^ (β + γ - 1) := by
  have hsub : Icc s t ⊆ Icc a b := (convex_Icc a b).ordConnected.out hs ht
  have hmem (j : Fin (n + 1)) : π j ∈ Icc a b :=
    hsub ⟨h0 ▸ hmono (Fin.zero_le j), hlast ▸ hmono (Fin.le_last j)⟩
  rw [midpointRiemannSum_def, leftItoSum_def, ← sum_sub_distrib]
  have hterm (i : Fin n) :
      |Y ((π i.castSucc + π i.succ) / 2) * (X (π i.succ) - X (π i.castSucc)) -
        Y (π i.castSucc) * (X (π i.succ) - X (π i.castSucc))| ≤
      (2 : ℝ) ^ (-β) * C_Y * C_X * (π i.succ - π i.castSucc) * δ ^ (β + γ - 1) := by
    set u_i : ℝ := π i.castSucc; set v_i : ℝ := π i.succ
    set m_i : ℝ := (u_i + v_i) / 2; set dt : ℝ := v_i - u_i
    have hdt_nn : 0 ≤ dt := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
    have hu_mem : u_i ∈ Icc a b := hmem i.castSucc; have hv_mem : v_i ∈ Icc a b := hmem i.succ
    have hm_mem : m_i ∈ Icc a b := ⟨by dsimp [m_i]; linarith [hu_mem.1, hv_mem.1],
      by dsimp [m_i]; linarith [hu_mem.2, hv_mem.2]⟩
    have hY_i : |Y m_i - Y u_i| ≤ C_Y * ((2 : ℝ) ^ (-β) * dt ^ β) := by
      refine (hY hu_mem hm_mem).trans_eq ?_
      rw [show m_i - u_i = (2 : ℝ)⁻¹ * dt by dsimp [m_i, dt]; ring,
        abs_of_nonneg (mul_nonneg (by positivity) hdt_nn), Real.mul_rpow (by positivity) hdt_nn,
        ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two, neg_one_mul]
    have hX_i : |X v_i - X u_i| ≤ C_X * dt ^ γ := by
      simpa only [dt, abs_of_nonneg hdt_nn] using hX hu_mem hv_mem
    have hβγ1 : 0 < β + γ - 1 := by linarith
    have hrpow : dt ^ β * dt ^ γ ≤ dt * δ ^ (β + γ - 1) := by
      rcases eq_or_lt_of_le hdt_nn with hdt0 | hdt_pos
      · rw [← hdt0, Real.zero_rpow hβ.ne', zero_mul, zero_mul]
      · conv_lhs => rw [← Real.rpow_add hdt_pos, show β + γ = 1 + (β + γ - 1) by ring]
        rw [Real.rpow_add hdt_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdt_nn (hmesh i) hβγ1.le) hdt_nn
    rw [← sub_mul, abs_mul]
    calc |Y m_i - Y u_i| * |X v_i - X u_i|
        ≤ (C_Y * ((2 : ℝ) ^ (-β) * dt ^ β)) * (C_X * dt ^ γ) :=
          mul_le_mul hY_i hX_i (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-β) * C_Y * C_X * (dt ^ β * dt ^ γ) := by ring
      _ ≤ (2 : ℝ) ^ (-β) * C_Y * C_X * (dt * δ ^ (β + γ - 1)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (2 : ℝ) ^ (-β) * C_Y * C_X * dt * δ ^ (β + γ - 1) := by ring
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hterm i)).trans_eq
    (by rw [← sum_mul, ← mul_sum, Fin.sum_univ_succ_sub_castSucc, hlast, h0])

/-- Convergence of `leftItoSum Y X (π_k k)` to `scalarYoungIntegral Y X s t` along any
vanishing-mesh monotone partition family of `[s, t] ⊆ [a, b]` when $\beta + \gamma > 1$. -/
theorem tendsto_leftItoSum_scalarYoungIntegral (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hβ : 0 < β) (hγ : 0 < γ) (hβγ : 1 < β + γ) (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    (hmono : ∀ k, Monotone (π_k k)) (h0 : ∀ k, π_k k 0 = s)
    (hlast : ∀ k, π_k k (Fin.last (m k)) = t)
    (hmesh : ∀ k (i : Fin (m k)), π_k k i.succ - π_k k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum Y X (π_k k)) l (𝓝 (scalarYoungIntegral Y X s t)) := by
  simp_rw [leftItoSum_eq_partitionGermSum_youngGerm, scalarYoungIntegral_apply,
    RoughPath.youngIntegral_apply]
  refine RoughPath.tendsto_partitionGermSum_sewingMap
    (RoughPath.isControlOn_timeControl (Icc a b)) RoughPath.continuous_timeControl.continuousOn
    hβγ (mul_nonneg hCY hCX)
    (fun _ _ _ ↦ coboundary_scalar_youngGerm_le hβ.le hγ.le hCY hCX hY hX)
    hs ht hst hmono h0 hlast fun ε hε ↦ ?_
  filter_upwards [hδ.eventually (Iio_mem_nhds hε)] with k hk i; exact (hmesh k i).trans hk.le

/-- Convergence of `midpointRiemannSum Y X (π_k k)` to `scalarYoungIntegral Y X s t` along any
vanishing-mesh monotone partition family of `[s, t] ⊆ [a, b]` when $\beta + \gamma > 1$. -/
theorem tendsto_midpointRiemannSum_scalarYoungIntegral (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hβ : 0 < β) (hγ : 0 < γ) (hβγ : 1 < β + γ) (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    (hmono : ∀ k, Monotone (π_k k)) (h0 : ∀ k, π_k k 0 = s)
    (hlast : ∀ k, π_k k (Fin.last (m k)) = t)
    (hmesh : ∀ k (i : Fin (m k)), π_k k i.succ - π_k k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) :
    Tendsto (fun k ↦ midpointRiemannSum Y X (π_k k)) l (𝓝 (scalarYoungIntegral Y X s t)) := by
  have hleft := tendsto_leftItoSum_scalarYoungIntegral hs ht hst hβ hγ hβγ hCY hCX hY hX
    hmono h0 hlast hmesh hδ
  let K : ℝ := (2 : ℝ) ^ (-β) * C_Y * C_X * (t - s)
  have hK0 : Tendsto (fun k ↦ K * max (δ_k k) 0 ^ (β + γ - 1)) l (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_max_zero_rpow (by linarith : 0 < β + γ - 1) hδ).const_mul K
  have herr : Tendsto (fun k ↦ midpointRiemannSum Y X (π_k k) - leftItoSum Y X (π_k k)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs]; exact abs_midpointRiemannSum_sub_leftItoSum_le hs ht hβ hβγ hCY hCX
        hY hX (hmono k) (h0 k) (hlast k) fun i ↦ (hmesh k i).trans (le_max_left _ _)) hK0
  simpa only [zero_add, sub_add_cancel] using herr.add hleft

/-- `HolderOnWith` companion to `tendsto_leftItoSum_scalarYoungIntegral`. -/
theorem tendsto_leftItoSum_scalarYoungIntegral_of_holderOnWith {β' γ' C_Y' C_X' : ℝ≥0}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hβ : 0 < β') (hγ : 0 < γ')
    (hβγ : 1 < (β' : ℝ) + (γ' : ℝ)) (hY : HolderOnWith C_Y' β' Y (Icc a b))
    (hX : HolderOnWith C_X' γ' X (Icc a b)) (hmono : ∀ k, Monotone (π_k k))
    (h0 : ∀ k, π_k k 0 = s) (hlast : ∀ k, π_k k (Fin.last (m k)) = t)
    (hmesh : ∀ k (i : Fin (m k)), π_k k i.succ - π_k k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum Y X (π_k k)) l (𝓝 (scalarYoungIntegral Y X s t)) :=
  tendsto_leftItoSum_scalarYoungIntegral hs ht hst (NNReal.coe_pos.mpr hβ) (NNReal.coe_pos.mpr hγ)
    hβγ C_Y'.coe_nonneg C_X'.coe_nonneg (holderOnWith_abs_sub_le hY) (holderOnWith_abs_sub_le hX)
    hmono h0 hlast hmesh hδ

/-- `HolderOnWith` companion to `tendsto_midpointRiemannSum_scalarYoungIntegral`. -/
theorem tendsto_midpointRiemannSum_scalarYoungIntegral_of_holderOnWith {β' γ' C_Y' C_X' : ℝ≥0}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hβ : 0 < β') (hγ : 0 < γ')
    (hβγ : 1 < (β' : ℝ) + (γ' : ℝ)) (hY : HolderOnWith C_Y' β' Y (Icc a b))
    (hX : HolderOnWith C_X' γ' X (Icc a b)) (hmono : ∀ k, Monotone (π_k k))
    (h0 : ∀ k, π_k k 0 = s) (hlast : ∀ k, π_k k (Fin.last (m k)) = t)
    (hmesh : ∀ k (i : Fin (m k)), π_k k i.succ - π_k k i.castSucc ≤ δ_k k)
    (hδ : Tendsto δ_k l (𝓝 0)) :
    Tendsto (fun k ↦ midpointRiemannSum Y X (π_k k)) l (𝓝 (scalarYoungIntegral Y X s t)) :=
  tendsto_midpointRiemannSum_scalarYoungIntegral hs ht hst (NNReal.coe_pos.mpr hβ)
    (NNReal.coe_pos.mpr hγ) hβγ C_Y'.coe_nonneg C_X'.coe_nonneg
    (holderOnWith_abs_sub_le hY) (holderOnWith_abs_sub_le hX) hmono h0 hlast hmesh hδ

private lemma lipschitz_deriv_on_Icc (hF : ContDiff ℝ 2 F) (c d : ℝ) :
    ∃ L ≥ 0, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |deriv F y - deriv F x| ≤ L * |y - x| := by
  have hF' : ContDiff ℝ 1 (deriv F) := (show ContDiff ℝ ((1 : ℕ) + 1) F from hF).deriv'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hF'.continuous_deriv_one.continuousOn (s := Icc c d)
  let L : ℝ := max M 0
  have hmvt : ∀ ⦃p q : ℝ⦄, p ∈ Icc c d → q ∈ Icc c d → p < q →
      |deriv F q - deriv F p| ≤ L * (q - p) := fun p q hp hq hpq ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv F) hpq
      hF'.continuous.continuousOn hF.differentiable_deriv_two.differentiableOn
    have hξ_bd : |deriv (deriv F) ξ| ≤ L :=
      (by simpa only [Real.norm_eq_abs] using hM ξ ⟨hp.1.trans hξ.1.le, hξ.2.le.trans hq.2⟩ :
        |deriv (deriv F) ξ| ≤ M).trans (le_max_left _ _)
    rw [show deriv F q - deriv F p = deriv (deriv F) ξ * (q - p) by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.ne')], abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hpq.le)]
    exact mul_le_mul_of_nonneg_right hξ_bd (sub_nonneg.mpr hpq.le)
  refine ⟨L, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy.le)] using hmvt hx hy hxy
  · simp
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx.le)]; exact hmvt hy hx hyx

/-- **Smooth first-order Young chain rule**: for $F \in C^2(\mathbb{R})$ and $\gamma$-Hölder `X` on
`[a, b]` with $\gamma > 1 / 2$, $\int_s^t F'(X_u)\,\mathrm{d}X_u = F(X_t) - F(X_s)$ for
$s, t \in [a, b]$. -/
theorem scalarYoungIntegral_deriv_comp (hF : ContDiff ℝ 2 F) (hγ : 1 / 2 < γ) (hCX : 0 ≤ C_X)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral (fun u ↦ deriv F (X u)) X s t = F (X t) - F (X s) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_of_holder_bound hγ0 hCX hX)
  have hX_mem (u : ℝ) (hu : u ∈ Icc a b) : X u ∈ Icc (-|R|) |R| :=
    abs_le.mp ((by simpa only [Real.norm_eq_abs] using hR u hu : |X u| ≤ R).trans (le_abs_self R))
  obtain ⟨L, hL0, hLip⟩ := lipschitz_deriv_on_Icc hF (-|R|) |R|
  have hdFX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      |deriv F (X v) - deriv F (X u)| ≤ (L * C_X) * |v - u| ^ γ := fun u v hu hv ↦
    (hLip (X u) (hX_mem u hu) (X v) (hX_mem v hv)).trans
      ((mul_le_mul_of_nonneg_left (hX hu hv) hL0).trans_eq (by ring))
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      scalarYoungIntegral (fun u ↦ deriv F (X u)) X p q = F (X q) - F (X p) :=
    fun p q hp hq hpq ↦ by
      have hsub : Icc p q ⊆ Icc a b := (convex_Icc a b).ordConnected.out hp hq
      have hδ : Tendsto (fun n : ℕ ↦ (q - p) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have hito := (hasPathwiseQuadVarAlong_const_zero_of_holder (a := p) (b := q) hγ hCX
        (fun _ _ hu hv ↦ hX (hsub hu) (hsub hv)) (fun n ↦ RoughPath.monotone_dyadicInterpNode n hpq)
        (fun n ↦ RoughPath.dyadicInterpNode_zero n p q)
        (fun n ↦ RoughPath.dyadicInterpNode_last n p q)
        (fun n i ↦ (RoughPath.dyadicInterpNode_succ_sub_castSucc n p q i).le)
        hδ).tendsto_leftItoSum_comp hpq hF
      rw [StieltjesFunction.measure_const, Measure.restrict_zero, integral_zero_measure, mul_zero,
        sub_zero] at hito
      exact tendsto_nhds_unique (tendsto_leftItoSum_scalarYoungIntegral hp hq hpq hγ0 hγ0
        (by linarith) (mul_nonneg hL0 hCX) hCX hdFX hX
        (fun n ↦ RoughPath.monotone_dyadicInterpNode n hpq)
        (fun n ↦ RoughPath.dyadicInterpNode_zero n p q)
        (fun n ↦ RoughPath.dyadicInterpNode_last n p q)
        (fun n i ↦ (RoughPath.dyadicInterpNode_succ_sub_castSucc n p q i).le) hδ) hito
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [scalarYoungIntegral_swap _ X t s, hle ht hs hts.le]; ring

/-- `HolderOnWith` companion to `scalarYoungIntegral_deriv_comp`. -/
theorem scalarYoungIntegral_deriv_comp_of_holderOnWith {γ' C_X' : ℝ≥0}
    (hF : ContDiff ℝ 2 F) (hγ : (1 / 2 : ℝ) < (γ' : ℝ)) (hX : HolderOnWith C_X' γ' X (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral (fun u ↦ deriv F (X u)) X s t = F (X t) - F (X s) :=
  scalarYoungIntegral_deriv_comp hF hγ C_X'.coe_nonneg (holderOnWith_abs_sub_le hX) hs ht
end MidpointConvergenceAndChainRule

section YoungSubstitution
variable {a b β γ δ C_X C_Y C_Z : ℝ} {X Y Z : ℝ → ℝ}
private lemma abs_sub_rpow_le_mul_rpow {α κ u v : ℝ} (hκ : 0 < κ) (hκα : κ ≤ α)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : |v - u| ^ α ≤ (b - a) ^ (α - κ) * |v - u| ^ κ := by
  have hvu_le : |v - u| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hv.2, hu.1],
    by linarith [hu.2, hv.1]⟩
  rcases eq_or_lt_of_le (abs_nonneg (v - u)) with h0 | hpos
  · rw [← h0, Real.zero_rpow (hκ.trans_le hκα).ne', Real.zero_rpow hκ.ne', mul_zero]
  · conv_lhs => rw [show α = (α - κ) + κ by ring]
    rw [Real.rpow_add hpos]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hvu_le (sub_nonneg.mpr hκα))
      (Real.rpow_nonneg hpos.le _)

private lemma abs_le_abs_left_add_rpow {α C : ℝ} {f : ℝ → ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hf : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |f v - f u| ≤ C * |v - u| ^ α)
    {p : ℝ} (hp : p ∈ Icc a b) : |f p| ≤ |f a| + C * (b - a) ^ α := by
  have h1 : |f p| ≤ |f a| + |f p - f a| := by
    simpa only [add_sub_cancel] using abs_add_le (f a) (f p - f a)
  refine h1.trans (add_le_add_right ((hf ⟨le_rfl, hp.1.trans hp.2⟩ hp).trans ?_) _)
  rw [abs_of_nonneg (sub_nonneg.mpr hp.1)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr hp.1) (by linarith [hp.2]) hα) hC

/-- Explicit $\gamma$-Hölder regularity of $u \mapsto \int_a^u Y_r\,\mathrm{d}X_r$ on `[a, b]` when
$\beta, \gamma > 0$ and $\beta + \gamma > 1$. -/
theorem holder_indefinite_scalarYoungIntegral (hab : a ≤ b) (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : 1 < β + γ) (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ) :
    0 ≤ (|Y a| + C_Y * (b - a) ^ β) * C_X +
        (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - β - γ))) * (b - a) ^ β ∧
      ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
        |scalarYoungIntegral Y X a v - scalarYoungIntegral Y X a u| ≤
          ((|Y a| + C_Y * (b - a) ^ β) * C_X +
            (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - β - γ))) * (b - a) ^ β) * |v - u| ^ γ := by
  have h1m : 0 < 1 - (2 : ℝ) ^ (1 - β - γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine ⟨by positivity, ?_⟩
  have hord : ∀ ⦃p q : ℝ⦄, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      |scalarYoungIntegral Y X a q - scalarYoungIntegral Y X a p| ≤
        ((|Y a| + C_Y * (b - a) ^ β) * C_X +
          (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - β - γ))) * (b - a) ^ β) * (q - p) ^ γ :=
    fun p q hp hq hpq ↦ by
      have hdiff : scalarYoungIntegral Y X a q - scalarYoungIntegral Y X a p =
          scalarYoungIntegral Y X p q := by
        linarith [scalarYoungIntegral_add_adjacent hβ hγ hβγ hCY hCX hY hX ⟨le_rfl, hab⟩ hp hq]
      have hqp_βγ : (q - p) ^ (β + γ) ≤ (b - a) ^ β * (q - p) ^ γ := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hpq), add_sub_cancel_right] using
          abs_sub_rpow_le_mul_rpow hγ (by linarith : γ ≤ β + γ) hp hq
      rw [hdiff]
      exact (abs_scalarYoungIntegral_le hβ hγ hβγ hCY hCX hY hX hp hq hpq).trans
        ((add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_le_abs_left_add_rpow hβ.le hCY hY hp) hCX)
          (Real.rpow_nonneg (sub_nonneg.mpr hpq) _))
          (mul_le_mul_of_nonneg_left hqp_βγ (by positivity))).trans_eq (by ring))
  intro u v hu hv; rcases le_total u v with huv | hvu
  · simpa only [abs_of_nonneg (sub_nonneg.mpr huv)] using hord hu hv huv
  · rw [abs_sub_comm, abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]; exact hord hv hu hvu

/-- `HolderOnWith` companion to `holder_indefinite_scalarYoungIntegral`. -/
theorem holderOnWith_indefinite_scalarYoungIntegral {β' γ' C_Y' C_X' : ℝ≥0} (hab : a ≤ b)
    (hβ : 0 < β') (hγ : 0 < γ') (hβγ : 1 < (β' : ℝ) + (γ' : ℝ))
    (hY : HolderOnWith C_Y' β' Y (Icc a b)) (hX : HolderOnWith C_X' γ' X (Icc a b)) :
    ∃ C_I : ℝ≥0, HolderOnWith C_I γ' (fun u ↦ scalarYoungIntegral Y X a u) (Icc a b) := by
  obtain ⟨hC0, hbd⟩ := holder_indefinite_scalarYoungIntegral hab
    (NNReal.coe_pos.mpr hβ) (NNReal.coe_pos.mpr hγ) hβγ C_Y'.coe_nonneg C_X'.coe_nonneg
    (holderOnWith_abs_sub_le hY) (holderOnWith_abs_sub_le hX)
  let C₀ : ℝ := (|Y a| + (C_Y' : ℝ) * (b - a) ^ (β' : ℝ)) * (C_X' : ℝ) +
    ((C_Y' : ℝ) * (C_X' : ℝ) / (1 - (2 : ℝ) ^ (1 - (β' : ℝ) - (γ' : ℝ)))) * (b - a) ^ (β' : ℝ)
  refine ⟨Real.toNNReal C₀, HolderOnWith.of_dist_le fun _ hv _ hu ↦ ?_⟩
  simpa only [Real.dist_eq, Real.coe_toNNReal C₀ hC0] using hbd hu hv

/-- Continuity of $u \mapsto \int_a^u Y_r\,\mathrm{d}X_r$ on `[a, b]` when $\beta + \gamma > 1$. -/
theorem continuousOn_indefinite_scalarYoungIntegral (hβ : 0 < β) (hγ : 0 < γ) (hβγ : 1 < β + γ)
    (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ) :
    ContinuousOn (fun u ↦ scalarYoungIntegral Y X a u) (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨hC0, hbd⟩ := holder_indefinite_scalarYoungIntegral hab hβ hγ hβγ hCY hCX hY hX
    exact continuousOn_of_holder_bound hγ hC0 hbd
  · rw [Icc_eq_empty_of_lt hba]; exact continuousOn_empty _

/-- Explicit $\min(\beta, \delta)$-Hölder bound for `u ↦ Z u * Y u` on `[a, b]`. -/
theorem holder_mul_on_Icc (hab : a ≤ b) (hβ : 0 < β) (hδ : 0 < δ) (hCZ : 0 ≤ C_Z) (hCY : 0 ≤ C_Y)
    (hZ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Z v - Z u| ≤ C_Z * |v - u| ^ δ)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β) :
    0 ≤ C_Z * (|Y a| + C_Y * (b - a) ^ β) * (b - a) ^ (δ - min β δ) +
        (|Z a| + C_Z * (b - a) ^ δ) * C_Y * (b - a) ^ (β - min β δ) ∧
      ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
        |Z v * Y v - Z u * Y u| ≤
          (C_Z * (|Y a| + C_Y * (b - a) ^ β) * (b - a) ^ (δ - min β δ) +
            (|Z a| + C_Z * (b - a) ^ δ) * C_Y * (b - a) ^ (β - min β δ)) *
            |v - u| ^ min β δ := by
  have hκ : 0 < min β δ := lt_min hβ hδ
  refine ⟨by positivity, fun u v hu hv ↦ ?_⟩
  have h1 : |(Z v - Z u) * Y v| ≤
      C_Z * (|Y a| + C_Y * (b - a) ^ β) * (b - a) ^ (δ - min β δ) * |v - u| ^ min β δ := by
    rw [abs_mul]
    exact ((mul_le_mul (hZ hu hv) (abs_le_abs_left_add_rpow hβ.le hCY hY hv) (abs_nonneg _)
      (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_sub_rpow_le_mul_rpow hκ (min_le_right β δ) hu hv) hCZ)
      (by positivity))).trans_eq (by ring)
  have h2 : |Z u * (Y v - Y u)| ≤
      (|Z a| + C_Z * (b - a) ^ δ) * C_Y * (b - a) ^ (β - min β δ) * |v - u| ^ min β δ := by
    rw [abs_mul]
    exact ((mul_le_mul (abs_le_abs_left_add_rpow hδ.le hCZ hZ hu) (hY hu hv) (abs_nonneg _)
      (by positivity)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_sub_rpow_le_mul_rpow hκ (min_le_left β δ) hu hv) hCY)
      (by positivity))).trans_eq (by ring)
  rw [show Z v * Y v - Z u * Y u = (Z v - Z u) * Y v + Z u * (Y v - Y u) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- `HolderOnWith` companion to `holder_mul_on_Icc`. -/
theorem holderOnWith_mul_on_Icc {β' δ' C_Z' C_Y' : ℝ≥0} (hab : a ≤ b) (hβ : 0 < β') (hδ : 0 < δ')
    (hZ : HolderOnWith C_Z' δ' Z (Icc a b)) (hY : HolderOnWith C_Y' β' Y (Icc a b)) :
    ∃ C_ZY : ℝ≥0, HolderOnWith C_ZY (min β' δ') (fun u ↦ Z u * Y u) (Icc a b) := by
  obtain ⟨hC0, hbd⟩ := holder_mul_on_Icc hab (NNReal.coe_pos.mpr hβ) (NNReal.coe_pos.mpr hδ)
    C_Z'.coe_nonneg C_Y'.coe_nonneg (holderOnWith_abs_sub_le hZ) (holderOnWith_abs_sub_le hY)
  let C₀ : ℝ := (C_Z' : ℝ) * (|Y a| + (C_Y' : ℝ) * (b - a) ^ (β' : ℝ)) *
      (b - a) ^ ((δ' : ℝ) - min (β' : ℝ) (δ' : ℝ)) +
    (|Z a| + (C_Z' : ℝ) * (b - a) ^ (δ' : ℝ)) * (C_Y' : ℝ) *
      (b - a) ^ ((β' : ℝ) - min (β' : ℝ) (δ' : ℝ))
  refine ⟨Real.toNNReal C₀, HolderOnWith.of_dist_le fun _ hv _ hu ↦ ?_⟩
  simpa only [Real.dist_eq, Real.coe_toNNReal C₀ hC0, NNReal.coe_min] using hbd hu hv

/-- **Young substitution (associativity)**: $\int_s^t Z_u\,\mathrm{d}(\int_a^\bullet Y_v\,
\mathrm{d}X_v)_u = \int_s^t Z_u Y_u\,\mathrm{d}X_u$ for $s, t \in [a, b]$. -/
theorem scalarYoungIntegral_indefinite_eq_mul (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hβγ : 1 < β + γ) (hδγ : 1 < δ + γ) (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y) (hCZ : 0 ≤ C_Z)
    (hX : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |X v - X u| ≤ C_X * |v - u| ^ γ)
    (hY : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Y v - Y u| ≤ C_Y * |v - u| ^ β)
    (hZ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → |Z v - Z u| ≤ C_Z * |v - u| ^ δ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral Z (fun u ↦ scalarYoungIntegral Y X a u) s t =
      scalarYoungIntegral (fun u ↦ Z u * Y u) X s t := by
  have hab : a ≤ b := hs.1.trans hs.2
  set I_Y : ℝ → ℝ := fun u ↦ scalarYoungIntegral Y X a u; set κ : ℝ := min β δ
  have hκ : 0 < κ := lt_min hβ hδ
  have hκγ : 1 < κ + γ := by dsimp [κ]; rcases min_cases β δ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  set C_I : ℝ := (|Y a| + C_Y * (b - a) ^ β) * C_X +
    (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - β - γ))) * (b - a) ^ β
  set C_ZY : ℝ := C_Z * (|Y a| + C_Y * (b - a) ^ β) * (b - a) ^ (δ - min β δ) +
    (|Z a| + C_Z * (b - a) ^ δ) * C_Y * (b - a) ^ (β - min β δ)
  obtain ⟨hCI, hI_Y⟩ := holder_indefinite_scalarYoungIntegral hab hβ hγ hβγ hCY hCX hY hX
  obtain ⟨hCZY, hZY⟩ := holder_mul_on_Icc hab hβ hδ hCZ hCY hZ hY
  let J₁ : ℝ × ℝ → ℝ := fun pq ↦ scalarYoungIntegral Z I_Y pq.1 pq.2
  let J₂ : ℝ × ℝ → ℝ := fun pq ↦ scalarYoungIntegral (fun u ↦ Z u * Y u) X pq.1 pq.2
  let Ξ : ℝ × ℝ → ℝ := fun pq ↦ (Z pq.1 * Y pq.1) * (X pq.2 - X pq.1)
  have hJ₁_ord : RoughPath.IsOrderedAdditiveOn J₁ (Icc a b) := fun p u q hp hu hq _ _ ↦
    (scalarYoungIntegral_add_adjacent hδ hγ hδγ hCZ hCI hZ hI_Y hp hu hq).symm
  have hJ₂_ord : RoughPath.IsOrderedAdditiveOn J₂ (Icc a b) := fun p u q hp hu hq _ _ ↦
    (scalarYoungIntegral_add_adjacent hκ hγ hκγ hCZY hCX hZY hX hp hu hq).symm
  let K₁ : ℝ := C_Z * C_I / (1 - (2 : ℝ) ^ (1 - δ - γ))
  let K_YX : ℝ := C_Y * C_X / (1 - (2 : ℝ) ^ (1 - β - γ))
  let K₂ : ℝ := C_ZY * C_X / (1 - (2 : ℝ) ^ (1 - κ - γ))
  let M_Z : ℝ := |Z a| + C_Z * (b - a) ^ δ
  have h1m_δγ : 0 < 1 - (2 : ℝ) ^ (1 - δ - γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have h1m_βγ : 0 < 1 - (2 : ℝ) ^ (1 - β - γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hord_eq : ∀ ⦃p q : ℝ⦄, p ∈ Icc a b → q ∈ Icc a b → p ≤ q → J₁ (p, q) = J₂ (p, q) := by
    refine RoughPath.eq_of_isOrderedAdditiveOn_of_continuousOn_control (Ξ := Ξ)
      (RoughPath.isControlOn_timeControl (Icc a b)) RoughPath.continuous_timeControl.continuousOn
      hκγ hJ₁_ord hJ₂_ord (C₁ := K₁ * (b - a) ^ (δ - κ) + M_Z * K_YX * (b - a) ^ (β - κ))
      (C₂ := K₂) (fun p q hp hq hpq ↦ ?_) (fun p q hp hq hpq ↦ ?_)
    · rw [Real.norm_eq_abs, RoughPath.timeControl_of_le hpq]
      have hIY : I_Y q - I_Y p = scalarYoungIntegral Y X p q := by
        dsimp [I_Y]
        linarith [scalarYoungIntegral_add_adjacent hβ hγ hβγ hCY hCX hY hX ⟨le_rfl, hab⟩ hp hq]
      have hr₁ : (q - p) ^ (δ + γ) ≤ (b - a) ^ (δ - κ) * (q - p) ^ (κ + γ) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hpq), show δ + γ - (κ + γ) = δ - κ by ring] using
          abs_sub_rpow_le_mul_rpow (by linarith : 0 < κ + γ)
            (add_le_add_left (min_le_right β δ) γ) hp hq
      have hr₂ : (q - p) ^ (β + γ) ≤ (b - a) ^ (β - κ) * (q - p) ^ (κ + γ) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hpq), show β + γ - (κ + γ) = β - κ by ring] using
          abs_sub_rpow_le_mul_rpow (by linarith : 0 < κ + γ)
            (add_le_add_left (min_le_left β δ) γ) hp hq
      have hK₁0 : 0 ≤ K₁ := by positivity
      have hMZ0 : 0 ≤ M_Z := by positivity
      have hKYX0 : 0 ≤ K_YX := by positivity
      have hb₁ : |J₁ (p, q) - Z p * (I_Y q - I_Y p)| ≤
          K₁ * (b - a) ^ (δ - κ) * (q - p) ^ (κ + γ) :=
        (abs_scalarYoungIntegral_sub_mul_sub_le hδ hγ hδγ hCZ hCI hZ hI_Y hp hq hpq).trans
          ((mul_le_mul_of_nonneg_left hr₁ hK₁0).trans_eq (by dsimp [K₁]; ring))
      have hb₂ : |Z p * ((I_Y q - I_Y p) - Y p * (X q - X p))| ≤
          M_Z * K_YX * (b - a) ^ (β - κ) * (q - p) ^ (κ + γ) := by
        rw [hIY, abs_mul]
        exact ((mul_le_mul (abs_le_abs_left_add_rpow hδ.le hCZ hZ hp)
          (abs_scalarYoungIntegral_sub_mul_sub_le hβ hγ hβγ hCY hCX hY hX hp hq hpq)
          (abs_nonneg _) hMZ0).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr₂ hKYX0) hMZ0)).trans_eq (by ring)
      rw [show J₁ (p, q) - Ξ (p, q) = (J₁ (p, q) - Z p * (I_Y q - I_Y p)) +
        Z p * ((I_Y q - I_Y p) - Y p * (X q - X p)) by dsimp [Ξ]; ring]
      exact ((abs_add_le _ _).trans (add_le_add hb₁ hb₂)).trans_eq (by ring)
    · rw [Real.norm_eq_abs, RoughPath.timeControl_of_le hpq]
      exact abs_scalarYoungIntegral_sub_mul_sub_le hκ hγ hκγ hCZY hCX hZY hX hp hq hpq
  rcases le_or_gt s t with hst | hts
  · exact hord_eq hs ht hst
  · change J₁ (s, t) = J₂ (s, t); dsimp only [J₁, J₂]
    rw [scalarYoungIntegral_swap Z I_Y t s, scalarYoungIntegral_swap _ X t s]
    exact congrArg Neg.neg (hord_eq ht hs hts.le)

/-- `HolderOnWith` companion to `scalarYoungIntegral_indefinite_eq_mul`. -/
theorem scalarYoungIntegral_indefinite_eq_mul_of_holderOnWith {β' γ' δ' C_X' C_Y' C_Z' : ℝ≥0}
    (hβ : 0 < β') (hγ : 0 < γ') (hδ : 0 < δ')
    (hβγ : 1 < (β' : ℝ) + (γ' : ℝ)) (hδγ : 1 < (δ' : ℝ) + (γ' : ℝ))
    (hX : HolderOnWith C_X' γ' X (Icc a b)) (hY : HolderOnWith C_Y' β' Y (Icc a b))
    (hZ : HolderOnWith C_Z' δ' Z (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    scalarYoungIntegral Z (fun u ↦ scalarYoungIntegral Y X a u) s t =
      scalarYoungIntegral (fun u ↦ Z u * Y u) X s t :=
  scalarYoungIntegral_indefinite_eq_mul
    (NNReal.coe_pos.mpr hβ) (NNReal.coe_pos.mpr hγ) (NNReal.coe_pos.mpr hδ) hβγ hδγ
    C_X'.coe_nonneg C_Y'.coe_nonneg C_Z'.coe_nonneg
    (holderOnWith_abs_sub_le hX) (holderOnWith_abs_sub_le hY) (holderOnWith_abs_sub_le hZ) hs ht
end YoungSubstitution

section Witnesses
/-- Positive $(3 / 4)$-Hölder regularity of $x \mapsto x^{3 / 4}$ on $[0, 1]$. -/
theorem holderOnWith_rpow_three_quarters_unit :
    HolderOnWith 1 (3 / 4) (fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) (Icc 0 1) := by
  have hle : (3 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hnorm := (TauCeti.holderWith_norm_rpow (E := ℝ) hle).holderOnWith (Icc (0 : ℝ) 1)
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg hy.1, NNReal.coe_div,
    NNReal.coe_ofNat] using hnorm.dist_le hx hy

/-- **Positive persistent-regime witness ($\gamma = 3 / 4 > 1 / 2$)**: $x \mapsto x^{3 / 4}$ has
zero Föllmer pathwise quadratic variation along `uniformGrid 1` on `[0, 1]`. -/
theorem hasPathwiseQuadVarAlong_rpow_three_quarters_const_zero :
    HasPathwiseQuadVarAlong (fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) (StieltjesFunction.const ℝ 0) 0 1 atTop
      (uniformGrid 1) :=
  hasPathwiseQuadVarAlong_const_zero_of_holderOnWith (by push_cast; norm_num)
    holderOnWith_rpow_three_quarters_unit
    (monotone_uniformGrid zero_le_one) (uniformGrid_zero_index 1) (uniformGrid_last 1)
    (fun m i ↦ (uniformGrid_succ_sub_castSucc 1 m i).trans_le (one_div_pow (2 : ℝ) m).symm.le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- **Positive Young chain-rule witness**: $\int_0^1 x^{3 / 4}\,\mathrm{d}(x^{3 / 4}) = 1 / 2$
without any second-order Itô correction. -/
theorem scalarYoungIntegral_rpow_three_quarters_self_zero_one :
    scalarYoungIntegral (fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) (fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) 0 1 =
      1 / 2 := by
  let F : ℝ → ℝ := fun x ↦ x * x * (1 / 2)
  have hF : ContDiff ℝ 2 F := (contDiff_id.mul contDiff_id).mul contDiff_const
  have hderiv (y : ℝ) : deriv F y = y := by
    have hd : HasDerivAt F ((1 * y + y * 1) * (1 / 2)) y :=
      ((hasDerivAt_id y).mul (hasDerivAt_id y)).mul_const (1 / 2 : ℝ)
    rw [hd.deriv]; ring
  have hchain := scalarYoungIntegral_deriv_comp_of_holderOnWith hF (by push_cast; norm_num)
    holderOnWith_rpow_three_quarters_unit ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [hderiv, F] at hchain
  rw [hchain, Real.one_rpow, Real.zero_rpow (by norm_num)]; norm_num

/-- **Critical Brownian-threshold sharpness witness on `[0, 1]`**: there exists a continuous
trajectory `X : ℝ → ℝ` with unit Föllmer pathwise quadratic variation `StieltjesFunction.id` along
`uniformGrid 1` (failing zero quadratic variation `StieltjesFunction.const ℝ 0`, with left
Riemann–Itô self-sums converging to `(X 1 ^ 2 - X 0 ^ 2 - 1) / 2`). -/
theorem exists_hasPathwiseQuadVarAlong_id_not_const_zero :
    ∃ X : ℝ → ℝ,
      HasPathwiseQuadVarAlong X StieltjesFunction.id 0 1 atTop (uniformGrid 1) ∧
      ¬ HasPathwiseQuadVarAlong X (StieltjesFunction.const ℝ 0) 0 1 atTop (uniformGrid 1) ∧
      Tendsto (fun n ↦ leftItoSum X X (uniformGrid 1 n)) atTop
        (𝓝 ((X 1 ^ 2 - X 0 ^ 2 - 1) / 2)) := by
  obtain ⟨X, hX⟩ := exists_hasPathwiseQuadVarAlong_id_uniformGrid_one
  have h1 := hX.tendsto_covariationSum_self zero_le_one
  simp only [StieltjesFunction.id_apply, id_eq, sub_zero] at h1
  refine ⟨X, hX, fun hzero ↦ ?_, ?_⟩
  · have h0 := hzero.tendsto_covariationSum_self zero_le_one
    simp only [StieltjesFunction.const_apply, sub_self] at h0
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
  · refine ((tendsto_const_nhds.sub h1).div_const 2).congr fun n ↦ ?_
    rw [leftItoSum_self, uniformGrid_last, uniformGrid_zero_index]
end Witnesses

end PaperLib.ProbabilityTheory

end
