module

public import PaperLib.Analysis.TorusSobolev.SmoothCalculus
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Trigonometric Polynomial and Smooth Periodic Function Density on Scaled Tori

This module proves that smooth ($C^\infty$) periodic functions and finite real trigonometric
polynomials are dense in the Banach spaces `UnitAddTorus.ContDiffTorus d L r ℝ`
($C^r(\mathbb{T}^d_L; \mathbb{R})$) on the $d$-dimensional scaled torus `UnitAddTorus (Fin d)`
of period `L > 0`, under standard Lean axioms.

## Main declarations

* `UnitAddTorus.ContDiffTorus.exists_contDiff_top_near`,
  `UnitAddTorus.ContDiffTorus.dense_contDiff_top`: uniform $C^r$ approximation and density of
  $C^\infty$ periodic functions via normalized smooth bump mollification of the periodic lift.
* `UnitAddTorus.ContDiffTorus.trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.trigPolySubmodule_def`,
  `UnitAddTorus.ContDiffTorus.const_mem_trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.cosMode_mem_trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.sinMode_mem_trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.toLower_mem_trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.coordDeriv_mem_trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.laplacian_mem_trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.mul_mem_trigPolySubmodule`: submodule of finite real trigonometric
  polynomials and its stability under restriction, differentiation, Laplacian, and multiplication.
* `UnitAddTorus.ContDiffTorus.exists_trigPoly_near`,
  `UnitAddTorus.ContDiffTorus.dense_trigPolySubmodule`,
  `UnitAddTorus.ContDiffTorus.topologicalClosure_trigPolySubmodule_eq_top`: $C^r$ approximation
  and density of trigonometric polynomials via mollification and $C^r$-uniform Fourier convergence.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution NNReal

namespace UnitAddTorus

namespace ContDiffTorus

/-! ### 1. Smooth Periodic Mollification and $C^\infty$ Density -/

section SmoothMollification

private theorem uniformContinuous_of_periodic {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {F : (Fin d → ℝ) → Y} (hFc : Continuous F)
    (hFper : ∀ m : Fin d → ℤ, Function.Periodic F (fun i ↦ (m i : ℝ))) :
    UniformContinuous F := by
  have hu : UniformContinuousOn F (closedBall (0 : Fin d → ℝ) 2) :=
    (isCompact_closedBall (0 : Fin d → ℝ) 2).uniformContinuousOn_of_continuous hFc.continuousOn
  rw [Metric.uniformContinuous_iff]
  rw [Metric.uniformContinuousOn_iff] at hu
  intro ε hε
  obtain ⟨δ₀, hδ₀, hFδ⟩ := hu ε hε
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun {x y} hxy ↦ ?_⟩
  let m : Fin d → ℤ := fun i ↦ -⌊x i⌋
  let x' : Fin d → ℝ := x + fun i ↦ (m i : ℝ)
  let y' : Fin d → ℝ := y + fun i ↦ (m i : ℝ)
  have hx' : x' ∈ closedBall (0 : Fin d → ℝ) 2 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 : 0 ≤ x i - (⌊x i⌋ : ℝ) := Int.fract_nonneg (x i)
    have h2 : x i - (⌊x i⌋ : ℝ) < 1 := Int.fract_lt_one (x i)
    have hx'i : x' i = x i - (⌊x i⌋ : ℝ) := by
      simp [x', m, sub_eq_add_neg]
    rw [Real.norm_eq_abs, hx'i, abs_of_nonneg h1]
    linarith
  have hy' : y' ∈ closedBall (0 : Fin d → ℝ) 2 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hxi : ‖x' i‖ ≤ 1 := by
      have h1 : 0 ≤ x i - (⌊x i⌋ : ℝ) := Int.fract_nonneg (x i)
      have h2 : x i - (⌊x i⌋ : ℝ) < 1 := Int.fract_lt_one (x i)
      have hx'i : x' i = x i - (⌊x i⌋ : ℝ) := by
        simp [x', m, sub_eq_add_neg]
      rw [Real.norm_eq_abs, hx'i, abs_of_nonneg h1]
      exact h2.le
    have hyxi : ‖y' i - x' i‖ ≤ dist y x := by
      have hyx_eq : y' i - x' i = y i - x i := by
        simp only [x', y', Pi.add_apply]; ring
      rw [hyx_eq, ← dist_eq_norm]
      exact (norm_le_pi_norm (y - x) i).trans_eq (dist_eq_norm y x).symm
    have hyxd : dist y x < 1 / 2 := by
      rw [dist_comm]; exact hxy.trans_le (min_le_right _ _)
    calc
      ‖y' i‖ = ‖(y' i - x' i) + x' i‖ := by ring_nf
      _ ≤ ‖y' i - x' i‖ + ‖x' i‖ := norm_add_le _ _
      _ ≤ dist y x + 1 := add_le_add hyxi hxi
      _ ≤ 2 := by linarith
  have hdist : dist x' y' < δ₀ := by
    simpa only [x', y', dist_add_right] using hxy.trans_le (min_le_left _ _)
  rw [← hFper m x, ← hFper m y]
  exact hFδ x' hx' y' hy' hdist

private theorem uniformContinuous_iteratedFDeriv_torusLift {d : ℕ} {L : ℝ} (hL : L ≠ 0) {r : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContDiffTorus d L r E) {j : ℕ}
    (hj : j ≤ r) : UniformContinuous (iteratedFDeriv ℝ j (torusLift L f)) := by
  have hu1 : UniformContinuous (iteratedFDeriv ℝ j (torusLift 1 f)) :=
    uniformContinuous_of_periodic
      ((f.contDiff_torusLift_one hL).continuous_iteratedFDeriv (mod_cast hj))
      fun m ↦ by
        simpa only [one_mul] using
          (periodic_torusLift one_ne_zero (⇑f) m).iteratedFDeriv (𝕜 := ℝ) j
  have hL_eq : iteratedFDeriv ℝ j (torusLift L f) =
      fun x : Fin d → ℝ ↦ (L⁻¹ ^ j) • iteratedFDeriv ℝ j (torusLift 1 f) (L⁻¹ • x) := by
    ext x v
    have hfun : torusLift L (⇑f) = fun y ↦ torusLift 1 (⇑f) (L⁻¹ • y) :=
      funext (torusLift_eq_torusLift_one_smul L f)
    rw [hfun, TauCeti.iteratedFDeriv_comp_const_smul_apply]
  rw [hL_eq]
  exact (uniformContinuous_const_smul (L⁻¹ ^ j)).comp
    (hu1.comp (uniformContinuous_const_smul L⁻¹))

private theorem periodic_convolution_lsmul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → E) {c : Fin d → ℝ}
    (hu : Function.Periodic u c) :
    Function.Periodic (ρ ⋆[lsmul ℝ ℝ, volume] u) c := fun x ↦ by
  simp only [convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [show x + c - t = (x - t) + c by abel, hu (x - t)]

private theorem hasFDerivAt_convolution_of_integrable_of_bdd {d : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {ρ : (Fin d → ℝ) → ℝ} (hρ : Integrable ρ volume)
    {v : (Fin d → ℝ) → E₁} (hv : ContDiff ℝ 1 v) {M₀ M₁ : ℝ}
    (hM₀ : ∀ y, ‖v y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ v y‖ ≤ M₁)
    (L : ℝ →L[ℝ] E₁ →L[ℝ] E₂) (x₀ : Fin d → ℝ) :
    HasFDerivAt (ρ ⋆[L, volume] v) ((ρ ⋆[L.precompR (Fin d → ℝ), volume] fderiv ℝ v) x₀) x₀ := by
  have hdiff : ∀ x t, HasFDerivAt (fun x ↦ v (x - t)) (fderiv ℝ v (x - t)) x := fun x t ↦ by
    simpa [Function.comp_def] using
      ((hv.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x ↦ L.aestronglyMeasurable_comp₂ hρ.aestronglyMeasurable
      (hv.continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable)
    (convolutionExists_of_integrable_of_ae_norm_le L hρ hv.continuous.aestronglyMeasurable
      (Eventually.of_forall hM₀) x₀)
    ((L.precompR (Fin d → ℝ)).aestronglyMeasurable_comp₂ hρ.aestronglyMeasurable
      ((hv.continuous_fderiv one_ne_zero).comp
        ((continuous_const (y := x₀)).sub continuous_id)).aestronglyMeasurable)
    ?_ ((hρ.norm.const_mul ‖L‖).mul_const M₁)
    (Eventually.of_forall fun t x _ ↦ (L (ρ t)).hasFDerivAt.comp x (hdiff x t))
  refine Eventually.of_forall fun t x _ ↦ ?_
  have hcomp : ‖(L.precompR (Fin d → ℝ)) (ρ t) (fderiv ℝ v (x - t))‖ ≤
      ‖L‖ * ‖ρ t‖ * ‖fderiv ℝ v (x - t)‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (L.le_opNorm (ρ t)) (norm_nonneg _)
  exact hcomp.trans (mul_le_mul_of_nonneg_left (hM₁ (x - t)) (by positivity))

private theorem iteratedFDeriv_convolution_of_integrable_of_bdd {d r : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {ρ : (Fin d → ℝ) → ℝ} (hρ : Integrable ρ volume)
    {u : (Fin d → ℝ) → E₁} (hu : ContDiff ℝ r u)
    {M : ℝ} (hM : ∀ j ≤ r, ∀ y, ‖iteratedFDeriv ℝ j u y‖ ≤ M)
    (L : ℝ →L[ℝ] E₁ →L[ℝ] E₂) {k : ℕ} (hk : k ≤ r) :
    iteratedFDeriv ℝ k (ρ ⋆[L, volume] u) =
      ρ ⋆[(compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ Fin d → ℝ) E₁ E₂).comp L,
        volume] iteratedFDeriv ℝ k u := by
  induction k with
  | zero =>
      funext x
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, convolution_def]
      refine ((continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) E₂).symm.toContinuousLinearEquiv
        |>.integral_comp_comm _).symm.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
      ext m
      rfl
  | succ k ih =>
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      have hcd1 : ContDiff ℝ 1 (iteratedFDeriv ℝ k u) :=
        hu.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + k ≤ r))
      have hM1 : ∀ y, ‖fderiv ℝ (iteratedFDeriv ℝ k u) y‖ ≤ M := fun y ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact hM (k + 1) hk y
      let Lk := (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ Fin d → ℝ) E₁ E₂).comp L
      funext x
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih hk',
        (hasFDerivAt_convolution_of_integrable_of_bdd hρ hcd1 (hM k hk') hM1 Lk x).fderiv,
        convolution_def, convolution_def]
      refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := volume)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Fin d → ℝ)
          E₂).symm.toContinuousLinearEquiv _).symm.trans
        (integral_congr_ae (.of_forall fun t ↦ ?_))
      ext m
      simp only [Lk, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        continuousMultilinearCurryLeftEquiv_symm_apply, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply, ContinuousLinearMap.comp_apply, compContinuousMultilinearMapL_apply,
        ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe]

private theorem iteratedFDeriv_convolution_lsmul_of_bdd {d r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : (Fin d → ℝ) → ℝ} (hρ : Integrable ρ volume)
    {u : (Fin d → ℝ) → E} (hu : ContDiff ℝ r u)
    {M : ℝ} (hM : ∀ j ≤ r, ∀ y, ‖iteratedFDeriv ℝ j u y‖ ≤ M) {k : ℕ} (hk : k ≤ r) :
    iteratedFDeriv ℝ k (ρ ⋆[lsmul ℝ ℝ, volume] u) =
      ρ ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ k u := by
  have hL : (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ Fin d → ℝ) E E).comp
      (lsmul ℝ ℝ) = lsmul ℝ ℝ := by
    ext a m
    simp
  rw [← hL]
  exact iteratedFDeriv_convolution_of_integrable_of_bdd hρ hu hM (lsmul ℝ ℝ) hk

variable {d : ℕ} {L : ℝ}

/-- Every `f : ContDiffTorus d L r ℝ` (`[Fact (0 < L)]`) can be approximated arbitrarily closely in
the $C^r$ norm by a smooth periodic function `g : ContDiffTorus d L r ℝ` whose lift `torusLift L g`
is `ContDiff ℝ (⊤ : ℕ∞)`. -/
theorem exists_contDiff_top_near [hL : Fact (0 < L)] {r : ℕ}
    (f : ContDiffTorus d L r ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ContDiffTorus d L r ℝ, ContDiff ℝ (⊤ : ℕ∞) (torusLift L g) ∧ ‖g - f‖ < ε := by
  let ρ : ℕ → ContDiffBump (0 : Fin d → ℝ) := ContDiffBump.shrinking one_pos
  let G : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] torusLift L f
  have hG_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (G n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed f.contDiff_torusLift.continuous.locallyIntegrable
  have hG_deriv (n : ℕ) {j : ℕ} (hj : j ≤ r) :
      iteratedFDeriv ℝ j (G n) =
        (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ j (torusLift L f) :=
    iteratedFDeriv_convolution_lsmul_of_bdd (ρ n).integrable_normed f.contDiff_torusLift
      (fun k hk y ↦ f.norm_iteratedFDeriv_torusLift_le hk y) hj
  have hlim (j : ℕ) (hj : j ≤ r) :
      TendstoUniformly (fun n ↦ iteratedFDeriv ℝ j (G n))
        (iteratedFDeriv ℝ j (torusLift L f)) atTop := by
    have huc := uniformContinuous_iteratedFDeriv_torusLift hL.out.ne' f hj
    simpa only [hG_deriv _ hj] using
      ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
        (ContDiffBump.tendsto_rOut_shrinking one_pos) huc
  let δ : ℝ := ε / (2 * ((r : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (r + 1), ∀ x : Fin d → ℝ,
      dist (iteratedFDeriv ℝ j (G n) x) (iteratedFDeriv ℝ j (torusLift L f) x) < δ :=
    (Filter.eventually_all_finset (Finset.range (r + 1))).2 fun j hj ↦
      (Metric.tendstoUniformly_iff.1
        (hlim j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) δ hδ).mono
        fun _ hn x ↦ by rw [dist_comm]; exact hn x
  obtain ⟨n, hn⟩ := hall.exists
  have hper1 : ∀ m : Fin d → ℤ,
      Function.Periodic (fun x ↦ G n (L • x)) (fun i ↦ (m i : ℝ)) := by
    intro m x
    dsimp only
    have hshift : L • (x + fun i ↦ (m i : ℝ)) = L • x + fun i ↦ L * (m i : ℝ) := by
      ext i; simp [Pi.add_apply, mul_add]
    rw [hshift]
    exact periodic_convolution_lsmul _ (torusLift L f) (periodic_torusLift hL.out.ne' f m) (L • x)
  obtain ⟨gFun, _, hgFun⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    ((hG_cd n).continuous.comp (continuous_const_smul L)) hper1
  have hlift_g : torusLift L gFun = G n := by
    funext x
    have hx := hgFun (L⁻¹ • x)
    dsimp only [Function.comp_def] at hx
    rw [smul_inv_smul₀ hL.out.ne'] at hx
    exact (torusLift_apply L gFun x).trans hx
  let g : ContDiffTorus d L r ℝ := ⟨gFun, hlift_g.symm ▸ (hG_cd n).of_le (mod_cast le_top)⟩
  refine ⟨g, hlift_g.symm ▸ hG_cd n, ?_⟩
  have hbd : ∀ j ≤ r, ∀ x : Fin d → ℝ, ‖iteratedFDeriv ℝ j (torusLift L (g - f)) x‖ ≤ δ := by
    intro j hj x
    have hgf : torusLift L ⇑(g - f) = G n - torusLift L f := by
      ext y
      dsimp only [g, Pi.sub_apply]
      rw [torusLift_apply, sub_apply, mk_apply, ← torusLift_apply L gFun y,
        ← torusLift_apply L (⇑f) y, hlift_g]
    have hGn_cd : ContDiffAt ℝ j (G n) x :=
      ((hG_cd n).of_le (mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffAt
    have hf_cd : ContDiffAt ℝ j (torusLift L f) x :=
      (f.contDiff_torusLift.of_le (mod_cast hj)).contDiffAt
    rw [hgf, iteratedFDeriv_sub_apply hGn_cd hf_cd, ← dist_eq_norm]
    exact (hn j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) x).le
  refine (norm_le_of_forall_le (g - f) hbd).trans_lt ?_
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  calc
    ((r : ℝ) + 1) * δ = ε / 2 := by
      dsimp only [δ]; field_simp
    _ < ε := half_lt_self hε

/-- The subset of $C^\infty$ periodic functions `{ g : ContDiffTorus d L r ℝ | ContDiff ℝ (⊤ : ℕ∞)
(torusLift L g) }` is dense in `ContDiffTorus d L r ℝ`. -/
theorem dense_contDiff_top [Fact (0 < L)] (r : ℕ) :
    Dense { g : ContDiffTorus d L r ℝ | ContDiff ℝ (⊤ : ℕ∞) (torusLift L g) } := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨g, hg, hdist⟩ := exists_contDiff_top_near f hε
  exact ⟨g, by simpa only [mem_ball, dist_eq_norm] using hdist, hg⟩

end SmoothMollification

/-! ### 2. Trigonometric Polynomial Submodule and $C^r$ Density -/

section TrigPoly

variable {d : ℕ} {L : ℝ}

/-- Real submodule of finite trigonometric polynomials in `ContDiffTorus d L r ℝ`, spanned over
`ℝ` by `{const 1}`, `cosMode k`, and `sinMode k` for `k : Fin d → ℤ`. -/
def trigPolySubmodule (d : ℕ) (L : ℝ) (r : ℕ) : Submodule ℝ (ContDiffTorus d L r ℝ) :=
  Submodule.span ℝ
    ({const 1} ∪ Set.range (cosMode (d := d) (L := L) (r := r)) ∪
      Set.range (sinMode (d := d) (L := L) (r := r)))

/-- Definitional unfolding of `trigPolySubmodule`. -/
theorem trigPolySubmodule_def (d : ℕ) (L : ℝ) (r : ℕ) :
    trigPolySubmodule d L r =
      Submodule.span ℝ
        ({const 1} ∪ Set.range (cosMode (d := d) (L := L) (r := r)) ∪
          Set.range (sinMode (d := d) (L := L) (r := r))) := by
  rfl

/-- Every constant function `const c` lies in `trigPolySubmodule d L r`. -/
@[simp] theorem const_mem_trigPolySubmodule {r : ℕ} (c : ℝ) :
    const (d := d) (L := L) (r := r) c ∈ trigPolySubmodule d L r := by
  have h1 : const (d := d) (L := L) (r := r) (1 : ℝ) ∈ trigPolySubmodule d L r :=
    Submodule.subset_span (Or.inl (Or.inl rfl))
  have hc : const (d := d) (L := L) (r := r) c =
      c • const (d := d) (L := L) (r := r) (1 : ℝ) := by
    rw [← const_smul, smul_eq_mul, mul_one]
  rw [hc]
  exact (trigPolySubmodule d L r).smul_mem c h1

/-- Every cosine mode `cosMode k` lies in `trigPolySubmodule d L r`. -/
@[simp] theorem cosMode_mem_trigPolySubmodule {r : ℕ} (k : Fin d → ℤ) :
    cosMode (d := d) (L := L) (r := r) k ∈ trigPolySubmodule d L r :=
  Submodule.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))

/-- Every sine mode `sinMode k` lies in `trigPolySubmodule d L r`. -/
@[simp] theorem sinMode_mem_trigPolySubmodule {r : ℕ} (k : Fin d → ℤ) :
    sinMode (d := d) (L := L) (r := r) k ∈ trigPolySubmodule d L r :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

/-- Restriction `toLower` preserves `trigPolySubmodule`. -/
theorem toLower_mem_trigPolySubmodule [Fact (0 < L)] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {p : ContDiffTorus d L r₂ ℝ} (hp : p ∈ trigPolySubmodule d L r₂) :
    toLower h p ∈ trigPolySubmodule d L r₁ := by
  rw [trigPolySubmodule_def] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with (rfl | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · simpa only [toLower_const] using const_mem_trigPolySubmodule (1 : ℝ)
      · simpa only [toLower_cosMode] using cosMode_mem_trigPolySubmodule k
      · simpa only [toLower_sinMode] using sinMode_mem_trigPolySubmodule k
  | zero => simpa only [map_zero] using (trigPolySubmodule d L r₁).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (trigPolySubmodule d L r₁).add_mem hx hy
  | smul a x _ hx => simpa only [map_smul] using (trigPolySubmodule d L r₁).smul_mem a hx

/-- Coordinate differentiation `coordDeriv i` maps `trigPolySubmodule d L (r + 1)` into
`trigPolySubmodule d L r`. -/
theorem coordDeriv_mem_trigPolySubmodule [Fact (0 < L)] {r : ℕ} (i : Fin d)
    {p : ContDiffTorus d L (r + 1) ℝ} (hp : p ∈ trigPolySubmodule d L (r + 1)) :
    coordDeriv i p ∈ trigPolySubmodule d L r := by
  rw [trigPolySubmodule_def] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with (rfl | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · simpa only [coordDeriv_const] using (trigPolySubmodule d L r).zero_mem
      · rw [coordDeriv_cosMode]
        exact (trigPolySubmodule d L r).smul_mem _ (sinMode_mem_trigPolySubmodule k)
      · rw [coordDeriv_sinMode]
        exact (trigPolySubmodule d L r).smul_mem _ (cosMode_mem_trigPolySubmodule k)
  | zero => simpa only [map_zero] using (trigPolySubmodule d L r).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (trigPolySubmodule d L r).add_mem hx hy
  | smul a x _ hx => simpa only [map_smul] using (trigPolySubmodule d L r).smul_mem a hx

/-- The periodic Laplacian `laplacian` maps `trigPolySubmodule d L (r + 2)` into
`trigPolySubmodule d L r`. -/
theorem laplacian_mem_trigPolySubmodule [Fact (0 < L)] {r : ℕ}
    {p : ContDiffTorus d L (r + 2) ℝ} (hp : p ∈ trigPolySubmodule d L (r + 2)) :
    laplacian p ∈ trigPolySubmodule d L r := by
  rw [laplacian_apply_eq_sum]
  exact Submodule.sum_mem _ fun i _ ↦
    coordDeriv_mem_trigPolySubmodule i (coordDeriv_mem_trigPolySubmodule i hp)

/-- Pointwise multiplication `mul` preserves `trigPolySubmodule d L r`. -/
theorem mul_mem_trigPolySubmodule {r : ℕ} {p q : ContDiffTorus d L r ℝ}
    (hp : p ∈ trigPolySubmodule d L r) (hq : q ∈ trigPolySubmodule d L r) :
    mul p q ∈ trigPolySubmodule d L r := by
  have hmul_gen_right (k_gen : ContDiffTorus d L r ℝ)
      (hk : k_gen ∈ ({const 1} ∪ Set.range (cosMode (d := d) (L := L) (r := r)) ∪
        Set.range (sinMode (d := d) (L := L) (r := r)) : Set (ContDiffTorus d L r ℝ)))
      (y : ContDiffTorus d L r ℝ) (hy : y ∈ trigPolySubmodule d L r) :
      mul k_gen y ∈ trigPolySubmodule d L r := by
    rw [trigPolySubmodule_def] at hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
        rcases hk with (rfl | ⟨k, rfl⟩) | ⟨k, rfl⟩
        · have h1w : mul (const (d := d) (L := L) (r := r) (1 : ℝ)) w = w := by ext z; simp
          rw [h1w]
          exact Submodule.subset_span hw
        · rcases hw with (rfl | ⟨m, rfl⟩) | ⟨m, rfl⟩
          · have h1 : mul (cosMode (d := d) (L := L) (r := r) k) (const 1) = cosMode k := by
              ext z; simp
            rw [h1]; exact cosMode_mem_trigPolySubmodule k
          · rw [mul_cosMode_cosMode]
            exact (trigPolySubmodule d L r).smul_mem _
              ((trigPolySubmodule d L r).add_mem (cosMode_mem_trigPolySubmodule _)
                (cosMode_mem_trigPolySubmodule _))
          · have hsc : mul (cosMode (d := d) (L := L) (r := r) k) (sinMode m) =
                mul (sinMode m) (cosMode k) := by ext z; simp [mul_comm]
            rw [hsc, mul_sinMode_cosMode]
            exact (trigPolySubmodule d L r).smul_mem _
              ((trigPolySubmodule d L r).add_mem (sinMode_mem_trigPolySubmodule _)
                (sinMode_mem_trigPolySubmodule _))
        · rcases hw with (rfl | ⟨m, rfl⟩) | ⟨m, rfl⟩
          · have h1 : mul (sinMode (d := d) (L := L) (r := r) k) (const 1) = sinMode k := by
              ext z; simp
            rw [h1]; exact sinMode_mem_trigPolySubmodule k
          · rw [mul_sinMode_cosMode]
            exact (trigPolySubmodule d L r).smul_mem _
              ((trigPolySubmodule d L r).add_mem (sinMode_mem_trigPolySubmodule _)
                (sinMode_mem_trigPolySubmodule _))
          · rw [mul_sinMode_sinMode]
            exact (trigPolySubmodule d L r).smul_mem _
              ((trigPolySubmodule d L r).sub_mem (cosMode_mem_trigPolySubmodule _)
                (cosMode_mem_trigPolySubmodule _))
    | zero =>
        have hz : mul k_gen 0 = 0 := by ext z; simp
        rw [hz]; exact (trigPolySubmodule d L r).zero_mem
    | add u v _ _ hu hv =>
        have hadd : mul k_gen (u + v) = mul k_gen u + mul k_gen v := by
          ext z; simp [_root_.mul_add]
        rw [hadd]; exact (trigPolySubmodule d L r).add_mem hu hv
    | smul a u _ hu =>
        have hsm : mul k_gen (a • u) = a • mul k_gen u := by
          ext z; simp [mul_left_comm]
        rw [hsm]; exact (trigPolySubmodule d L r).smul_mem a hu
  rw [trigPolySubmodule_def] at hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact hmul_gen_right x hx q hq
  | zero =>
      have hz : mul 0 q = 0 := by ext z; simp
      rw [hz]; exact (trigPolySubmodule d L r).zero_mem
  | add x y _ _ hx hy =>
      have hadd : mul (x + y) q = mul x q + mul y q := by ext z; simp [_root_.add_mul]
      rw [hadd]; exact (trigPolySubmodule d L r).add_mem hx hy
  | smul a x _ hx =>
      have hsm : mul (a • x) q = a • mul x q := by ext z; simp [mul_assoc]
      rw [hsm]; exact (trigPolySubmodule d L r).smul_mem a hx

private theorem norm_reCLM_le_one : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa only [Complex.reCLM_apply, one_mul, Real.norm_eq_abs] using Complex.abs_re_le_norm z

/-- Every `f : ContDiffTorus d L r ℝ` (`[Fact (0 < L)]`) is approximated within any `ε > 0` in
the $C^r$ norm by an element `p ∈ trigPolySubmodule d L r`. -/
theorem exists_trigPoly_near [hL : Fact (0 < L)] {r : ℕ}
    (f : ContDiffTorus d L r ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ trigPolySubmodule d L r, ‖p - f‖ < ε := by
  obtain ⟨g, hg_top, hg_near⟩ := exists_contDiff_top_near f (half_pos hε)
  let G : UnitAddTorus (Fin d) → ℂ := ⇑(ofReal g)
  let c : (Fin d → ℤ) → ℂ := mFourierCoeff G
  let K : ℕ := Fintype.card (Fin d) + r + 1
  have hG_cd : ContDiff ℝ K fun x : Fin d → ℝ ↦ G fun i ↦ (x i : UnitAddCircle) := by
    have heq : (fun x : Fin d → ℝ ↦ G fun i ↦ (x i : UnitAddCircle)) =
        Complex.ofRealCLM ∘ fun x : Fin d → ℝ ↦ torusLift L g (L • x) := by
      ext x
      dsimp only [G, Function.comp_def]
      rw [ofReal_apply, Complex.ofRealCLM_apply, ← torusLift_one_apply (⇑g) x,
        torusLift_one_eq_torusLift_smul hL.out.ne' (⇑g) x]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (hg_top.comp (contDiff_id.const_smul L))).of_le
      (mod_cast le_top)
  let M : ℝ := (max ‖L⁻¹‖ 1) ^ r
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (4 * ((r : ℝ) + 1) * M)
  have hδ : 0 < δ := by positivity
  have hall : ∀ᶠ s in atTop, ∀ j ∈ Finset.range (r + 1), ∀ y : Fin d → ℝ,
      dist (iteratedFDeriv ℝ j (fun x : Fin d → ℝ ↦
        ∑ k ∈ s, c k • mFourier k fun i ↦ (x i : UnitAddCircle)) y)
        (iteratedFDeriv ℝ j (fun x : Fin d → ℝ ↦ G fun i ↦ (x i : UnitAddCircle)) y) < δ :=
    (Filter.eventually_all_finset (Finset.range (r + 1))).2 fun j hj ↦
      have hj' : Fintype.card (Fin d) + j < K := by
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        omega
      Metric.tendstoUniformly_iff.1
        (TauCeti.UnitAddTorus.tendstoUniformly_iteratedFDeriv_sum_mFourier hj' hG_cd) δ hδ |>.mono
        fun _ hs y ↦ by rw [dist_comm]; exact hs y
  obtain ⟨s, hs⟩ := hall.exists
  let p : ContDiffTorus d L r ℝ :=
    ∑ k ∈ s, ((c k).re • cosMode k - (c k).im • sinMode k)
  have hp_mem : p ∈ trigPolySubmodule d L r :=
    Submodule.sum_mem _ fun k _ ↦
      (trigPolySubmodule d L r).sub_mem
        ((trigPolySubmodule d L r).smul_mem _ (cosMode_mem_trigPolySubmodule k))
        ((trigPolySubmodule d L r).smul_mem _ (sinMode_mem_trigPolySubmodule k))
  let q : ContDiffTorus d L r ℂ := ∑ k ∈ s, c k • fourierMode k
  have hre : torusLift L ⇑(p - g) = Complex.reCLM ∘ torusLift L ⇑(q - ofReal g) := by
    ext x
    simp only [Function.comp_apply, torusLift_apply, sub_apply, ofReal_apply, Complex.reCLM_apply,
      Complex.sub_re, Complex.ofReal_re]
    congr 1
    simp only [p, q, sum_apply, sub_apply, smul_apply, smul_complex_apply, fourierMode_apply,
      cosMode_apply, sinMode_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re]
  have hbd : ∀ j ≤ r, ∀ x : Fin d → ℝ,
      ‖iteratedFDeriv ℝ j (torusLift L (p - g)) x‖ ≤ ε / (4 * ((r : ℝ) + 1)) := by
    intro j hj x
    have hcomp : ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ torusLift L ⇑(q - ofReal g)) x‖ ≤
        ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ j (torusLift L ⇑(q - ofReal g)) x‖ :=
      Complex.reCLM.norm_iteratedFDeriv_comp_left
        (q - ofReal g).contDiff_torusLift.contDiffAt (mod_cast hj)
    have hscale : ‖iteratedFDeriv ℝ j (torusLift L ⇑(q - ofReal g)) x‖ =
        ‖L⁻¹‖ ^ j * ‖iteratedFDeriv ℝ j (torusLift 1 ⇑(q - ofReal g)) (L⁻¹ • x)‖ := by
      have hfun : torusLift L ⇑(q - ofReal g) = fun y ↦ torusLift 1 ⇑(q - ofReal g) (L⁻¹ • y) :=
        funext (torusLift_eq_torusLift_one_smul L _)
      rw [hfun, TauCeti.norm_iteratedFDeriv_comp_const_smul]
    have hsub : torusLift 1 ⇑(q - ofReal g) =
        (fun y : Fin d → ℝ ↦ ∑ k ∈ s, c k • mFourier k fun i ↦ (y i : UnitAddCircle)) -
          (fun y : Fin d → ℝ ↦ G fun i ↦ (y i : UnitAddCircle)) := by
      ext y
      simp [q, G, sum_apply, smul_complex_apply, fourierMode_apply]
    have hcd_q : ContDiff ℝ j (fun y : Fin d → ℝ ↦
        ∑ k ∈ s, c k • mFourier k fun i ↦ (y i : UnitAddCircle)) := by
      have heq : (fun y : Fin d → ℝ ↦
          ∑ k ∈ s, c k • mFourier k fun i ↦ (y i : UnitAddCircle)) = torusLift 1 ⇑q := by
        ext y; simp [q, sum_apply]
      rw [heq]
      exact (q.contDiff_torusLift_one hL.out.ne').of_le (mod_cast hj)
    have hcd_G : ContDiff ℝ j (fun y : Fin d → ℝ ↦ G fun i ↦ (y i : UnitAddCircle)) :=
      hG_cd.of_le (mod_cast (show j ≤ K by omega))
    have h1 : ‖iteratedFDeriv ℝ j (torusLift 1 ⇑(q - ofReal g)) (L⁻¹ • x)‖ < δ := by
      rw [hsub, iteratedFDeriv_sub_apply hcd_q.contDiffAt hcd_G.contDiffAt, ← dist_eq_norm]
      exact hs j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) (L⁻¹ • x)
    have hpow : ‖L⁻¹‖ ^ j ≤ M :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) j).trans
        (pow_le_pow_right₀ (le_max_right _ _) hj)
    rw [hre]
    calc
      ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ torusLift L ⇑(q - ofReal g)) x‖
          ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ j (torusLift L ⇑(q - ofReal g)) x‖ := hcomp
      _ ≤ 1 * (‖L⁻¹‖ ^ j * δ) := by
          rw [hscale]
          exact mul_le_mul norm_reCLM_le_one
            (mul_le_mul_of_nonneg_left h1.le (pow_nonneg (norm_nonneg _) _))
            (by positivity) zero_le_one
      _ ≤ 1 * (M * δ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow hδ.le) zero_le_one
      _ = ε / (4 * ((r : ℝ) + 1)) := by
          have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          dsimp only [δ]; field_simp
  have hpg : ‖p - g‖ ≤ ε / 4 := by
    refine (norm_le_of_forall_le (p - g) hbd).trans_eq ?_
    have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    field_simp
  refine ⟨p, hp_mem, ?_⟩
  calc
    ‖p - f‖ = ‖(p - g) + (g - f)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p - g‖ + ‖g - f‖ := norm_add_le _ _
    _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hpg hg_near
    _ < ε := by linarith

/-- The real trigonometric polynomial submodule `trigPolySubmodule d L r` is dense in
`ContDiffTorus d L r ℝ`. -/
theorem dense_trigPolySubmodule [Fact (0 < L)] (r : ℕ) :
    Dense (trigPolySubmodule d L r : Set (ContDiffTorus d L r ℝ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨p, hp, hdist⟩ := exists_trigPoly_near f hε
  exact ⟨p, by simpa only [mem_ball, dist_eq_norm] using hdist, hp⟩

/-- The topological closure of `trigPolySubmodule d L r` in `ContDiffTorus d L r ℝ` equals `⊤`. -/
theorem topologicalClosure_trigPolySubmodule_eq_top [Fact (0 < L)] (r : ℕ) :
    (trigPolySubmodule d L r).topologicalClosure = ⊤ := by
  rw [← SetLike.coe_set_eq, Submodule.topologicalClosure_coe, Submodule.top_coe]
  exact (dense_trigPolySubmodule (d := d) (L := L) r).closure_eq

end TrigPoly

end ContDiffTorus

end UnitAddTorus
