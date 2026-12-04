module

public import PaperLib.Optimization.Control.Reachability.LinearSet
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Invariance, Minimum-Time Reachability, and Analytic Switching

Extensions of `PaperLib.Optimization.Control.Reachability.LinearSet`: trajectory continuity,
piecewise concatenation, backward boundary invariance, minimum-time frontier attainment,
directional PMP attainment, and polytopic finite switching.

## Main results
- `PaperLib.Dynamics.continuousOn_ltiTrajectory`: continuity of the LTI Duhamel trajectory.
- `PaperLib.Dynamics.ltiTrajectory_piecewise`: piecewise control concatenation formula.
- `PaperLib.Dynamics.ltiTrajectory_mem_frontier_of_terminal_mem_frontier`: backward boundary
  invariance of reachable frontiers.
- `PaperLib.Dynamics.exists_isLeast_ltiReachableSet`: minimum hitting time existence.
- `PaperLib.Dynamics.mem_frontier_ltiReachableSet_of_isLeast`: minimum-time frontier membership.
- `PaperLib.Dynamics.ltiTrajectory_mem_frontier_of_isLeast`: minimum-time trajectory frontier
  invariance.
- `PaperLib.Dynamics.exists_ltiPMP_isMaxOn`: directional PMP attainment on compact convex sets.
- `PaperLib.Dynamics.exists_piecewiseConst_ltiPMP`: polytopic finite-switching PMP theorem.

## References
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, doi:10.1007/978-0-8176-4755-1.
* P. Cannarsa and C. Sinestrari, *Semiconcave Functions, Hamilton-Jacobi Equations, and Optimal
  Control*, Birkhäuser, 2004, doi:10.1007/b138356.
* H. Halkin, *Necessary Conditions for Optimal Control Problems with Infinite Horizons*,
  Econometrica **42** (1974), 267–272, doi:10.2307/1911976.
* L. W. Neustadt, *Synthesizing time optimal control systems*, J. Math. Anal. Appl. **1** (1960),
  484–493, doi:10.1016/0022-247X(60)90015-9.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology

namespace PaperLib.Dynamics

/-! ### 1. Matrix Action Helpers, Continuity, and Trajectory Concatenation -/

private lemma uIcc_sub {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : c ≤ a) (h4 : b ≤ d) :
    uIcc a b ⊆ uIcc c d := by rw [uIcc_of_le h1, uIcc_of_le h2]; exact Icc_subset_Icc h3 h4

private lemma iv_of_int {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a : ℝ}
    (ha : 0 ≤ a) (hf : IntegrableOn f (Icc 0 a)) : IntervalIntegrable f volume 0 a :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr hf

private noncomputable def matCLM {p q : ℕ} :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) where
  toFun M := (EuclideanSpace.equiv (Fin p) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.mulVecLin M).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap)
  map_add' _ _ := by ext v i; simp
  map_smul' _ _ := by ext v i; simp

private lemma matCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : matCLM M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl

private lemma matCLM_mul {p q r : ℕ} (M₁ : Matrix (Fin p) (Fin q) ℝ)
    (M₂ : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    matCLM M₁ (matCLM M₂ v) = matCLM (M₁ * M₂) v := by simp [matCLM_apply, Matrix.mulVec_mulVec]

private lemma exp_smul_add_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]; exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

private lemma continuous_exp_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma continuous_matCLM_neg_exp_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Continuous fun τ : ℝ ↦ matCLM (NormedSpace.exp ((-τ) • A) * B) :=
  matCLM.continuous_of_finiteDimensional.comp (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
    have := (continuous_exp_smul A).comp continuous_neg; simp only [Matrix.mul_apply]; fun_prop)

private lemma intervalIntegrable_neg_exp_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin m)} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun τ ↦ matCLM (NormedSpace.exp ((-τ) • A) * B) (u τ)) volume a b := by
  have hL := continuous_matCLM_neg_exp_mul A B
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hL.continuousOn (s := uIcc a b))
  have hmu : AEStronglyMeasurable u (volume.restrict (uIoc a b)) := (le_total a b).elim
    (fun h ↦ by simpa [uIoc_of_le h] using hu.aestronglyMeasurable)
    (fun h ↦ by simpa [uIoc_of_ge h] using hu.symm.aestronglyMeasurable)
  refine (hu.norm.const_mul (max C 0)).mono_fun' (isBoundedBilinearMap_apply.continuous
    |>.comp_aestronglyMeasurable (hL.aestronglyMeasurable.prodMk hmu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((hC τ (Ioc_subset_Icc_self hτ)).trans (le_max_left C 0)) (norm_nonneg _))

private lemma ltiTrajectory_factor {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (s : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IntervalIntegrable u volume 0 s) :
    ltiTrajectory A B s x₀ u = matCLM (NormedSpace.exp (s • A))
      (x₀ + ∫ τ in (0 : ℝ)..s, matCLM (NormedSpace.exp ((-τ) • A) * B) (u τ)) := by
  rw [ltiTrajectory_def, map_add, ← (matCLM (NormedSpace.exp (s • A))).intervalIntegral_comp_comm
    (intervalIntegrable_neg_exp_mul A B hu)]
  exact congrArg (matCLM (NormedSpace.exp (s • A)) x₀ + ·) <|
    intervalIntegral.integral_congr fun τ _ ↦ by
      rw [matCLM_mul, ← Matrix.mul_assoc, ← exp_smul_add_mat, ← sub_eq_add_neg]
      simp [matCLM_apply, Matrix.mulVec_mulVec]

/-- Continuity of the LTI Duhamel trajectory on $[0, T]$ for interval-integrable controls. -/
theorem continuousOn_ltiTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin n)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IntervalIntegrable u volume 0 T) :
    ContinuousOn (fun t ↦ ltiTrajectory A B t x₀ u) (Icc 0 T) :=
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_neg_exp_mul A B hu) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 T)
  ((isBoundedBilinearMap_apply.continuous.comp
    ((matCLM.continuous_of_finiteDimensional.comp (continuous_exp_smul A)).prodMap
      continuous_id)).comp_continuousOn (continuousOn_id.prodMk
        ((uIcc_of_le hT ▸ hprim).const_add x₀))).congr
    fun t ht ↦ ltiTrajectory_factor A B t x₀ (hu.mono_set (uIcc_sub ht.1 hT le_rfl ht.2))

/-- Piecewise concatenation formula for `PaperLib.Dynamics.ltiTrajectory`: splicing $u_1$ on
$[0, t]$ with $u_2$ on $(t, T]$ pushes the time-$t$ difference forward by $e^{(T - t)A}$. -/
theorem ltiTrajectory_piecewise {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin n)) {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu₁ : IntegrableOn u₁ (Icc 0 t)) (hu₂ : IntegrableOn u₂ (Icc 0 T)) :
    IntegrableOn (fun τ ↦ if τ ≤ t then u₁ τ else u₂ τ) (Icc 0 T) ∧
      ltiTrajectory A B T x₀ (fun τ ↦ if τ ≤ t then u₁ τ else u₂ τ) -
          ltiTrajectory A B T x₀ u₂ =
        WithLp.toLp 2 (NormedSpace.exp ((T - t) • A) *ᵥ
          (ltiTrajectory A B t x₀ u₁ - ltiTrajectory A B t x₀ u₂).ofLp) := by
  let uCat (τ : ℝ) := if τ ≤ t then u₁ τ else u₂ τ; have hT0 : 0 ≤ T := ht0.trans htT
  have hcat : IntegrableOn uCat (Icc 0 T) := Icc_union_Ioc_eq_Icc ht0 htT ▸
    (hu₁.congr_fun (fun _ h ↦ by simp [uCat, h.2]) measurableSet_Icc).union
      ((hu₂.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht0))).congr_fun
        (fun _ h ↦ by simp [uCat, not_le.mpr h.1]) measurableSet_Ioc)
  refine ⟨hcat, ?_⟩
  let K (w : ℝ → EuclideanSpace ℝ (Fin m)) (τ : ℝ) :=
    matCLM (NormedSpace.exp ((-τ) • A) * B) (w τ)
  have hsplit (w) (hw : IntegrableOn w (Icc 0 T)) : (∫ τ in (0 : ℝ)..T, K w τ) =
      (∫ τ in (0 : ℝ)..t, K w τ) + ∫ τ in t..T, K w τ :=
    have hK := intervalIntegrable_neg_exp_mul A B (iv_of_int hT0 hw)
    (intervalIntegral.integral_add_adjacent_intervals
      (hK.mono_set (uIcc_sub ht0 hT0 le_rfl htT)) (hK.mono_set (uIcc_sub htT hT0 ht0 le_rfl))).symm
  have hI1 : ∫ τ in (0 : ℝ)..t, K uCat τ = ∫ τ in (0 : ℝ)..t, K u₁ τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ congrArg (matCLM _) <|
      ite_eq_left_iff.mpr fun h ↦ absurd (uIcc_of_le ht0 ▸ hτ).2 h
  have hI2 : ∫ τ in t..T, K uCat τ = ∫ τ in t..T, K u₂ τ :=
    intervalIntegral.integral_congr_ae <| Eventually.of_forall fun τ hτ ↦ congrArg (matCLM _) <|
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (uIoc_of_le htT ▸ hτ).1)
  change ltiTrajectory A B T x₀ uCat - ltiTrajectory A B T x₀ u₂ = _
  rw [ltiTrajectory_factor _ _ T _ (iv_of_int hT0 hcat), ltiTrajectory_factor _ _ T _
      (iv_of_int hT0 hu₂), ltiTrajectory_factor _ _ t _ (iv_of_int ht0 hu₁),
    ltiTrajectory_factor _ _ t _ (iv_of_int ht0 (hu₂.mono_set (Icc_subset_Icc_right htT)))]
  change matCLM _ _ - matCLM _ _ = matCLM _ (matCLM _ _ - matCLM _ _)
  rw [← map_sub, ← map_sub, matCLM_mul, ← exp_smul_add_mat, sub_add_cancel,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, hsplit uCat hcat, hsplit u₂ hu₂,
    hI1, hI2, add_sub_add_right_eq_sub]

/-! ### 2. Backward Boundary Invariance -/

/-- **Backward boundary invariance**: any admissible trajectory reaching
$\partial \mathcal{R}(A, B, \mathcal{U}, T, x_0)$ at time $T$ stays on
$\partial \mathcal{R}(A, B, \mathcal{U}, t, x_0)$ for all $t \in [0, T]$. -/
theorem ltiTrajectory_mem_frontier_of_terminal_mem_frontier {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin n)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_int : IntegrableOn u (Icc 0 T)) (hu_mem : ∀ᵐ τ ∂volume.restrict (Icc 0 T), u τ ∈ U)
    (hfront : ltiTrajectory A B T x₀ u ∈ frontier (ltiReachableSet A B U T x₀)) :
    ltiTrajectory A B t x₀ u ∈ frontier (ltiReachableSet A B U t x₀) := by
  let x_t := ltiTrajectory A B t x₀ u; let x_T := ltiTrajectory A B T x₀ u
  refine ⟨subset_closure ⟨u, hu_int.mono_set (Icc_subset_Icc_right htT),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right htT) hu_mem, rfl⟩, ?_⟩
  intro hx_t_int; apply hfront.2; rw [mem_interior_iff_mem_nhds] at hx_t_int ⊢
  have hinv (a b : ℝ) (h : a + b = 0) (v) :
      matCLM (NormedSpace.exp (a • A)) (matCLM (NormedSpace.exp (b • A)) v) = v := by
    rw [matCLM_mul, ← exp_smul_add_mat, h]; simp [matCLM_apply]
  let E : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { matCLM (NormedSpace.exp ((T - t) • A)) with
      invFun := matCLM (NormedSpace.exp ((t - T) • A))
      left_inv := hinv _ _ (by ring), right_inv := hinv _ _ (by ring) }
  let ψ := (Homeomorph.subRight x_t).trans (E.toHomeomorph.trans (Homeomorph.addLeft x_T))
  refine (show ψ x_t = ltiTrajectory A B T x₀ u by simp [ψ, x_T]) ▸
    Filter.mem_of_superset (ψ.isOpenMap.image_mem_nhds hx_t_int) ?_
  rintro z ⟨y, ⟨u₁, hu₁_int, hu₁_mem, hy_eq⟩, rfl⟩
  obtain ⟨hcat, hpw⟩ := ltiTrajectory_piecewise A B ht0 htT x₀ hu₁_int hu_int
  refine ⟨_, hcat, ?_, ?_⟩
  · rw [← Icc_union_Ioc_eq_Icc ht0 htT, ae_restrict_union_iff]
    exact ⟨hu₁_mem.congr (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun _ h ↦ by
        simp [h.2]), (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_left ht0)) hu_mem).congr (Eventually.mono (ae_restrict_mem
          measurableSet_Ioc) fun _ h ↦ by simp [not_le.mpr h.1])⟩
  · change ltiTrajectory A B T x₀ _ = x_T + WithLp.toLp 2
      (NormedSpace.exp ((T - t) • A) *ᵥ (y - x_t).ofLp)
    rw [← hy_eq, ← hpw]; dsimp only [x_T]; abel

/-! ### 3. Minimum-Time Reachability Boundary Theorem -/

private lemma norm_ltiTrajectory_sub_lt {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U)
    {Tmax : ℝ} (hTmax : 0 ≤ Tmax) (x₀ : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ Tmax → t - s < ε →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin m)}, IntegrableOn u (Icc 0 t) →
        (∀ᵐ τ ∂volume.restrict (Icc 0 t), u τ ∈ U) →
        ‖ltiTrajectory A B t x₀ u - ltiTrajectory A B s x₀ u‖ < δ := by
  obtain ⟨C₀, hU_b⟩ := hU_comp.exists_bound_of_continuousOn continuousOn_id
  let F₁ (r : ℝ) := matCLM (NormedSpace.exp (r • A))
  have hF₁ : ContinuousOn F₁ (Icc 0 Tmax) :=
    (matCLM.continuous_of_finiteDimensional.comp (continuous_exp_smul A)).continuousOn
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_matCLM_neg_exp_mul A B).continuousOn (s := Icc 0 Tmax))
  let R₀ := max C₀ 0; let K₁ := max C₁ 0; let K₂ := max C₂ 0; let Cst := ‖x₀‖ + Tmax * (K₂ * R₀)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := Tmax)).uniformContinuousOn_of_continuous hF₁)
    ((δ / 2) / (Cst + 1)) (by positivity)
  refine ⟨min ε₁ ((δ / 2) / (K₁ * (K₂ * R₀) + 1)), lt_min hε₁_pos (by positivity),
    fun s t hs0 hst htT hts u hu_int hu_mem ↦ ?_⟩
  let g (τ : ℝ) := matCLM (NormedSpace.exp ((-τ) • A) * B) (u τ)
  have hg_iv := intervalIntegrable_neg_exp_mul A B (iv_of_int (hs0.trans hst) hu_int)
  have hg_bd (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
      ‖∫ τ in a..b, g τ‖ ≤ (b - a) * (K₂ * R₀) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
      ((intervalIntegral.integral_mono_ae_restrict hab (hg_iv.mono_set (uIcc_sub hab
        (hs0.trans hst) ha0 hbt)).norm (intervalIntegrable_const (c := K₂ * R₀)) ?_).trans_eq
        (by simp [smul_eq_mul, mul_left_comm]))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha0 hbt) hu_mem,
      ae_restrict_mem measurableSet_Icc] with τ hτU hτI
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hC₂ τ
      ⟨ha0.trans hτI.1, hτI.2.trans (hbt.trans htT)⟩).trans (le_max_left C₂ 0))
      ((hU_b _ hτU).trans (le_max_left C₀ 0)) (norm_nonneg _) (by positivity))
  have hdiff : ltiTrajectory A B t x₀ u - ltiTrajectory A B s x₀ u =
      (F₁ t - F₁ s) (x₀ + ∫ τ in (0 : ℝ)..s, g τ) + F₁ t (∫ τ in s..t, g τ) := by
    rw [ltiTrajectory_factor _ _ t _ (iv_of_int (hs0.trans hst) hu_int),
      ltiTrajectory_factor _ _ s _ (iv_of_int hs0 (hu_int.mono_set (Icc_subset_Icc_right hst)))]
    change F₁ t (x₀ + ∫ τ in (0 : ℝ)..t, g τ) - F₁ s (x₀ + ∫ τ in (0 : ℝ)..s, g τ) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_iv.mono_set (uIcc_sub hs0
      (hs0.trans hst) le_rfl hst)) (hg_iv.mono_set (uIcc_sub hst (hs0.trans hst) hs0 le_rfl)),
      ← add_assoc, map_add, sub_apply]; abel
  have h1 : ‖(F₁ t - F₁ s) (x₀ + ∫ τ in (0 : ℝ)..s, g τ)‖ < δ / 2 := by
    have hGs : ‖x₀ + ∫ τ in (0 : ℝ)..s, g τ‖ ≤ Cst := (norm_add_le _ _).trans <| add_le_add le_rfl
      ((hg_bd 0 s le_rfl hs0 hst).trans (by
        simpa using mul_le_mul_of_nonneg_right (hst.trans htT) (by positivity)))
    have hFd := (lt_div_iff₀ (by positivity : 0 < Cst + 1)).mp <| by
      simpa [dist_eq_norm] using hε₁ t ⟨hs0.trans hst, htT⟩ s ⟨hs0, hst.trans htT⟩
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
            exact hts.trans_le (min_le_left _ _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans_lt (by nlinarith [norm_nonneg (F₁ t - F₁ s)])
  have h2 : ‖F₁ t (∫ τ in s..t, g τ)‖ < δ / 2 := by
    have hts' := (lt_div_iff₀ (by positivity : 0 < K₁ * (K₂ * R₀) + 1)).mp
      (hts.trans_le (min_le_right _ _))
    have := mul_le_mul ((hC₁ t ⟨hs0.trans hst, htT⟩).trans (le_max_left C₁ 0))
      (hg_bd s t hs0 hst le_rfl) (norm_nonneg _) (by positivity : 0 ≤ K₁)
    exact (ContinuousLinearMap.le_opNorm _ _).trans_lt (by nlinarith [sub_nonneg.mpr hst])
  exact hdiff ▸ (norm_add_le _ _).trans_lt (by linarith)

/-- **Minimum hitting time existence**: for compact convex $\mathcal{U}$, any nonempty hitting-time
set $\{t \ge 0 : x_f \in \mathcal{R}(A, B, \mathcal{U}, t, x_0)\}$ attains its minimum $t^*$. -/
theorem exists_isLeast_ltiReachableSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (x₀ x_f : EuclideanSpace ℝ (Fin n))
    (hne : {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀}.Nonempty) :
    ∃ tStar : ℝ, IsLeast {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀} tStar := by
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀} := ⟨0, fun _ h ↦ h.1⟩
  let tStar := sInf {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀}
  have htStar_nn : 0 ≤ tStar := le_csInf hne fun _ ht ↦ ht.1
  refine ⟨tStar, ⟨htStar_nn, ?_⟩, fun _ ht ↦ csInf_le hbdd ht⟩
  obtain ⟨tSeq, _, htTend, htMem⟩ := exists_seq_tendsto_sInf hne hbdd
  have hle (k) : tStar ≤ tSeq k := csInf_le hbdd (htMem k)
  choose uSeq hu_int hu_mem hu_eq using fun k ↦ (htMem k).2
  have hy_tend : Tendsto (fun k ↦ ltiTrajectory A B tStar x₀ (uSeq k)) atTop (𝓝 x_f) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨ε, hε_pos, hε⟩ := norm_ltiTrajectory_sub_lt A B hU_comp (by linarith : 0 ≤ tStar + 1)
      x₀ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htTend (min ε 1) (lt_min hε_pos zero_lt_one)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdk : tSeq k - tStar < min ε 1 := by
      have h := hN k hk; rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle k))] at h
    simpa [dist_eq_norm, norm_sub_rev, hu_eq k] using hε htStar_nn (hle k)
      (by linarith [hdk.trans_le (min_le_right _ _)]) (hdk.trans_le (min_le_left _ _))
      (hu_int k) (hu_mem k)
  exact (isCompact_ltiReachableSet A B hU_comp hU_conv htStar_nn x₀).isClosed.mem_of_tendsto hy_tend
    (Eventually.of_forall fun k ↦ ⟨uSeq k, (hu_int k).mono_set (Icc_subset_Icc_right (hle k)),
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (hle k)) (hu_mem k), rfl⟩)

/-- **Minimum-time boundary theorem**: for $n \ge 1$ and compact convex $\mathcal{U}$, any target
$x_f$ first reached at time $t^*$ lies on $\partial \mathcal{R}(A, B, \mathcal{U}, t^*, x_0)$. -/
theorem mem_frontier_ltiReachableSet_of_isLeast {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {x₀ x_f : EuclideanSpace ℝ (Fin n)} {tStar : ℝ}
    (hLeast : IsLeast {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀} tStar) :
    x_f ∈ frontier (ltiReachableSet A B U tStar x₀) := by
  have htStar_nn : 0 ≤ tStar := hLeast.1.1
  rw [(isCompact_ltiReachableSet A B hU_comp hU_conv htStar_nn x₀).isClosed.frontier_eq]
  refine ⟨hLeast.1.2, fun hx_int ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  rcases htStar_nn.eq_or_lt with rfl | hpos
  · obtain ⟨u, _, _, rfl⟩ := hLeast.1.2
    obtain ⟨u', _, _, hu'_eq⟩ := hball (show x₀ + EuclideanSpace.single (0 : Fin n) (δ / 2) ∈
        Metric.ball (ltiTrajectory A B 0 x₀ u) δ by
      simp only [Metric.mem_ball, ltiTrajectory_zero, dist_eq_norm, add_sub_cancel_left]
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]; linarith)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) hu'_eq; simp at h0; linarith
  · obtain ⟨u₀, hu₀_int, hu₀_mem, _⟩ := hLeast.1.2
    obtain ⟨ε, hε_pos, hε⟩ := norm_ltiTrajectory_sub_lt A B hU_comp htStar_nn x₀ (half_pos hδ_pos)
    let t := tStar - min (tStar / 2) (ε / 2)
    have ht0 : 0 ≤ t := by linarith [min_le_left (tStar / 2) (ε / 2)]
    have htt : t < tStar := by linarith [lt_min (half_pos hpos) (half_pos hε_pos)]
    have hadm {w} (hw1 : IntegrableOn w (Icc 0 tStar))
        (hw2 : ∀ᵐ τ ∂volume.restrict (Icc 0 tStar), w τ ∈ U) :
        ltiTrajectory A B t x₀ w ∈ ltiReachableSet A B U t x₀ :=
      ⟨w, hw1.mono_set (Icc_subset_Icc_right htt.le),
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right htt.le) hw2, rfl⟩
    obtain ⟨f, c, hf_lt, hc_lt⟩ := geometric_hahn_banach_closed_point
      (convex_ltiReachableSet A B hU_conv ht0 x₀)
      (isCompact_ltiReachableSet A B hU_comp hU_conv ht0 x₀).isClosed
      (fun hmem ↦ not_le_of_gt htt (hLeast.2 ⟨ht0, hmem⟩))
    let cVec := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hcVec (y) : ⟪cVec, y⟫_ℝ = f y := by simp [cVec]
    have hcVec_norm : 0 < ‖cVec‖ := norm_pos_iff.mpr fun hz ↦ by
      have h1 := hcVec (ltiTrajectory A B t x₀ u₀) ▸ hf_lt _ (hadm hu₀_int hu₀_mem)
      have h2 := hcVec x_f ▸ hc_lt; simp [hz] at h1 h2; linarith
    let α := δ / (2 * ‖cVec‖); let z := x_f + α • cVec
    have hα : α * ‖cVec‖ = δ / 2 := by dsimp [α]; field_simp [hcVec_norm.ne']
    obtain ⟨u_z, huz_int, huz_mem, huz_eq⟩ := hball (show z ∈ Metric.ball x_f δ by
      simp only [Metric.mem_ball, dist_eq_norm, z, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ α), hα]; linarith)
    have hinner_z : c + (δ / 2) * ‖cVec‖ < ⟪cVec, z⟫_ℝ := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hcVec]; nlinarith
    have hinner_y : ⟪cVec, ltiTrajectory A B t x₀ u_z⟫_ℝ < c :=
      hcVec _ ▸ hf_lt _ (hadm huz_int huz_mem)
    have hupper := (real_inner_le_norm cVec (z - ltiTrajectory A B t x₀ u_z)).trans_lt
      (mul_lt_mul_of_pos_left (huz_eq ▸ hε ht0 htt.le le_rfl
        (by linarith [min_le_right (tStar / 2) (ε / 2)]) huz_int huz_mem) hcVec_norm)
    rw [inner_sub_right] at hupper; linarith

/-- **Minimum-time trajectory frontier invariance**: any admissible control reaching $x_f$ at
minimum time $t^*$ keeps the state on $\partial \mathcal{R}(A, B, \mathcal{U}, t, x_0)$ for all
$t \in [0, t^*]$. -/
theorem ltiTrajectory_mem_frontier_of_isLeast {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {x₀ x_f : EuclideanSpace ℝ (Fin n)} {tStar : ℝ}
    (hLeast : IsLeast {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀} tStar)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_int : IntegrableOn u (Icc 0 tStar))
    (hu_mem : ∀ᵐ τ ∂volume.restrict (Icc 0 tStar), u τ ∈ U)
    (hu_end : ltiTrajectory A B tStar x₀ u = x_f) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ tStar) :
    ltiTrajectory A B t x₀ u ∈ frontier (ltiReachableSet A B U t x₀) :=
  ltiTrajectory_mem_frontier_of_terminal_mem_frontier A B U ht0 htT x₀ hu_int hu_mem
    (hu_end ▸ mem_frontier_ltiReachableSet_of_isLeast A B hU_comp hU_conv hLeast)

/-! ### 4. Directional Projection Attainment and Polytopic Finite-Switching Extremals -/

private lemma integrableOn_inner_switchingVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (d : EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IntegrableOn u (Icc 0 T)) :
    IntegrableOn (fun t ↦ ⟪switchingVec A B T d t, u t⟫_ℝ) (Icc 0 T) := by
  have hc := continuous_switchingVec A B T d
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 T))
  refine (hu.norm.const_mul (max M 0)).mono' (continuous_inner.comp_aestronglyMeasurable
    (hc.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact Real.norm_eq_abs _ ▸ (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _))

private lemma inner_sub_zero_eq_integral_switchingVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) (x₀ d : EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IntegrableOn u (Icc 0 T)) :
    ⟪d, ltiTrajectory A B T x₀ u - ltiTrajectory A B T x₀ 0⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪switchingVec A B T d t, u t⟫_ℝ := by
  rw [ltiTrajectory_shift, ltiTrajectory_zero_control, add_sub_cancel_left]
  exact inner_ltiTrajectory_zero_eq_integral_switchingVec A B T d (iv_of_int hT hu)

/-- **Directional PMP attainment**: existence of an admissible control maximizing $\langle d, \cdot
\rangle$ over $\mathcal{R}(A, B, \mathcal{U}, T, x_0)$, maximizing $\langle \psi(t; d), \cdot
\rangle$ pointwise on $[0, T]$, and attaining the support-function integral. -/
theorem exists_ltiPMP_isMaxOn {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) (x₀ d : EuclideanSpace ℝ (Fin n)) :
    ∃ uStar : ℝ → EuclideanSpace ℝ (Fin m),
      IntegrableOn uStar (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, uStar t ∈ U) ∧
      IsMaxOn (fun y ↦ ⟪d, y⟫_ℝ) (ltiReachableSet A B U T x₀)
        (ltiTrajectory A B T x₀ uStar) ∧
      (∀ t ∈ Icc 0 T, ∀ v ∈ U,
        ⟪switchingVec A B T d t, v⟫_ℝ ≤ ⟪switchingVec A B T d t, uStar t⟫_ℝ) ∧
      ⟪d, ltiTrajectory A B T x₀ uStar - ltiTrajectory A B T x₀ 0⟫_ℝ =
        ∫ t in (0 : ℝ)..T, sSup ((fun v ↦ ⟪switchingVec A B T d t, v⟫_ℝ) '' U) := by
  classical
  let ψ := switchingVec A B T d; let φ (t : ℝ) := sSup ((fun v ↦ ⟪ψ t, v⟫_ℝ) '' U)
  have hcw (t) : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ ⟪ψ t, v⟫_ℝ :=
    continuous_const.inner continuous_id
  choose w hw_mem hw_max using fun t ↦ hU_comp.exists_isMaxOn hU_ne (hcw t).continuousOn
  have hφ_eq (t : ℝ) : φ t = ⟪ψ t, w t⟫_ℝ := le_antisymm
    (csSup_le (hU_ne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hw_max t hv))
    (le_csSup (hU_comp.image (hcw t)).bddAbove ⟨w t, hw_mem t, rfl⟩)
  obtain ⟨C₀, hU_b⟩ := hU_comp.exists_bound_of_continuousOn continuousOn_id; let R₀ := max C₀ 0
  have hφ_le_diff (a b : ℝ) : φ a - φ b ≤ R₀ * dist (ψ a) (ψ b) := by
    rw [hφ_eq a, hφ_eq b, dist_eq_norm, mul_comm]
    exact ((sub_le_sub_left (hw_max b (hw_mem a)) _).trans_eq (inner_sub_left _ _ _).symm).trans
      ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((hU_b _ (hw_mem a)).trans (le_max_left C₀ 0)) (norm_nonneg _)))
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun s ↦ abs_sub_le_iff.mpr ⟨hφ_le_diff s t, by simpa [dist_comm] using hφ_le_diff t s⟩)
      (by have hc : Continuous fun s ↦ R₀ * dist (ψ s) (ψ t) :=
            continuous_const.mul ((continuous_switchingVec A B T d).dist continuous_const)
          simpa using hc.tendsto t)
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨fun _ ↦ w 0, integrableOn_const (hs := measure_Icc_lt_top.ne),
      fun _ _ ↦ hw_mem 0, fun y ⟨u, _, _, hy⟩ ↦ by simp [← hy], fun t ht v hv ↦ ?_, by simp⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hw_max 0 hv
  · obtain ⟨_, ⟨u, hu_int, hu_mem, rfl⟩, hyStar_max⟩ :=
      (isCompact_ltiReachableSet A B hU_comp hU_conv hT x₀).exists_isMaxOn
        ⟨_, _, integrableOn_const (hs := measure_Icc_lt_top.ne),
          Eventually.of_forall (fun _ ↦ hw_mem 0), rfl⟩
        (continuous_const.inner continuous_id :
          Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪d, y⟫_ℝ).continuousOn
    have hφ_le : ∫ t in (0 : ℝ)..T, φ t ≤
        ⟪d, ltiTrajectory A B T x₀ u - ltiTrajectory A B T x₀ 0⟫_ℝ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, _, huc_ψ⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
          (continuous_switchingVec A B T d).continuousOn) (ε / (2 * T * (R₀ + 1))) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / T by positivity)
      let h := T / ((N + 1 : ℕ) : ℝ); have hh_pos : 0 < h := div_pos hT_pos (by positivity)
      let uN (t : ℝ) := w ((Nat.floor (t / h) : ℕ) * h)
      have huN_int : IntegrableOn uN (Icc 0 T) :=
        have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
        Integrable.of_bound ((measurable_from_top (f := fun k : ℕ ↦ w ((k : ℝ) * h))).comp
          (Nat.floor_mono.measurable.comp (measurable_id.div_const h))).aestronglyMeasurable R₀
          (Eventually.of_forall fun _ ↦ (hU_b _ (hw_mem _)).trans (le_max_left C₀ 0))
      have hint_uN := iv_of_int hT (integrableOn_inner_switchingVec A B d huN_int)
      have hmax_N := sub_le_sub_right (hyStar_max ⟨uN, huN_int,
        Eventually.of_forall (fun _ ↦ hw_mem _), rfl⟩) ⟪d, ltiTrajectory A B T x₀ 0⟫_ℝ
      rw [← inner_sub_right, ← inner_sub_right,
        inner_sub_zero_eq_integral_switchingVec A B hT x₀ d huN_int] at hmax_N
      suffices (∫ t in (0 : ℝ)..T, φ t - ⟪ψ t, uN t⟫_ℝ) ≤ ε by
        rw [intervalIntegral.integral_sub (hφ_cont.intervalIntegrable 0 T) hint_uN] at this
        linarith
      rw [← (show (∫ _ in (0 : ℝ)..T, ε / T) = ε by simp [hT_pos.ne'])]
      refine intervalIntegral.integral_mono_ae_restrict hT
        ((hφ_cont.intervalIntegrable 0 T).sub hint_uN) intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      let s : ℝ := (Nat.floor (t / h) : ℕ) * h
      have hst : s ≤ t := (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg ht.1 hh_pos.le))
      have hψ_d := huc_ψ s ⟨by positivity, hst.trans ht.2⟩ t ht (by
        have h1 := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (t / h))
        have h2 : h < δ := by have := mul_lt_mul_of_pos_left hN hT_pos; rw [mul_one_div,
          mul_div_cancel₀ _ hT_pos.ne'] at this; simpa [h] using this
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]; dsimp only [s]; linarith)
      have h1 : φ t - φ s ≤ R₀ * dist (ψ s) (ψ t) := by simpa [dist_comm] using hφ_le_diff t s
      have h2 : φ s - ⟪ψ t, w s⟫_ℝ ≤ R₀ * dist (ψ s) (ψ t) := by
        rw [hφ_eq s, ← inner_sub_left, dist_eq_norm, mul_comm]
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((hU_b _ (hw_mem s)).trans (le_max_left C₀ 0)) (norm_nonneg _))
      have hlt := mul_lt_mul_of_pos_left hψ_d (show 0 < 2 * (R₀ + 1) by positivity)
      rw [show 2 * (R₀ + 1) * (ε / (2 * T * (R₀ + 1))) = ε / T by
        field_simp [show R₀ + 1 ≠ 0 by positivity]] at hlt
      change φ t - ⟪ψ t, w s⟫_ℝ ≤ ε / T; nlinarith [dist_nonneg (x := ψ s) (y := ψ t)]
    have hgap_nn : 0 ≤ᵐ[volume.restrict (Icc 0 T)] fun t ↦ φ t - ⟪ψ t, u t⟫_ℝ :=
      hu_mem.mono fun t ht ↦ show 0 ≤ φ t - ⟪ψ t, u t⟫_ℝ by
        rw [hφ_eq t]; exact sub_nonneg.mpr (hw_max t ht)
    have hgap_zero : ∫ t in Icc 0 T, (φ t - ⟪ψ t, u t⟫_ℝ) = 0 := by
      have h_eq : ∫ t in Icc 0 T, (φ t - ⟪ψ t, u t⟫_ℝ) =
          (∫ t in (0 : ℝ)..T, φ t) - ∫ t in (0 : ℝ)..T, ⟪ψ t, u t⟫_ℝ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
          intervalIntegral.integral_sub (hφ_cont.intervalIntegrable 0 T)
            (iv_of_int hT (integrableOn_inner_switchingVec A B d hu_int))]
      have h_ge := h_eq ▸ integral_nonneg_of_ae hgap_nn
      rw [← inner_sub_zero_eq_integral_switchingVec A B hT x₀ d hu_int] at h_ge h_eq; linarith
    let E : Set ℝ := {t ∈ Icc 0 T | u t ∈ U ∧ ⟪ψ t, u t⟫_ℝ = φ t}
    let uStar (t : ℝ) := if t ∈ E then u t else w t
    have hu_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), uStar t = u t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem, (integral_eq_zero_iff_of_nonneg_ae
        hgap_nn (hφ_cont.continuousOn.integrableOn_Icc.sub (integrableOn_inner_switchingVec A B d
          hu_int))).mp hgap_zero] with t ht htu htg
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, htu,
        by linarith [show φ t - ⟪ψ t, u t⟫_ℝ = 0 from htg]⟩ h
    have huStar_int : IntegrableOn uStar (Icc 0 T) := hu_int.congr_fun_ae (EventuallyEq.symm hu_ae)
    have huStar_mem : ∀ t ∈ Icc 0 T, uStar t ∈ U := fun t _ ↦ by
      change (if t ∈ E then u t else w t) ∈ U
      split_ifs with ht
      · exact ht.2.1
      · exact hw_mem t
    have huStar_pmp : ∀ t ∈ Icc 0 T, ∀ v ∈ U, ⟪ψ t, v⟫_ℝ ≤ ⟪ψ t, uStar t⟫_ℝ := fun t _ v hv ↦ by
      change ⟪ψ t, v⟫_ℝ ≤ ⟪ψ t, if t ∈ E then u t else w t⟫_ℝ
      split_ifs with ht
      · exact ht.2.2 ▸ hφ_eq t ▸ hw_max t hv
      · exact hw_max t hv
    refine ⟨uStar, huStar_int, huStar_mem,
      (ltiTrajectory_congr_ae A B T x₀ (uIcc_of_le hT ▸ hu_ae)) ▸ hyStar_max, huStar_pmp, ?_⟩
    rw [inner_sub_zero_eq_integral_switchingVec A B hT x₀ d huStar_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change ⟪ψ t, if t ∈ E then u t else w t⟫_ℝ = φ t
    split_ifs with ht
    · exact ht.2.2
    · exact (hφ_eq t).symm

private lemma hasDerivAt_ltiTrajectory_of_eventuallyEq_const {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {T t : ℝ} (ht0 : 0 < t)
    (htT : t < T) (x₀ : EuclideanSpace ℝ (Fin n)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_int : IntegrableOn u (Icc 0 T)) {c : EuclideanSpace ℝ (Fin m)}
    (hu_eq : ∀ᶠ s in 𝓝 t, u s = c) : HasDerivAt (fun s : ℝ ↦ ltiTrajectory A B s x₀ u)
      (WithLp.toLp 2 (A *ᵥ (ltiTrajectory A B t x₀ u).ofLp + B *ᵥ (u t).ofLp)) t := by
  let g (τ : ℝ) := matCLM (NormedSpace.exp ((-τ) • A) * B) (u τ)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hu_eq
  have hg_cont : ContinuousOn g (Metric.ball t δ) := (isBoundedBilinearMap_apply.continuous.comp
    ((continuous_matCLM_neg_exp_mul A B).prodMk (continuous_const : Continuous fun _ : ℝ ↦ c)))
    |>.continuousOn.congr fun s hs ↦ by simp [g, hball hs]
  have hG := (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_neg_exp_mul A B
    (iv_of_int ht0.le (hu_int.mono_set (Icc_subset_Icc_right htT.le))))
    (hg_cont.stronglyMeasurableAtFilter Metric.isOpen_ball t (Metric.mem_ball_self hδ_pos))
    (hg_cont.continuousAt (Metric.ball_mem_nhds t hδ_pos))).const_add x₀
  have hL : HasDerivAt (fun s ↦ matCLM (NormedSpace.exp (s • A))) (matCLM (A * NormedSpace.exp
    (t • A))) t := let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    matCLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  have h_ev : (fun s ↦ ltiTrajectory A B s x₀ u) =ᶠ[𝓝 t] fun s ↦ matCLM (NormedSpace.exp
    (s • A)) (x₀ + ∫ τ in (0 : ℝ)..s, g τ) := Eventually.mono (Icc_mem_nhds ht0 htT) fun s hs ↦
      ltiTrajectory_factor A B s x₀ (iv_of_int hs.1 (hu_int.mono_set (Icc_subset_Icc_right hs.2)))
  refine ((hL.clm_apply hG).congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [show ltiTrajectory A B t x₀ u = _ from h_ev.self_of_nhds]
  ext i; simp only [g, matCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← exp_smul_add_mat, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    PiLp.add_apply, Pi.add_apply]

private lemma analyticOnNhd_switchingVec_inner {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (d : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ⟪switchingVec A B T d t, w⟫_ℝ) univ := fun t _ ↦ by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ⟪WithLp.toLp 2 (Bᵀ *ᵥ (M *ᵥ d.ofLp)), w⟫_ℝ
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, Matrix.mulVec_add, inner_add_left]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, Matrix.mulVec_smul, inner_smul_left] }
  have hexp : AnalyticAt ℝ
      (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) ((T - t) • Aᵀ) :=
    NormedSpace.analyticAt_exp_of_mem_ball _ (by
      rw [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball]
      exact edist_lt_top _ _)
  have hlin : AnalyticAt ℝ (fun r : ℝ ↦ (T - r) • Aᵀ) t :=
    (analyticAt_const.sub analyticAt_id).smul analyticAt_const
  have hcomp : AnalyticAt ℝ (fun r : ℝ ↦ NormedSpace.exp ((T - r) • Aᵀ)) t :=
    AnalyticAt.comp (g := NormedSpace.exp) hexp hlin
  have hfun : (fun r : ℝ ↦ ⟪switchingVec A B T d r, w⟫_ℝ) =
      fun r : ℝ ↦ L (NormedSpace.exp ((T - r) • Aᵀ)) := by
    ext r; simp [L, switchingVec_def]
  rw [hfun]
  exact AnalyticAt.comp (g := L.toContinuousLinearMap) (L.toContinuousLinearMap.analyticAt _) hcomp

/-- **Polytopic finite-switching PMP theorem**: for $T \ge 0$ and polytopic control set
$\mathcal{U} = \mathrm{conv}(\mathrm{range}(v))$, there exist a finite switching set $F$ and a
vertex-valued piecewise-constant extremal solving the LTI ODE on $(0, T) \setminus F$. -/
theorem exists_piecewiseConst_ltiPMP {n m : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (v : ι → EuclideanSpace ℝ (Fin m)) (x₀ d : EuclideanSpace ℝ (Fin n)) :
    let U := convexHull ℝ (range v)
    ∃ (F : Finset ℝ) (uStar : ℝ → EuclideanSpace ℝ (Fin m)),
      IntegrableOn uStar (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, uStar t ∈ range v) ∧
      (∀ t ∈ Ioo 0 T \ (F : Set ℝ), (∀ᶠ s in 𝓝 t, uStar s = uStar t) ∧
        ContinuousAt uStar t ∧
        HasDerivAt (fun s : ℝ ↦ ltiTrajectory A B s x₀ uStar)
          (WithLp.toLp 2 (A *ᵥ (ltiTrajectory A B t x₀ uStar).ofLp +
            B *ᵥ (uStar t).ofLp)) t) ∧
      (∀ t ∈ Icc 0 T, ∀ w ∈ U,
        ⟪switchingVec A B T d t, w⟫_ℝ ≤ ⟪switchingVec A B T d t, uStar t⟫_ℝ) ∧
      IsMaxOn (fun y ↦ ⟪d, y⟫_ℝ) (ltiReachableSet A B U T x₀)
        (ltiTrajectory A B T x₀ uStar) := by
  classical
  intro U; let e := Finite.equivFin ι; let k := Nat.card ι; have hk_pos : 0 < k := Nat.card_pos
  let v' (i : Fin k) := v (e.symm i); let ψ := switchingVec A B T d
  let ϕ (i : Fin k) (t : ℝ) := ⟪ψ t, v' i⟫_ℝ
  have hϕ_cont (i : Fin k) : Continuous (ϕ i) :=
    continuous_inner.comp ((continuous_switchingVec A B T d).prodMk continuous_const)
  have hmax_ex (t : ℝ) : ∃ j : ℕ, ∃ hj : j < k, ∀ i : Fin k, ϕ i t ≤ ϕ ⟨j, hj⟩ t :=
    let ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
      (fun i ↦ ϕ i t) ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
    ⟨i₀, i₀.isLt, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  let iStar (t : ℝ) : Fin k := ⟨Nat.find (hmax_ex t), (Nat.find_spec (hmax_ex t)).1⟩
  have hiStar_max (t) (i : Fin k) : ϕ i t ≤ ϕ (iStar t) t := (Nat.find_spec (hmax_ex t)).2 i
  have hiStar_min (t) (j : Fin k) (hj : (j : ℕ) < (iStar t : ℕ)) : ϕ j t < ϕ (iStar t) t :=
    not_le.mp fun hle ↦ Nat.find_min (hmax_ex t) hj ⟨j.isLt, fun i ↦ (hiStar_max t i).trans hle⟩
  have hiStar_eq (t) (j : Fin k) (hmax : ∀ i, ϕ i t ≤ ϕ j t) (hmin : ∀ i : Fin k,
      (i : ℕ) < (j : ℕ) → ϕ i t < ϕ j t) : iStar t = j := Fin.ext (le_antisymm
    (Nat.find_le ⟨j.isLt, hmax⟩) (not_lt.mp fun hlt ↦ (hmin (iStar t) hlt).ne
      (le_antisymm (hmax (iStar t)) (hiStar_max t j))))
  let uStar (t : ℝ) := v' (iStar t)
  have hZ_fin (p : Fin k × Fin k) :
      (if ϕ p.1 = ϕ p.2 then (∅ : Set ℝ) else {t ∈ Icc 0 T | ϕ p.1 t = ϕ p.2 t}).Finite := by
    split_ifs with heq; · exact finite_empty
    by_contra hinf
    obtain ⟨t₀, _, hacc⟩ :=
      Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc fun _ ht ↦ ht.1
    exact heq ((analyticOnNhd_switchingVec_inner A B T d (v' p.1)).eq_of_frequently_eq
      (analyticOnNhd_switchingVec_inner A B T d (v' p.2))
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ ht ↦ ht.2))
  let F : Finset ℝ := Finset.univ.biUnion fun p ↦ (hZ_fin p).toFinset
  have hu_meas : Measurable uStar := (measurable_from_top (f := v')).comp
    (measurable_to_countable' fun j ↦ by
      have heq : {t : ℝ | iStar t = j} = (⋂ i : Fin k, {t : ℝ | ϕ i t ≤ ϕ j t}) ∩
          ⋂ i : {i : Fin k // (i : ℕ) < (j : ℕ)}, {t : ℝ | ϕ i.1 t < ϕ j t} := by
        ext t; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
        exact ⟨fun h ↦ h ▸ ⟨hiStar_max t, hiStar_min t⟩, fun ⟨h1, h2⟩ ↦ hiStar_eq t j h1 h2⟩
      change MeasurableSet {t : ℝ | iStar t = j}; rw [heq]
      exact (MeasurableSet.iInter fun i ↦ (isClosed_le (hϕ_cont i) (hϕ_cont j)).measurableSet).inter
        (MeasurableSet.iInter fun i ↦ (isOpen_lt (hϕ_cont i.1) (hϕ_cont j)).measurableSet))
  have hu_int : IntegrableOn uStar (Icc 0 T) :=
    have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
    Integrable.of_bound hu_meas.aestronglyMeasurable (∑ i : Fin k, ‖v' i‖) (Eventually.of_forall
      fun t ↦ Finset.single_le_sum (f := fun i ↦ ‖v' i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ (iStar t)))
  have hu_loc : ∀ t₀ ∈ Ioo 0 T \ (F : Set ℝ), ∀ᶠ s in 𝓝 t₀, uStar s = uStar t₀ := by
    intro t₀ ⟨ht₀_Ioo, ht₀_nF⟩; let i₀ := iStar t₀
    have hlt_ev (j : Fin k) : ∀ᶠ s in 𝓝 t₀,
        (ϕ j = ϕ i₀ ∧ (i₀ : ℕ) ≤ (j : ℕ)) ∨ ϕ j s < ϕ i₀ s := by
      by_cases heq : ϕ j = ϕ i₀
      · exact Eventually.of_forall fun _ ↦ Or.inl ⟨heq, not_lt.mp fun hlt ↦
          (hiStar_min t₀ j hlt).ne (congrFun heq t₀)⟩
      · have hne : ϕ j t₀ ≠ ϕ i₀ t₀ := fun hval ↦ ht₀_nF <| Finset.mem_coe.mpr <|
          Finset.mem_biUnion.mpr ⟨(j, i₀), Finset.mem_univ _, by
            rw [Finite.mem_toFinset]; simp [heq, ht₀_Ioo.1.le, ht₀_Ioo.2.le, hval]⟩
        exact Eventually.mono ((isOpen_lt (hϕ_cont j) (hϕ_cont i₀)).mem_nhds
          (lt_of_le_of_ne (hiStar_max t₀ j) hne)) fun _ ↦ Or.inr
    filter_upwards [eventually_all.mpr hlt_ev] with s hs
    simp only [uStar, hiStar_eq s i₀ (fun j ↦ (hs j).elim (fun h ↦ (congrFun h.1 s).le)
      le_of_lt) fun j hj ↦ (hs j).elim (fun h ↦ absurd hj (not_lt.mpr h.2)) id, i₀]
  have hpmp : ∀ t ∈ Icc 0 T, ∀ w ∈ U, ⟪ψ t, w⟫_ℝ ≤ ⟪ψ t, uStar t⟫_ℝ := fun t _ w hw ↦ by
    refine convexHull_min (t := {z | ⟪ψ t, z⟫_ℝ ≤ ⟪ψ t, uStar t⟫_ℝ}) ?_
      (fun x hx y hy a b ha hb hab ↦ ?_) hw
    · rintro z ⟨i, rfl⟩
      simpa [uStar, ϕ, v', e.symm_apply_apply] using hiStar_max t (e i)
    · simp only [mem_ofPred_eq, inner_add_right, inner_smul_right] at hx hy ⊢
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
        show a * ⟪ψ t, uStar t⟫_ℝ + b * ⟪ψ t, uStar t⟫_ℝ = ⟪ψ t, uStar t⟫_ℝ by
          linear_combination ⟪ψ t, uStar t⟫_ℝ * hab]
  refine ⟨F, uStar, hu_int, fun t _ ↦ ⟨e.symm (iStar t), rfl⟩, fun t ht ↦ ⟨hu_loc t ht,
    continuousAt_const.congr (EventuallyEq.symm (hu_loc t ht)),
    hasDerivAt_ltiTrajectory_of_eventuallyEq_const A B ht.1.1 ht.1.2 x₀ hu_int (hu_loc t ht)⟩,
    hpmp, fun y ⟨u, hu_u_int, hu_u_mem, hy⟩ ↦ ?_⟩
  have h1 := hy ▸ inner_sub_zero_eq_integral_switchingVec A B hT x₀ d hu_u_int
  have h2 := inner_sub_zero_eq_integral_switchingVec A B hT x₀ d hu_int
  have hle := intervalIntegral.integral_mono_ae_restrict hT (iv_of_int hT
      (integrableOn_inner_switchingVec A B d hu_u_int)) (iv_of_int hT
      (integrableOn_inner_switchingVec A B d hu_int))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc, hu_u_mem] with t ht htu
        exact hpmp t ht _ htu)
  rw [inner_sub_right] at h1 h2; rw [mem_ofPred_eq]; linarith

/-! ### 5. Concrete Minimum-Time Boundary and Analytic Switching Witnesses -/

/-- Concrete 1D integrator minimum-time witness ($A = 0, B = 1, \mathcal{U} = [-1, 1],
x_0 = 0, x_f = 1$): minimum hitting time $t^* = 1$ and frontier invariance on $[0, 1]$. -/
private theorem integrator1D_minTime_boundary_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := boxControlSet (!₂[-1]) (!₂[1])
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[0]
    let x_f : EuclideanSpace ℝ (Fin 1) := !₂[1]
    IsLeast {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀} 1 ∧
      x_f ∈ frontier (ltiReachableSet A B U 1 x₀) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ltiTrajectory A B t x₀ (fun _ ↦ !₂[1]) ∈ frontier (ltiReachableSet A B U t x₀) := by
  intro A B U x₀ x_f
  have htraj (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 1)) (hu : IntervalIntegrable u volume 0 t) :
      (ltiTrajectory A B t x₀ u) 0 = ∫ τ in (0 : ℝ)..t, u τ 0 := by
    let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj 0
    rw [ltiTrajectory_def, PiLp.add_apply, show (WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ
      x₀.ofLp)) 0 = 0 by simp [A, x₀], zero_add]
    change p0 (∫ τ in (0 : ℝ)..t, WithLp.toLp 2 (NormedSpace.exp ((t - τ) • A) *ᵥ
      (B *ᵥ (u τ).ofLp))) = _
    rw [← p0.intervalIntegral_comp_comm (by simpa [A, B] using hu)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp [p0, A, B]
  have hu_mem (_ : ℝ) : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ U :=
    (mem_boxControlSet_iff _ _ _).mpr fun i ↦ by fin_cases i; norm_num
  have hu_end : ltiTrajectory A B 1 x₀ (fun _ ↦ !₂[1]) = x_f := by
    ext i; fin_cases i; change (ltiTrajectory A B 1 x₀ _) 0 = x_f 0
    rw [htraj 1 _ intervalIntegrable_const]; simp [x_f]
  have hLeast : IsLeast {t : ℝ | 0 ≤ t ∧ x_f ∈ ltiReachableSet A B U t x₀} 1 := by
    refine ⟨⟨zero_le_one, fun _ ↦ !₂[1], integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall hu_mem, hu_end⟩, fun t ⟨ht0, u, hu_int, hu_u_mem, hu_u_eq⟩ ↦ ?_⟩
    have hbd : ∀ᵐ τ ∂volume.restrict (Icc 0 t),
        (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) (u τ) ≤ (1 : ℝ) :=
      hu_u_mem.mono fun τ hτ ↦ by simpa using ((mem_boxControlSet_iff _ _ _).mp hτ 0).2
    have hle := intervalIntegral.integral_mono_ae_restrict ht0 (iv_of_int ht0
      ((EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).integrable_comp hu_int))
      (intervalIntegrable_const (c := (1 : ℝ))) hbd
    have h1 : (1 : ℝ) = (ltiTrajectory A B t x₀ u) 0 := by rw [hu_u_eq]; simp [x_f]
    rw [htraj t u (iv_of_int ht0 hu_int)] at h1; simp at hle; linarith
  exact ⟨hLeast, mem_frontier_ltiReachableSet_of_isLeast A B (isCompact_boxControlSet _ _)
      (convex_boxControlSet _ _) hLeast,
    fun t ht ↦ ltiTrajectory_mem_frontier_of_isLeast A B (isCompact_boxControlSet _ _)
      (convex_boxControlSet _ _) hLeast (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall hu_mem) hu_end ht.1 ht.2⟩

/-- Concrete 2D harmonic oscillator analytic switching witness on $[0, \pi]$ with $d = (0, 1)^\top$:
$\psi(t) = -\cos t$, $u^*(\pi/4) = -1$, $u^*(3\pi/4) = 1$, and $\langle d, \Phi(A, B, \pi, 0, u^*)
\rangle = 2$. -/
private theorem harmonicOscillator2D_switching_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let U : Set (EuclideanSpace ℝ (Fin 1)) := boxControlSet (!₂[-1]) (!₂[1])
    let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[-1], !₂[1]]
    let d : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    U = convexHull ℝ (range v) ∧ (∀ t : ℝ, switchingVec A B Real.pi d t 0 = -Real.cos t) ∧
      ∃ (F : Finset ℝ) (uStar : ℝ → EuclideanSpace ℝ (Fin 1)),
        IntegrableOn uStar (Icc 0 Real.pi) ∧ (∀ t ∈ Icc 0 Real.pi, uStar t ∈ range v) ∧
        (∀ t ∈ Ioo 0 Real.pi \ (F : Set ℝ), (∀ᶠ s in 𝓝 t, uStar s = uStar t) ∧
          ContinuousAt uStar t ∧
          HasDerivAt (fun s : ℝ ↦ ltiTrajectory A B s 0 uStar)
            (WithLp.toLp 2 (A *ᵥ (ltiTrajectory A B t 0 uStar).ofLp + B *ᵥ (uStar t).ofLp)) t) ∧
        IsMaxOn (fun y ↦ ⟪d, y⟫_ℝ) (ltiReachableSet A B U Real.pi 0)
          (ltiTrajectory A B Real.pi 0 uStar) ∧
        uStar (Real.pi / 4) = !₂[-1] ∧ uStar (3 * Real.pi / 4) = !₂[1] ∧
        ⟪d, ltiTrajectory A B Real.pi 0 uStar⟫_ℝ = 2 := by
  intro A B U v d
  have hU_eq : U = convexHull ℝ (range v) := by
    refine Subset.antisymm (fun w hw ↦ ?_) (convexHull_min ?_ (convex_boxControlSet _ _))
    · have hw0 : -1 ≤ w 0 ∧ w 0 ≤ 1 := by
        simpa using (mem_boxControlSet_iff _ _ _).mp hw 0
      rw [show w = ((1 - w 0) / 2) • v 0 + ((1 + w 0) / 2) • v 1 by
        ext i; fin_cases i; simp [v]; ring]
      exact (convex_convexHull ℝ (range v)) (subset_convexHull ℝ _ ⟨0, rfl⟩)
        (subset_convexHull ℝ _ ⟨1, rfl⟩) (by linarith) (by linarith) (by ring)
    · rintro _ ⟨i, rfl⟩
      exact (mem_boxControlSet_iff _ _ _).mpr fun j ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [v]
  have hAA : A * A = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hexp (s : ℝ) : NormedSpace.exp (s • A) =
      Real.cos s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin s • A := by
    let R (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Real.cos r • 1 + Real.sin r • A
    let F (r : ℝ) := NormedSpace.exp ((-r) • A) * R r
    have hderiv (r : ℝ) : HasDerivAt F 0 r := by
      let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
      have hE : HasDerivAt (fun x ↦ NormedSpace.exp ((-x) • A)) (NormedSpace.exp ((-r) • A) *
        (-A)) r := by simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-A) r
      have hR : HasDerivAt R (A * R r) r := (((Real.hasDerivAt_cos r).smul_const _).add
        ((Real.hasDerivAt_sin r).smul_const A)).congr_deriv (by
          simp only [R, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hAA, smul_neg, neg_smul]
          abel)
      exact (hE.mul hR).congr_deriv (by simp [Matrix.mul_assoc])
    have hF : F s = 1 := (is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) s 0).trans (by simp [F, R])
    have hmul := congrArg (fun M ↦ NormedSpace.exp (s • A) * M) hF; dsimp only [F] at hmul
    rw [← Matrix.mul_assoc, ← exp_smul_add_mat, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] at hmul; exact hmul.symm
  have hψ_eq (t : ℝ) : switchingVec A B Real.pi d t 0 = -Real.cos t := by
    rw [switchingVec_apply, hexp (Real.pi - t)]
    have hcol : B.col 0 = ![0, 1] := by ext i; fin_cases i <;> simp [B]
    simp [hcol, A, d, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.add_mulVec, Matrix.mulVec, Real.cos_pi_sub]
  have hpi := Real.pi_pos
  obtain ⟨F, uStar, hu_int, hu_range, hu_loc, hu_pmp, hu_max⟩ :=
    exists_piecewiseConst_ltiPMP A B hpi.le v 0 d
  have hsign : ∀ t ∈ Icc 0 Real.pi,
      (0 < Real.cos t → uStar t = !₂[-1]) ∧ (Real.cos t < 0 → uStar t = !₂[1]) := by
    intro t ht; rcases hu_range t ht with ⟨i, hi⟩
    have h1 := hu_pmp t ht (!₂[-1]) (subset_convexHull ℝ _ ⟨0, rfl⟩)
    have h2 := hu_pmp t ht (!₂[1]) (subset_convexHull ℝ _ ⟨1, rfl⟩)
    simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hψ_eq] at h1 h2
    fin_cases i <;> rw [← hi] at h1 h2 <;> simp [v] at h1 h2
    · exact ⟨fun _ ↦ hi.symm, fun hn ↦ by linarith⟩
    · exact ⟨fun hp ↦ by linarith, fun _ ↦ hi.symm⟩
  have hpi4 := (hsign (Real.pi / 4) ⟨by linarith, by linarith⟩).1
    (by rw [Real.cos_pi_div_four]; positivity)
  have h3pi4 := (hsign (3 * Real.pi / 4) ⟨by linarith, by linarith⟩).2 (by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
    exact neg_lt_zero.mpr (by rw [Real.cos_pi_div_four]; positivity))
  have hpt (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      ⟪switchingVec A B Real.pi d t, uStar t⟫_ℝ = |Real.cos t| := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hψ_eq]
    rcases lt_trichotomy (Real.cos t) 0 with hn | h0 | hp
    · simp [(hsign t ht).2 hn, abs_of_neg hn]
    · simp [h0]
    · simp [(hsign t ht).1 hp, abs_of_pos hp]
  have hproj : ⟪d, ltiTrajectory A B Real.pi 0 uStar⟫_ℝ = 2 := by
    have hint (a b : ℝ) := Real.continuous_cos.abs.intervalIntegrable (μ := volume) a b
    have hI1 : ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| = 1 := by
      rw [intervalIntegral.integral_congr (g := Real.cos) fun t ht ↦ abs_of_nonneg <|
        Real.cos_nonneg_of_mem_Icc (by
          rw [uIcc_of_le (by positivity)] at ht; exact ⟨by linarith [ht.1, hpi], ht.2⟩)]
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
        (Real.continuous_cos.intervalIntegrable 0 (Real.pi / 2))
    have hI2 : ∫ t in (Real.pi / 2)..Real.pi, |Real.cos t| = 1 := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ -Real.cos t) fun t ht ↦ abs_of_nonpos <| by
        rw [uIcc_of_le (by linarith)] at ht; rw [← neg_nonneg, ← Real.cos_pi_sub]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, hpi], by linarith [ht.1, hpi]⟩]
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (Real.hasDerivAt_sin t).neg)
        (Real.continuous_cos.neg.intervalIntegrable (Real.pi / 2) Real.pi)
    rw [show ltiTrajectory A B Real.pi 0 uStar = ltiTrajectory A B Real.pi 0 uStar -
        ltiTrajectory A B Real.pi 0 0 by simp,
      inner_sub_zero_eq_integral_switchingVec A B hpi.le 0 d hu_int,
      intervalIntegral.integral_congr (g := fun t ↦ |Real.cos t|) fun t ht ↦
        hpt t (uIcc_of_le hpi.le ▸ ht), ← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (Real.pi / 2)) (hint (Real.pi / 2) Real.pi), hI1, hI2]; norm_num
  exact ⟨hU_eq, hψ_eq, F, uStar, hu_int, hu_range, hu_loc, hU_eq ▸ hu_max, hpi4, h3pi4, hproj⟩

end PaperLib.Dynamics
