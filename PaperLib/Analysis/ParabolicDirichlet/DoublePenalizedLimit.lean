module

public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import PaperLib.Analysis.ParabolicDirichlet.ForwardPathChain
public import PaperLib.Analysis.ParabolicDirichlet.WholeSpaceKernel

import PaperLib.Analysis.ParabolicDirichlet.InteriorCompactness
import PaperLib.Analysis.ParabolicDirichlet.ParabolicBarriers
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Double-Penalized Monotone Limit Kernel on Bounded Space-Time Domains

Constructs the parabolic Dirichlet transition kernel `TauCeti.PDE.parabolicDirichletKernel` on a
bounded open space-time domain `Q ⊆ ℝ × EuclideanSpace ℝ ι` as the two-stage monotone limit
(`m → ∞` then `k → ∞`) of whole-space Levi penalized kernels `p_{k, m}` associated to localized
drifts `localizedDrift Q b k` and exterior distance killing potentials
`(m : ℝ) * killingProfile Q k`, and establishes its Borel measurability, sub-Markov integrability,
Chapman–Kolmogorov identity, interior classical backward Kolmogorov PDE, local linear comparison
bound against the unpenalized whole-space kernel, and exterior-cylinder boundary vanishing.

## Main declarations

* `TauCeti.PDE.parabolicDirichletKernel`, `TauCeti.PDE.parabolicDirichletKernel_def`,
  `TauCeti.PDE.parabolicDirichletKernel_of_le`, `TauCeti.PDE.parabolicDirichletKernel_nonneg`,
  `TauCeti.PDE.parabolicDirichletKernel_eq_zero_of_not_mem`.
* `TauCeti.PDE.measurable_parabolicDirichletKernel`,
  `TauCeti.PDE.integrable_and_integral_parabolicDirichletKernel_le_one`,
  `TauCeti.PDE.parabolicDirichletKernel_chapman_kolmogorov`,
  `TauCeti.PDE.solvesBackwardDriftHeatAt_parabolicDirichletKernel`.
* `TauCeti.PDE.exists_parabolicDirichletKernel_slab_upper`,
  `TauCeti.PDE.exists_local_zero_sub_parabolicDirichletKernel_linear_bound`,
  `TauCeti.PDE.tendsto_parabolicDirichletKernel_boundary_zero`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff

namespace TauCeti.PDE

section DoublePenalizedConstruction

variable {ι : Type*} [Fintype ι]

private def stageDrift (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) :
    ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  localizedDrift Q b k

private def stagePot (Q : Set (ℝ × EuclideanSpace ℝ ι)) (k m : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (m : ℝ) * killingProfile Q k t x

private def approxKernel (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k m : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  wholeSpacePenalizedKernel (stageDrift Q b k) (stagePot Q k m) t x u y

private def stageKernel (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ⨅ m : ℕ, approxKernel Q b k m t x u y

private def gatedStageKernel (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  @ite ℝ ((u, y) ∈ domainExhaustion Q (2 * k + 1)) (Classical.propDecidable _)
    (stageKernel Q b k t x u y) 0

/-- Parabolic Dirichlet transition density on `Q ⊆ ℝ × EuclideanSpace ℝ ι` defined on
`{t < u} ∩ Q × Q` as the supremum over compact-exhaustion stages `k : ℕ` of the exterior-killed
whole-space penalized limits. -/
def parabolicDirichletKernel (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  @ite ℝ (t < u ∧ (t, x) ∈ Q ∧ (u, y) ∈ Q) (Classical.propDecidable _)
    (⨆ k : ℕ,
      @ite ℝ ((u, y) ∈ domainExhaustion Q (2 * k + 1)) (Classical.propDecidable _)
        (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun s z ↦ (m : ℝ) * killingProfile Q k s z) t x u y)
        0)
    0

/-- Definitional characterization of `parabolicDirichletKernel` outside `{t < u} ∩ Q × Q` and by
its stage supremum inside `{t < u} ∩ Q × Q`. -/
theorem parabolicDirichletKernel_def (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    parabolicDirichletKernel Q b t x u y =
      @ite ℝ (t < u ∧ (t, x) ∈ Q ∧ (u, y) ∈ Q) (Classical.propDecidable _)
        (⨆ k : ℕ,
          @ite ℝ ((u, y) ∈ domainExhaustion Q (2 * k + 1)) (Classical.propDecidable _)
            (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
              (fun s z ↦ (m : ℝ) * killingProfile Q k s z) t x u y)
            0)
        0 := rfl

private lemma parabolicDirichletKernel_eq_gated (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    parabolicDirichletKernel Q b t x u y =
      @ite ℝ (t < u ∧ (t, x) ∈ Q ∧ (u, y) ∈ Q) (Classical.propDecidable _)
        (⨆ k : ℕ, gatedStageKernel Q b k t x u y)
        0 := rfl

/-- `parabolicDirichletKernel` vanishes whenever `u ≤ t`. -/
@[simp]
theorem parabolicDirichletKernel_of_le (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {t u : ℝ} (hut : u ≤ t) (x y : EuclideanSpace ℝ ι) :
    parabolicDirichletKernel Q b t x u y = 0 := by
  classical
  rw [parabolicDirichletKernel_eq_gated, ite_eq_right (fun h ↦ not_lt.mpr hut h.1)]

/-- `parabolicDirichletKernel` vanishes outside `{t < u} ∩ Q × Q`. -/
theorem parabolicDirichletKernel_eq_zero_of_not_mem (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {t u : ℝ} {x y : EuclideanSpace ℝ ι} (hnot : ¬ (t < u ∧ (t, x) ∈ Q ∧ (u, y) ∈ Q)) :
    parabolicDirichletKernel Q b t x u y = 0 := by
  classical
  rw [parabolicDirichletKernel_eq_gated, ite_eq_right hnot]

private lemma laplacian_fun_sub_apply {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y - g y) x = Δ f x - Δ g x :=
  hf.laplacian_sub hg

private lemma fderiv_fun_sub_apply {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v := by
  have hfun : (fun y ↦ f y - g y) = f - g := rfl
  rw [hfun, fderiv_sub (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    sub_apply]

private lemma exists_exhaustion_superset_of_isCompact
    {Q K : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    (hK : IsCompact K) (hsub : K ⊆ Q) :
    ∃ k₀ : ℕ, K ⊆ domainExhaustion Q (2 * k₀ + 1) := by
  have hcov : K ⊆ ⋃ k : ℕ, domainExhaustion Q (2 * k + 1) := by
    intro p hp
    have hpQ : p ∈ ⋃ j : ℕ, domainExhaustion Q j := by
      rw [iUnion_domainExhaustion hQ]
      exact hsub hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hpQ
    exact mem_iUnion.mpr ⟨j, domainExhaustion_mono Q (by omega) hj⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun k : ℕ ↦ domainExhaustion Q (2 * k + 1))
    (fun k ↦ (isBoundedOpenSpaceTime_domainExhaustion hQ (2 * k + 1)).isOpen) hcov
  refine ⟨s.sup id, fun p hp ↦ ?_⟩
  obtain ⟨i, hi_mem, hi_p⟩ := mem_iUnion₂.mp (hs hp)
  have hi_le : i ≤ s.sup id := Finset.le_sup (f := id) hi_mem
  exact domainExhaustion_mono Q (by omega) hi_p

private lemma stagePot_zero (Q : Set (ℝ × EuclideanSpace ℝ ι)) (k : ℕ) :
    stagePot Q k 0 = 0 := by
  ext t x
  simp [stagePot]

private lemma stagePot_mono (Q : Set (ℝ × EuclideanSpace ℝ ι)) (k : ℕ) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    stagePot Q k m₁ t x ≤ stagePot Q k m₂ t x := by
  dsimp only [stagePot]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (killingProfile_bounds Q k t x).1

private lemma exists_stage_isGlobalDriftPot {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) :
    ∃ L_k ≥ 0,
      IsGlobalDriftPot α M L_k 0 (stageDrift Q b k) 0 ∧
      ∀ m : ℕ, IsGlobalDriftPot α M (max L_k (m : ℝ)) (m : ℝ)
        (stageDrift Q b k) (stagePot Q k m) := by
  obtain ⟨hα0, hα1, hM, _⟩ := isParabolicDriftOn_iff.mp hb
  obtain ⟨L_k, hLk, _, hb_norm, hb_sp, hb_tm, _, hV_bd, hV_sp, hV_tm, _, _⟩ :=
    exists_localized_drift_and_killing_pot hb k
  refine ⟨L_k, hLk, ?_, fun m ↦ ?_⟩
  · rw [isGlobalDriftPot_iff]
    refine ⟨hα0, hα1, hM, hLk, le_rfl, hb_norm, hb_sp, hb_tm,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
    · intro t x y
      simp only [Pi.zero_apply, sub_self, abs_zero]
      exact mul_nonneg hLk (norm_nonneg _)
    · intro t s x
      simp only [Pi.zero_apply, sub_self, abs_zero]
      exact mul_nonneg hLk (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [isGlobalDriftPot_iff]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hL_max : 0 ≤ max L_k (m : ℝ) := le_max_of_le_left hLk
    refine ⟨hα0, hα1, hM, hL_max, hm_nn, hb_norm, ?_, ?_, ?_, ?_, ?_⟩
    · intro t x y
      exact (hb_sp t x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left L_k (m : ℝ)) (norm_nonneg _))
    · intro t s x
      exact (hb_tm t s x).trans
        (mul_le_mul_of_nonneg_right (le_max_left L_k (m : ℝ))
          (Real.rpow_nonneg (abs_nonneg _) _))
    · intro t x
      have hb_kp := hV_bd t x
      dsimp only [stagePot]
      exact ⟨mul_nonneg hm_nn hb_kp.1, mul_le_of_le_one_right hm_nn hb_kp.2⟩
    · intro t x y
      dsimp only [stagePot]
      rw [← mul_sub, abs_mul, abs_of_nonneg hm_nn]
      calc
        (m : ℝ) * |killingProfile Q k t x - killingProfile Q k t y|
          ≤ (m : ℝ) * (1 * ‖x - y‖) := mul_le_mul_of_nonneg_left (hV_sp t x y) hm_nn
        _ = (m : ℝ) * ‖x - y‖ := by ring
        _ ≤ max L_k (m : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right L_k (m : ℝ)) (norm_nonneg _)
    · intro t s x
      dsimp only [stagePot]
      rw [← mul_sub, abs_mul, abs_of_nonneg hm_nn]
      calc
        (m : ℝ) * |killingProfile Q k t x - killingProfile Q k s x|
          ≤ (m : ℝ) * (1 * |t - s| ^ α) := mul_le_mul_of_nonneg_left (hV_tm t s x) hm_nn
        _ = (m : ℝ) * |t - s| ^ α := by ring
        _ ≤ max L_k (m : ℝ) * |t - s| ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right L_k (m : ℝ))
            (Real.rpow_nonneg (abs_nonneg _) _)

private lemma continuousOn_wholeSpace_left
    {α M L_g K_V : ℝ} {b_g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V_g : ℝ → EuclideanSpace ℝ ι → ℝ} (hbV : IsGlobalDriftPot α M L_g K_V b_g V_g)
    {S : Set (ℝ × EuclideanSpace ℝ ι)} {u : ℝ} (y : EuclideanSpace ℝ ι)
    (hS : ∀ p ∈ S, p.1 < u) :
    ContinuousOn (Function.uncurry fun s z ↦ wholeSpacePenalizedKernel b_g V_g s z u y) S := by
  have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((p.1, p.2), (u, y))) :=
    continuous_id.prodMk continuous_const
  have hmaps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((p.1, p.2), (u, y)))
      S {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
    fun p hp ↦ hS p hp
  have hcomp := (continuousOn_wholeSpacePenalizedKernel hbV).comp hmap.continuousOn hmaps
  exact hcomp.congr fun p _ ↦ rfl

private lemma continuousOn_approxKernel_left
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} {α M L : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    {S : Set (ℝ × EuclideanSpace ℝ ι)} {u : ℝ} (y : EuclideanSpace ℝ ι)
    (hS : ∀ p ∈ S, p.1 < u) :
    ContinuousOn (Function.uncurry fun s z ↦ approxKernel Q b k m s z u y) S := by
  obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
  exact continuousOn_wholeSpace_left (hglob m) y hS

private lemma heatKernel_le_peak {τ : ℝ} (hτ : 0 < τ) (ξ : EuclideanSpace ℝ ι) :
    TauCeti.heatKernel τ ξ ≤
      (4 * Real.pi * τ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) := by
  rw [TauCeti.heatKernel_apply τ ξ]
  have hexp_le : Real.exp (-‖ξ‖ ^ 2 / (4 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖ξ‖)) (by positivity))
  have hpref_nn : 0 ≤ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) :=
    Real.rpow_nonneg (by positivity) _
  exact mul_le_of_le_one_right hpref_nn hexp_le

omit [Fintype ι] in
private lemma rpow_four_pi_neg_half_mono {d τ₁ τ₂ : ℝ} (hd : 0 ≤ d) (hτ₁ : 0 < τ₁)
    (hlep : τ₁ ≤ τ₂) :
    (4 * Real.pi * τ₂) ^ (-d / 2) ≤ (4 * Real.pi * τ₁) ^ (-d / 2) :=
  Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left hlep (by positivity)) (by linarith)

private lemma integrable_heatKernel_sub {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (y - x)) := by
  refine Integrable.of_integral_ne_zero ?_
  have hshift : (fun y : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (y - x)) =
      fun y ↦ TauCeti.heatKernel τ (y + (-x)) := by
    ext y
    rw [sub_eq_add_neg]
  rw [hshift, integral_add_right_eq_self (TauCeti.heatKernel τ) (-x),
    TauCeti.integral_heatKernel hτ]
  exact one_ne_zero

private lemma tendsto_heatKernel_cocompact {τ : ℝ} (hτ : 0 < τ) (y : EuclideanSpace ℝ ι) :
    Tendsto (fun x : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (y - x))
      (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set pref : ℝ := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2)
  have hpref_pos : 0 < pref := Real.rpow_pos_of_pos (by positivity) _
  set L_cut : ℝ := max 0 (4 * τ * Real.log (2 * pref / ε))
  set S : ℝ := Real.sqrt L_cut
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg L_cut
  set R : ℝ := S + 1
  have hK : IsCompact (Metric.closedBall y R) := ProperSpace.isCompact_closedBall y R
  filter_upwards [hK.compl_mem_cocompact] with x hx_out
  have hdist_gt : R < ‖y - x‖ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hx_out
    exact hx_out
  have hS_lt : S < ‖y - x‖ := (by linarith : S < R).trans hdist_gt
  have hsq_gt : L_cut < ‖y - x‖ ^ 2 := by
    have hsq := sq_lt_sq' (by linarith) hS_lt
    rwa [Real.sq_sqrt (le_max_left 0 _)] at hsq
  have hlog_lt : 4 * τ * Real.log (2 * pref / ε) < ‖y - x‖ ^ 2 :=
    (le_max_right 0 _).trans_lt hsq_gt
  have hdiv_lt : -‖y - x‖ ^ 2 / (4 * τ) < -Real.log (2 * pref / ε) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * τ)]
    linarith
  have hexp_lt : Real.exp (-‖y - x‖ ^ 2 / (4 * τ)) < ε / (2 * pref) := by
    calc
      Real.exp (-‖y - x‖ ^ 2 / (4 * τ))
        < Real.exp (-Real.log (2 * pref / ε)) := Real.exp_lt_exp.mpr hdiv_lt
      _ = (2 * pref / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hε)]
      _ = ε / (2 * pref) := inv_div _ _
  have hval_pos : 0 ≤ TauCeti.heatKernel τ (y - x) := (TauCeti.heatKernel_pos hτ (y - x)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_pos, TauCeti.heatKernel_apply]
  calc
    pref * Real.exp (-‖y - x‖ ^ 2 / (4 * τ))
      < pref * (ε / (2 * pref)) := mul_lt_mul_of_pos_left hexp_lt hpref_pos
    _ = ε / 2 := by field_simp [hpref_pos.ne']
    _ < ε := half_lt_self hε

private lemma approxKernel_nonneg {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    0 ≤ approxKernel Q b k m t x u y := by
  obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
  exact wholeSpacePenalizedKernel_nonneg (hglob m) t x u y

private lemma approxKernel_antitone {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    Antitone (fun m : ℕ ↦ approxKernel Q b k m t x u y) := by
  obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
  intro m₁ m₂ hm
  exact wholeSpacePenalizedKernel_anti_pot (hglob m₁) (hglob m₂) (stagePot_mono Q k hm) t x u y

private lemma tendsto_approxKernel_stageKernel {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    Tendsto (fun m : ℕ ↦ approxKernel Q b k m t x u y) atTop
      (𝓝 (stageKernel Q b k t x u y)) :=
  tendsto_atTop_ciInf (approxKernel_antitone hb k t x u y)
    ⟨0, mem_lowerBounds.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ approxKernel_nonneg hb k m t x u y⟩

private lemma stageKernel_nonneg {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    0 ≤ stageKernel Q b k t x u y :=
  le_ciInf fun m ↦ approxKernel_nonneg hb k m t x u y

private lemma stageKernel_le_approxKernel {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    stageKernel Q b k t x u y ≤ approxKernel Q b k m t x u y :=
  ciInf_le ⟨0, mem_lowerBounds.mpr fun _ ⟨n, hn⟩ ↦ hn ▸ approxKernel_nonneg hb k n t x u y⟩ m

private lemma approxKernel_le_zero_pot {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    approxKernel Q b k m t x u y ≤
      wholeSpacePenalizedKernel (stageDrift Q b k) 0 t x u y := by
  have h0 : approxKernel Q b k 0 t x u y =
      wholeSpacePenalizedKernel (stageDrift Q b k) 0 t x u y := by
    dsimp only [approxKernel]
    rw [stagePot_zero]
  rw [← h0]
  exact approxKernel_antitone hb k t x u y (Nat.zero_le m)

private lemma exists_uniform_gaussian_bound [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) :
    ∃ C₀ > 0, ∀ (k m : ℕ) ⦃t u : ℝ⦄, t < u → ∀ x y,
      approxKernel Q b k m t x u y ≤
        C₀ * Real.exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x) ∧
      stageKernel Q b k t x u y ≤
        C₀ * Real.exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x) := by
  obtain ⟨C₀, hC₀, hgauss⟩ :=
    exists_wholeSpacePenalizedKernel_zero_gaussian_bound ι M hb.2.2.1
  refine ⟨C₀, hC₀, fun k m t u htu x y ↦ ?_⟩
  obtain ⟨_, _, hglob0, _⟩ := exists_stage_isGlobalDriftPot hb k
  have h0 := hgauss hglob0 htu x y
  have hm := (approxKernel_le_zero_pot hb k m t x u y).trans h0
  exact ⟨hm, (stageKernel_le_approxKernel hb k m t x u y).trans hm⟩

private lemma uniform_slab_peak_bound
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hgauss : ∀ (k m : ℕ) ⦃t u : ℝ⦄, t < u → ∀ x y,
      approxKernel Q b k m t x u y ≤
        C₀ * Real.exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x))
    (a : ℝ) {u₁ u : ℝ} (hu₁u : u₁ < u) :
    ∃ K_slab > 0, ∀ (k m : ℕ), ∀ s ∈ Icc a u₁, ∀ x y,
      approxKernel Q b k m s x u y ≤ K_slab := by
  set d_val : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hd_nn : 0 ≤ d_val := Nat.cast_nonneg _
  set K_slab : ℝ := C₀ * Real.exp (C₀ * (u - a)) * (4 * Real.pi * (u - u₁)) ^ (-d_val / 2)
  have hτ_min : 0 < u - u₁ := sub_pos.mpr hu₁u
  have hK_pos : 0 < K_slab := by
    have hp : 0 < (4 * Real.pi * (u - u₁)) ^ (-d_val / 2) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨K_slab, hK_pos, fun k m s hs x y ↦ ?_⟩
  have hsu : s < u := hs.2.trans_lt hu₁u
  have hexp_le : Real.exp (C₀ * (u - s)) ≤ Real.exp (C₀ * (u - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hC₀.le)
  have hhk_le : TauCeti.heatKernel (u - s) (y - x) ≤ (4 * Real.pi * (u - u₁)) ^ (-d_val / 2) :=
    (heatKernel_le_peak (sub_pos.mpr hsu) (y - x)).trans
      (rpow_four_pi_neg_half_mono hd_nn hτ_min (by linarith [hs.2]))
  calc
    approxKernel Q b k m s x u y
      ≤ C₀ * Real.exp (C₀ * (u - s)) * TauCeti.heatKernel (u - s) (y - x) :=
        hgauss k m hsu x y
    _ ≤ C₀ * Real.exp (C₀ * (u - a)) * (4 * Real.pi * (u - u₁)) ^ (-d_val / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC₀.le) hhk_le
          (TauCeti.heatKernel_pos (sub_pos.mpr hsu) (y - x)).le (by positivity)

private lemma uniform_exterior_killing_bound
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hgauss : ∀ (k m : ℕ) ⦃t u : ℝ⦄, t < u → ∀ x y,
      approxKernel Q b k m t x u y ≤
        C₀ * Real.exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x))
    (k : ℕ) (a : ℝ) {u₁ u : ℝ} (hu₁u : u₁ < u) (y : EuclideanSpace ℝ ι) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ s₀ ∈ Icc a u₁, ∀ z₀ : EuclideanSpace ℝ ι,
        (s₀, z₀) ∉ domainExhaustion Q (2 * k + 2) →
        approxKernel Q b k m s₀ z₀ u y ≤ η m := by
  obtain ⟨c_k, hc_pos, hc_le⟩ := exists_pos_le_killingProfile_of_notMem Q k
  set δ : ℝ := c_k / 4
  have hδ : 0 < δ := by positivity
  set τ_min : ℝ := min δ ((u - u₁) / 2)
  have hτ_pos : 0 < τ_min := lt_min hδ (half_pos (sub_pos.mpr hu₁u))
  have hu_mid : u₁ + τ_min < u := by
    have hle : τ_min ≤ (u - u₁) / 2 := min_le_right _ _
    linarith
  obtain ⟨K₀, hK₀, hK_bound⟩ := uniform_slab_peak_bound hC₀ hgauss a hu_mid
  refine ⟨fun m ↦ killingBarrierBound ι M K₀ δ τ_min ((m : ℝ) * (c_k / 2)),
    tendsto_killingBarrierBound_atTop hb.2.2.1 K₀ hδ hτ_pos (half_pos hc_pos),
    fun m hm s₀ hs₀ z₀ hnot ↦ ?_⟩
  obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hμ_pos : 0 < (m : ℝ) * (c_k / 2) := mul_pos hm_pos (half_pos hc_pos)
  have hcont : ContinuousOn
      (Function.uncurry fun s z ↦ approxKernel Q b k m s z u y)
      (Icc s₀ (s₀ + τ_min) ×ˢ Metric.closedBall z₀ δ) :=
    continuousOn_approxKernel_left hb k m y fun p hp ↦ by
      have hp_top : p.1 ≤ s₀ + τ_min := hp.1.2
      linarith [hs₀.2, hu_mid]
  have hbar := le_killing_barrier_of_pot_ge (t₀ := s₀) (t₁ := s₀ + τ_min)
    (b := stageDrift Q b k) (V := stagePot Q k m)
    (v := fun s z ↦ approxKernel Q b k m s z u y)
    (by linarith) hδ hK₀.le hb.2.2.1 hμ_pos hcont
    (fun s hs z _ ↦ hK_bound k m s ⟨hs₀.1.trans hs.1, hs.2.trans (by linarith [hs₀.2])⟩ z y)
    (fun s _ z _ ↦ (hglob m).norm_drift_le s z)
    (fun s hs z hz ↦ by
      have hsp := abs_killingProfile_sub_le_space Q k s z z₀
      have htm := abs_killingProfile_sub_le_time Q k zero_lt_one le_rfl s s₀ z₀
      rw [Real.rpow_one, one_mul] at htm
      have hzn : ‖z - z₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have hsn : |s - s₀| < δ := by
        rw [abs_of_pos (sub_pos.mpr hs.1)]
        exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le (min_le_left _ _)
      have hkp_z₀ : c_k ≤ killingProfile Q k s₀ z₀ := hc_le s₀ z₀ hnot
      have hkp_ge : c_k / 2 ≤ killingProfile Q k s z := by
        have h1 : killingProfile Q k s₀ z₀ - killingProfile Q k s z₀ ≤ |s - s₀| := by
          linarith [abs_sub_comm (killingProfile Q k s z₀) (killingProfile Q k s₀ z₀),
            le_abs_self (killingProfile Q k s₀ z₀ - killingProfile Q k s z₀), htm]
        have h2 : killingProfile Q k s z₀ - killingProfile Q k s z ≤ ‖z - z₀‖ := by
          linarith [abs_sub_comm (killingProfile Q k s z) (killingProfile Q k s z₀),
            le_abs_self (killingProfile Q k s z₀ - killingProfile Q k s z), hsp]
        dsimp only [δ] at hzn hsn
        linarith
      dsimp only [stagePot]
      exact mul_le_mul_of_nonneg_left hkp_ge hm_pos.le)
    (fun s hs z _ ↦ by
      have hsu : s < u := lt_trans hs.2 (by linarith [hs₀.2, hu_mid])
      obtain ⟨v_s, hdt, hcd, hpde⟩ :=
        solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel (hglob m) hsu z y
      dsimp only [approxKernel]
      exact ⟨v_s, hdt, hcd, le_of_eq hpde.symm⟩)
  simpa only [add_sub_cancel_left] using hbar

private lemma stageKernel_eq_zero_of_notMem_closure [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    {t u : ℝ} {x y : EuclideanSpace ℝ ι}
    (hnot : (t, x) ∉ closure (domainExhaustion Q (2 * k + 1))) :
    stageKernel Q b k t x u y = 0 := by
  rcases le_or_gt u t with hut | htu
  · refine le_antisymm ?_ (stageKernel_nonneg hb k t x u y)
    refine (stageKernel_le_approxKernel hb k 0 t x u y).trans ?_
    dsimp only [approxKernel]
    rw [wholeSpacePenalizedKernel_of_le hut]
  · have hkp_ne : killingProfile Q k t x ≠ 0 :=
      fun h0 ↦ hnot ((mem_closure_domainExhaustion_iff_killingProfile_eq_zero Q k t x).mpr h0)
    have hkp_pos : 0 < killingProfile Q k t x :=
      lt_of_le_of_ne (killingProfile_bounds Q k t x).1 hkp_ne.symm
    set c₀ : ℝ := killingProfile Q k t x / 2
    have hc₀ : 0 < c₀ := half_pos hkp_pos
    set δ : ℝ := c₀ / 2
    have hδ : 0 < δ := half_pos hc₀
    set τ_min : ℝ := min δ ((u - t) / 2)
    have hτ : 0 < τ_min := lt_min hδ (half_pos (sub_pos.mpr htu))
    have ht1_lt : t + τ_min < u := by
      have hle : τ_min ≤ (u - t) / 2 := min_le_right _ _
      linarith
    obtain ⟨C₀, hC₀, hboth⟩ := exists_uniform_gaussian_bound hb
    obtain ⟨K₀, hK₀, hK_bd⟩ := uniform_slab_peak_bound hC₀
      (fun j m s r hsr z w ↦ (hboth j m hsr z w).1) t ht1_lt
    obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
    have hle_bar : ∀ (m : ℕ), 1 ≤ m →
        stageKernel Q b k t x u y ≤
          killingBarrierBound ι M K₀ δ τ_min ((m : ℝ) * c₀) := by
      intro m hm
      refine (stageKernel_le_approxKernel hb k m t x u y).trans ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
      have hcont := continuousOn_approxKernel_left hb k m y
        (S := Icc t (t + τ_min) ×ˢ Metric.closedBall x δ)
        fun p hp ↦ hp.1.2.trans_lt ht1_lt
      have hbar := le_killing_barrier_of_pot_ge (t₀ := t) (t₁ := t + τ_min)
        (b := stageDrift Q b k) (V := stagePot Q k m)
        (v := fun s z ↦ approxKernel Q b k m s z u y)
        (by linarith) hδ hK₀.le hb.2.2.1 (mul_pos hm_pos hc₀) hcont
        (fun s hs z _ ↦ hK_bd k m s hs z y)
        (fun s _ z _ ↦ (hglob m).norm_drift_le s z)
        (fun s hs z hz ↦ by
          have hsp := abs_killingProfile_sub_le_space Q k s z x
          have htm := abs_killingProfile_sub_le_time Q k zero_lt_one le_rfl s t x
          rw [Real.rpow_one, one_mul] at htm
          have hzn : ‖z - x‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
          have hsn : |s - t| < δ := by
            rw [abs_of_pos (sub_pos.mpr hs.1)]
            exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le (min_le_left _ _)
          have hge : c₀ ≤ killingProfile Q k s z := by
            have h1 : killingProfile Q k t x - killingProfile Q k s x ≤ |s - t| := by
              linarith [abs_sub_comm (killingProfile Q k s x) (killingProfile Q k t x),
                le_abs_self (killingProfile Q k t x - killingProfile Q k s x), htm]
            have h2 : killingProfile Q k s x - killingProfile Q k s z ≤ ‖z - x‖ := by
              linarith [abs_sub_comm (killingProfile Q k s z) (killingProfile Q k s x),
                le_abs_self (killingProfile Q k s x - killingProfile Q k s z), hsp]
            dsimp only [c₀, δ] at hzn hsn ⊢
            linarith
          dsimp only [stagePot]
          exact mul_le_mul_of_nonneg_left hge hm_pos.le)
        (fun s hs z _ ↦ by
          obtain ⟨v_s, hdt, hcd, hpde⟩ :=
            solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel (hglob m)
              (lt_trans hs.2 ht1_lt) z y
          dsimp only [approxKernel]
          exact ⟨v_s, hdt, hcd, le_of_eq hpde.symm⟩)
      simpa only [add_sub_cancel_left] using hbar
    have htend := tendsto_killingBarrierBound_atTop (ι := ι) hb.2.2.1 K₀ hδ hτ hc₀
    exact le_antisymm (ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hle_bar⟩))
      (stageKernel_nonneg hb k t x u y)

private lemma stageKernel_mono_step [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    {t u : ℝ} {x y : EuclideanSpace ℝ ι}
    (hy : (u, y) ∈ domainExhaustion Q (2 * k + 1)) :
    stageKernel Q b k t x u y ≤ stageKernel Q b (k + 1) t x u y := by
  rcases le_or_gt u t with hut | htu
  · have h0 : stageKernel Q b k t x u y ≤ 0 := by
      refine (stageKernel_le_approxKernel hb k 0 t x u y).trans ?_
      dsimp only [approxKernel]
      rw [wholeSpacePenalizedKernel_of_le hut]
    exact h0.trans (stageKernel_nonneg hb (k + 1) t x u y)
  · by_cases htx : (t, x) ∈ closure (domainExhaustion Q (2 * k + 1))
    · set U : Set (ℝ × EuclideanSpace ℝ ι) := domainExhaustion Q (2 * k + 2)
      have hU : IsBoundedOpenSpaceTime U := isBoundedOpenSpaceTime_domainExhaustion hQ (2 * k + 2)
      have htx_clU : (t, x) ∈ closure U :=
        subset_closure (closure_domainExhaustion_subset Q (2 * k + 1) htx)
      have hU_open_y : IsOpen (domainExhaustion Q (2 * k + 1)) :=
        (isBoundedOpenSpaceTime_domainExhaustion hQ (2 * k + 1)).isOpen
      obtain ⟨r_y, hr_y, hball_y⟩ := Metric.isOpen_iff.mp hU_open_y (u, y) hy
      obtain ⟨_, _, hglob_k0, hglob_k⟩ := exists_stage_isGlobalDriftPot hb k
      obtain ⟨_, _, _, hglob_k1⟩ := exists_stage_isGlobalDriftPot hb (k + 1)
      obtain ⟨C₀, hC₀, hboth⟩ := exists_uniform_gaussian_bound hb
      refine le_ciInf fun m ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have heq_near_y : ∀ s ∈ Icc (u - r_y / 2) u, ∀ z ∈ Metric.ball y (r_y / 2),
          stageDrift Q b k s z = stageDrift Q b (k + 1) s z ∧
          (0 : ℝ → EuclideanSpace ℝ ι → ℝ) s z = stagePot Q (k + 1) m s z := by
        intro s hs z hz
        have hmem1 : (s, z) ∈ domainExhaustion Q (2 * k + 1) := by
          refine hball_y (Metric.mem_ball.mpr ?_)
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · change |s - u| < r_y
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
            linarith [hs.1, hr_y]
          · change dist z y < r_y
            exact (Metric.mem_ball.mp hz).trans (half_lt_self hr_y)
        have hmem_k2 : (s, z) ∈ domainExhaustion Q (2 * k + 2) :=
          domainExhaustion_mono Q (by omega) hmem1
        have hmem_k1_2 : (s, z) ∈ domainExhaustion Q (2 * (k + 1) + 2) :=
          domainExhaustion_mono Q (by omega) hmem1
        have hmem_k1_cl : (s, z) ∈ closure (domainExhaustion Q (2 * (k + 1) + 1)) :=
          subset_closure (domainExhaustion_mono Q (by omega) hmem1)
        refine ⟨?_, ?_⟩
        · dsimp only [stageDrift]
          rw [localizedDrift_eq_of_mem_domainExhaustion b k hmem_k2,
            localizedDrift_eq_of_mem_domainExhaustion b (k + 1) hmem_k1_2]
        · dsimp only [Pi.zero_apply, stagePot]
          rw [(mem_closure_domainExhaustion_iff_killingProfile_eq_zero Q (k + 1) s z).mp
            hmem_k1_cl, mul_zero]
      have htend_u := tendstoUniformly_sub_wholeSpacePenalizedKernel_of_eqOn
        hglob_k0 (hglob_k1 m) (half_pos hr_y) (half_pos hr_y)
        (Metric.mem_ball_self (by positivity : 0 < r_y / 2 / 2)) heq_near_y
      have hev_u := Metric.tendstoUniformly_iff.mp htend_u ε hε
      rw [eventually_nhdsWithin_iff] at hev_u
      obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.eventually_nhds_iff.mp hev_u
      set u₁ : ℝ := u - min ((u - t) / 2) (δ_u / 2)
      have htu₁ : t < u₁ := by
        have hle : min ((u - t) / 2) (δ_u / 2) ≤ (u - t) / 2 := min_le_left _ _
        linarith
      have hu₁u : u₁ < u := by
        have hpos : 0 < min ((u - t) / 2) (δ_u / 2) :=
          lt_min (half_pos (sub_pos.mpr htu)) (half_pos hδ_u)
        linarith
      have hterm_u₁ : ∀ z : EuclideanSpace ℝ ι,
          wholeSpacePenalizedKernel (stageDrift Q b k) 0 u₁ z u y -
            approxKernel Q b (k + 1) m u₁ z u y ≤ ε := by
        intro z
        have hdist_u₁ : dist u₁ u < δ_u := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₁u), neg_sub]
          have hle : min ((u - t) / 2) (δ_u / 2) ≤ δ_u / 2 := min_le_right _ _
          linarith
        have hd := hball_u hdist_u₁ hu₁u z
        rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hd
        exact (le_abs_self _).trans hd.le
      obtain ⟨η_seq, hη_tend, hη_lat⟩ := uniform_exterior_killing_bound hb hC₀
        (fun j n s r hsr z w ↦ (hboth j n hsr z w).1) k t hu₁u y
      obtain ⟨N_lat, hN_lat⟩ := Metric.tendsto_atTop.mp hη_tend ε hε
      set m' : ℕ := max N_lat 1
      have hm'_ge1 : 1 ≤ m' := le_max_right _ _
      have hη_m' : η_seq m' ≤ ε := by
        have hd := hN_lat m' (le_max_left _ _)
        rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans hd.le
      set D : ℝ → EuclideanSpace ℝ ι → ℝ :=
        fun s z ↦ approxKernel Q b k m' s z u y - approxKernel Q b (k + 1) m s z u y
      have hcont_D : ContinuousOn (Function.uncurry D)
          ((Icc t u₁ ×ˢ Set.univ) ∩ closure U) :=
        (continuousOn_approxKernel_left hb k m' y (S := (Icc t u₁ ×ˢ Set.univ) ∩ closure U)
          fun p hp ↦ hp.1.1.2.trans_lt hu₁u).sub
          (continuousOn_approxKernel_left hb (k + 1) m y (S := (Icc t u₁ ×ˢ Set.univ) ∩ closure U)
            fun p hp ↦ hp.1.1.2.trans_lt hu₁u)
      have hsub_D : ∀ s ∈ Ico t u₁, ∀ z, (s, z) ∈ U → ∃ d_s : ℝ,
          HasDerivAt (fun τ ↦ D τ z) d_s s ∧ ContDiffAt ℝ 2 (D s) z ∧
          0 ≤ d_s + (1 / 2 : ℝ) * Δ (D s) z + fderiv ℝ (D s) z (b s z) := by
        intro s hs z hzU
        have hsu : s < u := lt_trans hs.2 hu₁u
        have hbk : stageDrift Q b k s z = b s z :=
          localizedDrift_eq_of_mem_domainExhaustion b k hzU
        have hbk1 : stageDrift Q b (k + 1) s z = b s z :=
          localizedDrift_eq_of_mem_domainExhaustion b (k + 1)
            (domainExhaustion_mono Q (by omega) hzU)
        have hVk1 : stagePot Q (k + 1) m s z = 0 := by
          dsimp only [stagePot]
          have hcl : (s, z) ∈ closure (domainExhaustion Q (2 * (k + 1) + 1)) := by
            have hsub3 := closure_domainExhaustion_subset Q (2 * k + 2) (subset_closure hzU)
            have heq_idx : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
            rw [heq_idx] at hsub3
            exact subset_closure hsub3
          rw [(mem_closure_domainExhaustion_iff_killingProfile_eq_zero Q (k + 1) s z).mp hcl,
            mul_zero]
        obtain ⟨v1_t, hdt1, hcd1, hpde1⟩ :=
          solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel (hglob_k m') hsu z y
        obtain ⟨v2_t, hdt2, hcd2, hpde2⟩ :=
          (solvesBackwardDriftHeatAt_wholeSpacePenalizedKernel_of_pot_eq_zero
            (hglob_k1 m) hsu z y hVk1).congr_drift hbk1
        have hcd1' : ContDiffAt ℝ 2 (fun w ↦ approxKernel Q b k m' s w u y) z := hcd1
        have hcd2' : ContDiffAt ℝ 2 (fun w ↦ approxKernel Q b (k + 1) m s w u y) z := hcd2
        refine ⟨v1_t - v2_t, hdt1.sub hdt2, hcd1'.sub hcd2', ?_⟩
        dsimp only [D]
        rw [laplacian_fun_sub_apply hcd1' hcd2', fderiv_fun_sub_apply hcd1' hcd2' (b s z)]
        rw [hbk] at hpde1
        have hnn_pot : 0 ≤ stagePot Q k m' s z *
            wholeSpacePenalizedKernel (stageDrift Q b k) (stagePot Q k m') s z u y :=
          mul_nonneg ((hglob_k m').pot_nonneg s z) (approxKernel_nonneg hb k m' s z u y)
        dsimp only [approxKernel]
        linarith
      have hmax := le_of_backwardSubsolution_zero_pot_on_boundedOpen hU htu₁ hcont_D
        (fun z _ ↦ (sub_le_sub_right (approxKernel_le_zero_pot hb k m' u₁ z u y) _).trans
          (hterm_u₁ z))
        (fun s hs z hbd ↦ by
          have h1 := hη_lat m' hm'_ge1 s hs z hbd.2
          have h2 := approxKernel_nonneg hb (k + 1) m s z u y
          dsimp only [D]
          linarith)
        hsub_D t ⟨le_rfl, htu₁.le⟩ x htx_clU
      have hsk_le := stageKernel_le_approxKernel hb k m' t x u y
      dsimp only [D] at hmax
      linarith
    · rw [stageKernel_eq_zero_of_notMem_closure hb k htx]
      exact stageKernel_nonneg hb (k + 1) t x u y

private lemma gatedStageKernel_mono [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (u : ℝ) (y : EuclideanSpace ℝ ι) :
    Monotone (fun k : ℕ ↦ gatedStageKernel Q b k t x u y) := by
  classical
  refine monotone_nat_of_le_succ fun k ↦ ?_
  dsimp only [gatedStageKernel]
  split_ifs with hk hk1
  · exact stageKernel_mono_step hQ hb k hk
  · exact absurd (domainExhaustion_mono Q (by omega) hk) hk1
  · exact stageKernel_nonneg hb (k + 1) t x u y
  · exact le_rfl

private lemma gatedStageKernel_nonneg {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (u : ℝ) (y : EuclideanSpace ℝ ι) :
    0 ≤ gatedStageKernel Q b k t x u y := by
  classical
  dsimp only [gatedStageKernel]
  split_ifs
  · exact stageKernel_nonneg hb k t x u y
  · exact le_rfl

private lemma gatedStageKernel_le_stageKernel {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (u : ℝ) (y : EuclideanSpace ℝ ι) :
    gatedStageKernel Q b k t x u y ≤ stageKernel Q b k t x u y := by
  classical
  dsimp only [gatedStageKernel]
  split_ifs
  · exact le_rfl
  · exact stageKernel_nonneg hb k t x u y

private lemma bddAbove_gatedStageKernel [Nonempty ι] {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (u : ℝ) (y : EuclideanSpace ℝ ι) :
    BddAbove (Set.range fun k : ℕ ↦ gatedStageKernel Q b k t x u y) := by
  rcases le_or_gt u t with hut | htu
  · refine ⟨0, mem_upperBounds.mpr fun _ ⟨k, hk⟩ ↦ ?_⟩
    rw [← hk]
    refine (gatedStageKernel_le_stageKernel hb k t x u y).trans
      ((stageKernel_le_approxKernel hb k 0 t x u y).trans ?_)
    dsimp only [approxKernel]
    rw [wholeSpacePenalizedKernel_of_le hut]
  · obtain ⟨C₀, _, hboth⟩ := exists_uniform_gaussian_bound hb
    refine ⟨C₀ * Real.exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x),
      mem_upperBounds.mpr fun _ ⟨k, hk⟩ ↦ ?_⟩
    rw [← hk]
    exact (gatedStageKernel_le_stageKernel hb k t x u y).trans (hboth k 0 htu x y).2

private lemma tendsto_gatedStageKernel_parabolicDirichletKernel [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t u : ℝ} {x : EuclideanSpace ℝ ι} (htu : t < u) (hx : (t, x) ∈ Q)
    (y : EuclideanSpace ℝ ι) :
    Tendsto (fun k : ℕ ↦ gatedStageKernel Q b k t x u y) atTop
      (𝓝 (parabolicDirichletKernel Q b t x u y)) := by
  classical
  rw [parabolicDirichletKernel_eq_gated]
  by_cases hy : (u, y) ∈ Q
  · rw [ite_eq_left ⟨htu, hx, hy⟩]
    exact tendsto_atTop_ciSup (gatedStageKernel_mono hQ hb t x u y)
      (bddAbove_gatedStageKernel hb t x u y)
  · rw [ite_eq_right fun h ↦ hy h.2.2]
    have hzero : ∀ k : ℕ, gatedStageKernel Q b k t x u y = 0 := fun k ↦
      ite_eq_right fun hm ↦ hy (domainExhaustion_subset Q (2 * k + 1) hm)
    simpa only [hzero] using tendsto_const_nhds

private lemma tendsto_stageKernel_parabolicDirichletKernel_of_mem [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) {t u : ℝ} {x y : EuclideanSpace ℝ ι}
    (htu : t < u) (hx : (t, x) ∈ Q) (hy : (u, y) ∈ Q) :
    Tendsto (fun k : ℕ ↦ stageKernel Q b k t x u y) atTop
      (𝓝 (parabolicDirichletKernel Q b t x u y)) := by
  classical
  have hmem_u : (u, y) ∈ ⋃ j : ℕ, domainExhaustion Q j := by rwa [iUnion_domainExhaustion hQ]
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hmem_u
  have hev : (fun k : ℕ ↦ gatedStageKernel Q b k t x u y) =ᶠ[atTop]
      fun k : ℕ ↦ stageKernel Q b k t x u y := by
    filter_upwards [eventually_ge_atTop j₀] with k hk
    exact ite_eq_left (domainExhaustion_mono Q (by omega) hj₀)
  exact (tendsto_gatedStageKernel_parabolicDirichletKernel hQ hb htu hx y).congr' hev

private lemma stageKernel_le_parabolicDirichletKernel_of_mem [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) {t u : ℝ} {x y : EuclideanSpace ℝ ι}
    (htu : t < u) (hx : (t, x) ∈ Q) (hy : (u, y) ∈ domainExhaustion Q (2 * k + 1)) :
    stageKernel Q b k t x u y ≤ parabolicDirichletKernel Q b t x u y := by
  classical
  have hg : gatedStageKernel Q b k t x u y = stageKernel Q b k t x u y := ite_eq_left hy
  rw [← hg, parabolicDirichletKernel_eq_gated,
    ite_eq_left ⟨htu, hx, domainExhaustion_subset Q (2 * k + 1) hy⟩]
  exact le_ciSup (bddAbove_gatedStageKernel hb t x u y) k

/-- Pointwise convergence and domination of the stage-`k` exterior-killed limit kernels
`⨅ m, wholeSpacePenalizedKernel (localizedDrift Q b k) (fun s z ↦ m * killingProfile Q k s z)`
to `parabolicDirichletKernel Q b` as `k → ∞`. -/
theorem tendsto_iInf_wholeSpacePenalizedKernel_parabolicDirichletKernel [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) {t u : ℝ} (htu : t < u)
    (x y : EuclideanSpace ℝ ι) :
    Tendsto (fun k : ℕ ↦
      @ite ℝ ((u, y) ∈ domainExhaustion Q (2 * k + 1)) (Classical.propDecidable _)
        (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun s z ↦ (m : ℝ) * killingProfile Q k s z) t x u y) 0)
      atTop (𝓝 (parabolicDirichletKernel Q b t x u y)) ∧
    (∀ k : ℕ, (u, y) ∈ domainExhaustion Q (2 * k + 1) →
      (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
        (fun s z ↦ (m : ℝ) * killingProfile Q k s z) t x u y) ≤
      parabolicDirichletKernel Q b t x u y) := by
  classical
  by_cases hx : (t, x) ∈ Q
  · exact ⟨tendsto_gatedStageKernel_parabolicDirichletKernel hQ hb htu hx y,
      fun k hy ↦ stageKernel_le_parabolicDirichletKernel_of_mem hb k htu hx hy⟩
  · have hzero : ∀ k : ℕ, stageKernel Q b k t x u y = 0 := fun k ↦
      stageKernel_eq_zero_of_notMem_closure hb k fun hm ↦
        hx (domainExhaustion_subset Q (2 * k + 2)
          (closure_domainExhaustion_subset Q (2 * k + 1) hm))
    have hp0 : parabolicDirichletKernel Q b t x u y = 0 :=
      parabolicDirichletKernel_eq_zero_of_not_mem Q b fun h ↦ hx h.2.1
    refine ⟨?_, fun k _ ↦ by change stageKernel Q b k t x u y ≤ _; rw [hzero k, hp0]⟩
    have hconst : (fun k : ℕ ↦
        @ite ℝ ((u, y) ∈ domainExhaustion Q (2 * k + 1)) (Classical.propDecidable _)
          (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun s z ↦ (m : ℝ) * killingProfile Q k s z) t x u y) 0) = fun _ ↦ 0 := by
      ext k
      change @ite ℝ ((u, y) ∈ domainExhaustion Q (2 * k + 1)) (Classical.propDecidable _)
        (stageKernel Q b k t x u y) 0 = 0
      rw [hzero k, ite_self]
    rw [hconst, hp0]
    exact tendsto_const_nhds

/-- Nonnegativity of `parabolicDirichletKernel` under `IsParabolicDriftOn`. -/
theorem parabolicDirichletKernel_nonneg [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    0 ≤ parabolicDirichletKernel Q b t x u y := by
  classical
  rw [parabolicDirichletKernel_eq_gated]
  split_ifs
  · exact le_trans (gatedStageKernel_nonneg hb 0 t x u y)
      (le_ciSup (bddAbove_gatedStageKernel hb t x u y) 0)
  · exact le_rfl

/-- Joint Borel measurability of `parabolicDirichletKernel`. -/
theorem measurable_parabolicDirichletKernel
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) :
    Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      parabolicDirichletKernel Q b q.1.1 q.1.2 q.2.1 q.2.2) := by
  classical
  have hm_approx : ∀ k m : ℕ,
      Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        approxKernel Q b k m q.1.1 q.1.2 q.2.1 q.2.2) := by
    intro k m
    obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
    exact measurable_wholeSpacePenalizedKernel (hglob m)
  have hm_stage : ∀ k : ℕ,
      Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        stageKernel Q b k q.1.1 q.1.2 q.2.1 q.2.2) :=
    fun k ↦ Measurable.iInf (hm_approx k)
  have hm_gated : ∀ k : ℕ,
      Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        gatedStageKernel Q b k q.1.1 q.1.2 q.2.1 q.2.2) := by
    intro k
    have hopen_k : IsOpen {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) |
        q.2 ∈ domainExhaustion Q (2 * k + 1)} :=
      (isBoundedOpenSpaceTime_domainExhaustion hQ (2 * k + 1)).isOpen.preimage continuous_snd
    exact Measurable.ite hopen_k.measurableSet (hm_stage k) measurable_const
  have hopen_dom : IsOpen {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) |
      q.1.1 < q.2.1 ∧ q.1 ∈ Q ∧ q.2 ∈ Q} :=
    (isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)).inter
      ((hQ.isOpen.preimage continuous_fst).inter (hQ.isOpen.preimage continuous_snd))
  exact Measurable.ite hopen_dom.measurableSet (Measurable.iSup hm_gated) measurable_const

/-- Spatial integrability and sub-Markov mass bound `∫ y, parabolicDirichletKernel Q b t x u y ≤ 1`
for `t < u` and `(t, x) ∈ Q`. -/
theorem integrable_and_integral_parabolicDirichletKernel_le_one [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t u : ℝ} (htu : t < u) {x : EuclideanSpace ℝ ι} (hx : (t, x) ∈ Q) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ parabolicDirichletKernel Q b t x u y) ∧
      ∫ y : EuclideanSpace ℝ ι, parabolicDirichletKernel Q b t x u y ≤ 1 := by
  classical
  obtain ⟨C₀, _, hboth⟩ := exists_uniform_gaussian_bound hb
  set G_dom : EuclideanSpace ℝ ι → ℝ :=
    fun y ↦ C₀ * Real.exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x)
  have hG_int : Integrable G_dom :=
    (integrable_heatKernel_sub (sub_pos.mpr htu) x).const_mul (C₀ * Real.exp (C₀ * (u - t)))
  have hmeas_y : Measurable (fun y : EuclideanSpace ℝ ι ↦ ((t, x), (u, y))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hstage_le_one : ∀ k : ℕ, ∫ y, gatedStageKernel Q b k t x u y ≤ 1 := by
    intro k
    obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
    have hm_meas : ∀ m : ℕ, AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ ι ↦ approxKernel Q b k m t x u y) volume :=
      fun m ↦ ((measurable_wholeSpacePenalizedKernel (hglob m)).comp hmeas_y).aestronglyMeasurable
    have hsk_meas : Measurable (fun y : EuclideanSpace ℝ ι ↦ stageKernel Q b k t x u y) :=
      Measurable.iInf fun m ↦ (measurable_wholeSpacePenalizedKernel (hglob m)).comp hmeas_y
    have htend_m := tendsto_integral_of_dominated_convergence G_dom hm_meas hG_int
      (fun m ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (approxKernel_nonneg hb k m t x u y)]
        exact (hboth k m htu x y).1)
      (Eventually.of_forall fun y ↦ tendsto_approxKernel_stageKernel hb k t x u y)
    have hint_sk_le1 : ∫ y, stageKernel Q b k t x u y ≤ 1 :=
      le_of_tendsto' htend_m fun m ↦ integral_wholeSpacePenalizedKernel_le_one (hglob m) htu x
    have hint_sk : Integrable (fun y ↦ stageKernel Q b k t x u y) := by
      refine hG_int.mono' hsk_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (stageKernel_nonneg hb k t x u y)]
      exact (hboth k 0 htu x y).2
    have hopen_u : IsOpen {y : EuclideanSpace ℝ ι | (u, y) ∈ domainExhaustion Q (2 * k + 1)} :=
      (isBoundedOpenSpaceTime_domainExhaustion hQ (2 * k + 1)).isOpen.preimage
        (continuous_const.prodMk continuous_id)
    have hint_gk : Integrable (fun y ↦ gatedStageKernel Q b k t x u y) := by
      refine hint_sk.mono'
        (Measurable.ite hopen_u.measurableSet hsk_meas measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (gatedStageKernel_nonneg hb k t x u y)]
      exact gatedStageKernel_le_stageKernel hb k t x u y
    exact (integral_mono hint_gk hint_sk
      (fun y ↦ gatedStageKernel_le_stageKernel hb k t x u y)).trans hint_sk_le1
  have hgk_meas : ∀ k : ℕ, AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ ι ↦ gatedStageKernel Q b k t x u y) volume := by
    intro k
    obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
    have hopen_u : IsOpen {y : EuclideanSpace ℝ ι | (u, y) ∈ domainExhaustion Q (2 * k + 1)} :=
      (isBoundedOpenSpaceTime_domainExhaustion hQ (2 * k + 1)).isOpen.preimage
        (continuous_const.prodMk continuous_id)
    exact (Measurable.ite hopen_u.measurableSet
      (Measurable.iInf fun m ↦ (measurable_wholeSpacePenalizedKernel (hglob m)).comp hmeas_y)
      measurable_const).aestronglyMeasurable
  have hp_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ parabolicDirichletKernel Q b t x u y) := by
    refine hG_int.mono'
      ((measurable_parabolicDirichletKernel hQ hb).comp hmeas_y).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (parabolicDirichletKernel_nonneg hb t x u y)]
    exact le_of_tendsto (tendsto_gatedStageKernel_parabolicDirichletKernel hQ hb htu hx y)
      (Eventually.of_forall fun k ↦
        (gatedStageKernel_le_stageKernel hb k t x u y).trans (hboth k 0 htu x y).2)
  have htend_k := tendsto_integral_of_dominated_convergence G_dom hgk_meas hG_int
    (fun k ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (gatedStageKernel_nonneg hb k t x u y)]
      exact (gatedStageKernel_le_stageKernel hb k t x u y).trans (hboth k 0 htu x y).2)
    (Eventually.of_forall fun y ↦
      tendsto_gatedStageKernel_parabolicDirichletKernel hQ hb htu hx y)
  exact ⟨hp_int, le_of_tendsto' htend_k hstage_le_one⟩

/-- Chapman–Kolmogorov semigroup identity for `parabolicDirichletKernel`. -/
theorem parabolicDirichletKernel_chapman_kolmogorov [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t s u : ℝ} (hts : t < s) (hsu : s < u)
    {x y : EuclideanSpace ℝ ι} (hx : (t, x) ∈ Q) (hy : (u, y) ∈ Q) :
    parabolicDirichletKernel Q b t x u y =
      ∫ z : EuclideanSpace ℝ ι,
        parabolicDirichletKernel Q b t x s z * parabolicDirichletKernel Q b s z u y := by
  obtain ⟨C₀, hC₀, hboth⟩ := exists_uniform_gaussian_bound hb
  obtain ⟨K_su, hK_su, hK_su_bd⟩ := uniform_slab_peak_bound hC₀
    (fun j m r₁ r₂ hr z w ↦ (hboth j m hr z w).1) s hsu
  set G_z : EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ (C₀ * Real.exp (C₀ * (s - t)) * TauCeti.heatKernel (s - t) (z - x)) * K_su
  have hGz_int : Integrable G_z :=
    ((integrable_heatKernel_sub (sub_pos.mpr hts) x).const_mul
      (C₀ * Real.exp (C₀ * (s - t)))).mul_const K_su
  have hm1 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((t, x), (s, z))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm2 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((s, z), (u, y))) :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  have hsk_ck : ∀ k : ℕ,
      stageKernel Q b k t x u y =
        ∫ z, stageKernel Q b k t x s z * stageKernel Q b k s z u y := by
    intro k
    obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
    have hm_prod_meas : ∀ m : ℕ, AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ ι ↦
          approxKernel Q b k m t x s z * approxKernel Q b k m s z u y) volume :=
      fun m ↦ (((measurable_wholeSpacePenalizedKernel (hglob m)).comp hm1).mul
        ((measurable_wholeSpacePenalizedKernel (hglob m)).comp hm2)).aestronglyMeasurable
    have htend_m := tendsto_integral_of_dominated_convergence G_z hm_prod_meas hGz_int
      (fun m ↦ Eventually.of_forall fun z ↦ by
        have hn1 := approxKernel_nonneg hb k m t x s z
        have hn2 := approxKernel_nonneg hb k m s z u y
        rw [Real.norm_of_nonneg (mul_nonneg hn1 hn2)]
        have hdom1_nn : 0 ≤ C₀ * Real.exp (C₀ * (s - t)) * TauCeti.heatKernel (s - t) (z - x) :=
          mul_nonneg (mul_nonneg hC₀.le (Real.exp_pos _).le)
            (TauCeti.heatKernel_pos (sub_pos.mpr hts) (z - x)).le
        exact mul_le_mul (hboth k m hts x z).1 (hK_su_bd k m s ⟨le_rfl, le_rfl⟩ z y) hn2 hdom1_nn)
      (Eventually.of_forall fun z ↦ (tendsto_approxKernel_stageKernel hb k t x s z).mul
        (tendsto_approxKernel_stageKernel hb k s z u y))
    have heq_m : ∀ m : ℕ,
        approxKernel Q b k m t x u y =
          ∫ z, approxKernel Q b k m t x s z * approxKernel Q b k m s z u y :=
      fun m ↦ wholeSpacePenalizedKernel_chapman_kolmogorov (hglob m) hts hsu x y
    have htend_lhs : Tendsto
        (fun m : ℕ ↦ ∫ z, approxKernel Q b k m t x s z * approxKernel Q b k m s z u y)
        atTop (𝓝 (stageKernel Q b k t x u y)) := by
      simpa only [← heq_m] using tendsto_approxKernel_stageKernel hb k t x u y
    exact tendsto_nhds_unique htend_lhs htend_m
  have hk_prod_meas : ∀ k : ℕ, AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ ι ↦
        stageKernel Q b k t x s z * stageKernel Q b k s z u y) volume := by
    intro k
    obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
    exact ((Measurable.iInf fun m ↦
      (measurable_wholeSpacePenalizedKernel (hglob m)).comp hm1).mul
      (Measurable.iInf fun m ↦
        (measurable_wholeSpacePenalizedKernel (hglob m)).comp hm2)).aestronglyMeasurable
  have hpt_k : ∀ z : EuclideanSpace ℝ ι,
      Tendsto (fun k : ℕ ↦ stageKernel Q b k t x s z * stageKernel Q b k s z u y)
        atTop
        (𝓝 (parabolicDirichletKernel Q b t x s z * parabolicDirichletKernel Q b s z u y)) := by
    intro z
    by_cases hsz : (s, z) ∈ Q
    · exact (tendsto_stageKernel_parabolicDirichletKernel_of_mem hQ hb hts hx hsz).mul
        (tendsto_stageKernel_parabolicDirichletKernel_of_mem hQ hb hsu hsz hy)
    · have h0_k : ∀ k : ℕ, stageKernel Q b k s z u y = 0 := by
        intro k
        refine stageKernel_eq_zero_of_notMem_closure hb k fun hcl ↦ hsz ?_
        exact domainExhaustion_subset Q (2 * k + 2)
          (closure_domainExhaustion_subset Q (2 * k + 1) hcl)
      have h0_p : parabolicDirichletKernel Q b s z u y = 0 :=
        parabolicDirichletKernel_eq_zero_of_not_mem Q b fun h ↦ hsz h.2.1
      simp only [h0_k, h0_p, mul_zero]
      exact tendsto_const_nhds
  have htend_k := tendsto_integral_of_dominated_convergence G_z hk_prod_meas hGz_int
    (fun k ↦ Eventually.of_forall fun z ↦ by
      have hn1 := stageKernel_nonneg hb k t x s z
      have hn2 := stageKernel_nonneg hb k s z u y
      rw [Real.norm_of_nonneg (mul_nonneg hn1 hn2)]
      have hdom1_nn : 0 ≤ C₀ * Real.exp (C₀ * (s - t)) * TauCeti.heatKernel (s - t) (z - x) :=
        mul_nonneg (mul_nonneg hC₀.le (Real.exp_pos _).le)
          (TauCeti.heatKernel_pos (sub_pos.mpr hts) (z - x)).le
      have h2_le : stageKernel Q b k s z u y ≤ K_su :=
        (stageKernel_le_approxKernel hb k 0 s z u y).trans (hK_su_bd k 0 s ⟨le_rfl, le_rfl⟩ z y)
      exact mul_le_mul (hboth k 0 hts x z).2 h2_le hn2 hdom1_nn)
    (Eventually.of_forall hpt_k)
  have htend_lhs : Tendsto
      (fun k : ℕ ↦ ∫ z, stageKernel Q b k t x s z * stageKernel Q b k s z u y)
      atTop (𝓝 (parabolicDirichletKernel Q b t x u y)) := by
    simpa only [← hsk_ck] using
      tendsto_stageKernel_parabolicDirichletKernel_of_mem hQ hb (hts.trans hsu) hx hy
  exact tendsto_nhds_unique htend_lhs htend_k

/-- Pointwise classical backward Kolmogorov PDE inside `Q` for `parabolicDirichletKernel`. -/
theorem solvesBackwardDriftHeatAt_parabolicDirichletKernel [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t x_t : ℝ} {x y : EuclideanSpace ℝ ι} (htu : t < x_t)
    (hx : (t, x) ∈ Q) (hy : (x_t, y) ∈ Q) :
    SolvesBackwardDriftHeatAt b (fun s z ↦ parabolicDirichletKernel Q b s z x_t y) t x := by
  let u : ℝ := x_t
  let a : ℝ := t - 1
  let t₂ : ℝ := (t + u) / 2
  have hat : a < t := sub_one_lt t
  have htt₂ : t < t₂ := left_lt_add_div_two.mpr htu
  have ht₂u : t₂ < u := add_div_two_lt_right.mpr htu
  obtain ⟨C₀, hC₀, hboth⟩ := exists_uniform_gaussian_bound hb
  obtain ⟨K_bdd, hK_bdd, hK_bd⟩ := uniform_slab_peak_bound hC₀
    (fun j m r₁ r₂ hr z w ↦ (hboth j m hr z w).1) a ht₂u
  have hL_ex : ∀ k : ℕ, ∃ L_k ≥ 0,
      IsGlobalDriftPot α M L_k 0 (stageDrift Q b k) 0 ∧
      ∀ m : ℕ, IsGlobalDriftPot α M (max L_k (m : ℝ)) (m : ℝ)
        (stageDrift Q b k) (stagePot Q k m) :=
    exists_stage_isGlobalDriftPot hb
  choose L_seq hL_seq hglob0_seq hglob_seq using hL_ex
  set K_seq : ℕ → ℕ → ℝ := fun _ m ↦ (m : ℝ)
  exact solvesBackwardDriftHeatAt_of_double_penalized_limit (hat.trans htt₂) hQ.isOpen hb
    (v := fun k m s z ↦ approxKernel Q b k m s z u y)
    (v_k := fun k s z ↦ stageKernel Q b k s z u y)
    (v_lim := fun s z ↦ parabolicDirichletKernel Q b s z u y)
    (b_seq := stageDrift Q b) (V_seq := stagePot Q)
    (L_seq := L_seq) (K_seq := K_seq) hK_bdd.le hL_seq
    (fun _ m ↦ Nat.cast_nonneg m)
    (fun k s z ↦ (hglob0_seq k).norm_drift_le s z)
    (fun k s z w ↦ (hglob0_seq k).norm_drift_sub_space_le s z w)
    (fun k s r z ↦ (hglob0_seq k).norm_drift_sub_time_le s r z)
    (fun k m s z ↦ (hglob_seq k m).2.2.2.2.2.2.2.2.1 s z)
    (fun k m s z w ↦ by
      dsimp only [stagePot, K_seq]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have hsp := abs_killingProfile_sub_le_space Q k s z w
      nlinarith [Nat.cast_nonneg (α := ℝ) m, norm_nonneg (z - w)])
    (fun k m s r z ↦ by
      dsimp only [stagePot, K_seq]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have htm := abs_killingProfile_sub_le_time Q k hb.1 hb.2.1 s r z
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Real.rpow_nonneg (abs_nonneg (s - r)) α])
    (fun k m ↦ continuousOn_approxKernel_left hb k m y fun p hp ↦ hp.1.2.trans_lt ht₂u)
    (fun k m s hs z ↦ by
      rw [abs_of_nonneg (approxKernel_nonneg hb k m s z u y)]
      exact hK_bd k m s hs z y)
    (fun k m ↦ by
      have hmap : Continuous (fun z : EuclideanSpace ℝ ι ↦ ((t₂, z), (u, y))) :=
        (continuous_const.prodMk continuous_id).prodMk continuous_const
      have hcont_t₂ : Continuous (fun z : EuclideanSpace ℝ ι ↦ approxKernel Q b k m t₂ z u y) :=
        (continuousOn_wholeSpacePenalizedKernel (hglob_seq k m)).comp_continuous hmap
          fun _ ↦ ht₂u
      have htend_co : Tendsto (fun z : EuclideanSpace ℝ ι ↦ approxKernel Q b k m t₂ z u y)
          (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
        refine squeeze_zero (fun z ↦ approxKernel_nonneg hb k m t₂ z u y)
          (fun z ↦ (hboth k m ht₂u z y).1) ?_
        simpa only [mul_zero] using
          (tendsto_heatKernel_cocompact (sub_pos.mpr ht₂u) y).const_mul
            (C₀ * Real.exp (C₀ * (u - t₂)))
      exact hcont_t₂.uniformContinuous_of_tendsto_cocompact htend_co)
    (fun k m s hs z ↦
      solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel
        (hglob_seq k m) (lt_trans hs.2 ht₂u) z y)
    (fun s₀ z₀ hs₀Q has₀ hs₀t₂ ↦ by
      have hopen_inter : IsOpen (Q ∩ (Ioo a t₂ ×ˢ Set.univ)) :=
        hQ.isOpen.inter (isOpen_Ioo.prod isOpen_univ)
      obtain ⟨r₁, hr₁, hball_sub⟩ :=
        Metric.isOpen_iff.mp hopen_inter (s₀, z₀) ⟨hs₀Q, ⟨has₀, hs₀t₂⟩, mem_univ z₀⟩
      set r₀ : ℝ := r₁ / 2
      have hr₀ : 0 < r₀ := half_pos hr₁
      have hcyl_sub : Icc (s₀ - r₀) (s₀ + r₀) ×ˢ Metric.closedBall z₀ r₀ ⊆
          Q ∩ (Ioo a t₂ ×ˢ Set.univ) := by
        rintro ⟨s, z⟩ ⟨hs, hz⟩
        refine hball_sub (Metric.mem_ball.mpr ?_)
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · change |s - s₀| < r₁
          rw [abs_lt]
          dsimp only [r₀] at hs
          exact ⟨by linarith [hs.1, hr₁], by linarith [hs.2, hr₁]⟩
        · exact (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr₁)
      have hcomp : IsCompact (Icc (s₀ - r₀) (s₀ + r₀) ×ˢ Metric.closedBall z₀ r₀) :=
        isCompact_Icc.prod (ProperSpace.isCompact_closedBall z₀ r₀)
      obtain ⟨k₀, hk₀⟩ :=
        exists_exhaustion_superset_of_isCompact hQ hcomp fun p hp ↦ (hcyl_sub hp).1
      refine ⟨r₀, hr₀, k₀, hcyl_sub, fun k hk m s hs z hz ↦ ?_⟩
      have hmem1 : (s, z) ∈ domainExhaustion Q (2 * k + 1) :=
        domainExhaustion_mono Q (by omega) (hk₀ ⟨hs, hz⟩)
      refine ⟨localizedDrift_eq_of_mem_domainExhaustion b k
        (domainExhaustion_mono Q (by omega) hmem1), ?_⟩
      dsimp only [stagePot]
      rw [(mem_closure_domainExhaustion_iff_killingProfile_eq_zero Q k s z).mp
        (subset_closure hmem1), mul_zero])
    (fun k s _ z _ ↦ tendsto_approxKernel_stageKernel hb k s z u y)
    (fun s hs z hzQ ↦
      tendsto_stageKernel_parabolicDirichletKernel_of_mem hQ hb (lt_trans hs.2 ht₂u) hzQ hy)
    hx hat htt₂

/-- Uniform spatial upper bound on `z ↦ parabolicDirichletKernel Q b s z u y` when `s < u`. -/
theorem exists_parabolicDirichletKernel_slab_upper [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {s u : ℝ} (hsu : s < u) (y : EuclideanSpace ℝ ι) :
    ∃ K_su > 0, ∀ z : EuclideanSpace ℝ ι, parabolicDirichletKernel Q b s z u y ≤ K_su := by
  classical
  obtain ⟨C₀, hC₀, hboth⟩ := exists_uniform_gaussian_bound hb
  obtain ⟨K_su, hK_su, hK_bd⟩ := uniform_slab_peak_bound hC₀
    (fun j m r₁ r₂ hr z w ↦ (hboth j m hr z w).1) s hsu
  refine ⟨K_su, hK_su, fun z ↦ ?_⟩
  rw [parabolicDirichletKernel_eq_gated]
  split_ifs
  · exact ciSup_le fun k ↦
      (gatedStageKernel_le_stageKernel hb k s z u y).trans
        ((stageKernel_le_approxKernel hb k 0 s z u y).trans
          (hK_bd k 0 s ⟨le_rfl, le_rfl⟩ z y))
  · exact hK_su.le

/-- Local cylinder comparison between the unpenalized localized whole-space kernel and
`parabolicDirichletKernel`: on any closed space-time cylinder inside `Q`, there exist `k₀ : ℕ` and
`B_loc > 0` such that `localizedDrift Q b k₀` satisfies `IsGlobalDriftPot α M L_k₀ 0 · 0` and
`wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y -
parabolicDirichletKernel Q b t x u y ≤ B_loc * (u - t)` for short times `0 < u - t ≤ 1`. -/
theorem exists_local_zero_sub_parabolicDirichletKernel_linear_bound [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    (t_c : ℝ) (x_c : EuclideanSpace ℝ ι) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hcyl_Q : Icc (t_c - δ) (t_c + δ) ×ˢ Metric.closedBall x_c (2 * R) ⊆ Q) :
    ∃ (k₀ : ℕ) (L_k₀ B_loc : ℝ), 0 ≤ L_k₀ ∧ 0 < B_loc ∧
      IsGlobalDriftPot α M L_k₀ 0 (localizedDrift Q b k₀) 0 ∧
      ∀ ⦃t u : ℝ⦄, t ∈ Ioo (t_c - δ) (t_c + δ) → u ∈ Ioo (t_c - δ) (t_c + δ) →
        t < u → u - t ≤ 1 →
        ∀ ⦃x y : EuclideanSpace ℝ ι⦄,
          x ∈ Metric.closedBall x_c (2 * R) → y ∈ Metric.ball x_c R →
          wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y -
            parabolicDirichletKernel Q b t x u y ≤ B_loc * (u - t) := by
  have hcomp : IsCompact (Icc (t_c - δ) (t_c + δ) ×ˢ Metric.closedBall x_c (2 * R)) :=
    isCompact_Icc.prod (ProperSpace.isCompact_closedBall x_c (2 * R))
  obtain ⟨k₀, hcyl⟩ := exists_exhaustion_superset_of_isCompact hQ hcomp hcyl_Q
  obtain ⟨L_k₀, hL_k₀, hglob0, hglob⟩ := exists_stage_isGlobalDriftPot hb k₀
  obtain ⟨C₀, hC₀, hboth⟩ := exists_uniform_gaussian_bound hb
  obtain ⟨C_hk, hC_hk, hhk_lin⟩ := exists_heatKernel_le_mul_of_norm_ge ι hR
  set B_loc : ℝ := C₀ * Real.exp C₀ * C_hk
  have hB_pos : 0 < B_loc := by positivity
  refine ⟨k₀, L_k₀, B_loc, hL_k₀, hB_pos, hglob0, fun t u ht hu htu hut1 x y hx hy ↦ ?_⟩
  set U₀ : Set (ℝ × EuclideanSpace ℝ ι) :=
    Ioo (t_c - δ) (t_c + δ) ×ˢ Metric.ball x_c (2 * R)
  have hU₀ : IsBoundedOpenSpaceTime U₀ :=
    isBoundedOpenSpaceTime_prod_Ioo_ball (t_c - δ) (t_c + δ) x_c (2 * R)
  have hclU₀_sub : closure U₀ ⊆ Icc (t_c - δ) (t_c + δ) ×ˢ Metric.closedBall x_c (2 * R) :=
    closure_minimal (prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
      (isClosed_Icc.prod Metric.isClosed_closedBall)
  have htx_clU₀ : (t, x) ∈ closure U₀ := by
    rw [show closure U₀ = closure (Ioo (t_c - δ) (t_c + δ)) ×ˢ closure (Metric.ball x_c (2 * R))
      from closure_prod_eq, closure_Ioo (by linarith : t_c - δ ≠ t_c + δ),
      closure_ball x_c (by positivity : (2 * R : ℝ) ≠ 0)]
    exact ⟨Ioo_subset_Icc_self ht, hx⟩
  have hle_m : ∀ m : ℕ, wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 t x u y -
      approxKernel Q b k₀ m t x u y ≤ B_loc * (u - t) := by
    intro m
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r_u : ℝ := min (u - (t_c - δ)) (2 * R)
    have hr_u : 0 < r_u := lt_min (sub_pos.mpr hu.1) (by positivity)
    have heq_on : ∀ s ∈ Icc (u - r_u) u, ∀ z ∈ Metric.ball x_c (2 * R),
        stageDrift Q b k₀ s z = stageDrift Q b k₀ s z ∧
        (0 : ℝ → EuclideanSpace ℝ ι → ℝ) s z = stagePot Q k₀ m s z := by
      intro s hs z hz
      have hs_Icc : s ∈ Icc (t_c - δ) (t_c + δ) :=
        ⟨by linarith [hs.1, min_le_left (u - (t_c - δ)) (2 * R)], hs.2.trans hu.2.le⟩
      have hmem_k0 : (s, z) ∈ closure (domainExhaustion Q (2 * k₀ + 1)) :=
        subset_closure (hcyl ⟨hs_Icc, Metric.ball_subset_closedBall hz⟩)
      refine ⟨rfl, ?_⟩
      dsimp only [Pi.zero_apply, stagePot]
      rw [(mem_closure_domainExhaustion_iff_killingProfile_eq_zero Q k₀ s z).mp hmem_k0, mul_zero]
    have hy_half : y ∈ Metric.ball x_c (2 * R / 2) := by
      simpa only [mul_div_cancel_left₀ R (two_ne_zero' ℝ)] using hy
    have htend_u := tendstoUniformly_sub_wholeSpacePenalizedKernel_of_eqOn
      hglob0 (hglob m) hr_u (by positivity : 0 < 2 * R) hy_half heq_on
    have hev_u := Metric.tendstoUniformly_iff.mp htend_u ε hε
    rw [eventually_nhdsWithin_iff] at hev_u
    obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.eventually_nhds_iff.mp hev_u
    set u₁ : ℝ := u - min ((u - t) / 2) (δ_u / 2)
    have htu₁ : t < u₁ := by linarith [min_le_left ((u - t) / 2) (δ_u / 2)]
    have hu₁u : u₁ < u := by
      linarith [lt_min (half_pos (sub_pos.mpr htu)) (half_pos hδ_u)]
    set D : ℝ → EuclideanSpace ℝ ι → ℝ :=
      fun s z ↦ wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 s z u y -
        approxKernel Q b k₀ m s z u y
    have hcont_D : ContinuousOn (Function.uncurry D)
        ((Icc t u₁ ×ˢ Set.univ) ∩ closure U₀) :=
      (continuousOn_wholeSpace_left hglob0 y (S := (Icc t u₁ ×ˢ Set.univ) ∩ closure U₀)
        fun p hp ↦ hp.1.1.2.trans_lt hu₁u).sub
        (continuousOn_approxKernel_left hb k₀ m y (S := (Icc t u₁ ×ˢ Set.univ) ∩ closure U₀)
          fun p hp ↦ hp.1.1.2.trans_lt hu₁u)
    have hterm : ∀ z, (u₁, z) ∈ closure U₀ → D u₁ z ≤ B_loc * (u - t) + ε := by
      intro z _
      have hd_u₁ : dist u₁ u < δ_u := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₁u), neg_sub]
        have hle : min ((u - t) / 2) (δ_u / 2) ≤ δ_u / 2 := min_le_right _ _
        linarith
      have hd := hball_u hd_u₁ hu₁u z
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hd
      have hle_ε : D u₁ z ≤ ε := (le_abs_self _).trans hd.le
      have hnn_B : 0 ≤ B_loc * (u - t) := mul_nonneg hB_pos.le (sub_pos.mpr htu).le
      linarith
    have hlat : ∀ s ∈ Icc t u₁, ∀ z, (s, z) ∈ closure U₀ \ U₀ →
        D s z ≤ B_loc * (u - t) + ε := by
      intro s hs z hbd
      have hs_Ioo : s ∈ Ioo (t_c - δ) (t_c + δ) :=
        ⟨lt_of_lt_of_le ht.1 hs.1, (hs.2.trans_lt hu₁u).trans hu.2⟩
      have hz_not_ball : z ∉ Metric.ball x_c (2 * R) := fun hzb ↦ hbd.2 ⟨hs_Ioo, hzb⟩
      have hnorm_z : 2 * R ≤ ‖z - x_c‖ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz_not_ball
        exact hz_not_ball
      have hnorm_y : ‖y - x_c‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hy
      have hnorm_yz : R ≤ ‖y - z‖ := by
        have htri : ‖z - x_c‖ ≤ ‖z - y‖ + ‖y - x_c‖ := norm_sub_le_norm_sub_add_norm_sub z y x_c
        rw [norm_sub_rev z y] at htri
        linarith
      have hsu : s < u := hs.2.trans_lt hu₁u
      have hus_pos : 0 < u - s := sub_pos.mpr hsu
      have hus_le_ut : u - s ≤ u - t := by linarith [hs.1]
      have hus_le_one : u - s ≤ 1 := hus_le_ut.trans hut1
      have hgauss0 := (hboth k₀ 0 hsu z y).1
      dsimp only [approxKernel] at hgauss0
      rw [stagePot_zero] at hgauss0
      have hhk_le : TauCeti.heatKernel (u - s) (y - z) ≤ C_hk * (u - t) :=
        (hhk_lin hus_pos hus_le_one hnorm_yz).trans
          (mul_le_mul_of_nonneg_left hus_le_ut hC_hk.le)
      have hexp_le : Real.exp (C₀ * (u - s)) ≤ Real.exp C₀ :=
        Real.exp_le_exp.mpr (by nlinarith [hC₀, hus_le_one])
      have h0_le : wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 s z u y ≤
          B_loc * (u - t) := by
        calc
          wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 s z u y
            ≤ C₀ * Real.exp (C₀ * (u - s)) * TauCeti.heatKernel (u - s) (y - z) := hgauss0
          _ ≤ C₀ * Real.exp C₀ * (C_hk * (u - t)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC₀.le) hhk_le
                (TauCeti.heatKernel_pos hus_pos (y - z)).le (by positivity)
          _ = B_loc * (u - t) := by
              dsimp only [B_loc]
              ring
      have hm_nn := approxKernel_nonneg hb k₀ m s z u y
      dsimp only [D]
      linarith
    have hsub : ∀ s ∈ Ico t u₁, ∀ z, (s, z) ∈ U₀ → ∃ d_s : ℝ,
        HasDerivAt (fun τ ↦ D τ z) d_s s ∧ ContDiffAt ℝ 2 (D s) z ∧
        0 ≤ d_s + (1 / 2 : ℝ) * Δ (D s) z + fderiv ℝ (D s) z (stageDrift Q b k₀ s z) := by
      intro s hs z hzU₀
      have hsu : s < u := lt_trans hs.2 hu₁u
      have hV0 : stagePot Q k₀ m s z = 0 := by
        have hmem_k0 : (s, z) ∈ closure (domainExhaustion Q (2 * k₀ + 1)) :=
          subset_closure (hcyl (hclU₀_sub (subset_closure hzU₀)))
        dsimp only [stagePot]
        rw [(mem_closure_domainExhaustion_iff_killingProfile_eq_zero Q k₀ s z).mp hmem_k0,
          mul_zero]
      obtain ⟨v1_t, hdt1, hcd1, hpde1⟩ :=
        solvesBackwardDriftHeatAt_wholeSpacePenalizedKernel_of_pot_eq_zero
          hglob0 hsu z y rfl
      obtain ⟨v2_t, hdt2, hcd2, hpde2⟩ :=
        solvesBackwardDriftHeatAt_wholeSpacePenalizedKernel_of_pot_eq_zero
          (hglob m) hsu z y hV0
      have hcd1' : ContDiffAt ℝ 2
          (fun w ↦ wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 s w u y) z := hcd1
      have hcd2' : ContDiffAt ℝ 2 (fun w ↦ approxKernel Q b k₀ m s w u y) z := hcd2
      refine ⟨v1_t - v2_t, hdt1.sub hdt2, hcd1'.sub hcd2', ?_⟩
      dsimp only [D]
      rw [laplacian_fun_sub_apply hcd1' hcd2',
        fderiv_fun_sub_apply hcd1' hcd2' (stageDrift Q b k₀ s z)]
      dsimp only [approxKernel]
      linarith
    exact le_of_backwardSubsolution_zero_pot_on_boundedOpen hU₀ htu₁ hcont_D hterm hlat hsub
      t ⟨le_rfl, htu₁.le⟩ x htx_clU₀
  have htend_diff : Tendsto
      (fun m : ℕ ↦ wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 t x u y -
        approxKernel Q b k₀ m t x u y)
      atTop
      (𝓝 (wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 t x u y -
        stageKernel Q b k₀ t x u y)) :=
    tendsto_const_nhds.sub (tendsto_approxKernel_stageKernel hb k₀ t x u y)
  have hsk_bd : wholeSpacePenalizedKernel (stageDrift Q b k₀) 0 t x u y -
      stageKernel Q b k₀ t x u y ≤ B_loc * (u - t) :=
    le_of_tendsto' htend_diff hle_m
  have htxQ : (t, x) ∈ Q := hcyl_Q ⟨Ioo_subset_Icc_self ht, hx⟩
  have huy_k0 : (u, y) ∈ domainExhaustion Q (2 * k₀ + 1) :=
    hcyl ⟨Ioo_subset_Icc_self hu,
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy)⟩
  have hsk_le_p := stageKernel_le_parabolicDirichletKernel_of_mem hb k₀ htu htxQ huy_k0
  exact (sub_le_sub_left hsk_le_p _).trans hsk_bd

/-- Continuous boundary vanishing of `parabolicDirichletKernel` at any boundary point `(t₀, x₀)`
admitting an exterior spatial cylinder `Ioo (t₀ - δ) (t₀ + δ) ×ˢ ball z r` disjoint from `Q`. -/
theorem tendsto_parabolicDirichletKernel_boundary_zero [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t₀ u : ℝ} {x₀ y z : EuclideanSpace ℝ ι} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (htu : t₀ < u)
    (hxz : dist x₀ z = r)
    (hQ_ext : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ w ∈ Metric.ball z r, (s, w) ∉ Q) :
    Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ parabolicDirichletKernel Q b tx.1 tx.2 u y)
      (𝓝[{tx ∈ Q | tx.1 < u}] (t₀, x₀)) (𝓝 0) := by
  classical
  obtain ⟨C₀, hC₀, hboth⟩ := exists_uniform_gaussian_bound hb
  set τ_half : ℝ := min (δ / 2) ((u - t₀) / 2)
  have hτ_pos : 0 < τ_half := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htu))
  have ht₀_top_lt_u : t₀ + τ_half < u := by
    have hle : τ_half ≤ (u - t₀) / 2 := min_le_right _ _
    linarith
  obtain ⟨K_max, hK_max, hK_bd⟩ := uniform_slab_peak_bound hC₀
    (fun j m r₁ r₂ hr' z' w' ↦ (hboth j m hr' z' w').1)
    (t₀ - τ_half) ht₀_top_lt_u
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ρ, hρ_mem, r_nhd, hr_nhd, hbar_lt⟩ :=
    exists_thin_annulus_exterior_barrier u hδ hr htu hb.2.2.1 hK_max.le hxz hQ_ext (half_pos hε)
  refine ⟨r_nhd, hr_nhd, fun tx htx_mem htx_dist ↦ ?_⟩
  rcases tx with ⟨t, x⟩
  obtain ⟨htx_in_t, hx_in_ann, hbar_tx⟩ := hbar_lt htx_mem.1 htx_mem.2 htx_dist
  have hsk_le : ∀ k : ℕ, stageKernel Q b k t x u y ≤ ε / 2 := by
    intro k
    obtain ⟨_, _, _, hglob⟩ := exists_stage_isGlobalDriftPot hb k
    obtain ⟨η_seq, hη_tend, hη_lat⟩ := uniform_exterior_killing_bound hb hC₀
      (fun j m r₁ r₂ hr' z' w' ↦ (hboth j m hr' z' w').1)
      k (t₀ - τ_half) ht₀_top_lt_u y
    have hle_m : ∀ (m : ℕ), 1 ≤ m →
        stageKernel Q b k t x u y ≤
          η_seq m + thinAnnulusBarrier K_max (t₀ + τ_half) r ρ z t x := by
      intro m hm
      refine (stageKernel_le_approxKernel hb k m t x u y).trans ?_
      have hcont := continuousOn_approxKernel_left hb k m y
        (S := Icc (t₀ - τ_half) (t₀ + τ_half) ×ˢ thinAnnulusSet z r ρ)
        fun p hp ↦ hp.1.2.trans_lt ht₀_top_lt_u
      have hη_nn : 0 ≤ η_seq m :=
        (approxKernel_nonneg hb k m (t₀ - τ_half) z u y).trans
          (hη_lat m hm (t₀ - τ_half) ⟨le_rfl, by linarith⟩ z fun hmem ↦
            hQ_ext (t₀ - τ_half)
              ⟨by linarith [min_le_left (δ / 2) ((u - t₀) / 2), hδ],
                by linarith [min_le_left (δ / 2) ((u - t₀) / 2), hδ]⟩
              z (Metric.mem_ball_self hr) (domainExhaustion_subset Q (2 * k + 2) hmem))
      exact le_thin_annulus_barrier_of_exterior_cylinder hδ hr htu hρ_mem.1
        ((min_le_right r (thinAnnulusRadiusMax ι M r)).trans_lt' hρ_mem.2).le
        hb.2.2.1 hK_max.le hη_nn hcont
        (fun s hs w _ ↦ hK_bd k m s hs w y)
        (fun s hs w hw_sph ↦ by
          have hnot_Q : (s, w) ∉ Q := by
            intro hswQ
            obtain ⟨r_q, hr_q, hb_q⟩ := Metric.isOpen_iff.mp hQ.isOpen (s, w) hswQ
            set θ : ℝ := min (1 / 2) (r_q / (2 * r))
            have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr_q (by positivity))
            have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
            set w' : EuclideanSpace ℝ ι := w + θ • (z - w)
            have hw'_near : (s, w') ∈ Q := by
              refine hb_q (Metric.mem_ball.mpr ?_)
              rw [Prod.dist_eq, max_lt_iff]
              refine ⟨by simpa using hr_q, ?_⟩
              rw [dist_eq_norm, show w' - w = θ • (z - w) by simp [w'], norm_smul,
                Real.norm_of_nonneg hθ_pos.le, norm_sub_rev z w, ← dist_eq_norm, hw_sph]
              have hle : θ ≤ r_q / (2 * r) := min_le_right _ _
              calc
                θ * r ≤ (r_q / (2 * r)) * r := mul_le_mul_of_nonneg_right hle hr.le
                _ = r_q / 2 := by field_simp [hr.ne']
                _ < r_q := half_lt_self hr_q
            have hw'_ball : w' ∈ Metric.ball z r := by
              have hdiff_w : w' - z = (1 - θ) • (w - z) := by
                dsimp only [w']
                module
              rw [Metric.mem_ball, dist_eq_norm, hdiff_w, norm_smul,
                Real.norm_of_nonneg (sub_nonneg.mpr hθ_lt1.le), ← dist_eq_norm, hw_sph]
              nlinarith [hθ_pos, hr]
            have hs_Ioo : s ∈ Ioo (t₀ - δ) (t₀ + δ) := by
              have hle : τ_half ≤ δ / 2 := min_le_left _ _
              exact ⟨by linarith [hs.1, hδ], by linarith [hs.2, hδ]⟩
            exact hQ_ext s hs_Ioo w' hw'_ball hw'_near
          exact hη_lat m hm s hs w fun hmem ↦ hnot_Q (domainExhaustion_subset Q _ hmem))
        (fun s _ w _ ↦ (hglob m).norm_drift_le s w)
        (fun s hs w _ ↦ by
          obtain ⟨v_s, hdt, hcd, hpde⟩ :=
            solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel (hglob m)
              (lt_trans hs.2 ht₀_top_lt_u) w y
          have hnn_V : 0 ≤ stagePot Q k m s w *
              wholeSpacePenalizedKernel (stageDrift Q b k) (stagePot Q k m) s w u y :=
            mul_nonneg ((hglob m).pot_nonneg s w) (approxKernel_nonneg hb k m s w u y)
          dsimp only [approxKernel]
          exact ⟨v_s, hdt, hcd, by linarith⟩)
        t htx_in_t x hx_in_ann
    have htend_rhs : Tendsto
        (fun m : ℕ ↦ η_seq m + thinAnnulusBarrier K_max (t₀ + τ_half) r ρ z t x)
        atTop (𝓝 (0 + thinAnnulusBarrier K_max (t₀ + τ_half) r ρ z t x)) :=
      hη_tend.add tendsto_const_nhds
    have hle_bar : stageKernel Q b k t x u y ≤
        thinAnnulusBarrier K_max (t₀ + τ_half) r ρ z t x := by
      simpa only [zero_add] using ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨1, hle_m⟩)
    exact hle_bar.trans hbar_tx.le
  have hp_le_half : parabolicDirichletKernel Q b t x u y ≤ ε / 2 := by
    rw [parabolicDirichletKernel_eq_gated]
    split_ifs
    · exact ciSup_le fun k ↦
        (gatedStageKernel_le_stageKernel hb k t x u y).trans (hsk_le k)
    · exact (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicDirichletKernel_nonneg hb t x u y)]
  exact hp_le_half.trans_lt (half_lt_self hε)

end DoublePenalizedConstruction

end TauCeti.PDE
