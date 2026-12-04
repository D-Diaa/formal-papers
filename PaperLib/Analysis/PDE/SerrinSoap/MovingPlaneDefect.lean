module

public import PaperLib.Analysis.PDE.SerrinSoap.CollarSlope
public import PaperLib.Analysis.PDE.StableSemilinear.MovingPlanes

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Critical Moving-Planes Folding Level and Barycenter Ball-Defect Bound

This module defines the critical moving-planes folding level `critLevel Ω e` on bounded open
domains `Ω ⊆ ℝᵈ` admitting uniform interior tangent balls at `frontier Ω`, identifies the extreme
normal `ν(p_min) = -e` and initial folding depth `infInner Ω e + r_in ≤ critLevel Ω e`, and proves
the Lebesgue barycenter annular `ballDefect` bound `ballDefect_le_of_critLevel_gap`.

## Main declarations

* `TauCeti.PDE.critLevel`
* `TauCeti.PDE.reflectPlaneAffineEquiv`
* `TauCeti.PDE.exists_min_frontier_ball_and_critLevel`
* `TauCeti.PDE.ballDefect_le_of_critLevel_gap`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

/-- **Critical moving-planes folding level** in direction `e`: the supremum of `lam ≥ infInner Ω e`
such that `reflectPlane e μ` maps `cap Ω e μ` into `Ω` for all `μ ∈ (infInner Ω e, lam)`. -/
def critLevel {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {lam : ℝ | infInner Ω e ≤ lam ∧
    ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω}

private lemma nonempty_frontier_of_open_bdd {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    (frontier Ω).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl : IsClosed Ω := by
    rw [← frontier_subset_iff_isClosed, hempty]
    exact empty_subset Ω
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ_open⟩ ⟨x₀, hx₀⟩
  rw [huniv] at hΩ_bdd
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hle := hM ((|M| + 1) • e₀) (mem_univ _)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one] at hle
  have habsM := le_abs_self M
  linarith only [hle, habsM]

/-- Householder linear isometry equivalence `x ↦ x - (2 * ⟪x, e⟫_ℝ) • e` along unit `e`. -/
def reflectPlaneLinearEquiv {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
  invFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
  map_add' := fun x y ↦ by
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' := fun c x ↦ by
    simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]
    congr 2
    ring
  left_inv := fun x ↦ by
    dsimp only
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hcoef : 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) := by ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv := fun x ↦ by
    dsimp only
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hcoef : 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) := by ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' := fun x ↦ by
    have hsq : ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one,
        sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Evaluation formula for `reflectPlaneLinearEquiv`. -/
@[simp]
theorem reflectPlaneLinearEquiv_apply {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectPlaneLinearEquiv he x = x - (2 * ⟪x, e⟫_ℝ) • e :=
  rfl

/-- Affine isometry equivalence realizing hyperplane reflection `reflectPlane e lam`. -/
def reflectPlaneAffineEquiv {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (lam : ℝ) : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (reflectPlaneLinearEquiv he).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ ((2 * lam) • e))

/-- Pointwise agreement of `reflectPlaneAffineEquiv` with `reflectPlane`. -/
@[simp]
theorem reflectPlaneAffineEquiv_apply {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reflectPlaneAffineEquiv he lam x = reflectPlane e lam x := by
  simp only [reflectPlaneAffineEquiv, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    reflectPlaneLinearEquiv_apply, vadd_eq_add, reflectPlane_apply]
  rw [mul_sub, sub_smul]
  abel

/-- Openness of `cap Ω e μ` when `Ω` is open. -/
theorem isOpen_cap_of_isOpen {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (e : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    IsOpen (cap Ω e μ) := by
  rw [cap_def]
  exact hΩ.inter (isOpen_lt (Continuous.inner continuous_id continuous_const)
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ μ))

/-- Hyperplane reflection `reflectPlane e lam` along a unit vector `e` is involutive. -/
theorem reflectPlane_involutive_unit {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reflectPlane e lam (reflectPlane e lam x) = x := by
  rw [reflectPlane_apply, reflectPlane_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hcoef : 2 * (lam - (⟪x, e⟫_ℝ + 2 * (lam - ⟪x, e⟫_ℝ))) = -(2 * (lam - ⟪x, e⟫_ℝ)) := by
    ring
  rw [hcoef, neg_smul, add_neg_cancel_right]

private lemma inner_reflectPlane_eq {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪reflectPlane e lam x, e⟫_ℝ = 2 * lam - ⟪x, e⟫_ℝ := by
  rw [reflectPlane_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one]
  ring

/-- Squared distance identity under `reflectPlane e lam`. -/
theorem norm_reflectPlane_sub_sq {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (lam : ℝ) (x c : EuclideanSpace ℝ (Fin d)) :
    ‖reflectPlane e lam x - c‖ ^ 2 =
      ‖x - c‖ ^ 2 + 4 * (lam - ⟪x, e⟫_ℝ) * (lam - ⟪c, e⟫_ℝ) := by
  have hd : reflectPlane e lam x - c = (x - c) + (2 * (lam - ⟪x, e⟫_ℝ)) • e := by
    rw [reflectPlane_apply]
    abel
  rw [hd, norm_add_sq_real, real_inner_smul_right, inner_sub_left, norm_smul, Real.norm_eq_abs,
    he, mul_one, sq_abs]
  ring

private lemma exists_min_inner_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (e : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ closure Ω, ⟪p, e⟫_ℝ = infInner Ω e ∧ ∀ z ∈ closure Ω, infInner Ω e ≤ ⟪z, e⟫_ℝ := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, e⟫_ℝ :=
    Continuous.inner continuous_id continuous_const
  obtain ⟨p, hpcl, hpmin⟩ :=
    hΩ_bdd.isCompact_closure.exists_isMinOn hΩ_ne.closure hc.continuousOn
  have hinf : infInner Ω e = ⟪p, e⟫_ℝ := by
    rw [infInner_def]
    refine le_antisymm
      (csInf_le (hΩ_bdd.isCompact_closure.image hc).bddBelow ⟨p, hpcl, rfl⟩)
      (le_csInf ⟨⟪p, e⟫_ℝ, p, hpcl, rfl⟩ ?_)
    rintro _ ⟨z, hzcl, rfl⟩
    exact hpmin hzcl
  exact ⟨p, hpcl, hinf.symm, fun z hzcl ↦ hinf ▸ hpmin hzcl⟩

/-- Every point of an open bounded set has inner product strictly above `infInner`. -/
theorem infInner_lt_of_mem_open {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    infInner Ω e < ⟪x, e⟫_ℝ := by
  obtain ⟨p, _, _, hp_min⟩ := exists_min_inner_closure ⟨x, hx⟩ hΩ_bdd e
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  have hy_mem : x - (δ / 2) • e ∈ Ω := by
    apply hball
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ), he, mul_one]
    linarith only [hδ]
  have hle := hp_min (x - (δ / 2) • e) (subset_closure hy_mem)
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at hle
  linarith only [hle, hδ]

/-- Nonemptiness and `-infInner Ω (-e)` upper bound for the admissible `critLevel` set. -/
theorem critLevel_bddAbove {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    (infInner Ω e ∈ {lam : ℝ | infInner Ω e ≤ lam ∧
      ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω}) ∧
    (∀ lam ∈ {lam : ℝ | infInner Ω e ≤ lam ∧
      ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω},
      lam ≤ -infInner Ω (-e)) := by
  refine ⟨⟨le_rfl, fun _ hμ ↦ absurd (hμ.1.trans hμ.2) (lt_irrefl _)⟩, fun lam hlam ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hpcl, hp_eq, hp_min⟩ := exists_min_inner_closure hΩ_ne hΩ_bdd e
  obtain ⟨q, _, _, hq_min⟩ := exists_min_inner_closure hΩ_ne hΩ_bdd (-e)
  have hsup : ∀ z ∈ closure Ω, ⟪z, e⟫_ℝ ≤ -infInner Ω (-e) := fun z hz ↦ by
    have h := hq_min z hz
    rw [inner_neg_right] at h
    linarith only [h]
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have ha_lt_sup : infInner Ω e < -infInner Ω (-e) :=
    (infInner_lt_of_mem_open hΩ_open hΩ_bdd he hx₀).trans_le (hsup x₀ (subset_closure hx₀))
  set ε : ℝ := (lam - (-infInner Ω (-e))) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    linarith only [hgt]
  obtain ⟨x, hxΩ, hx_dist⟩ := Metric.mem_closure_iff.mp hpcl ε hε_pos
  have hxp : ⟪x, e⟫_ℝ < infInner Ω e + ε := by
    have h1 : ⟪x - p, e⟫_ℝ ≤ ‖x - p‖ * ‖e‖ := real_inner_le_norm (x - p) e
    rw [he, mul_one, ← dist_eq_norm, dist_comm, inner_sub_left, hp_eq] at h1
    linarith only [h1, hx_dist]
  set μ : ℝ := (-infInner Ω (-e) + lam) / 2
  have hμ_Ioo : μ ∈ Ioo (infInner Ω e) lam := by
    refine ⟨?_, ?_⟩
    · dsimp only [μ]
      linarith only [ha_lt_sup, hgt]
    · dsimp only [μ]
      linarith only [hgt]
  have hx_cap : x ∈ cap Ω e μ := by
    refine mem_cap_iff.mpr ⟨hxΩ, ?_⟩
    dsimp only [μ, ε] at hxp ⊢
    linarith only [hxp, ha_lt_sup]
  have hrefl := hlam.2 μ hμ_Ioo x hx_cap
  have hrefl_le := hsup (reflectPlane e μ x) (subset_closure hrefl)
  rw [inner_reflectPlane_eq he] at hrefl_le
  dsimp only [μ, ε] at hxp hrefl_le
  linarith only [hxp, hrefl_le, ha_lt_sup, hgt]

/-- **Interior-ball covering, extreme normal identification, and initial `critLevel` bound.** -/
theorem exists_min_frontier_ball_and_critLevel {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {r_in : ℝ} (hr_in : 0 < r_in)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z)
    (hballs : ∀ z ∈ frontier Ω, ball (z - r_in • ν z) r_in ⊆ Ω) :
    (∀ x ∈ Ω, ∃ c ∈ Ω, x ∈ ball c r_in ∧ ball c r_in ⊆ Ω) ∧
    ∀ {e : EuclideanSpace ℝ (Fin d)}, ‖e‖ = 1 →
      (∃ p_min ∈ frontier Ω, ⟪p_min, e⟫_ℝ = infInner Ω e ∧
        ν p_min = -e ∧ ball (p_min + r_in • e) r_in ⊆ Ω) ∧
      infInner Ω e + r_in ≤ critLevel Ω e ∧
      critLevel Ω e ≤ -infInner Ω (-e) ∧
      (∀ μ ∈ Ioo (infInner Ω e) (critLevel Ω e),
        ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω) ∧
      (∀ x ∈ cap Ω e (critLevel Ω e),
        reflectPlane e (critLevel Ω e) x ∈ closure Ω) := by
  have hfr_ne := nonempty_frontier_of_open_bdd hΩ_open hΩ_ne hΩ_bdd
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hν_unit : ∀ z ∈ frontier Ω, ‖ν z‖ = 1 := fun z hz ↦ by
    have hin := (hasOutwardUnitNormalAt_iff.mp (hν z hz)).1
    have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
    rwa [norm_neg] at hn
  have hcover : ∀ x ∈ Ω, ∃ c ∈ Ω, x ∈ ball c r_in ∧ ball c r_in ⊆ Ω := fun x hx ↦ by
    by_cases hge : r_in ≤ infDist x (frontier Ω)
    · exact ⟨x, hx, mem_ball_self hr_in, ball_subset_of_le_infDist_frontier hΩ_open hx hge⟩
    · push Not at hge
      obtain ⟨z, hz, hdz⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x
      set t : ℝ := infDist x (frontier Ω)
      have ht_pos : 0 < t := by
        rw [hdz, dist_pos]
        intro heq
        subst heq
        exact hz.2 (by rwa [hΩ_open.interior_eq])
      have hball_x : ball x t ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hx le_rfl
      have hzx : ‖z - x‖ = t := by rw [← dist_eq_norm, dist_comm, hdz]
      have hvec := inner_orth_of_ball_subset_of_hasOutwardNormal ht_pos hball_x hzx (hν z hz)
      have hx_eq : x = z - t • ν z := by
        calc x = z - (z - x) := by abel
          _ = z - t • ν z := by rw [hvec]
      let c : EuclideanSpace ℝ (Fin d) := z - r_in • ν z
      have hc_sub : ball c r_in ⊆ Ω := hballs z hz
      have hxc : x ∈ ball c r_in := by
        rw [mem_ball, dist_eq_norm, hx_eq]
        have hd : (z - t • ν z) - (z - r_in • ν z) = (r_in - t) • ν z := by
          rw [sub_smul]
          abel
        rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hge), hν_unit z hz, mul_one]
        linarith only [ht_pos]
      exact ⟨c, hc_sub (mem_ball_self hr_in), hxc, hc_sub⟩
  refine ⟨hcover, fun {e} he ↦ ?_⟩
  obtain ⟨h0_mem, hub⟩ := critLevel_bddAbove hΩ_open hΩ_ne hΩ_bdd he
  have hS_ne : {lam : ℝ | infInner Ω e ≤ lam ∧
      ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω}.Nonempty :=
    ⟨infInner Ω e, h0_mem⟩
  have hS_bdd : BddAbove {lam : ℝ | infInner Ω e ≤ lam ∧
      ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω} :=
    ⟨-infInner Ω (-e), hub⟩
  obtain ⟨p_min, hp_cl, hp_eq, hp_min⟩ := exists_min_inner_closure hΩ_ne hΩ_bdd e
  have hp_fr : p_min ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]
    refine ⟨hp_cl, fun hpΩ ↦ ?_⟩
    exact (infInner_lt_of_mem_open hΩ_open hΩ_bdd he hpΩ).ne hp_eq.symm
  have hν_pmin : ν p_min = -e := by
    have hb_sub := hballs p_min hp_fr
    have hle_neg1 : ⟪ν p_min, e⟫_ℝ ≤ -1 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set s : ℝ := min (r_in / 2) (r_in * ε / 2)
      have hs_pos : 0 < s := lt_min (half_pos hr_in) (by positivity)
      have hs_lt : r_in - s < r_in := by linarith only [hs_pos]
      have hs_nn : 0 ≤ r_in - s := by
        have h1 : s ≤ r_in / 2 := min_le_left _ _
        linarith only [h1, hr_in]
      let y : EuclideanSpace ℝ (Fin d) := (p_min - r_in • ν p_min) - (r_in - s) • e
      have hy_Ω : y ∈ Ω := by
        apply hb_sub
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs_nn, he, mul_one]
        exact hs_lt
      have hmin_y := hp_min y (subset_closure hy_Ω)
      rw [← hp_eq] at hmin_y
      have hy_in : ⟪y, e⟫_ℝ = ⟪p_min, e⟫_ℝ - r_in * ⟪ν p_min, e⟫_ℝ - (r_in - s) := by
        simp only [y, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
          one_pow, mul_one]
      rw [hy_in] at hmin_y
      have hs_eps : s ≤ r_in * ε := by
        have hprod : 0 < r_in * ε := mul_pos hr_in hε
        exact (min_le_right _ _).trans (by linarith only [hprod])
      have hmul : r_in * ⟪ν p_min, e⟫_ℝ ≤ r_in * (-1 + ε) := by
        have hid : r_in * (-1 + ε) = -r_in + r_in * ε := by ring
        linarith only [hmin_y, hs_eps, hid]
      exact le_of_mul_le_mul_left hmul hr_in
    have hnorm_add : ‖ν p_min + e‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, hν_unit p_min hp_fr, he, one_pow]
      linarith only [hle_neg1]
    have h0 : ‖ν p_min + e‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm_add (sq_nonneg _))
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0)
  have hp_ball : ball (p_min + r_in • e) r_in ⊆ Ω := by
    have h := hballs p_min hp_fr
    rwa [hν_pmin, smul_neg, sub_neg_eq_add] at h
  have hstart_mem : infInner Ω e + r_in ∈ {lam : ℝ | infInner Ω e ≤ lam ∧
      ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω} := by
    refine ⟨by linarith only [hr_in], fun μ hμ x hx ↦ ?_⟩
    obtain ⟨hxΩ, hx_lt⟩ := mem_cap_iff.mp hx
    obtain ⟨c, _, hxc, hc_sub⟩ := hcover x hxΩ
    have hc_ge : infInner Ω e + r_in ≤ ⟪c, e⟫_ℝ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set s : ℝ := min (r_in / 2) (ε / 2)
      have hs_pos : 0 < s := lt_min (half_pos hr_in) (half_pos hε)
      have hs_nn : 0 ≤ r_in - s := by
        have h1 : s ≤ r_in / 2 := min_le_left _ _
        linarith only [h1, hr_in]
      have hy_Ω : c - (r_in - s) • e ∈ Ω := by
        apply hc_sub
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs_nn, he, mul_one]
        linarith only [hs_pos]
      have hmin_y := hp_min (c - (r_in - s) • e) (subset_closure hy_Ω)
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
        mul_one] at hmin_y
      have hs_le : s ≤ ε := (min_le_right _ _).trans (by linarith only [hε])
      linarith only [hmin_y, hs_le]
    have hμ_le_c : μ ≤ ⟪c, e⟫_ℝ := hμ.2.le.trans hc_ge
    apply hc_sub
    rw [mem_ball, dist_eq_norm] at hxc ⊢
    have hsq := norm_reflectPlane_sub_sq he μ x c
    have hprod_nonpos : 4 * (μ - ⟪x, e⟫_ℝ) * (μ - ⟪c, e⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hx_lt]) (by linarith only [hμ_le_c])
    have hlt_sq : ‖reflectPlane e μ x - c‖ ^ 2 < r_in ^ 2 := by
      have hxc2 : ‖x - c‖ ^ 2 < r_in ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hr_in.le).mpr hxc
      linarith only [hsq, hprod_nonpos, hxc2]
    exact (sq_lt_sq₀ (norm_nonneg _) hr_in.le).mp hlt_sq
  have hcrit_ge : infInner Ω e + r_in ≤ critLevel Ω e :=
    le_csSup hS_bdd hstart_mem
  have hcrit_le : critLevel Ω e ≤ -infInner Ω (-e) :=
    csSup_le hS_ne hub
  have hfold_Ioo : ∀ μ ∈ Ioo (infInner Ω e) (critLevel Ω e),
      ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω := fun μ hμ x hx ↦ by
    obtain ⟨lam, hlam_mem, hμ_lt⟩ := exists_lt_of_lt_csSup hS_ne hμ.2
    exact hlam_mem.2 μ ⟨hμ.1, hμ_lt⟩ x hx
  have hfold_cl : ∀ x ∈ cap Ω e (critLevel Ω e),
      reflectPlane e (critLevel Ω e) x ∈ closure Ω := fun x hx ↦ by
    obtain ⟨hxΩ, hx_lt⟩ := mem_cap_iff.mp hx
    have ha_lt_x : infInner Ω e < ⟪x, e⟫_ℝ := infInner_lt_of_mem_open hΩ_open hΩ_bdd he hxΩ
    let μseq : ℕ → ℝ := fun k ↦
      max ((⟪x, e⟫_ℝ + critLevel Ω e) / 2) (critLevel Ω e - 1 / ((k : ℝ) + 1))
    have hμ_mem : ∀ k, μseq k ∈ Ioo (infInner Ω e) (critLevel Ω e) ∧ ⟪x, e⟫_ℝ < μseq k :=
      fun k ↦ by
        have h1 : ⟪x, e⟫_ℝ < (⟪x, e⟫_ℝ + critLevel Ω e) / 2 := by linarith only [hx_lt]
        have hlt_x_μ : ⟪x, e⟫_ℝ < μseq k := h1.trans_le (le_max_left _ _)
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have h2 : μseq k < critLevel Ω e :=
          max_lt (by linarith only [hx_lt]) (by linarith only [hk_pos])
        exact ⟨⟨ha_lt_x.trans hlt_x_μ, h2⟩, hlt_x_μ⟩
    have hμ_tend : Tendsto μseq atTop (𝓝 (critLevel Ω e)) := by
      have hlo : Tendsto (fun k : ℕ ↦ critLevel Ω e - 1 / ((k : ℝ) + 1))
          atTop (𝓝 (critLevel Ω e)) := by
        simpa using (tendsto_const_nhds (x := critLevel Ω e)).sub
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun k ↦ le_max_right _ _) (fun k ↦ (hμ_mem k).1.2.le)
    have hrefl_tend : Tendsto (fun k ↦ reflectPlane e (μseq k) x) atTop
        (𝓝 (reflectPlane e (critLevel Ω e) x)) := by
      simp_rw [reflectPlane_apply]
      exact tendsto_const_nhds.add
        ((tendsto_const_nhds.mul (hμ_tend.sub tendsto_const_nhds)).smul tendsto_const_nhds)
    exact isClosed_closure.mem_of_tendsto hrefl_tend
      (Eventually.of_forall fun k ↦
        subset_closure (hfold_Ioo (μseq k) (hμ_mem k).1 x
          (mem_cap_iff.mpr ⟨hxΩ, (hμ_mem k).2⟩)))
  exact ⟨⟨p_min, hp_fr, hp_eq, hν_pmin, hp_ball⟩, hcrit_ge, hcrit_le, hfold_Ioo, hfold_cl⟩

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma barycenter_inner_bounds {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {r_in : ℝ} (hr_in : 0 < r_in)
    (hstart : ∀ {e : EuclideanSpace ℝ (Fin d)}, ‖e‖ = 1 → infInner Ω e + r_in ≤ critLevel Ω e)
    (hfold : ∀ {e : EuclideanSpace ℝ (Fin d)}, ‖e‖ = 1 →
      ∀ μ ∈ Ioo (infInner Ω e) (critLevel Ω e), ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω) :
    ∃ x_star : EuclideanSpace ℝ (Fin d),
      ∀ {e : EuclideanSpace ℝ (Fin d)}, ‖e‖ = 1 →
        critLevel Ω e ≤ ⟪x_star, e⟫_ℝ ∧ ⟪x_star, e⟫_ℝ ≤ -critLevel Ω (-e) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  have hvol_lt_top : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top
  have hvol_pos : 0 < volume.real Ω := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      ((measure_ball_pos volume x₀ hδ₀).trans_le (measure_mono hball₀)).ne' hvol_lt_top.ne
  let x_star : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ (volume.real Ω)⁻¹ * ∫ x in Ω, x i)
  have hint_coord : ∀ i : Fin d, IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) Ω volume :=
    fun i ↦ ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hint_const : ∀ c : ℝ, IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) Ω volume :=
    fun c ↦ integrableOn_const hvol_lt_top.ne
  have hge : ∀ {e : EuclideanSpace ℝ (Fin d)}, ‖e‖ = 1 → critLevel Ω e ≤ ⟪x_star, e⟫_ℝ := by
    intro e he
    have hint_inner : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, e⟫_ℝ) Ω volume :=
      ((Continuous.inner continuous_id continuous_const).continuousOn.integrableOn_compact
        hΩ_bdd.isCompact_closure).mono_set subset_closure
    have hx_star_eq : ⟪x_star, e⟫_ℝ = (volume.real Ω)⁻¹ * ∫ x in Ω, ⟪x, e⟫_ℝ := by
      have hin_sum : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, e⟫_ℝ = ∑ i : Fin d, e i * x i :=
        fun x ↦ by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [hin_sum x_star]
      simp_rw [hin_sum]
      rw [integral_finset_sum_real Finset.univ (fun i _ ↦ (hint_coord i).const_mul (e i)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
      dsimp only [x_star, WithLp.ofLp_toLp]
      ring
    suffices hμ_le : ∀ μ ∈ Ioo (infInner Ω e) (critLevel Ω e), μ ≤ ⟪x_star, e⟫_ℝ by
      have ha_lt_b : infInner Ω e < critLevel Ω e := by
        have h := hstart he
        linarith only [h, hr_in]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set μ : ℝ := max ((infInner Ω e + critLevel Ω e) / 2) (critLevel Ω e - ε / 2)
      have hμ_in : μ ∈ Ioo (infInner Ω e) (critLevel Ω e) :=
        ⟨(by linarith only [ha_lt_b] : infInner Ω e < (infInner Ω e + critLevel Ω e) / 2).trans_le
          (le_max_left _ _),
         max_lt (by linarith only [ha_lt_b]) (by linarith only [hε])⟩
      have h1 := hμ_le μ hμ_in
      have h2 : critLevel Ω e - ε / 2 ≤ μ := le_max_right _ _
      linarith only [h1, h2, hε]
    intro μ hμ
    let A : Set (EuclideanSpace ℝ (Fin d)) := cap Ω e μ
    let B : Set (EuclideanSpace ℝ (Fin d)) := reflectPlane e μ '' A
    have hA_open : IsOpen A := isOpen_cap_of_isOpen hΩ_open e μ
    have hmp : MeasurePreserving (reflectPlane e μ) volume volume := by
      have heq : reflectPlane e μ =
          (fun y ↦ y + (2 * μ) • e) ∘ ⇑(reflectPlaneLinearEquiv he) := by
        funext y
        simp only [Function.comp_apply, reflectPlaneLinearEquiv_apply, reflectPlane_apply]
        rw [mul_sub, sub_smul]
        abel
      rw [heq]
      exact (measurePreserving_add_right volume ((2 * μ) • e)).comp
        (reflectPlaneLinearEquiv he).measurePreserving
    let hhomeo : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      { toFun := reflectPlane e μ
        invFun := reflectPlane e μ
        left_inv := reflectPlane_involutive_unit he μ
        right_inv := reflectPlane_involutive_unit he μ
        continuous_toFun := (reflectPlaneAffineEquiv he μ).continuous.congr
          (reflectPlaneAffineEquiv_apply he μ)
        continuous_invFun := (reflectPlaneAffineEquiv he μ).continuous.congr
          (reflectPlaneAffineEquiv_apply he μ) }
    have hB_eq_pre : B = reflectPlane e μ ⁻¹' A := by
      ext y
      simp only [B, mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (reflectPlane_involutive_unit he μ x).symm ▸ hx,
        fun hy ↦ ⟨reflectPlane e μ y, hy, reflectPlane_involutive_unit he μ y⟩⟩
    have hB_open : IsOpen B := by
      rw [hB_eq_pre]
      exact hA_open.preimage hhomeo.continuous
    have hA_sub : A ⊆ Ω := fun _ hz ↦ (mem_cap_iff.mp hz).1
    have hB_sub : B ⊆ Ω := by
      rintro _ ⟨x, hx, rfl⟩
      exact hfold he μ hμ x hx
    have hdisj_AB : Disjoint A B := by
      refine Set.disjoint_left.mpr ?_
      rintro y hyA ⟨x, hxA, rfl⟩
      have h1 := (mem_cap_iff.mp hyA).2
      have h2 := (mem_cap_iff.mp hxA).2
      rw [inner_reflectPlane_eq he] at h1
      linarith only [h1, h2]
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪x, e⟫_ℝ - μ
    have hf_int : IntegrableOn f Ω volume := hint_inner.sub (hint_const μ)
    have hB_int : ∫ y in B, f y = -∫ x in A, f x := by
      have hemb : MeasurableEmbedding (reflectPlane e μ) := hhomeo.measurableEmbedding
      have hmap := hmp.setIntegral_image_emb hemb f A
      rw [hmap]
      have hcomp : ∀ x : EuclideanSpace ℝ (Fin d), f (reflectPlane e μ x) = -f x := fun x ↦ by
        dsimp only [f]
        rw [inner_reflectPlane_eq he]
        ring
      simp_rw [hcomp]
      exact integral_neg f
    let C_rem : Set (EuclideanSpace ℝ (Fin d)) := Ω \ (A ∪ B)
    have hC_meas : MeasurableSet C_rem :=
      hΩ_open.measurableSet.diff (hA_open.union hB_open).measurableSet
    have hunion_eq : (A ∪ B) ∪ C_rem = Ω :=
      union_sdiff_cancel (union_subset hA_sub hB_sub)
    have hdisj_rem : Disjoint (A ∪ B) C_rem := disjoint_sdiff_self_right
    have hint_split : ∫ x in Ω, f x = ∫ x in C_rem, f x := by
      rw [← hunion_eq, setIntegral_union hdisj_rem hC_meas
        (hf_int.mono_set (union_subset hA_sub hB_sub)) (hf_int.mono_set Set.sdiff_subset),
        setIntegral_union hdisj_AB hB_open.measurableSet
          (hf_int.mono_set hA_sub) (hf_int.mono_set hB_sub),
        hB_int, add_neg_cancel, zero_add]
    have hrem_nn : 0 ≤ ∫ x in C_rem, f x := by
      refine setIntegral_nonneg hC_meas fun x hx ↦ ?_
      have hx_notA : x ∉ A := fun hA ↦ hx.2 (Or.inl hA)
      have hge_μ : μ ≤ ⟪x, e⟫_ℝ := by
        by_contra hlt
        exact hx_notA (mem_cap_iff.mpr ⟨hx.1, not_le.mp hlt⟩)
      dsimp only [f]
      linarith only [hge_μ]
    have hint_nn : 0 ≤ ∫ x in Ω, f x := hint_split ▸ hrem_nn
    have hint_eval : ∫ x in Ω, f x = (∫ x in Ω, ⟪x, e⟫_ℝ) - μ * volume.real Ω := by
      dsimp only [f]
      rw [integral_sub hint_inner (hint_const μ), setIntegral_const, smul_eq_mul, mul_comm]
    rw [hx_star_eq]
    have hmul : μ * volume.real Ω ≤ ∫ x in Ω, ⟪x, e⟫_ℝ := by linarith only [hint_nn, hint_eval]
    have hdiv := (le_div_iff₀ hvol_pos).mpr hmul
    rwa [div_eq_inv_mul] at hdiv
  refine ⟨x_star, fun {e} he ↦ ⟨hge he, ?_⟩⟩
  have hneg := hge (norm_neg e ▸ he : ‖-e‖ = 1)
  rw [inner_neg_right] at hneg
  linarith only [hneg]

/-- **Barycenter-bisector annular `ballDefect` bound from opposite critical-plane gaps.** -/
theorem ballDefect_le_of_critLevel_gap {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {r_in ρ_gap : ℝ} (hr_in : 0 < r_in) (hρ_nn : 0 ≤ ρ_gap) (hρ_small : 2 * ρ_gap < r_in)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z)
    (hballs : ∀ z ∈ frontier Ω, ball (z - r_in • ν z) r_in ⊆ Ω)
    (hgap : ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 →
      -critLevel Ω (-e) - critLevel Ω e ≤ ρ_gap) :
    Metric.ballDefect Ω ≤ 2 * ρ_gap := by
  have hinfo := exists_min_frontier_ball_and_critLevel hΩ_open hΩ_ne hΩ_bdd hr_in hν hballs
  obtain ⟨x_star, hbary⟩ := barycenter_inner_bounds hΩ_open hΩ_ne hΩ_bdd hr_in
    (fun he ↦ (hinfo.2 he).2.1) (fun he ↦ (hinfo.2 he).2.2.2.1)
  have hbisect : ∀ y ∈ Ω, ∀ z ∉ Ω, ‖y - x_star‖ ≤ ‖z - x_star‖ + 2 * ρ_gap := by
    intro y hy z hz
    have hzy_ne : z - y ≠ 0 := fun h0 ↦ hz (sub_eq_zero.mp h0 ▸ hy)
    have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr hzy_ne
    let u_dir : EuclideanSpace ℝ (Fin d) := ‖z - y‖⁻¹ • (z - y)
    have hu_norm : ‖u_dir‖ = 1 := by
      dsimp only [u_dir]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzy_pos),
        inv_mul_cancel₀ hzy_pos.ne']
    have hzy_inner : ⟪z - y, u_dir⟫_ℝ = ‖z - y‖ := by
      dsimp only [u_dir]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hzy_pos.ne']
    set μ_mid : ℝ := (⟪y, u_dir⟫_ℝ + ⟪z, u_dir⟫_ℝ) / 2
    have hy_lt_mid : ⟪y, u_dir⟫_ℝ < μ_mid := by
      have hdiff : ⟪z, u_dir⟫_ℝ - ⟪y, u_dir⟫_ℝ = ‖z - y‖ := by
        rw [← inner_sub_left, hzy_inner]
      dsimp only [μ_mid]
      linarith only [hdiff, hzy_pos]
    have hrefl_yz : reflectPlane u_dir μ_mid y = z := by
      rw [reflectPlane_apply]
      have hcoef : 2 * (μ_mid - ⟪y, u_dir⟫_ℝ) = ‖z - y‖ := by
        have hdiff : ⟪z, u_dir⟫_ℝ - ⟪y, u_dir⟫_ℝ = ‖z - y‖ := by
          rw [← inner_sub_left, hzy_inner]
        dsimp only [μ_mid]
        linarith only [hdiff]
      rw [hcoef]
      dsimp only [u_dir]
      rw [smul_smul, mul_inv_cancel₀ hzy_pos.ne', one_smul, add_sub_cancel]
    have hcrit_le_mid : critLevel Ω u_dir ≤ μ_mid := by
      by_contra hlt
      push Not at hlt
      have ha_lt_y : infInner Ω u_dir < ⟪y, u_dir⟫_ℝ :=
        infInner_lt_of_mem_open hΩ_open hΩ_bdd hu_norm hy
      have hmem := (hinfo.2 hu_norm).2.2.2.1 μ_mid ⟨ha_lt_y.trans hy_lt_mid, hlt⟩ y
        (mem_cap_iff.mpr ⟨hy, hy_lt_mid⟩)
      rw [hrefl_yz] at hmem
      exact hz hmem
    have hb_hi := (hbary hu_norm).2
    have hgap_u := hgap u_dir hu_norm
    have hx_le_crit : ⟪x_star, u_dir⟫_ℝ - ρ_gap ≤ critLevel Ω u_dir := by
      linarith only [hb_hi, hgap_u]
    have hsum_inner : -2 * ρ_gap ≤ ⟪y - x_star, u_dir⟫_ℝ + ⟪z - x_star, u_dir⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
      dsimp only [μ_mid] at hcrit_le_mid
      linarith only [hx_le_crit, hcrit_le_mid]
    have hsq_diff : ‖z - x_star‖ ^ 2 - ‖y - x_star‖ ^ 2 =
        ‖z - y‖ * (⟪y - x_star, u_dir⟫_ℝ + ⟪z - x_star, u_dir⟫_ℝ) := by
      have hid1 : z - x_star = (y - x_star) + (z - y) := by abel
      rw [hid1, norm_add_sq_real]
      have hid2 : ⟪y - x_star, u_dir⟫_ℝ + ⟪(y - x_star) + (z - y), u_dir⟫_ℝ =
          ‖z - y‖⁻¹ * (2 * ⟪y - x_star, z - y⟫_ℝ + ‖z - y‖ ^ 2) := by
        dsimp only [u_dir]
        rw [inner_add_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      rw [hid2, ← mul_assoc, mul_inv_cancel₀ hzy_pos.ne', one_mul]
      ring
    have hzy_tri : ‖z - y‖ ≤ ‖y - x_star‖ + ‖z - x_star‖ := by
      calc ‖z - y‖ = ‖(z - x_star) - (y - x_star)‖ := by abel_nf
        _ ≤ ‖z - x_star‖ + ‖y - x_star‖ := norm_sub_le _ _
        _ = ‖y - x_star‖ + ‖z - x_star‖ := add_comm _ _
    have hsum_pos : 0 < ‖y - x_star‖ + ‖z - x_star‖ := hzy_pos.trans_le hzy_tri
    have hlo1 : -2 * ρ_gap * ‖z - y‖ ≤ ‖z - x_star‖ ^ 2 - ‖y - x_star‖ ^ 2 := by
      rw [hsq_diff]
      have hm := mul_le_mul_of_nonneg_left hsum_inner hzy_pos.le
      linarith only [hm]
    have hlo2 : -2 * ρ_gap * (‖y - x_star‖ + ‖z - x_star‖) ≤ -2 * ρ_gap * ‖z - y‖ := by
      have hm := mul_le_mul_of_nonneg_left hzy_tri (by positivity : 0 ≤ 2 * ρ_gap)
      linarith only [hm]
    have hprod_le : (‖y - x_star‖ - ‖z - x_star‖) * (‖y - x_star‖ + ‖z - x_star‖) ≤
        (2 * ρ_gap) * (‖y - x_star‖ + ‖z - x_star‖) := by
      have hfac : (‖y - x_star‖ - ‖z - x_star‖) * (‖y - x_star‖ + ‖z - x_star‖) =
          -(‖z - x_star‖ ^ 2 - ‖y - x_star‖ ^ 2) := by ring
      linarith only [hlo1, hlo2, hfac]
    have hdiff_le := le_of_mul_le_mul_right hprod_le hsum_pos
    linarith only [hdiff_le]
  have hx_star_in : x_star ∈ Ω := by
    by_contra hx_not
    have hfr_ne := nonempty_frontier_of_open_bdd hΩ_open hΩ_ne hΩ_bdd
    obtain ⟨p₀, hp₀⟩ := hfr_ne
    have hb_p₀ := hballs p₀ hp₀
    set c₀ : EuclideanSpace ℝ (Fin d) := p₀ - r_in • ν p₀
    let dir : EuclideanSpace ℝ (Fin d) :=
      if hc : c₀ = x_star then EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
      else ‖c₀ - x_star‖⁻¹ • (c₀ - x_star)
    have hdir_u : ‖dir‖ = 1 := by
      dsimp only [dir]
      split_ifs with hc
      · simp
      · have hpos : 0 < ‖c₀ - x_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    set r_mid : ℝ := (r_in + 2 * ρ_gap) / 2
    have hr_mid_pos : 0 < r_mid := by
      dsimp only [r_mid]
      linarith only [hr_in, hρ_nn]
    have hr_mid_lt : r_mid < r_in := by
      dsimp only [r_mid]
      linarith only [hρ_small]
    let y_far : EuclideanSpace ℝ (Fin d) := c₀ + r_mid • dir
    have hy_far_Ω : y_far ∈ Ω := by
      apply hb_p₀
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr_mid_pos, hdir_u, mul_one]
      exact hr_mid_lt
    have hy_le := hbisect y_far hy_far_Ω x_star hx_not
    rw [sub_self, norm_zero, zero_add] at hy_le
    have hy_ge : r_mid ≤ ‖y_far - x_star‖ := by
      dsimp only [y_far, dir]
      split_ifs with hc
      · rw [hc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_mid_pos,
          PiLp.norm_single, norm_one, mul_one]
      · have hpos : 0 < ‖c₀ - x_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
        have hcomb : c₀ + r_mid • (‖c₀ - x_star‖⁻¹ • (c₀ - x_star)) - x_star =
            (1 + r_mid * ‖c₀ - x_star‖⁻¹) • (c₀ - x_star) := by
          rw [add_smul, one_smul, smul_smul]
          abel
        rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
        linarith only [hpos]
    dsimp only [r_mid] at hy_ge
    linarith only [hy_le, hy_ge, hρ_small]
  have hfr_ne := nonempty_frontier_of_open_bdd hΩ_open hΩ_ne hΩ_bdd
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨z₀, hz₀, hdz₀⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x_star
  set r_star : ℝ := infDist x_star (frontier Ω)
  have hr_star_pos : 0 < r_star := by
    rw [hdz₀, dist_pos]
    intro heq
    subst heq
    exact hz₀.2 (by rwa [hΩ_open.interior_eq])
  have hball_in : ball x_star r_star ⊆ Ω :=
    ball_subset_of_le_infDist_frontier hΩ_open hx_star_in le_rfl
  have hz₀_not : z₀ ∉ Ω := by
    have h := hz₀.2
    rwa [hΩ_open.interior_eq] at h
  have hz₀_norm : ‖z₀ - x_star‖ = r_star := by rw [← dist_eq_norm, dist_comm, hdz₀]
  have hball_out : Ω ⊆ ball x_star (r_star + 2 * ρ_gap) := by
    intro y hy
    obtain ⟨δ_y, hδ_y, hby⟩ := Metric.isOpen_iff.mp hΩ_open y hy
    let dir_y : EuclideanSpace ℝ (Fin d) :=
      if hyx : y = x_star then EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
      else ‖y - x_star‖⁻¹ • (y - x_star)
    have hdir_y_u : ‖dir_y‖ = 1 := by
      dsimp only [dir_y]
      split_ifs with hyx
      · simp
      · have hpos : 0 < ‖y - x_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let y' : EuclideanSpace ℝ (Fin d) := y + (δ_y / 2) • dir_y
    have hy'_Ω : y' ∈ Ω := by
      apply hby
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_y), hdir_y_u, mul_one]
      linarith only [hδ_y]
    have hle' := hbisect y' hy'_Ω z₀ hz₀_not
    rw [hz₀_norm] at hle'
    have hlt_y : ‖y - x_star‖ < ‖y' - x_star‖ := by
      dsimp only [y', dir_y]
      split_ifs with hyx
      · rw [hyx, sub_self, norm_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ_y), PiLp.norm_single, norm_one, mul_one]
        exact half_pos hδ_y
      · have hpos : 0 < ‖y - x_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        have hcomb : y + (δ_y / 2) • (‖y - x_star‖⁻¹ • (y - x_star)) - x_star =
            (1 + (δ_y / 2) * ‖y - x_star‖⁻¹) • (y - x_star) := by
          rw [add_smul, one_smul, smul_smul]
          abel
        rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
        linarith only [hδ_y]
    rw [mem_ball, dist_eq_norm]
    exact hlt_y.trans_le hle'
  have hbd := Metric.ballDefect_le_of_concentric_balls hx_star_in hr_star_pos.le
    (by linarith only [hρ_nn]) hball_in hball_out
  have hdiff_eq : (r_star + 2 * ρ_gap) - r_star = 2 * ρ_gap := by ring
  rwa [hdiff_eq] at hbd


end TauCeti.PDE

end
