module

public import PaperLib.Analysis.PDE.OverdeterminedBallDefect
public import PaperLib.Analysis.PDE.SerrinSoap.MovingPlaneDefect

import PaperLib.Analysis.PDE.SerrinSoap.HopfCoreChain
import PaperLib.Analysis.PDE.SerrinSoap.MovingPlaneCap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic

/-!
# Parallel-Surface Boundary Hopf Seeding and Gradient-Trap Folded Propagation

This module establishes the boundary Hopf seeding estimate `TauCeti.PDE.parallel_hopf_seed` on
`frontier G` at the critical moving-plane level of `Ω = G + ball 0 R` and the low-value
gradient-trap folded collar-core Harnack propagation `TauCeti.PDE.parallel_folded_propagation`
without sign hypotheses on `f 0`.

## Main declarations

* `TauCeti.PDE.parallel_hopf_seed`
* `TauCeti.PDE.parallel_folded_propagation`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

private lemma abs_max_abs_sub_le_parallel {s₁ s₂ r_pad : ℝ} :
    |max |s₁| r_pad - max |s₂| r_pad| ≤ |s₁ - s₂| := by
  have h1 : max |s₁| r_pad ≤ max |s₂| r_pad + |s₁ - s₂| := by
    refine max_le ?_ ?_
    · have ha := abs_sub_abs_le_abs_sub s₁ s₂
      have hb : |s₂| ≤ max |s₂| r_pad := le_max_left _ _
      have hc := le_abs_self (|s₁| - |s₂|)
      linarith only [ha, hb, hc]
    · have hb : r_pad ≤ max |s₂| r_pad := le_max_right _ _
      have hc : 0 ≤ |s₁ - s₂| := abs_nonneg _
      linarith only [hb, hc]
  have h2 : max |s₂| r_pad ≤ max |s₁| r_pad + |s₁ - s₂| := by
    refine max_le ?_ ?_
    · have ha := abs_sub_abs_le_abs_sub s₂ s₁
      rw [abs_sub_comm s₂ s₁] at ha
      have hb : |s₁| ≤ max |s₁| r_pad := le_max_left _ _
      have hc := le_abs_self (|s₂| - |s₁|)
      linarith only [ha, hb, hc]
    · have hb : r_pad ≤ max |s₁| r_pad := le_max_right _ _
      have hc : 0 ≤ |s₁ - s₂| := abs_nonneg _
      linarith only [hb, hc]
  exact abs_sub_le_iff.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma ext_ball_normal_eq_neg_inward {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))}
    {q z ν_in ν_z : EuclideanSpace ℝ (Fin d)} {R r_bG : ℝ}
    (hR : 0 < R) (hr_bG : 0 < r_bG)
    (hν_in_u : ‖ν_in‖ = 1) (hν_z_u : ‖ν_z‖ = 1)
    (hout_G : HasOutwardUnitNormalAt G (-ν_in) q)
    (hb_in : ball (q + r_bG • ν_in) r_bG ⊆ G)
    (hdisj : Disjoint (ball z R) G)
    (hz_vec : z - q = R • ν_z) :
    ν_z = -ν_in := by
  have hdisj_cl : Disjoint (ball z R) (closure G) := by
    refine Set.disjoint_left.mpr fun w hwb hwcl ↦ ?_
    rw [mem_ball, dist_eq_norm] at hwb
    obtain ⟨g, hgG, hgd⟩ := Metric.mem_closure_iff.mp hwcl ((R - ‖w - z‖) / 2)
      (by linarith only [hwb])
    rw [dist_eq_norm] at hgd
    have hgz : g ∈ ball z R := by
      rw [mem_ball, dist_eq_norm]
      have hd : g - z = (w - z) - (w - g) := by abel
      have htri := norm_sub_le (w - z) (w - g)
      rw [← hd] at htri
      linarith only [htri, hgd, hwb]
    exact Set.disjoint_left.mp hdisj hgz hgG
  obtain ⟨hin_G, _, _, _⟩ := hasOutwardUnitNormalAt_iff.mp hout_G
  rw [neg_neg] at hin_G
  obtain ⟨_, _, _, htan_G⟩ := hasInwardUnitNormalAt_iff.mp hin_G
  have horth : ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν_in⟫_ℝ = 0 → ⟪τ, ν_z⟫_ℝ = 0 := by
    intro τ hτ
    obtain ⟨γ, hγ0, hγd, hγev⟩ := htan_G τ hτ
    have hhd : HasDerivAt (fun t : ℝ ↦ ‖γ t - z‖ ^ 2) (2 * ⟪q - z, τ⟫_ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ γ t - z) τ 0 := hγd.sub_const z
      have h2 := h1.inner ℝ h1
      simpa [real_inner_self_eq_norm_sq, hγ0, real_inner_comm τ (q - z), two_mul] using h2
    have hqz_norm : ‖q - z‖ = R := by
      rw [norm_sub_rev, hz_vec, norm_smul, Real.norm_of_nonneg hR.le, hν_z_u, mul_one]
    have hloc : IsLocalMin (fun t : ℝ ↦ ‖γ t - z‖ ^ 2) 0 := by
      rw [IsLocalMin]
      filter_upwards [hγev] with t ht
      have hnot : γ t ∉ ball z R := Set.disjoint_right.mp hdisj_cl (frontier_subset_closure ht)
      rw [mem_ball, dist_eq_norm, not_lt] at hnot
      rw [hγ0, hqz_norm]
      exact pow_le_pow_left₀ hR.le hnot 2
    have hz0 : 2 * ⟪q - z, τ⟫_ℝ = 0 := hloc.hasDerivAt_eq_zero hhd
    have hqz_eq : q - z = -(R • ν_z) := by
      have hd : q - z = -(z - q) := by abel
      rw [hd, hz_vec]
    rw [hqz_eq, inner_neg_left, real_inner_smul_left, real_inner_comm] at hz0
    have hprod : R * ⟪τ, ν_z⟫_ℝ = 0 := by linarith only [hz0]
    exact (mul_eq_zero.mp hprod).resolve_left hR.ne'
  let w_orth : EuclideanSpace ℝ (Fin d) := ν_z - ⟪ν_z, ν_in⟫_ℝ • ν_in
  have hw_in : ⟪w_orth, ν_in⟫_ℝ = 0 := by
    dsimp only [w_orth]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_in_u, one_pow,
      mul_one, sub_self]
  have hw_sq : ‖w_orth‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w_orth]
    rw [inner_sub_right, horth w_orth hw_in, real_inner_smul_right, hw_in, mul_zero, sub_zero]
  have hcol : ν_z = ⟪ν_z, ν_in⟫_ℝ • ν_in :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))
  have habs1 : |⟪ν_z, ν_in⟫_ℝ| = 1 := by
    have hn : ‖ν_z‖ = |⟪ν_z, ν_in⟫_ℝ| := by
      conv_lhs => rw [hcol]
      rw [norm_smul, Real.norm_eq_abs, hν_in_u, mul_one]
    exact hn.symm.trans hν_z_u
  rcases le_or_gt 0 ⟪ν_z, ν_in⟫_ℝ with hnn | hneg
  · exfalso
    have hval1 : ⟪ν_z, ν_in⟫_ℝ = 1 := by rwa [abs_of_nonneg hnn] at habs1
    have hν_eq : ν_z = ν_in := by rw [hcol, hval1, one_smul]
    set s_in : ℝ := min r_bG (R / 2)
    have hs_pos : 0 < s_in := lt_min hr_bG (half_pos hR)
    have hs_le1 : s_in ≤ r_bG := min_le_left _ _
    have hs_le2 : s_in ≤ R / 2 := min_le_right _ _
    have hmem_G : q + s_in • ν_in ∈ G := by
      apply hb_in
      rw [mem_ball, dist_eq_norm]
      have hd : (q + s_in • ν_in) - (q + r_bG • ν_in) = (-(r_bG - s_in)) • ν_in := by
        rw [neg_smul, sub_smul]
        abel
      rw [hd, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by linarith only [hs_le1]), hν_in_u, mul_one]
      linarith only [hs_pos]
    have hmem_b : q + s_in • ν_in ∈ ball z R := by
      rw [mem_ball, dist_eq_norm]
      have hd : (q + s_in • ν_in) - z = (-(R - s_in)) • ν_in := by
        have h1 : (q + s_in • ν_in) - z = s_in • ν_in - (z - q) := by abel
        rw [h1, hz_vec, hν_eq, neg_smul, sub_smul]
        abel
      rw [hd, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by linarith only [hs_le2, hR]), hν_in_u, mul_one]
      linarith only [hs_pos]
    exact Set.disjoint_left.mp hdisj hmem_b hmem_G
  · have hval_neg : ⟪ν_z, ν_in⟫_ℝ = -1 := by
      rw [abs_of_neg hneg] at habs1
      linarith only [habs1]
    rw [hcol, hval_neg, neg_one_smul]

/-- **Parallel-Surface Critical Touching Hopf Seed**: at the critical moving-plane level
`lam = critLevel (G + ball 0 R) e`, there exists an interior seed point `y_0 ∈ G + ball 0 R` at
boundary distance `≥ 3 * R / 4` and cap depth `⟪y_0, e⟫_ℝ ≤ lam - R / 8` where `w_e y_0` is
bounded linearly by the oscillation Lipschitz seminorm `η` of `u` on `frontier G`. -/
lemma parallel_hopf_seed {d : ℕ} [NeZero d]
    {α R r₀ M_bdry D_max M_c2 L_f c_hopf1 η : ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {e : EuclideanSpace ℝ (Fin d)}
    (hR : 0 < R) (hMc2 : 0 < M_c2) (hLf : 0 ≤ L_f)
    (hc_hopf1 : 0 < c_hopf1) (hη_nn : 0 ≤ η) (he : ‖e‖ = 1)
    (hG_ne : G.Nonempty) (hG_bdd : Bornology.IsBounded G)
    (hG_ck : HasCkHolderBoundary 2 α r₀ M_bdry G)
    (hG_diam : Metric.diam G ≤ D_max)
    (hν : ∀ z ∈ frontier (G + ball 0 R), HasOutwardUnitNormalAt (G + ball 0 R) (ν z) z)
    (hu_cd : ∀ x ∈ closure (G + ball 0 R), ContDiffAt ℝ 2 u x)
    (hu_c2 : ∀ x ∈ closure (G + ball 0 R),
      |u x| + ‖gradient u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M_c2)
    (hu_pos : ∀ x ∈ G + ball 0 R, 0 < u x)
    (hu_zero : ∀ z ∈ frontier (G + ball 0 R), u z = 0)
    (hu_slope : ∀ z ∈ frontier (G + ball 0 R), 0 < -⟪gradient u z, ν z⟫_ℝ)
    (hu_lip_lap : ∀ x ∈ G + ball 0 R, ∀ y ∈ G + ball 0 R, |Δ u y - Δ u x| ≤ L_f * |u y - u x|)
    (hlip_G : ∀ x ∈ frontier G, ∀ y ∈ frontier G, |u x - u y| ≤ η * dist x y)
    (hhopf1 : ∀ (y_c : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      ContinuousOn w (closedBall y_c (R / 4)) →
      ContDiffOn ℝ 2 w (ball y_c (R / 4)) →
      (∀ x ∈ ball y_c (R / 4), 0 ≤ w x) →
      (∀ x ∈ ball y_c (R / 4), |Δ w x| ≤ L_f * w x) →
      ∀ x ∈ closedBall y_c (R / 4), (R / 4) / 2 ≤ ‖x - y_c‖ →
        c_hopf1 * w y_c * (R / 4 - ‖x - y_c‖) ≤ w x) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := G + ball 0 R
    let lam : ℝ := critLevel Ω e
    ∃ y_0 ∈ Ω, 3 * R / 4 ≤ infDist y_0 (frontier Ω) ∧
      ⟪y_0, e⟫_ℝ ≤ lam - R / 8 ∧
      u (reflectPlane e lam y_0) - u y_0 ≤ (max D_max (2 / c_hopf1) + 1) * η := by
  intro Ω lam
  have hG_open : IsOpen G := hG_ck.isOpen
  have hΩ_open : IsOpen Ω := hG_open.add_right
  have hΩ_bdd : Bornology.IsBounded Ω := hG_bdd.add isBounded_ball
  obtain ⟨g₀, hg₀⟩ := hG_ne
  have hΩ_ne : Ω.Nonempty :=
    ⟨g₀, (closure_add_ball_eq G R).2 g₀ (subset_closure hg₀) (mem_ball_self hR)⟩
  have hu_cont : ContinuousOn u (closure Ω) :=
    fun x hx ↦ (hu_cd x hx).continuousAt.continuousWithinAt
  have hballs_R : ∀ z ∈ frontier Ω, ball (z - R • ν z) R ⊆ Ω := fun z hz ↦
    (parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hz (hν z hz)).2.1
  obtain ⟨_, hdir_min⟩ :=
    exists_min_frontier_ball_and_critLevel hΩ_open hΩ_ne hΩ_bdd hR hν hballs_R
  obtain ⟨_, _, _, _, hfold_cl_cap⟩ := hdir_min he
  obtain ⟨hw_nn, hfold_lam, hw_reg, hw_lap⟩ :=
    moving_planes_nonneg_on_crit_cap hΩ_open hΩ_ne hΩ_bdd hLf hu_cd hu_pos hu_zero hu_lip_lap he
  obtain ⟨p, hp_fr, q, hq_Ω, hq_ball, hp_vec, hq_le_lam, htouch⟩ :=
    exists_critical_touching_point hΩ_open hΩ_ne hΩ_bdd hR hν hballs_R hLf
      hu_cd hu_pos hu_zero hu_slope hu_lip_lap he
  have hpar_p := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hp_fr (hν p hp_fr)
  have hq_eq : q = p - R • ν p := by
    calc q = p - (p - q) := by abel
      _ = p - R • ν p := by rw [hp_vec]
  have hq_frG : q ∈ frontier G := hq_eq ▸ hpar_p.1
  have hνp_u : ‖ν p‖ = 1 := by
    have hin := (hasOutwardUnitNormalAt_iff.mp (hν p hp_fr)).1
    have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
    rwa [norm_neg] at hn
  let w_e : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u (reflectPlane e lam x) - u x
  have hcont_refl : Continuous (reflectPlane e lam) :=
    ((reflectPlaneAffineEquiv he lam).continuous).congr (reflectPlaneAffineEquiv_apply he lam)
  have hw_cd_cap : ContDiffOn ℝ 2 w_e (cap Ω e lam) :=
    (hw_reg lam).mono fun z hz ↦ ⟨(mem_cap_iff.mp hz).1, hfold_lam z hz⟩
  have hw_pde_cap : ∀ z ∈ cap Ω e lam, |Δ w_e z| ≤ L_f * w_e z := fun z hz ↦ by
    have hl := hw_lap lam z ⟨(mem_cap_iff.mp hz).1, hfold_lam z hz⟩
    rwa [abs_of_nonneg (hw_nn z hz)] at hl
  set C_seed : ℝ := max D_max (2 / c_hopf1) + 1
  by_cases hq_far : R / 8 < lam - ⟪q, e⟫_ℝ
  · rcases htouch with ⟨_, hp'_fr, hνp'_eq⟩ | ⟨_, hq_eq_lam, _⟩
    · set p' : EuclideanSpace ℝ (Fin d) := reflectPlane e lam p
      have hpar_p' := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hp'_fr (hν p' hp'_fr)
      have hrefl_q : reflectPlane e lam q = p' - R • ν p' := by
        rw [hq_eq]
        dsimp only [p']
        rw [hνp'_eq, reflectPlane_apply, reflectPlane_apply, inner_sub_left,
          real_inner_smul_left, smul_sub, smul_smul]
        have hc : 2 * (lam - (⟪p, e⟫_ℝ - R * ⟪ν p, e⟫_ℝ)) =
            2 * (lam - ⟪p, e⟫_ℝ) + R * (2 * ⟪ν p, e⟫_ℝ) := by ring
        rw [hc, add_smul]
        abel
      have hq'_frG : reflectPlane e lam q ∈ frontier G := hrefl_q ▸ hpar_p'.1
      have hq_dist_Ω : 3 * R / 4 ≤ infDist q (frontier Ω) := by
        have hle := le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd hR hq_ball
        linarith only [hle, hR]
      have hdist_qq' : dist (reflectPlane e lam q) q ≤ D_max := by
        have h1 := Metric.dist_le_diam_of_mem hG_bdd.closure
          (frontier_subset_closure hq'_frG) (frontier_subset_closure hq_frG)
        rw [Metric.diam_closure] at h1
        exact h1.trans hG_diam
      have hwq_le : w_e q ≤ C_seed * η := by
        have h1 : w_e q ≤ η * dist (reflectPlane e lam q) q :=
          (le_abs_self _).trans (hlip_G (reflectPlane e lam q) hq'_frG q hq_frG)
        have h2 : η * dist (reflectPlane e lam q) q ≤ D_max * η := by
          have hm := mul_le_mul_of_nonneg_left hdist_qq' hη_nn
          linarith only [hm]
        have h3 : D_max ≤ C_seed :=
          (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 hη_nn)
      exact ⟨q, hq_Ω, hq_dist_Ω, by linarith only [hq_far], hwq_le⟩
    · exfalso
      linarith only [hq_far, hq_eq_lam, hR]
  · push Not at hq_far
    rcases eq_or_lt_of_le hq_le_lam with hq_eq_lam | hq_lt_lam
    · obtain ⟨hr_bG, hG_trap⟩ := ckHolderBoundary_quadratic_trap_and_balls hG_ck
      obtain ⟨ν_in, hν_in_u, hout_G, _, _, _, _, hb_G⟩ := hG_trap q hq_frG
      have hνp_eq_neg : ν p = -ν_in :=
        ext_ball_normal_eq_neg_inward hR hr_bG hν_in_u hνp_u hout_G
          (hb_G _ ⟨hr_bG, le_rfl⟩).1 hpar_p.2.2 hp_vec
      rcases htouch with ⟨hp_lt, hp'_fr, hνp'_eq⟩ | ⟨_, _, hνp_orth⟩
      · exfalso
        set p' : EuclideanSpace ℝ (Fin d) := reflectPlane e lam p
        have hpar_p' := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hp'_fr (hν p' hp'_fr)
        have hrefl_q_self : reflectPlane e lam q = q := by
          rw [reflectPlane_apply, hq_eq_lam, sub_self, mul_zero, zero_smul, add_zero]
        have hrefl_q : reflectPlane e lam q = p' - R • ν p' := by
          rw [hq_eq]
          dsimp only [p']
          rw [hνp'_eq, reflectPlane_apply, reflectPlane_apply, inner_sub_left,
            real_inner_smul_left, smul_sub, smul_smul]
          have hc : 2 * (lam - (⟪p, e⟫_ℝ - R * ⟪ν p, e⟫_ℝ)) =
              2 * (lam - ⟪p, e⟫_ℝ) + R * (2 * ⟪ν p, e⟫_ℝ) := by ring
          rw [hc, add_smul]
          abel
        have hp'_vec : p' - q = R • ν p' := by
          have h1 : q = p' - R • ν p' := hrefl_q_self.symm.trans hrefl_q
          calc p' - q = p' - (p' - R • ν p') := by rw [← h1]
            _ = R • ν p' := by abel
        have hνp'_u : ‖ν p'‖ = 1 := by
          have hin := (hasOutwardUnitNormalAt_iff.mp (hν p' hp'_fr)).1
          have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
          rwa [norm_neg] at hn
        have hνp'_eq_neg : ν p' = -ν_in :=
          ext_ball_normal_eq_neg_inward hR hr_bG hν_in_u hνp'_u hout_G
            (hb_G _ ⟨hr_bG, le_rfl⟩).1 hpar_p'.2.2 hp'_vec
        have hpp'_eq : p = p' := by
          have h1 : p = q + R • (-ν_in) := by
            calc p = q + (p - q) := by abel
              _ = q + R • (-ν_in) := by rw [hp_vec, hνp_eq_neg]
          have h2 : p' = q + R • (-ν_in) := by
            calc p' = q + (p' - q) := by abel
              _ = q + R • (-ν_in) := by rw [hp'_vec, hνp'_eq_neg]
          exact h1.trans h2.symm
        have hp'_gt : lam < ⟪p', e⟫_ℝ := by
          dsimp only [p']
          rw [reflectPlane_apply, inner_add_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one]
          linarith only [hp_lt]
        rw [← hpp'_eq] at hp'_gt
        linarith only [hp_lt, hp'_gt]
      · let y_0 : EuclideanSpace ℝ (Fin d) := q - (R / 4) • e
        have hy0_ball34 : ball y_0 (3 * R / 4) ⊆ Ω := fun z hz ↦ by
          apply hq_ball
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have hd_z : z - q = (z - y_0) - (R / 4) • e := by
            dsimp only [y_0]
            abel
          have htri := norm_sub_le (z - y_0) ((R / 4) • e)
          rw [← hd_z, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri
          linarith only [htri, hz]
        have hy0_Ω : y_0 ∈ Ω := hy0_ball34 (mem_ball_self (by positivity))
        have hy0_dist : 3 * R / 4 ≤ infDist y_0 (frontier Ω) :=
          le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (by positivity) hy0_ball34
        have hy0_in : ⟪y_0, e⟫_ℝ = lam - R / 4 := by
          dsimp only [y_0]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
            mul_one, hq_eq_lam]
        have hb_y0_cap : ball y_0 (R / 4) ⊆ cap Ω e lam := fun z hz ↦ by
          have hz_Ω : z ∈ Ω := hy0_ball34 (ball_subset_ball (by linarith only [hR]) hz)
          rw [mem_ball, dist_eq_norm] at hz
          have hcs : ⟪z - y_0, e⟫_ℝ ≤ ‖z - y_0‖ := by
            have h1 := real_inner_le_norm (z - y_0) e
            rwa [he, mul_one] at h1
          rw [inner_sub_left, hy0_in] at hcs
          exact mem_cap_iff.mpr ⟨hz_Ω, by linarith only [hcs, hz]⟩
        have hcb_y0_cl : closedBall y_0 (R / 4) ⊆ closure (cap Ω e lam) := by
          rw [← closure_ball y_0 (by positivity)]
          exact closure_mono hb_y0_cap
        have hw_cont_y0 : ContinuousOn w_e (closedBall y_0 (R / 4)) := by
          have hcl_sub : closure (cap Ω e lam) ⊆ closure Ω :=
            closure_minimal (fun z hz ↦ subset_closure (mem_cap_iff.mp hz).1) isClosed_closure
          have hrefl_cl : MapsTo (reflectPlane e lam) (closure (cap Ω e lam)) (closure Ω) :=
            closure_minimal (fun z hz ↦ hfold_cl_cap z hz) (isClosed_closure.preimage hcont_refl)
          exact ((hu_cont.comp hcont_refl.continuousOn hrefl_cl).sub
            (hu_cont.mono hcl_sub)).mono hcb_y0_cl
        have hh1 := fun x hx_cb hx_ge ↦
          hhopf1 y_0 w_e hw_cont_y0 (hw_cd_cap.mono hb_y0_cap)
            (fun z hz ↦ hw_nn z (hb_y0_cap hz))
            (fun z hz ↦ hw_pde_cap z (hb_y0_cap hz)) x hx_cb hx_ge
        obtain ⟨hin_G, _, _, _⟩ := hasOutwardUnitNormalAt_iff.mp hout_G
        rw [neg_neg] at hin_G
        obtain ⟨_, _, _, htan_G⟩ := hasInwardUnitNormalAt_iff.mp hin_G
        have hne_orth : ⟪-e, ν_in⟫_ℝ = 0 := by
          have h1 : ⟪ν_in, e⟫_ℝ = 0 := by
            have heq : ν_in = -ν p := by
              rw [hνp_eq_neg, neg_neg]
            rw [heq, inner_neg_left, hνp_orth, neg_zero]
          rw [inner_neg_left, real_inner_comm, h1, neg_zero]
        obtain ⟨γ, hγ0, hγd, hγev⟩ := htan_G (-e) hne_orth
        let r_err : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (γ t - q) + t • e
        have herr_hd : HasDerivAt r_err 0 0 := by
          have hd1 : HasDerivAt (fun t : ℝ ↦ γ t - q) (-e) 0 := hγd.sub_const q
          have hd2 : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
          refine (hd1.add hd2).congr_deriv ?_
          abel
        have herr0 : r_err 0 = 0 := by
          dsimp only [r_err]
          rw [hγ0, sub_self, zero_smul, add_zero]
        have herr_sl_pos : Tendsto (fun t : ℝ ↦ t⁻¹ * ‖r_err t‖) (𝓝[>] 0) (𝓝 0) := by
          have h1 := herr_hd.tendsto_slope_zero_right.norm
          rw [norm_zero] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [zero_add, herr0, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        have hnt_zero : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
          have h1 := (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
          rwa [neg_zero] at h1
        have herr_sl_neg : Tendsto (fun t : ℝ ↦ t⁻¹ * ‖r_err (-t)‖) (𝓝[>] 0) (𝓝 0) := by
          have hneg_gt : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[<] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨hnt_zero.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ neg_lt_zero.mpr ht⟩
          have h1 := (herr_hd.tendsto_slope_zero_left.comp hneg_gt).norm
          rw [norm_zero] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          dsimp only [Function.comp_def]
          rw [zero_add, herr0, sub_zero, norm_smul, Real.norm_eq_abs, inv_neg, abs_neg,
            abs_of_pos (inv_pos.mpr ht)]
        have hev_neg_frG : ∀ᶠ t in 𝓝 (0 : ℝ), γ (-t) ∈ frontier G :=
          hnt_zero.eventually hγev
        have hu_lip_ball : ∀ a ∈ ball q R, ∀ b ∈ ball q R, |u a - u b| ≤ M_c2 * ‖a - b‖ := by
          intro a ha b hb
          have hconv := convex_ball q R
          have hdiff_on : ∀ z ∈ ball q R, DifferentiableWithinAt ℝ u (ball q R) z :=
            fun z hz ↦ ((hu_cd z (subset_closure (hq_ball hz))).differentiableAt
              two_ne_zero).differentiableWithinAt
          have hbd_on : ∀ z ∈ ball q R, ‖fderivWithin ℝ u (ball q R) z‖ ≤ M_c2 := fun z hz ↦ by
            rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz)
              ((hu_cd z (subset_closure (hq_ball hz))).differentiableAt two_ne_zero)]
            have hc2 := hu_c2 z (subset_closure (hq_ball hz))
            have hfn : ‖fderiv ℝ u z‖ = ‖gradient u z‖ := by
              have hg := (hasGradientAt_iff_hasFDerivAt.mp
                ((hu_cd z (subset_closure (hq_ball hz))).differentiableAt
                  two_ne_zero).hasGradientAt).fderiv
              rw [hg, LinearIsometryEquiv.norm_map]
            rw [hfn]
            have ha0 := abs_nonneg (u z)
            have hb0 := norm_nonneg (fderiv ℝ (fderiv ℝ u) z)
            linarith only [hc2, ha0, hb0]
          simpa only [Real.norm_eq_abs] using
            hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff_on hbd_on hb ha
        have hwy0_nn : 0 ≤ w_e y_0 := hw_nn y_0 (hb_y0_cap (mem_ball_self (by positivity)))
        have hlhs_tend : Tendsto
            (fun t : ℝ ↦ c_hopf1 * w_e y_0 * (1 - t⁻¹ * ‖r_err t‖)) (𝓝[>] 0)
            (𝓝 (c_hopf1 * w_e y_0)) := by
          have h1 : Tendsto (fun t : ℝ ↦ 1 - t⁻¹ * ‖r_err t‖) (𝓝[>] 0) (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub herr_sl_pos
          rw [sub_zero] at h1
          simpa only [mul_one] using tendsto_const_nhds.mul h1
        have hrhs_tend : Tendsto
            (fun t : ℝ ↦ M_c2 * (t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖) +
              η * (2 + t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖)) (𝓝[>] 0)
            (𝓝 (2 * η)) := by
          have hsum0 : Tendsto (fun t : ℝ ↦ t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖)
              (𝓝[>] 0) (𝓝 0) := by
            simpa using herr_sl_pos.add herr_sl_neg
          have hterm1 : Tendsto
              (fun t : ℝ ↦ M_c2 * (t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖))
              (𝓝[>] 0) (𝓝 0) := by
            simpa only [mul_zero] using tendsto_const_nhds.mul hsum0
          have hterm2 : Tendsto
              (fun t : ℝ ↦ η * (2 + t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖))
              (𝓝[>] 0) (𝓝 (η * 2)) := by
            have h2s : Tendsto (fun t : ℝ ↦ 2 + (t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖))
                (𝓝[>] 0) (𝓝 (2 + 0)) := tendsto_const_nhds.add hsum0
            rw [add_zero] at h2s
            refine (tendsto_const_nhds.mul h2s).congr fun t ↦ ?_
            ring
          have hcomb := hterm1.add hterm2
          rw [zero_add, mul_comm η 2] at hcomb
          exact hcomb
        have hle_lim : c_hopf1 * w_e y_0 ≤ 2 * η := by
          refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
          filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R / 16),
            herr_sl_pos.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
            herr_sl_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
            nhdsWithin_le_nhds (hγev.and hev_neg_frG)] with
            t ht ht_sl hmt_sl ⟨hγt_fr, hγmt_fr⟩
          have herr_t_half : ‖r_err t‖ < t / 2 := by
            have hm := mul_lt_mul_of_pos_left ht_sl ht.1
            rw [← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul] at hm
            linarith only [hm]
          have herr_mt_half : ‖r_err (-t)‖ < t / 2 := by
            have hm := mul_lt_mul_of_pos_left hmt_sl ht.1
            rw [← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul] at hm
            linarith only [hm]
          have hγt_eq : γ t = q - t • e + r_err t := by
            dsimp only [r_err]
            abel
          have hγmt_eq : γ (-t) = q + t • e + r_err (-t) := by
            dsimp only [r_err]
            rw [neg_smul]
            abel
          have hdiff_y0 : γ t - y_0 = (R / 4 - t) • e + r_err t := by
            rw [hγt_eq]
            dsimp only [y_0]
            rw [sub_smul]
            abel
          have hnorm_hi : ‖γ t - y_0‖ ≤ R / 4 - t + ‖r_err t‖ := by
            have htri := norm_add_le ((R / 4 - t) • e) (r_err t)
            rw [← hdiff_y0, norm_smul,
              Real.norm_of_nonneg (by linarith only [ht.2, hR]), he, mul_one] at htri
            exact htri
          have hnorm_lo : (R / 4) / 2 ≤ ‖γ t - y_0‖ := by
            have hd : (R / 4 - t) • e = (γ t - y_0) - r_err t := by
              rw [hdiff_y0]
              abel
            have htri := norm_sub_le (γ t - y_0) (r_err t)
            rw [← hd, norm_smul, Real.norm_of_nonneg (by linarith only [ht.2, hR]),
              he, mul_one] at htri
            linarith only [htri, ht.2, herr_t_half, hR]
          have hcb_γt : γ t ∈ closedBall y_0 (R / 4) := by
            rw [mem_closedBall, dist_eq_norm]
            linarith only [hnorm_hi, herr_t_half, ht.1]
          have hhopf_lo : c_hopf1 * w_e y_0 * (t - ‖r_err t‖) ≤ w_e (γ t) :=
            (mul_le_mul_of_nonneg_left (by linarith only [hnorm_hi])
              (mul_nonneg hc_hopf1.le hwy0_nn)).trans (hh1 (γ t) hcb_γt hnorm_lo)
          have hrefl_q_self : reflectPlane e lam q = q := by
            rw [reflectPlane_apply, hq_eq_lam, sub_self, mul_zero, zero_smul, add_zero]
          have hrefl_γt_ball : reflectPlane e lam (γ t) ∈ ball q R := by
            rw [mem_ball]
            conv_lhs => rw [← hrefl_q_self, ← reflectPlaneAffineEquiv_apply he lam (γ t),
              ← reflectPlaneAffineEquiv_apply he lam q]
            rw [(reflectPlaneAffineEquiv he lam).dist_map, dist_eq_norm]
            have hd : γ t - q = (-(t • e)) + r_err t := by
              rw [hγt_eq]
              abel
            have htri := norm_add_le (-(t • e)) (r_err t)
            rw [← hd, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le, he, mul_one] at htri
            linarith only [htri, herr_t_half, ht.2, hR]
          have hγmt_ball : γ (-t) ∈ ball q R := by
            rw [mem_ball, dist_eq_norm]
            have hd : γ (-t) - q = t • e + r_err (-t) := by
              rw [hγmt_eq]
              abel
            have htri := norm_add_le (t • e) (r_err (-t))
            rw [← hd, norm_smul, Real.norm_of_nonneg ht.1.le, he, mul_one] at htri
            linarith only [htri, herr_mt_half, ht.2, hR]
          have hrefl_qsub : reflectPlane e lam (q - t • e) = q + t • e := by
            rw [reflectPlane_apply, inner_sub_left, hq_eq_lam, real_inner_smul_left,
              real_inner_self_eq_norm_sq, he, one_pow, mul_one]
            have hc : 2 * (lam - (lam - t)) = t + t := by ring
            rw [hc, add_smul]
            abel
          have hnorm_refl_diff :
              ‖reflectPlane e lam (γ t) - γ (-t)‖ ≤ ‖r_err t‖ + ‖r_err (-t)‖ := by
            have hd1 : ‖reflectPlane e lam (γ t) - (q + t • e)‖ = ‖r_err t‖ := by
              rw [← hrefl_qsub, ← reflectPlaneAffineEquiv_apply he lam (γ t),
                ← reflectPlaneAffineEquiv_apply he lam (q - t • e), ← dist_eq_norm,
                (reflectPlaneAffineEquiv he lam).dist_map, dist_eq_norm, hγt_eq,
                add_sub_cancel_left]
            have hd2 : (q + t • e) - γ (-t) = -r_err (-t) := by
              rw [hγmt_eq]
              abel
            have hsplit : reflectPlane e lam (γ t) - γ (-t) =
                (reflectPlane e lam (γ t) - (q + t • e)) + ((q + t • e) - γ (-t)) := by abel
            have htri := norm_add_le (reflectPlane e lam (γ t) - (q + t • e))
              ((q + t • e) - γ (-t))
            rw [← hsplit, hd1, hd2, norm_neg] at htri
            exact htri
          have hu_err :
              u (reflectPlane e lam (γ t)) - u (γ (-t)) ≤
                M_c2 * (‖r_err t‖ + ‖r_err (-t)‖) :=
            ((le_abs_self _).trans
              (hu_lip_ball (reflectPlane e lam (γ t)) hrefl_γt_ball (γ (-t)) hγmt_ball)).trans
              (mul_le_mul_of_nonneg_left hnorm_refl_diff hMc2.le)
          have hnorm_γ_diff : ‖γ (-t) - γ t‖ ≤ 2 * t + ‖r_err t‖ + ‖r_err (-t)‖ := by
            have hd : γ (-t) - γ t = ((2 * t) • e + r_err (-t)) - r_err t := by
              rw [hγmt_eq, hγt_eq, mul_smul, two_smul]
              abel
            have htri1 := norm_sub_le ((2 * t) • e + r_err (-t)) (r_err t)
            have htri2 := norm_add_le ((2 * t) • e) (r_err (-t))
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [ht.1]), he, mul_one] at htri2
            rw [← hd] at htri1
            linarith only [htri1, htri2]
          have hu_osc :
              u (γ (-t)) - u (γ t) ≤ η * (2 * t + ‖r_err t‖ + ‖r_err (-t)‖) := by
            have h1 := (le_abs_self _).trans (hlip_G (γ (-t)) hγmt_fr (γ t) hγt_fr)
            rw [dist_eq_norm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hnorm_γ_diff hη_nn)
          have hw_split : w_e (γ t) =
              (u (reflectPlane e lam (γ t)) - u (γ (-t))) + (u (γ (-t)) - u (γ t)) := by
            dsimp only [w_e]
            ring
          have hcomb_t :
              c_hopf1 * w_e y_0 * (t - ‖r_err t‖) ≤
                M_c2 * (‖r_err t‖ + ‖r_err (-t)‖) +
                  η * (2 * t + ‖r_err t‖ + ‖r_err (-t)‖) := by
            linarith only [hhopf_lo, hw_split, hu_err, hu_osc]
          have hmul_inv := mul_le_mul_of_nonneg_left hcomb_t (inv_pos.mpr ht.1).le
          have hlhs_id :
              t⁻¹ * (c_hopf1 * w_e y_0 * (t - ‖r_err t‖)) =
                c_hopf1 * w_e y_0 * (1 - t⁻¹ * ‖r_err t‖) := by
            calc t⁻¹ * (c_hopf1 * w_e y_0 * (t - ‖r_err t‖)) =
                c_hopf1 * w_e y_0 * (t⁻¹ * t - t⁻¹ * ‖r_err t‖) := by ring
              _ = c_hopf1 * w_e y_0 * (1 - t⁻¹ * ‖r_err t‖) := by
                rw [inv_mul_cancel₀ ht.1.ne']
          have hrhs_id :
              t⁻¹ * (M_c2 * (‖r_err t‖ + ‖r_err (-t)‖) +
                η * (2 * t + ‖r_err t‖ + ‖r_err (-t)‖)) =
                M_c2 * (t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖) +
                  η * (2 + t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖) := by
            calc t⁻¹ * (M_c2 * (‖r_err t‖ + ‖r_err (-t)‖) +
                  η * (2 * t + ‖r_err t‖ + ‖r_err (-t)‖)) =
                M_c2 * (t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖) +
                  η * (2 * (t⁻¹ * t) + t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖) := by ring
              _ = M_c2 * (t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖) +
                  η * (2 + t⁻¹ * ‖r_err t‖ + t⁻¹ * ‖r_err (-t)‖) := by
                rw [inv_mul_cancel₀ ht.1.ne', mul_one]
          rwa [hlhs_id, hrhs_id] at hmul_inv
        have hwy0_le : w_e y_0 ≤ C_seed * η := by
          have h1 : w_e y_0 ≤ (2 / c_hopf1) * η := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hc_hopf1]
            linarith only [hle_lim]
          have h2 : 2 / c_hopf1 ≤ C_seed :=
            (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 hη_nn)
        exact ⟨y_0, hy0_Ω, hy0_dist, by linarith only [hy0_in, hR], hwy0_le⟩
    · rcases htouch with ⟨_, hp'_fr, hνp'_eq⟩ | ⟨_, hq_eq_lam, _⟩
      · set d_q : ℝ := lam - ⟪q, e⟫_ℝ
        have hdq_pos : 0 < d_q := sub_pos.mpr hq_lt_lam
        let y_0 : EuclideanSpace ℝ (Fin d) := q + (d_q - R / 4) • e
        have hy0_ball34 : ball y_0 (3 * R / 4) ⊆ Ω := fun z hz ↦ by
          apply hq_ball
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have hd_z : z - q = (z - y_0) - (R / 4 - d_q) • e := by
            dsimp only [y_0]
            module
          have htri := norm_sub_le (z - y_0) ((R / 4 - d_q) • e)
          rw [← hd_z, norm_smul, Real.norm_of_nonneg (by linarith only [hq_far, hR]),
            he, mul_one] at htri
          linarith only [htri, hz, hdq_pos]
        have hy0_Ω : y_0 ∈ Ω := hy0_ball34 (mem_ball_self (by positivity))
        have hy0_dist : 3 * R / 4 ≤ infDist y_0 (frontier Ω) :=
          le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (by positivity) hy0_ball34
        have hy0_in : ⟪y_0, e⟫_ℝ = lam - R / 4 := by
          dsimp only [y_0, d_q]
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
            mul_one]
          ring
        have hb_y0_cap : ball y_0 (R / 4) ⊆ cap Ω e lam := fun z hz ↦ by
          have hz_Ω : z ∈ Ω := hy0_ball34 (ball_subset_ball (by linarith only [hR]) hz)
          rw [mem_ball, dist_eq_norm] at hz
          have hcs : ⟪z - y_0, e⟫_ℝ ≤ ‖z - y_0‖ := by
            have h1 := real_inner_le_norm (z - y_0) e
            rwa [he, mul_one] at h1
          rw [inner_sub_left, hy0_in] at hcs
          exact mem_cap_iff.mpr ⟨hz_Ω, by linarith only [hcs, hz]⟩
        have hcb_y0_cl : closedBall y_0 (R / 4) ⊆ closure (cap Ω e lam) := by
          rw [← closure_ball y_0 (by positivity)]
          exact closure_mono hb_y0_cap
        have hw_cont_y0 : ContinuousOn w_e (closedBall y_0 (R / 4)) := by
          have hcl_sub : closure (cap Ω e lam) ⊆ closure Ω :=
            closure_minimal (fun z hz ↦ subset_closure (mem_cap_iff.mp hz).1) isClosed_closure
          have hrefl_cl : MapsTo (reflectPlane e lam) (closure (cap Ω e lam)) (closure Ω) :=
            closure_minimal (fun z hz ↦ hfold_cl_cap z hz) (isClosed_closure.preimage hcont_refl)
          exact ((hu_cont.comp hcont_refl.continuousOn hrefl_cl).sub
            (hu_cont.mono hcl_sub)).mono hcb_y0_cl
        have hqy0_norm : ‖q - y_0‖ = R / 4 - d_q := by
          have hd : q - y_0 = (R / 4 - d_q) • e := by
            dsimp only [y_0]
            module
          rw [hd, norm_smul, Real.norm_of_nonneg (by linarith only [hq_far, hR]), he, mul_one]
        have hq_cb : q ∈ closedBall y_0 (R / 4) := by
          rw [mem_closedBall, dist_eq_norm, hqy0_norm]
          linarith only [hdq_pos]
        have hq_ge : (R / 4) / 2 ≤ ‖q - y_0‖ := by
          rw [hqy0_norm]
          linarith only [hq_far]
        have hht := hhopf1 y_0 w_e hw_cont_y0 (hw_cd_cap.mono hb_y0_cap)
          (fun z hz ↦ hw_nn z (hb_y0_cap hz))
          (fun z hz ↦ hw_pde_cap z (hb_y0_cap hz)) q hq_cb hq_ge
        rw [hqy0_norm, sub_sub_cancel] at hht
        set p' : EuclideanSpace ℝ (Fin d) := reflectPlane e lam p
        have hpar_p' := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hp'_fr (hν p' hp'_fr)
        have hrefl_q : reflectPlane e lam q = p' - R • ν p' := by
          rw [hq_eq]
          dsimp only [p']
          rw [hνp'_eq, reflectPlane_apply, reflectPlane_apply, inner_sub_left,
            real_inner_smul_left, smul_sub, smul_smul]
          have hc : 2 * (lam - (⟪p, e⟫_ℝ - R * ⟪ν p, e⟫_ℝ)) =
              2 * (lam - ⟪p, e⟫_ℝ) + R * (2 * ⟪ν p, e⟫_ℝ) := by ring
          rw [hc, add_smul]
          abel
        have hq'_frG : reflectPlane e lam q ∈ frontier G := hrefl_q ▸ hpar_p'.1
        have hdist_qq' : dist (reflectPlane e lam q) q = 2 * d_q := by
          rw [dist_eq_norm, reflectPlane_apply, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (mul_nonneg zero_le_two hdq_pos.le), he, mul_one]
        have hwq_hi : w_e q ≤ 2 * η * d_q := by
          have h1 := (le_abs_self _).trans (hlip_G (reflectPlane e lam q) hq'_frG q hq_frG)
          rw [hdist_qq'] at h1
          linarith only [h1]
        have hle_lim : c_hopf1 * w_e y_0 ≤ 2 * η :=
          le_of_mul_le_mul_right (hht.trans hwq_hi) hdq_pos
        have hwy0_le : w_e y_0 ≤ C_seed * η := by
          have h1 : w_e y_0 ≤ (2 / c_hopf1) * η := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hc_hopf1]
            linarith only [hle_lim]
          have h2 : 2 / c_hopf1 ≤ C_seed :=
            (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 hη_nn)
        exact ⟨y_0, hy0_Ω, hy0_dist, by linarith only [hy0_in, hR], hwy0_le⟩
      · exfalso
        linarith only [hq_lt_lam, hq_eq_lam]

/-- **Low-Value Gradient-Trap Folded Collar-Core Harnack Propagation**: propagates a smallness
bound on `w_e` from `y_0 ∈ C_core` across a preconnected collar core `C_core ⊆ G + ball 0 R`
without sign hypotheses on `f 0`, maintaining boundary distance via interior low-value gradient
bounds and inward collar monotonicity. -/
lemma parallel_folded_propagation {d : ℕ} [NeZero d]
    {G C_core : Set (EuclideanSpace ℝ (Fin d))}
    {R D_tot δ M_c2 L_f d₀ C_H r_step ε_0 : ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {e : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hG_open : IsOpen G) (hG_ne : G.Nonempty) (hG_bdd : Bornology.IsBounded G)
    (hR : 0 < R) (hD_tot : 0 < D_tot) (hδ : 0 < δ) (hδ_le_R8 : δ ≤ R / 8)
    (hMc2 : 0 < M_c2) (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀) (hCH_gt1 : 1 < C_H)
    (hr_step : 0 < r_step) (hε_0 : 0 ≤ ε_0) (he : ‖e‖ = 1)
    (hball : ∀ {U : Set (EuclideanSpace ℝ (Fin d))} {L_f : ℝ}
      {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ},
      IsOpen U → 0 ≤ L_f → 0 < r → L_f * (16 * √(d : ℝ) * r) ^ 2 ≤ (d : ℝ) →
      ball x₀ (17 * √(d : ℝ) * r) ⊆ U → ContDiffOn ℝ 2 w U →
      (∀ x ∈ U, 0 ≤ w x) → (∀ x ∈ U, |Δ w x| ≤ L_f * w x) →
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, w y ≤ C_H * w x)
    (hC_open : IsOpen C_core) (hC_conn : IsPreconnected C_core)
    (hC_sub : C_core ⊆ G + ball 0 R)
    (hC_diam : Metric.diam C_core ≤ D_tot)
    (hC_dist : ∀ z ∈ C_core, δ ≤ infDist z (frontier (G + ball 0 R)))
    (hν : ∀ z ∈ frontier (G + ball 0 R), HasOutwardUnitNormalAt (G + ball 0 R) (ν z) z)
    (hu_cd : ∀ x ∈ closure (G + ball 0 R), ContDiffAt ℝ 2 u x)
    (hu_c2 : ∀ x ∈ closure (G + ball 0 R),
      |u x| + ‖gradient u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M_c2)
    (hu_pos : ∀ x ∈ G + ball 0 R, 0 < u x)
    (hu_zero : ∀ z ∈ frontier (G + ball 0 R), u z = 0)
    (hray_inc : ∀ z ∈ frontier (G + ball 0 R), ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ R →
      (d₀ / 2) * (s₂ - s₁) ≤ u (z - s₂ • ν z) - u (z - s₁ • ν z))
    (hw_cd : ContDiffOn ℝ 2 (fun x ↦ u (reflectPlane e lam x) - u x) (cap (G + ball 0 R) e lam))
    (hw_nn : ∀ x ∈ cap (G + ball 0 R) e lam, 0 ≤ u (reflectPlane e lam x) - u x)
    (hw_pde : ∀ x ∈ cap (G + ball 0 R) e lam,
      |Δ (fun y ↦ u (reflectPlane e lam y) - u y) x| ≤
        L_f * (u (reflectPlane e lam x) - u x))
    (hscale : L_f * (16 * √(d : ℝ) * r_step) ^ 2 ≤ (d : ℝ))
    (hstep_small : 36 * √(d : ℝ) * r_step ≤
      min (δ / 2) (((d₀ / 8) * min (δ / 2) (d₀ / (8 * M_c2))) / (2 * M_c2)))
    (hCH_eps : C_H ^ (2 * ⌈(2 * D_tot + r_step) / r_step⌉₊ ^ d) * ε_0 ≤
      min (((d₀ / 8) * min (δ / 2) (d₀ / (8 * M_c2))) / 2)
        ((d₀ / 16) * min (min (δ / 2) (d₀ / (8 * M_c2)) / 2) ((18 * √(d : ℝ) * r_step) / 2))) :
    ∀ {y_0 z : EuclideanSpace ℝ (Fin d)},
      y_0 ∈ C_core → z ∈ C_core →
      ⟪y_0, e⟫_ℝ ≤ lam - 18 * √(d : ℝ) * r_step →
      u (reflectPlane e lam y_0) - u y_0 ≤ ε_0 →
      (⟪z, e⟫_ℝ ≤ lam - 18 * √(d : ℝ) * r_step →
        u (reflectPlane e lam z) - u z ≤
          C_H ^ (2 * ⌈(2 * D_tot + r_step) / r_step⌉₊ ^ d) * ε_0) ∧
      (lam + 18 * √(d : ℝ) * r_step ≤ ⟪z, e⟫_ℝ →
        reflectPlane e lam z ∈ G + ball 0 R ∧
        u z - u (reflectPlane e lam z) ≤
          C_H ^ (2 * ⌈(2 * D_tot + r_step) / r_step⌉₊ ^ d) * ε_0) := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := G + ball 0 R
  have hΩ_open : IsOpen Ω := hG_open.add_right
  have hΩ_bdd : Bornology.IsBounded Ω := hG_bdd.add isBounded_ball
  have hC_bdd : Bornology.IsBounded C_core := hΩ_bdd.subset hC_sub
  have hCH_pos : 0 < C_H := zero_lt_one.trans hCH_gt1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_ge1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos d))
  intro y_0 z hy_0 hz hy_0_in hwy_0
  let w_e : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u (reflectPlane e lam x) - u x
  have hcap_open : IsOpen (cap Ω e lam) := isOpen_cap_of_isOpen hΩ_open e lam
  set r_grad : ℝ := min (δ / 2) (d₀ / (8 * M_c2))
  have hr_grad_pos : 0 < r_grad := lt_min (half_pos hδ) (by positivity)
  set c_0 : ℝ := (d₀ / 8) * r_grad
  set δ_small : ℝ := min (δ / 2) (c_0 / (2 * M_c2))
  set r_pad : ℝ := 18 * √(d : ℝ) * r_step
  have hr_pad_pos : 0 < r_pad := by positivity
  set τ : ℝ := min (r_grad / 2) (r_pad / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hr_grad_pos) (half_pos hr_pad_pos)
  have h2pad_le : 2 * r_pad ≤ δ_small := by
    have hid : 2 * r_pad = 36 * √(d : ℝ) * r_step := by
      dsimp only [r_pad]
      ring
    rwa [hid]
  obtain ⟨g₀, hg₀⟩ := hG_ne
  have hfr_ne : (frontier Ω).Nonempty := by
    have hx₀ : g₀ ∈ Ω := (closure_add_ball_eq G R).2 g₀ (subset_closure hg₀) (mem_ball_self hR)
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcl : IsClosed Ω := by
      rw [← frontier_subset_iff_isClosed, hempty]
      exact empty_subset Ω
    have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ_open⟩ ⟨g₀, hx₀⟩
    rw [huniv] at hΩ_bdd
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have hle := hM ((|M| + 1) • e₀) (mem_univ _)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one] at hle
    have habsM := le_abs_self M
    linarith only [hle, habsM]
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hu_nn_cl : ∀ x ∈ closure Ω, 0 ≤ u x := fun x hx ↦ by
    have hsub : closure Ω ⊆ closure Ω ∩ {y | 0 ≤ u y} := by
      refine closure_minimal (fun y hy ↦ ⟨subset_closure hy, (hu_pos y hy).le⟩) ?_
      have hu_cont : ContinuousOn u (closure Ω) :=
        fun q hq ↦ (hu_cd q hq).continuousAt.continuousWithinAt
      exact hu_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    exact (hsub hx).2
  have hu_lip_inf : ∀ x ∈ Ω, u x ≤ M_c2 * infDist x (frontier Ω) := fun x hx ↦ by
    obtain ⟨p_x, hp_x, hdp_x⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x
    set s_x : ℝ := infDist x (frontier Ω)
    have hs_pos : 0 < s_x := by
      rw [hdp_x, dist_pos]
      intro heq
      subst heq
      exact hp_x.2 (by rwa [hΩ_open.interior_eq])
    have hb_x : ball x s_x ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hx le_rfl
    have hseg_cl : segment ℝ p_x x ⊆ closure Ω := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [zero_smul, add_zero]
        have ha1 : a = 1 := by linarith only [hab]
        rw [ha1, one_smul]
        exact frontier_subset_closure hp_x
      · apply subset_closure (hb_x ?_)
        rw [mem_ball, dist_eq_norm]
        have hd : (a • p_x + b • x) - x = a • (p_x - x) := by
          have hx1 : (a • p_x + b • x) - x = (a • p_x + b • x) - (a + b) • x := by
            rw [hab, one_smul]
          rw [hx1, add_smul, smul_sub]
          abel
        rw [hd, norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm, dist_comm, ← hdp_x]
        have ha_lt1 : a < 1 := by linarith only [hab, hb_pos]
        exact mul_lt_of_lt_one_left hs_pos ha_lt1
    have hfd_bd : ∀ w ∈ segment ℝ p_x x,
        HasFDerivWithinAt u (fderiv ℝ u w) (segment ℝ p_x x) w ∧ ‖fderiv ℝ u w‖ ≤ M_c2 := by
      intro w hw
      have hw_cl := hseg_cl hw
      have hw_d := (hu_cd w hw_cl).differentiableAt two_ne_zero
      refine ⟨hw_d.hasFDerivAt.hasFDerivWithinAt, ?_⟩
      have hc2 := hu_c2 w hw_cl
      have hfn : ‖fderiv ℝ u w‖ = ‖gradient u w‖ := by
        rw [(hasGradientAt_iff_hasFDerivAt.mp hw_d.hasGradientAt).fderiv,
          LinearIsometryEquiv.norm_map]
      rw [hfn]
      have ha0 := abs_nonneg (u w)
      have hb0 := norm_nonneg (fderiv ℝ (fderiv ℝ u) w)
      linarith only [hc2, ha0, hb0]
    have hmvt := (convex_segment p_x x).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hfd_bd w hw).1) (fun w hw ↦ (hfd_bd w hw).2)
      (left_mem_segment ℝ p_x x) (right_mem_segment ℝ p_x x)
    rw [hu_zero p_x hp_x, sub_zero, Real.norm_of_nonneg (hu_pos x hx).le,
      ← dist_eq_norm, ← hdp_x] at hmvt
    exact hmvt
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ x - (⟪x, e⟫_ℝ - lam + max |⟪x, e⟫_ℝ - lam| r_pad) • e
  have hΨ_inner : ∀ x, ⟪Ψ x, e⟫_ℝ ≤ lam - r_pad := fun x ↦ by
    dsimp only [Ψ]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hm : r_pad ≤ max |⟪x, e⟫_ℝ - lam| r_pad := le_max_right _ _
    linarith only [hm]
  have hΨ_fix : ∀ x, ⟪x, e⟫_ℝ ≤ lam - r_pad → Ψ x = x := fun x hx ↦ by
    have habs : |⟪x, e⟫_ℝ - lam| = lam - ⟪x, e⟫_ℝ := by
      rw [abs_of_nonpos (by linarith only [hx, hr_pad_pos])]
      ring
    have hmax : max |⟪x, e⟫_ℝ - lam| r_pad = lam - ⟪x, e⟫_ℝ := by
      rw [habs]
      exact max_eq_left (by linarith only [hx])
    dsimp only [Ψ]
    rw [hmax]
    have hc : ⟪x, e⟫_ℝ - lam + (lam - ⟪x, e⟫_ℝ) = 0 := by ring
    rw [hc, zero_smul, sub_zero]
  have hΨ_refl : ∀ x, lam + r_pad ≤ ⟪x, e⟫_ℝ → Ψ x = reflectPlane e lam x := fun x hx ↦ by
    have habs : |⟪x, e⟫_ℝ - lam| = ⟪x, e⟫_ℝ - lam :=
      abs_of_nonneg (by linarith only [hx, hr_pad_pos])
    have hmax : max |⟪x, e⟫_ℝ - lam| r_pad = ⟪x, e⟫_ℝ - lam := by
      rw [habs]
      exact max_eq_left (by linarith only [hx])
    dsimp only [Ψ]
    rw [hmax, reflectPlane_apply]
    have hc : -(⟪x, e⟫_ℝ - lam + (⟪x, e⟫_ℝ - lam)) = 2 * (lam - ⟪x, e⟫_ℝ) := by ring
    rw [sub_eq_add_neg, ← neg_smul, hc]
  have hΨ_lip : ∀ x₁ x₂, ‖Ψ x₁ - Ψ x₂‖ ≤ ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    set d_in : ℝ := ⟪x₁, e⟫_ℝ - ⟪x₂, e⟫_ℝ
    set d_m : ℝ := max |⟪x₁, e⟫_ℝ - lam| r_pad - max |⟪x₂, e⟫_ℝ - lam| r_pad
    let v_orth : EuclideanSpace ℝ (Fin d) := (x₁ - x₂) - d_in • e
    have hv_orth_e : ⟪v_orth, e⟫_ℝ = 0 := by
      dsimp only [v_orth, d_in]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one, sub_self]
    have hdiff_orig : x₁ - x₂ = v_orth + d_in • e := by
      dsimp only [v_orth]
      abel
    have hdiff_Ψ : Ψ x₁ - Ψ x₂ = v_orth - d_m • e := by
      have hid : (⟪x₁, e⟫_ℝ - lam + max |⟪x₁, e⟫_ℝ - lam| r_pad) -
          (⟪x₂, e⟫_ℝ - lam + max |⟪x₂, e⟫_ℝ - lam| r_pad) = d_in + d_m := by
        dsimp only [d_in, d_m]
        ring
      dsimp only [Ψ, v_orth]
      have hsub : (x₁ - (⟪x₁, e⟫_ℝ - lam + max |⟪x₁, e⟫_ℝ - lam| r_pad) • e) -
          (x₂ - (⟪x₂, e⟫_ℝ - lam + max |⟪x₂, e⟫_ℝ - lam| r_pad) • e) =
          (x₁ - x₂) - ((⟪x₁, e⟫_ℝ - lam + max |⟪x₁, e⟫_ℝ - lam| r_pad) -
            (⟪x₂, e⟫_ℝ - lam + max |⟪x₂, e⟫_ℝ - lam| r_pad)) • e := by
        rw [sub_smul]
        abel
      rw [hsub, hid, add_smul]
      abel
    have hsq1 : ‖x₁ - x₂‖ ^ 2 = ‖v_orth‖ ^ 2 + d_in ^ 2 := by
      rw [hdiff_orig, norm_add_sq_real, real_inner_smul_right, hv_orth_e, mul_zero, mul_zero,
        add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    have hsq2 : ‖Ψ x₁ - Ψ x₂‖ ^ 2 = ‖v_orth‖ ^ 2 + d_m ^ 2 := by
      rw [hdiff_Ψ, norm_sub_sq_real, real_inner_smul_right, hv_orth_e, mul_zero, mul_zero,
        sub_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    have hdm_le : |d_m| ≤ |d_in| := by
      have hid : (⟪x₁, e⟫_ℝ - lam) - (⟪x₂, e⟫_ℝ - lam) = d_in := by
        dsimp only [d_in]
        ring
      have h := abs_max_abs_sub_le_parallel
        (s₁ := ⟪x₁, e⟫_ℝ - lam) (s₂ := ⟪x₂, e⟫_ℝ - lam) (r_pad := r_pad)
      rwa [hid] at h
    have hdm_sq : d_m ^ 2 ≤ d_in ^ 2 := sq_le_sq.mpr hdm_le
    have hle_sq : ‖Ψ x₁ - Ψ x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by linarith only [hsq1, hsq2, hdm_sq]
    nlinarith only [hle_sq, norm_nonneg (Ψ x₁ - Ψ x₂), norm_nonneg (x₁ - x₂)]
  have hball_cap : ∀ q ∈ Ω, δ_small ≤ infDist q (frontier Ω) →
      ⟪q, e⟫_ℝ ≤ lam - r_pad → ball q (17 * √(d : ℝ) * r_step) ⊆ cap Ω e lam :=
    fun q hqΩ hqd hqin y hy ↦ by
      have h17_lt : 17 * √(d : ℝ) * r_step < r_pad := by
        dsimp only [r_pad]
        have hp : 0 < √(d : ℝ) * r_step := by positivity
        linarith only [hp]
      have h17_le_δ : 17 * √(d : ℝ) * r_step ≤ infDist q (frontier Ω) := by
        linarith only [h17_lt, h2pad_le, hqd, hr_pad_pos]
      have hyΩ : y ∈ Ω := ball_subset_of_le_infDist_frontier hΩ_open hqΩ h17_le_δ hy
      rw [mem_ball, dist_eq_norm] at hy
      have hcs : ⟪y - q, e⟫_ℝ ≤ ‖y - q‖ := by
        have h1 := real_inner_le_norm (y - q) e
        rwa [he, mul_one] at h1
      rw [inner_sub_left] at hcs
      exact mem_cap_iff.mpr ⟨hyΩ, by linarith only [hcs, hy, hqin, h17_lt]⟩
  obtain ⟨k, p, hk_bound, hpC, hp0, hz_last, hp_step⟩ :=
    exists_short_ball_chain hC_open hC_conn hC_bdd hC_diam hD_tot hr_step hy_0 hz
  set N_max : ℕ := 2 * ⌈(2 * D_tot + r_step) / r_step⌉₊ ^ d
  have hind : ∀ (m : ℕ) (hm : m ≤ k),
      let x_m : EuclideanSpace ℝ (Fin d) := Ψ (p ⟨m, Nat.lt_succ_of_le hm⟩)
      x_m ∈ Ω ∧ δ_small ≤ infDist x_m (frontier Ω) ∧ w_e x_m ≤ C_H ^ m * ε_0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hp0_eq : p ⟨0, Nat.lt_succ_of_le hm⟩ = y_0 := hp0
      have hx0_eq : Ψ (p ⟨0, Nat.lt_succ_of_le hm⟩) = y_0 := by
        rw [hp0_eq]
        exact hΨ_fix y_0 hy_0_in
      dsimp only
      rw [hx0_eq, pow_zero, one_mul]
      have hδ_le : δ_small ≤ δ := (min_le_left _ _).trans (by linarith only [hδ])
      exact ⟨hC_sub hy_0, hδ_le.trans (hC_dist y_0 hy_0), hwy_0⟩
    | succ m ih =>
      intro hm_succ
      have hm_le : m ≤ k := Nat.le_of_succ_le hm_succ
      obtain ⟨hxm_Ω, hxm_dist, hxm_w⟩ := ih hm_le
      set q_cur : EuclideanSpace ℝ (Fin d) := p ⟨m, Nat.lt_succ_of_le hm_le⟩
      set q_nxt : EuclideanSpace ℝ (Fin d) := p ⟨m + 1, Nat.lt_succ_of_le hm_succ⟩
      set x_cur : EuclideanSpace ℝ (Fin d) := Ψ q_cur
      set x_nxt : EuclideanSpace ℝ (Fin d) := Ψ q_nxt
      have hball_cur : ball x_cur (17 * √(d : ℝ) * r_step) ⊆ cap Ω e lam :=
        hball_cap x_cur hxm_Ω hxm_dist (hΨ_inner q_cur)
      have hstep_m : dist q_cur q_nxt < r_step := hp_step ⟨m, Nat.lt_of_succ_le hm_succ⟩
      have hdist_nxt : x_nxt ∈ ball x_cur r_step := by
        rw [mem_ball]
        have h1 := hΨ_lip q_nxt q_cur
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q_nxt q_cur] at h1
        exact h1.trans_lt hstep_m
      have hr_le_17 : r_step ≤ 17 * √(d : ℝ) * r_step := by
        have hm1 : 1 * r_step ≤ (17 * √(d : ℝ)) * r_step :=
          mul_le_mul_of_nonneg_right (by linarith only [hsqrt_ge1]) hr_step.le
        linarith only [hm1]
      have hxnxt_cap : x_nxt ∈ cap Ω e lam :=
        hball_cur (ball_subset_ball hr_le_17 hdist_nxt)
      have hxnxt_Ω : x_nxt ∈ Ω := (mem_cap_iff.mp hxnxt_cap).1
      have hw_step : w_e x_nxt ≤ C_H * w_e x_cur :=
        hball hcap_open hLf hr_step hscale hball_cur hw_cd hw_nn hw_pde
          x_cur (mem_ball_self hr_step) x_nxt hdist_nxt
      have hxnxt_w : w_e x_nxt ≤ C_H ^ (m + 1) * ε_0 := by
        have hm1 := mul_le_mul_of_nonneg_left hxm_w hCH_pos.le
        have hid : C_H * (C_H ^ m * ε_0) = C_H ^ (m + 1) * ε_0 := by
          rw [pow_succ']
          ring
        linarith only [hw_step, hm1, hid]
      have hxnxt_dist : δ_small ≤ infDist x_nxt (frontier Ω) := by
        have hq_C : q_nxt ∈ C_core := hpC _
        by_cases hlo_q : ⟪q_nxt, e⟫_ℝ ≤ lam - r_pad
        · have heq_x : x_nxt = q_nxt := hΨ_fix q_nxt hlo_q
          rw [heq_x]
          have hδ_le : δ_small ≤ δ := (min_le_left _ _).trans (by linarith only [hδ])
          exact hδ_le.trans (hC_dist q_nxt hq_C)
        · push Not at hlo_q
          by_cases hhi_q : ⟪q_nxt, e⟫_ℝ < lam + r_pad
          · have hmax_eq : max |⟪q_nxt, e⟫_ℝ - lam| r_pad = r_pad :=
              max_eq_right (abs_le.mpr ⟨by linarith only [hlo_q], by linarith only [hhi_q]⟩)
            have hshift_le : ‖x_nxt - q_nxt‖ ≤ 2 * r_pad := by
              have hd : x_nxt - q_nxt = (-(⟪q_nxt, e⟫_ℝ - lam + r_pad)) • e := by
                dsimp only [x_nxt, Ψ]
                rw [hmax_eq, neg_smul]
                abel
              rw [hd, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_nonneg (by linarith only [hlo_q]), he, mul_one]
              linarith only [hhi_q]
            have h2pad_δ : 2 * r_pad ≤ δ / 2 := h2pad_le.trans (min_le_left _ _)
            have hb_q : ball q_nxt δ ⊆ Ω :=
              ball_subset_of_le_infDist_frontier hΩ_open (hC_sub hq_C) (hC_dist q_nxt hq_C)
            have hb_x : ball x_nxt (δ / 2) ⊆ Ω := fun w_pt hw_pt ↦ by
              apply hb_q
              rw [mem_ball, dist_eq_norm] at hw_pt ⊢
              have hd : w_pt - q_nxt = (w_pt - x_nxt) + (x_nxt - q_nxt) := by abel
              have htri := norm_add_le (w_pt - x_nxt) (x_nxt - q_nxt)
              rw [← hd] at htri
              linarith only [htri, hw_pt, hshift_le, h2pad_δ]
            exact (min_le_left _ _).trans
              (le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (half_pos hδ) hb_x)
          · push Not at hhi_q
            have heq_refl : x_nxt = reflectPlane e lam q_nxt := hΨ_refl q_nxt hhi_q
            have hinv : reflectPlane e lam x_nxt = q_nxt := by
              rw [heq_refl]
              exact reflectPlane_involutive_unit he lam q_nxt
            have hw_eq : w_e x_nxt = u q_nxt - u x_nxt := by
              dsimp only [w_e]
              rw [hinv]
            have hm_le_N : m + 1 ≤ N_max := (Nat.succ_le_succ hm_le).trans hk_bound
            have hw_N : w_e x_nxt ≤ C_H ^ N_max * ε_0 := by
              have hp_le := mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ hCH_gt1.le hm_le_N) hε_0
              linarith only [hxnxt_w, hp_le]
            by_cases huq_ge : c_0 ≤ u q_nxt
            · have hw_le_half : w_e x_nxt ≤ c_0 / 2 :=
                hw_N.trans (hCH_eps.trans (min_le_left _ _))
              have hux_lo : c_0 / 2 ≤ u x_nxt := by linarith only [hw_eq, hw_le_half, huq_ge]
              have hux_hi : u x_nxt ≤ M_c2 * infDist x_nxt (frontier Ω) :=
                hu_lip_inf x_nxt hxnxt_Ω
              have hinf_ge : c_0 / (2 * M_c2) ≤ infDist x_nxt (frontier Ω) := by
                rw [div_le_iff₀ (by positivity)]
                have hid : (2 * M_c2) * infDist x_nxt (frontier Ω) =
                    2 * (M_c2 * infDist x_nxt (frontier Ω)) := by ring
                linarith only [hux_lo, hux_hi, hid]
              exact (min_le_right _ _).trans hinf_ge
            · push Not at huq_ge
              by_contra hlt_δs
              push Not at hlt_δs
              obtain ⟨p_s, hp_s_fr, hdp_s⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x_nxt
              set s_x : ℝ := infDist x_nxt (frontier Ω)
              have hs_pos : 0 < s_x := by
                rw [hdp_s, dist_pos]
                intro heq
                subst heq
                exact hp_s_fr.2 (by rwa [hΩ_open.interior_eq])
              have hs_lt_R16 : s_x < R / 16 := by
                have h1 : δ_small ≤ δ / 2 := min_le_left _ _
                linarith only [hlt_δs, h1, hδ_le_R8]
              have hb_sx : ball x_nxt s_x ⊆ Ω :=
                ball_subset_of_le_infDist_frontier hΩ_open hxnxt_Ω le_rfl
              have hp_vec_s : p_s - x_nxt = s_x • ν p_s :=
                inner_orth_of_ball_subset_of_hasOutwardNormal hs_pos hb_sx
                  (by rw [← dist_eq_norm, dist_comm, hdp_s]) (hν p_s hp_s_fr)
              have hxnxt_ray : x_nxt = p_s - s_x • ν p_s := by
                calc x_nxt = p_s - (p_s - x_nxt) := by abel
                  _ = p_s - s_x • ν p_s := by rw [hp_vec_s]
              have hνps_u : ‖ν p_s‖ = 1 := by
                have hin := (hasOutwardUnitNormalAt_iff.mp (hν p_s hp_s_fr)).1
                have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
                rwa [norm_neg] at hn
              let x_sh : EuclideanSpace ℝ (Fin d) := p_s - (s_x + τ) • ν p_s
              have hτ_le_rg : τ ≤ r_grad / 2 := min_le_left _ _
              have hτ_le_rp : τ ≤ r_pad / 2 := min_le_right _ _
              have hrg_le_δ2 : r_grad ≤ δ / 2 := min_le_left _ _
              have hsτ_le_R : s_x + τ ≤ R := by
                linarith only [hs_lt_R16, hτ_le_rg, hrg_le_δ2, hδ_le_R8, hR]
              have hxsh_Ω : x_sh ∈ Ω := by
                have hpar := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hp_s_fr
                  (hν p_s hp_s_fr)
                apply hpar.2.1
                rw [mem_ball, dist_eq_norm]
                have hd : x_sh - (p_s - R • ν p_s) = (R - (s_x + τ)) • ν p_s := by
                  dsimp only [x_sh]
                  rw [sub_smul]
                  abel
                rw [hd, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsτ_le_R), hνps_u, mul_one]
                linarith only [hs_pos, hτ_pos]
              have hxsh_diff : x_sh - x_nxt = (-τ) • ν p_s := by
                dsimp only [x_sh]
                rw [hxnxt_ray, add_smul, neg_smul]
                abel
              have hxsh_in : ⟪x_sh, e⟫_ℝ < lam := by
                have hcs : ⟪x_sh - x_nxt, e⟫_ℝ ≤ ‖x_sh - x_nxt‖ := by
                  have h1 := real_inner_le_norm (x_sh - x_nxt) e
                  rwa [he, mul_one] at h1
                rw [hxsh_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hτ_pos,
                  hνps_u, mul_one] at hcs
                have hxin := hΨ_inner q_nxt
                change ⟪x_nxt, e⟫_ℝ ≤ lam - r_pad at hxin
                rw [← hxsh_diff, inner_sub_left] at hcs
                linarith only [hcs, hxin, hτ_le_rp, hr_pad_pos]
              have hxsh_cap : x_sh ∈ cap Ω e lam := mem_cap_iff.mpr ⟨hxsh_Ω, hxsh_in⟩
              have hw_sh_nn : 0 ≤ w_e x_sh := hw_nn x_sh hxsh_cap
              have hu_inc : (d₀ / 2) * τ ≤ u x_sh - u x_nxt := by
                have h1 := hray_inc p_s hp_s_fr s_x (s_x + τ) hs_pos.le
                  (by linarith only [hτ_pos]) hsτ_le_R
                have hsub_eq : (s_x + τ) - s_x = τ := by ring
                rwa [hsub_eq, ← hxnxt_ray] at h1
              have hcb_qnxt : closedBall q_nxt r_grad ⊆ closure Ω := by
                have hb_q : ball q_nxt δ ⊆ Ω :=
                  ball_subset_of_le_infDist_frontier hΩ_open (hC_sub hq_C) (hC_dist q_nxt hq_C)
                intro y hy
                apply subset_closure (hb_q ?_)
                rw [mem_closedBall, dist_eq_norm] at hy
                rw [mem_ball, dist_eq_norm]
                linarith only [hy, hrg_le_δ2, hδ]
              have hgrad_q : ‖gradient u q_nxt‖ ≤ 3 * d₀ / 16 := by
                have hg := norm_gradient_le_of_nonneg_ball hr_grad_pos hMc2.le
                  (fun y hy ↦ hu_cd y (hcb_qnxt hy))
                  (fun y hy ↦ hu_nn_cl y (hcb_qnxt hy))
                  (fun y hy ↦ by
                    have hc2 := hu_c2 y (hcb_qnxt hy)
                    have ha0 := abs_nonneg (u y)
                    have hb0 := norm_nonneg (gradient u y)
                    linarith only [hc2, ha0, hb0])
                have h1 : u q_nxt / r_grad ≤ d₀ / 8 := by
                  rw [div_le_iff₀ hr_grad_pos]
                  exact huq_ge.le
                have h2 : (M_c2 / 2) * r_grad ≤ d₀ / 16 := by
                  have hr2 : r_grad ≤ d₀ / (8 * M_c2) := min_le_right _ _
                  have hm := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ M_c2 / 2)
                  have hid : (M_c2 / 2) * (d₀ / (8 * M_c2)) = d₀ / 16 := by
                    field_simp [hMc2.ne']
                    ring
                  linarith only [hm, hid]
                linarith only [hg, h1, h2]
              let z_sh : EuclideanSpace ℝ (Fin d) := reflectPlane e lam x_sh
              have hzsh_norm : ‖z_sh - q_nxt‖ = τ := by
                have heq_q : q_nxt = reflectPlane e lam x_nxt := hinv.symm
                rw [heq_q]
                dsimp only [z_sh]
                rw [← reflectPlaneAffineEquiv_apply he lam x_sh,
                  ← reflectPlaneAffineEquiv_apply he lam x_nxt, ← dist_eq_norm,
                  (reflectPlaneAffineEquiv he lam).dist_map, dist_eq_norm, hxsh_diff,
                  norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hτ_pos, hνps_u, mul_one]
              have hseg_cb : segment ℝ q_nxt z_sh ⊆ closedBall q_nxt r_grad := by
                rintro y ⟨a, b, ha, hb, hab, rfl⟩
                rw [mem_closedBall, dist_eq_norm]
                have hd : (a • q_nxt + b • z_sh) - q_nxt = b • (z_sh - q_nxt) := by
                  have hq1 : (a • q_nxt + b • z_sh) - q_nxt =
                      (a • q_nxt + b • z_sh) - (a + b) • q_nxt := by rw [hab, one_smul]
                  rw [hq1, add_smul, smul_sub]
                  abel
                rw [hd, norm_smul, Real.norm_of_nonneg hb, hzsh_norm]
                have hb_le1 : b ≤ 1 := by linarith only [ha, hab]
                have hm := mul_le_of_le_one_left hτ_pos.le hb_le1
                linarith only [hm, hτ_le_rg, hr_grad_pos]
              have hgrad_seg : ∀ y ∈ segment ℝ q_nxt z_sh,
                  HasFDerivWithinAt u (fderiv ℝ u y) (segment ℝ q_nxt z_sh) y ∧
                    ‖fderiv ℝ u y‖ ≤ d₀ / 4 := by
                intro y hy
                have hy_cl := hcb_qnxt (hseg_cb hy)
                have hy_d := (hu_cd y hy_cl).differentiableAt two_ne_zero
                refine ⟨hy_d.hasFDerivAt.hasFDerivWithinAt, ?_⟩
                have hseg_sub : segment ℝ q_nxt y ⊆ closedBall q_nxt r_grad :=
                  (convex_closedBall q_nxt r_grad).segment_subset
                    (mem_closedBall_self hr_grad_pos.le) (hseg_cb hy)
                have hfd2 : ∀ w ∈ segment ℝ q_nxt y,
                    HasFDerivWithinAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) w)
                      (segment ℝ q_nxt y) w ∧ ‖fderiv ℝ (fderiv ℝ u) w‖ ≤ M_c2 := by
                  intro w hw
                  have hw_cl := hcb_qnxt (hseg_sub hw)
                  have hw_d2 := ((hu_cd w hw_cl).fderiv_right (m := 1) le_rfl).differentiableAt
                    one_ne_zero
                  have hc2 := hu_c2 w hw_cl
                  have ha0 := abs_nonneg (u w)
                  have hb0 := norm_nonneg (gradient u w)
                  exact ⟨hw_d2.hasFDerivAt.hasFDerivWithinAt, by linarith only [hc2, ha0, hb0]⟩
                have hmvt2 := (convex_segment q_nxt y).norm_image_sub_le_of_norm_hasFDerivWithin_le
                  (fun w hw ↦ (hfd2 w hw).1) (fun w hw ↦ (hfd2 w hw).2)
                  (left_mem_segment ℝ q_nxt y) (right_mem_segment ℝ q_nxt y)
                have hyn_le : ‖y - q_nxt‖ ≤ τ := by
                  rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
                  have hd : (a • q_nxt + b • z_sh) - q_nxt = b • (z_sh - q_nxt) := by
                    have hq1 : (a • q_nxt + b • z_sh) - q_nxt =
                        (a • q_nxt + b • z_sh) - (a + b) • q_nxt := by rw [hab, one_smul]
                    rw [hq1, add_smul, smul_sub]
                    abel
                  rw [hd, norm_smul, Real.norm_of_nonneg hb, hzsh_norm]
                  exact mul_le_of_le_one_left hτ_pos.le (by linarith only [ha, hab])
                have hq_d := (hu_cd q_nxt (hcb_qnxt (mem_closedBall_self hr_grad_pos.le)))
                  |>.differentiableAt two_ne_zero
                have hfq_norm : ‖fderiv ℝ u q_nxt‖ = ‖gradient u q_nxt‖ := by
                  rw [(hasGradientAt_iff_hasFDerivAt.mp hq_d.hasGradientAt).fderiv,
                    LinearIsometryEquiv.norm_map]
                have htri_f : ‖fderiv ℝ u y‖ ≤ ‖fderiv ℝ u q_nxt‖ +
                    ‖fderiv ℝ u y - fderiv ℝ u q_nxt‖ := by
                  have hd : fderiv ℝ u y = fderiv ℝ u q_nxt +
                      (fderiv ℝ u y - fderiv ℝ u q_nxt) := by abel
                  conv_lhs => rw [hd]
                  exact norm_add_le _ _
                rw [hfq_norm] at htri_f
                have hMτ : M_c2 * τ ≤ d₀ / 16 := by
                  have hr2 : r_grad ≤ d₀ / (8 * M_c2) := min_le_right _ _
                  rw [le_div_iff₀ (by positivity)] at hr2
                  have hm := mul_le_mul_of_nonneg_left hτ_le_rg hMc2.le
                  have hid : r_grad * (8 * M_c2) = 16 * (M_c2 * (r_grad / 2)) := by ring
                  linarith only [hr2, hm, hid]
                have hm_yn := mul_le_mul_of_nonneg_left hyn_le hMc2.le
                linarith only [htri_f, hgrad_q, hmvt2, hm_yn, hMτ]
              have hmvt_u :=
                (convex_segment q_nxt z_sh).norm_image_sub_le_of_norm_hasFDerivWithin_le
                  (fun y hy ↦ (hgrad_seg y hy).1) (fun y hy ↦ (hgrad_seg y hy).2)
                  (left_mem_segment ℝ q_nxt z_sh) (right_mem_segment ℝ q_nxt z_sh)
              rw [Real.norm_eq_abs, hzsh_norm] at hmvt_u
              have hu_z_inc : u z_sh - u q_nxt ≤ (d₀ / 4) * τ := (abs_le.mp hmvt_u).2
              have hw_eps_τ : w_e x_nxt ≤ (d₀ / 16) * τ :=
                hw_N.trans (hCH_eps.trans (min_le_right _ _))
              have hw_sh_id : w_e x_sh = w_e x_nxt + (u z_sh - u q_nxt) - (u x_sh - u x_nxt) := by
                dsimp only [w_e, z_sh]
                rw [hinv]
                ring
              have hd0_τ : 0 < d₀ * τ := mul_pos hd₀ hτ_pos
              linarith only [hw_sh_nn, hw_sh_id, hw_eps_τ, hu_z_inc, hu_inc, hd0_τ]
      exact ⟨hxnxt_Ω, hxnxt_dist, hxnxt_w⟩
  obtain ⟨hxk_Ω, hxk_dist, hxk_w⟩ := hind k le_rfl
  have hfin_eq : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hfin_eq] at hxk_Ω hxk_dist hxk_w
  set x_last : EuclideanSpace ℝ (Fin d) := Ψ (p (Fin.last k))
  have hball_last : ball x_last (17 * √(d : ℝ) * r_step) ⊆ cap Ω e lam :=
    hball_cap x_last hxk_Ω hxk_dist (hΨ_inner (p (Fin.last k)))
  set z_Ψ : EuclideanSpace ℝ (Fin d) := Ψ z
  have hz_dist_last : z_Ψ ∈ ball x_last r_step := by
    rw [mem_ball]
    have h1 := hΨ_lip z (p (Fin.last k))
    rw [← dist_eq_norm, ← dist_eq_norm] at h1
    rw [mem_ball] at hz_last
    exact h1.trans_lt hz_last
  have hr_le_17 : r_step ≤ 17 * √(d : ℝ) * r_step := by
    have hm1 : 1 * r_step ≤ (17 * √(d : ℝ)) * r_step :=
      mul_le_mul_of_nonneg_right (by linarith only [hsqrt_ge1]) hr_step.le
    linarith only [hm1]
  have hzΨ_cap : z_Ψ ∈ cap Ω e lam :=
    hball_last (ball_subset_ball hr_le_17 hz_dist_last)
  have hzΨ_Ω : z_Ψ ∈ Ω := (mem_cap_iff.mp hzΨ_cap).1
  have hw_zΨ : w_e z_Ψ ≤ C_H * w_e x_last :=
    hball hcap_open hLf hr_step hscale hball_last hw_cd hw_nn hw_pde
      x_last (mem_ball_self hr_step) z_Ψ hz_dist_last
  have hw_zΨ_k : w_e z_Ψ ≤ C_H ^ (k + 1) * ε_0 := by
    have hm1 := mul_le_mul_of_nonneg_left hxk_w hCH_pos.le
    have hid : C_H * (C_H ^ k * ε_0) = C_H ^ (k + 1) * ε_0 := by
      rw [pow_succ']
      ring
    linarith only [hw_zΨ, hm1, hid]
  have hp_le := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCH_gt1.le hk_bound) hε_0
  have hw_zΨ_N : w_e z_Ψ ≤ C_H ^ N_max * ε_0 := by linarith only [hw_zΨ_k, hp_le]
  refine ⟨fun hz_in ↦ ?_, fun hz_out ↦ ?_⟩
  · have heq : z_Ψ = z := hΨ_fix z hz_in
    rw [heq] at hw_zΨ_N
    exact hw_zΨ_N
  · have heq : z_Ψ = reflectPlane e lam z := hΨ_refl z hz_out
    have hinv : reflectPlane e lam (reflectPlane e lam z) = z :=
      reflectPlane_involutive_unit he lam z
    rw [heq] at hzΨ_Ω hw_zΨ_N
    dsimp only [w_e] at hw_zΨ_N
    rw [hinv] at hw_zΨ_N
    exact ⟨hzΨ_Ω, hw_zΨ_N⟩

end TauCeti.PDE

end
