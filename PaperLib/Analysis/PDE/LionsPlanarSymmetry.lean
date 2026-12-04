module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.Analysis.PDE.LionsPlanarSandwich

import PaperLib.Analysis.PDE.LionsPlanarSuperlevels
import PaperLib.Analysis.PDE.PlanarDiskPohozaev
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lions' Planar Semilinear Radial Symmetry and Monotonicity on Disks

Establishes P.-L. Lions' (1981) and J. Serra's (2013, `p = n = 2`) radial symmetry and radial
monotonicity theorem on planar Euclidean disks for nonnegative weak Dirichlet solutions
`u ∈ C¹(B(a, R)) ∩ C(B̄(a, R))` of `-Δu = G(u)` with a Borel measurable, nonnegative, locally
bounded nonlinearity `G : ℝ → ℝ`:

1. Eliminating flat plateaus (`{z ∈ B̄(a, R) | t ≤ u z} = closedBall (c t) (r t)`) via strict
   positivity of the constant boundary gradient norm on every superlevel circle.
2. Continuity of the strictly decreasing superlevel-disk radius `r` on `[0, M)` and concentricity
   `c t = a` of all superlevel disks by 1-Lipschitz radius reparametrization and absolute
   continuity (`radial_symmetry_and_antitone_of_isWeakPoissonDisk`,
   `eq_of_norm_sub_eq_of_isWeakPoissonDisk`, `le_of_norm_sub_le_of_isWeakPoissonDisk`).
3. Concrete unit-disk quadratic torsion profile (`isWeakPoissonDisk_torsion_radial_profile`) and
   shifted-disk center-sharpness witness (`not_radial_about_origin_of_shifted_ball`).

All results are proved under standard Lean axioms.

## Main declarations

* `PlanarPDE.radial_symmetry_and_antitone_of_isWeakPoissonDisk`
* `PlanarPDE.eq_of_norm_sub_eq_of_isWeakPoissonDisk`
* `PlanarPDE.le_of_norm_sub_le_of_isWeakPoissonDisk`
* `PlanarPDE.isWeakPoissonDisk_torsion_radial_profile`
* `PlanarPDE.not_radial_about_origin_of_shifted_ball`
-/

public section

noncomputable section

namespace PlanarPDE

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Plateau Elimination, Radius Continuity, and Concentricity -/

section ConcentricityAndRadialSymmetry

/-- If `Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂` with `0 < r₁ < r₂`, then some point of
`Metric.sphere c₁ r₁` lies in the open ball `Metric.ball c₂ r₂`. -/
private lemma exists_sphere_mem_larger_ball
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (hsub : Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂) :
    ∃ p ∈ Metric.sphere c₁ r₁, p ∈ Metric.ball c₂ r₂ := by
  have hsum := norm_sub_add_le_of_ball_subset_ball hr₁ hsub
  by_cases hc_eq : c₁ = c₂
  · refine ⟨c₁ + r₁ • InnerProductSpace.polarUnitVec 0, ?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁.le, InnerProductSpace.norm_polarUnitVec, mul_one]
    · rw [mem_ball_iff_norm, hc_eq, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁.le, InnerProductSpace.norm_polarUnitVec, mul_one]
      exact hlt
  · have hd_pos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hc_eq)
    let d : ℝ := ‖c₁ - c₂‖
    let e : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (c₁ - c₂)
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    have hce : c₁ - c₂ = d • e := by
      dsimp only [d, e]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    refine ⟨c₁ - r₁ • e, ?_, ?_⟩
    · rw [mem_sphere_iff_norm, show c₁ - r₁ • e - c₁ = -(r₁ • e) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hr₁.le, he_norm, mul_one]
    · rw [mem_ball_iff_norm, show c₁ - r₁ • e - c₂ = (d - r₁) • e by
        calc c₁ - r₁ • e - c₂ = (c₁ - c₂) - r₁ • e := by abel
          _ = d • e - r₁ • e := by rw [hce]
          _ = (d - r₁) • e := (sub_smul d r₁ e).symm,
        norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hr₁, hsum, hd_pos]

/-- Left-limit closed disk characterization: for `t ∈ (0, M)`, extracting a convergent subsequence
of superlevel disks approaching `t` from below identifies `{z ∈ B̄(a, R) | t ≤ u z}` as a positive-
radius closed ball `Metric.closedBall c_m r_m`. -/
private lemma exists_left_limit_closedBall_of_superlevel_disks
    {a : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_zero : ∀ x ∈ Metric.sphere a R, u x = 0)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ}
    (hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
        Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere (c t) (r t), u x = t)
    (_hcr0 : c 0 = a ∧ r 0 = R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) M) :
    ∃ c_m r_m, 0 < r_m ∧ {z ∈ Metric.closedBall a R | t ≤ u z} = Metric.closedBall c_m r_m ∧
      ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ico (0 : ℝ) M) ∧ (∀ n, s n < t) ∧
        Tendsto (fun n ↦ r (s n)) atTop (𝓝 r_m) := by
  have hcr_lip : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ico (0 : ℝ) M → t₂ ∈ Ico (0 : ℝ) M → t₁ ≤ t₂ →
      ‖c t₂ - c t₁‖ + r t₂ ≤ r t₁ := fun {t₁ t₂} ht₁ ht₂ h12 ↦ by
    have hsub : Metric.ball (c t₂) (r t₂) ⊆ Metric.ball (c t₁) (r t₁) := by
      rw [← (hcr_spec ht₁).2.1, ← (hcr_spec ht₂).2.1]
      exact fun x hx ↦ ⟨hx.1, lt_of_le_of_lt h12 hx.2⟩
    exact norm_sub_add_le_of_ball_subset_ball (hcr_spec ht₂).1 hsub
  let tn : ℕ → ℝ := fun n ↦ t * (1 - ((n : ℝ) + 2)⁻¹)
  have htn_mem : ∀ n, tn n ∈ Ico (0 : ℝ) M := fun n ↦
    ⟨mul_nonneg ht.1.le (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))),
      (mul_lt_of_lt_one_right ht.1 (sub_lt_self 1 (by positivity))).trans ht.2⟩
  have htn_lt : ∀ n, tn n < t := fun n ↦
    mul_lt_of_lt_one_right ht.1 (sub_lt_self 1 (by positivity))
  have htn_mono : ∀ {m k : ℕ}, m ≤ k → tn m ≤ tn k := fun {m k} hmk ↦ by
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) ht.1.le
    exact inv_anti₀ (by positivity) (by gcongr)
  have htn_lim : Tendsto tn atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    simpa [tn] using h1.const_mul t
  have hr_anti : Antitone (fun n ↦ r (tn n)) := fun m k hmk ↦ by
    have hlip := hcr_lip (htn_mem m) (htn_mem k) (htn_mono hmk)
    linarith [norm_nonneg (c (tn k) - c (tn m))]
  have hr_bdd : BddBelow (range (fun n ↦ r (tn n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (hcr_spec (htn_mem n)).1.le⟩
  let r_m : ℝ := ⨅ n, r (tn n)
  have hr_tn_lim : Tendsto (fun n ↦ r (tn n)) atTop (𝓝 r_m) :=
    tendsto_atTop_ciInf hr_anti hr_bdd
  obtain ⟨c_m, _, φ, hφ_mono, hc_lim0⟩ :=
    (isCompact_closedBall a R).tendsto_subseq (x := fun n ↦ c (tn n)) fun n ↦
      ball_subset_closedBall
        ((hcr_spec (htn_mem n)).2.2.1 (mem_ball_self (hcr_spec (htn_mem n)).1))
  let s : ℕ → ℝ := fun n ↦ tn (φ n)
  have hs_mem : ∀ n, s n ∈ Ico (0 : ℝ) M := fun n ↦ htn_mem (φ n)
  have hs_lt : ∀ n, s n < t := fun n ↦ htn_lt (φ n)
  have hs_lim : Tendsto s atTop (𝓝 t) := htn_lim.comp hφ_mono.tendsto_atTop
  have hc_lim : Tendsto (fun n ↦ c (s n)) atTop (𝓝 c_m) := hc_lim0
  have hr_lim : Tendsto (fun n ↦ r (s n)) atTop (𝓝 r_m) :=
    hr_tn_lim.comp hφ_mono.tendsto_atTop
  have hcl_anti : ∀ n, Metric.closedBall (c (s (n + 1))) (r (s (n + 1))) ⊆
      Metric.closedBall (c (s n)) (r (s n)) := fun n x hx ↦ by
    have hle_t : s n ≤ s (n + 1) := htn_mono (hφ_mono (Nat.lt_succ_self n)).le
    have hlip := hcr_lip (hs_mem n) (hs_mem (n + 1)) hle_t
    rw [mem_closedBall_iff_norm] at hx ⊢
    calc ‖x - c (s n)‖ = ‖(x - c (s (n + 1))) + (c (s (n + 1)) - c (s n))‖ := by abel_nf
      _ ≤ ‖x - c (s (n + 1))‖ + ‖c (s (n + 1)) - c (s n)‖ := norm_add_le _ _
      _ ≤ r (s (n + 1)) + ‖c (s (n + 1)) - c (s n)‖ := add_le_add_left hx _
      _ ≤ r (s n) := by linarith
  have hinter := iInter_closedBall_eq_closedBall_of_tendsto
    (c := fun n ↦ c (s n)) (r := fun n ↦ r (s n)) (c₀ := c_m) (r₀ := r_m)
    hcl_anti hc_lim hr_lim fun n ↦ (hcr_spec (hs_mem n)).1
  have hK_eq : {z ∈ Metric.closedBall a R | t ≤ u z} = Metric.closedBall c_m r_m := by
    rw [← hinter]
    ext z; simp only [mem_ofPred_eq, mem_iInter]; constructor
    · intro ⟨hz_cl, hzt⟩ n
      have hzB : z ∈ Metric.ball a R := by
        by_contra hnb
        have hxs : z ∈ Metric.sphere a R := mem_sphere_iff_norm.2
          (le_antisymm (mem_closedBall_iff_norm.1 hz_cl) (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
        rw [hu_zero z hxs] at hzt; linarith [ht.1]
      have hz_mem : z ∈ Metric.ball (c (s n)) (r (s n)) := by
        rw [← (hcr_spec (hs_mem n)).2.1]
        exact ⟨hzB, (hs_lt n).trans_le hzt⟩
      exact ball_subset_closedBall hz_mem
    · intro hz
      have hz_cl : z ∈ Metric.closedBall a R :=
        closure_minimal ((hcr_spec (hs_mem 0)).2.2.1.trans ball_subset_closedBall)
          isClosed_closedBall
          (by rw [closure_ball (c (s 0)) (hcr_spec (hs_mem 0)).1.ne']; exact hz 0)
      refine ⟨hz_cl, le_of_tendsto hs_lim (Filter.Eventually.of_forall fun n ↦ ?_)⟩
      rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 (hz n)) with hEq | hlt
      · exact ((hcr_spec (hs_mem n)).2.2.2 z (mem_sphere_iff_norm.2 hEq)).ge
      · have hz_gt : z ∈ {x ∈ Metric.ball a R | s n < u x} := by
          rw [(hcr_spec (hs_mem n)).2.1]; exact mem_ball_iff_norm.2 hlt
        exact hz_gt.2.le
  have hrm_pos : 0 < r_m :=
    (hcr_spec ⟨ht.1.le, ht.2⟩).1.trans_le <|
      ge_of_tendsto hr_lim (Filter.Eventually.of_forall fun n ↦ by
        have := hcr_lip (hs_mem n) ⟨ht.1.le, ht.2⟩ (hs_lt n).le
        linarith [norm_nonneg (c t - c (s n))])
  exact ⟨c_m, r_m, hrm_pos, hK_eq, s, hs_mem, hs_lt, hr_lim⟩

/-- No-plateau lemma: if every superlevel set `{x ∈ B(a, R) | t < u x}` (`t ∈ [0, M)`) is a disk
`B(c t, r t)` on whose sphere `u = t` and `∇uExt = (-γ) • (r t)⁻¹ • (y - c t)` with `γ > 0`,
then `{z ∈ B̄(a, R) | t ≤ u z} = closedBall (c t) (r t)` for every `t ∈ [0, M)`. -/
private lemma superlevel_closed_eq_closedBall_of_disks
    {a : EuclideanSpace ℝ (Fin 2)} {R M : ℝ}
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt)
    (hu_nn_cl : ∀ x ∈ Metric.closedBall a R, 0 ≤ u x)
    (hu_zero : ∀ x ∈ Metric.sphere a R, u x = 0)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ}
    (hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
        Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere (c t) (r t), u x = t)
    (hcr0 : c 0 = a ∧ r 0 = R)
    (hgrad_pos : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      ∃ γ : ℝ, 0 < γ ∧ ∀ y ∈ Metric.sphere (c t) (r t),
        gradient uExt y = (-γ) • ((r t)⁻¹ • (y - c t)))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) M) :
    {z ∈ Metric.closedBall a R | t ≤ u z} = Metric.closedBall (c t) (r t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hcr0.1, hcr0.2]; ext z; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    exact hu_nn_cl z
  · have hcl_sub : Metric.closedBall (c t) (r t) ⊆ {z ∈ Metric.closedBall a R | t ≤ u z} := by
      intro z hz
      have hz_cl : z ∈ Metric.closedBall a R :=
        closure_minimal ((hcr_spec ht).2.2.1.trans ball_subset_closedBall) isClosed_closedBall
          (by rw [closure_ball (c t) (hcr_spec ht).1.ne']; exact hz)
      rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hz) with hEq | hlt
      · exact ⟨hz_cl, ((hcr_spec ht).2.2.2 z (mem_sphere_iff_norm.2 hEq)).ge⟩
      · have hz_gt : z ∈ {x ∈ Metric.ball a R | t < u x} := by
          rw [(hcr_spec ht).2.1]; exact mem_ball_iff_norm.2 hlt
        exact ⟨hz_cl, hz_gt.2.le⟩
    obtain ⟨c_m, r_m, hrm_pos, hK_eq, -⟩ :=
      exists_left_limit_closedBall_of_superlevel_disks hu_zero hcr_spec hcr0 ⟨ht_pos, ht.2⟩
    have hball_t_m : Metric.ball (c t) (r t) ⊆ Metric.ball c_m r_m := by
      have hcl_t_m : Metric.closedBall (c t) (r t) ⊆ Metric.closedBall c_m r_m := by
        rw [← hK_eq]; exact hcl_sub
      rw [← interior_closedBall (c t) (hcr_spec ht).1.ne', ← interior_closedBall c_m hrm_pos.ne']
      exact interior_mono hcl_t_m
    have hsum_tm := norm_sub_add_le_of_ball_subset_ball (hcr_spec ht).1 hball_t_m
    have hrm_eq : r t = r_m := by
      refine le_antisymm (by linarith [norm_nonneg (c t - c_m)]) (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨γ, hγ_pos, hγ_grad⟩ := hgrad_pos ht
      obtain ⟨p, hp_sph, hp_ball⟩ :=
        exists_sphere_mem_larger_ball (hcr_spec ht).1 hlt hball_t_m
      let ν : EuclideanSpace ℝ (Fin 2) := (r t)⁻¹ • (p - c t)
      have hν_norm : ‖ν‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hcr_spec ht).1.le),
          mem_sphere_iff_norm.1 hp_sph, inv_mul_cancel₀ (hcr_spec ht).1.ne']
      let pk : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ p + ((k : ℝ) + 1)⁻¹ • ν
      have hpk_lim : Tendsto pk atTop (𝓝 p) := by
        simpa [pk] using ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))).smul_const ν).const_add p
      let U_plat : Set (EuclideanSpace ℝ (Fin 2)) :=
        Metric.ball c_m r_m \ Metric.closedBall (c t) (r t)
      have hU_plat_open : IsOpen U_plat := isOpen_ball.sdiff isClosed_closedBall
      have hU_plat_eq : ∀ z ∈ U_plat, uExt z = t := fun z hz ↦ by
        have hzK : z ∈ {w ∈ Metric.closedBall a R | t ≤ u w} := by
          rw [hK_eq]; exact ball_subset_closedBall hz.1
        have hle : u z ≤ t := by
          by_contra hgt; push Not at hgt
          by_cases hzB : z ∈ Metric.ball a R
          · have : z ∈ Metric.ball (c t) (r t) := by
              rw [← (hcr_spec ht).2.1]; exact ⟨hzB, hgt⟩
            exact hz.2 (ball_subset_closedBall this)
          · have hzs : z ∈ Metric.sphere a R := mem_sphere_iff_norm.2
              (le_antisymm (mem_closedBall_iff_norm.1 hzK.1)
                (not_lt.1 (mem_ball_iff_norm.not.1 hzB)))
            rw [hu_zero z hzs] at hgt; linarith
        rw [huExt_eq z hzK.1]; exact le_antisymm hle hzK.2
      have hpk_mem : ∀ᶠ k in atTop, pk k ∈ U_plat := by
        filter_upwards [hpk_lim.eventually (isOpen_ball.mem_nhds hp_ball)] with k hk
        refine ⟨hk, fun hcl ↦ ?_⟩
        have hp_diff : p - c t = r t • ν := by
          dsimp only [ν]; rw [smul_smul, mul_inv_cancel₀ (hcr_spec ht).1.ne', one_smul]
        have hnorm : ‖pk k - c t‖ = r t + ((k : ℝ) + 1)⁻¹ := by
          have hdiff : pk k - c t = (r t + ((k : ℝ) + 1)⁻¹) • ν := by
            calc pk k - c t = (p - c t) + ((k : ℝ) + 1)⁻¹ • ν := by simp [pk]; abel
              _ = r t • ν + ((k : ℝ) + 1)⁻¹ • ν := by rw [hp_diff]
              _ = (r t + ((k : ℝ) + 1)⁻¹) • ν := (add_smul _ _ _).symm
          rw [hdiff, norm_smul, Real.norm_of_nonneg (add_nonneg (hcr_spec ht).1.le (by positivity)),
            hν_norm, mul_one]
        linarith [mem_closedBall_iff_norm.1 hcl, hnorm,
          show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      have hgrad_pk : ∀ᶠ k in atTop, gradient uExt (pk k) = 0 :=
        hpk_mem.mono fun k hk ↦ by
          have hev : uExt =ᶠ[𝓝 (pk k)] fun _ ↦ t :=
            eventuallyEq_of_mem (hU_plat_open.mem_nhds hk) hU_plat_eq
          rw [hev.gradient_eq]; simp [gradient]
      have hgrad_p0 : gradient uExt p = 0 :=
        tendsto_nhds_unique
          (((huExt_c1.continuous_gradient one_ne_zero).tendsto p).comp hpk_lim)
          (tendsto_const_nhds.congr' (hgrad_pk.mono fun k hk ↦ hk.symm))
      have hnorm_p : ‖gradient uExt p‖ = γ := by
        rw [hγ_grad p hp_sph, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hγ_pos,
          hν_norm, mul_one]
      rw [hgrad_p0, norm_zero] at hnorm_p; linarith
    have hcm_eq : c t = c_m := by
      have hnorm0 : ‖c t - c_m‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    rw [hK_eq, hcm_eq, hrm_eq]

/-- Right-continuity of the superlevel disk radius `r` at every `t ∈ [0, M)`. -/
private lemma tendsto_nhdsGT_radius_of_superlevel_disks
    {a : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ}
    (hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
        Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere (c t) (r t), u x = t)
    (hr_strictAnti : StrictAntiOn r (Ico (0 : ℝ) M))
    (hcr0 : c 0 = a ∧ r 0 = R) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) M) :
    Tendsto r (𝓝[>] t) (𝓝 (r t)) := by
  have hM_pos : 0 < M := ht.1.trans_lt ht.2
  have hr_le_R : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) M → r s ≤ R := fun {s} hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hcr0.2.le
    · exact (hr_strictAnti ⟨le_rfl, hM_pos⟩ hs hs_pos).le.trans hcr0.2.le
  let sn : ℕ → ℝ := fun n ↦ t + (M - t) / ((n : ℝ) + 2)
  have hsn_mem : ∀ n, sn n ∈ Ico (0 : ℝ) M := fun n ↦ by
    have hpos : 0 < (M - t) / ((n : ℝ) + 2) := div_pos (sub_pos.2 ht.2) (by positivity)
    have hlt : (M - t) / ((n : ℝ) + 2) < M - t := div_lt_self (sub_pos.2 ht.2) (by linarith)
    exact ⟨by linarith [ht.1], by linarith⟩
  have hsn_gt : ∀ n, t < sn n := fun n ↦
    lt_add_of_pos_right t (div_pos (sub_pos.2 ht.2) (by positivity))
  have hsn_anti : ∀ {m k : ℕ}, m ≤ k → sn k ≤ sn m := fun {m k} hmk ↦
    add_le_add_right (div_le_div_of_nonneg_left (sub_pos.2 ht.2).le (by positivity) (by gcongr)) t
  have hsn_lim : Tendsto sn atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ (M - t) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (M - t)
    simpa [sn, div_eq_mul_inv] using h1.const_add t
  have hcomp : IsCompact (Metric.closedBall a R ×ˢ Icc (0 : ℝ) R) :=
    (isCompact_closedBall a R).prod isCompact_Icc
  obtain ⟨⟨c_p, r_p⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun n ↦ (c (sn n), r (sn n))) fun n ↦
      ⟨ball_subset_closedBall
          ((hcr_spec (hsn_mem n)).2.2.1 (mem_ball_self (hcr_spec (hsn_mem n)).1)),
        (hcr_spec (hsn_mem n)).1.le, hr_le_R (hsn_mem n)⟩
  let s : ℕ → ℝ := fun n ↦ sn (φ n)
  have hs_mem : ∀ n, s n ∈ Ico (0 : ℝ) M := fun n ↦ hsn_mem (φ n)
  have hs_gt : ∀ n, t < s n := fun n ↦ hsn_gt (φ n)
  have hc_lim : Tendsto (fun n ↦ c (s n)) atTop (𝓝 c_p) :=
    (continuous_fst.tendsto (c_p, r_p)).comp hφ_lim
  have hr_lim : Tendsto (fun n ↦ r (s n)) atTop (𝓝 r_p) :=
    (continuous_snd.tendsto (c_p, r_p)).comp hφ_lim
  have hball_mono : ∀ n, Metric.ball (c (s n)) (r (s n)) ⊆
      Metric.ball (c (s (n + 1))) (r (s (n + 1))) := fun n x hx ↦ by
    rw [← (hcr_spec (hs_mem n)).2.1] at hx
    rw [← (hcr_spec (hs_mem (n + 1))).2.1]
    exact ⟨hx.1, (hsn_anti (hφ_mono (Nat.lt_succ_self n)).le).trans_lt hx.2⟩
  have hunion := iUnion_ball_eq_ball_of_tendsto hball_mono hc_lim hr_lim
    fun n ↦ (hcr_spec (hs_mem n)).1
  have hball_eq : Metric.ball (c t) (r t) = Metric.ball c_p r_p := by
    rw [← hunion, ← (hcr_spec ht).2.1]
    ext x; simp only [mem_iUnion, ← (hcr_spec (hs_mem _)).2.1, mem_ofPred_eq]; constructor
    · intro ⟨hxB, hxu⟩
      obtain ⟨n, hn⟩ := ((hsn_lim.comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds hxu)).exists
      exact ⟨n, hxB, hn⟩
    · rintro ⟨n, hxB, hxu⟩; exact ⟨hxB, (hs_gt n).trans hxu⟩
  have hr_p_pos : 0 < r_p := (hcr_spec (hs_mem 0)).1.trans_le <|
    ge_of_tendsto hr_lim (Filter.Eventually.of_forall fun n ↦
      hr_strictAnti.antitoneOn (hs_mem n) (hs_mem 0)
        (hsn_anti (hφ_mono.monotone (Nat.zero_le n))))
  have hr_p_eq : r_p = r t :=
    (eq_center_radius_of_ball_eq_ball (hcr_spec ht).1 hr_p_pos hball_eq).2.symm
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (hr_p_eq ▸ hr_lim) ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (hs_gt n)] with y ⟨hy1, hy2⟩
  have hy_mem : y ∈ Ico (0 : ℝ) M := ⟨ht.1.trans hy1.le, hy2.trans (hs_mem n).2⟩
  have h1 : r (s n) < r y := hr_strictAnti hy_mem (hs_mem n) hy2
  have h2 : r y < r t := hr_strictAnti ht hy_mem hy1
  rw [Real.dist_eq] at hn ⊢; rw [abs_of_neg (by linarith)] at hn ⊢; linarith

/-- Left-continuity of the superlevel disk radius `r` on `[0, M)`. -/
private lemma tendsto_nhdsLT_radius_of_superlevel_disks
    {a : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_zero : ∀ x ∈ Metric.sphere a R, u x = 0)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ}
    (hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
        Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere (c t) (r t), u x = t)
    (hclosed_eq : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      {z ∈ Metric.closedBall a R | t ≤ u z} = Metric.closedBall (c t) (r t))
    (hr_strictAnti : StrictAntiOn r (Ico (0 : ℝ) M))
    (hcr0 : c 0 = a ∧ r 0 = R) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) M) :
    Tendsto r (𝓝[<] t ⊓ 𝓟 (Ico (0 : ℝ) M)) (𝓝 (r t)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hbot : 𝓝[<] (0 : ℝ) ⊓ 𝓟 (Ico (0 : ℝ) M) = ⊥ := by
      rw [Filter.inf_principal_eq_bot]
      exact Filter.mem_of_superset self_mem_nhdsWithin fun s (hs : s < 0) hm ↦ hs.not_ge hm.1
    rw [hbot]; exact tendsto_bot
  · obtain ⟨c_m, r_m, hr_m_pos, hK_eq, s, hs_mem, hs_lt, hr_lim⟩ :=
      exists_left_limit_closedBall_of_superlevel_disks hu_zero hcr_spec hcr0 ⟨ht_pos, ht.2⟩
    have hcl_eq : Metric.closedBall (c t) (r t) = Metric.closedBall c_m r_m :=
      (hclosed_eq ht).symm.trans hK_eq
    have hr_m_eq : r_m = r t :=
      (eq_center_radius_of_closedBall_eq_closedBall (hcr_spec ht).1 hr_m_pos hcl_eq).2.symm
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (hr_m_eq ▸ hr_lim) ε hε).exists
    have hmem_inf : Ioo (s n) t ∈ 𝓝[<] t ⊓ 𝓟 (Ico (0 : ℝ) M) :=
      Filter.mem_inf_of_left (Ioo_mem_nhdsLT (hs_lt n))
    filter_upwards [hmem_inf] with y ⟨hy1, hy2⟩
    have hy_mem : y ∈ Ico (0 : ℝ) M := ⟨(hs_mem n).1.trans hy1.le, hy2.trans ht.2⟩
    have h1 : r t < r y := hr_strictAnti hy_mem ht hy2
    have h2 : r y < r (s n) := hr_strictAnti (hs_mem n) hy_mem hy1
    rw [Real.dist_eq] at hn ⊢; rw [abs_of_pos (by linarith)] at hn ⊢; linarith

/-- Continuity of the superlevel disk radius `r` on `[0, M)` given strict monotonicity and
closed-superlevel identification `{t ≤ u} = closedBall (c t) (r t)`. -/
private lemma continuousOn_radius_of_superlevel_disks
    {a : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_zero : ∀ x ∈ Metric.sphere a R, u x = 0)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ}
    (hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
        Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere (c t) (r t), u x = t)
    (hclosed_eq : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      {z ∈ Metric.closedBall a R | t ≤ u z} = Metric.closedBall (c t) (r t))
    (hr_strictAnti : StrictAntiOn r (Ico (0 : ℝ) M))
    (hcr0 : c 0 = a ∧ r 0 = R) :
    ContinuousOn r (Ico (0 : ℝ) M) := fun t ht ↦ by
  have hr_right := tendsto_nhdsGT_radius_of_superlevel_disks hcr_spec hr_strictAnti hcr0 ht
  have hr_left :=
    tendsto_nhdsLT_radius_of_superlevel_disks hu_zero hcr_spec hclosed_eq hr_strictAnti hcr0 ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have hR_ev := Metric.tendsto_nhds.1 hr_right ε hε
  have hL_ev := Metric.tendsto_nhds.1 hr_left ε hε
  rw [Filter.eventually_inf_principal] at hL_ev
  rw [eventually_nhdsWithin_iff] at hR_ev hL_ev ⊢
  filter_upwards [hR_ev, hL_ev] with s hsR hsL hs_mem
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact hsL hlt hs_mem
  · simp [hε]
  · exact hsR hgt

/-- Pointwise vanishing of `deriv C_rad` at any differentiability radius `s ∈ (ρ, R)`: comparing
the radial derivatives of `uExt (C_rad s' ± s' • e)` along antipodal points of the level circle
forces `⟪e, deriv C_rad s⟫ = 0` for both basis vectors `e`. -/
private lemma deriv_center_eq_zero_of_superlevel_disks
    {a : EuclideanSpace ℝ (Fin 2)} {R M r_min ρ s : ℝ}
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {r τ : ℝ → ℝ}
    (hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
        Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere (c t) (r t), u x = t)
    (hgrad_pos : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      ∃ γ : ℝ, 0 < γ ∧ ∀ y ∈ Metric.sphere (c t) (r t),
        gradient uExt y = (-γ) • ((r t)⁻¹ • (y - c t)))
    (hτ_spec : ∀ {q : ℝ}, q ∈ Ioc r_min R → τ q ∈ Ico (0 : ℝ) M ∧ r (τ q) = q)
    (hρ_gt : r_min < ρ) (hs_oo : s ∈ Ioo ρ R)
    (hds : DifferentiableAt ℝ (fun q ↦ c (τ q)) s) :
    deriv (fun q ↦ c (τ q)) s = 0 := by
  let C_rad : ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ c (τ q)
  have hd_s : HasDerivAt C_rad (deriv C_rad s) s := hds.hasDerivAt
  obtain ⟨ht_mem, hrt_eq⟩ := hτ_spec ⟨hρ_gt.trans hs_oo.1, hs_oo.2.le⟩
  obtain ⟨γ, hγ_pos, hγ_grad⟩ := hgrad_pos ht_mem
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hinner0 : ∀ i : Fin 2, ⟪b i, deriv C_rad s⟫_ℝ = 0 := fun i ↦ by
    let e : EuclideanSpace ℝ (Fin 2) := b i
    have he_norm : ‖e‖ = 1 := b.orthonormal.1 i
    have hcurve : ∀ σ : ℝ, |σ| = 1 →
        HasDerivAt (fun s' ↦ uExt (C_rad s' + (σ * s') • e))
          (-γ * (σ * ⟪e, deriv C_rad s⟫_ℝ + 1)) s := fun σ hσ ↦ by
      have hs_pos : 0 < s := by
        have := (hcr_spec ht_mem).1; rwa [hrt_eq] at this
      have hpt_sph : C_rad s + (σ * s) • e ∈ Metric.sphere (c (τ s)) (r (τ s)) := by
        rw [mem_sphere_iff_norm, hrt_eq, show C_rad s + (σ * s) • e - c (τ s) =
          (σ * s) • e by simp [C_rad], norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul,
          abs_of_pos hs_pos, he_norm, mul_one]
      have hgrad_pt : gradient uExt (C_rad s + (σ * s) • e) = (-γ * σ) • e := by
        have hg := hγ_grad _ hpt_sph
        rw [hrt_eq, show C_rad s + (σ * s) • e - c (τ s) = (σ * s) • e by simp [C_rad],
          smul_smul, smul_smul] at hg
        have hcoeff : (-γ) * s⁻¹ * (σ * s) = -γ * σ := by field_simp [hs_pos.ne']
        rw [hcoeff] at hg; exact hg
      have hu_d : HasFDerivAt uExt (innerSL ℝ ((-γ * σ) • e))
          (C_rad s + (σ * s) • e) := by
        rw [← hgrad_pt]
        exact (huExt_c1.differentiable one_ne_zero _).hasFDerivAt.congr_fderiv (by
          ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])
      have harg_d : HasDerivAt (fun s' ↦ C_rad s' + (σ * s') • e)
          (deriv C_rad s + σ • e) s :=
        hd_s.add (((hasDerivAt_id s).const_mul σ).smul_const e |>.congr_deriv (by simp))
      refine (hu_d.comp_hasDerivAt s harg_d).congr_deriv ?_
      rw [innerSL_apply_apply, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
      have hσ2 : σ * σ = 1 := by
        have := congrArg (· ^ 2) hσ; rw [sq_abs, one_pow] at this; linarith
      linear_combination -γ * hσ2
    have hsub_d := (hcurve 1 (by norm_num)).sub (hcurve (-1) (by norm_num))
    have hev0 : (fun s' ↦ uExt (C_rad s' + (1 * s') • e) -
        uExt (C_rad s' + ((-1) * s') • e)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs_oo] with s' hs'
      obtain ⟨ht'_mem, hrt'_eq⟩ := hτ_spec ⟨hρ_gt.trans hs'.1, hs'.2.le⟩
      have hs'_pos : 0 < s' := by
        have := (hcr_spec ht'_mem).1; rwa [hrt'_eq] at this
      have hcl_sub : Metric.closedBall (c (τ s')) (r (τ s')) ⊆ Metric.closedBall a R :=
        closure_ball (c (τ s')) (hcr_spec ht'_mem).1.ne' ▸
          closure_minimal ((hcr_spec ht'_mem).2.2.1.trans ball_subset_closedBall)
            isClosed_closedBall
      have hp1 : C_rad s' + (1 * s') • e ∈ Metric.sphere (c (τ s')) (r (τ s')) := by
        rw [mem_sphere_iff_norm, hrt'_eq, show C_rad s' + (1 * s') • e - c (τ s') =
          s' • e by simp [C_rad], norm_smul, Real.norm_of_nonneg hs'_pos.le, he_norm, mul_one]
      have hp2 : C_rad s' + ((-1) * s') • e ∈ Metric.sphere (c (τ s')) (r (τ s')) := by
        rw [mem_sphere_iff_norm, hrt'_eq, show C_rad s' + ((-1) * s') • e - c (τ s') =
          -(s' • e) by simp [C_rad], norm_neg, norm_smul, Real.norm_of_nonneg hs'_pos.le,
          he_norm, mul_one]
      rw [huExt_eq _ (hcl_sub (sphere_subset_closedBall hp1)),
        huExt_eq _ (hcl_sub (sphere_subset_closedBall hp2)),
        (hcr_spec ht'_mem).2.2.2 _ hp1, (hcr_spec ht'_mem).2.2.2 _ hp2, sub_self]
    have hzero_d : HasDerivAt (fun s' ↦ uExt (C_rad s' + (1 * s') • e) -
        uExt (C_rad s' + ((-1) * s') • e)) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev0
    have heq := hsub_d.unique hzero_d
    nlinarith [hγ_pos]
  have hv : deriv C_rad s = ⟪b 0, deriv C_rad s⟫_ℝ • b 0 + ⟪b 1, deriv C_rad s⟫_ℝ • b 1 := by
    simpa [Fin.sum_univ_two] using (b.sum_repr' (deriv C_rad s)).symm
  rw [hv, hinner0 0, hinner0 1, zero_smul, zero_smul, add_zero]

/-- Concentricity lemma: if all superlevel sets `{x ∈ B(a, R) | t < u x}` (`t ∈ [0, M)`) are disks
`B(c t, r t)` with strictly decreasing continuous radius `r`, `c 0 = a`, `r 0 = R`, and strictly
positive constant boundary gradient norm on every `sphere (c t) (r t)`, then `c t = a` for all
`t ∈ [0, M)`. -/
private lemma center_eq_const_of_superlevel_disks
    {a : EuclideanSpace ℝ (Fin 2)} {R M : ℝ}
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ}
    (hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
        Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere (c t) (r t), u x = t)
    (hcr0 : c 0 = a ∧ r 0 = R)
    (hr_strictAnti : StrictAntiOn r (Ico (0 : ℝ) M))
    (hr_cont : ContinuousOn r (Ico (0 : ℝ) M))
    (hgrad_pos : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
      ∃ γ : ℝ, 0 < γ ∧ ∀ y ∈ Metric.sphere (c t) (r t),
        gradient uExt y = (-γ) • ((r t)⁻¹ • (y - c t)))
    (hM_pos : 0 < M) :
    ∀ t ∈ Ico (0 : ℝ) M, c t = a := by
  have hcr_lip : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ico (0 : ℝ) M → t₂ ∈ Ico (0 : ℝ) M → t₁ ≤ t₂ →
      ‖c t₂ - c t₁‖ + r t₂ ≤ r t₁ := fun {t₁ t₂} ht₁ ht₂ h12 ↦ by
    have hsub : Metric.ball (c t₂) (r t₂) ⊆ Metric.ball (c t₁) (r t₁) := by
      rw [← (hcr_spec ht₁).2.1, ← (hcr_spec ht₂).2.1]
      exact fun x hx ↦ ⟨hx.1, lt_of_le_of_lt h12 hx.2⟩
    exact norm_sub_add_le_of_ball_subset_ball (hcr_spec ht₂).1 hsub
  let r_min : ℝ := sInf (r '' Ico (0 : ℝ) M)
  have hr_img_bdd : BddBelow (r '' Ico (0 : ℝ) M) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩; exact (hcr_spec ht).1.le⟩
  have hr_img_ne : (r '' Ico (0 : ℝ) M).Nonempty := ⟨r 0, 0, ⟨le_rfl, hM_pos⟩, rfl⟩
  have hr_min_lt : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M → r_min < r t := fun {t} ht ↦ by
    have ht' : (t + M) / 2 ∈ Ico (0 : ℝ) M := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    exact (csInf_le hr_img_bdd ⟨(t + M) / 2, ht', rfl⟩).trans_lt
      (hr_strictAnti ht ht' (by linarith [ht.2]))
  have hex_τ : ∀ ρ ∈ Ioc r_min R, ∃ t ∈ Ico (0 : ℝ) M, r t = ρ := fun ρ hρ ↦ by
    obtain ⟨_, ⟨t₂, ht₂, rfl⟩, ht₂_lt⟩ := exists_lt_of_csInf_lt hr_img_ne hρ.1
    have hmem : ρ ∈ Icc (r t₂) (r 0) := ⟨ht₂_lt.le, hcr0.2.symm ▸ hρ.2⟩
    obtain ⟨t, ht_Icc, hrt⟩ := intermediate_value_Icc' ht₂.1
      (hr_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₂.2⟩) hmem
    exact ⟨t, ⟨ht_Icc.1, ht_Icc.2.trans_lt ht₂.2⟩, hrt⟩
  let τ : ℝ → ℝ := fun ρ ↦ if hρ : ρ ∈ Ioc r_min R then Classical.choose (hex_τ ρ hρ) else 0
  have hτ_spec : ∀ {ρ : ℝ}, ρ ∈ Ioc r_min R → τ ρ ∈ Ico (0 : ℝ) M ∧ r (τ ρ) = ρ :=
    fun {ρ} hρ ↦ by
      have heq : τ ρ = Classical.choose (hex_τ ρ hρ) := by dsimp only [τ]; split_ifs; rfl
      rw [heq]; exact Classical.choose_spec (hex_τ ρ hρ)
  have hτ_R : τ R = 0 := by
    have hR_mem : R ∈ Ioc r_min R := ⟨hcr0.2 ▸ hr_min_lt ⟨le_rfl, hM_pos⟩, le_rfl⟩
    obtain ⟨ht_mem, hrt⟩ := hτ_spec hR_mem
    by_contra hne
    have hpos : 0 < τ R := lt_of_le_of_ne ht_mem.1 (Ne.symm hne)
    have := hr_strictAnti ⟨le_rfl, hM_pos⟩ ht_mem hpos
    rw [hcr0.2, hrt] at this; linarith
  let C_rad : ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ ↦ c (τ ρ)
  have hC_rad_lip : ∀ ρ₀ ∈ Ioo r_min R, LipschitzOnWith 1 C_rad (Icc ρ₀ R) := fun ρ₀ hρ₀ ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro ρ₁ hρ₁ ρ₂ hρ₂
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    obtain ⟨ht₁, hr₁⟩ := hτ_spec ⟨hρ₀.1.trans_le hρ₁.1, hρ₁.2⟩
    obtain ⟨ht₂, hr₂⟩ := hτ_spec ⟨hρ₀.1.trans_le hρ₂.1, hρ₂.2⟩
    rcases le_total ρ₁ ρ₂ with h12 | h21
    · have ht_le : τ ρ₂ ≤ τ ρ₁ := by
        by_contra hgt; push Not at hgt; linarith [hr_strictAnti ht₁ ht₂ hgt, hr₁, hr₂]
      have hsum := hcr_lip ht₂ ht₁ ht_le
      rw [hr₁, hr₂] at hsum
      rw [abs_of_nonpos (sub_nonpos.2 h12)]; linarith
    · have ht_le : τ ρ₁ ≤ τ ρ₂ := by
        by_contra hgt; push Not at hgt; linarith [hr_strictAnti ht₂ ht₁ hgt, hr₁, hr₂]
      have hsum := hcr_lip ht₁ ht₂ ht_le
      rw [hr₁, hr₂, norm_sub_rev] at hsum
      rw [abs_of_nonneg (sub_nonneg.2 h21)]; linarith
  have hC_rad_const : ∀ ρ ∈ Ioc r_min R, C_rad ρ = a := fun ρ hρ ↦ by
    rcases eq_or_lt_of_le hρ.2 with rfl | hρ_lt
    · dsimp only [C_rad]; rw [hτ_R, hcr0.1]
    · have hAC : AbsolutelyContinuousOnInterval C_rad ρ R :=
        ((hC_rad_lip ρ ⟨hρ.1, hρ_lt⟩).mono
          (by rw [uIcc_of_le hρ_lt.le])).absolutelyContinuousOnInterval
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      have hcoord_AC : ∀ i : Fin 2,
          AbsolutelyContinuousOnInterval (fun s ↦ ⟪b i, C_rad s⟫_ℝ) ρ R :=
        fun i ↦ (innerSL ℝ (b i)).lipschitzWith.comp_absolutelyContinuousOnInterval hAC
      have hC_ae_diff : ∀ᵐ s, s ∈ Ioo ρ R → DifferentiableAt ℝ C_rad s := by
        filter_upwards [(hcoord_AC 0).ae_differentiableAt, (hcoord_AC 1).ae_differentiableAt]
          with s hd0 hd1 hs
        have hmem_uIcc : s ∈ uIcc ρ R := by
          rw [uIcc_of_le hρ_lt.le]; exact Ioo_subset_Icc_self hs
        have hsum_eq : C_rad = fun x ↦ ⟪b 0, C_rad x⟫_ℝ • b 0 + ⟪b 1, C_rad x⟫_ℝ • b 1 :=
          funext fun x ↦ by simpa [Fin.sum_univ_two] using (b.sum_repr' (C_rad x)).symm
        rw [hsum_eq]
        exact ((hd0 hmem_uIcc).smul_const (b 0)).add ((hd1 hmem_uIcc).smul_const (b 1))
      have hC_ae_deriv0 : ∀ᵐ s, s ∈ uIcc ρ R → HasDerivAt C_rad 0 s := by
        have hbd_null : ∀ᵐ s, s ≠ ρ ∧ s ≠ R := by
          have h1 : ∀ᵐ s, s ∉ ({ρ, R} : Set ℝ) :=
            compl_mem_ae_iff.2 ((Set.toFinite ({ρ, R} : Set ℝ)).measure_zero volume)
          exact h1.mono fun s hs ↦ ⟨fun h ↦ hs (Or.inl h), fun h ↦ hs (Or.inr h)⟩
        filter_upwards [hC_ae_diff, hbd_null] with s hds hne hs_uIcc
        rw [uIcc_of_le hρ_lt.le] at hs_uIcc
        have hs_oo : s ∈ Ioo ρ R :=
          ⟨lt_of_le_of_ne hs_uIcc.1 hne.1.symm, lt_of_le_of_ne hs_uIcc.2 hne.2⟩
        have hderiv0 := deriv_center_eq_zero_of_superlevel_disks huExt_eq huExt_c1 hcr_spec
          hgrad_pos hτ_spec hρ.1 hs_oo (hds hs_oo)
        rw [← hderiv0]; exact (hds hs_oo).hasDerivAt
      obtain ⟨C₀, hC₀⟩ := hAC.const_of_ae_hasDerivAt_zero hC_ae_deriv0
      have h1 := hC₀ ρ left_mem_uIcc
      have h2 := hC₀ R right_mem_uIcc
      have hR_val : C_rad R = a := by dsimp only [C_rad]; rw [hτ_R, hcr0.1]
      rw [h1, ← h2, hR_val]
  intro t ht
  have hrt_mem : r t ∈ Ioc r_min R := ⟨hr_min_lt ht, by
    have := hcr_lip ⟨le_rfl, hM_pos⟩ ht ht.1
    rw [hcr0.2] at this; linarith [norm_nonneg (c t - c 0)]⟩
  have hτ_inv : τ (r t) = t := by
    obtain ⟨ht', hrt'⟩ := hτ_spec hrt_mem
    rcases lt_trichotomy (τ (r t)) t with hlt | heq | hgt
    · linarith [hr_strictAnti ht' ht hlt, hrt']
    · exact heq
    · linarith [hr_strictAnti ht ht' hgt, hrt']
  have := hC_rad_const (r t) hrt_mem
  simpa [C_rad, hτ_inv] using this

/-- **Lions' (1981) / Serra's (2013, `p = n = 2`) planar radial symmetry and monotonicity theorem.**
Every nonnegative weak Dirichlet solution `u ∈ C¹(B(a, R)) ∩ C(B̄(a, R))` of `-Δu = G(u)` on a
planar Euclidean disk `Metric.ball a R` with Borel measurable, nonnegative, locally bounded
`G : ℝ → ℝ` is radially symmetric about `a` and radially nonincreasing on `B̄(a, R)`. -/
theorem radial_symmetry_and_antitone_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u)) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Set.Icc 0 R) ∧ U R = 0 ∧
      ∀ x ∈ Metric.closedBall a R, u x = U ‖x - a‖ := by
  obtain ⟨hR, -, hu_cont, hu_zero, -⟩ := (isWeakPoissonDisk_iff a R u (G ∘ u)).1 h
  have hu_nn_cl : ∀ x ∈ Metric.closedBall a R, 0 ≤ u x := fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hEq | hlt
    · rw [hu_zero x (mem_sphere_iff_norm.2 hEq)]
    · exact hu_nn x (mem_ball_iff_norm.2 hlt)
  by_cases hex_pos : ∃ x₀ ∈ Metric.ball a R, 0 < u x₀
  · obtain ⟨uExt, huExt_eq, huExt_c1, -⟩ := exists_kelvinExtension_of_isWeakPoissonDisk h
    obtain ⟨x_max, hx_max_cl, hx_max_isMax⟩ :=
      (isCompact_closedBall a R).exists_isMaxOn ⟨a, mem_closedBall_self hR.le⟩ hu_cont
    let M : ℝ := u x_max
    obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := hex_pos
    have hM_le : ∀ x ∈ Metric.closedBall a R, u x ≤ M := fun x hx ↦ hx_max_isMax hx
    have hM_pos : 0 < M := hx₀_pos.trans_le (hM_le x₀ (ball_subset_closedBall hx₀_mem))
    have hx_max_ball : x_max ∈ Metric.ball a R := by
      by_contra hnb
      have hxs : x_max ∈ Metric.sphere a R := mem_sphere_iff_norm.2
        (le_antisymm (mem_closedBall_iff_norm.1 hx_max_cl) (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
      have h0 : M = 0 := hu_zero x_max hxs
      linarith
    have hall_balls := forall_superlevel_is_ball_of_isWeakPoissonDisk hG_meas hG_nn hG_bdd hu_nn h
      huExt_eq huExt_c1 hM_le ⟨x_max, hx_max_ball, rfl⟩
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if ht : t ∈ Ico (0 : ℝ) M then Classical.choose (hall_balls t ht) else a
    let r : ℝ → ℝ := fun t ↦
      if ht : t ∈ Ico (0 : ℝ) M then Classical.choose (Classical.choose_spec (hall_balls t ht))
      else R
    have hcr_spec : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
        0 < r t ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball (c t) (r t) ∧
          Metric.ball (c t) (r t) ⊆ Metric.ball a R ∧
          ∀ x ∈ Metric.sphere (c t) (r t), u x = t := fun {t} ht ↦ by
      have hc_eq : c t = Classical.choose (hall_balls t ht) := by dsimp only [c]; split_ifs; rfl
      have hr_eq : r t = Classical.choose (Classical.choose_spec (hall_balls t ht)) := by
        dsimp only [r]; split_ifs; rfl
      rw [hc_eq, hr_eq]
      exact Classical.choose_spec (Classical.choose_spec (hall_balls t ht))
    have hΩ0 : {x ∈ Metric.ball a R | (0 : ℝ) < u x} = Metric.ball a R := by
      ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      exact fun hx ↦ pos_on_ball_of_isWeakPoissonDisk_of_exists_pos h (fun _ _ ↦ hG_nn _) hu_nn
        ⟨x₀, hx₀_mem, hx₀_pos⟩ x hx
    have hcr0 : c 0 = a ∧ r 0 = R := by
      have h0 := hcr_spec ⟨le_rfl, hM_pos⟩
      exact eq_center_radius_of_ball_eq_ball h0.1 hR (h0.2.1.symm.trans hΩ0)
    have hgrad_pos : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
        ∃ γ : ℝ, 0 < γ ∧ ∀ y ∈ Metric.sphere (c t) (r t),
          gradient uExt y = (-γ) • ((r t)⁻¹ • (y - c t)) := fun {t} ht ↦ by
      obtain ⟨hrt_pos, hΩt_eq, hsub_t, hsph_t⟩ := hcr_spec ht
      have hG_t_meas : Measurable (fun s ↦ G (s + t)) :=
        hG_meas.comp (measurable_id.add measurable_const)
      have hG_t_bdd : ∀ M' > 0, ∃ C, ∀ s ∈ Icc 0 M', G (s + t) ≤ C := fun M' hM' ↦ by
        obtain ⟨C, hC⟩ := hG_bdd (M' + t) (by linarith [ht.1])
        exact ⟨C, fun s hs ↦ hC (s + t) ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩⟩
      have hsub_pde : IsWeakPoissonDisk (c t) (r t) (fun x ↦ u x - t)
          ((fun s ↦ G (s + t)) ∘ fun x ↦ u x - t) := by
        rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
        · subst ht0; rw [hcr0.1, hcr0.2]; simpa [sub_zero, add_zero] using h
        · refine isWeakPoissonDisk_sub_const_of_subball h hrt_pos (fun x hx ↦ ?_) hsph_t
          rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hEq | hlt
          · have hx_cl : x ∈ Metric.closedBall a R :=
              closure_minimal (hsub_t.trans ball_subset_closedBall) isClosed_closedBall
                (by rw [closure_ball (c t) hrt_pos.ne']; exact hx)
            by_contra hnb
            have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2 (le_antisymm
              (mem_closedBall_iff_norm.1 hx_cl) (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
            have h1 := hsph_t x (mem_sphere_iff_norm.2 hEq)
            rw [hu_zero x hxs] at h1; linarith
          · exact hsub_t (mem_ball_iff_norm.2 hlt)
      have hsub_nn : ∀ x ∈ Metric.ball (c t) (r t), 0 ≤ u x - t := fun x hx ↦ by
        rw [← hΩt_eq] at hx; linarith [hx.2]
      have hcl_sub_cl : Metric.closedBall (c t) (r t) ⊆ Metric.closedBall a R :=
        closure_ball (c t) hrt_pos.ne' ▸
          closure_minimal (hsub_t.trans ball_subset_closedBall) isClosed_closedBall
      obtain ⟨γ, hγ_nn, hγ_flux, hγ_grad⟩ :=
        norm_gradient_eq_const_on_sphere_of_isWeakPoissonDisk hG_t_meas (fun s ↦ hG_nn (s + t))
          hG_t_bdd hsub_nn hsub_pde (uExt := fun x ↦ uExt x - t)
          (fun x hx ↦ by rw [huExt_eq x (hcl_sub_cl hx)]) (huExt_c1.sub contDiff_const)
      have hpos_int : 0 < ∫ x in Metric.ball (c t) (r t), G ((u x - t) + t) :=
        setIntegral_pos_of_isWeakPoissonDisk_of_exists_pos (fun s ↦ hG_nn (s + t)) hsub_pde
          ⟨x_max, by rw [← hΩt_eq]; exact ⟨hx_max_ball, ht.2⟩, by linarith [ht.2]⟩
      have hγ_pos : 0 < γ := by
        have hpi_pos : 0 < 2 * Real.pi * r t := by positivity
        nlinarith [hγ_flux, hpos_int]
      refine ⟨γ, hγ_pos, fun y hy ↦ ?_⟩
      have hgsub : gradient (fun x ↦ uExt x - t) y = gradient uExt y := by
        change gradient (fun x ↦ uExt x + (-t)) y = gradient uExt y
        simp [gradient, fderiv_add_const]
      rw [← hgsub]; exact hγ_grad y hy
    have hclosed_eq : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) M →
        {z ∈ Metric.closedBall a R | t ≤ u z} = Metric.closedBall (c t) (r t) := fun {t} ht ↦
      superlevel_closed_eq_closedBall_of_disks huExt_eq huExt_c1 hu_nn_cl hu_zero hcr_spec hcr0
        hgrad_pos ht
    have hr_strictAnti : StrictAntiOn r (Ico (0 : ℝ) M) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      have hsub : Metric.ball (c t₂) (r t₂) ⊆ Metric.ball (c t₁) (r t₁) := by
        rw [← (hcr_spec ht₁).2.1, ← (hcr_spec ht₂).2.1]
        exact fun x hx ↦ ⟨hx.1, h12.trans hx.2⟩
      have hsum := norm_sub_add_le_of_ball_subset_ball (hcr_spec ht₂).1 hsub
      refine lt_of_le_of_ne (by linarith [norm_nonneg (c t₂ - c t₁)]) fun hEq ↦ ?_
      have hc_eq : c t₂ = c t₁ :=
        sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
      let y : EuclideanSpace ℝ (Fin 2) := c t₁ + r t₁ • InnerProductSpace.polarUnitVec 0
      have hy1 : y ∈ Metric.sphere (c t₁) (r t₁) := by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hcr_spec ht₁).1.le, InnerProductSpace.norm_polarUnitVec, mul_one]
      have hy2 : y ∈ Metric.sphere (c t₂) (r t₂) := by rwa [hc_eq, hEq]
      linarith [(hcr_spec ht₁).2.2.2 y hy1, (hcr_spec ht₂).2.2.2 y hy2]
    have hr_cont : ContinuousOn r (Ico (0 : ℝ) M) :=
      continuousOn_radius_of_superlevel_disks hu_zero hcr_spec hclosed_eq hr_strictAnti hcr0
    have hc_eq_a : ∀ t ∈ Ico (0 : ℝ) M, c t = a :=
      center_eq_const_of_superlevel_disks huExt_eq huExt_c1 hcr_spec hcr0 hr_strictAnti hr_cont
        hgrad_pos hM_pos
    have hrad_anti : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
        x ∈ Metric.closedBall a R → y ∈ Metric.closedBall a R →
        ‖y - a‖ ≤ ‖x - a‖ → u x ≤ u y := fun {x y} hx hy hnorm ↦ by
      by_contra hlt; push Not at hlt
      have huy_mem : u y ∈ Ico (0 : ℝ) M := ⟨hu_nn_cl y hy, hlt.trans_le (hM_le x hx)⟩
      have hx_ball : x ∈ Metric.ball a R := by
        by_contra hnb
        have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2
          (le_antisymm (mem_closedBall_iff_norm.1 hx) (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
        rw [hu_zero x hxs] at hlt; linarith [hu_nn_cl y hy]
      have hx_mem : x ∈ Metric.ball a (r (u y)) := by
        rw [← hc_eq_a (u y) huy_mem, ← (hcr_spec huy_mem).2.1]; exact ⟨hx_ball, hlt⟩
      have hy_mem : y ∈ Metric.ball a (r (u y)) :=
        mem_ball_iff_norm.2 (hnorm.trans_lt (mem_ball_iff_norm.1 hx_mem))
      rw [← hc_eq_a (u y) huy_mem, ← (hcr_spec huy_mem).2.1] at hy_mem
      exact lt_irrefl _ hy_mem.2
    let e₀ : EuclideanSpace ℝ (Fin 2) := InnerProductSpace.polarUnitVec 0
    have he₀ : ‖e₀‖ = 1 := InnerProductSpace.norm_polarUnitVec 0
    refine ⟨fun ρ ↦ u (a + ρ • e₀), fun ρ₁ hρ₁ ρ₂ hρ₂ h12 ↦ ?_, ?_, fun x hx ↦ ?_⟩
    · refine hrad_anti ?_ ?_ ?_
      · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hρ₂.1, he₀, mul_one]; exact hρ₂.2
      · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hρ₁.1, he₀, mul_one]; exact hρ₁.2
      · rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
          Real.norm_of_nonneg hρ₁.1, Real.norm_of_nonneg hρ₂.1, he₀, mul_one, mul_one]
        exact h12
    · exact hu_zero _ (by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hR.le, he₀, mul_one])
    · have hpt_cl : a + ‖x - a‖ • e₀ ∈ Metric.closedBall a R := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
        exact mem_closedBall_iff_norm.1 hx
      have hnorm_eq : ‖a + ‖x - a‖ • e₀ - a‖ = ‖x - a‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
      exact le_antisymm (hrad_anti hx hpt_cl hnorm_eq.le) (hrad_anti hpt_cl hx hnorm_eq.ge)
  · push Not at hex_pos
    refine ⟨fun _ ↦ 0, fun _ _ _ _ _ ↦ le_rfl, rfl, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hEq | hlt
    · exact hu_zero x (mem_sphere_iff_norm.2 hEq)
    · exact le_antisymm (hex_pos x (mem_ball_iff_norm.2 hlt)) (hu_nn x (mem_ball_iff_norm.2 hlt))

end ConcentricityAndRadialSymmetry

/-! ### 2. Corollaries and Non-Vacuity / Sharpness Witnesses -/

section CorollariesAndWitnesses

/-- Radial symmetry corollary: if `u ≥ 0` solves `-Δu = G(u)` weakly on `Metric.ball a R` with
Borel measurable, nonnegative, locally bounded `G`, then `u x = u y` whenever
`x, y ∈ Metric.closedBall a R` lie at equal distance from `a`. -/
theorem eq_of_norm_sub_eq_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall a R)
    (hy : y ∈ Metric.closedBall a R) (hdist : ‖x - a‖ = ‖y - a‖) :
    u x = u y := by
  obtain ⟨U, -, -, hU⟩ := radial_symmetry_and_antitone_of_isWeakPoissonDisk
    hG_meas hG_nn hG_bdd hu_nn h
  rw [hU x hx, hU y hy, hdist]

/-- Radial monotonicity corollary: under the hypotheses of
`radial_symmetry_and_antitone_of_isWeakPoissonDisk`, if `x ∈ Metric.closedBall a R` and
`‖y - a‖ ≤ ‖x - a‖`, then `u x ≤ u y`. -/
theorem le_of_norm_sub_le_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall a R)
    (hdist : ‖y - a‖ ≤ ‖x - a‖) :
    u x ≤ u y := by
  obtain ⟨U, hU_anti, -, hU⟩ := radial_symmetry_and_antitone_of_isWeakPoissonDisk
    hG_meas hG_nn hG_bdd hu_nn h
  have hy : y ∈ Metric.closedBall a R :=
    mem_closedBall_iff_norm.2 (hdist.trans (mem_closedBall_iff_norm.1 hx))
  rw [hU x hx, hU y hy]
  exact hU_anti ⟨norm_nonneg _, mem_closedBall_iff_norm.1 hy⟩
    ⟨norm_nonneg _, mem_closedBall_iff_norm.1 hx⟩ hdist

/-- Non-vacuity witness for `radial_symmetry_and_antitone_of_isWeakPoissonDisk`: the quadratic
torsion function `u(x) = 1 - ‖x‖²` on the unit disk `Metric.ball 0 1` satisfies all hypotheses with
`G(s) = 4` and yields the antitone radial profile `U(r) = 1 - r²`. -/
theorem isWeakPoissonDisk_torsion_radial_profile :
    ∃ U : ℝ → ℝ, AntitoneOn U (Set.Icc 0 1) ∧ U 1 = 0 ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 1 - ‖x‖ ^ 2 = U ‖x - 0‖ :=
  radial_symmetry_and_antitone_of_isWeakPoissonDisk (G := fun _ ↦ (4 : ℝ))
    measurable_const (fun _ ↦ by norm_num) (fun _ _ ↦ ⟨4, fun _ _ ↦ le_rfl⟩)
    (fun x hx ↦ (pos_on_ball_unitDisk_quadratic x hx).le)
    isWeakPoissonDisk_unitDisk_quadratic

/-- Center-sharpness witness: the shifted torsion solution `u(x) = 1 - ‖x - a₀‖²` on
`Metric.ball a₀ 1` with `a₀ = !₂[1, 0]` satisfies `IsWeakPoissonDisk a₀ 1 u ((fun _ ↦ 4) ∘ u)`,
is radially symmetric about `a₀`, and is not radially symmetric about the origin `0` since
`u (!₂[1, 0]) ≠ u (!₂[-1, 0])`. -/
theorem not_radial_about_origin_of_shifted_ball :
    let a₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x - a₀‖ ^ 2
    IsWeakPoissonDisk a₀ 1 u ((fun _ ↦ (4 : ℝ)) ∘ u) ∧
      ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ ∧
      u !₂[1, 0] ≠ u !₂[-1, 0] := by
  let a₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x - a₀‖ ^ 2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hR0, -, -, -, -, -, hweak0⟩ :=
      (isWeakPoissonDisk_iff (0 : EuclideanSpace ℝ (Fin 2)) 1
        (fun x ↦ 1 - ‖x‖ ^ 2) (fun _ ↦ 4)).1 isWeakPoissonDisk_unitDisk_quadratic
    rw [isWeakPoissonDisk_iff]
    refine ⟨hR0, (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn,
      (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn,
      fun x hx ↦ by simp [mem_sphere_iff_norm.1 hx], measurable_const,
      ⟨4, fun _ _ ↦ by norm_num⟩, fun φ ↦ ?_⟩
    let φ₀ : 𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩, ℝ) :=
      ⟨fun y ↦ φ (y + a₀), φ.contDiff.comp (contDiff_id.add contDiff_const),
        φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a₀), by
          intro y hy
          have hmem : y + a₀ ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
            have heq : tsupport (fun z ↦ φ (z + a₀)) =
                (Homeomorph.addRight a₀) ⁻¹' tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
              tsupport_comp_eq_preimage (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
                (Homeomorph.addRight a₀)
            rw [heq] at hy; exact hy
          have hball := mem_ball_iff_norm.1 (φ.tsupport_subset hmem)
          rw [add_sub_cancel_right] at hball
          exact mem_ball_zero_iff.2 hball⟩
    have hgrad_u : ∀ x, gradient u x = gradient (fun y ↦ 1 - ‖y‖ ^ 2) (x - a₀) := fun x ↦ by
      have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - a₀‖ ^ 2)
          ((2 : ℝ) • (x - a₀)) x := TauCeti.hasGradientAt_norm_sq_sub a₀ x
      have h2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
          ((2 : ℝ) • (x - a₀)) (x - a₀) := by
        simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) (x - a₀)
      have hu1 : HasGradientAt u (-((2 : ℝ) • (x - a₀))) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt.1 h1).const_sub (1 : ℝ)
      have hu2 : HasGradientAt (fun y ↦ 1 - ‖y‖ ^ 2) (-((2 : ℝ) • (x - a₀))) (x - a₀) := by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt.1 h2).const_sub (1 : ℝ)
      rw [hu1.gradient, hu2.gradient]
    have hgrad_φ₀ : ∀ y, gradient (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) y =
        gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (y + a₀) := fun y ↦ by
      have hfd1 : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          (innerSL ℝ (gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (y + a₀))) (y + a₀) :=
        (φ.contDiff.differentiable (by simp) (y + a₀)).hasFDerivAt.congr_fderiv (by
          ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])
      have hfd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + a₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
        (hasFDerivAt_id y).add_const a₀
      have hcomp := hfd1.comp y hfd2
      have h1 : HasGradientAt (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
          (gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (y + a₀)) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact hcomp.congr_fderiv (by ext v; simp)
      exact h1.gradient
    have hL : ∫ x in Metric.ball a₀ 1,
          ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ⟪gradient (fun z ↦ 1 - ‖z‖ ^ 2) y,
            gradient (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) y⟫_ℝ := by
      have hpre : (fun y ↦ y + a₀) ⁻¹' Metric.ball a₀ 1 =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by ext y; simp
      have h1 := (MeasureTheory.measurePreserving_add_right volume a₀).setIntegral_preimage_emb
        (measurableEmbedding_addRight a₀)
        (fun x ↦ ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ)
        (Metric.ball a₀ 1)
      rw [hpre] at h1; rw [← h1]
      refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      rw [hgrad_u (y + a₀), add_sub_cancel_right, hgrad_φ₀ y]
    have hR : ∫ x in Metric.ball a₀ 1, ((fun _ ↦ (4 : ℝ)) ∘ u) x * φ x =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (4 : ℝ) * φ₀ y := by
      have hpre : (fun y ↦ y + a₀) ⁻¹' Metric.ball a₀ 1 =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by ext y; simp
      have h1 := (MeasureTheory.measurePreserving_add_right volume a₀).setIntegral_preimage_emb
        (measurableEmbedding_addRight a₀) (fun x ↦ (4 : ℝ) * φ x) (Metric.ball a₀ 1)
      rw [hpre] at h1; exact h1.symm
    rw [hL, hR]; exact hweak0 φ₀
  · have h1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)),
      norm_nonneg (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))]
  · intro heq
    have h1 : u !₂[1, 0] = 1 := by simp [u, a₀]
    have h2 : u !₂[-1, 0] = -3 := by
      have hsq : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) - a₀‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [a₀, Fin.sum_univ_two]; norm_num
      simp [u, hsq]; norm_num
    linarith

end CorollariesAndWitnesses

end PlanarPDE
