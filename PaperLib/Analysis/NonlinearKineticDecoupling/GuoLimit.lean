/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoArzela

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth Limit Passage and Joint Phase-Time Differentiability

Establishes:
1. Finite-order `IsPhaseSmooth d m` and partial-derivative commutation for a sequence of smooth
   functions whose phase-space derivatives converge uniformly on compact velocity balls.
2. Joint continuity on `[0, ∞) × ℝ^d × ℝ^d` of uniformly convergent time-dependent families.
3. Joint Fréchet differentiability `DifferentiableOn ℝ` on `[0, ∞) × ℝ^d × ℝ^d` from
   spatial-velocity `C¹` regularity with jointly continuous spatial-velocity derivative plus
   pointwise time `HasDerivWithinAt` on `[0, ∞)`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section LimitSmoothness

private lemma phaseMulti_decomp_right {d : ℕ} (β : Fin d → ℕ) (hpos : 0 < ∑ i, β i) :
    ∃ j : Fin d, ∃ β' : Fin d → ℕ,
      β = β' + Pi.single j 1 ∧ ∑ i, β' i + 1 = ∑ i, β i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  let β' : Fin d → ℕ := fun k ↦ if k = j then β k - 1 else β k
  have hβ_eq : β = β' + Pi.single j 1 := funext fun k ↦ by
    by_cases hk : k = j
    · subst hk; simp [β']; omega
    · simp [β', hk]
  have hs : ∑ i, β i = ∑ i, β' i + 1 := by
    conv_lhs => rw [hβ_eq]
    simp [Finset.sum_add_distrib]
  exact ⟨j, β', hβ_eq, hs.symm⟩

lemma isPhaseSmooth_of_unif_cauchy_on_balls {d m : ℕ}
    {u : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sm : ∀ n, IsPhaseSmooth d ∞ (u n))
    (h_cauchy : ∀ K : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ p q : ℕ, N₀ ≤ p → N₀ ≤ q →
        ∀ x : UnitAddTorus (Fin d),
          ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α β (u p) x v - phasePartialDeriv α β (u q) x v| < ε) :
    ∃ u_lim : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsPhaseSmooth d m u_lim ∧
      (∀ x v, Tendsto (fun n ↦ u n x v) atTop (nhds (u_lim x v))) ∧
      ∀ K : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ∀ x : UnitAddTorus (Fin d),
            ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
              |phasePartialDeriv α β (u n) x v -
               phasePartialDeriv α β u_lim x v| ≤ ε := by
  let g : (Fin d → ℕ) → (Fin d → ℕ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun α β x v ↦
    limUnder atTop (fun n ↦ phasePartialDeriv α β (u n) x v)
  have hg_tend : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m → ∀ x v,
      Tendsto (fun n ↦ phasePartialDeriv α β (u n) x v) atTop (nhds (g α β x v)) :=
    fun α β hord x v ↦ by
      let K : ℕ := Nat.ceil ‖v‖ + 1
      have hvK : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖v‖).trans (by exact_mod_cast Nat.le_succ _)
      have hc : CauchySeq (fun n ↦ phasePartialDeriv α β (u n) x v) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := h_cauchy K α β hord ε hε
        refine ⟨N₀, fun p hp q hq ↦ ?_⟩
        rw [Real.dist_eq]
        exact hN₀ p q hp hq x v hvK
      exact hc.tendsto_limUnder
  have hg_unif : ∀ K : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ x : UnitAddTorus (Fin d),
          ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α β (u n) x v - g α β x v| ≤ ε :=
    fun K α β hord ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := h_cauchy K α β hord ε hε
      refine ⟨N₀, fun n hn x v hv ↦ ?_⟩
      have ht : Tendsto (fun q ↦ |phasePartialDeriv α β (u n) x v -
          phasePartialDeriv α β (u q) x v|) atTop
          (nhds |phasePartialDeriv α β (u n) x v - g α β x v|) :=
        (tendsto_const_nhds.sub (hg_tend α β hord x v)).abs
      exact le_of_tendsto ht
        (eventually_atTop.mpr ⟨N₀, fun q hq ↦ (hN₀ n q hn hq x v hv).le⟩)
  have hg_lift_unif : ∀ K : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ x₀ : UnitAddTorus (Fin d),
      TendstoUniformlyOn
        (fun n (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α β (u n) (x₀ + toUnitAddTorus q.1) q.2)
        (fun q ↦ g α β (x₀ + toUnitAddTorus q.1) q.2)
        atTop (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) K) :=
    fun K α β hord x₀ ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hg_unif K α β hord (ε / 2) (by linarith)
      refine eventually_atTop.mpr ⟨N₀, fun n hn q hq ↦ ?_⟩
      rw [dist_comm, Real.dist_eq]
      have hqb : q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K :=
        Metric.ball_subset_closedBall hq.2
      exact (hN₀ n hn _ _ hqb).trans_lt (by linarith)
  have hg_cont : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ x₀ : UnitAddTorus (Fin d),
      Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g α β (x₀ + toUnitAddTorus q.1) q.2) :=
    fun α β hord x₀ ↦ by
      rw [continuous_iff_continuousAt]
      intro q
      let K : ℕ := Nat.ceil ‖q.2‖ + 1
      let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) K
      have hS_open : IsOpen S := isOpen_univ.prod Metric.isOpen_ball
      have hqS : q ∈ S := by
        refine ⟨Set.mem_univ _, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        exact (Nat.le_ceil ‖q.2‖).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      have hcon : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            g α β (x₀ + toUnitAddTorus p.1) p.2) S := by
        refine (hg_lift_unif K α β hord x₀).continuousOn
          (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
        have hsm := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
          ((hu_sm n).of_infty)
        exact (hsm x₀).continuous.continuousOn
      exact hcon.continuousAt (hS_open.mem_nhds hqS)
  let L : (Fin d → ℕ) → (Fin d → ℕ) → UnitAddTorus (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun α β x₀ q ↦
      (∑ i : Fin d, g (α + Pi.single i 1) β (x₀ + toUnitAddTorus q.1) q.2 •
        phaseLiftTorusProj d i) +
      (∑ j : Fin d, g α (β + Pi.single j 1) (x₀ + toUnitAddTorus q.1) q.2 •
        phaseLiftVelProj d j)
  have hg_fderiv : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i < m →
      ∀ x₀ : UnitAddTorus (Fin d),
      ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            g α β (x₀ + toUnitAddTorus p.1) p.2)
          (L α β x₀ q) q :=
    fun α β hord_lt x₀ q ↦ by
      let K : ℕ := Nat.ceil ‖q.2‖ + 1
      let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) K
      have hS_open : IsOpen S := isOpen_univ.prod Metric.isOpen_ball
      have hqS : q ∈ S := by
        refine ⟨Set.mem_univ _, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        exact (Nat.le_ceil ‖q.2‖).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      let F : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
        fun n p ↦ phasePartialDeriv α β (u n) (x₀ + toUnitAddTorus p.1) p.2
      let F' : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        fun n p ↦
          (∑ i : Fin d, phasePartialDeriv (α + Pi.single i 1) β (u n)
              (x₀ + toUnitAddTorus p.1) p.2 • phaseLiftTorusProj d i) +
          (∑ j : Fin d, phasePartialDeriv α (β + Pi.single j 1) (u n)
              (x₀ + toUnitAddTorus p.1) p.2 • phaseLiftVelProj d j)
      have hF'_unif : TendstoUniformlyOn F' (L α β x₀) atTop S := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        let δ : ℝ := ε / (2 * (2 * (d : ℝ) + 1))
        have hδ : 0 < δ := by positivity
        have hi : ∀ i : Fin d, ∃ Ni : ℕ, ∀ n ≥ Ni, ∀ x : UnitAddTorus (Fin d),
            ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv (α + Pi.single i 1) β (u n) x w -
              g (α + Pi.single i 1) β x w| ≤ δ := fun i ↦ by
          refine hg_unif K (α + Pi.single i 1) β ?_ δ hδ
          simp [Pi.add_apply, Finset.sum_add_distrib]; omega
        have hj : ∀ j : Fin d, ∃ Nj : ℕ, ∀ n ≥ Nj, ∀ x : UnitAddTorus (Fin d),
            ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α (β + Pi.single j 1) (u n) x w -
              g α (β + Pi.single j 1) x w| ≤ δ := fun j ↦ by
          refine hg_unif K α (β + Pi.single j 1) ?_ δ hδ
          simp [Pi.add_apply, Finset.sum_add_distrib]; omega
        choose Ni hNi using hi
        choose Nj hNj using hj
        let N₀ : ℕ := (Finset.univ.sup Ni) ⊔ (Finset.univ.sup Nj)
        refine eventually_atTop.mpr ⟨N₀, fun n hn p hp ↦ ?_⟩
        have hpb : p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K :=
          Metric.ball_subset_closedBall hp.2
        rw [dist_comm, dist_eq_norm]
        have hdiff : F' n p - L α β x₀ p =
            (∑ i : Fin d, (phasePartialDeriv (α + Pi.single i 1) β (u n)
                (x₀ + toUnitAddTorus p.1) p.2 -
              g (α + Pi.single i 1) β (x₀ + toUnitAddTorus p.1) p.2) •
                phaseLiftTorusProj d i) +
            (∑ j : Fin d, (phasePartialDeriv α (β + Pi.single j 1) (u n)
                (x₀ + toUnitAddTorus p.1) p.2 -
              g α (β + Pi.single j 1) (x₀ + toUnitAddTorus p.1) p.2) •
                phaseLiftVelProj d j) := by
          apply ContinuousLinearMap.ext
          intro v
          simp only [F', L, sub_apply, add_apply,
            FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            sub_mul, Finset.sum_sub_distrib]
          ring
        rw [hdiff]
        have h1 : ‖∑ i : Fin d, (phasePartialDeriv (α + Pi.single i 1) β (u n)
              (x₀ + toUnitAddTorus p.1) p.2 -
            g (α + Pi.single i 1) β (x₀ + toUnitAddTorus p.1) p.2) •
              phaseLiftTorusProj d i‖ ≤ (d : ℝ) * δ := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ i : Fin d, ‖(phasePartialDeriv (α + Pi.single i 1) β (u n)
                  (x₀ + toUnitAddTorus p.1) p.2 -
                g (α + Pi.single i 1) β (x₀ + toUnitAddTorus p.1) p.2) •
                  phaseLiftTorusProj d i‖
              ≤ ∑ i : Fin d, δ * 1 := Finset.sum_le_sum fun i _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul (hNi i n (le_trans (le_trans
                    (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)) hn) _ _ hpb)
                    (norm_phaseLiftTorusProj_le d i) (norm_nonneg _) hδ.le
            _ = (d : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
        have h2 : ‖∑ j : Fin d, (phasePartialDeriv α (β + Pi.single j 1) (u n)
              (x₀ + toUnitAddTorus p.1) p.2 -
            g α (β + Pi.single j 1) (x₀ + toUnitAddTorus p.1) p.2) •
              phaseLiftVelProj d j‖ ≤ (d : ℝ) * δ := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j : Fin d, ‖(phasePartialDeriv α (β + Pi.single j 1) (u n)
                  (x₀ + toUnitAddTorus p.1) p.2 -
                g α (β + Pi.single j 1) (x₀ + toUnitAddTorus p.1) p.2) •
                  phaseLiftVelProj d j‖
              ≤ ∑ j : Fin d, δ * 1 := Finset.sum_le_sum fun j _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul (hNj j n (le_trans (le_trans
                    (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)) hn) _ _ hpb)
                    (norm_phaseLiftVelProj_le d j) (norm_nonneg _) hδ.le
            _ = (d : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
        have h3 : (2 * (d : ℝ)) * δ < ε := by
          dsimp only [δ]
          have hpos : (0 : ℝ) < 2 * (2 * (d : ℝ) + 1) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hF_deriv : ∀ n p, p ∈ S → HasFDerivAt (F n) (F' n p) p := fun n p _ ↦ by
        have hsm_n : IsPhaseSmooth d 1 (phasePartialDeriv α β (u n)) :=
          IsPhaseSmooth.phasePartialDeriv_smooth (k := 1) α β ((hu_sm n).of_infty)
        have hsm_big : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 2 : ℕ) (u n) :=
          (hu_sm n).of_infty
        have hfd : HasFDerivAt (F n) (fderiv ℝ (F n) p) p :=
          ((hsm_n x₀).differentiable one_ne_zero p).hasFDerivAt
        have heq_fderiv : fderiv ℝ (F n) p = F' n p := by
          rw [fderiv_phaseLift_eq_sum hsm_n x₀ p]
          dsimp only [F']
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← phasePartialDeriv_add_single_left α β i hsm_big]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← phasePartialDeriv_add_single_right α β j hsm_big]
        rwa [← heq_fderiv]
      exact hasFDerivAt_of_tendstoUniformlyOn hS_open hF'_unif hF_deriv
        (fun p _ ↦ hg_tend α β hord_lt.le (x₀ + toUnitAddTorus p.1) p.2) hqS
  have hg_cd : ∀ k : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i + k ≤ m →
      IsPhaseSmooth d (k : ℕ) (g α β) := fun k ↦ by
    induction k with
    | zero =>
      intro α β hk x₀
      rw [Nat.cast_zero, contDiff_zero]
      exact hg_cont α β (by omega) x₀
    | succ k ih =>
      intro α β hk x₀
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
        contDiff_succ_iff_fderiv_apply]
      have hlt : ∑ i, α i + ∑ i, β i < m := by omega
      refine ⟨fun q ↦ (hg_fderiv α β hlt x₀ q).differentiableAt,
        fun h ↦ by simp at h, fun y ↦ ?_⟩
      have heq_y : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun p ↦ g α β (x₀ + toUnitAddTorus p.1) p.2) q y) =
          fun q ↦ (∑ i : Fin d,
              y.1 i * g (α + Pi.single i 1) β (x₀ + toUnitAddTorus q.1) q.2) +
            (∑ j : Fin d,
              y.2 j * g α (β + Pi.single j 1) (x₀ + toUnitAddTorus q.1) q.2) := by
        ext q
        rw [(hg_fderiv α β hlt x₀ q).fderiv]
        simp only [L, add_apply, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          phaseLiftTorusProj_apply, phaseLiftVelProj_apply]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [heq_y]
      have h1 : ∀ i : Fin d, ∑ r : Fin d, ((α + Pi.single i (1 : ℕ) : Fin d → ℕ) r) +
          ∑ r : Fin d, β r + k ≤ m := fun i ↦ by
        simp [Pi.add_apply, Finset.sum_add_distrib]; omega
      have h2 : ∀ j : Fin d, ∑ r : Fin d, α r +
          ∑ r : Fin d, ((β + Pi.single j (1 : ℕ) : Fin d → ℕ) r) + k ≤ m := fun j ↦ by
        simp [Pi.add_apply, Finset.sum_add_distrib]; omega
      refine (ContDiff.sum fun i _ ↦ contDiff_const.mul
        (ih (α + Pi.single i 1) β (h1 i) x₀)).add
        (ContDiff.sum fun j _ ↦ contDiff_const.mul
          (ih α (β + Pi.single j 1) (h2 j) x₀))
  have hsm_lim : IsPhaseSmooth d (m : ℕ) (g 0 0) := by
    have h0 := hg_cd m 0 0 (by simp)
    exact h0
  have htor_g : ∀ α β i x v, ∑ r, α r + ∑ r, β r < m →
      torusDeriv i (g α β) x v = g (α + Pi.single i 1) β x v :=
    fun α β i x v hord_lt ↦ by
      have hd_g : HasDerivAt
          (fun s : ℝ ↦ g α β (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v)
          (L α β x (0, v) (EuclideanSpace.single i 1, 0)) 0 := by
        have hline : HasDerivAt
            (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), v) +
              s • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
            (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin d)))).const_add (0, v)
        have hpt : ((0 : EuclideanSpace ℝ (Fin d)), v) +
            (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ),
              (0 : EuclideanSpace ℝ (Fin d))) = (0, v) := by simp
        have hg0' : HasFDerivAt
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              g α β (x + toUnitAddTorus p.1) p.2)
            (L α β x (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin d)))))
            (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin d)))) := by
          rw [hpt]; exact hg_fderiv α β hord_lt x (0, v)
        have hder := (hg0'.comp_hasDerivAt 0 hline).congr_deriv (by rw [hpt])
        refine hder.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
        simp
      rw [torusDeriv_def, hd_g.deriv]
      simp only [L, add_apply, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        phaseLiftTorusProj_apply, phaseLiftVelProj_apply, toUnitAddTorus_zero, add_zero]
      simp [EuclideanSpace.single, Finset.sum_ite_eq', Finset.mem_univ]
  have hvel_g : ∀ α β j x v, ∑ r, α r + ∑ r, β r < m →
      velDeriv j (g α β) x v = g α (β + Pi.single j 1) x v :=
    fun α β j x v hord_lt ↦ by
      have hd_g : HasDerivAt (fun s : ℝ ↦ g α β x (v + s • EuclideanSpace.single j 1))
          (L α β x (0, v) (0, EuclideanSpace.single j 1)) 0 := by
        have hline : HasDerivAt
            (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), v) +
              s • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)))
            ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)) 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const
              ((0 : EuclideanSpace ℝ (Fin d)),
                EuclideanSpace.single j (1 : ℝ))).const_add (0, v)
        have hpt : ((0 : EuclideanSpace ℝ (Fin d)), v) +
            (0 : ℝ) • ((0 : EuclideanSpace ℝ (Fin d)),
              EuclideanSpace.single j (1 : ℝ)) = (0, v) := by simp
        have hg0' : HasFDerivAt
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              g α β (x + toUnitAddTorus p.1) p.2)
            (L α β x (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • ((0 : EuclideanSpace ℝ (Fin d)),
                EuclideanSpace.single j (1 : ℝ))))
            (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • ((0 : EuclideanSpace ℝ (Fin d)),
                EuclideanSpace.single j (1 : ℝ))) := by
          rw [hpt]; exact hg_fderiv α β hord_lt x (0, v)
        have hder := (hg0'.comp_hasDerivAt 0 hline).congr_deriv (by rw [hpt])
        refine hder.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
        simp
      rw [velDeriv_def, hd_g.deriv]
      simp only [L, add_apply, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        phaseLiftTorusProj_apply, phaseLiftVelProj_apply, toUnitAddTorus_zero, add_zero]
      simp [EuclideanSpace.single, Finset.sum_ite_eq', Finset.mem_univ]
  have hpd_eq : ∀ k : ℕ, k ≤ m →
      ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i = k →
      phasePartialDeriv α β (g 0 0) = g α β := fun k ↦ by
    induction k with
    | zero =>
      intro _ α β hm
      have hα : α = 0 := funext fun i ↦ by
        have h1 : α i ≤ ∑ r, α r :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      have hβ : β = 0 := funext fun i ↦ by
        have h1 : β i ≤ ∑ r, β r :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      subst hα hβ
      exact phasePartialDeriv_zero_zero (g 0 0)
    | succ k ih =>
      intro hk α β hm
      by_cases hα0 : ∑ i, α i = 0
      · have hβ_pos : 0 < ∑ i, β i := by omega
        obtain ⟨j, β', hβ_eq, hs⟩ := phaseMulti_decomp_right β hβ_pos
        have hm' : ∑ i, α i + ∑ i, β' i = k := by omega
        have hsm_k : IsPhaseSmooth d (∑ r, α r + ∑ r, β' r + 1 : ℕ) (g 0 0) :=
          hsm_lim.of_le (by exact_mod_cast (show ∑ r, α r + ∑ r, β' r + 1 ≤ m by omega))
        rw [hβ_eq, phasePartialDeriv_add_single_right_sharp α β' j hsm_k,
          ih (by omega) α β' hm']
        ext x v
        exact hvel_g α β' j x v (by omega)
      · obtain ⟨i, α', hα_eq, hs⟩ := phaseMulti_decomp_right α (Nat.pos_of_ne_zero hα0)
        have hm' : ∑ r, α' r + ∑ r, β r = k := by omega
        have hsm_k : IsPhaseSmooth d (∑ r, α' r + ∑ r, β r + 1 : ℕ) (g 0 0) :=
          hsm_lim.of_le (by exact_mod_cast (show ∑ r, α' r + ∑ r, β r + 1 ≤ m by omega))
        rw [hα_eq, phasePartialDeriv_add_single_left_sharp α' β i hsm_k,
          ih (by omega) α' β hm']
        ext x v
        exact htor_g α' β i x v (by omega)
  refine ⟨g 0 0, hsm_lim, fun x v ↦ ?_, fun K α β hord ε hε ↦ ?_⟩
  · simpa only [phasePartialDeriv_zero_zero] using
      hg_tend 0 0 (by simp : ∑ i : Fin d, (0 : Fin d → ℕ) i +
        ∑ i : Fin d, (0 : Fin d → ℕ) i ≤ m) x v
  · rw [hpd_eq (∑ i, α i + ∑ i, β i) hord α β rfl]
    exact hg_unif K α β hord ε hε

end LimitSmoothness

section JointDifferentiability

lemma phasePartialDeriv_lip_on_box_unif_torus {d m : ℕ} {K M_inf C_K : ℝ}
    (hM_nn : 0 ≤ M_inf) (hCK_nn : 0 ≤ C_K)
    {γ : ℝ} {b : ℝ → ℝ} {R : ℝ}
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_sol : IsGuoApproxPdeSolOn d γ b (thetaR γ R) K H)
    (h_bd : ∀ t ∈ Set.Icc (0 : ℝ) K, ∀ α' β' : Fin d → ℕ,
      ∑ i, α' i + ∑ i, β' i ≤ m + 1 →
      ∀ x w, |phasePartialDeriv α' β' (H t) x w| ≤ M_inf)
    (h_rhs : ∀ t ∈ Set.Icc (0 : ℝ) K, ∀ α β : Fin d → ℕ,
      ∑ i, α i + ∑ i, β i ≤ m →
      ∀ x, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
        |phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (H t)) x v| ≤ C_K)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ m)
    (x₀ : UnitAddTorus (Fin d)) :
    ∀ p₁ ∈ Set.Icc (0 : ℝ) K ×ˢ
        (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K),
      ∀ p₂ ∈ Set.Icc (0 : ℝ) K ×ˢ
        (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K),
      dist (phasePartialDeriv α β (H p₁.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2)
           (phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₂.2.1) p₂.2.2) ≤
        (C_K + 2 * (d : ℝ) * M_inf) * dist p₁ p₂ := by
  intro p₁ hp₁ p₂ hp₂
  have h1_t : p₁.1 ∈ Set.Icc (0 : ℝ) K := hp₁.1
  have h2_t : p₂.1 ∈ Set.Icc (0 : ℝ) K := hp₂.1
  have h1_v : p₁.2.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K := hp₁.2.2
  have ht_lip : ‖phasePartialDeriv α β (H p₁.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
      phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2‖ ≤
      C_K * ‖p₁.1 - p₂.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ phasePartialDeriv α β (H s) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2)
      (f' := fun s ↦
        phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (H s))
          (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2)
      (s := Set.Icc (0 : ℝ) K) (C := C_K)
      (fun s hs ↦ (h_sol.deriv_and_dom α β).1 s hs (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact h_rhs s hs α β hord (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 h1_v)
      (convex_Icc 0 K) h2_t h1_t
  have huv_lip : ‖phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
      phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₂.2.1) p₂.2.2‖ ≤
      (2 * (d : ℝ) * M_inf) * ‖p₁.2 - p₂.2‖ := by
    let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus q.1) q.2
    have hsm_p : IsPhaseSmooth d 1 (phasePartialDeriv α β (H p₂.1)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β ((h_sol.smooth p₂.1 h2_t).of_infty)
    have hF_diff : ∀ q ∈ (Set.univ :
        Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
        HasFDerivWithinAt F (fderiv ℝ F q) Set.univ q := fun q _ ↦
      ((hsm_p x₀).differentiable (by decide) q).hasFDerivAt.hasFDerivWithinAt
    have hF_bd : ∀ q ∈ (Set.univ :
        Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
        ‖fderiv ℝ F q‖ ≤ 2 * (d : ℝ) * M_inf := fun q _ ↦ by
      rw [fderiv_phaseLift_eq_sum hsm_p x₀ q]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖∑ i : Fin d, torusDeriv i (phasePartialDeriv α β (H p₂.1))
            (x₀ + toUnitAddTorus q.1) q.2 • phaseLiftTorusProj d i‖ ≤
          (d : ℝ) * M_inf := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin d, ‖torusDeriv i (phasePartialDeriv α β (H p₂.1))
                (x₀ + toUnitAddTorus q.1) q.2 • phaseLiftTorusProj d i‖
            ≤ ∑ _i : Fin d, M_inf := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs,
                ← phasePartialDeriv_add_single_left α β i
                  ((h_sol.smooth p₂.1 h2_t).of_infty)]
              have hord' : ∑ r : Fin d, ((α + Pi.single i (1 : ℕ) : Fin d → ℕ) r) +
                  ∑ r : Fin d, β r ≤ m + 1 := by
                simp [Pi.add_apply, Finset.sum_add_distrib]; omega
              have hder := h_bd p₂.1 h2_t _ _ hord' (x₀ + toUnitAddTorus q.1) q.2
              exact (mul_le_mul hder (norm_phaseLiftTorusProj_le d i) (norm_nonneg _)
                hM_nn).trans (by rw [mul_one])
          _ = (d : ℝ) * M_inf := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ‖∑ j : Fin d, velDeriv j (phasePartialDeriv α β (H p₂.1))
            (x₀ + toUnitAddTorus q.1) q.2 • phaseLiftVelProj d j‖ ≤
          (d : ℝ) * M_inf := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin d, ‖velDeriv j (phasePartialDeriv α β (H p₂.1))
                (x₀ + toUnitAddTorus q.1) q.2 • phaseLiftVelProj d j‖
            ≤ ∑ _j : Fin d, M_inf := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs,
                ← phasePartialDeriv_add_single_right α β j
                  ((h_sol.smooth p₂.1 h2_t).of_infty)]
              have hord' : ∑ r : Fin d, α r +
                  ∑ r : Fin d, ((β + Pi.single j (1 : ℕ) : Fin d → ℕ) r) ≤ m + 1 := by
                simp [Pi.add_apply, Finset.sum_add_distrib]; omega
              have hder := h_bd p₂.1 h2_t _ _ hord' (x₀ + toUnitAddTorus q.1) q.2
              exact (mul_le_mul hder (norm_phaseLiftVelProj_le d j) (norm_nonneg _)
                hM_nn).trans (by rw [mul_one])
          _ = (d : ℝ) * M_inf := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hF_diff hF_bd
      convex_univ (Set.mem_univ p₂.2) (Set.mem_univ p₁.2)
  have hd1 : ‖p₁.1 - p₂.1‖ ≤ dist p₁ p₂ := by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact le_max_left (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
  have hd2 : ‖p₁.2 - p₂.2‖ ≤ dist p₁ p₂ := by
    rw [← dist_eq_norm]
    exact le_max_right (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
  rw [Real.dist_eq]
  have htri : |phasePartialDeriv α β (H p₁.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
      phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₂.2.1) p₂.2.2| ≤
      ‖phasePartialDeriv α β (H p₁.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2‖ +
      ‖phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₂.2.1) p₂.2.2‖ := by
    simpa only [Real.norm_eq_abs] using by
      rw [show phasePartialDeriv α β (H p₁.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
          phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₂.2.1) p₂.2.2 =
        (phasePartialDeriv α β (H p₁.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
          phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2) +
        (phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
          phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₂.2.1) p₂.2.2) by ring]
      exact abs_add_le _ _
  have hm1 : C_K * ‖p₁.1 - p₂.1‖ ≤ C_K * dist p₁ p₂ :=
    mul_le_mul_of_nonneg_left hd1 hCK_nn
  have hm2 : (2 * (d : ℝ) * M_inf) * ‖p₁.2 - p₂.2‖ ≤
      (2 * (d : ℝ) * M_inf) * dist p₁ p₂ :=
    mul_le_mul_of_nonneg_left hd2 (by positivity)
  calc |phasePartialDeriv α β (H p₁.1) (x₀ + toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (x₀ + toUnitAddTorus p₂.2.1) p₂.2.2|
      ≤ C_K * ‖p₁.1 - p₂.1‖ + 2 * (d : ℝ) * M_inf * ‖p₁.2 - p₂.2‖ :=
        htri.trans (by linarith [ht_lip, huv_lip])
    _ ≤ C_K * dist p₁ p₂ + 2 * (d : ℝ) * M_inf * dist p₁ p₂ := by linarith [hm1, hm2]
    _ = (C_K + 2 * (d : ℝ) * M_inf) * dist p₁ p₂ := by ring

lemma joint_continuousOn_of_unif_lim {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    {hSeq : ℕ → ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_sol : ∀ n, ∀ T ≥ 0, IsGuoApproxPdeSolOn d γ b (thetaR γ (R n)) T (hSeq n))
    {M_inf : ℝ} (hM_nn : 0 ≤ M_inf)
    (h_bd : ∀ n, ∀ t ≥ 0, ∀ α' β' : Fin d → ℕ,
      ∑ i, α' i + ∑ i, β' i ≤ m + 1 →
      ∀ x w, |phasePartialDeriv α' β' (hSeq n t) x w| ≤ M_inf)
    {hLim : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_conv : ∀ K : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ t ∈ Set.Icc (0 : ℝ) K, ∀ x : UnitAddTorus (Fin d),
          ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α β (hSeq n t) x v -
             phasePartialDeriv α β (hLim t) x v| ≤ ε) :
    ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ x₀ : UnitAddTorus (Fin d),
      ContinuousOn
        (fun (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α β (hLim q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  intro α β hord x₀
  rintro ⟨t₀, u₀, v₀⟩ ⟨ht₀, _⟩
  let K : ℕ := Nat.ceil t₀ + Nat.ceil ‖v₀‖ + 1
  have ht₀K : t₀ < (K : ℝ) := by
    have := Nat.le_ceil t₀
    have : 0 ≤ (Nat.ceil ‖v₀‖ : ℝ) := Nat.cast_nonneg _
    push_cast [K]; linarith
  have hv₀K : ‖v₀‖ < (K : ℝ) := by
    have := Nat.le_ceil ‖v₀‖
    have : 0 ≤ (Nat.ceil t₀ : ℝ) := Nat.cast_nonneg _
    push_cast [K]; linarith
  let B_K : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Set.Icc (0 : ℝ) K ×ˢ (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K)
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨C_K, hCK_nn, hC_K⟩ :=
    exists_unif_guoPdeRhs_bound_on_ball (m := m) hd hγ₀ hγ₁ hb K M_inf hK_nn hM_nn
  let L_lip : ℝ := C_K + 2 * (d : ℝ) * M_inf
  have hL_nn : 0 ≤ L_lip := by dsimp [L_lip]; positivity
  have hcon_BK : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phasePartialDeriv α β (hLim q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2) B_K := by
    have hunif : TendstoUniformlyOn
        (fun n (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α β (hSeq n q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2)
        (fun q ↦ phasePartialDeriv α β (hLim q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2)
        atTop B_K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := h_conv K α β hord (ε / 2) (by linarith)
      refine eventually_atTop.mpr ⟨N₀, fun n hn q hq ↦ ?_⟩
      rw [dist_comm, Real.dist_eq]
      exact (hN₀ n hn q.1 hq.1 _ q.2.2 hq.2.2).trans_lt (by linarith)
    refine hunif.continuousOn (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
    intro q₀ hq₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L_lip + 1), div_pos hε (by linarith), fun q hq hdq ↦ ?_⟩
    have hlip := phasePartialDeriv_lip_on_box_unif_torus hM_nn hCK_nn
      (h_sol n K hK_nn) (fun t ht ↦ h_bd n t ht.1)
      (fun t ht α' β' h' x v hv ↦
        hC_K (hR n) ((h_sol n K hK_nn).smooth t ht) ((h_sol n K hK_nn).enorm_fin t ht)
          (fun α'' β'' h'' ↦ h_bd n t ht.1 α'' β'' h'') α' β' h' x v hv)
      hord x₀ q hq q₀ hq₀
    calc dist (phasePartialDeriv α β (hSeq n q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2)
              (phasePartialDeriv α β (hSeq n q₀.1) (x₀ + toUnitAddTorus q₀.2.1) q₀.2.2)
        ≤ L_lip * dist q q₀ := hlip
      _ ≤ (L_lip + 1) * dist q q₀ := by gcongr; linarith
      _ < (L_lip + 1) * (ε / (L_lip + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hmem_nhds : B_K ∈ nhdsWithin (t₀, u₀, v₀) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    let U : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      Set.Iio (K : ℝ) ×ˢ (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) K)
    have hU_open : IsOpen U := isOpen_Iio.prod (isOpen_univ.prod Metric.isOpen_ball)
    have hmemU : (t₀, u₀, v₀) ∈ U := ⟨ht₀K, ⟨Set.mem_univ _, by
      simpa [Metric.mem_ball, dist_zero_right] using hv₀K⟩⟩
    rw [mem_nhdsWithin]
    refine ⟨U, hU_open, hmemU, ?_⟩
    rintro ⟨t, u, v⟩ ⟨⟨htK, _, hvK⟩, ⟨ht0, _⟩⟩
    exact ⟨⟨ht0, htK.le⟩, ⟨Set.mem_univ _, Metric.ball_subset_closedBall hvK⟩⟩
  have hcwa := (hcon_BK (t₀, u₀, v₀) ⟨⟨ht₀, ht₀K.le⟩,
    ⟨Set.mem_univ _, Metric.ball_subset_closedBall (by
      simpa [Metric.mem_ball, dist_zero_right] using hv₀K)⟩⟩)
  exact hcwa.mono_of_mem_nhdsWithin hmem_nhds

lemma differentiableOn_Ici_prod_of_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {Dt : ℝ × E → ℝ} {Dp : ℝ × E → (E →L[ℝ] ℝ)}
    (hp : ∀ t ≥ 0, ∀ p : E, HasFDerivAt (fun q ↦ F (t, q)) (Dp (t, p)) p)
    (hp_cont : ContinuousOn Dp (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (ht : ∀ t ≥ 0, ∀ p : E, HasDerivWithinAt (fun s ↦ F (s, p)) (Dt (t, p)) (Set.Ici 0) t) :
    DifferentiableOn ℝ F (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  rintro ⟨t, p⟩ ⟨ht0, _⟩
  let L : ℝ × E →L[ℝ] ℝ :=
    (Dt (t, p) • ContinuousLinearMap.fst ℝ ℝ E) +
      (Dp (t, p)).comp (ContinuousLinearMap.snd ℝ ℝ E)
  refine HasFDerivWithinAt.differentiableWithinAt (f' := L) ?_
  rw [hasFDerivWithinAt_iff_tendsto]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont_at : ContinuousWithinAt Dp (Set.Ici (0 : ℝ) ×ˢ Set.univ) (t, p) :=
    hp_cont (t, p) ⟨ht0, Set.mem_univ p⟩
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ₁, hδ₁, hD₁⟩ := hcont_at (ε / 4) (by positivity)
  have hdt := (ht t ht0 p)
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds] at hdt
  obtain ⟨δ₂, hδ₂, hD₂⟩ := hdt (ε / 4) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨s, q⟩ ⟨hs0, _⟩ hsq_lt
  by_cases hsq_eq : (s, q) = (t, p)
  · simp [hsq_eq, hε]
  have hs_dist : dist s t < δ₁ := (le_max_left (dist s t) (dist q p)).trans_lt
    (hsq_lt.trans_le (min_le_left _ _))
  have hq_dist : dist q p < δ₁ := (le_max_right (dist s t) (dist q p)).trans_lt
    (hsq_lt.trans_le (min_le_left _ _))
  have hs_dist2 : dist s t < δ₂ := (le_max_left (dist s t) (dist q p)).trans_lt
    (hsq_lt.trans_le (min_le_right _ _))
  have hball_bd : ∀ r ∈ Metric.ball p δ₁, ‖Dp (s, r) - Dp (t, p)‖ ≤ ε / 4 := by
    intro r hr
    have hdr : dist (s, r) (t, p) < δ₁ := max_lt hs_dist hr
    have hlt_D : dist (Dp (s, r)) (Dp (t, p)) < ε / 4 :=
      hD₁ ⟨hs0, Set.mem_univ r⟩ hdr
    simpa [dist_eq_norm] using hlt_D.le
  have hg_diff : ∀ r ∈ Metric.ball p δ₁,
      HasFDerivWithinAt (fun z ↦ F (s, z) - Dp (t, p) z) (Dp (s, r) - Dp (t, p))
        (Metric.ball p δ₁) r := fun r _ ↦
    ((hp s hs0 r).sub (Dp (t, p)).hasFDerivAt).hasFDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_diff hball_bd
    (convex_ball p δ₁) (Metric.mem_ball_self hδ₁) hq_dist
  have hlin1 : (F (s, q) - Dp (t, p) q) - (F (s, p) - Dp (t, p) p) =
      F (s, q) - F (s, p) - Dp (t, p) (q - p) := by
    rw [map_sub]; ring
  rw [hlin1] at hmv
  have htime : ‖F (s, p) - F (t, p) - (s - t) * Dt (t, p)‖ ≤ (ε / 4) * ‖s - t‖ := by
    by_cases hst : s = t
    · subst hst; simp
    · have hst_pos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst)
      have hlt := hD₂ hs0 hs_dist2
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity), smul_eq_mul] at hlt
      exact ((inv_mul_lt_iff₀ hst_pos).mp hlt).le.trans_eq (mul_comm _ _)
  have hsplit : F (s, q) - F (t, p) - L ((s, q) - (t, p)) =
      (F (s, q) - F (s, p) - Dp (t, p) (q - p)) +
      (F (s, p) - F (t, p) - (s - t) * Dt (t, p)) := by
    simp [L]
    ring
  have hnorm_sum : ‖F (s, q) - F (t, p) - L ((s, q) - (t, p))‖ ≤
      (ε / 2) * ‖(s, q) - (t, p)‖ := by
    rw [hsplit]
    have hst_le : ‖s - t‖ ≤ ‖(s, q) - (t, p)‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact le_max_left (dist s t) (dist q p)
    have hqp_le : ‖q - p‖ ≤ ‖(s, q) - (t, p)‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact le_max_right (dist s t) (dist q p)
    calc ‖(F (s, q) - F (s, p) - Dp (t, p) (q - p)) +
          (F (s, p) - F (t, p) - (s - t) * Dt (t, p))‖
        ≤ ‖F (s, q) - F (s, p) - Dp (t, p) (q - p)‖ +
          ‖F (s, p) - F (t, p) - (s - t) * Dt (t, p)‖ := norm_add_le _ _
      _ ≤ (ε / 4) * ‖q - p‖ + (ε / 4) * ‖s - t‖ := add_le_add hmv htime
      _ ≤ (ε / 4) * ‖(s, q) - (t, p)‖ + (ε / 4) * ‖(s, q) - (t, p)‖ := by
          gcongr
      _ = (ε / 2) * ‖(s, q) - (t, p)‖ := by ring
  have hpos_sq : 0 < ‖(s, q) - (t, p)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsq_eq)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  calc ‖(s, q) - (t, p)‖⁻¹ * ‖F (s, q) - F (t, p) - L ((s, q) - (t, p))‖
      ≤ ‖(s, q) - (t, p)‖⁻¹ * ((ε / 2) * ‖(s, q) - (t, p)‖) := by gcongr
    _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hpos_sq.ne', mul_one]
    _ < ε := half_lt_self hε

end JointDifferentiability

end MeasureTheory
