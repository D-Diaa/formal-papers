/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoApproxLocal
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Inhomogeneous Duhamel Estimates and Weighted Operator Bounds

1. Inhomogeneous transport-damping Duhamel operator `guoDuhamel`, smoothness and derivative
   commutation (`isPhaseSmooth_guoDuhamel`, `phasePartialDeriv_guoDuhamel_eq`,
   `hasDerivWithinAt_phasePartialDeriv_guoDuhamel`), and weighted `L^2` / `L^2_ν` Duhamel
   estimates (`duhamel_nuInv_est`, `duhamel_l2_est`).
2. Phase-space finite-rank split of `guoLinearK` (`exists_phase_guoLinearK_finrank_split`),
   multi-derivative commutator `L_K` bounds, and tame `L^2` bounds for `Γ_{θ_R}`.
3. Weighted `H^k_μ` Duhamel step bounds for `k = N` and inductive `m ≥ N + 1`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section InhomogeneousDuhamel

variable {d : ℕ}

/-- Inhomogeneous transport-damping Duhamel operator:
`guoDuhamel d γ b F t x v = ∫ s in (0 : ℝ)..t, guoS d γ b (t - s) (F s) x v`. -/
noncomputable def guoDuhamel (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..t, guoS d γ b (t - s) (F s) x v

lemma guoDuhamel_def (γ : ℝ) (b : ℝ → ℝ)
    (F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoDuhamel d γ b F t x v = ∫ s in (0 : ℝ)..t, guoS d γ b (t - s) (F s) x v := rfl

@[simp]
lemma guoDuhamel_zero (γ : ℝ) (b : ℝ → ℝ)
    (F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoDuhamel d γ b F 0 x v = 0 := by
  simp [guoDuhamel]

/-- Smoothness and joint spacetime derivative continuity predicate for Duhamel forcing on `[0, T]`.
-/
structure IsDuhamelForcing (d : ℕ) (T : ℝ)
    (F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  smooth : ∀ s ∈ Set.Icc (0 : ℝ) T, IsPhaseSmooth d ∞ (F s)
  cont_deriv : ∀ α β : Fin d → ℕ,
    Continuous (fun p : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv α β (F p.1.1) p.2.1 p.2.2)

lemma IsDuhamelForcing.const_mul {T : ℝ} (c : ℝ)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (fun s x v ↦ c * F s x v) where
  smooth s hs := (hF.smooth s hs).const_mul c
  cont_deriv α β := by
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun x v ↦ c * F p.1.1 x v) p.2.1 p.2.2) =
        fun p ↦ c * phasePartialDeriv α β (F p.1.1) p.2.1 p.2.2 := by
      ext p
      exact congrFun (congrFun (phasePartialDeriv_const_mul c α β (F p.1.1)) p.2.1) p.2.2
    rw [heq]
    exact continuous_const.mul (hF.cont_deriv α β)

lemma IsDuhamelForcing.add {T : ℝ}
    {F G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) (hG : IsDuhamelForcing d T G) :
    IsDuhamelForcing d T (fun s x v ↦ F s x v + G s x v) where
  smooth s hs := (hF.smooth s hs).add (hG.smooth s hs)
  cont_deriv α β := by
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun x v ↦ F p.1.1 x v + G p.1.1 x v) p.2.1 p.2.2) =
        fun p ↦ phasePartialDeriv α β (F p.1.1) p.2.1 p.2.2 +
          phasePartialDeriv α β (G p.1.1) p.2.1 p.2.2 := by
      ext p
      exact congrFun (congrFun (phasePartialDeriv_add α β
        ((hF.smooth p.1.1 p.1.2).of_infty) ((hG.smooth p.1.1 p.1.2).of_infty)) p.2.1) p.2.2
    rw [heq]
    exact (hF.cont_deriv α β).add (hG.cont_deriv α β)

lemma IsDuhamelForcing.sub {T : ℝ}
    {F G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) (hG : IsDuhamelForcing d T G) :
    IsDuhamelForcing d T (fun s x v ↦ F s x v - G s x v) where
  smooth s hs := (hF.smooth s hs).sub (hG.smooth s hs)
  cont_deriv α β := by
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun x v ↦ F p.1.1 x v - G p.1.1 x v) p.2.1 p.2.2) =
        fun p ↦ phasePartialDeriv α β (F p.1.1) p.2.1 p.2.2 -
          phasePartialDeriv α β (G p.1.1) p.2.1 p.2.2 := by
      ext p
      exact congrFun (congrFun (phasePartialDeriv_sub α β
        ((hF.smooth p.1.1 p.1.2).of_infty) ((hG.smooth p.1.1 p.1.2).of_infty)) p.2.1) p.2.2
    rw [heq]
    exact (hF.cont_deriv α β).sub (hG.cont_deriv α β)

lemma IsPhaseSmooth.neg {k : WithTop ℕ∞}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d k h) :
    IsPhaseSmooth d k (fun x v ↦ -h x v) := fun x₀ ↦ (hh x₀).neg

lemma phasePartialDeriv_neg (α β : Fin d → ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv α β (fun x v ↦ -h x v) =
      fun x v ↦ -phasePartialDeriv α β h x v := by
  have heq : (fun x v ↦ -h x v) = (-1 : ℝ) • h := by
    ext x v; simp
  rw [heq, phasePartialDeriv_const_mul]
  ext x v; simp

lemma IsDuhamelForcing.neg {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (fun s x v ↦ -F s x v) where
  smooth s hs := fun x₀ ↦ ((hF.smooth s hs) x₀).neg
  cont_deriv α β := by
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun x v ↦ -F p.1.1 x v) p.2.1 p.2.2) =
        fun p ↦ -phasePartialDeriv α β (F p.1.1) p.2.1 p.2.2 := by
      ext p
      exact congrFun (congrFun (phasePartialDeriv_neg α β (F p.1.1)) p.2.1) p.2.2
    rw [heq]
    exact (hF.cont_deriv α β).neg

lemma isDuhamelForcing_phasePartialDeriv {T : ℝ} (α β : Fin d → ℕ)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (fun s x v ↦ phasePartialDeriv α β (F s) x v) where
  smooth s hs := fun x₀ ↦ contDiff_infty.mpr fun n ↦
    IsPhaseSmooth.phasePartialDeriv_smooth (k := n) α β (hF.smooth s hs).of_infty x₀
  cont_deriv α' β' := by
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α' β' (phasePartialDeriv α β (F p.1.1)) p.2.1 p.2.2) =
        fun p ↦ phasePartialDeriv (α' + α) (β' + β) (F p.1.1) p.2.1 p.2.2 := by
      ext p
      exact congrFun (congrFun (phasePartialDeriv_comp_phasePartialDeriv α' β' α β
        ((hF.smooth p.1.1 p.1.2).of_infty)) p.2.1) p.2.2
    rw [heq]
    exact hF.cont_deriv (α' + α) (β' + β)

lemma isDuhamelForcing_torusDeriv {T : ℝ} (i : Fin d)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (fun s ↦ torusDeriv i (F s)) := by
  have heq : (fun s ↦ torusDeriv i (F s)) =
      fun s x v ↦ phasePartialDeriv (Pi.single i 1) 0 (F s) x v := by
    ext s x v; exact (congrFun (congrFun (phasePartialDeriv_single_left i (F s)) x) v).symm
  rw [heq]
  exact isDuhamelForcing_phasePartialDeriv (Pi.single i 1) 0 hF

lemma isDuhamelForcing_velDeriv {T : ℝ} (j : Fin d)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (fun s ↦ velDeriv j (F s)) := by
  have heq : (fun s ↦ velDeriv j (F s)) =
      fun s x v ↦ phasePartialDeriv 0 (Pi.single j 1) (F s) x v := by
    ext s x v; exact (congrFun (congrFun (phasePartialDeriv_single_right j (F s)) x) v).symm
  rw [heq]
  exact isDuhamelForcing_phasePartialDeriv 0 (Pi.single j 1) hF

lemma isDuhamelForcing_transportOp {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (fun s ↦ transportOp (F s)) := by
  have hterm : ∀ i : Fin d,
      IsDuhamelForcing d T (fun s x v ↦ v i * torusDeriv i (F s) x v) := fun i ↦ by
    refine ⟨fun s hs ↦
      (IsPhaseSmooth.coord_proj i).mul ((isDuhamelForcing_torusDeriv i hF).smooth s hs),
      fun α β ↦ ?_⟩
    have hmul : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun x v ↦ v i * torusDeriv i (F p.1.1) x v)
          p.2.1 p.2.2) =
        fun p ↦ (β i : ℝ) *
            phasePartialDeriv α (fun k ↦ if k = i then β k - 1 else β k)
              (torusDeriv i (F p.1.1)) p.2.1 p.2.2 +
          p.2.2 i * phasePartialDeriv α β (torusDeriv i (F p.1.1)) p.2.1 p.2.2 := by
      ext p
      exact congrFun (congrFun (phasePartialDeriv_mul_coord α β i
        (((isDuhamelForcing_torusDeriv i hF).smooth p.1.1 p.1.2).of_infty)) p.2.1) p.2.2
    rw [hmul]
    have hcoord : Continuous (fun p : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ p.2.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd.snd
    exact (continuous_const.mul ((isDuhamelForcing_torusDeriv i hF).cont_deriv α
      (fun k ↦ if k = i then β k - 1 else β k))).add
      (hcoord.mul ((isDuhamelForcing_torusDeriv i hF).cont_deriv α β))
  have heq : (fun s x v ↦ transportOp (F s) x v) =
      fun s x v ↦ ∑ i ∈ (Finset.univ : Finset (Fin d)), v i * torusDeriv i (F s) x v := by
    ext s x v; simp [transportOp_def]
  rw [heq]
  clear heq
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty =>
    refine ⟨fun _ _ _ ↦ contDiff_const, fun α β ↦ ?_⟩
    simp only [Finset.sum_empty]
    have hz : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun (_ : UnitAddTorus (Fin d))
          (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ)) p.2.1 p.2.2) = fun _ ↦ 0 := by
      ext p
      let oneFn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun _ _ ↦ (1 : ℝ)
      have hconst0 :
          (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ)) =
          (0 : ℝ) • oneFn := by ext x v; simp [oneFn]
      have hdm :=
        congrFun (congrFun (phasePartialDeriv_const_mul (0 : ℝ) α β oneFn) p.2.1) p.2.2
      rw [hconst0, hdm]
      simp
    rw [hz]; exact continuous_const
  | @insert a s ha ih =>
    have heq2 : (fun t x v ↦ ∑ i ∈ insert a s, v i * torusDeriv i (F t) x v) =
        fun t x v ↦ v a * torusDeriv a (F t) x v +
          ∑ i ∈ s, v i * torusDeriv i (F t) x v := by
      ext t x v; simp [Finset.sum_insert ha]
    rw [heq2]
    exact (hterm a).add ih

lemma IsDuhamelForcing.velFun_mul {T : ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (fun s x v ↦ w v * F s x v) where
  smooth s hs :=
    have hw_sm : IsPhaseSmooth d ∞ (fun _ v ↦ w v) := fun _ ↦ hw.comp contDiff_snd
    hw_sm.mul (hF.smooth s hs)
  cont_deriv α β := by
    obtain ⟨S, c, _, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α β
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun x v ↦ w v * F p.1.1 x v) p.2.1 p.2.2) =
        fun p ↦ w p.2.2 * phasePartialDeriv α β (F p.1.1) p.2.1 p.2.2 +
          ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 w p.2.2 *
            phasePartialDeriv α q.2 (F p.1.1) p.2.1 p.2.2 := by
      ext p
      exact hS_eq (g := w) (h := F p.1.1) hw (hF.smooth p.1.1 p.1.2) p.2.1 p.2.2
    rw [heq]
    have htop : Continuous (fun p : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        w p.2.2 * phasePartialDeriv α β (F p.1.1) p.2.1 p.2.2) :=
      (hw.continuous.comp continuous_snd.snd).mul (hF.cont_deriv α β)
    have hsum : Continuous (fun p : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 w p.2.2 *
          phasePartialDeriv α q.2 (F p.1.1) p.2.1 p.2.2) := by
      refine continuous_finset_sum_diff S fun q _ ↦ ?_
      have hwq : ContDiff ℝ (0 + ∑ i, q.1 i : ℕ) w := hw.of_le (by simp)
      exact (continuous_const.mul
        ((contDiff_velOnlyMultiDeriv q.1 hwq).continuous.comp continuous_snd.snd)).mul
        (hF.cont_deriv α q.2)
    exact htop.add hsum

lemma continuous_velOnlyMultiDeriv_exp_neg_mul_nu {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ) (q : Fin d → ℕ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      velOnlyMultiDeriv q (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2) := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        velOnlyMultiDeriv α (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2) from
    h (∑ i, q i) q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · intro α hα
      have hα0 : α = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
      subst hα0
      have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          velOnlyMultiDeriv (0 : Fin d → ℕ)
            (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2) =
          fun p ↦ Real.exp (-p.1 * guoCollisionFreq d γ b p.2) := by
        ext p; rw [velOnlyMultiDeriv_zero]
      rw [heq]
      exact Real.continuous_exp.comp
        ((continuous_fst.neg).mul
          ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp continuous_snd))
    · intro α hα
      obtain ⟨j, α', hα_eq, hsum'⟩ := exists_split_multiIndex hα
      obtain ⟨S, c, hS_lt, hS_eq⟩ := exists_leibniz_velOnlyMultiDeriv_mul d α'
      have hE_cd : ∀ s : ℝ, ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-s * guoCollisionFreq d γ b w)) :=
        fun s ↦ contDiff_exp_neg_mul_nu hγ₀ hγ₁ b s
      have hdv_eq : velOnlyDeriv j (guoCollisionFreq d γ b) =
          velOnlyMultiDeriv (Pi.single j 1) (guoCollisionFreq d γ b) := by
        rw [← zero_add (Pi.single j 1),
          ← velOnlyMultiDeriv_velOnlyDeriv 0 j (contDiff_guoCollisionFreq hγ₀ hγ₁ b),
          velOnlyMultiDeriv_zero]
      have hf_cd : ∀ s : ℝ, ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin d) ↦
            -s * velOnlyDeriv j (guoCollisionFreq d γ b) w) :=
        fun s ↦ contDiff_const.mul (contDiff_infty.mpr fun m ↦ by
          rw [hdv_eq]
          exact contDiff_velOnlyMultiDeriv (Pi.single j 1)
            ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le (by simp)))
      have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          velOnlyMultiDeriv α (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2) =
          fun p ↦ (-p.1 * velOnlyMultiDeriv (Pi.single j 1) (guoCollisionFreq d γ b) p.2) *
            velOnlyMultiDeriv α' (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2 +
            ∑ r ∈ S, c r * (-p.1 *
              velOnlyMultiDeriv (r.1 + Pi.single j 1) (guoCollisionFreq d γ b) p.2) *
              velOnlyMultiDeriv r.2
                (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2 := by
        ext p
        rw [hα_eq, ← velOnlyMultiDeriv_velOnlyDeriv α' j (hE_cd p.1)]
        have hcongr : velOnlyMultiDeriv α' (velOnlyDeriv j
            (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w))) p.2 =
            velOnlyMultiDeriv α' (fun w ↦
              (-p.1 * velOnlyDeriv j (guoCollisionFreq d γ b) w) *
                Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2 := by
          congr 1; ext w; exact velOnlyDeriv_exp_neg_mul_nu hγ₀ hγ₁ b p.1 j w
        rw [hcongr, hS_eq (hf_cd p.1) (hE_cd p.1) p.2]
        congr 1
        · rw [hdv_eq]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hnu_eq : velOnlyMultiDeriv r.1 (velOnlyDeriv j (guoCollisionFreq d γ b)) =
              velOnlyMultiDeriv (r.1 + Pi.single j 1) (guoCollisionFreq d γ b) :=
            velOnlyMultiDeriv_velOnlyDeriv r.1 j (contDiff_guoCollisionFreq hγ₀ hγ₁ b)
          have hm_eq : velOnlyMultiDeriv r.1
              (fun w ↦ -p.1 * velOnlyDeriv j (guoCollisionFreq d γ b) w) p.2 =
              -p.1 * velOnlyMultiDeriv (r.1 + Pi.single j 1) (guoCollisionFreq d γ b) p.2 := by
            have hcm : velOnlyMultiDeriv r.1
                (fun w ↦ -p.1 * velOnlyDeriv j (guoCollisionFreq d γ b) w) =
                fun w ↦
                  -p.1 * velOnlyMultiDeriv r.1 (velOnlyDeriv j (guoCollisionFreq d γ b)) w := by
              ext w
              exact congrFun (velOnlyMultiDeriv_const_mul (-p.1) r.1
                (velOnlyDeriv j (guoCollisionFreq d γ b))) w
            rw [congrFun hcm p.2, hnu_eq]
          rw [hm_eq]
      rw [heq]
      have hnu_cont : ∀ β : Fin d → ℕ,
          Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            velOnlyMultiDeriv β (guoCollisionFreq d γ b) p.2) := fun β ↦ by
        have hcd : ContDiff ℝ (0 + ∑ i, β i : ℕ) (guoCollisionFreq d γ b) :=
          (contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le (by simp)
        exact (contDiff_velOnlyMultiDeriv β hcd).continuous.comp continuous_snd
      have htop : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (-p.1 * velOnlyMultiDeriv (Pi.single j 1) (guoCollisionFreq d γ b) p.2) *
            velOnlyMultiDeriv α' (fun w ↦ Real.exp (-p.1 * guoCollisionFreq d γ b w)) p.2) :=
        ((continuous_fst.neg).mul (hnu_cont (Pi.single j 1))).mul
          (ih n (Nat.lt_succ_self n) α' hsum')
      refine htop.add (continuous_finset_sum_diff S fun r hr ↦ ?_)
      have hlt : ∑ i, r.2 i < n + 1 := ((hS_lt r hr).trans_eq hsum').trans (Nat.lt_succ_self n)
      exact (continuous_const.mul ((continuous_fst.neg).mul
        (hnu_cont (r.1 + Pi.single j 1)))).mul (ih (∑ i, r.2 i) hlt r.2 rfl)

lemma IsDuhamelForcing.guoS_param {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    ∀ α β : Fin d → ℕ,
      Continuous (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (guoS d γ b (p.1.1.1 - p.1.2.1) (F p.1.2.1))
          p.2.1 p.2.2) := by
  intro α β
  obtain ⟨LT, hLT_prop, hLT_eq⟩ := phasePartialDeriv_guoS_split (d := d) hγ₀ hγ₁ b α β
  have hsh_cont : ∀ α' β' : Fin d → ℕ,
      Continuous (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phaseShiftFlow (p.1.1.1 - p.1.2.1) (phasePartialDeriv α' β' (F p.1.2.1))
          p.2.1 p.2.2) := fun α' β' ↦ by
    have hmap : Continuous (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (p.1.2, (p.2.1 - toUnitAddTorus ((p.1.1.1 - p.1.2.1) • p.2.2), p.2.2))) := by
      refine continuous_fst.snd.prodMk ?_
      refine (continuous_snd.fst.sub (continuous_toUnitAddTorus.comp ?_)).prodMk
        continuous_snd.snd
      exact ((continuous_subtype_val.comp continuous_fst.fst).sub
        (continuous_subtype_val.comp continuous_fst.snd)).smul continuous_snd.snd
    have heq_sh : (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phaseShiftFlow (p.1.1.1 - p.1.2.1) (phasePartialDeriv α' β' (F p.1.2.1))
          p.2.1 p.2.2) =
        (fun q : Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α' β' (F q.1.1) q.2.1 q.2.2) ∘
          fun p ↦ (p.1.2, (p.2.1 - toUnitAddTorus ((p.1.1.1 - p.1.2.1) • p.2.2), p.2.2)) := by
      ext p; rfl
    rw [heq_sh]
    exact (hF.cont_deriv α' β').comp hmap
  have hexp_cont : ∀ q : Fin d → ℕ,
      Continuous (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        velOnlyMultiDeriv q (fun w ↦ Real.exp (-(p.1.1.1 - p.1.2.1) *
          guoCollisionFreq d γ b w)) p.2.2) := fun q ↦ by
    have hmap : Continuous (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (p.1.1.1 - p.1.2.1, p.2.2)) :=
      ((continuous_subtype_val.comp continuous_fst.fst).sub
        (continuous_subtype_val.comp continuous_fst.snd)).prodMk continuous_snd.snd
    exact (continuous_velOnlyMultiDeriv_exp_neg_mul_nu hγ₀ hγ₁ b q).comp hmap
  have heq_all : (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv α β (guoS d γ b (p.1.1.1 - p.1.2.1) (F p.1.2.1))
        p.2.1 p.2.2) =
      fun p ↦ Real.exp (-(p.1.1.1 - p.1.2.1) * guoCollisionFreq d γ b p.2.2) *
          phaseShiftFlow (p.1.1.1 - p.1.2.1)
            (phasePartialDeriv α β (F p.1.2.1)) p.2.1 p.2.2 +
        (LT.map fun q ↦ q.2.2.2.2 * (p.1.1.1 - p.1.2.1) ^ q.2.1 *
          velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-(p.1.1.1 - p.1.2.1) *
            guoCollisionFreq d γ b w)) p.2.2 *
          phaseShiftFlow (p.1.1.1 - p.1.2.1)
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F p.1.2.1)) p.2.1 p.2.2).sum := by
    ext p
    exact hLT_eq (p.1.1.1 - p.1.2.1) (hF.smooth p.1.2.1 p.1.2.2) p.2.1 p.2.2
  rw [heq_all]
  have hE0 := hexp_cont 0
  simp only [velOnlyMultiDeriv_zero] at hE0
  refine (hE0.mul (hsh_cont α β)).add ?_
  clear hLT_prop hLT_eq heq_all
  induction LT with
  | nil => simp [continuous_const]
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add ?_ ih
    have hτ : Continuous (fun p : (Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        q.2.2.2.2 * (p.1.1.1 - p.1.2.1) ^ q.2.1) :=
      continuous_const.mul (((continuous_subtype_val.comp continuous_fst.fst).sub
        (continuous_subtype_val.comp continuous_fst.snd)).pow q.2.1)
    exact ((hτ.mul (hexp_cont q.1)).mul (hsh_cont q.2.2.1 q.2.2.2.1))

private noncomputable def phaseCoordCLM1 (d : ℕ) (i : Fin d) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))

private noncomputable def phaseCoordCLM2 (d : ℕ) (j : Fin d) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))

private lemma phaseCoordCLM1_apply (d : ℕ) (i : Fin d)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseCoordCLM1 d i p = p.1 i := rfl

private lemma phaseCoordCLM2_apply (d : ℕ) (j : Fin d)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseCoordCLM2 d j p = p.2 j := rfl

private lemma exists_bound_closedBall_Icc {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (p₀ : E) {T : ℝ} (hT : 0 ≤ T)
    {G : E → ℝ → ℝ}
    (hG : Continuous (fun q : Set.Icc (0 : ℝ) T × E ↦ G q.2 q.1.1)) :
    ∃ B : ℝ, ∀ p ∈ Metric.ball p₀ 1, ∀ s ∈ Set.Icc (0 : ℝ) T, G p s ≤ B := by
  let K : Set (E × ℝ) := Metric.closedBall p₀ 1 ×ˢ Set.Icc 0 T
  have hk : IsCompact K := (isCompact_closedBall p₀ 1).prod isCompact_Icc
  have hfc : ContinuousOn (fun q : E × ℝ ↦ G q.1 q.2) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun q : { x // x ∈ K } ↦
        ((⟨q.1.2, q.2.2⟩ : Set.Icc 0 T), q.1.1)) :=
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
        (fun q ↦ q.2.2)).prodMk (continuous_fst.comp continuous_subtype_val)
    exact hG.comp hmap
  have hne : K.Nonempty :=
    ⟨(p₀, 0), ⟨Metric.mem_closedBall_self zero_le_one, Set.left_mem_Icc.mpr hT⟩⟩
  obtain ⟨q0, _, hmax⟩ := hk.exists_isMaxOn hne hfc
  exact ⟨G q0.1 q0.2, fun p hp s hs ↦
    hmax (a := (p, s)) ⟨Metric.ball_subset_closedBall hp, hs⟩⟩

private lemma continuous_finset_sum_clm {X M ι : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_phase_slice {T : ℝ}
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsDuhamelForcing d T H) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (x₀ : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      H s (x₀ + toUnitAddTorus q.1) q.2)
      (∑ i : Fin d, torusDeriv i (H s) (x₀ + toUnitAddTorus p.1) p.2 • phaseCoordCLM1 d i +
        ∑ j : Fin d, velDeriv j (H s) (x₀ + toUnitAddTorus p.1) p.2 • phaseCoordCLM2 d j)
      p := by
  have hfd := ((hH.smooth s hs x₀).differentiable (by simp) p).hasFDerivAt
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv_sum : v = (∑ i : Fin d, v.1 i • (EuclideanSpace.single i (1 : ℝ), 0)) +
      ∑ j : Fin d, v.2 j • (0, EuclideanSpace.single j (1 : ℝ)) := by
    ext k
    · simp [Prod.fst_add, Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_add, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [hv_sum]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, add_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    phaseCoordCLM1_apply, phaseCoordCLM2_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 := ((hH.smooth s hs).of_infty).hasDerivAt_torus i (x₀ + toUnitAddTorus p.1) p.2 0
    simp only [zero_smul, toUnitAddTorus_zero, add_zero] at h0
    have hd_i : HasDerivAt (fun r : ℝ ↦
        H s (x₀ + toUnitAddTorus (p.1 + r • EuclideanSpace.single i 1)) p.2)
        (torusDeriv i (H s) (x₀ + toUnitAddTorus p.1) p.2) 0 := by
      refine h0.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
      dsimp only
      rw [toUnitAddTorus_add, add_assoc]
    have hl_i : HasDerivAt (fun r : ℝ ↦
        p + r • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
        (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).const_add p
    have hfd_i : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H s (x₀ + toUnitAddTorus q.1) q.2)
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H s (x₀ + toUnitAddTorus q.1) q.2) p)
        (p + (0 : ℝ) •
          (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) := by
      simpa using hfd
    have hcomp : HasDerivAt (fun r : ℝ ↦
        H s (x₀ + toUnitAddTorus (p.1 + r • EuclideanSpace.single i 1)) p.2)
        ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H s (x₀ + toUnitAddTorus q.1) q.2) p)
          (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) 0 := by
      refine (hfd_i.comp_hasDerivAt 0 hl_i).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
      simp only [Function.comp_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_zero, add_zero]
    rw [← hcomp.deriv, hd_i.deriv]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 := ((hH.smooth s hs).of_infty).hasDerivAt_vel j (x₀ + toUnitAddTorus p.1) p.2 0
    simp only [zero_smul, add_zero] at h0
    have hl_j : HasDerivAt (fun r : ℝ ↦
        p + r • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)))
        ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))).const_add p
    have hfd_j : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H s (x₀ + toUnitAddTorus q.1) q.2)
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H s (x₀ + toUnitAddTorus q.1) q.2) p)
        (p + (0 : ℝ) •
          ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) := by
      simpa using hfd
    have hcomp : HasDerivAt (fun r : ℝ ↦
        H s (x₀ + toUnitAddTorus p.1) (p.2 + r • EuclideanSpace.single j 1))
        ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H s (x₀ + toUnitAddTorus q.1) q.2) p)
          ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) 0 := by
      refine (hfd_j.comp_hasDerivAt 0 hl_j).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
      simp only [Function.comp_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_zero, add_zero]
    rw [← hcomp.deriv, h0.deriv]; ring

private lemma hasFDerivAt_intervalIntegral_duhamel {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsDuhamelForcing d T H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x₀ : UnitAddTorus (Fin d))
    (p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ s in (0 : ℝ)..t, H s (x₀ + toUnitAddTorus p.1) p.2)
      (∑ i : Fin d, (∫ s in (0 : ℝ)..t,
          torusDeriv i (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2) • phaseCoordCLM1 d i +
        ∑ j : Fin d, (∫ s in (0 : ℝ)..t,
          velDeriv j (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2) • phaseCoordCLM2 d j) p₀ := by
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ :=
    fun p s ↦ H s (x₀ + toUnitAddTorus p.1) p.2
  let F' : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    fun p s ↦
      ∑ i : Fin d, torusDeriv i (H s) (x₀ + toUnitAddTorus p.1) p.2 • phaseCoordCLM1 d i +
      ∑ j : Fin d, velDeriv j (H s) (x₀ + toUnitAddTorus p.1) p.2 • phaseCoordCLM2 d j
  have hmap_base : Continuous (fun q : Set.Icc (0 : ℝ) T ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (q.1, (x₀ + toUnitAddTorus q.2.1, q.2.2))) :=
    continuous_fst.prodMk
      ((continuous_const.add (continuous_toUnitAddTorus.comp continuous_snd.fst)).prodMk
        continuous_snd.snd)
  have hc0 : Continuous (fun q : Set.Icc (0 : ℝ) T ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F q.2 q.1.1) := by
    have h0 := hH.cont_deriv 0 0
    simp only [phasePartialDeriv_zero_zero] at h0
    exact h0.comp hmap_base
  have hc' : Continuous (fun q : Set.Icc (0 : ℝ) T ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F' q.2 q.1.1) := by
    dsimp only [F']
    refine (continuous_finset_sum_clm (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_).add
      (continuous_finset_sum_clm (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_)
    · have hti := (isDuhamelForcing_torusDeriv i hH).cont_deriv 0 0
      simp only [phasePartialDeriv_zero_zero] at hti
      exact (hti.comp hmap_base).smul continuous_const
    · have hvj := (isDuhamelForcing_velDeriv j hH).cont_deriv 0 0
      simp only [phasePartialDeriv_zero_zero] at hvj
      exact (hvj.comp hmap_base).smul continuous_const
  obtain ⟨B, hB⟩ := exists_bound_closedBall_Icc p₀ hT (G := fun p s ↦ ‖F' p s‖) hc'.norm
  have hF_meas : ∀ᶠ p in 𝓝 p₀,
      AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc 0 t)) := by
    filter_upwards with p
    have hcp : Continuous (fun s : Set.Icc (0 : ℝ) t ↦ F p s.1) := by
      have hm : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
          ((⟨s.1, ⟨s.2.1, s.2.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T), p)) :=
        (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
      exact hc0.comp hm
    rw [Set.uIoc_of_le ht.1]
    exact ((continuousOn_iff_continuous_domRestrict.mpr hcp).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F p₀) volume 0 t := by
    have hcp : Continuous (fun s : Set.Icc (0 : ℝ) t ↦ F p₀ s.1) := by
      have hm : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
          ((⟨s.1, ⟨s.2.1, s.2.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T), p₀)) :=
        (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
      exact hc0.comp hm
    exact (continuousOn_iff_continuous_domRestrict.mpr hcp).intervalIntegrable_of_Icc ht.1
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Set.uIoc 0 t)) := by
    have hcp : Continuous (fun s : Set.Icc (0 : ℝ) t ↦ F' p₀ s.1) := by
      dsimp only [F']
      refine (continuous_finset_sum_clm (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_).add
        (continuous_finset_sum_clm (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_)
      · have hti := (isDuhamelForcing_torusDeriv i hH).cont_deriv 0 0
        simp only [phasePartialDeriv_zero_zero] at hti
        have hm : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
            ((⟨s.1, ⟨s.2.1, s.2.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T),
              (x₀ + toUnitAddTorus p₀.1, p₀.2))) :=
          (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
        exact (hti.comp hm).smul continuous_const
      · have hvj := (isDuhamelForcing_velDeriv j hH).cont_deriv 0 0
        simp only [phasePartialDeriv_zero_zero] at hvj
        have hm : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
            ((⟨s.1, ⟨s.2.1, s.2.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T),
              (x₀ + toUnitAddTorus p₀.1, p₀.2))) :=
          (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
        exact (hvj.comp hm).smul continuous_const
    rw [Set.uIoc_of_le ht.1]
    exact ((continuousOn_iff_continuous_domRestrict.mpr hcp).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound_le : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      ∀ p ∈ Metric.ball p₀ 1, ‖F' p s‖ ≤ B := by
    rw [Set.uIoc_of_le ht.1]
    exact .of_forall fun s hs p hp ↦ hB p hp s ⟨hs.1.le, hs.2.trans ht.2⟩
  have hdiff_pt : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      ∀ p ∈ Metric.ball p₀ 1, HasFDerivAt (fun q ↦ F q s) (F' p s) p := by
    rw [Set.uIoc_of_le ht.1]
    exact .of_forall fun s hs p _ ↦
      hasFDerivAt_phase_slice hH ⟨hs.1.le, hs.2.trans ht.2⟩ x₀ p
  have hres := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds p₀ zero_lt_one) hF_meas hF_int hF'_meas hbound_le
    intervalIntegrable_const hdiff_pt
  have hint_eq : (∫ s in (0 : ℝ)..t, F' p₀ s) =
      ∑ i : Fin d, (∫ s in (0 : ℝ)..t,
        torusDeriv i (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2) • phaseCoordCLM1 d i +
      ∑ j : Fin d, (∫ s in (0 : ℝ)..t,
        velDeriv j (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2) • phaseCoordCLM2 d j := by
    have hti_ii : ∀ i : Fin d, IntervalIntegrable (fun s ↦
        torusDeriv i (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM1 d i)
        volume 0 t :=
      fun i ↦ by
        have hcp : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
            torusDeriv i (H s.1) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM1 d i) := by
          have hti := (isDuhamelForcing_torusDeriv i hH).cont_deriv 0 0
          simp only [phasePartialDeriv_zero_zero] at hti
          have hm : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
              ((⟨s.1, ⟨s.2.1, s.2.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T),
                (x₀ + toUnitAddTorus p₀.1, p₀.2))) :=
            (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
          exact (hti.comp hm).smul continuous_const
        exact (continuousOn_iff_continuous_domRestrict.mpr hcp).intervalIntegrable_of_Icc ht.1
    have hvj_ii : ∀ j : Fin d, IntervalIntegrable (fun s ↦
        velDeriv j (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM2 d j) volume 0 t :=
      fun j ↦ by
        have hcp : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
            velDeriv j (H s.1) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM2 d j) := by
          have hvj := (isDuhamelForcing_velDeriv j hH).cont_deriv 0 0
          simp only [phasePartialDeriv_zero_zero] at hvj
          have hm : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
              ((⟨s.1, ⟨s.2.1, s.2.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T),
                (x₀ + toUnitAddTorus p₀.1, p₀.2))) :=
            (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
          exact (hvj.comp hm).smul continuous_const
        exact (continuousOn_iff_continuous_domRestrict.mpr hcp).intervalIntegrable_of_Icc ht.1
    have hs1 : IntervalIntegrable (fun s ↦ ∑ i : Fin d,
        torusDeriv i (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM1 d i)
        volume 0 t := by
      have hfn : (fun s ↦ ∑ i : Fin d,
          torusDeriv i (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM1 d i) =
          ∑ i : Fin d, fun s ↦
            torusDeriv i (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM1 d i :=
        funext fun s ↦ by simp only [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hti_ii i
    have hs2 : IntervalIntegrable (fun s ↦ ∑ j : Fin d,
        velDeriv j (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM2 d j)
        volume 0 t := by
      have hfn : (fun s ↦ ∑ j : Fin d,
          velDeriv j (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM2 d j) =
          ∑ j : Fin d, fun s ↦
            velDeriv j (H s) (x₀ + toUnitAddTorus p₀.1) p₀.2 • phaseCoordCLM2 d j :=
        funext fun s ↦ by simp only [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hvj_ii j
    dsimp only [F']
    rw [intervalIntegral.integral_add hs1 hs2,
      intervalIntegral.integral_finsetSum (fun i _ ↦ hti_ii i),
      intervalIntegral.integral_finsetSum (fun j _ ↦ hvj_ii j)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact intervalIntegral.integral_smul_const _ _
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact intervalIntegral.integral_smul_const _ _
  rwa [hint_eq] at hres

private lemma contDiff_phase_intervalIntegral {T : ℝ} (hT : 0 ≤ T)
    (n : ℕ) :
    ∀ (H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsDuhamelForcing d T H →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) T → ∀ x₀ : UnitAddTorus (Fin d),
        ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∫ s in (0 : ℝ)..t, H s (x₀ + toUnitAddTorus p.1) p.2) := by
  induction n with
  | zero =>
    intro H hH t ht x₀
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro p₀
    let f : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ :=
      fun p s ↦ H s (x₀ + toUnitAddTorus p.1) p.2
    have hc0 : Continuous (fun q : Set.Icc (0 : ℝ) T ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ ‖f q.2 q.1.1‖) := by
      have h0 := hH.cont_deriv 0 0
      simp only [phasePartialDeriv_zero_zero] at h0
      have hm : Continuous (fun q : Set.Icc (0 : ℝ) T ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (q.1, (x₀ + toUnitAddTorus q.2.1, q.2.2))) :=
        continuous_fst.prodMk
          ((continuous_const.add (continuous_toUnitAddTorus.comp continuous_snd.fst)).prodMk
            continuous_snd.snd)
      exact (h0.comp hm).norm
    obtain ⟨B, hB⟩ := exists_bound_closedBall_Icc p₀ hT (G := fun p s ↦ ‖f p s‖) hc0
    have hmeas : ∀ p ∈ Metric.ball p₀ 1,
        AEStronglyMeasurable (f p) (volume.restrict (Set.Ioc 0 t)) := fun p _ ↦ by
      have hc : ContinuousOn (f p) (Set.Icc 0 t) := by
        have hm : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
            ((⟨s.1, ⟨s.2.1, s.2.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T),
              (x₀ + toUnitAddTorus p.1, p.2))) :=
          (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
        have h0 := hH.cont_deriv 0 0
        simp only [phasePartialDeriv_zero_zero] at h0
        exact continuousOn_iff_continuous_domRestrict.mpr (h0.comp hm)
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    simp_rw [intervalIntegral.integral_of_le ht.1]
    refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioc 0 t))
      (F := f) (bound := fun _ ↦ B) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · exact Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ zero_lt_one) hmeas
    · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hB p hp s ⟨hs.1.le, hs.2.trans ht.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h0 := hH.cont_deriv 0 0
      simp only [phasePartialDeriv_zero_zero] at h0
      have hm : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ((⟨s, ⟨hs.1.le, hs.2.trans ht.2⟩⟩ : Set.Icc (0 : ℝ) T),
            (x₀ + toUnitAddTorus p.1, p.2))) :=
        continuous_const.prodMk
          ((continuous_const.add (continuous_toUnitAddTorus.comp continuous_fst)).prodMk
            continuous_snd)
      exact (h0.comp hm).continuousAt
  | succ n ih =>
    intro H hH t ht x₀
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hasFDerivAt_intervalIntegral_duhamel hT hH ht x₀ p).differentiableAt,
      fun hk ↦ absurd hk WithTop.coe_ne_top, ?_⟩
    have hfd_eq : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∫ s in (0 : ℝ)..t, H s (x₀ + toUnitAddTorus p.1) p.2) =
        fun p ↦ ∑ i : Fin d, (∫ s in (0 : ℝ)..t,
            torusDeriv i (H s) (x₀ + toUnitAddTorus p.1) p.2) • phaseCoordCLM1 d i +
          ∑ j : Fin d, (∫ s in (0 : ℝ)..t,
            velDeriv j (H s) (x₀ + toUnitAddTorus p.1) p.2) • phaseCoordCLM2 d j :=
      funext fun p ↦ (hasFDerivAt_intervalIntegral_duhamel hT hH ht x₀ p).fderiv
    rw [hfd_eq]
    refine (ContDiff.sum (𝕜 := ℝ) (s := (Finset.univ : Finset (Fin d))) fun i _ ↦ ?_).add
      (ContDiff.sum (𝕜 := ℝ) (s := (Finset.univ : Finset (Fin d))) fun j _ ↦ ?_)
    · exact (ih (fun s ↦ torusDeriv i (H s))
        (isDuhamelForcing_torusDeriv i hH) t ht x₀).smul contDiff_const
    · exact (ih (fun s ↦ velDeriv j (H s))
        (isDuhamelForcing_velDeriv j hH) t ht x₀).smul contDiff_const

lemma isPhaseSmooth_intervalIntegral {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsDuhamelForcing d T H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsPhaseSmooth d ∞ (fun x v ↦ ∫ s in (0 : ℝ)..t, H s x v) := fun x₀ ↦
  contDiff_infty.mpr fun n ↦ contDiff_phase_intervalIntegral hT n H hH t ht x₀

lemma torusDeriv_intervalIntegral_eq {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsDuhamelForcing d T H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (i : Fin d)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    torusDeriv i (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) x v =
      ∫ s in (0 : ℝ)..t, torusDeriv i (H s) x v := by
  have hfd := hasFDerivAt_intervalIntegral_duhamel hT hH ht x (0, v)
  have hl : HasDerivAt (fun r : ℝ ↦ (r • EuclideanSpace.single i (1 : ℝ), v))
      (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    exact h1.prodMk (hasDerivAt_const 0 v)
  have h0 : ((0 : EuclideanSpace ℝ (Fin d)), v) =
      ((0 : ℝ) • EuclideanSpace.single i 1, v) := by simp
  rw [h0] at hfd
  have hcomp := hfd.comp_hasDerivAt 0 hl
  have hev : (fun r : ℝ ↦ ∫ s in (0 : ℝ)..t,
      H s (x + toUnitAddTorus (r • EuclideanSpace.single i 1)) v) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ s in (0 : ℝ)..t, H s (x + toUnitAddTorus p.1) p.2) ∘
        fun r : ℝ ↦ (r • EuclideanSpace.single i (1 : ℝ), v) := rfl
  rw [torusDeriv_def, hev, hcomp.deriv]
  simp only [zero_smul, toUnitAddTorus_zero, add_zero, add_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, phaseCoordCLM1_apply,
    phaseCoordCLM2_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hsi : (∑ k : Fin d, (∫ s in (0 : ℝ)..t, torusDeriv k (H s) x v) *
      (EuclideanSpace.single i (1 : ℝ)) k) =
      ∫ s in (0 : ℝ)..t, torusDeriv i (H s) x v := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have h0k : (EuclideanSpace.single i (1 : ℝ)) k = 0 := by
        simp [EuclideanSpace.single, hki]
      rw [h0k, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact hsi

lemma velDeriv_intervalIntegral_eq {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsDuhamelForcing d T H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    velDeriv j (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) x v =
      ∫ s in (0 : ℝ)..t, velDeriv j (H s) x v := by
  have hfd := hasFDerivAt_intervalIntegral_duhamel hT hH ht x (0, v)
  have hl : HasDerivAt (fun r : ℝ ↦
      ((0 : EuclideanSpace ℝ (Fin d)), v + r • EuclideanSpace.single j (1 : ℝ)))
      ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h2 : HasDerivAt (fun r : ℝ ↦ v + r • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add v
    exact (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d))).prodMk h2
  have h0 : ((0 : EuclideanSpace ℝ (Fin d)), v) =
      ((0 : EuclideanSpace ℝ (Fin d)), v + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simp
  rw [h0] at hfd
  have hcomp := hfd.comp_hasDerivAt 0 hl
  have hev : (fun r : ℝ ↦ ∫ s in (0 : ℝ)..t,
      H s x (v + r • EuclideanSpace.single j 1)) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ s in (0 : ℝ)..t, H s (x + toUnitAddTorus p.1) p.2) ∘
        fun r : ℝ ↦
          ((0 : EuclideanSpace ℝ (Fin d)), v + r • EuclideanSpace.single j (1 : ℝ)) := by
    ext r; simp [toUnitAddTorus_zero]
  rw [velDeriv_def, hev, hcomp.deriv]
  simp only [zero_smul, toUnitAddTorus_zero, add_zero, add_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, phaseCoordCLM1_apply,
    phaseCoordCLM2_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have h0k : (EuclideanSpace.single j (1 : ℝ)) k = 0 := by
      simp [EuclideanSpace.single, hkj]
    rw [h0k, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma phasePartialDeriv_intervalIntegral_eq {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsDuhamelForcing d T H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (α β : Fin d → ℕ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α β (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) x v =
      ∫ s in (0 : ℝ)..t, phasePartialDeriv α β (H s) x v := by
  suffices h : ∀ (n : ℕ) (α β : Fin d → ℕ), ∑ i, α i + ∑ i, β i = n →
      ∀ (H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsDuhamelForcing d T H →
        ∀ x v, phasePartialDeriv α β (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) x v =
          ∫ s in (0 : ℝ)..t, phasePartialDeriv α β (H s) x v from
    h (∑ i, α i + ∑ i, β i) α β rfl H hH x v
  intro n
  induction n with
  | zero =>
    intro α β hsum H _ x v
    have hα : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα; subst hβ; simp [phasePartialDeriv_zero_zero]
  | succ n ih =>
    intro α β hsum H hH x v
    by_cases hα0 : ∑ i, α i = 0
    · have hβ_pos : ∑ i, β i = n + 1 := by omega
      obtain ⟨j, β', hβ_eq, hβ_sum⟩ := exists_split_multiIndex hβ_pos
      subst hβ_eq
      have hsm_int : IsPhaseSmooth d (∑ k, α k + ∑ k, β' k + 2 : ℕ)
          (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) :=
        (isPhaseSmooth_intervalIntegral hT hH ht).of_le (by simp)
      rw [phasePartialDeriv_add_single_right α β' j hsm_int]
      have hI_eq : phasePartialDeriv α β' (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) =
          fun y w ↦ ∫ s in (0 : ℝ)..t, phasePartialDeriv α β' (H s) y w := by
        ext y w
        exact ih α β' (by omega) H hH y w
      rw [hI_eq, velDeriv_intervalIntegral_eq hT
        (isDuhamelForcing_phasePartialDeriv α β' hH) ht]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' : s ∈ Set.Icc (0 : ℝ) T := by
        rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
      have hs_sm : IsPhaseSmooth d (∑ k, α k + ∑ k, β' k + 2 : ℕ) (H s) :=
        (hH.smooth s hs').of_le (by simp)
      exact (congrFun (congrFun (phasePartialDeriv_add_single_right α β' j hs_sm) x) v).symm
    · have hα_pos : 0 < ∑ i, α i := Nat.pos_of_ne_zero hα0
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hα0
      obtain ⟨i, α', hα_eq, hα_sum⟩ := exists_split_multiIndex hk
      subst hα_eq
      have hsm_int : IsPhaseSmooth d (∑ k, α' k + ∑ k, β k + 2 : ℕ)
          (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) :=
        (isPhaseSmooth_intervalIntegral hT hH ht).of_le (by simp)
      rw [phasePartialDeriv_add_single_left α' β i hsm_int]
      have hI_eq : phasePartialDeriv α' β (fun y w ↦ ∫ s in (0 : ℝ)..t, H s y w) =
          fun y w ↦ ∫ s in (0 : ℝ)..t, phasePartialDeriv α' β (H s) y w := by
        ext y w
        exact ih α' β (by omega) H hH y w
      rw [hI_eq, torusDeriv_intervalIntegral_eq hT
        (isDuhamelForcing_phasePartialDeriv α' β hH) ht]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' : s ∈ Set.Icc (0 : ℝ) T := by
        rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
      have hs_sm : IsPhaseSmooth d (∑ k, α' k + ∑ k, β k + 2 : ℕ) (H s) :=
        (hH.smooth s hs').of_le (by simp)
      exact (congrFun (congrFun (phasePartialDeriv_add_single_left α' β i hs_sm) x) v).symm

lemma isDuhamelForcing_guoS_slice {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsDuhamelForcing d t (fun s ↦ guoS d γ b (t - s) (F s)) := by
  refine ⟨fun s hs ↦ isPhaseSmooth_guoS hγ₀ hγ₁ b (t - s)
      (hF.smooth s ⟨hs.1, hs.2.trans ht.2⟩), fun α β ↦ ?_⟩
  have hm : Continuous (fun q : Set.Icc (0 : ℝ) t ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (((⟨t, ht⟩, ⟨q.1.1, ⟨q.1.2.1, q.1.2.2.trans ht.2⟩⟩) :
        Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T), q.2)) :=
    (continuous_const.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)).prodMk
      continuous_snd
  exact (hF.guoS_param hγ₀ hγ₁ b α β).comp hm

lemma isPhaseSmooth_guoDuhamel {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsPhaseSmooth d ∞ (guoDuhamel d γ b F t) :=
  isPhaseSmooth_intervalIntegral ht.1 (isDuhamelForcing_guoS_slice hγ₀ hγ₁ b hF ht)
    (Set.right_mem_Icc.mpr ht.1)

lemma phasePartialDeriv_guoDuhamel_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (α β : Fin d → ℕ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α β (guoDuhamel d γ b F t) x v =
      ∫ s in (0 : ℝ)..t, phasePartialDeriv α β (guoS d γ b (t - s) (F s)) x v :=
  phasePartialDeriv_intervalIntegral_eq ht.1 (isDuhamelForcing_guoS_slice hγ₀ hγ₁ b hF ht)
    (Set.right_mem_Icc.mpr ht.1) α β x v


end InhomogeneousDuhamel

end MeasureTheory
