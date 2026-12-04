module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDeriv
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoSplit

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Translation-Trick Velocity Differentiation of Split Collision Operators

1. Pointwise multi-index Leibniz rule for `velOnlyMultiDeriv` and uniform
   $\nu(v)$-relative bounds on all velocity derivatives of `guoCollisionFreq`.
2. Boundedness predicates `HasBoundedVelDerivs` and uniform $C^\infty$ /
   translation-trick differentiation for `guoTripleShiftOp`, `guoK2GainSplit`,
   `guoK2StarSplit`, `guoK1Split`, and `guoKSplit`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Multi-Index Leibniz Rule and Collision Frequency Bounds -/

section LeibnizAndFreq

lemma exists_split_multiIndex {d n : ℕ} {α : Fin d → ℕ} (hα : ∑ i, α i = n + 1) :
    ∃ (j : Fin d) (α' : Fin d → ℕ), α = α' + Pi.single j 1 ∧ ∑ i, α' i = n := by
  have hne : ∑ i, α i ≠ 0 := by omega
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  let α' : Fin d → ℕ := fun r ↦ if r = j then α r - 1 else α r
  have hα_eq : α = α' + Pi.single j 1 := by
    ext r
    dsimp only [α', Pi.add_apply]
    by_cases hr : r = j
    · subst hr; simp; omega
    · simp [hr]
  have hsum' : ∑ i, α' i = n := by
    have hs : ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) = ∑ i, α' i + 1 := by
      rw [Finset.sum_add_distrib]; simp
    have hαs : ∑ i, α i = ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) :=
      Finset.sum_congr rfl fun i _ ↦ congrFun hα_eq i
    omega
  exact ⟨j, α', hα_eq, hsum'⟩

lemma velOnlyDeriv_eq_fderiv_of_diff {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f v) :
    velOnlyDeriv j f v = fderiv ℝ f v (EuclideanSpace.single j 1) := by
  have hfd : HasFDerivAt f (fderiv ℝ f v) v := hf.hasFDerivAt
  have heq0 : v + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = v := by simp
  rw [← heq0] at hfd
  have hl : HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single j (1 : ℝ))
      (0 + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) v).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))
  rw [zero_add, one_smul] at hl
  have hcomp := hfd.comp_hasDerivAt 0 hl
  have hd := hcomp.deriv
  simp only [Function.comp_def, heq0] at hd
  rw [velOnlyDeriv_def]
  exact hd

lemma velOnlyDeriv_eq_fderiv {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (1 : ℕ) f)
    (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyDeriv j f v = fderiv ℝ f v (EuclideanSpace.single j 1) :=
  velOnlyDeriv_eq_fderiv_of_diff j (hf.differentiable one_ne_zero v)

lemma fderiv_apply_eq_sum_velOnlyDeriv_of_diff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f v)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ f v y = ∑ j : Fin d, y j * velOnlyDeriv j f v := by
  have hy : y = ∑ j : Fin d, y j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
  calc fderiv ℝ f v y
      = fderiv ℝ f v (∑ j : Fin d, y j • EuclideanSpace.single j (1 : ℝ)) := by
        conv_lhs => rw [hy]
    _ = ∑ j : Fin d, y j * fderiv ℝ f v (EuclideanSpace.single j (1 : ℝ)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j : Fin d, y j * velOnlyDeriv j f v := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [velOnlyDeriv_eq_fderiv_of_diff j hf]

lemma fderiv_apply_eq_sum_velOnlyDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (1 : ℕ) f) (v y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ f v y = ∑ j : Fin d, y j * velOnlyDeriv j f v :=
  fderiv_apply_eq_sum_velOnlyDeriv_of_diff (hf.differentiable one_ne_zero v) y

lemma hasDerivAt_velOnlyLine {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (1 : ℕ) f)
    (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (u + r • EuclideanSpace.single j 1))
      (velOnlyDeriv j f (u + s • EuclideanSpace.single j 1)) s := by
  have hfd : HasFDerivAt f (fderiv ℝ f (u + s • EuclideanSpace.single j 1))
      (u + s • EuclideanSpace.single j 1) :=
    (hf.differentiable one_ne_zero _).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ ↦ u + r • EuclideanSpace.single j (1 : ℝ))
      (0 + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) s :=
    (hasDerivAt_const s u).add
      ((hasDerivAt_id s).smul_const (EuclideanSpace.single j (1 : ℝ)))
  rw [zero_add, one_smul] at hline
  have hcomp := hfd.comp_hasDerivAt s hline
  rw [velOnlyDeriv_eq_fderiv j hf]
  exact hcomp

lemma exists_unit_dirs_velOnlyMultiDeriv {d : ℕ} (β : Fin d → ℕ) :
    ∃ w : Fin (∑ i, β i) → EuclideanSpace ℝ (Fin d),
      (∀ r, ‖w r‖ = 1) ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ f → ∀ v,
        velOnlyMultiDeriv β f v = iteratedFDeriv ℝ (∑ i, β i) f v w := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      ∃ w : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ r, ‖w r‖ = 1) ∧
        ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ f → ∀ v,
          velOnlyMultiDeriv α f v = iteratedFDeriv ℝ n f v w by
    exact h (∑ i, β i) β rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst hα0
    refine ⟨Fin.elim0, fun r ↦ r.elim0, fun {f} _ v ↦ ?_⟩
    rw [velOnlyMultiDeriv_zero]
    simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro α hα
    obtain ⟨j, α', hα_eq, hsum'⟩ := exists_split_multiIndex hα
    obtain ⟨w', hw'_norm, hw'_eq⟩ := ih α' hsum'
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    refine ⟨Fin.cons ej w', Fin.cases (by simp [ej]) hw'_norm, fun {f} hf v ↦ ?_⟩
    have hcd_n1 : ContDiff ℝ (∑ i, α' i + 2 : ℕ) f := by
      rw [hsum']; exact hf.of_le (by simp)
    rw [hα_eq, ← velOnlyDeriv_velOnlyMultiDeriv α' j hcd_n1]
    have hfun_eq : velOnlyMultiDeriv α' f = fun u ↦ iteratedFDeriv ℝ n f u w' :=
      funext fun u ↦ hw'_eq hf u
    have hcd1 : ContDiff ℝ (1 : ℕ) (velOnlyMultiDeriv α' f) :=
      contDiff_velOnlyMultiDeriv α' (hf.of_le (by simp))
    rw [velOnlyDeriv_eq_fderiv j hcd1 v, hfun_eq]
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) v :=
      hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)) v
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ w'
    have hfd := (ev.hasFDerivAt.comp v hdiff_it.hasFDerivAt).fderiv
    change fderiv ℝ (ev ∘ iteratedFDeriv ℝ n f) v ej = _
    rw [hfd, ContinuousLinearMap.comp_apply]
    change ev (fderiv ℝ (iteratedFDeriv ℝ n f) v ej) = _
    dsimp only [ev]
    rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
    simp [Fin.cons_zero, Fin.tail_cons]

lemma abs_velOnlyMultiDeriv_guoCollisionFreq_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (β : Fin d → ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      |velOnlyMultiDeriv β (guoCollisionFreq d γ b) v| ≤ C' * guoCollisionFreq d γ b v := by
  obtain ⟨w, hw_norm, hw_eq⟩ := exists_unit_dirs_velOnlyMultiDeriv (d := d) β
  obtain ⟨_, C', _, hC'_nn, hbd⟩ :=
    norm_iteratedFDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb (∑ i, β i)
  refine ⟨C', hC'_nn, fun v ↦ ?_⟩
  rw [hw_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) v]
  have hle := (iteratedFDeriv ℝ (∑ i, β i) (guoCollisionFreq d γ b) v).le_opNorm w
  have hprod : (∏ r : Fin (∑ i, β i), ‖w r‖) = 1 :=
    Finset.prod_eq_one fun r _ ↦ hw_norm r
  rw [hprod, mul_one, Real.norm_eq_abs] at hle
  exact hle.trans (hbd v).2

lemma exists_leibniz_velOnlyMultiDeriv_mul (d : ℕ) (β : Fin d → ℕ) :
    ∃ (S : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
      (c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ),
      (∀ p ∈ S, ∑ i, p.2 i < ∑ i, β i) ∧
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ v,
          velOnlyMultiDeriv β (fun w ↦ f w * g w) v =
            f v * velOnlyMultiDeriv β g v +
              ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 f v * velOnlyMultiDeriv p.2 g v := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      ∃ (S : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
        (c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ),
        (∀ p ∈ S, ∑ i, p.2 i < n) ∧
        ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ},
          ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ v,
            velOnlyMultiDeriv α (fun w ↦ f w * g w) v =
              f v * velOnlyMultiDeriv α g v +
                ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 f v * velOnlyMultiDeriv p.2 g v by
    exact h (∑ i, β i) β rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst hα0
    refine ⟨∅, fun _ ↦ 0, fun _ hp ↦ absurd hp (Finset.notMem_empty _), fun _ _ v ↦ ?_⟩
    simp
  | succ n ih =>
    intro α hα
    obtain ⟨j, α', hα_eq, hsum'⟩ := exists_split_multiIndex hα
    obtain ⟨S₀, c₀, hS₀_lt, hS₀_eq⟩ := ih α' hsum'
    let p₀ : (Fin d → ℕ) × (Fin d → ℕ) := (Pi.single j 1, α')
    let S₁ : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
      S₀.image fun p ↦ (p.1 + Pi.single j 1, p.2)
    let S₂ : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
      S₀.image fun p ↦ (p.1, p.2 + Pi.single j 1)
    let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) := insert p₀ (S₁ ∪ S₂)
    let c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun q ↦
      (if q = p₀ then 1 else 0) +
      (∑ p ∈ S₀, if (p.1 + Pi.single j 1, p.2) = q then c₀ p else 0) +
      (∑ p ∈ S₀, if (p.1, p.2 + Pi.single j 1) = q then c₀ p else 0)
    refine ⟨S, c, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · dsimp only [p₀]; omega
      · rcases Finset.mem_union.mp hq' with h1 | h2
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
          exact (hS₀_lt p hp).trans (Nat.lt_succ_self n)
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
          have hsum_p : ∑ i, (p.2 i + (Pi.single j 1 : Fin d → ℕ) i) = ∑ i, p.2 i + 1 := by
            rw [Finset.sum_add_distrib]; simp
          change ∑ i, (p.2 i + (Pi.single j 1 : Fin d → ℕ) i) < n + 1
          rw [hsum_p]
          exact Nat.succ_lt_succ (hS₀_lt p hp)
    · intro f g hf hg v
      have hfg : ContDiff ℝ ∞ (fun w ↦ f w * g w) := hf.mul hg
      rw [hα_eq, ← velOnlyDeriv_velOnlyMultiDeriv α' j (hfg.of_le (by simp))]
      have hfun : velOnlyMultiDeriv α' (fun w ↦ f w * g w) = fun u ↦
          f u * velOnlyMultiDeriv α' g u +
            ∑ p ∈ S₀, c₀ p * velOnlyMultiDeriv p.1 f u * velOnlyMultiDeriv p.2 g u :=
        funext fun u ↦ hS₀_eq hf hg u
      rw [hfun]
      have hcd_f : ∀ γ : Fin d → ℕ, ContDiff ℝ ∞ (velOnlyMultiDeriv γ f) := fun γ ↦
        contDiff_infty.mpr fun m ↦ contDiff_velOnlyMultiDeriv γ (hf.of_le (by simp))
      have hcd_g : ∀ γ : Fin d → ℕ, ContDiff ℝ ∞ (velOnlyMultiDeriv γ g) := fun γ ↦
        contDiff_infty.mpr fun m ↦ contDiff_velOnlyMultiDeriv γ (hg.of_le (by simp))
      have hcd_main : ContDiff ℝ (1 : ℕ) (fun u ↦ f u * velOnlyMultiDeriv α' g u) :=
        ((hf.of_le (by simp)).mul ((hcd_g α').of_le (by simp)))
      have hcd_term : ∀ p ∈ S₀, ContDiff ℝ (1 : ℕ)
          (fun u ↦ c₀ p * velOnlyMultiDeriv p.1 f u * velOnlyMultiDeriv p.2 g u) := fun p _ ↦
        (contDiff_const.mul ((hcd_f p.1).of_le (by simp))).mul ((hcd_g p.2).of_le (by simp))
      have hcd_sum_fn : ∀ T : Finset ((Fin d → ℕ) × (Fin d → ℕ)),
          (∀ q ∈ T, ContDiff ℝ (1 : ℕ)
            (fun u ↦ c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u)) →
          ContDiff ℝ (1 : ℕ)
            (fun u ↦ ∑ q ∈ T, c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u) := by
        intro T hT
        classical
        induction T using Finset.induction with
        | empty => simpa using contDiff_const
        | @insert a s ha ihs =>
          simp_rw [Finset.sum_insert ha]
          exact (hT a (Finset.mem_insert_self a s)).add
            (ihs fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))
      have hcd_sum := hcd_sum_fn S₀ hcd_term
      rw [velOnlyDeriv_add j hcd_main hcd_sum,
        velOnlyDeriv_mul j (hf.of_le (by simp)) ((hcd_g α').of_le (by simp))]
      dsimp only
      have hd_f : velOnlyDeriv j f v = velOnlyMultiDeriv (Pi.single j 1) f v := by
        have h := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j (hf.of_le (by simp))
        rw [velOnlyMultiDeriv_zero, zero_add] at h
        exact congrFun h v
      have hd_g : velOnlyDeriv j (velOnlyMultiDeriv α' g) v =
          velOnlyMultiDeriv (α' + Pi.single j 1) g v :=
        congrFun (velOnlyDeriv_velOnlyMultiDeriv α' j (hg.of_le (by simp))) v
      have hd_sum : velOnlyDeriv j (fun u ↦
          ∑ p ∈ S₀, c₀ p * velOnlyMultiDeriv p.1 f u * velOnlyMultiDeriv p.2 g u) v =
          ∑ p ∈ S₀, (c₀ p * velOnlyMultiDeriv (p.1 + Pi.single j 1) f v *
              velOnlyMultiDeriv p.2 g v +
            c₀ p * velOnlyMultiDeriv p.1 f v *
              velOnlyMultiDeriv (p.2 + Pi.single j 1) g v) := by
        have hd_step : ∀ T : Finset ((Fin d → ℕ) × (Fin d → ℕ)),
            (∀ q ∈ T, ContDiff ℝ (1 : ℕ)
              (fun u ↦ c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u)) →
            velOnlyDeriv j (fun u ↦
              ∑ q ∈ T, c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u) v =
            ∑ q ∈ T, velOnlyDeriv j
              (fun u ↦ c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u) v := by
          intro T hT
          classical
          induction T using Finset.induction with
          | empty => simp [velOnlyDeriv_def]
          | @insert a s ha ihT =>
            have h1 : ContDiff ℝ (1 : ℕ)
                (fun u ↦ c₀ a * velOnlyMultiDeriv a.1 f u * velOnlyMultiDeriv a.2 g u) :=
              hT a (Finset.mem_insert_self a s)
            have h2 : ContDiff ℝ (1 : ℕ) (fun u ↦
                ∑ q ∈ s, c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u) :=
              hcd_sum_fn s fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
            have heq : (fun u ↦ ∑ q ∈ insert a s,
                  c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u) =
                fun u ↦ (c₀ a * velOnlyMultiDeriv a.1 f u * velOnlyMultiDeriv a.2 g u) +
                  (∑ q ∈ s, c₀ q * velOnlyMultiDeriv q.1 f u * velOnlyMultiDeriv q.2 g u) := by
              ext u; exact Finset.sum_insert ha
            rw [heq, velOnlyDeriv_add j h1 h2, Finset.sum_insert ha]
            dsimp only
            congr 1
            exact ihT fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
        rw [hd_step S₀ hcd_term]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hmul_eq : (fun u ↦ c₀ p * velOnlyMultiDeriv p.1 f u * velOnlyMultiDeriv p.2 g u) =
            fun u ↦ (c₀ p * velOnlyMultiDeriv p.1 f u) * velOnlyMultiDeriv p.2 g u := rfl
        rw [hmul_eq, velOnlyDeriv_mul j (contDiff_const.mul ((hcd_f p.1).of_le (by simp)))
          ((hcd_g p.2).of_le (by simp)), velOnlyDeriv_const_mul]
        dsimp only
        have hf' : velOnlyDeriv j (velOnlyMultiDeriv p.1 f) v =
            velOnlyMultiDeriv (p.1 + Pi.single j 1) f v :=
          congrFun (velOnlyDeriv_velOnlyMultiDeriv p.1 j (hf.of_le (by simp))) v
        have hg' : velOnlyDeriv j (velOnlyMultiDeriv p.2 g) v =
            velOnlyMultiDeriv (p.2 + Pi.single j 1) g v :=
          congrFun (velOnlyDeriv_velOnlyMultiDeriv p.2 j (hg.of_le (by simp))) v
        rw [hf', hg']
      rw [hd_f, hd_g, hd_sum]
      have hterm0 : (∑ q ∈ S, (if q = p₀ then 1 else 0) *
          velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v) =
          velOnlyMultiDeriv (Pi.single j 1) f v * velOnlyMultiDeriv α' g v := by
        have hp0_mem : p₀ ∈ S := Finset.mem_insert_self _ _
        have heq0 : ∀ q ∈ S, (if q = p₀ then (1 : ℝ) else 0) *
            velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v =
            if q = p₀ then
              velOnlyMultiDeriv (Pi.single j 1) f v * velOnlyMultiDeriv α' g v
            else 0 := fun q _ ↦ by
          by_cases hq : q = p₀
          · subst hq; simp [p₀]
          · simp [hq]
        rw [Finset.sum_congr rfl heq0, Finset.sum_ite_eq' S _ _]; simp [hp0_mem]
      have hterm1 : (∑ q ∈ S, (∑ p ∈ S₀, if (p.1 + Pi.single j 1, p.2) = q then c₀ p else 0) *
          velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v) =
          ∑ p ∈ S₀, c₀ p * velOnlyMultiDeriv (p.1 + Pi.single j 1) f v *
            velOnlyMultiDeriv p.2 g v := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hmem : (p.1 + Pi.single j 1, p.2) ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
        have heq_f : ∀ q ∈ S, (if (p.1 + Pi.single j 1, p.2) = q then c₀ p else 0) *
            velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v =
            if q = (p.1 + Pi.single j 1, p.2) then
              c₀ p * velOnlyMultiDeriv (p.1 + Pi.single j 1) f v * velOnlyMultiDeriv p.2 g v
            else 0 := fun q _ ↦ by
          by_cases hq : q = (p.1 + Pi.single j 1, p.2)
          · subst hq; simp
          · have hneq : (p.1 + Pi.single j 1, p.2) ≠ q := Ne.symm hq
            simp [hq, hneq]
        rw [Finset.sum_congr rfl heq_f, Finset.sum_ite_eq' S _ _]; simp [hmem]
      have hterm2 : (∑ q ∈ S, (∑ p ∈ S₀, if (p.1, p.2 + Pi.single j 1) = q then c₀ p else 0) *
          velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v) =
          ∑ p ∈ S₀, c₀ p * velOnlyMultiDeriv p.1 f v *
            velOnlyMultiDeriv (p.2 + Pi.single j 1) g v := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hmem : (p.1, p.2 + Pi.single j 1) ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
        have heq_f : ∀ q ∈ S, (if (p.1, p.2 + Pi.single j 1) = q then c₀ p else 0) *
            velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v =
            if q = (p.1, p.2 + Pi.single j 1) then
              c₀ p * velOnlyMultiDeriv p.1 f v * velOnlyMultiDeriv (p.2 + Pi.single j 1) g v
            else 0 := fun q _ ↦ by
          by_cases hq : q = (p.1, p.2 + Pi.single j 1)
          · subst hq; simp
          · have hneq : (p.1, p.2 + Pi.single j 1) ≠ q := Ne.symm hq
            simp [hq, hneq]
        rw [Finset.sum_congr rfl heq_f, Finset.sum_ite_eq' S _ _]; simp [hmem]
      have hsplit_S : ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v =
          (∑ q ∈ S, (if q = p₀ then 1 else 0) *
            velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v) +
          (∑ q ∈ S, (∑ p ∈ S₀, if (p.1 + Pi.single j 1, p.2) = q then c₀ p else 0) *
            velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v) +
          (∑ q ∈ S, (∑ p ∈ S₀, if (p.1, p.2 + Pi.single j 1) = q then c₀ p else 0) *
            velOnlyMultiDeriv q.1 f v * velOnlyMultiDeriv q.2 g v) := by
        simp only [c, add_mul, Finset.sum_add_distrib]
      rw [hsplit_S, hterm0, hterm1, hterm2]
      simp_rw [Finset.sum_add_distrib]
      ring

end LeibnizAndFreq

/-! ### Section 2: Translation-Trick Differentiation of Split Collision Operators -/

section SplitVelDeriv

/-- Boundedness of all velocity multi-derivatives on $\mathbb{R}^d$. -/
def HasBoundedVelDerivs (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |velOnlyMultiDeriv β g v| ≤ C

lemma hasBoundedVelDerivs_def (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedVelDerivs d g ↔
      ContDiff ℝ ∞ g ∧ ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |velOnlyMultiDeriv β g v| ≤ C :=
  Iff.rfl

lemma hasBoundedVelDerivs_velOnlyDeriv {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasBoundedVelDerivs d g) (j : Fin d) :
    HasBoundedVelDerivs d (velOnlyDeriv j g) := by
  have h1 : velOnlyDeriv j g = velOnlyMultiDeriv (Pi.single j 1) g := by
    have h := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j (hg.1.of_le (by simp))
    simpa [velOnlyMultiDeriv_zero] using h
  refine ⟨?_, fun β ↦ ?_⟩
  · rw [h1]
    exact contDiff_infty.mpr fun m ↦ contDiff_velOnlyMultiDeriv _ (hg.1.of_le (by simp))
  · obtain ⟨C, hC, hbd⟩ := hg.2 (β + Pi.single j 1)
    refine ⟨C, hC, fun v ↦ ?_⟩
    rw [velOnlyMultiDeriv_velOnlyDeriv β j hg.1]
    exact hbd v

lemma velOnlyMultiDeriv_comp_velOnlyMultiDeriv {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (γ β : Fin d → ℕ) :
    velOnlyMultiDeriv γ (velOnlyMultiDeriv β g) = velOnlyMultiDeriv (γ + β) g := by
  suffices hs : ∀ (m : ℕ) (δ : Fin d → ℕ), ∑ i, δ i = m →
      velOnlyMultiDeriv δ (velOnlyMultiDeriv β g) = velOnlyMultiDeriv (δ + β) g from
    hs (∑ i, γ i) γ rfl
  intro m
  induction m with
  | zero =>
    intro δ hδ
    have hδ0 : δ = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp hδ) i (Finset.mem_univ i)
    subst hδ0
    simp [velOnlyMultiDeriv_zero]
  | succ m ihm =>
    intro δ hδ
    obtain ⟨k, δ', hδ_eq, hsum_δ⟩ := exists_split_multiIndex hδ
    have hcd_β : ContDiff ℝ ∞ (velOnlyMultiDeriv β g) :=
      contDiff_infty.mpr fun r ↦ contDiff_velOnlyMultiDeriv β (hg.of_le (by simp))
    rw [hδ_eq, ← velOnlyDeriv_velOnlyMultiDeriv δ' k (hcd_β.of_le (by simp)),
      ihm δ' hsum_δ, velOnlyDeriv_velOnlyMultiDeriv (δ' + β) k (hg.of_le (by simp))]
    congr 1; ext i; dsimp only [Pi.add_apply]; ring

lemma hasBoundedVelDerivs_velOnlyMultiDeriv {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasBoundedVelDerivs d g) (β : Fin d → ℕ) :
    HasBoundedVelDerivs d (velOnlyMultiDeriv β g) := by
  refine ⟨contDiff_infty.mpr fun m ↦ contDiff_velOnlyMultiDeriv β (hg.1.of_le (by simp)),
    fun α ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hg.2 (α + β)
  refine ⟨C, hC, fun v ↦ ?_⟩
  rw [velOnlyMultiDeriv_comp_velOnlyMultiDeriv hg.1 α β]
  exact hbd v

lemma hasBoundedVelDerivs_of_hasQMDecay {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasQMDecay d f) : HasBoundedVelDerivs d f := by
  refine ⟨hf.1, fun β ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hf.2 β
  refine ⟨C, hC, fun v ↦ (hbd v).trans ?_⟩
  calc C * qM d v ≤ C * 1 := mul_le_mul_of_nonneg_left (qM_le_one v) hC
    _ = C := mul_one C

lemma exists_fderiv_bound_of_hasBoundedVelDerivs {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasBoundedVelDerivs d g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖fderiv ℝ g v‖ ≤ C := by
  have h1 : ∀ j : Fin d, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ v, |velOnlyDeriv j g v| ≤ Cj := fun j ↦
    (hasBoundedVelDerivs_velOnlyDeriv hg j).2 0 |>.imp fun C ⟨hC, hbd⟩ ↦ ⟨hC, fun v ↦ by
      simpa [velOnlyMultiDeriv_zero] using hbd v⟩
  choose C hC hbd using h1
  refine ⟨∑ j : Fin d, C j, Finset.sum_nonneg fun j _ ↦ hC j, fun v ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ ↦ hC j) fun y ↦ ?_
  rw [Real.norm_eq_abs, fderiv_apply_eq_sum_velOnlyDeriv (hg.1.of_le (by simp)) v y]
  calc |∑ j : Fin d, y j * velOnlyDeriv j g v|
      ≤ ∑ j : Fin d, |y j| * |velOnlyDeriv j g v| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin d, ‖y‖ * C j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul (PiLp.norm_apply_le y j) (hbd j v)
          (abs_nonneg _) (norm_nonneg _)
    _ = (∑ j : Fin d, C j) * ‖y‖ := by rw [← Finset.mul_sum]; ring

lemma exists_fderiv_bound_of_hasQMDecay {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasQMDecay d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖fderiv ℝ f v‖ ≤ C * qM d v := by
  have hj : ∀ k : Fin d, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ u, |velOnlyDeriv k f u| ≤ Ck * qM d u := by
    intro k
    obtain ⟨Ck, hCk, hbdk⟩ := hf.2 (Pi.single k 1)
    refine ⟨Ck, hCk, fun u ↦ ?_⟩
    have h := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) k (hf.1.of_le (by simp))
    rw [velOnlyMultiDeriv_zero, zero_add] at h
    rw [h]; exact hbdk u
  choose Ck hCk hbdk using hj
  refine ⟨∑ k : Fin d, Ck k, Finset.sum_nonneg fun k _ ↦ hCk k, fun u ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hCk k) (qM_pos u).le) fun y ↦ ?_
  rw [Real.norm_eq_abs, fderiv_apply_eq_sum_velOnlyDeriv (hf.1.of_le (by simp)) u y]
  calc |∑ k : Fin d, y k * velOnlyDeriv k f u|
      ≤ ∑ k : Fin d, |y k| * |velOnlyDeriv k f u| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
    _ ≤ ∑ k : Fin d, ‖y‖ * (Ck k * qM d u) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (PiLp.norm_apply_le y k) (hbdk k u)
          (abs_nonneg _) (norm_nonneg _)
    _ = (∑ k : Fin d, Ck k) * qM d u * ‖y‖ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

lemma qM_ball_le {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d)) {v w : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.ball v₀ 1) :
    qM d (v - w) ≤ Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
      Real.exp (-‖v₀ - w‖ ^ 2 / 16) := by
  rw [qM_eq]
  have hdist : ‖v - v₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hnorm1 : ‖v₀ - w‖ ≤ ‖v - w‖ + 1 := by
    have htri := norm_sub_le (v - w) (v - v₀)
    have hsub : (v - w) - (v - v₀) = v₀ - w := by abel
    rw [hsub] at htri
    linarith
  have hsq : ‖v₀ - w‖ ^ 2 ≤ 2 * ‖v - w‖ ^ 2 + 2 := by
    nlinarith [sq_nonneg (‖v - w‖ - 1), norm_nonneg (v₀ - w)]
  have hexp : -‖v - w‖ ^ 2 / 8 ≤ 1 / 8 - ‖v₀ - w‖ ^ 2 / 16 := by linarith
  have hneg : -(‖v₀ - w‖ ^ 2 / 16) = -‖v₀ - w‖ ^ 2 / 16 := by ring
  have hexp_eq : Real.exp (1 / 8 - ‖v₀ - w‖ ^ 2 / 16) =
      Real.exp (1 / 8) * Real.exp (-‖v₀ - w‖ ^ 2 / 16) := by
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, hneg]
  calc (2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖v - w‖ ^ 2 / 8)
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (1 / 8 - ‖v₀ - w‖ ^ 2 / 16) := by
        gcongr
    _ = Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
          Real.exp (-‖v₀ - w‖ ^ 2 / 16) := by
        rw [hexp_eq]; ring

lemma integrable_rpow_norm_exp_div_16 {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) volume := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc_ne : c ≠ 0 := by positivity
  have hbase : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • u)) volume := by
    have hq := integrable_rpow_norm_qM d (1 / 2)
    have hqs : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖c • u‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • u)) volume :=
      hq.comp_smul hc_ne
    have h4 : ∀ u : EuclideanSpace ℝ (Fin d), 1 + ‖u‖ ^ 2 ≤ 2 * (1 + ‖c • u‖ ^ 2) := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c), mul_pow]
      have hcsq : c ^ 2 = 1 / 2 := by
        simp only [c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hcsq]
      linarith [sq_nonneg ‖u‖]
    have hm1 : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ)) := by
      have hpos : ∀ u : EuclideanSpace ℝ (Fin d), 1 + ‖u‖ ^ 2 ≠ 0 := fun u ↦ by positivity
      exact (continuous_const.add
        ((continuous_norm (E := EuclideanSpace ℝ (Fin d))).pow 2)).rpow_const
        (fun u ↦ Or.inl (hpos u))
    have hm2 : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ qM d (c • u)) :=
      (contDiff_qM d).continuous.comp
        ((continuous_const (y := c)).smul
          (continuous_id : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ u)))
    have hm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • u)) volume :=
      (hm1.mul hm2).aestronglyMeasurable
    refine (hqs.const_mul ((2 : ℝ) ^ (1 / 2 : ℝ))).mono' hm (.of_forall fun u ↦ ?_)
    have hnn : 0 ≤ (1 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • u) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (qM_pos _).le
    rw [Real.norm_of_nonneg hnn]
    have hp : (1 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (2 * (1 + ‖c • u‖ ^ 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (h4 u) (by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hp
    calc (1 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • u)
        ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 + ‖c • u‖ ^ 2) ^ (1 / 2 : ℝ)) * qM d (c • u) :=
          mul_le_mul_of_nonneg_right hp (qM_pos _).le
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((1 + ‖c • u‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • u)) := by ring
  have hshift : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v₀ - w‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • (v₀ - w))) volume :=
    hbase.comp_sub_left v₀
  have hm_w : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) volume :=
    (((continuous_norm (E := EuclideanSpace ℝ (Fin d))).rpow_const (fun _ ↦ Or.inr hγ₀)).mul
      (Real.continuous_exp.comp
        ((((continuous_const.sub (continuous_id :
          Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ w))).norm.pow 2).neg).div_const
          16))).aestronglyMeasurable
  let K : ℝ := (1 + ‖v₀‖) ^ γ * (2 * Real.pi) ^ ((d : ℝ) / 8) * (2 : ℝ) ^ (1 / 2 : ℝ)
  refine (hshift.const_mul K).mono' hm_w (.of_forall fun w ↦ ?_)
  have hnn : 0 ≤ ‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have htri : ‖w‖ ^ γ ≤ (1 + ‖v₀‖) ^ γ * (1 + ‖v₀ - w‖) ^ γ := by
    have heq : w = v₀ - (v₀ - w) := by abel
    conv_lhs => rw [heq]
    exact norm_sub_rpow_le_one_add hγ₀ v₀ (v₀ - w)
  have h1u : (1 + ‖v₀ - w‖) ^ γ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + ‖v₀ - w‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hγ1 : (1 + ‖v₀ - w‖) ^ γ ≤ (1 + ‖v₀ - w‖) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (v₀ - w)]) hγ₁
    rw [Real.rpow_one] at hγ1
    have hsq : (1 + ‖v₀ - w‖) ^ 2 ≤ 2 * (1 + ‖v₀ - w‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v₀ - w‖ - 1)]
    have hr := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsq1 : ((1 + ‖v₀ - w‖) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 1 + ‖v₀ - w‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), hsq1] at hr
    exact hγ1.trans hr
  have hexp_eq : Real.exp (-‖v₀ - w‖ ^ 2 / 16) =
      (2 * Real.pi) ^ ((d : ℝ) / 8) * qM d (c • (v₀ - w)) := by
    rw [qM_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c), mul_pow]
    have hcsq : c ^ 2 = 1 / 2 := by
      simp only [c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiv : -(1 / 2 * ‖v₀ - w‖ ^ 2) / 8 = -‖v₀ - w‖ ^ 2 / 16 := by ring
    rw [hcsq, hdiv, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have hz : (d : ℝ) / 8 + -(d : ℝ) / 8 = 0 := by ring
    rw [hz, Real.rpow_zero, one_mul]
  calc ‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)
      ≤ ((1 + ‖v₀‖) ^ γ * (1 + ‖v₀ - w‖) ^ γ) *
          ((2 * Real.pi) ^ ((d : ℝ) / 8) * qM d (c • (v₀ - w))) := by
        rw [← hexp_eq]
        exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
    _ ≤ ((1 + ‖v₀‖) ^ γ * ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 + ‖v₀ - w‖ ^ 2) ^ (1 / 2 : ℝ))) *
          ((2 * Real.pi) ^ ((d : ℝ) / 8) * qM d (c • (v₀ - w))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1u (by positivity))
          (mul_nonneg (by positivity) (qM_pos _).le)
    _ = K * ((1 + ‖v₀ - w‖ ^ 2) ^ (1 / 2 : ℝ) * qM d (c • (v₀ - w))) := by
        dsimp only [K]; ring

lemma integrable_prod_kernel_exp_div_16 {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))
      (volume.prod (sphereSurfaceMeasure d)) := by
  let F := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)
  have hm : AEStronglyMeasurable F (volume.prod (sphereSurfaceMeasure d)) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ γ) :=
      (continuous_norm.comp continuous_fst).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |φ (inner ℝ p.1 p.2 / ‖p.1‖)|) :=
      (continuous_abs.measurable.comp hφ_meas).comp (continuous_inner.measurable.div
        (continuous_norm.comp continuous_fst).measurable)
    have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) :=
      (Real.continuous_exp.comp (((continuous_const.sub continuous_fst).norm.pow 2).neg.div_const
        16)).measurable
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have h_inner : ∀ w : EuclideanSpace ℝ (Fin d), w ≠ 0 →
      Integrable (fun uω ↦ F (w, uω)) (sphereSurfaceMeasure d) ∧
      (∫ uω, ‖F (w, uω)‖ ∂sphereSurfaceMeasure d) =
        gradProfileL1Norm d φ * (‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) := by
    intro w hw
    let e : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hinn : ∀ uω, inner ℝ w uω / ‖w‖ = inner ℝ e uω := fun uω ↦ by
      simp [e, real_inner_smul_left]; ring
    have hhint : IntegrableOn (fun s ↦ (abs ∘ φ) s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
        (Set.Icc (-1) 1) volume :=
      hφ_int.congr ((ae_restrict_iff' measurableSet_Icc).mpr
        (.of_forall fun s _ ↦ by simp only [Function.comp_apply, gradProfileWeight_def]))
    have hsph := integrable_comp_inner_sphereSurfaceMeasure_of_integrableOn hd he
      (continuous_abs.measurable.comp hφ_meas) hhint
    have hF_eq : (fun uω ↦ F (w, uω)) = fun uω ↦
        (‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) * (abs ∘ φ) (inner ℝ e uω) := by
      ext uω; dsimp only [F, Function.comp_apply]; rw [hinn]; ring
    refine ⟨(hsph.1.const_mul _).congr (.of_forall fun uω ↦ (congrFun hF_eq uω).symm), ?_⟩
    have hF_nn : ∀ uω, 0 ≤ F (w, uω) := fun uω ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
        (Real.exp_pos _).le
    simp_rw [Real.norm_of_nonneg (hF_nn _), hF_eq, integral_const_mul, hsph.2,
      gradProfileL1Norm_def, Function.comp_apply, gradProfileWeight_def]
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_volume hd (0 : EuclideanSpace ℝ (Fin d))] with w hw
    exact (h_inner w hw).1
  · have hae : (fun w ↦ ∫ uω, ‖F (w, uω)‖ ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun w ↦ gradProfileL1Norm d φ * (‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) := by
      filter_upwards [ae_ne_volume hd (0 : EuclideanSpace ℝ (Fin d))] with w hw
      exact (h_inner w hw).2
    rw [integrable_congr hae]
    exact (integrable_rpow_norm_exp_div_16 hγ₀ hγ₁ v₀).const_mul _

/-- Unified translation-shifted bilinear/trilinear integral operator covering
both $K_{2,1}$ and $K_{2,2}$ as well as $\Gamma_{\mathrm{raw}}$. -/
noncomputable def guoTripleShiftOp (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) *
      (f₁ (v - p.1) * f₂ (v - a p.1 p.2) * g (v - b p.1 p.2))
    ∂(volume.prod (sphereSurfaceMeasure d))

lemma guoTripleShiftOp_def (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoTripleShiftOp d γ φ a b f₁ f₂ g v =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) *
          (f₁ (v - p.1) * f₂ (v - a p.1 p.2) * g (v - b p.1 p.2))
        ∂(volume.prod (sphereSurfaceMeasure d)) := rfl

lemma integrable_guoTripleShiftOp_integrand {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b p.1 p.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasBoundedVelDerivs d f₂) (hg : HasBoundedVelDerivs d g)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) *
        (f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2) * g (v₀ - b p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := by
  obtain ⟨A1, hA1_nn, hA1⟩ := hf₁.2 0
  obtain ⟨A2, _, hA2⟩ := hf₂.2 0
  obtain ⟨A3, _, hA3⟩ := hg.2 0
  have hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖)) :=
    ((continuous_norm.comp continuous_fst).measurable.pow_const γ).mul
      (hφ_meas.comp (continuous_inner.measurable.div
        (continuous_norm.comp continuous_fst).measurable))
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2) * g (v₀ - b p.1 p.2)) :=
    ((hf₁.1.continuous.comp (continuous_const.sub continuous_fst)).mul
      (hf₂.1.continuous.comp (continuous_const.sub ha_cont))).mul
      (hg.1.continuous.comp (continuous_const.sub hb_cont))
  refine ((integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int v₀).const_mul
    (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * (A1 * A2 * A3))).mono'
    (hK_meas.mul hc.measurable).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hq := qM_ball_le v₀ (w := p.1) (Metric.mem_ball_self zero_lt_one)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have ha1 := hA1 (v₀ - p.1); simp only [velOnlyMultiDeriv_zero] at ha1
  have ha2 := hA2 (v₀ - a p.1 p.2); simp only [velOnlyMultiDeriv_zero] at ha2
  have ha3 := hA3 (v₀ - b p.1 p.2); simp only [velOnlyMultiDeriv_zero] at ha3
  calc ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| *
        (|f₁ (v₀ - p.1)| * |f₂ (v₀ - a p.1 p.2)| * |g (v₀ - b p.1 p.2)|)
      ≤ ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| *
          (A1 * (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
            Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) * A2 * A3) := by
        gcongr; exact ha1.trans (mul_le_mul_of_nonneg_left hq hA1_nn)
    _ = _ := by ring

private lemma norm_guoTripleShiftOp_fderiv_le {d : ℕ} (γ : ℝ) (φ : ℝ → ℝ)
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C1 C1' M2 M2' M3 M3' : ℝ}
    (hC1_nn : 0 ≤ C1) (hC1'_nn : 0 ≤ C1')
    (hf1_bd : ∀ u, |f₁ u| ≤ C1 * qM d u) (hbd1' : ∀ u, ‖fderiv ℝ f₁ u‖ ≤ C1' * qM d u)
    (hf2_bd : ∀ u, |f₂ u| ≤ M2) (hbd2' : ∀ u, ‖fderiv ℝ f₂ u‖ ≤ M2')
    (hg_bd : ∀ u, |g u| ≤ M3) (hbd3' : ∀ u, ‖fderiv ℝ g u‖ ≤ M3')
    {v₀ v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.ball v₀ 1)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖(‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖)) •
      ((f₂ (v - a p.1 p.2) * g (v - b p.1 p.2)) • fderiv ℝ f₁ (v - p.1) +
        (f₁ (v - p.1) * g (v - b p.1 p.2)) • fderiv ℝ f₂ (v - a p.1 p.2) +
        (f₁ (v - p.1) * f₂ (v - a p.1 p.2)) • fderiv ℝ g (v - b p.1 p.2))‖ ≤
    (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
      (C1' * M2 * M3 + C1 * M2' * M3 + C1 * M2 * M3')) *
      (‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) := by
  have hq := qM_ball_le v₀ (w := p.1) hv
  have hM2_nn : 0 ≤ M2 := (abs_nonneg _).trans (hf2_bd 0)
  have hM2'_nn : 0 ≤ M2' := (norm_nonneg _).trans (hbd2' 0)
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hg_bd 0)
  have hM3'_nn : 0 ≤ M3' := (norm_nonneg _).trans (hbd3' 0)
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  let C_tot : ℝ := C_exp * (C1' * M2 * M3 + C1 * M2' * M3 + C1 * M2 * M3')
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h1 : ‖(f₂ (v - a p.1 p.2) * g (v - b p.1 p.2)) • fderiv ℝ f₁ (v - p.1)‖ ≤
      M2 * M3 * (C1' * C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h1a : |f₂ (v - a p.1 p.2)| * |g (v - b p.1 p.2)| ≤ M2 * M3 :=
      mul_le_mul (hf2_bd _) (hg_bd _) (abs_nonneg _) hM2_nn
    have h1b : ‖fderiv ℝ f₁ (v - p.1)‖ ≤ C1' * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) :=
      (hbd1' _).trans (mul_le_mul_of_nonneg_left hq hC1'_nn)
    calc |f₂ (v - a p.1 p.2)| * |g (v - b p.1 p.2)| * ‖fderiv ℝ f₁ (v - p.1)‖
        ≤ (M2 * M3) * (C1' * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))) :=
          mul_le_mul h1a h1b (norm_nonneg _) (mul_nonneg hM2_nn hM3_nn)
      _ = _ := by ring
  have h2 : ‖(f₁ (v - p.1) * g (v - b p.1 p.2)) • fderiv ℝ f₂ (v - a p.1 p.2)‖ ≤
      (C1 * C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) * M3 * M2' := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h2a : |f₁ (v - p.1)| ≤ C1 * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) :=
      (hf1_bd _).trans (mul_le_mul_of_nonneg_left hq hC1_nn)
    have h2b : |f₁ (v - p.1)| * |g (v - b p.1 p.2)| ≤
        (C1 * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))) * M3 :=
      mul_le_mul h2a (hg_bd _) (abs_nonneg _)
        (mul_nonneg hC1_nn (mul_nonneg (by positivity) (Real.exp_pos _).le))
    calc |f₁ (v - p.1)| * |g (v - b p.1 p.2)| * ‖fderiv ℝ f₂ (v - a p.1 p.2)‖
        ≤ ((C1 * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))) * M3) * M2' :=
          mul_le_mul h2b (hbd2' _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC1_nn (mul_nonneg (by positivity) (Real.exp_pos _).le)) hM3_nn)
      _ = _ := by ring
  have h3 : ‖(f₁ (v - p.1) * f₂ (v - a p.1 p.2)) • fderiv ℝ g (v - b p.1 p.2)‖ ≤
      (C1 * C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) * M2 * M3' := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h3a : |f₁ (v - p.1)| ≤ C1 * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) :=
      (hf1_bd _).trans (mul_le_mul_of_nonneg_left hq hC1_nn)
    have h3b : |f₁ (v - p.1)| * |f₂ (v - a p.1 p.2)| ≤
        (C1 * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))) * M2 :=
      mul_le_mul h3a (hf2_bd _) (abs_nonneg _)
        (mul_nonneg hC1_nn (mul_nonneg (by positivity) (Real.exp_pos _).le))
    calc |f₁ (v - p.1)| * |f₂ (v - a p.1 p.2)| * ‖fderiv ℝ g (v - b p.1 p.2)‖
        ≤ ((C1 * (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))) * M2) * M3' :=
          mul_le_mul h3b (hbd3' _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC1_nn (mul_nonneg (by positivity) (Real.exp_pos _).le)) hM2_nn)
      _ = _ := by ring
  have hnorm_sum : ‖(f₂ (v - a p.1 p.2) * g (v - b p.1 p.2)) • fderiv ℝ f₁ (v - p.1) +
        (f₁ (v - p.1) * g (v - b p.1 p.2)) • fderiv ℝ f₂ (v - a p.1 p.2) +
        (f₁ (v - p.1) * f₂ (v - a p.1 p.2)) • fderiv ℝ g (v - b p.1 p.2)‖ ≤
      C_tot * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16) :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans
      (by dsimp only [C_tot]; linarith)
  calc ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| *
        ‖(f₂ (v - a p.1 p.2) * g (v - b p.1 p.2)) • fderiv ℝ f₁ (v - p.1) +
          (f₁ (v - p.1) * g (v - b p.1 p.2)) • fderiv ℝ f₂ (v - a p.1 p.2) +
          (f₁ (v - p.1) * f₂ (v - a p.1 p.2)) • fderiv ℝ g (v - b p.1 p.2)‖
      ≤ ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| *
          (C_tot * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (abs_nonneg _))
    _ = C_tot * (‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| *
          Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) := by ring

private lemma aestronglyMeasurable_guoTripleShiftOp_fderiv {d : ℕ} (γ : ℝ) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ)
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b p.1 p.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (hg : ContDiff ℝ ∞ g)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖)) •
        ((f₂ (v₀ - a p.1 p.2) * g (v₀ - b p.1 p.2)) • fderiv ℝ f₁ (v₀ - p.1) +
          (f₁ (v₀ - p.1) * g (v₀ - b p.1 p.2)) • fderiv ℝ f₂ (v₀ - a p.1 p.2) +
          (f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2)) • fderiv ℝ g (v₀ - b p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hfst : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1) :=
    continuous_fst
  have hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖)) :=
    ((continuous_norm.comp hfst).measurable.pow_const γ).mul
      (hφ_meas.comp (continuous_inner.measurable.div
        (continuous_norm.comp hfst).measurable))
  have hsub1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v₀ - p.1) := (continuous_const (y := v₀)).sub hfst
  have hsub2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v₀ - a p.1 p.2) := (continuous_const (y := v₀)).sub ha_cont
  have hsub3 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v₀ - b p.1 p.2) := (continuous_const (y := v₀)).sub hb_cont
  have cf1 := hf₁.continuous.comp hsub1
  have cf2 := hf₂.continuous.comp hsub2
  have cg := hg.continuous.comp hsub3
  have df1 := (hf₁.continuous_fderiv (by simp)).comp hsub1
  have df2 := (hf₂.continuous_fderiv (by simp)).comp hsub2
  have dg1 := (hg.continuous_fderiv (by simp)).comp hsub3
  exact hK_meas.aestronglyMeasurable.smul
    ((((cf2.mul cg).smul df1).add ((cf1.mul cg).smul df2)).add
      ((cf1.mul cf2).smul dg1)).aestronglyMeasurable

lemma hasFDerivAt_guoTripleShiftOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b p.1 p.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasBoundedVelDerivs d f₂) (hg : HasBoundedVelDerivs d g)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (guoTripleShiftOp d γ φ a b f₁ f₂ g)
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖)) •
          ((f₂ (v₀ - a p.1 p.2) * g (v₀ - b p.1 p.2)) • fderiv ℝ f₁ (v₀ - p.1) +
            (f₁ (v₀ - p.1) * g (v₀ - b p.1 p.2)) • fderiv ℝ f₂ (v₀ - a p.1 p.2) +
            (f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2)) • fderiv ℝ g (v₀ - b p.1 p.2))
        ∂(volume.prod (sphereSurfaceMeasure d))) v₀ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖)
  let F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun v p ↦
    K p * (f₁ (v - p.1) * f₂ (v - a p.1 p.2) * g (v - b p.1 p.2))
  let F' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun v p ↦
    K p • ((f₂ (v - a p.1 p.2) * g (v - b p.1 p.2)) • fderiv ℝ f₁ (v - p.1) +
      (f₁ (v - p.1) * g (v - b p.1 p.2)) • fderiv ℝ f₂ (v - a p.1 p.2) +
      (f₁ (v - p.1) * f₂ (v - a p.1 p.2)) • fderiv ℝ g (v - b p.1 p.2))
  obtain ⟨C1, hC1_nn, hbd1⟩ := hf₁.2 0
  have hf1_bd : ∀ u, |f₁ u| ≤ C1 * qM d u := fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd1 u
  obtain ⟨C1', hC1'_nn, hbd1'⟩ := exists_fderiv_bound_of_hasQMDecay hf₁
  obtain ⟨M2, _, hbd2⟩ := hf₂.2 0
  have hf2_bd : ∀ u, |f₂ u| ≤ M2 := fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd2 u
  obtain ⟨M2', _, hbd2'⟩ := exists_fderiv_bound_of_hasBoundedVelDerivs hf₂
  obtain ⟨M3, _, hbd3⟩ := hg.2 0
  have hg_bd : ∀ u, |g u| ≤ M3 := fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd3 u
  obtain ⟨M3', _, hbd3'⟩ := exists_fderiv_bound_of_hasBoundedVelDerivs hg
  have hF_meas : ∀ v : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable (F v) μ := fun v ↦
    (integrable_guoTripleShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont hf₁ hf₂ hg
      v).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' v₀) μ :=
    aestronglyMeasurable_guoTripleShiftOp_fderiv γ hφ_meas ha_cont hb_cont hf₁.1 hf₂.1 hg.1 v₀
  let C_tot : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
    (C1' * M2 * M3 + C1 * M2' * M3 + C1 * M2 * M3')
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    C_tot * (‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))
  have hbound_int : Integrable bound μ :=
    (integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int v₀).const_mul C_tot
  have hF_int : Integrable (F v₀) μ :=
    integrable_guoTripleShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont hf₁ hf₂ hg v₀
  have hbound : ∀ᵐ p ∂μ, ∀ v ∈ Metric.ball v₀ 1, ‖F' v p‖ ≤ bound p :=
    .of_forall fun p v hv ↦ norm_guoTripleShiftOp_fderiv_le γ φ hC1_nn hC1'_nn
      hf1_bd hbd1' hf2_bd hbd2' hg_bd hbd3' hv p
  have hdiff : ∀ᵐ p ∂μ, ∀ v ∈ Metric.ball v₀ 1,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ F x p) (F' v p) v :=
    .of_forall fun p v _ ↦ by
      have df1 : HasFDerivAt (fun x ↦ f₁ (x - p.1)) (fderiv ℝ f₁ (v - p.1)) v := by
        have h := ((hf₁.1.differentiable (by simp) _).hasFDerivAt).comp v
          ((hasFDerivAt_id v).sub_const p.1)
        rw [ContinuousLinearMap.comp_id] at h
        exact h
      have df2 : HasFDerivAt (fun x ↦ f₂ (x - a p.1 p.2)) (fderiv ℝ f₂ (v - a p.1 p.2)) v := by
        have h := ((hf₂.1.differentiable (by simp) _).hasFDerivAt).comp v
          ((hasFDerivAt_id v).sub_const (a p.1 p.2))
        rw [ContinuousLinearMap.comp_id] at h
        exact h
      have dg1 : HasFDerivAt (fun x ↦ g (x - b p.1 p.2)) (fderiv ℝ g (v - b p.1 p.2)) v := by
        have h := ((hg.1.differentiable (by simp) _).hasFDerivAt).comp v
          ((hasFDerivAt_id v).sub_const (b p.1 p.2))
        rw [ContinuousLinearMap.comp_id] at h
        exact h
      have dK := ((df1.mul df2).mul dg1).const_mul (K p)
      exact dK.congr_fderiv (ContinuousLinearMap.ext fun y ↦ by
        simp only [F', FunLike.coe_smul, FunLike.coe_add, Pi.mul_apply, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul]
        ring)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds v₀ zero_lt_one)
    (.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff

lemma velOnlyDeriv_guoTripleShiftOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b p.1 p.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasBoundedVelDerivs d f₂) (hg : HasBoundedVelDerivs d g)
    (j : Fin d) :
    velOnlyDeriv j (guoTripleShiftOp d γ φ a b f₁ f₂ g) =
      fun v ↦ guoTripleShiftOp d γ φ a b (velOnlyDeriv j f₁) f₂ g v +
        guoTripleShiftOp d γ φ a b f₁ (velOnlyDeriv j f₂) g v +
        guoTripleShiftOp d γ φ a b f₁ f₂ (velOnlyDeriv j g) v := by
  ext v₀
  have hfd := hasFDerivAt_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont hf₁ hf₂ hg v₀
  have heq0 : v₀ + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = v₀ := by simp
  rw [← heq0] at hfd
  have hl : HasDerivAt (fun s : ℝ ↦ v₀ + s • EuclideanSpace.single j (1 : ℝ))
      (0 + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) v₀).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))
  rw [zero_add, one_smul] at hl
  have hline := hfd.comp_hasDerivAt 0 hl
  simp only [Function.comp_def, zero_smul, add_zero] at hline
  rw [velOnlyDeriv_def, hline.deriv]
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖)
  let F' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun p ↦
    K p • ((f₂ (v₀ - a p.1 p.2) * g (v₀ - b p.1 p.2)) • fderiv ℝ f₁ (v₀ - p.1) +
      (f₁ (v₀ - p.1) * g (v₀ - b p.1 p.2)) • fderiv ℝ f₂ (v₀ - a p.1 p.2) +
      (f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2)) • fderiv ℝ g (v₀ - b p.1 p.2))
  have hF'_int : Integrable F' μ := by
    obtain ⟨C1, hC1_nn, hbd1⟩ := hf₁.2 0
    obtain ⟨C1', hC1'_nn, hbd1'⟩ := exists_fderiv_bound_of_hasQMDecay hf₁
    obtain ⟨M2, _, hbd2⟩ := hf₂.2 0
    obtain ⟨M2', _, hbd2'⟩ := exists_fderiv_bound_of_hasBoundedVelDerivs hf₂
    obtain ⟨M3, _, hbd3⟩ := hg.2 0
    obtain ⟨M3', _, hbd3'⟩ := exists_fderiv_bound_of_hasBoundedVelDerivs hg
    have hm' := aestronglyMeasurable_guoTripleShiftOp_fderiv γ hφ_meas ha_cont hb_cont
      hf₁.1 hf₂.1 hg.1 v₀
    let C_tot : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
      (C1' * M2 * M3 + C1 * M2' * M3 + C1 * M2 * M3')
    refine ((integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int v₀).const_mul
      C_tot).mono' hm' (.of_forall fun p ↦ ?_)
    exact norm_guoTripleShiftOp_fderiv_le γ φ hC1_nn hC1'_nn
      (fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd1 u) hbd1'
      (fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd2 u) hbd2'
      (fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd3 u) hbd3'
      (Metric.mem_ball_self zero_lt_one) p
  rw [ContinuousLinearMap.integral_apply hF'_int]
  have hi1 := integrable_guoTripleShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont
    (hf₁.velOnlyDeriv j) hf₂ hg v₀
  have hi2 := integrable_guoTripleShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont
    hf₁ (hasBoundedVelDerivs_velOnlyDeriv hf₂ j) hg v₀
  have hi3 := integrable_guoTripleShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont
    hf₁ hf₂ (hasBoundedVelDerivs_velOnlyDeriv hg j) v₀
  have heval : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F' p (EuclideanSpace.single j 1)) =
      fun p ↦ (K p * (velOnlyDeriv j f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2) *
          g (v₀ - b p.1 p.2)) +
        K p * (f₁ (v₀ - p.1) * velOnlyDeriv j f₂ (v₀ - a p.1 p.2) *
          g (v₀ - b p.1 p.2))) +
        K p * (f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2) *
          velOnlyDeriv j g (v₀ - b p.1 p.2)) := by
    ext p
    simp only [F', FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [velOnlyDeriv_eq_fderiv j (hf₁.1.of_le (by simp)),
      velOnlyDeriv_eq_fderiv j (hf₂.1.of_le (by simp)),
      velOnlyDeriv_eq_fderiv j (hg.1.of_le (by simp))]
    ring
  have hi12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) *
          (velOnlyDeriv j f₁ (v₀ - p.1) * f₂ (v₀ - a p.1 p.2) * g (v₀ - b p.1 p.2)) +
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) *
          (f₁ (v₀ - p.1) * velOnlyDeriv j f₂ (v₀ - a p.1 p.2) *
            g (v₀ - b p.1 p.2))) (volume.prod (sphereSurfaceMeasure d)) := hi1.add hi2
  dsimp only [K, μ] at heval ⊢
  rw [heval, integral_add hi12 hi3, integral_add hi1 hi2]
  rfl

lemma contDiff_guoTripleShiftOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b p.1 p.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasBoundedVelDerivs d f₂) (hg : HasBoundedVelDerivs d g) :
    ContDiff ℝ ∞ (guoTripleShiftOp d γ φ a b f₁ f₂ g) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  revert f₁ f₂ g
  induction n with
  | zero =>
    intro f₁ f₂ g hf₁ hf₂ hg
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun v₀ ↦
      (hasFDerivAt_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont hf₁ hf₂ hg
        v₀).differentiableAt.continuousAt
  | succ n ih =>
    intro f₁ f₂ g hf₁ hf₂ hg
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
    have hdiff : Differentiable ℝ (guoTripleShiftOp d γ φ a b f₁ f₂ g) := fun v₀ ↦
      (hasFDerivAt_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont hf₁ hf₂ hg
        v₀).differentiableAt
    refine ⟨hdiff, fun hω ↦ absurd hω (WithTop.coe_ne_top), fun y ↦ ?_⟩
    have hfd_eq : (fun v ↦ fderiv ℝ (guoTripleShiftOp d γ φ a b f₁ f₂ g) v y) =
        fun v ↦ ∑ j : Fin d, y j *
          (guoTripleShiftOp d γ φ a b (velOnlyDeriv j f₁) f₂ g v +
            guoTripleShiftOp d γ φ a b f₁ (velOnlyDeriv j f₂) g v +
            guoTripleShiftOp d γ φ a b f₁ f₂ (velOnlyDeriv j g) v) := by
      ext v
      rw [fderiv_apply_eq_sum_velOnlyDeriv_of_diff (hdiff v) y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [velOnlyDeriv_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_cont hb_cont hf₁ hf₂ hg j]
    rw [hfd_eq]
    refine ContDiff.sum fun j _ ↦ contDiff_const.mul ?_
    exact ((ih (hf₁.velOnlyDeriv j) hf₂ hg).add
      (ih hf₁ (hasBoundedVelDerivs_velOnlyDeriv hf₂ j) hg)).add
      (ih hf₁ hf₂ (hasBoundedVelDerivs_velOnlyDeriv hg j))

lemma guoK2GainSplit_eq_guoTripleShiftOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasBoundedVelDerivs d f₂) (hg : HasBoundedVelDerivs d g) :
    guoK2GainSplit d γ φ f₁ f₂ g =
      guoTripleShiftOp d γ φ
        (fun w uω ↦ w - (inner ℝ w uω) • uω)
        (fun w uω ↦ (inner ℝ w uω) • uω) f₁ f₂ g := by
  ext v
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w uω ↦ w - (inner ℝ w uω) • uω
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w uω ↦ (inner ℝ w uω) • uω
  have ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2) :=
    continuous_fst.sub ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul
      continuous_snd)
  have hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b p.1 p.2) :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul continuous_snd
  have hint_shift := integrable_guoTripleShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int
    ha_cont hb_cont hf₁ hf₂ hg v
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ‖v - q.1‖ ^ γ * φ (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
      f₁ q.1 * f₂ (elasticPostVelStar v q.1 q.2) * g (elasticPostVel v q.1 q.2)
  have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      G (v - p.1, p.2)) = fun p ↦
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) *
          (f₁ (v - p.1) * f₂ (v - a p.1 p.2) * g (v - b p.1 p.2)) := by
    ext p
    have hsub : v - (v - p.1) = p.1 := sub_sub_cancel v p.1
    have hp1 : elasticPostVel v (v - p.1) p.2 = v - b p.1 p.2 := by
      simp [elasticPostVel_apply, hsub, b]
    have hp2 : elasticPostVelStar v (v - p.1) p.2 = v - a p.1 p.2 := by
      simp only [elasticPostVelStar_apply, hsub, a]; abel
    dsimp only [G]; rw [hsub, hp1, hp2]; ring
  rw [← hcomp] at hint_shift
  rw [guoK2GainSplit_def, guoTripleShiftOp_def, ← hcomp, integral_prod _ hint_shift]
  exact (integral_sub_left_eq_self
    (fun vStar ↦ ∫ uω, G (vStar, uω) ∂sphereSurfaceMeasure d) volume v).symm

lemma guoK2StarSplit_eq_guoTripleShiftOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasBoundedVelDerivs d f₂) (hg : HasBoundedVelDerivs d g) :
    guoK2StarSplit d γ φ f₁ f₂ g =
      guoTripleShiftOp d γ φ
        (fun w uω ↦ (inner ℝ w uω) • uω)
        (fun w uω ↦ w - (inner ℝ w uω) • uω) f₁ f₂ g := by
  ext v
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w uω ↦ (inner ℝ w uω) • uω
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w uω ↦ w - (inner ℝ w uω) • uω
  have ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2) :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul continuous_snd
  have hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b p.1 p.2) :=
    continuous_fst.sub ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul
      continuous_snd)
  have hint_shift := integrable_guoTripleShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int
    ha_cont hb_cont hf₁ hf₂ hg v
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ‖v - q.1‖ ^ γ * φ (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
      f₁ q.1 * f₂ (elasticPostVel v q.1 q.2) * g (elasticPostVelStar v q.1 q.2)
  have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      G (v - p.1, p.2)) = fun p ↦
        ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) *
          (f₁ (v - p.1) * f₂ (v - a p.1 p.2) * g (v - b p.1 p.2)) := by
    ext p
    have hsub : v - (v - p.1) = p.1 := sub_sub_cancel v p.1
    have hp1 : elasticPostVel v (v - p.1) p.2 = v - a p.1 p.2 := by
      simp [elasticPostVel_apply, hsub, a]
    have hp2 : elasticPostVelStar v (v - p.1) p.2 = v - b p.1 p.2 := by
      simp only [elasticPostVelStar_apply, hsub, b]; abel
    dsimp only [G]; rw [hsub, hp1, hp2]; ring
  rw [← hcomp] at hint_shift
  rw [guoK2StarSplit_def, guoTripleShiftOp_def, ← hcomp, integral_prod _ hint_shift]
  exact (integral_sub_left_eq_self
    (fun vStar ↦ ∫ uω, G (vStar, uω) ∂sphereSurfaceMeasure d) volume v).symm

lemma guoK2GainSplit_contDiff_and_deriv {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasQMDecay d f₂) (hg : HasBoundedVelDerivs d g) :
    ContDiff ℝ ∞ (guoK2GainSplit d γ φ f₁ f₂ g) ∧
    ∀ j : Fin d, velOnlyDeriv j (guoK2GainSplit d γ φ f₁ f₂ g) =
      fun v ↦ guoK2GainSplit d γ φ (velOnlyDeriv j f₁) f₂ g v +
        guoK2GainSplit d γ φ f₁ (velOnlyDeriv j f₂) g v +
        guoK2GainSplit d γ φ f₁ f₂ (velOnlyDeriv j g) v := by
  have ha_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 - (inner ℝ p.1 p.2) • p.2) :=
    continuous_fst.sub ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul
      continuous_snd)
  have hb_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (inner ℝ p.1 p.2) • p.2) :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul continuous_snd
  have hf2_b := hasBoundedVelDerivs_of_hasQMDecay hf₂
  rw [guoK2GainSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hf₁ hf2_b hg]
  refine ⟨contDiff_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_c hb_c hf₁ hf2_b hg,
    fun j ↦ ?_⟩
  rw [velOnlyDeriv_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_c hb_c hf₁ hf2_b hg j]
  rw [guoK2GainSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int (hf₁.velOnlyDeriv j) hf2_b hg,
    guoK2GainSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hf₁
      (hasBoundedVelDerivs_of_hasQMDecay (hf₂.velOnlyDeriv j)) hg,
    guoK2GainSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hf₁ hf2_b
      (hasBoundedVelDerivs_velOnlyDeriv hg j)]

lemma guoK2StarSplit_contDiff_and_deriv {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasQMDecay d f₂) (hg : HasBoundedVelDerivs d g) :
    ContDiff ℝ ∞ (guoK2StarSplit d γ φ f₁ f₂ g) ∧
    ∀ j : Fin d, velOnlyDeriv j (guoK2StarSplit d γ φ f₁ f₂ g) =
      fun v ↦ guoK2StarSplit d γ φ (velOnlyDeriv j f₁) f₂ g v +
        guoK2StarSplit d γ φ f₁ (velOnlyDeriv j f₂) g v +
        guoK2StarSplit d γ φ f₁ f₂ (velOnlyDeriv j g) v := by
  have ha_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (inner ℝ p.1 p.2) • p.2) :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul continuous_snd
  have hb_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 - (inner ℝ p.1 p.2) • p.2) :=
    continuous_fst.sub ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul
      continuous_snd)
  have hf2_b := hasBoundedVelDerivs_of_hasQMDecay hf₂
  rw [guoK2StarSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hf₁ hf2_b hg]
  refine ⟨contDiff_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_c hb_c hf₁ hf2_b hg,
    fun j ↦ ?_⟩
  rw [velOnlyDeriv_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int ha_c hb_c hf₁ hf2_b hg j]
  rw [guoK2StarSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int (hf₁.velOnlyDeriv j) hf2_b hg,
    guoK2StarSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hf₁
      (hasBoundedVelDerivs_of_hasQMDecay (hf₂.velOnlyDeriv j)) hg,
    guoK2StarSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hf₁ hf2_b
      (hasBoundedVelDerivs_velOnlyDeriv hg j)]

private lemma norm_k1_fderiv_le {d : ℕ} (γ : ℝ) {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    {C2 C2' M3 M3' : ℝ} (hC2_nn : 0 ≤ C2) (hC2'_nn : 0 ≤ C2')
    (hp0 : ∀ u, |p u| ≤ C2 * qM d u) (hp1 : ∀ u, ‖fderiv ℝ p u‖ ≤ C2' * qM d u)
    (hq0 : ∀ u, |q u| ≤ M3) (hq1 : ∀ u, ‖fderiv ℝ q u‖ ≤ M3')
    {v₀ v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.ball v₀ 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖‖w‖ ^ γ • (q (v - w) • fderiv ℝ p (v - w) + p (v - w) • fderiv ℝ q (v - w))‖ ≤
      (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * (C2' * M3 + C2 * M3')) *
        (‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) := by
  have hqt := qM_ball_le v₀ (w := w) hv
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hq0 0)
  have hM3'_nn : 0 ≤ M3' := (norm_nonneg _).trans (hq1 0)
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  let C_tot : ℝ := C_exp * (C2' * M3 + C2 * M3')
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h1 : ‖q (v - w) • fderiv ℝ p (v - w)‖ ≤
      M3 * (C2' * C_exp * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1b : ‖fderiv ℝ p (v - w)‖ ≤ C2' * (C_exp * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) :=
      (hp1 _).trans (mul_le_mul_of_nonneg_left hqt hC2'_nn)
    calc |q (v - w)| * ‖fderiv ℝ p (v - w)‖
        ≤ M3 * (C2' * (C_exp * Real.exp (-‖v₀ - w‖ ^ 2 / 16))) :=
          mul_le_mul (hq0 _) h1b (norm_nonneg _) hM3_nn
      _ = _ := by ring
  have h2 : ‖p (v - w) • fderiv ℝ q (v - w)‖ ≤
      (C2 * C_exp * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) * M3' := by
    rw [norm_smul, Real.norm_eq_abs]
    have h2a : |p (v - w)| ≤ C2 * (C_exp * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) :=
      (hp0 _).trans (mul_le_mul_of_nonneg_left hqt hC2_nn)
    calc |p (v - w)| * ‖fderiv ℝ q (v - w)‖
        ≤ (C2 * (C_exp * Real.exp (-‖v₀ - w‖ ^ 2 / 16))) * M3' :=
          mul_le_mul h2a (hq1 _) (norm_nonneg _)
            (mul_nonneg hC2_nn (mul_nonneg (by positivity) (Real.exp_pos _).le))
      _ = _ := by ring
  have hn : ‖q (v - w) • fderiv ℝ p (v - w) + p (v - w) • fderiv ℝ q (v - w)‖ ≤
      C_tot * Real.exp (-‖v₀ - w‖ ^ 2 / 16) :=
    ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (by dsimp only [C_tot]; linarith)
  calc ‖w‖ ^ γ * ‖q (v - w) • fderiv ℝ p (v - w) + p (v - w) • fderiv ℝ q (v - w)‖
      ≤ ‖w‖ ^ γ * (C_tot * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (norm_nonneg _) _)
    _ = C_tot * (‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) := by ring

private lemma integrable_k1_conv_integrand {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp : HasQMDecay d p) (hq : HasBoundedVelDerivs d q)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ γ * (p (v₀ - w) * q (v₀ - w))) volume := by
  obtain ⟨A2, hA2_nn, hA2⟩ := hp.2 0
  obtain ⟨A3, _, hA3⟩ := hq.2 0
  have hm' : AEStronglyMeasurable (fun w ↦ ‖w‖ ^ γ * (p (v₀ - w) * q (v₀ - w))) volume :=
    ((continuous_norm.rpow_const (fun _ ↦ Or.inr hγ₀)).mul
      ((hp.1.continuous.comp (continuous_const.sub continuous_id)).mul
        (hq.1.continuous.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
  refine ((integrable_rpow_norm_exp_div_16 hγ₀ hγ₁ v₀).const_mul
    (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * (A2 * A3))).mono' hm'
    (.of_forall fun w ↦ ?_)
  have hqt := qM_ball_le v₀ (w := w) (Metric.mem_ball_self zero_lt_one)
  have ha2 := hA2 (v₀ - w); simp only [velOnlyMultiDeriv_zero] at ha2
  have ha3 := hA3 (v₀ - w); simp only [velOnlyMultiDeriv_zero] at ha3
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖w‖ ^ γ * (|p (v₀ - w)| * |q (v₀ - w)|)
      ≤ ‖w‖ ^ γ * (A2 * (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
          Real.exp (-‖v₀ - w‖ ^ 2 / 16)) * A3) := by
        gcongr; exact ha2.trans (mul_le_mul_of_nonneg_left hqt hA2_nn)
    _ = _ := by ring

private lemma hasFDerivAt_k1_conv {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} (hf₂ : HasQMDecay d f₂) (hg : HasBoundedVelDerivs d g)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun v ↦ ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * (f₂ (v - w) * g (v - w)))
      (∫ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ^ γ • (g (v₀ - w) • fderiv ℝ f₂ (v₀ - w) +
          f₂ (v₀ - w) • fderiv ℝ g (v₀ - w))) v₀ := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun v w ↦
    ‖w‖ ^ γ * (f₂ (v - w) * g (v - w))
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun v w ↦
    ‖w‖ ^ γ • (g (v - w) • fderiv ℝ f₂ (v - w) + f₂ (v - w) • fderiv ℝ g (v - w))
  obtain ⟨C2, hC2_nn, hbd2⟩ := hf₂.2 0
  obtain ⟨C2', hC2'_nn, hbd2'⟩ := exists_fderiv_bound_of_hasQMDecay hf₂
  obtain ⟨M3, _, hbd3⟩ := hg.2 0
  obtain ⟨M3', _, hbd3'⟩ := exists_fderiv_bound_of_hasBoundedVelDerivs hg
  have hF_meas : ∀ v : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable (F v) volume := fun v ↦
    (integrable_k1_conv_integrand hγ₀ hγ₁ hf₂ hg v).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' v₀) volume :=
    ((continuous_norm.rpow_const (fun _ ↦ Or.inr hγ₀)).smul
      (((hg.1.continuous.comp (continuous_const.sub continuous_id)).smul
        ((hf₂.1.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))).add
        ((hf₂.1.continuous.comp (continuous_const.sub continuous_id)).smul
          ((hg.1.continuous_fderiv (by simp)).comp
            (continuous_const.sub continuous_id))))).aestronglyMeasurable
  let C_tot : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * (C2' * M3 + C2 * M3')
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    C_tot * (‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16))
  have hbound_int : Integrable bound volume :=
    (integrable_rpow_norm_exp_div_16 hγ₀ hγ₁ v₀).const_mul C_tot
  have hF_int : Integrable (F v₀) volume := integrable_k1_conv_integrand hγ₀ hγ₁ hf₂ hg v₀
  have hbound : ∀ᵐ w ∂volume, ∀ v ∈ Metric.ball v₀ 1, ‖F' v w‖ ≤ bound w :=
    .of_forall fun w v hv ↦ norm_k1_fderiv_le γ hC2_nn hC2'_nn
      (fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd2 u) hbd2'
      (fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd3 u) hbd3' hv w
  have hdiff : ∀ᵐ w ∂volume, ∀ v ∈ Metric.ball v₀ 1,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ F x w) (F' v w) v :=
    .of_forall fun w v _ ↦ by
      have df2 : HasFDerivAt (fun x ↦ f₂ (x - w)) (fderiv ℝ f₂ (v - w)) v := by
        have h := ((hf₂.1.differentiable (by simp) _).hasFDerivAt).comp v
          ((hasFDerivAt_id v).sub_const w)
        rw [ContinuousLinearMap.comp_id] at h
        exact h
      have dg1 : HasFDerivAt (fun x ↦ g (x - w)) (fderiv ℝ g (v - w)) v := by
        have h := ((hg.1.differentiable (by simp) _).hasFDerivAt).comp v
          ((hasFDerivAt_id v).sub_const w)
        rw [ContinuousLinearMap.comp_id] at h
        exact h
      have dK := (df2.mul dg1).const_mul (‖w‖ ^ γ)
      exact dK.congr_fderiv (ContinuousLinearMap.ext fun y ↦ by
        simp only [F', FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]
        ring)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds v₀ zero_lt_one)
    (.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff

lemma guoK1Split_contDiff_and_deriv {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasQMDecay d f₂) (hg : HasBoundedVelDerivs d g) :
    ContDiff ℝ ∞ (guoK1Split d γ b f₁ f₂ g) ∧
    ∀ j : Fin d, velOnlyDeriv j (guoK1Split d γ b f₁ f₂ g) =
      fun v ↦ guoK1Split d γ b (velOnlyDeriv j f₁) f₂ g v +
        guoK1Split d γ b f₁ (velOnlyDeriv j f₂) g v +
        guoK1Split d γ b f₁ f₂ (velOnlyDeriv j g) v := by
  let I : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ := fun p q v ↦
    ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * (p (v - w) * q (v - w))
  have hI_eq : ∀ {p q : EuclideanSpace ℝ (Fin d) → ℝ},
      HasQMDecay d p → HasBoundedVelDerivs d q → ∀ v,
        (∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * p vStar * q vStar) = I p q v := by
    intro p q _ _ v
    rw [← integral_sub_left_eq_self
      (fun vStar : EuclideanSpace ℝ (Fin d) ↦ ‖v - vStar‖ ^ γ * p vStar * q vStar) volume v]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [sub_sub_cancel]; ring
  have hK1_eq : ∀ {p₁ p₂ q : EuclideanSpace ℝ (Fin d) → ℝ},
      HasQMDecay d p₁ → HasQMDecay d p₂ → HasBoundedVelDerivs d q →
      guoK1Split d γ b p₁ p₂ q =
        fun v ↦ gradCutoffConst d b * p₁ v * I p₂ q v := by
    intro p₁ p₂ q hp₁ hp₂ hq
    ext v; rw [guoK1Split_def, hI_eq hp₂ hq v]
  have hI_deriv : ∀ {p : EuclideanSpace ℝ (Fin d) → ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ},
      HasQMDecay d p → HasBoundedVelDerivs d q → ∀ j : Fin d,
      velOnlyDeriv j (I p q) = fun v ↦ I (velOnlyDeriv j p) q v + I p (velOnlyDeriv j q) v := by
    intro p q hp hq j
    ext v₀
    have hfd := hasFDerivAt_k1_conv hγ₀ hγ₁ hp hq v₀
    have heq0 : v₀ + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = v₀ := by simp
    rw [← heq0] at hfd
    have hl : HasDerivAt (fun s : ℝ ↦ v₀ + s • EuclideanSpace.single j (1 : ℝ))
        (0 + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) v₀).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))
    rw [zero_add, one_smul] at hl
    have hline := hfd.comp_hasDerivAt 0 hl
    simp only [Function.comp_def, zero_smul, add_zero] at hline
    rw [velOnlyDeriv_def, hline.deriv]
    let F' := fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ γ • (q (v₀ - w) • fderiv ℝ p (v₀ - w) + p (v₀ - w) • fderiv ℝ q (v₀ - w))
    have hF'_int : Integrable F' volume := by
      obtain ⟨C2, hC2_nn, hbd2⟩ := hp.2 0
      obtain ⟨C2', hC2'_nn, hbd2'⟩ := exists_fderiv_bound_of_hasQMDecay hp
      obtain ⟨M3, _, hbd3⟩ := hq.2 0
      obtain ⟨M3', _, hbd3'⟩ := exists_fderiv_bound_of_hasBoundedVelDerivs hq
      have hm' : AEStronglyMeasurable F' volume :=
        ((continuous_norm.rpow_const (fun _ ↦ Or.inr hγ₀)).smul
          (((hq.1.continuous.comp (continuous_const.sub continuous_id)).smul
            ((hp.1.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))).add
            ((hp.1.continuous.comp (continuous_const.sub continuous_id)).smul
              ((hq.1.continuous_fderiv (by simp)).comp
                (continuous_const.sub continuous_id))))).aestronglyMeasurable
      let C_tot : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
        (C2' * M3 + C2 * M3')
      refine ((integrable_rpow_norm_exp_div_16 hγ₀ hγ₁ v₀).const_mul C_tot).mono' hm'
        (.of_forall fun w ↦ ?_)
      exact norm_k1_fderiv_le γ hC2_nn hC2'_nn
        (fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd2 u) hbd2'
        (fun u ↦ by simpa [velOnlyMultiDeriv_zero] using hbd3 u) hbd3'
        (Metric.mem_ball_self zero_lt_one) w
    have hi1 := integrable_k1_conv_integrand hγ₀ hγ₁ (hp.velOnlyDeriv j) hq v₀
    have hi2 := integrable_k1_conv_integrand hγ₀ hγ₁ hp (hasBoundedVelDerivs_velOnlyDeriv hq j) v₀
    rw [ContinuousLinearMap.integral_apply hF'_int]
    have heval : (fun w ↦ F' w (EuclideanSpace.single j 1)) =
        fun w ↦ ‖w‖ ^ γ * (velOnlyDeriv j p (v₀ - w) * q (v₀ - w)) +
          ‖w‖ ^ γ * (p (v₀ - w) * velOnlyDeriv j q (v₀ - w)) := by
      ext w
      simp only [F', FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [velOnlyDeriv_eq_fderiv j (hp.1.of_le (by simp)),
        velOnlyDeriv_eq_fderiv j (hq.1.of_le (by simp))]
      ring
    rw [heval, integral_add hi1 hi2]
  have hI_cd : ∀ {p : EuclideanSpace ℝ (Fin d) → ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ},
      HasQMDecay d p → HasBoundedVelDerivs d q → ContDiff ℝ ∞ (I p q) := by
    intro p q hp hq
    refine contDiff_infty.mpr fun n ↦ ?_
    revert p q
    induction n with
    | zero =>
      intro p q hp hq
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun v₀ ↦
        (hasFDerivAt_k1_conv hγ₀ hγ₁ hp hq v₀).differentiableAt.continuousAt
    | succ n ih =>
      intro p q hp hq
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
      have hdiff : Differentiable ℝ (I p q) := fun v₀ ↦
        (hasFDerivAt_k1_conv hγ₀ hγ₁ hp hq v₀).differentiableAt
      refine ⟨hdiff, fun hω ↦ absurd hω (WithTop.coe_ne_top), fun y ↦ ?_⟩
      have hfd_eq : (fun v ↦ fderiv ℝ (I p q) v y) =
          fun v ↦ ∑ j : Fin d, y j * (I (velOnlyDeriv j p) q v + I p (velOnlyDeriv j q) v) := by
        ext v; rw [fderiv_apply_eq_sum_velOnlyDeriv_of_diff (hdiff v) y]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hI_deriv hp hq j]
      rw [hfd_eq]
      refine ContDiff.sum fun j _ ↦ contDiff_const.mul ?_
      exact (ih (hp.velOnlyDeriv j) hq).add (ih hp (hasBoundedVelDerivs_velOnlyDeriv hq j))
  have hK1_cd : ContDiff ℝ ∞ (guoK1Split d γ b f₁ f₂ g) := by
    rw [hK1_eq hf₁ hf₂ hg]
    exact (contDiff_const.mul hf₁.1).mul (hI_cd hf₂ hg)
  refine ⟨hK1_cd, fun j ↦ ?_⟩
  rw [hK1_eq hf₁ hf₂ hg, hK1_eq (hf₁.velOnlyDeriv j) hf₂ hg,
    hK1_eq hf₁ (hf₂.velOnlyDeriv j) hg,
    hK1_eq hf₁ hf₂ (hasBoundedVelDerivs_velOnlyDeriv hg j)]
  have hm1 : ContDiff ℝ (1 : ℕ) (fun v ↦ gradCutoffConst d b * f₁ v) :=
    contDiff_const.mul (hf₁.1.of_le (by simp))
  have hm2 : ContDiff ℝ (1 : ℕ) (I f₂ g) := (hI_cd hf₂ hg).of_le (by simp)
  rw [velOnlyDeriv_mul j hm1 hm2, velOnlyDeriv_const_mul, hI_deriv hf₂ hg j]
  ext v; dsimp only; ring

lemma guoKSplit_contDiff_and_deriv {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasQMDecay d f₂) (hg : HasBoundedVelDerivs d g) :
    ContDiff ℝ ∞ (guoKSplit d γ b f₁ f₂ g) ∧
    ∀ j : Fin d, velOnlyDeriv j (guoKSplit d γ b f₁ f₂ g) =
      fun v ↦ guoKSplit d γ b (velOnlyDeriv j f₁) f₂ g v +
        guoKSplit d γ b f₁ (velOnlyDeriv j f₂) g v +
        guoKSplit d γ b f₁ f₂ (velOnlyDeriv j g) v := by
  have hφ_m := measurable_symCutoffProfile b
  have hφ_i := symCutoffProfile_integrableOn hb
  have hg_cd := guoK2GainSplit_contDiff_and_deriv hd hγ₀ hγ₁ hφ_m hφ_i hf₁ hf₂ hg
  have hs_cd := guoK2StarSplit_contDiff_and_deriv hd hγ₀ hγ₁ hφ_m hφ_i hf₁ hf₂ hg
  have h1_cd := guoK1Split_contDiff_and_deriv hγ₀ hγ₁ b hf₁ hf₂ hg
  have heq : guoKSplit d γ b f₁ f₂ g = fun v ↦
      guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v +
        guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v -
        guoK1Split d γ b f₁ f₂ g v := rfl
  refine ⟨by rw [heq]; exact (hg_cd.1.add hs_cd.1).sub h1_cd.1, fun j ↦ ?_⟩
  rw [heq, velOnlyDeriv_sub j ((hg_cd.1.add hs_cd.1).of_le (by simp)) (h1_cd.1.of_le (by simp)),
    velOnlyDeriv_add j (hg_cd.1.of_le (by simp)) (hs_cd.1.of_le (by simp)),
    hg_cd.2 j, hs_cd.2 j, h1_cd.2 j]
  ext v; simp only [guoKSplit_def]; ring

end SplitVelDeriv

end MeasureTheory
