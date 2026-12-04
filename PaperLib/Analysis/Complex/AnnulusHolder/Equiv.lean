module

public import PaperLib.Analysis.Complex.AnnulusHolder.Polar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Polar-Wirtinger Norm Equivalence and Banach Algebra Structure

This module establishes:
1. Smooth-coefficient linear differential expansions of `Complex.iteratedWirtinger m n f` in
   terms of `Complex.iteratedPolar a b f` (`a + b ≤ m + n`) on open subsets of
   $\mathbb{C} \setminus \{0\}$.
2. Uniform equivalence between the polar Hölder norm `Complex.annulusCkHolderNorm` and the
   Wirtinger Hölder norm `Complex.domainCkHolderNorm` on all concentric annuli
   `openAnnulus r R ⊆ openAnnulus r₀ R₀` ($0 < r_0$), with constants independent of
   $r, R, \alpha \in [0, 1]$, and $f$.
3. Banach-algebra closure and product inequalities (`add`, `smul`, `conj`, `mul`) for both
   `Complex.IsDomainCkHolder` and `Complex.IsAnnulusCkHolder`.

## Main declarations

* `Complex.exists_iteratedWirtinger_eq_sum_iteratedPolar`: Wirtinger-to-polar differential
  expansion with $C^\infty(\mathbb{C} \setminus \{0\})$ coefficients.
* `Complex.isAnnulusCkHolder_iff_isDomainCkHolder`,
  `Complex.exists_annulusCkHolderNorm_le_domainCkHolderNorm`,
  `Complex.exists_domainCkHolderNorm_le_annulusCkHolderNorm`: uniform polar-Wirtinger equivalence
  on concentric annuli `openAnnulus r R ⊆ openAnnulus r₀ R₀`.
* `Complex.IsDomainCkHolder.add`, `Complex.IsDomainCkHolder.smul`, `Complex.IsDomainCkHolder.conj`,
  `Complex.IsDomainCkHolder.mul_openAnnulus`, `Complex.domainCkHolderNorm_mul_le_openAnnulus`,
  `Complex.IsDomainCkHolder.mul_convex`, `Complex.domainCkHolderNorm_mul_le_convex`,
  `Complex.IsAnnulusCkHolder.add`, `Complex.IsAnnulusCkHolder.smul`,
  `Complex.IsAnnulusCkHolder.conj`, `Complex.IsAnnulusCkHolder.mul_openAnnulus`,
  `Complex.annulusCkHolderNorm_mul_le_openAnnulus`: Banach-algebra structure and product bounds.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate Finset Real

namespace Complex

/-! ### 1. Wirtinger-to-Polar Differential Expansion -/

private lemma polar_lincomb_step {k : ℕ} {a₁ a₂ : ℂ → ℂ}
    (ha₁ : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {z : ℂ | z ≠ 0})
    (ha₂ : ContDiffOn ℝ (⊤ : ℕ∞) a₂ {z : ℂ | z ≠ 0})
    {d : ℕ → ℕ → ℂ → ℂ} (hd : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (d a b) {z : ℂ | z ≠ 0}) :
    ∃ d' : ℕ → ℕ → ℂ → ℂ, (∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (d' a b) {z : ℂ | z ≠ 0}) ∧
      ∀ {U : Set ℂ}, IsOpen U → U ⊆ {z : ℂ | z ≠ 0} → ∀ {f g : ℂ → ℂ},
        ContDiffOn ℝ (k + 1 : ℕ) f U →
        (∀ z ∈ U, g z = ∑ s ∈ Finset.range (k + 1), ∑ p ∈ Finset.antidiagonal s,
          d p.1 p.2 z * iteratedPolar p.1 p.2 f z) →
        ∀ z ∈ U, a₁ z * polarRadialDeriv g z + a₂ z * polarAngularDeriv g z =
          ∑ s ∈ Finset.range (k + 2), ∑ p ∈ Finset.antidiagonal s,
            d' p.1 p.2 z * iteratedPolar p.1 p.2 f z := by
  let d0 : ℕ → ℕ → ℂ → ℂ := fun a b z ↦ if a + b ≤ k then d a b z else 0
  have hd0 : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (d0 a b) {z : ℂ | z ≠ 0} := fun a b ↦ by
    by_cases h : a + b ≤ k
    · simp only [d0, h, ↓reduceIte]; exact hd a b
    · simp only [d0, h, ↓reduceIte]; exact contDiffOn_const
  have hdp_rho : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (polarRadialDeriv (d0 a b)) {z : ℂ | z ≠ 0} := by
    intro a b
    have heq : EqOn (polarRadialDeriv (d0 a b))
        (fun w ↦ (w / (‖w‖ : ℂ)) * wirtingerPartial (d0 a b) w +
          (conj w / (‖w‖ : ℂ)) * wirtingerConjPartial (d0 a b) w) {z : ℂ | z ≠ 0} := fun w hw ↦
      polarRadialDeriv_eq_wirtinger
        (((hd0 a b).contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by simp)) hw
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerPartial (d0 a b)) {z : ℂ | z ≠ 0} :=
      fun w hw ↦ (contDiffAt_wirtingerPartial
        ((hd0 a b).contDiffAt (isOpen_ne.mem_nhds hw)) (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    have hcw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerConjPartial (d0 a b)) {z : ℂ | z ≠ 0} :=
      fun w hw ↦ (contDiffAt_wirtingerConjPartial
        ((hd0 a b).contDiffAt (isOpen_ne.mem_nhds hw)) (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    exact ((contDiffOn_div_norm_ne_zero.mul hw_cd).add
      (contDiffOn_conj_div_norm_ne_zero.mul hcw_cd)).congr heq
  have hdp_tau : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (polarAngularDeriv (d0 a b)) {z : ℂ | z ≠ 0} := by
    intro a b
    have heq : EqOn (polarAngularDeriv (d0 a b))
        (fun w ↦ Complex.I * w * wirtingerPartial (d0 a b) w -
          Complex.I * conj w * wirtingerConjPartial (d0 a b) w) {z : ℂ | z ≠ 0} := fun w hw ↦
      polarAngularDeriv_eq_wirtinger
        (((hd0 a b).contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by simp))
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerPartial (d0 a b)) {z : ℂ | z ≠ 0} :=
      fun w hw ↦ (contDiffAt_wirtingerPartial
        ((hd0 a b).contDiffAt (isOpen_ne.mem_nhds hw)) (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    have hcw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerConjPartial (d0 a b)) {z : ℂ | z ≠ 0} :=
      fun w hw ↦ (contDiffAt_wirtingerConjPartial
        ((hd0 a b).contDiffAt (isOpen_ne.mem_nhds hw)) (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    exact (((contDiffOn_const.mul contDiffOn_id).mul hw_cd).sub
      ((contDiffOn_const.mul Complex.conjCLE.contDiff.contDiffOn).mul hcw_cd)).congr heq
  let d' : ℕ → ℕ → ℂ → ℂ := fun a b z ↦
    a₁ z * polarRadialDeriv (d0 a b) z + a₂ z * polarAngularDeriv (d0 a b) z +
      (if 0 < a then a₁ z * d0 (a - 1) b z else 0) +
      (if 0 < b then a₂ z * d0 a (b - 1) z else 0)
  refine ⟨d', fun a b ↦ ?_, ?_⟩
  · refine (((ha₁.mul (hdp_rho a b)).add (ha₂.mul (hdp_tau a b))).add ?_).add ?_
    · by_cases ha : 0 < a
      · simp only [ha, ↓reduceIte]; exact ha₁.mul (hd0 (a - 1) b)
      · simp only [ha, ↓reduceIte]; exact contDiffOn_const
    · by_cases hb : 0 < b
      · simp only [hb, ↓reduceIte]; exact ha₂.mul (hd0 a (b - 1))
      · simp only [hb, ↓reduceIte]; exact contDiffOn_const
  · intro U hU hUne f g hf hg z hz
    let T : ℕ → Finset (ℕ × ℕ) := fun m ↦ (Finset.range (m + 1)).biUnion Finset.antidiagonal
    have hT_mem : ∀ m (p : ℕ × ℕ), p ∈ T m ↔ p.1 + p.2 ≤ m := fun m p ↦ by
      simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨fun ⟨s, hs, hp⟩ ↦ by omega, fun h ↦ ⟨p.1 + p.2, by omega, rfl⟩⟩
    have hT_sum : ∀ m (F : ℕ × ℕ → ℂ),
        ∑ s ∈ Finset.range (m + 1), ∑ p ∈ Finset.antidiagonal s, F p = ∑ p ∈ T m, F p := by
      intro m F
      rw [Finset.sum_biUnion]
      intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rw [Finset.mem_antidiagonal] at hp₁ hp₂
        exact hne (hp₁.symm.trans hp₂)
    have hg_ev : g =ᶠ[𝓝 z] fun w ↦ ∑ p ∈ T k, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
        rw [hg w hw, hT_sum k]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [d0, (hT_mem k p).mp hp]
    have hd0_d : ∀ a b, DifferentiableAt ℝ (d0 a b) z := fun a b ↦
      ((hd0 a b).contDiffAt (isOpen_ne.mem_nhds (hUne hz))).differentiableAt (by simp)
    have hip_d : ∀ a b, a + b ≤ k → DifferentiableAt ℝ (iteratedPolar a b f) z := fun a b hab ↦
      ((contDiffOn_iteratedPolar hU hUne hf (by omega)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hg_d : DifferentiableAt ℝ g z := by
      have hsum_d : DifferentiableAt ℝ
          (fun w ↦ ∑ p ∈ T k, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) z :=
        DifferentiableAt.fun_sum fun p hp ↦
          (hd0_d p.1 p.2).fun_mul (hip_d p.1 p.2 ((hT_mem k p).mp hp))
      exact hsum_d.congr_of_eventuallyEq hg_ev
    have hsum_rho : ∀ (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 + p.2 ≤ k),
        polarRadialDeriv (fun w ↦ ∑ p ∈ S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) z =
          ∑ p ∈ S, (polarRadialDeriv (d0 p.1 p.2) z * iteratedPolar p.1 p.2 f z +
            d0 p.1 p.2 z * iteratedPolar (p.1 + 1) p.2 f z) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | @insert q S hq ih =>
        intro hS
        have hq_le : q.1 + q.2 ≤ k := hS q (Finset.mem_insert_self q S)
        have hS_le : ∀ p ∈ S, p.1 + p.2 ≤ k := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
        have hfn : (fun w ↦ ∑ p ∈ insert q S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) =
            fun w ↦ d0 q.1 q.2 w * iteratedPolar q.1 q.2 f w +
              ∑ p ∈ S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w := by
          ext w; exact Finset.sum_insert hq
        have hd1 : DifferentiableAt ℝ (fun w ↦ d0 q.1 q.2 w * iteratedPolar q.1 q.2 f w) z :=
          (hd0_d q.1 q.2).fun_mul (hip_d q.1 q.2 hq_le)
        have hd2 : DifferentiableAt ℝ
            (fun w ↦ ∑ p ∈ S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) z :=
          DifferentiableAt.fun_sum fun p hp ↦ (hd0_d p.1 p.2).fun_mul (hip_d p.1 p.2 (hS_le p hp))
        rw [hfn, polarRadialDeriv_add hd1 hd2 (hUne hz),
          polarRadialDeriv_mul (hd0_d q.1 q.2) (hip_d q.1 q.2 hq_le) (hUne hz),
          ih hS_le, Finset.sum_insert hq, iteratedPolar_succ_left]
    have hsum_tau : ∀ (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 + p.2 ≤ k),
        polarAngularDeriv (fun w ↦ ∑ p ∈ S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) z =
          ∑ p ∈ S, (polarAngularDeriv (d0 p.1 p.2) z * iteratedPolar p.1 p.2 f z +
            d0 p.1 p.2 z * iteratedPolar p.1 (p.2 + 1) f z) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | @insert q S hq ih =>
        intro hS
        have hq_le : q.1 + q.2 ≤ k := hS q (Finset.mem_insert_self q S)
        have hS_le : ∀ p ∈ S, p.1 + p.2 ≤ k := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
        have hfn : (fun w ↦ ∑ p ∈ insert q S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) =
            fun w ↦ d0 q.1 q.2 w * iteratedPolar q.1 q.2 f w +
              ∑ p ∈ S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w := by
          ext w; exact Finset.sum_insert hq
        have hd1 : DifferentiableAt ℝ (fun w ↦ d0 q.1 q.2 w * iteratedPolar q.1 q.2 f w) z :=
          (hd0_d q.1 q.2).fun_mul (hip_d q.1 q.2 hq_le)
        have hd2 : DifferentiableAt ℝ
            (fun w ↦ ∑ p ∈ S, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) z :=
          DifferentiableAt.fun_sum fun p hp ↦ (hd0_d p.1 p.2).fun_mul (hip_d p.1 p.2 (hS_le p hp))
        have hsucc : polarAngularDeriv (iteratedPolar q.1 q.2 f) z =
            iteratedPolar q.1 (q.2 + 1) f z :=
          (iteratedPolar_succ_right hU hUne (hf.of_le (by norm_cast; omega)) hz).symm
        rw [hfn, polarAngularDeriv_add hd1 hd2,
          polarAngularDeriv_mul (hd0_d q.1 q.2) (hip_d q.1 q.2 hq_le),
          ih hS_le, Finset.sum_insert hq, hsucc]
    have hgrho : polarRadialDeriv g z =
        ∑ p ∈ T k, (polarRadialDeriv (d0 p.1 p.2) z * iteratedPolar p.1 p.2 f z +
          d0 p.1 p.2 z * iteratedPolar (p.1 + 1) p.2 f z) := by
      have h1 : polarRadialDeriv g z = polarRadialDeriv
          (fun w ↦ ∑ p ∈ T k, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) z := by
        rw [polarRadialDeriv_eq_wirtinger hg_d (hUne hz),
          polarRadialDeriv_eq_wirtinger (hg_d.congr_of_eventuallyEq hg_ev.symm) (hUne hz),
          wirtingerPartial_apply, wirtingerConjPartial_apply,
          hg_ev.wirtingerDeriv_eq, hg_ev.conjWirtingerDeriv_eq]
        rfl
      rw [h1]
      exact hsum_rho (T k) fun p hp ↦ (hT_mem k p).mp hp
    have hgtau : polarAngularDeriv g z =
        ∑ p ∈ T k, (polarAngularDeriv (d0 p.1 p.2) z * iteratedPolar p.1 p.2 f z +
          d0 p.1 p.2 z * iteratedPolar p.1 (p.2 + 1) f z) := by
      have h1 : polarAngularDeriv g z = polarAngularDeriv
          (fun w ↦ ∑ p ∈ T k, d0 p.1 p.2 w * iteratedPolar p.1 p.2 f w) z := by
        rw [polarAngularDeriv_eq_wirtinger hg_d,
          polarAngularDeriv_eq_wirtinger (hg_d.congr_of_eventuallyEq hg_ev.symm),
          wirtingerPartial_apply, wirtingerConjPartial_apply,
          hg_ev.wirtingerDeriv_eq, hg_ev.conjWirtingerDeriv_eq]
        rfl
      rw [h1]
      exact hsum_tau (T k) fun p hp ↦ (hT_mem k p).mp hp
    rw [hgrho, hgtau, hT_sum (k + 1)]
    have hsub : T k ⊆ T (k + 1) := fun p hp ↦
      (hT_mem (k + 1) p).mpr (by have := (hT_mem k p).mp hp; omega)
    have hzero_rho : ∀ p ∈ T (k + 1), p ∉ T k → polarRadialDeriv (d0 p.1 p.2) z = 0 := by
      intro p _ hp
      have hgt : ¬ (p.1 + p.2 ≤ k) := fun h ↦ hp ((hT_mem k p).mpr h)
      have hfn : d0 p.1 p.2 = fun _ ↦ 0 := by ext w; simp [d0, hgt]
      rw [hfn]; simp
    have hzero_tau : ∀ p ∈ T (k + 1), p ∉ T k → polarAngularDeriv (d0 p.1 p.2) z = 0 := by
      intro p _ hp
      have hgt : ¬ (p.1 + p.2 ≤ k) := fun h ↦ hp ((hT_mem k p).mpr h)
      have hfn : d0 p.1 p.2 = fun _ ↦ 0 := by ext w; simp [d0, hgt]
      rw [hfn]; simp
    have hshift1 : ∑ p ∈ T k, a₁ z * (d0 p.1 p.2 z * iteratedPolar (p.1 + 1) p.2 f z) =
        ∑ p ∈ T (k + 1),
          (if 0 < p.1 then a₁ z * d0 (p.1 - 1) p.2 z else 0) * iteratedPolar p.1 p.2 f z := by
      rw [← Finset.sum_filter_add_sum_filter_not (T (k + 1)) (fun p : ℕ × ℕ ↦ 0 < p.1),
        Finset.sum_eq_zero (s := (T (k + 1)).filter (fun p : ℕ × ℕ ↦ ¬ 0 < p.1))
          fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2], add_zero]
      refine Finset.sum_bij (fun p _ ↦ (p.1 + 1, p.2))
        (fun p hp ↦ Finset.mem_filter.mpr
          ⟨(hT_mem (k + 1) _).mpr (by have := (hT_mem k p).mp hp; dsimp; omega), by simp⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by simp only [Prod.mk.injEq] at heq; ext <;> dsimp <;> omega)
        (fun p hp ↦ by
          obtain ⟨hpT, hp1⟩ := Finset.mem_filter.mp hp
          have hle := (hT_mem (k + 1) p).mp hpT
          exact ⟨(p.1 - 1, p.2), (hT_mem k _).mpr (by dsimp; omega),
            Prod.ext (by dsimp; omega) rfl⟩)
        (fun p _ ↦ by simp [mul_assoc])
    have hshift2 : ∑ p ∈ T k, a₂ z * (d0 p.1 p.2 z * iteratedPolar p.1 (p.2 + 1) f z) =
        ∑ p ∈ T (k + 1),
          (if 0 < p.2 then a₂ z * d0 p.1 (p.2 - 1) z else 0) * iteratedPolar p.1 p.2 f z := by
      rw [← Finset.sum_filter_add_sum_filter_not (T (k + 1)) (fun p : ℕ × ℕ ↦ 0 < p.2),
        Finset.sum_eq_zero (s := (T (k + 1)).filter (fun p : ℕ × ℕ ↦ ¬ 0 < p.2))
          fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2], add_zero]
      refine Finset.sum_bij (fun p _ ↦ (p.1, p.2 + 1))
        (fun p hp ↦ Finset.mem_filter.mpr
          ⟨(hT_mem (k + 1) _).mpr (by have := (hT_mem k p).mp hp; dsimp; omega), by simp⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by simp only [Prod.mk.injEq] at heq; ext <;> dsimp <;> omega)
        (fun p hp ↦ by
          obtain ⟨hpT, hp2⟩ := Finset.mem_filter.mp hp
          have hle := (hT_mem (k + 1) p).mp hpT
          exact ⟨(p.1, p.2 - 1), (hT_mem k _).mpr (by dsimp; omega),
            Prod.ext rfl (by dsimp; omega)⟩)
        (fun p _ ↦ by simp [mul_assoc])
    have hstay1 :
        ∑ p ∈ T k, a₁ z * (polarRadialDeriv (d0 p.1 p.2) z * iteratedPolar p.1 p.2 f z) =
        ∑ p ∈ T (k + 1),
          (a₁ z * polarRadialDeriv (d0 p.1 p.2) z) * iteratedPolar p.1 p.2 f z := by
      rw [Finset.sum_subset hsub fun p hp1 hp2 ↦ by rw [hzero_rho p hp1 hp2, zero_mul, mul_zero]]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hstay2 :
        ∑ p ∈ T k, a₂ z * (polarAngularDeriv (d0 p.1 p.2) z * iteratedPolar p.1 p.2 f z) =
        ∑ p ∈ T (k + 1),
          (a₂ z * polarAngularDeriv (d0 p.1 p.2) z) * iteratedPolar p.1 p.2 f z := by
      rw [Finset.sum_subset hsub fun p hp1 hp2 ↦ by rw [hzero_tau p hp1 hp2, zero_mul, mul_zero]]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [hstay1, hshift1, hstay2, hshift2]
    simp only [d', add_mul, Finset.sum_add_distrib]
    ring

/-- Every iterated Wirtinger derivative `iteratedWirtinger m n f` is a universal linear
combination of iterated polar derivatives `iteratedPolar a b f` (`a + b ≤ m + n`) with
`C^∞(ℂ \ {0})` coefficients independent of `f` and `U`. -/
theorem exists_iteratedWirtinger_eq_sum_iteratedPolar (m n : ℕ) :
    ∃ d : ℕ → ℕ → ℂ → ℂ, (∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (d a b) {z : ℂ | z ≠ 0}) ∧
      ∀ {U : Set ℂ}, IsOpen U → U ⊆ {z : ℂ | z ≠ 0} → ∀ {f : ℂ → ℂ},
        ContDiffOn ℝ (m + n : ℕ) f U → ∀ z ∈ U,
          iteratedWirtinger m n f z = ∑ s ∈ Finset.range (m + n + 1),
            ∑ p ∈ Finset.antidiagonal s, d p.1 p.2 z * iteratedPolar p.1 p.2 f z := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero =>
      refine ⟨fun a b _ ↦ if a = 0 ∧ b = 0 then 1 else 0, fun a b ↦ contDiffOn_const, ?_⟩
      intro U _ _ f _ z _; simp [iteratedPolar_zero_zero, iteratedWirtinger_zero_zero]
    | succ n ih =>
      obtain ⟨d, hd, hde⟩ := ih
      have ha₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (‖z‖ : ℂ) * (2 * conj z)⁻¹)
          {z : ℂ | z ≠ 0} :=
        contDiffOn_norm_coe_ne_zero.mul
          ((contDiffOn_const.mul Complex.conjCLE.contDiff.contDiffOn).inv fun _ hz ↦
            mul_ne_zero two_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz))
      have ha₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ Complex.I * (2 * conj z)⁻¹)
          {z : ℂ | z ≠ 0} :=
        contDiffOn_const.mul
          ((contDiffOn_const.mul Complex.conjCLE.contDiff.contDiffOn).inv fun _ hz ↦
            mul_ne_zero two_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz))
      obtain ⟨d', hd', hde'⟩ := polar_lincomb_step (k := 0 + n) ha₁ ha₂ hd
      refine ⟨d', hd', fun {U} hU hUne {f} hf z hz ↦ ?_⟩
      have hf_sub : ContDiffOn ℝ (0 + n : ℕ) f U := hf.of_le (by norm_cast; omega)
      have hcd_prev : ContDiffOn ℝ 1 (iteratedWirtinger 0 n f) U :=
        (contDiffOn_iteratedWirtinger hU hf (by omega)).of_le (by norm_cast; omega)
      have hd_prev : DifferentiableAt ℝ (iteratedWirtinger 0 n f) z :=
        (hcd_prev.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
      have hstep := hde' hU hUne (hf.of_le (by norm_cast))
        (fun w hw ↦ hde hU hUne hf_sub w hw) z hz
      rw [iteratedWirtinger_zero_succ, wirtingerConjPartial_eq_polar hd_prev (hUne hz)]
      calc ((‖z‖ : ℂ) / (2 * conj z)) * polarRadialDeriv (iteratedWirtinger 0 n f) z +
            (Complex.I / (2 * conj z)) * polarAngularDeriv (iteratedWirtinger 0 n f) z
          = ((‖z‖ : ℂ) * (2 * conj z)⁻¹) * polarRadialDeriv (iteratedWirtinger 0 n f) z +
              (Complex.I * (2 * conj z)⁻¹) * polarAngularDeriv (iteratedWirtinger 0 n f) z := by
            simp only [div_eq_mul_inv]
        _ = _ := by rw [hstep, show (0 + n + 1 + 1 : ℕ) = 0 + (n + 1) + 1 by omega]
  | succ m ih =>
    obtain ⟨d, hd, hde⟩ := ih n
    have ha₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (‖z‖ : ℂ) * (2 * z)⁻¹) {z : ℂ | z ≠ 0} :=
      contDiffOn_norm_coe_ne_zero.mul
        ((contDiffOn_const.mul contDiffOn_id).inv fun _ hz ↦ mul_ne_zero two_ne_zero hz)
    have ha₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ -(Complex.I * (2 * z)⁻¹)) {z : ℂ | z ≠ 0} :=
      (contDiffOn_const.mul
        ((contDiffOn_const.mul contDiffOn_id).inv fun _ hz ↦ mul_ne_zero two_ne_zero hz)).neg
    obtain ⟨d', hd', hde'⟩ := polar_lincomb_step (k := m + n) ha₁ ha₂ hd
    refine ⟨d', hd', fun {U} hU hUne {f} hf z hz ↦ ?_⟩
    have hf_sub : ContDiffOn ℝ (m + n : ℕ) f U := hf.of_le (by norm_cast; omega)
    have hcd_prev : ContDiffOn ℝ 1 (iteratedWirtinger m n f) U :=
      (contDiffOn_iteratedWirtinger hU hf (by omega)).of_le (by norm_cast; omega)
    have hd_prev : DifferentiableAt ℝ (iteratedWirtinger m n f) z :=
      (hcd_prev.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hstep := hde' hU hUne (hf.of_le (by norm_cast; omega))
      (fun w hw ↦ hde hU hUne hf_sub w hw) z hz
    rw [iteratedWirtinger_succ_left, wirtingerPartial_eq_polar hd_prev (hUne hz)]
    calc ((‖z‖ : ℂ) / (2 * z)) * polarRadialDeriv (iteratedWirtinger m n f) z -
          (Complex.I / (2 * z)) * polarAngularDeriv (iteratedWirtinger m n f) z
        = ((‖z‖ : ℂ) * (2 * z)⁻¹) * polarRadialDeriv (iteratedWirtinger m n f) z +
            (-(Complex.I * (2 * z)⁻¹)) * polarAngularDeriv (iteratedWirtinger m n f) z := by
          simp only [div_eq_mul_inv, sub_eq_add_neg, neg_mul]
      _ = _ := by rw [hstep, show (m + n + 1 + 1 : ℕ) = m + 1 + n + 1 by omega]

/-! ### 2. Uniform Polar-Wirtinger Norm Equivalence on Concentric Annuli -/

/-- Lower-order `α`-Hölder bound for `iteratedPolar m n f` (`m + n < κ`) on `openAnnulus r R`
contained in `openAnnulus r₀ R₀` (`0 < r₀`). -/
private lemma domainHolderSeminorm_iteratedPolar_lt_le_openAnnulus {κ m n : ℕ} (hmn : m + n < κ)
    {r₀ R₀ r R α : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hR : R ≤ R₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsAnnulusCkHolder κ α (openAnnulus r R) f) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ openAnnulus r R, ∀ w ∈ openAnnulus r R,
      ‖iteratedPolar m n f z - iteratedPolar m n f w‖ ≤ C * ‖z - w‖ ^ α) ∧
    domainHolderSeminorm α (openAnnulus r R) (iteratedPolar m n f) ≤
      (1 + Real.pi / 2) * (1 + r₀⁻¹) * max 1 (2 * R₀) *
        annulusCkHolderNorm κ α (openAnnulus r R) f := by
  set U := openAnnulus r R
  have hU_open : IsOpen U := isOpen_openAnnulus r R
  have hr_pos : 0 < r := hr₀.trans_le hr
  have hUne : U ⊆ {z : ℂ | z ≠ 0} := fun z hz ↦ ne_zero_of_mem_openAnnulus hr_pos.le hz
  have hcd : ContDiffOn ℝ (κ - (m + n) : ℕ) (iteratedPolar m n f) U :=
    contDiffOn_iteratedPolar hU_open hUne hf.1 (by omega)
  have hdiff : DifferentiableOn ℝ (iteratedPolar m n f) U :=
    hcd.differentiableOn (by norm_cast; omega)
  have hM1 := domainSupNorm_iteratedPolar_le (κ := κ) (m := m + 1) (n := n) (by omega) α U f
  have hM2 := domainSupNorm_iteratedPolar_le (κ := κ) (m := m) (n := n + 1) (by omega) α U f
  have hbdd1 := hf.2.1 (m + 1) n (by omega)
  have hbdd2 := hf.2.1 m (n + 1) (by omega)
  have hf_sub : ContDiffOn ℝ (m + n + 1 : ℕ) f U := hf.1.of_le (by exact_mod_cast hmn)
  have hderiv : ∀ z ∈ U, ‖fderiv ℝ (iteratedPolar m n f) z‖ ≤
      (1 + r₀⁻¹) * annulusCkHolderNorm κ α U f := by
    intro z hz
    have hz_ne : z ≠ 0 := hUne hz
    have hnorm_ge : r₀ < ‖z‖ := lt_of_le_of_lt hr (mem_openAnnulus.mp hz).1
    have hda : DifferentiableAt ℝ (iteratedPolar m n f) z :=
      hdiff.differentiableAt (hU_open.mem_nhds hz)
    have h1 : polarRadialDeriv (iteratedPolar m n f) z = iteratedPolar (m + 1) n f z := by
      rw [iteratedPolar_succ_left]
    have h2 : polarAngularDeriv (iteratedPolar m n f) z = iteratedPolar m (n + 1) f z :=
      (iteratedPolar_succ_right hU_open hUne hf_sub hz).symm
    have hdiv2 : 1 / (2 * ‖z‖) ≤ 1 / (2 * r₀) := by
      rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by linarith)
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hdiv1 : ‖z‖ / (2 * ‖z‖) = 1 / 2 := by field_simp [hnz.ne']
    have hw : ‖wirtingerPartial (iteratedPolar m n f) z‖ ≤
        (1 / 2) * ‖iteratedPolar (m + 1) n f z‖ +
          (1 / (2 * r₀)) * ‖iteratedPolar m (n + 1) f z‖ := by
      rw [wirtingerPartial_eq_polar hda hz_ne, h1, h2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_div, norm_div, norm_mul, norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), Complex.norm_I, hdiv1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv2 (norm_nonneg _))
    have hcw : ‖wirtingerConjPartial (iteratedPolar m n f) z‖ ≤
        (1 / 2) * ‖iteratedPolar (m + 1) n f z‖ +
          (1 / (2 * r₀)) * ‖iteratedPolar m (n + 1) f z‖ := by
      rw [wirtingerConjPartial_eq_polar hda hz_ne, h1, h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_div, norm_div, norm_mul, norm_ofNat, Complex.norm_conj,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), Complex.norm_I, hdiv1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv2 (norm_nonneg _))
    have hb1 : ‖iteratedPolar (m + 1) n f z‖ ≤ annulusCkHolderNorm κ α U f :=
      (norm_le_domainSupNorm hbdd1 hz).trans hM1
    have hb2 : ‖iteratedPolar m (n + 1) f z‖ ≤ annulusCkHolderNorm κ α U f :=
      (norm_le_domainSupNorm hbdd2 hz).trans hM2
    calc ‖fderiv ℝ (iteratedPolar m n f) z‖
        ≤ ‖wirtingerPartial (iteratedPolar m n f) z‖ +
            ‖wirtingerConjPartial (iteratedPolar m n f) z‖ := norm_fderiv_le_wirtinger _ _
      _ ≤ ‖iteratedPolar (m + 1) n f z‖ + r₀⁻¹ * ‖iteratedPolar m (n + 1) f z‖ := by
          have h2r : (1 / (2 * r₀)) * ‖iteratedPolar m (n + 1) f z‖ +
              (1 / (2 * r₀)) * ‖iteratedPolar m (n + 1) f z‖ =
              r₀⁻¹ * ‖iteratedPolar m (n + 1) f z‖ := by field_simp [hr₀.ne']; ring
          linarith
      _ ≤ annulusCkHolderNorm κ α U f + r₀⁻¹ * annulusCkHolderNorm κ α U f :=
          add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr hr₀.le))
      _ = (1 + r₀⁻¹) * annulusCkHolderNorm κ α U f := by ring
  have hN_nonneg : 0 ≤ annulusCkHolderNorm κ α U f := annulusCkHolderNorm_nonneg κ α U f
  have hlip : ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedPolar m n f z - iteratedPolar m n f w‖ ≤
        (1 + Real.pi / 2) * ((1 + r₀⁻¹) * annulusCkHolderNorm κ α U f) * ‖z - w‖ := fun z hz w hw ↦
    norm_sub_le_openAnnulus_of_fderiv hr_pos.le (by positivity) hdiff hderiv hz hw
  have hhol : ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedPolar m n f z - iteratedPolar m n f w‖ ≤
        ((1 + Real.pi / 2) * (1 + r₀⁻¹) * max 1 (2 * R₀) *
          annulusCkHolderNorm κ α U f) * ‖z - w‖ ^ α := by
    intro z hz w hw
    have h := norm_sub_le_rpow_of_lipschitz (by positivity) hα0 hα1
      (fun u hu ↦ (mem_openAnnulus.mp hu).2.le.trans hR) hlip hz hw
    linarith
  have hC_nonneg : 0 ≤ (1 + Real.pi / 2) * (1 + r₀⁻¹) * max 1 (2 * R₀) *
      annulusCkHolderNorm κ α U f := by
    have : 0 ≤ max 1 (2 * R₀) := le_trans zero_le_one (le_max_left _ _)
    positivity
  exact ⟨⟨_, hC_nonneg, hhol⟩, domainHolderSeminorm_le hC_nonneg hhol⟩

/-- **Uniform Polar-to-Wirtinger Norm Bound**: for any `κ : ℕ` and `0 < r₀`, there exists a
constant `C > 0` (depending only on `κ, r₀, R₀`, independent of `r, R, α ∈ [0, 1]`, and `f`) such
that on every concentric annulus `openAnnulus r R` with `r₀ ≤ r` and `R ≤ R₀`, every
`f ∈ IsDomainCkHolder κ α (openAnnulus r R)` belongs to `IsAnnulusCkHolder κ α (openAnnulus r R)`
with `annulusCkHolderNorm κ α (openAnnulus r R) f ≤ C * domainCkHolderNorm ...`. -/
theorem exists_annulusCkHolderNorm_le_domainCkHolderNorm (κ : ℕ) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R α : ℝ}, r₀ ≤ r → R ≤ R₀ → 0 ≤ α → α ≤ 1 →
      ∀ {f : ℂ → ℂ}, IsDomainCkHolder κ α (openAnnulus r R) f →
        IsAnnulusCkHolder κ α (openAnnulus r R) f ∧
        annulusCkHolderNorm κ α (openAnnulus r R) f ≤
          C * domainCkHolderNorm κ α (openAnnulus r R) f := by
  classical
  -- Universal `C^∞` coefficients `c m n` and uniform bounds `B m n a b` on `openAnnulus r₀ R₀`.
  choose c hc hce using exists_iteratedPolar_eq_sum_iteratedWirtinger
  choose B hB_nonneg hB_sup hB_hol using fun m n a b ↦
    exists_smooth_annulus_bound (r₀ := r₀) (R₀ := R₀) hr₀ (hc m n a b)
  let K : ℝ := max 1 (2 * (1 + Real.pi / 2) * max 1 (2 * R₀))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_sup : ℝ := ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
    ∑ t ∈ Finset.range (p.1 + p.2 + 1), ∑ q ∈ Finset.antidiagonal t, B p.1 p.2 q.1 q.2
  let C_hol : ℝ := ∑ p ∈ Finset.antidiagonal κ,
    ∑ t ∈ Finset.range (p.1 + p.2 + 1), ∑ q ∈ Finset.antidiagonal t,
      (B p.1 p.2 q.1 q.2 * (K + 1))
  refine ⟨C_sup + C_hol + 1, by
    have h1 : 0 ≤ C_sup := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB_nonneg _ _ _ _
    have h2 : 0 ≤ C_hol := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hB_nonneg _ _ _ _) (by linarith)
    linarith, ?_⟩
  intro r R α hr hR hα0 hα1 f hf
  set U := openAnnulus r R
  have hU_open : IsOpen U := isOpen_openAnnulus r R
  have hU_sub : U ⊆ openAnnulus r₀ R₀ := openAnnulus_mono hr hR
  have hUne : U ⊆ {z : ℂ | z ≠ 0} := fun z hz ↦ ne_zero_of_mem_openAnnulus hr₀.le (hU_sub hz)
  have hN_nonneg : 0 ≤ domainCkHolderNorm κ α U f := domainCkHolderNorm_nonneg κ α U f
  have hterm_sup : ∀ m n : ℕ, m + n ≤ κ → ∀ z ∈ U,
      ‖iteratedPolar m n f z‖ ≤
        (∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t, B m n q.1 q.2) *
          domainCkHolderNorm κ α U f := by
    intro m n hmn z hz
    rw [hce m n hU_open hUne (hf.1.of_le (by norm_cast)) z hz]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_le : q.1 + q.2 ≤ κ := by
      rw [Finset.mem_antidiagonal] at hq; rw [Finset.mem_range] at ht; omega
    rw [norm_mul]
    exact mul_le_mul (hB_sup m n q.1 q.2 z (hU_sub hz))
      ((norm_le_domainSupNorm (hf.2.1 q.1 q.2 hq_le) hz).trans
        (domainSupNorm_iteratedWirtinger_le hq_le α U f))
      (norm_nonneg _) (hB_nonneg m n q.1 q.2)
  have hterm_hol : ∀ m n : ℕ, m + n = κ → ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedPolar m n f z - iteratedPolar m n f w‖ ≤
        (∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t,
          B m n q.1 q.2 * (K + 1)) * domainCkHolderNorm κ α U f * ‖z - w‖ ^ α := by
    intro m n hmn z hz w hw
    rw [hce m n hU_open hUne (hf.1.of_le (by norm_cast; omega)) z hz,
      hce m n hU_open hUne (hf.1.of_le (by norm_cast; omega)) w hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_le : q.1 + q.2 ≤ κ := by
      rw [Finset.mem_antidiagonal] at hq; rw [Finset.mem_range] at ht; omega
    have hq_hol : ‖iteratedWirtinger q.1 q.2 f z - iteratedWirtinger q.1 q.2 f w‖ ≤
        K * domainCkHolderNorm κ α U f * ‖z - w‖ ^ α := by
      rcases lt_or_eq_of_le hq_le with hlt | heq
      · have hlt_b := domainHolderSeminorm_iteratedWirtinger_lt_le_openAnnulus hlt
          (hr₀.le.trans hr) hR hα0 hα1 hf
        have h1 := norm_sub_le_domainHolderSeminorm hlt_b.1 hz hw
        have h2 : domainHolderSeminorm α U (iteratedWirtinger q.1 q.2 f) ≤
            K * domainCkHolderNorm κ α U f :=
          hlt_b.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_nonneg)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _))
      · have h1 := norm_sub_le_domainHolderSeminorm (hf.2.2 q.1 q.2 heq) hz hw
        have h2 : domainHolderSeminorm α U (iteratedWirtinger q.1 q.2 f) ≤
            K * domainCkHolderNorm κ α U f := by
          calc domainHolderSeminorm α U (iteratedWirtinger q.1 q.2 f)
              ≤ 1 * domainCkHolderNorm κ α U f := by
                rw [one_mul]; exact domainHolderSeminorm_iteratedWirtinger_le heq α U f
            _ ≤ K * domainCkHolderNorm κ α U f :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hN_nonneg
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _))
    have hq_sup : ‖iteratedWirtinger q.1 q.2 f w‖ ≤ domainCkHolderNorm κ α U f :=
      (norm_le_domainSupNorm (hf.2.1 q.1 q.2 hq_le) hw).trans
        (domainSupNorm_iteratedWirtinger_le hq_le α U f)
    rw [show c m n q.1 q.2 z * iteratedWirtinger q.1 q.2 f z -
          c m n q.1 q.2 w * iteratedWirtinger q.1 q.2 f w =
        c m n q.1 q.2 z * (iteratedWirtinger q.1 q.2 f z - iteratedWirtinger q.1 q.2 f w) +
        (c m n q.1 q.2 z - c m n q.1 q.2 w) * iteratedWirtinger q.1 q.2 f w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hpart1 : ‖c m n q.1 q.2 z‖ *
          ‖iteratedWirtinger q.1 q.2 f z - iteratedWirtinger q.1 q.2 f w‖ ≤
        B m n q.1 q.2 * (K * domainCkHolderNorm κ α U f * ‖z - w‖ ^ α) :=
      mul_le_mul (hB_sup m n q.1 q.2 z (hU_sub hz)) hq_hol (norm_nonneg _) (hB_nonneg m n q.1 q.2)
    have hpart2 : ‖c m n q.1 q.2 z - c m n q.1 q.2 w‖ * ‖iteratedWirtinger q.1 q.2 f w‖ ≤
        (B m n q.1 q.2 * ‖z - w‖ ^ α) * domainCkHolderNorm κ α U f :=
      mul_le_mul (hB_hol m n q.1 q.2 α hα0 hα1 z (hU_sub hz) w (hU_sub hw)) hq_sup
        (norm_nonneg _) (mul_nonneg (hB_nonneg m n q.1 q.2) (Real.rpow_nonneg (norm_nonneg _) _))
    exact (add_le_add hpart1 hpart2).trans_eq (by ring)
  refine ⟨⟨hf.1, fun m n hmn ↦ ?_, fun m n hmn ↦ ?_⟩, ?_⟩
  · refine ⟨(∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t, B m n q.1 q.2) *
        domainCkHolderNorm κ α U f, fun _ ⟨z, hz, hr'⟩ ↦ hr' ▸ hterm_sup m n hmn z hz⟩
  · refine ⟨(∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t,
        B m n q.1 q.2 * (K + 1)) * domainCkHolderNorm κ α U f,
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hB_nonneg _ _ _ _) (by linarith)) hN_nonneg,
      hterm_hol m n hmn⟩
  · rw [annulusCkHolderNorm_def]
    have h1 : ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
          domainSupNorm U (iteratedPolar p.1 p.2 f) ≤ C_sup * domainCkHolderNorm κ α U f := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_le : p.1 + p.2 ≤ κ := by
        rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
      exact domainSupNorm_le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        hB_nonneg _ _ _ _) hN_nonneg) (hterm_sup p.1 p.2 hp_le)
    have h2 : ∑ p ∈ Finset.antidiagonal κ, domainHolderSeminorm α U (iteratedPolar p.1 p.2 f) ≤
        C_hol * domainCkHolderNorm κ α U f := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_eq : p.1 + p.2 = κ := Finset.mem_antidiagonal.mp hp
      exact domainHolderSeminorm_le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
        fun _ _ ↦ mul_nonneg (hB_nonneg _ _ _ _) (by linarith)) hN_nonneg) (hterm_hol p.1 p.2 hp_eq)
    nlinarith

/-- **Uniform Wirtinger-to-Polar Norm Bound**: for any `κ : ℕ` and `0 < r₀`, there exists a
constant `C > 0` (depending only on `κ, r₀, R₀`, independent of `r, R, α ∈ [0, 1]`, and `f`) such
that on every concentric annulus `openAnnulus r R` with `r₀ ≤ r` and `R ≤ R₀`, every
`f ∈ IsAnnulusCkHolder κ α (openAnnulus r R)` belongs to `IsDomainCkHolder κ α (openAnnulus r R)`
with `domainCkHolderNorm κ α (openAnnulus r R) f ≤ C * annulusCkHolderNorm ...`. -/
theorem exists_domainCkHolderNorm_le_annulusCkHolderNorm (κ : ℕ) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R α : ℝ}, r₀ ≤ r → R ≤ R₀ → 0 ≤ α → α ≤ 1 →
      ∀ {f : ℂ → ℂ}, IsAnnulusCkHolder κ α (openAnnulus r R) f →
        IsDomainCkHolder κ α (openAnnulus r R) f ∧
        domainCkHolderNorm κ α (openAnnulus r R) f ≤
          C * annulusCkHolderNorm κ α (openAnnulus r R) f := by
  classical
  choose d hd hde using exists_iteratedWirtinger_eq_sum_iteratedPolar
  choose B hB_nonneg hB_sup hB_hol using fun m n a b ↦
    exists_smooth_annulus_bound (r₀ := r₀) (R₀ := R₀) hr₀ (hd m n a b)
  let K : ℝ := max 1 ((1 + Real.pi / 2) * (1 + r₀⁻¹) * max 1 (2 * R₀))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_sup : ℝ := ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
    ∑ t ∈ Finset.range (p.1 + p.2 + 1), ∑ q ∈ Finset.antidiagonal t, B p.1 p.2 q.1 q.2
  let C_hol : ℝ := ∑ p ∈ Finset.antidiagonal κ,
    ∑ t ∈ Finset.range (p.1 + p.2 + 1), ∑ q ∈ Finset.antidiagonal t,
      (B p.1 p.2 q.1 q.2 * (K + 1))
  refine ⟨C_sup + C_hol + 1, by
    have h1 : 0 ≤ C_sup := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB_nonneg _ _ _ _
    have h2 : 0 ≤ C_hol := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hB_nonneg _ _ _ _) (by linarith)
    linarith, ?_⟩
  intro r R α hr hR hα0 hα1 f hf
  set U := openAnnulus r R
  have hU_open : IsOpen U := isOpen_openAnnulus r R
  have hU_sub : U ⊆ openAnnulus r₀ R₀ := openAnnulus_mono hr hR
  have hUne : U ⊆ {z : ℂ | z ≠ 0} := fun z hz ↦ ne_zero_of_mem_openAnnulus hr₀.le (hU_sub hz)
  have hN_nonneg : 0 ≤ annulusCkHolderNorm κ α U f := annulusCkHolderNorm_nonneg κ α U f
  have hterm_sup : ∀ m n : ℕ, m + n ≤ κ → ∀ z ∈ U,
      ‖iteratedWirtinger m n f z‖ ≤
        (∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t, B m n q.1 q.2) *
          annulusCkHolderNorm κ α U f := by
    intro m n hmn z hz
    rw [hde m n hU_open hUne (hf.1.of_le (by norm_cast)) z hz]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_le : q.1 + q.2 ≤ κ := by
      rw [Finset.mem_antidiagonal] at hq; rw [Finset.mem_range] at ht; omega
    rw [norm_mul]
    exact mul_le_mul (hB_sup m n q.1 q.2 z (hU_sub hz))
      ((norm_le_domainSupNorm (hf.2.1 q.1 q.2 hq_le) hz).trans
        (domainSupNorm_iteratedPolar_le hq_le α U f))
      (norm_nonneg _) (hB_nonneg m n q.1 q.2)
  have hterm_hol : ∀ m n : ℕ, m + n = κ → ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤
        (∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t,
          B m n q.1 q.2 * (K + 1)) * annulusCkHolderNorm κ α U f * ‖z - w‖ ^ α := by
    intro m n hmn z hz w hw
    rw [hde m n hU_open hUne (hf.1.of_le (by norm_cast; omega)) z hz,
      hde m n hU_open hUne (hf.1.of_le (by norm_cast; omega)) w hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_le : q.1 + q.2 ≤ κ := by
      rw [Finset.mem_antidiagonal] at hq; rw [Finset.mem_range] at ht; omega
    have hq_hol : ‖iteratedPolar q.1 q.2 f z - iteratedPolar q.1 q.2 f w‖ ≤
        K * annulusCkHolderNorm κ α U f * ‖z - w‖ ^ α := by
      rcases lt_or_eq_of_le hq_le with hlt | heq
      · have hlt_b := domainHolderSeminorm_iteratedPolar_lt_le_openAnnulus hlt hr₀ hr hR hα0 hα1 hf
        have h1 := norm_sub_le_domainHolderSeminorm hlt_b.1 hz hw
        have h2 : domainHolderSeminorm α U (iteratedPolar q.1 q.2 f) ≤
            K * annulusCkHolderNorm κ α U f :=
          hlt_b.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_nonneg)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _))
      · have h1 := norm_sub_le_domainHolderSeminorm (hf.2.2 q.1 q.2 heq) hz hw
        have h2 : domainHolderSeminorm α U (iteratedPolar q.1 q.2 f) ≤
            K * annulusCkHolderNorm κ α U f := by
          calc domainHolderSeminorm α U (iteratedPolar q.1 q.2 f)
              ≤ 1 * annulusCkHolderNorm κ α U f := by
                rw [one_mul]; exact domainHolderSeminorm_iteratedPolar_le heq α U f
            _ ≤ K * annulusCkHolderNorm κ α U f :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hN_nonneg
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _))
    have hq_sup : ‖iteratedPolar q.1 q.2 f w‖ ≤ annulusCkHolderNorm κ α U f :=
      (norm_le_domainSupNorm (hf.2.1 q.1 q.2 hq_le) hw).trans
        (domainSupNorm_iteratedPolar_le hq_le α U f)
    rw [show d m n q.1 q.2 z * iteratedPolar q.1 q.2 f z -
          d m n q.1 q.2 w * iteratedPolar q.1 q.2 f w =
        d m n q.1 q.2 z * (iteratedPolar q.1 q.2 f z - iteratedPolar q.1 q.2 f w) +
        (d m n q.1 q.2 z - d m n q.1 q.2 w) * iteratedPolar q.1 q.2 f w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hpart1 : ‖d m n q.1 q.2 z‖ *
          ‖iteratedPolar q.1 q.2 f z - iteratedPolar q.1 q.2 f w‖ ≤
        B m n q.1 q.2 * (K * annulusCkHolderNorm κ α U f * ‖z - w‖ ^ α) :=
      mul_le_mul (hB_sup m n q.1 q.2 z (hU_sub hz)) hq_hol (norm_nonneg _) (hB_nonneg m n q.1 q.2)
    have hpart2 : ‖d m n q.1 q.2 z - d m n q.1 q.2 w‖ * ‖iteratedPolar q.1 q.2 f w‖ ≤
        (B m n q.1 q.2 * ‖z - w‖ ^ α) * annulusCkHolderNorm κ α U f :=
      mul_le_mul (hB_hol m n q.1 q.2 α hα0 hα1 z (hU_sub hz) w (hU_sub hw)) hq_sup
        (norm_nonneg _) (mul_nonneg (hB_nonneg m n q.1 q.2) (Real.rpow_nonneg (norm_nonneg _) _))
    exact (add_le_add hpart1 hpart2).trans_eq (by ring)
  refine ⟨⟨hf.1, fun m n hmn ↦ ?_, fun m n hmn ↦ ?_⟩, ?_⟩
  · refine ⟨(∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t, B m n q.1 q.2) *
        annulusCkHolderNorm κ α U f, fun _ ⟨z, hz, hr'⟩ ↦ hr' ▸ hterm_sup m n hmn z hz⟩
  · refine ⟨(∑ t ∈ Finset.range (m + n + 1), ∑ q ∈ Finset.antidiagonal t,
        B m n q.1 q.2 * (K + 1)) * annulusCkHolderNorm κ α U f,
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hB_nonneg _ _ _ _) (by linarith)) hN_nonneg,
      hterm_hol m n hmn⟩
  · rw [domainCkHolderNorm_def]
    have h1 : ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
          domainSupNorm U (iteratedWirtinger p.1 p.2 f) ≤ C_sup * annulusCkHolderNorm κ α U f := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_le : p.1 + p.2 ≤ κ := by
        rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
      exact domainSupNorm_le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        hB_nonneg _ _ _ _) hN_nonneg) (hterm_sup p.1 p.2 hp_le)
    have h2 : ∑ p ∈ Finset.antidiagonal κ,
          domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 f) ≤
        C_hol * annulusCkHolderNorm κ α U f := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_eq : p.1 + p.2 = κ := Finset.mem_antidiagonal.mp hp
      exact domainHolderSeminorm_le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
        fun _ _ ↦ mul_nonneg (hB_nonneg _ _ _ _) (by linarith)) hN_nonneg) (hterm_hol p.1 p.2 hp_eq)
    nlinarith

/-- On any open annulus `openAnnulus r R` (`0 < r`), `IsAnnulusCkHolder` and `IsDomainCkHolder`
coincide for every `κ : ℕ` and `α ∈ [0, 1]`. -/
theorem isAnnulusCkHolder_iff_isDomainCkHolder (κ : ℕ) {r R α : ℝ} (hr : 0 < r)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : ℂ → ℂ) :
    IsAnnulusCkHolder κ α (openAnnulus r R) f ↔ IsDomainCkHolder κ α (openAnnulus r R) f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨_, _, h⟩ := exists_domainCkHolderNorm_le_annulusCkHolderNorm (r₀ := r) (R₀ := R) κ hr
    exact (h le_rfl le_rfl hα0 hα1 hf).1
  · obtain ⟨_, _, h⟩ := exists_annulusCkHolderNorm_le_domainCkHolderNorm (r₀ := r) (R₀ := R) κ hr
    exact (h le_rfl le_rfl hα0 hα1 hf).1

/-! ### 3. Banach-Algebra Structure on Domain and Annular $C^{\kappa,\alpha}$ Spaces -/

/-- Linearity and conjugation formulas for `iteratedWirtinger m n`. -/
theorem iteratedWirtinger_add {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {m n : ℕ}
    (hf : ContDiffOn ℝ (m + n : ℕ) f U) (hg : ContDiffOn ℝ (m + n : ℕ) g U) {z : ℂ} (hz : z ∈ U) :
    iteratedWirtinger m n (fun w ↦ f w + g w) z =
      iteratedWirtinger m n f z + iteratedWirtinger m n g z := by
  induction m generalizing z with
  | zero =>
    induction n generalizing z with
    | zero => simp [iteratedWirtinger_zero_zero]
    | succ n ih =>
      have hf_sub : ContDiffOn ℝ (0 + n : ℕ) f U := hf.of_le (by norm_cast; omega)
      have hg_sub : ContDiffOn ℝ (0 + n : ℕ) g U := hg.of_le (by norm_cast; omega)
      have hev : iteratedWirtinger 0 n (fun w ↦ f w + g w) =ᶠ[𝓝 z]
          fun w ↦ iteratedWirtinger 0 n f w + iteratedWirtinger 0 n g w :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hg_sub hw
      have hdf : DifferentiableAt ℝ (iteratedWirtinger 0 n f) z :=
        ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
      have hdg : DifferentiableAt ℝ (iteratedWirtinger 0 n g) z :=
        ((contDiffOn_iteratedWirtinger hU hg (by omega)).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
      rw [iteratedWirtinger_zero_succ, iteratedWirtinger_zero_succ, iteratedWirtinger_zero_succ,
        wirtingerConjPartial_apply, hev.conjWirtingerDeriv_eq, ← wirtingerConjPartial_apply,
        wirtingerConjPartial_add hdf hdg]
  | succ m ih =>
    have hf_sub : ContDiffOn ℝ (m + n : ℕ) f U := hf.of_le (by norm_cast; omega)
    have hg_sub : ContDiffOn ℝ (m + n : ℕ) g U := hg.of_le (by norm_cast; omega)
    have hev : iteratedWirtinger m n (fun w ↦ f w + g w) =ᶠ[𝓝 z]
        fun w ↦ iteratedWirtinger m n f w + iteratedWirtinger m n g w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hg_sub hw
    have hdf : DifferentiableAt ℝ (iteratedWirtinger m n f) z :=
      ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hdg : DifferentiableAt ℝ (iteratedWirtinger m n g) z :=
      ((contDiffOn_iteratedWirtinger hU hg (by omega)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    rw [iteratedWirtinger_succ_left, iteratedWirtinger_succ_left, iteratedWirtinger_succ_left,
      wirtingerPartial_apply, hev.wirtingerDeriv_eq, ← wirtingerPartial_apply,
      wirtingerPartial_add hdf hdg]

theorem iteratedWirtinger_const_mul (c : ℂ) {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {m n : ℕ}
    (hf : ContDiffOn ℝ (m + n : ℕ) f U) {z : ℂ} (hz : z ∈ U) :
    iteratedWirtinger m n (fun w ↦ c * f w) z = c * iteratedWirtinger m n f z := by
  induction m generalizing z with
  | zero =>
    induction n generalizing z with
    | zero => simp [iteratedWirtinger_zero_zero]
    | succ n ih =>
      have hf_sub : ContDiffOn ℝ (0 + n : ℕ) f U := hf.of_le (by norm_cast; omega)
      have hev : iteratedWirtinger 0 n (fun w ↦ c * f w) =ᶠ[𝓝 z]
          fun w ↦ c * iteratedWirtinger 0 n f w :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hw
      rw [iteratedWirtinger_zero_succ, iteratedWirtinger_zero_succ, wirtingerConjPartial_apply,
        hev.conjWirtingerDeriv_eq, ← wirtingerConjPartial_apply, wirtingerConjPartial_const_mul]
  | succ m ih =>
    have hf_sub : ContDiffOn ℝ (m + n : ℕ) f U := hf.of_le (by norm_cast; omega)
    have hev : iteratedWirtinger m n (fun w ↦ c * f w) =ᶠ[𝓝 z]
        fun w ↦ c * iteratedWirtinger m n f w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hw
    have hdf : DifferentiableAt ℝ (iteratedWirtinger m n f) z :=
      ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    rw [iteratedWirtinger_succ_left, iteratedWirtinger_succ_left, wirtingerPartial_apply,
      hev.wirtingerDeriv_eq, ← wirtingerPartial_apply, wirtingerPartial_const_mul c hdf]

theorem iteratedWirtinger_conj {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {m n : ℕ}
    (hf : ContDiffOn ℝ (m + n : ℕ) f U) {z : ℂ} (hz : z ∈ U) :
    iteratedWirtinger m n (fun w ↦ conj (f w)) z = conj (iteratedWirtinger n m f z) := by
  induction m generalizing n z with
  | zero =>
    induction n generalizing z with
    | zero => simp [iteratedWirtinger_zero_zero]
    | succ n ih =>
      have hf_sub : ContDiffOn ℝ (0 + n : ℕ) f U := hf.of_le (by norm_cast; omega)
      have hev : iteratedWirtinger 0 n (fun w ↦ conj (f w)) =ᶠ[𝓝 z]
          fun w ↦ conj (iteratedWirtinger n 0 f w) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hw
      have hdf : DifferentiableAt ℝ (iteratedWirtinger n 0 f) z :=
        ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
      rw [iteratedWirtinger_zero_succ, wirtingerConjPartial_apply, hev.conjWirtingerDeriv_eq,
        ← wirtingerConjPartial_apply, wirtingerConjPartial_conj hdf, ← iteratedWirtinger_succ_left]
  | succ m ih =>
    have hf_sub : ContDiffOn ℝ (m + n : ℕ) f U := hf.of_le (by norm_cast; omega)
    have hev : iteratedWirtinger m n (fun w ↦ conj (f w)) =ᶠ[𝓝 z]
        fun w ↦ conj (iteratedWirtinger n m f w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hw
    have hdf : DifferentiableAt ℝ (iteratedWirtinger n m f) z :=
      ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hsucc : wirtingerConjPartial (iteratedWirtinger n m f) z =
        iteratedWirtinger n (m + 1) f z :=
      (iteratedWirtinger_succ_right hU (hf.of_le (by norm_cast; omega)) hz).symm
    rw [iteratedWirtinger_succ_left, wirtingerPartial_apply, hev.wirtingerDeriv_eq,
      ← wirtingerPartial_apply, wirtingerPartial_conj hdf, hsucc]

private lemma pascal_leibniz_sum (n : ℕ) (a b : ℕ → ℂ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * (a (j + 1) * b (n - j) + a j * b (n - j + 1)) =
      ∑ j ∈ Finset.range (n + 1 + 1), ((n + 1).choose j : ℂ) * a j * b (n + 1 - j) := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (a (j + 1) * b (n - j)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * a (j + 1) * b (n + 1 - (j + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ]; ring
  have h2 : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (a j * b (n - j + 1)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * a j * b (n + 1 - j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j ≤ n := by rw [Finset.mem_range] at hj; omega
      rw [show n - j + 1 = n + 1 - j by omega]; ring
  rw [h1, h2,
    Finset.sum_range_succ' (fun j ↦ (n.choose j : ℂ) * a j * b (n + 1 - j)) n,
    Finset.sum_range_succ (fun j ↦ (n.choose j : ℂ) * a (j + 1) * b (n + 1 - (j + 1))) n,
    Finset.sum_range_succ' (fun j ↦ ((n + 1).choose j : ℂ) * a j * b (n + 1 - j)) (n + 1),
    Finset.sum_range_succ
      (fun j ↦ ((n + 1).choose (j + 1) : ℂ) * a (j + 1) * b (n + 1 - (j + 1))) n]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.sub_zero]
  have hmid : ∑ j ∈ Finset.range n, (n.choose j : ℂ) * a (j + 1) * b (n + 1 - (j + 1)) +
        ∑ j ∈ Finset.range n, (n.choose (j + 1) : ℂ) * a (j + 1) * b (n + 1 - (j + 1)) =
      ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1) : ℂ) * a (j + 1) * b (n + 1 - (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]; ring
  linear_combination hmid

/-- **Leibniz rule for iterated Wirtinger derivatives**:
`∂^m ∂̄^n (f g) = ∑_{i=0}^m ∑_{j=0}^n C(m,i) C(n,j) (∂^i ∂̄^j f) (∂^{m-i} ∂̄^{n-j} g)`. -/
theorem iteratedWirtinger_mul {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {m n : ℕ}
    (hf : ContDiffOn ℝ (m + n : ℕ) f U) (hg : ContDiffOn ℝ (m + n : ℕ) g U) {z : ℂ} (hz : z ∈ U) :
    iteratedWirtinger m n (fun w ↦ f w * g w) z =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        (m.choose i : ℂ) * (n.choose j : ℂ) *
          iteratedWirtinger i j f z * iteratedWirtinger (m - i) (n - j) g z := by
  induction m generalizing z with
  | zero =>
    induction n generalizing z with
    | zero => simp [iteratedWirtinger_zero_zero]
    | succ n ih =>
      have hf_sub : ContDiffOn ℝ (0 + n : ℕ) f U := hf.of_le (by norm_cast; omega)
      have hg_sub : ContDiffOn ℝ (0 + n : ℕ) g U := hg.of_le (by norm_cast; omega)
      have hev : iteratedWirtinger 0 n (fun w ↦ f w * g w) =ᶠ[𝓝 z]
          fun w ↦ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
            iteratedWirtinger 0 j f w * iteratedWirtinger 0 (n - j) g w :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
          simpa using ih hf_sub hg_sub hw
      have hdf : ∀ j ≤ n, DifferentiableAt ℝ (iteratedWirtinger 0 j f) z := fun j hj ↦
        ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
      have hdg : ∀ j ≤ n, DifferentiableAt ℝ (iteratedWirtinger 0 (n - j) g) z := fun j hj ↦
        ((contDiffOn_iteratedWirtinger hU hg (by omega)).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
      have hsum_cw : ∀ (S : Finset ℕ), (∀ j ∈ S, j ≤ n) →
          wirtingerConjPartial (fun w ↦ ∑ j ∈ S, (n.choose j : ℂ) *
              iteratedWirtinger 0 j f w * iteratedWirtinger 0 (n - j) g w) z =
            ∑ j ∈ S, (n.choose j : ℂ) *
              (iteratedWirtinger 0 (j + 1) f z * iteratedWirtinger 0 (n - j) g z +
                iteratedWirtinger 0 j f z * iteratedWirtinger 0 (n - j + 1) g z) := by
        classical
        intro S
        induction S using Finset.induction with
        | empty =>
          intro _; rw [Finset.sum_empty]
          change wirtingerConjPartial (fun _ ↦ 0) z = 0
          rw [wirtingerConjPartial_apply, TauCeti.conjWirtingerDeriv_apply,
            (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
        | @insert j S hj ihS =>
          intro hS
          have hjn : j ≤ n := hS j (Finset.mem_insert_self j S)
          have hS' : ∀ k ∈ S, k ≤ n := fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
          have hfn : (fun w ↦ ∑ k ∈ insert j S, (n.choose k : ℂ) *
                iteratedWirtinger 0 k f w * iteratedWirtinger 0 (n - k) g w) =
              fun w ↦ (n.choose j : ℂ) *
                (iteratedWirtinger 0 j f w * iteratedWirtinger 0 (n - j) g w) +
                ∑ k ∈ S, (n.choose k : ℂ) *
                  iteratedWirtinger 0 k f w * iteratedWirtinger 0 (n - k) g w := by
            ext w; rw [Finset.sum_insert hj]; ring
          have hd1 : DifferentiableAt ℝ (fun w ↦ (n.choose j : ℂ) *
              (iteratedWirtinger 0 j f w * iteratedWirtinger 0 (n - j) g w)) z :=
            (differentiableAt_const _).fun_mul ((hdf j hjn).fun_mul (hdg j hjn))
          have hd2 : DifferentiableAt ℝ (fun w ↦ ∑ k ∈ S, (n.choose k : ℂ) *
              iteratedWirtinger 0 k f w * iteratedWirtinger 0 (n - k) g w) z :=
            DifferentiableAt.fun_sum fun k hk ↦
              ((differentiableAt_const _).fun_mul (hdf k (hS' k hk))).fun_mul (hdg k (hS' k hk))
          rw [hfn, wirtingerConjPartial_add hd1 hd2, wirtingerConjPartial_const_mul,
            wirtingerConjPartial_mul (hdf j hjn) (hdg j hjn), ihS hS', Finset.sum_insert hj,
            ← iteratedWirtinger_zero_succ, ← iteratedWirtinger_zero_succ]
          ring
      rw [iteratedWirtinger_zero_succ, wirtingerConjPartial_apply, hev.conjWirtingerDeriv_eq,
        ← wirtingerConjPartial_apply, hsum_cw (Finset.range (n + 1)) (fun j hj ↦ by
          rw [Finset.mem_range] at hj; omega)]
      simpa using pascal_leibniz_sum n (fun j ↦ iteratedWirtinger 0 j f z)
        (fun j ↦ iteratedWirtinger 0 j g z)
  | succ m ih =>
    have hf_sub : ContDiffOn ℝ (m + n : ℕ) f U := hf.of_le (by norm_cast; omega)
    have hg_sub : ContDiffOn ℝ (m + n : ℕ) g U := hg.of_le (by norm_cast; omega)
    have hev : iteratedWirtinger m n (fun w ↦ f w * g w) =ᶠ[𝓝 z]
        fun w ↦ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          (m.choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hg_sub hw
    have hdf : ∀ i ≤ m, ∀ j ≤ n, DifferentiableAt ℝ (iteratedWirtinger i j f) z := fun i hi j hj ↦
      ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hdg : ∀ i ≤ m, ∀ j ≤ n, DifferentiableAt ℝ (iteratedWirtinger (m - i) (n - j) g) z :=
      fun i hi j hj ↦
        ((contDiffOn_iteratedWirtinger hU hg (by omega)).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hsum_inner : ∀ i ≤ m, ∀ (S : Finset ℕ), (∀ j ∈ S, j ≤ n) →
        wirtingerPartial (fun w ↦ ∑ j ∈ S, (m.choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w) z =
          ∑ j ∈ S, (m.choose i : ℂ) * (n.choose j : ℂ) *
            (iteratedWirtinger (i + 1) j f z * iteratedWirtinger (m - i) (n - j) g z +
              iteratedWirtinger i j f z * iteratedWirtinger (m - i + 1) (n - j) g z) := by
      classical
      intro i hi S
      induction S using Finset.induction with
      | empty =>
        intro _; rw [Finset.sum_empty]
        change wirtingerPartial (fun _ ↦ 0) z = 0
        rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
          (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
      | @insert j S hj ihS =>
        intro hS
        have hjn : j ≤ n := hS j (Finset.mem_insert_self j S)
        have hS' : ∀ k ∈ S, k ≤ n := fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
        have hfn : (fun w ↦ ∑ k ∈ insert j S, (m.choose i : ℂ) * (n.choose k : ℂ) *
              iteratedWirtinger i k f w * iteratedWirtinger (m - i) (n - k) g w) =
            fun w ↦ ((m.choose i : ℂ) * (n.choose j : ℂ)) *
              (iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w) +
              ∑ k ∈ S, (m.choose i : ℂ) * (n.choose k : ℂ) *
                iteratedWirtinger i k f w * iteratedWirtinger (m - i) (n - k) g w := by
          ext w; rw [Finset.sum_insert hj]; ring
        have hd1 : DifferentiableAt ℝ (fun w ↦ ((m.choose i : ℂ) * (n.choose j : ℂ)) *
            (iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w)) z :=
          (differentiableAt_const _).fun_mul ((hdf i hi j hjn).fun_mul (hdg i hi j hjn))
        have hd2 : DifferentiableAt ℝ (fun w ↦ ∑ k ∈ S, (m.choose i : ℂ) * (n.choose k : ℂ) *
            iteratedWirtinger i k f w * iteratedWirtinger (m - i) (n - k) g w) z :=
          DifferentiableAt.fun_sum fun k hk ↦
            ((differentiableAt_const _).fun_mul (hdf i hi k (hS' k hk))).fun_mul
              (hdg i hi k (hS' k hk))
        rw [hfn, wirtingerPartial_add hd1 hd2,
          wirtingerPartial_const_mul _ ((hdf i hi j hjn).fun_mul (hdg i hi j hjn)),
          wirtingerPartial_mul (hdf i hi j hjn) (hdg i hi j hjn), ihS hS', Finset.sum_insert hj,
          ← iteratedWirtinger_succ_left, ← iteratedWirtinger_succ_left]
        ring
    have hsum_outer : ∀ (S : Finset ℕ), (∀ i ∈ S, i ≤ m) →
        wirtingerPartial (fun w ↦ ∑ i ∈ S, ∑ j ∈ Finset.range (n + 1),
            (m.choose i : ℂ) * (n.choose j : ℂ) *
              iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w) z =
          ∑ i ∈ S, ∑ j ∈ Finset.range (n + 1), (m.choose i : ℂ) * (n.choose j : ℂ) *
            (iteratedWirtinger (i + 1) j f z * iteratedWirtinger (m - i) (n - j) g z +
              iteratedWirtinger i j f z * iteratedWirtinger (m - i + 1) (n - j) g z) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _; rw [Finset.sum_empty]
        change wirtingerPartial (fun _ ↦ 0) z = 0
        rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
          (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
      | @insert i S hi ihS =>
        intro hS
        have him : i ≤ m := hS i (Finset.mem_insert_self i S)
        have hS' : ∀ k ∈ S, k ≤ m := fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
        have hfn : (fun w ↦ ∑ k ∈ insert i S, ∑ j ∈ Finset.range (n + 1),
              (m.choose k : ℂ) * (n.choose j : ℂ) *
                iteratedWirtinger k j f w * iteratedWirtinger (m - k) (n - j) g w) =
            fun w ↦ (∑ j ∈ Finset.range (n + 1), (m.choose i : ℂ) * (n.choose j : ℂ) *
                iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w) +
              ∑ k ∈ S, ∑ j ∈ Finset.range (n + 1), (m.choose k : ℂ) * (n.choose j : ℂ) *
                iteratedWirtinger k j f w * iteratedWirtinger (m - k) (n - j) g w := by
          ext w; exact Finset.sum_insert hi
        have hd1 : DifferentiableAt ℝ (fun w ↦ ∑ j ∈ Finset.range (n + 1),
            (m.choose i : ℂ) * (n.choose j : ℂ) *
              iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w) z :=
          DifferentiableAt.fun_sum fun j hj ↦
            ((differentiableAt_const _).fun_mul
              (hdf i him j (by rw [Finset.mem_range] at hj; omega))).fun_mul
              (hdg i him j (by rw [Finset.mem_range] at hj; omega))
        have hd2 : DifferentiableAt ℝ (fun w ↦ ∑ k ∈ S, ∑ j ∈ Finset.range (n + 1),
            (m.choose k : ℂ) * (n.choose j : ℂ) *
              iteratedWirtinger k j f w * iteratedWirtinger (m - k) (n - j) g w) z :=
          DifferentiableAt.fun_sum fun k hk ↦ DifferentiableAt.fun_sum fun j hj ↦
            ((differentiableAt_const _).fun_mul (hdf k (hS' k hk) j
              (by rw [Finset.mem_range] at hj; omega))).fun_mul
              (hdg k (hS' k hk) j (by rw [Finset.mem_range] at hj; omega))
        rw [hfn, wirtingerPartial_add hd1 hd2, hsum_inner i him (Finset.range (n + 1))
          (fun j hj ↦ by rw [Finset.mem_range] at hj; omega), ihS hS', Finset.sum_insert hi]
    rw [iteratedWirtinger_succ_left, wirtingerPartial_apply, hev.wirtingerDeriv_eq,
      ← wirtingerPartial_apply, hsum_outer (Finset.range (m + 1))
        (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (m + 1 + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp := pascal_leibniz_sum m (fun i ↦ iteratedWirtinger i j f z)
      (fun i ↦ iteratedWirtinger i (n - j) g z)
    calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * (n.choose j : ℂ) *
            (iteratedWirtinger (i + 1) j f z * iteratedWirtinger (m - i) (n - j) g z +
              iteratedWirtinger i j f z * iteratedWirtinger (m - i + 1) (n - j) g z)
        = (n.choose j : ℂ) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) *
            (iteratedWirtinger (i + 1) j f z * iteratedWirtinger (m - i) (n - j) g z +
              iteratedWirtinger i j f z * iteratedWirtinger (m - i + 1) (n - j) g z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (n.choose j : ℂ) * ∑ i ∈ Finset.range (m + 1 + 1), ((m + 1).choose i : ℂ) *
            iteratedWirtinger i j f z * iteratedWirtinger (m + 1 - i) (n - j) g z := by rw [hp]
      _ = ∑ i ∈ Finset.range (m + 1 + 1), ((m + 1).choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f z * iteratedWirtinger (m + 1 - i) (n - j) g z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Vector-space and conjugation closure for `IsDomainCkHolder` on any open set `U`. -/
theorem IsDomainCkHolder.add {κ : ℕ} {α : ℝ} {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : IsDomainCkHolder κ α U f) (hg : IsDomainCkHolder κ α U g) :
    IsDomainCkHolder κ α U (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, fun m n hmn ↦ ?_, fun m n hmn ↦ ?_⟩
  · obtain ⟨Mf, hMf⟩ := hf.2.1 m n hmn
    obtain ⟨Mg, hMg⟩ := hg.2.1 m n hmn
    refine ⟨Mf + Mg, fun _ ⟨z, hz, hr⟩ ↦ ?_⟩
    rw [← hr]; dsimp only
    rw [iteratedWirtinger_add hU (hf.1.of_le (by norm_cast)) (hg.1.of_le (by norm_cast)) hz]
    exact (norm_add_le _ _).trans (add_le_add (hMf ⟨z, hz, rfl⟩) (hMg ⟨z, hz, rfl⟩))
  · obtain ⟨Cf, hCf0, hCf⟩ := hf.2.2 m n hmn
    obtain ⟨Cg, hCg0, hCg⟩ := hg.2.2 m n hmn
    refine ⟨Cf + Cg, add_nonneg hCf0 hCg0, fun z hz w hw ↦ ?_⟩
    rw [iteratedWirtinger_add hU (hf.1.of_le (by norm_cast; omega))
        (hg.1.of_le (by norm_cast; omega)) hz,
      iteratedWirtinger_add hU (hf.1.of_le (by norm_cast; omega))
        (hg.1.of_le (by norm_cast; omega)) hw,
      show (iteratedWirtinger m n f z + iteratedWirtinger m n g z) -
          (iteratedWirtinger m n f w + iteratedWirtinger m n g w) =
        (iteratedWirtinger m n f z - iteratedWirtinger m n f w) +
          (iteratedWirtinger m n g z - iteratedWirtinger m n g w) by ring]
    exact (norm_add_le _ _).trans
      ((add_le_add (hCf z hz w hw) (hCg z hz w hw)).trans_eq (by ring))

theorem IsDomainCkHolder.smul {κ : ℕ} {α : ℝ} {U : Set ℂ} (hU : IsOpen U) (c : ℂ) {f : ℂ → ℂ}
    (hf : IsDomainCkHolder κ α U f) : IsDomainCkHolder κ α U (fun z ↦ c * f z) := by
  refine ⟨contDiffOn_const.mul hf.1, fun m n hmn ↦ ?_, fun m n hmn ↦ ?_⟩
  · obtain ⟨Mf, hMf⟩ := hf.2.1 m n hmn
    refine ⟨‖c‖ * Mf, fun _ ⟨z, hz, hr⟩ ↦ ?_⟩
    rw [← hr]; dsimp only
    rw [iteratedWirtinger_const_mul c hU (hf.1.of_le (by norm_cast)) hz, norm_mul]
    exact mul_le_mul_of_nonneg_left (hMf ⟨z, hz, rfl⟩) (norm_nonneg c)
  · obtain ⟨Cf, hCf0, hCf⟩ := hf.2.2 m n hmn
    refine ⟨‖c‖ * Cf, mul_nonneg (norm_nonneg c) hCf0, fun z hz w hw ↦ ?_⟩
    rw [iteratedWirtinger_const_mul c hU (hf.1.of_le (by norm_cast; omega)) hz,
      iteratedWirtinger_const_mul c hU (hf.1.of_le (by norm_cast; omega)) hw,
      ← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCf z hz w hw) (norm_nonneg c)

theorem IsDomainCkHolder.conj {κ : ℕ} {α : ℝ} {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : IsDomainCkHolder κ α U f) : IsDomainCkHolder κ α U (fun z ↦ conj (f z)) := by
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hf.1, fun m n hmn ↦ ?_, fun m n hmn ↦ ?_⟩
  · obtain ⟨Mf, hMf⟩ := hf.2.1 n m (by omega)
    refine ⟨Mf, fun _ ⟨z, hz, hr⟩ ↦ ?_⟩
    rw [← hr]; dsimp only
    rw [iteratedWirtinger_conj hU (hf.1.of_le (by norm_cast)) hz, Complex.norm_conj]
    exact hMf ⟨z, hz, rfl⟩
  · obtain ⟨Cf, hCf0, hCf⟩ := hf.2.2 n m (by omega)
    refine ⟨Cf, hCf0, fun z hz w hw ↦ ?_⟩
    rw [iteratedWirtinger_conj hU (hf.1.of_le (by norm_cast; omega)) hz,
      iteratedWirtinger_conj hU (hf.1.of_le (by norm_cast; omega)) hw,
      ← map_sub, Complex.norm_conj]
    exact hCf z hz w hw

theorem domainCkHolderNorm_add_le {κ : ℕ} {α : ℝ} {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : IsDomainCkHolder κ α U f) (hg : IsDomainCkHolder κ α U g) :
    domainCkHolderNorm κ α U (fun z ↦ f z + g z) ≤
      domainCkHolderNorm κ α U f + domainCkHolderNorm κ α U g := by
  rw [domainCkHolderNorm_def, domainCkHolderNorm_def, domainCkHolderNorm_def]
  have h1 : ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
        domainSupNorm U (iteratedWirtinger p.1 p.2 (fun z ↦ f z + g z)) ≤
      (∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
        domainSupNorm U (iteratedWirtinger p.1 p.2 f)) +
      ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
        domainSupNorm U (iteratedWirtinger p.1 p.2 g) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hle : p.1 + p.2 ≤ κ := by
      rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
    rw [domainSupNorm_congr fun z hz ↦
      iteratedWirtinger_add hU (hf.1.of_le (by norm_cast)) (hg.1.of_le (by norm_cast)) hz]
    exact domainSupNorm_add_le (hf.2.1 p.1 p.2 hle) (hg.2.1 p.1 p.2 hle)
  have h2 : ∑ p ∈ Finset.antidiagonal κ,
        domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 (fun z ↦ f z + g z)) ≤
      (∑ p ∈ Finset.antidiagonal κ, domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 f)) +
      ∑ p ∈ Finset.antidiagonal κ, domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 g) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have heq : p.1 + p.2 = κ := Finset.mem_antidiagonal.mp hp
    rw [domainHolderSeminorm_congr fun z hz ↦
      iteratedWirtinger_add hU (hf.1.of_le (by norm_cast; omega))
        (hg.1.of_le (by norm_cast; omega)) hz]
    exact domainHolderSeminorm_add_le (hf.2.2 p.1 p.2 heq) (hg.2.2 p.1 p.2 heq)
  linarith

theorem domainCkHolderNorm_smul_le {κ : ℕ} {α : ℝ} {U : Set ℂ} (hU : IsOpen U) (c : ℂ) {f : ℂ → ℂ}
    (hf : IsDomainCkHolder κ α U f) :
    domainCkHolderNorm κ α U (fun z ↦ c * f z) ≤ ‖c‖ * domainCkHolderNorm κ α U f := by
  rw [domainCkHolderNorm_def, domainCkHolderNorm_def, mul_add]
  have h1 : ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
        domainSupNorm U (iteratedWirtinger p.1 p.2 (fun z ↦ c * f z)) ≤
      ‖c‖ * ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
        domainSupNorm U (iteratedWirtinger p.1 p.2 f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hle : p.1 + p.2 ≤ κ := by
      rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
    rw [domainSupNorm_congr fun z hz ↦
      iteratedWirtinger_const_mul c hU (hf.1.of_le (by norm_cast)) hz, domainSupNorm_smul]
  have h2 : ∑ p ∈ Finset.antidiagonal κ,
        domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 (fun z ↦ c * f z)) ≤
      ‖c‖ * ∑ p ∈ Finset.antidiagonal κ,
        domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have heq : p.1 + p.2 = κ := Finset.mem_antidiagonal.mp hp
    rw [domainHolderSeminorm_congr fun z hz ↦
      iteratedWirtinger_const_mul c hU (hf.1.of_le (by norm_cast; omega)) hz]
    exact domainHolderSeminorm_smul_le c (hf.2.2 p.1 p.2 heq)
  linarith

/-- **Banach algebra property on open annuli and bounded convex domains**:
if `f, g ∈ IsDomainCkHolder κ α U`, then `f * g ∈ IsDomainCkHolder κ α U` with
`domainCkHolderNorm κ α U (f * g) ≤ C * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g`. -/
private lemma domainCkHolder_mul_aux {κ : ℕ} {α K : ℝ} (hK : 1 ≤ K) {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (hf : IsDomainCkHolder κ α U f) (hg : IsDomainCkHolder κ α U g)
    (hf_lt : ∀ m n, m + n < κ →
      (∃ C, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U,
        ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤ C * ‖z - w‖ ^ α) ∧
      domainHolderSeminorm α U (iteratedWirtinger m n f) ≤ K * domainCkHolderNorm κ α U f)
    (hg_lt : ∀ m n, m + n < κ →
      (∃ C, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U,
        ‖iteratedWirtinger m n g z - iteratedWirtinger m n g w‖ ≤ C * ‖z - w‖ ^ α) ∧
      domainHolderSeminorm α U (iteratedWirtinger m n g) ≤ K * domainCkHolderNorm κ α U g) :
    IsDomainCkHolder κ α U (fun z ↦ f z * g z) ∧
    domainCkHolderNorm κ α U (fun z ↦ f z * g z) ≤
      ((κ + 1 : ℝ) * (κ + 1 : ℝ) + 2 * (κ + 1 : ℝ) * K) * (2 : ℝ) ^ κ *
        domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g := by
  have hNf : 0 ≤ domainCkHolderNorm κ α U f := domainCkHolderNorm_nonneg κ α U f
  have hNg : 0 ≤ domainCkHolderNorm κ α U g := domainCkHolderNorm_nonneg κ α U g
  have hK_pos : 0 ≤ K := by linarith
  have hchoose_sum : ∀ m n : ℕ,
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        ((m.choose i : ℝ) * (n.choose j : ℝ)) = (2 : ℝ) ^ (m + n) := fun m n ↦ by
    have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := fun k ↦ by
      exact_mod_cast Nat.sum_range_choose k
    calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          ((m.choose i : ℝ) * (n.choose j : ℝ))
        = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
            (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ = (2 : ℝ) ^ m * (2 : ℝ) ^ n := by rw [h1 m, h1 n]
      _ = (2 : ℝ) ^ (m + n) := (pow_add 2 m n).symm
  have hsup_pt : ∀ m n, m + n ≤ κ → ∀ z ∈ U,
      ‖iteratedWirtinger m n (fun w ↦ f w * g w) z‖ ≤
        (2 : ℝ) ^ κ * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g := by
    intro m n hmn z hz
    rw [iteratedWirtinger_mul hU (hf.1.of_le (by norm_cast)) (hg.1.of_le (by norm_cast)) hz]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ i ∈ Finset.range (m + 1), ‖∑ j ∈ Finset.range (n + 1),
          (m.choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f z * iteratedWirtinger (m - i) (n - j) g z‖ ≤
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          ((m.choose i : ℝ) * (n.choose j : ℝ)) *
            (domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) := by
      refine Finset.sum_le_sum fun i hi ↦ (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hi' : i ≤ m := by rw [Finset.mem_range] at hi; omega
      have hj' : j ≤ n := by rw [Finset.mem_range] at hj; omega
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have hbf : ‖iteratedWirtinger i j f z‖ ≤ domainCkHolderNorm κ α U f :=
        (norm_le_domainSupNorm (hf.2.1 i j (by omega)) hz).trans
          (domainSupNorm_iteratedWirtinger_le (by omega) α U f)
      have hbg : ‖iteratedWirtinger (m - i) (n - j) g z‖ ≤ domainCkHolderNorm κ α U g :=
        (norm_le_domainSupNorm (hg.2.1 (m - i) (n - j) (by omega)) hz).trans
          (domainSupNorm_iteratedWirtinger_le (by omega) α U g)
      rw [mul_assoc ((m.choose i : ℝ) * (n.choose j : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hbf hbg (norm_nonneg _) hNf) (by positivity)
    refine hsum.trans ?_
    rw [show ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        ((m.choose i : ℝ) * (n.choose j : ℝ)) *
          (domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) =
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        ((m.choose i : ℝ) * (n.choose j : ℝ))) *
          (domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul],
      hchoose_sum m n, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) hNf) hNg
  have hhol_pt : ∀ m n, m + n = κ → ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n (fun u ↦ f u * g u) z -
          iteratedWirtinger m n (fun u ↦ f u * g u) w‖ ≤
        (2 * K * (2 : ℝ) ^ κ * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) *
          ‖z - w‖ ^ α := by
    intro m n hmn z hz w hw
    rw [iteratedWirtinger_mul hU (hf.1.of_le (by norm_cast; omega))
        (hg.1.of_le (by norm_cast; omega)) hz,
      iteratedWirtinger_mul hU (hf.1.of_le (by norm_cast; omega))
        (hg.1.of_le (by norm_cast; omega)) hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ i ∈ Finset.range (m + 1), ‖(∑ j ∈ Finset.range (n + 1),
          (m.choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f z * iteratedWirtinger (m - i) (n - j) g z) -
        ∑ j ∈ Finset.range (n + 1), (m.choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w‖ ≤
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          ((m.choose i : ℝ) * (n.choose j : ℝ)) *
            (2 * K * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g * ‖z - w‖ ^ α) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hi' : i ≤ m := by rw [Finset.mem_range] at hi; omega
      have hj' : j ≤ n := by rw [Finset.mem_range] at hj; omega
      have hbf_hol : ‖iteratedWirtinger i j f z - iteratedWirtinger i j f w‖ ≤
          K * domainCkHolderNorm κ α U f * ‖z - w‖ ^ α := by
        rcases lt_or_eq_of_le (show i + j ≤ κ by omega) with hlt | heq
        · have h := hf_lt i j hlt
          exact (norm_sub_le_domainHolderSeminorm h.1 hz hw).trans
            (mul_le_mul_of_nonneg_right h.2 (Real.rpow_nonneg (norm_nonneg _) _))
        · have h1 := norm_sub_le_domainHolderSeminorm (hf.2.2 i j heq) hz hw
          have h2 : domainHolderSeminorm α U (iteratedWirtinger i j f) ≤
              K * domainCkHolderNorm κ α U f :=
            (domainHolderSeminorm_iteratedWirtinger_le heq α U f).trans (by nlinarith)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _))
      have hbg_hol : ‖iteratedWirtinger (m - i) (n - j) g z -
            iteratedWirtinger (m - i) (n - j) g w‖ ≤
          K * domainCkHolderNorm κ α U g * ‖z - w‖ ^ α := by
        rcases lt_or_eq_of_le (show (m - i) + (n - j) ≤ κ by omega) with hlt | heq
        · have h := hg_lt (m - i) (n - j) hlt
          exact (norm_sub_le_domainHolderSeminorm h.1 hz hw).trans
            (mul_le_mul_of_nonneg_right h.2 (Real.rpow_nonneg (norm_nonneg _) _))
        · have h1 := norm_sub_le_domainHolderSeminorm (hg.2.2 (m - i) (n - j) heq) hz hw
          have h2 : domainHolderSeminorm α U (iteratedWirtinger (m - i) (n - j) g) ≤
              K * domainCkHolderNorm κ α U g :=
            (domainHolderSeminorm_iteratedWirtinger_le heq α U g).trans (by nlinarith)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _))
      have hbf_sup : ‖iteratedWirtinger i j f z‖ ≤ domainCkHolderNorm κ α U f :=
        (norm_le_domainSupNorm (hf.2.1 i j (by omega)) hz).trans
          (domainSupNorm_iteratedWirtinger_le (by omega) α U f)
      have hbg_sup : ‖iteratedWirtinger (m - i) (n - j) g w‖ ≤ domainCkHolderNorm κ α U g :=
        (norm_le_domainSupNorm (hg.2.1 (m - i) (n - j) (by omega)) hw).trans
          (domainSupNorm_iteratedWirtinger_le (by omega) α U g)
      rw [show (m.choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f z * iteratedWirtinger (m - i) (n - j) g z -
          (m.choose i : ℂ) * (n.choose j : ℂ) *
            iteratedWirtinger i j f w * iteratedWirtinger (m - i) (n - j) g w =
        ((m.choose i : ℂ) * (n.choose j : ℂ)) *
          (iteratedWirtinger i j f z *
            (iteratedWirtinger (m - i) (n - j) g z - iteratedWirtinger (m - i) (n - j) g w) +
          (iteratedWirtinger i j f z - iteratedWirtinger i j f w) *
            iteratedWirtinger (m - i) (n - j) g w) by ring,
        norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hp1 := mul_le_mul hbf_sup hbg_hol (norm_nonneg _) hNf
      have hp2 := mul_le_mul hbf_hol hbg_sup (norm_nonneg _) (by positivity)
      linarith
    refine hsum.trans_eq ?_
    rw [show ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        ((m.choose i : ℝ) * (n.choose j : ℝ)) *
          (2 * K * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g * ‖z - w‖ ^ α) =
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        ((m.choose i : ℝ) * (n.choose j : ℝ))) *
          (2 * K * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g * ‖z - w‖ ^ α) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul],
      hchoose_sum m n, hmn]
    ring
  refine ⟨⟨hf.1.mul hg.1, fun m n hmn ↦ ⟨_, fun _ ⟨z, hz, hr⟩ ↦ by
    rw [← hr]; exact hsup_pt m n hmn z hz⟩, fun m n hmn ↦ ⟨_, by positivity, hhol_pt m n hmn⟩⟩, ?_⟩
  rw [domainCkHolderNorm_def]
  have hcard : ∀ s : ℕ, (Finset.antidiagonal s).card = s + 1 := Finset.Nat.card_antidiagonal
  have h1 : ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
        domainSupNorm U (iteratedWirtinger p.1 p.2 (fun z ↦ f z * g z)) ≤
      ((κ + 1 : ℝ) * (κ + 1 : ℝ)) * (2 : ℝ) ^ κ *
        domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g := by
    have hstep : ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
          domainSupNorm U (iteratedWirtinger p.1 p.2 (fun z ↦ f z * g z)) ≤
        ∑ _s ∈ Finset.range (κ + 1), ((κ + 1 : ℝ) * ((2 : ℝ) ^ κ *
          domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g)) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_le : s ≤ κ := by rw [Finset.mem_range] at hs; omega
      calc ∑ p ∈ Finset.antidiagonal s,
            domainSupNorm U (iteratedWirtinger p.1 p.2 (fun z ↦ f z * g z))
          ≤ ∑ _p ∈ Finset.antidiagonal s, ((2 : ℝ) ^ κ *
              domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) :=
            Finset.sum_le_sum fun p hp ↦ domainSupNorm_le (by positivity)
              (hsup_pt p.1 p.2 (by rw [Finset.mem_antidiagonal] at hp; omega))
        _ = (s + 1 : ℝ) * ((2 : ℝ) ^ κ *
              domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) := by
            rw [Finset.sum_const, hcard s, nsmul_eq_mul]; push_cast; rfl
        _ ≤ (κ + 1 : ℝ) * ((2 : ℝ) ^ κ *
              domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hs_le) (by positivity)
    refine hstep.trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h2 : ∑ p ∈ Finset.antidiagonal κ,
        domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 (fun z ↦ f z * g z)) ≤
      (2 * (κ + 1 : ℝ) * K) * (2 : ℝ) ^ κ *
        domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g := by
    calc ∑ p ∈ Finset.antidiagonal κ,
          domainHolderSeminorm α U (iteratedWirtinger p.1 p.2 (fun z ↦ f z * g z))
        ≤ ∑ _p ∈ Finset.antidiagonal κ,
            (2 * K * (2 : ℝ) ^ κ * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) :=
          Finset.sum_le_sum fun p hp ↦ domainHolderSeminorm_le (by positivity)
            (hhol_pt p.1 p.2 (Finset.mem_antidiagonal.mp hp))
      _ = (κ + 1 : ℝ) *
            (2 * K * (2 : ℝ) ^ κ * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g) := by
          rw [Finset.sum_const, hcard κ, nsmul_eq_mul]; push_cast; rfl
      _ = (2 * (κ + 1 : ℝ) * K) * (2 : ℝ) ^ κ *
            domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g := by ring
  linarith

private lemma mul_openAnnulus_pair {κ : ℕ} {r R R₀ α : ℝ} (hr : 0 ≤ r) (hR : R ≤ R₀)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f g : ℂ → ℂ}
    (hf : IsDomainCkHolder κ α (openAnnulus r R) f)
    (hg : IsDomainCkHolder κ α (openAnnulus r R) g) :
    let K := max 1 (2 * (1 + Real.pi / 2) * max 1 (2 * R₀))
    IsDomainCkHolder κ α (openAnnulus r R) (fun z ↦ f z * g z) ∧
    domainCkHolderNorm κ α (openAnnulus r R) (fun z ↦ f z * g z) ≤
      ((κ + 1 : ℝ) * (κ + 1 : ℝ) + 2 * (κ + 1 : ℝ) * K) * (2 : ℝ) ^ κ *
        domainCkHolderNorm κ α (openAnnulus r R) f *
          domainCkHolderNorm κ α (openAnnulus r R) g :=
  domainCkHolder_mul_aux (K := max 1 (2 * (1 + Real.pi / 2) * max 1 (2 * R₀)))
    (le_max_left _ _) (isOpen_openAnnulus r R) hf hg
    (fun m n hmn ↦ by
      have h := domainHolderSeminorm_iteratedWirtinger_lt_le_openAnnulus hmn hr hR hα0 hα1 hf
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (domainCkHolderNorm_nonneg _ _ _ _))⟩)
    (fun m n hmn ↦ by
      have h := domainHolderSeminorm_iteratedWirtinger_lt_le_openAnnulus hmn hr hR hα0 hα1 hg
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (domainCkHolderNorm_nonneg _ _ _ _))⟩)

/-- Banach-algebra product closure and norm bound for `IsDomainCkHolder` on open annuli
`openAnnulus r R` (`0 ≤ r`, `R ≤ R₀`), with constant independent of `r, R, α ∈ [0, 1]`. -/
theorem IsDomainCkHolder.mul_openAnnulus {κ : ℕ} {r R R₀ α : ℝ} (hr : 0 ≤ r) (hR : R ≤ R₀)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f g : ℂ → ℂ}
    (hf : IsDomainCkHolder κ α (openAnnulus r R) f)
    (hg : IsDomainCkHolder κ α (openAnnulus r R) g) :
    IsDomainCkHolder κ α (openAnnulus r R) (fun z ↦ f z * g z) :=
  (mul_openAnnulus_pair hr hR hα0 hα1 hf hg).1

theorem domainCkHolderNorm_mul_le_openAnnulus (κ : ℕ) (R₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R α : ℝ}, 0 ≤ r → R ≤ R₀ → 0 ≤ α → α ≤ 1 →
      ∀ {f g : ℂ → ℂ}, IsDomainCkHolder κ α (openAnnulus r R) f →
        IsDomainCkHolder κ α (openAnnulus r R) g →
        domainCkHolderNorm κ α (openAnnulus r R) (fun z ↦ f z * g z) ≤
          C * domainCkHolderNorm κ α (openAnnulus r R) f *
            domainCkHolderNorm κ α (openAnnulus r R) g := by
  let K : ℝ := max 1 (2 * (1 + Real.pi / 2) * max 1 (2 * R₀))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨((κ + 1 : ℝ) * (κ + 1 : ℝ) + 2 * (κ + 1 : ℝ) * K) * (2 : ℝ) ^ κ, by positivity, ?_⟩
  intro r R α hr hR hα0 hα1 f g hf hg
  exact (mul_openAnnulus_pair hr hR hα0 hα1 hf hg).2

private lemma mul_convex_pair {κ : ℕ} {U : Set ℂ} {R₀ α : ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hU_bdd : ∀ z ∈ U, ‖z‖ ≤ R₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f g : ℂ → ℂ} (hf : IsDomainCkHolder κ α U f) (hg : IsDomainCkHolder κ α U g) :
    let K := max 1 (2 * max 1 (2 * R₀))
    IsDomainCkHolder κ α U (fun z ↦ f z * g z) ∧
    domainCkHolderNorm κ α U (fun z ↦ f z * g z) ≤
      ((κ + 1 : ℝ) * (κ + 1 : ℝ) + 2 * (κ + 1 : ℝ) * K) * (2 : ℝ) ^ κ *
        domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g :=
  domainCkHolder_mul_aux (K := max 1 (2 * max 1 (2 * R₀))) (le_max_left _ _) hU_open hf hg
    (fun m n hmn ↦ by
      have h := domainHolderSeminorm_iteratedWirtinger_lt_le_convex hmn hU_open hU_conv hU_bdd
        hα0 hα1 hf
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (domainCkHolderNorm_nonneg _ _ _ _))⟩)
    (fun m n hmn ↦ by
      have h := domainHolderSeminorm_iteratedWirtinger_lt_le_convex hmn hU_open hU_conv hU_bdd
        hα0 hα1 hg
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (domainCkHolderNorm_nonneg _ _ _ _))⟩)

/-- Banach-algebra product closure and norm bound for `IsDomainCkHolder` on bounded convex open
domains `U ⊆ closedBall 0 R₀`. -/
theorem IsDomainCkHolder.mul_convex {κ : ℕ} {U : Set ℂ} {R₀ α : ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hU_bdd : ∀ z ∈ U, ‖z‖ ≤ R₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f g : ℂ → ℂ} (hf : IsDomainCkHolder κ α U f) (hg : IsDomainCkHolder κ α U g) :
    IsDomainCkHolder κ α U (fun z ↦ f z * g z) :=
  (mul_convex_pair hU_open hU_conv hU_bdd hα0 hα1 hf hg).1

theorem domainCkHolderNorm_mul_le_convex (κ : ℕ) (R₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set ℂ} {α : ℝ}, IsOpen U → Convex ℝ U → (∀ z ∈ U, ‖z‖ ≤ R₀) →
      0 ≤ α → α ≤ 1 → ∀ {f g : ℂ → ℂ}, IsDomainCkHolder κ α U f → IsDomainCkHolder κ α U g →
        domainCkHolderNorm κ α U (fun z ↦ f z * g z) ≤
          C * domainCkHolderNorm κ α U f * domainCkHolderNorm κ α U g := by
  let K : ℝ := max 1 (2 * max 1 (2 * R₀))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨((κ + 1 : ℝ) * (κ + 1 : ℝ) + 2 * (κ + 1 : ℝ) * K) * (2 : ℝ) ^ κ, by positivity, ?_⟩
  intro U α hU_open hU_conv hU_bdd hα0 hα1 f g hf hg
  exact (mul_convex_pair hU_open hU_conv hU_bdd hα0 hα1 hf hg).2

/-- Banach-algebra closure and product bound for `IsAnnulusCkHolder` on open annuli
`openAnnulus r R` (`0 < r`). -/
theorem IsAnnulusCkHolder.add {κ : ℕ} {r R α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f g : ℂ → ℂ} (hf : IsAnnulusCkHolder κ α (openAnnulus r R) f)
    (hg : IsAnnulusCkHolder κ α (openAnnulus r R) g) :
    IsAnnulusCkHolder κ α (openAnnulus r R) (fun z ↦ f z + g z) := by
  rw [isAnnulusCkHolder_iff_isDomainCkHolder κ hr hα0 hα1] at hf hg ⊢
  exact hf.add (isOpen_openAnnulus r R) hg

theorem IsAnnulusCkHolder.smul {κ : ℕ} {r R α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (c : ℂ) {f : ℂ → ℂ} (hf : IsAnnulusCkHolder κ α (openAnnulus r R) f) :
    IsAnnulusCkHolder κ α (openAnnulus r R) (fun z ↦ c * f z) := by
  rw [isAnnulusCkHolder_iff_isDomainCkHolder κ hr hα0 hα1] at hf ⊢
  exact hf.smul (isOpen_openAnnulus r R) c

theorem IsAnnulusCkHolder.conj {κ : ℕ} {r R α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsAnnulusCkHolder κ α (openAnnulus r R) f) :
    IsAnnulusCkHolder κ α (openAnnulus r R) (fun z ↦ conj (f z)) := by
  rw [isAnnulusCkHolder_iff_isDomainCkHolder κ hr hα0 hα1] at hf ⊢
  exact hf.conj (isOpen_openAnnulus r R)

theorem IsAnnulusCkHolder.mul_openAnnulus {κ : ℕ} {r R α : ℝ} (hr : 0 < r)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f g : ℂ → ℂ}
    (hf : IsAnnulusCkHolder κ α (openAnnulus r R) f)
    (hg : IsAnnulusCkHolder κ α (openAnnulus r R) g) :
    IsAnnulusCkHolder κ α (openAnnulus r R) (fun z ↦ f z * g z) := by
  rw [isAnnulusCkHolder_iff_isDomainCkHolder κ hr hα0 hα1] at hf hg ⊢
  exact hf.mul_openAnnulus hr.le le_rfl hα0 hα1 hg

theorem annulusCkHolderNorm_mul_le_openAnnulus (κ : ℕ) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R α : ℝ}, r₀ ≤ r → R ≤ R₀ → 0 ≤ α → α ≤ 1 →
      ∀ {f g : ℂ → ℂ}, IsAnnulusCkHolder κ α (openAnnulus r R) f →
        IsAnnulusCkHolder κ α (openAnnulus r R) g →
        annulusCkHolderNorm κ α (openAnnulus r R) (fun z ↦ f z * g z) ≤
          C * annulusCkHolderNorm κ α (openAnnulus r R) f *
            annulusCkHolderNorm κ α (openAnnulus r R) g := by
  obtain ⟨C₁, hC₁, hA2D⟩ :=
    exists_annulusCkHolderNorm_le_domainCkHolderNorm (r₀ := r₀) (R₀ := R₀) κ hr₀
  obtain ⟨C₂, hC₂, hD2A⟩ :=
    exists_domainCkHolderNorm_le_annulusCkHolderNorm (r₀ := r₀) (R₀ := R₀) κ hr₀
  obtain ⟨C₃, hC₃, hmul⟩ := domainCkHolderNorm_mul_le_openAnnulus κ R₀
  refine ⟨C₁ * C₃ * C₂ * C₂, by positivity, ?_⟩
  intro r R α hr hR hα0 hα1 f g hf hg
  have hfD := hD2A hr hR hα0 hα1 hf
  have hgD := hD2A hr hR hα0 hα1 hg
  have hfgD : IsDomainCkHolder κ α (openAnnulus r R) (fun z ↦ f z * g z) :=
    hfD.1.mul_openAnnulus (hr₀.le.trans hr) hR hα0 hα1 hgD.1
  have h1 := (hA2D hr hR hα0 hα1 hfgD).2
  have h2 := hmul (hr₀.le.trans hr) hR hα0 hα1 hfD.1 hgD.1
  calc annulusCkHolderNorm κ α (openAnnulus r R) (fun z ↦ f z * g z)
      ≤ C₁ * domainCkHolderNorm κ α (openAnnulus r R) (fun z ↦ f z * g z) := h1
    _ ≤ C₁ * (C₃ * domainCkHolderNorm κ α (openAnnulus r R) f *
          domainCkHolderNorm κ α (openAnnulus r R) g) :=
        mul_le_mul_of_nonneg_left h2 hC₁.le
    _ ≤ C₁ * (C₃ * (C₂ * annulusCkHolderNorm κ α (openAnnulus r R) f) *
          (C₂ * annulusCkHolderNorm κ α (openAnnulus r R) g)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₁.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfD.2 hC₃.le) hgD.2
          (domainCkHolderNorm_nonneg _ _ _ _) (by
            have := annulusCkHolderNorm_nonneg κ α (openAnnulus r R) f; positivity)
    _ = (C₁ * C₃ * C₂ * C₂) * annulusCkHolderNorm κ α (openAnnulus r R) f *
          annulusCkHolderNorm κ α (openAnnulus r R) g := by ring

end Complex
