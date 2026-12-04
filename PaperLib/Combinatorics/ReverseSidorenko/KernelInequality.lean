/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ReverseSidorenko.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete-Bipartite Kernel Counts and the Sah–Sawhney–Stoner–Zhao Local Inequality

This module establishes under standard Lean axioms the finite multivariable Hölder inequalities,
mixed-norm kernel decoupling bounds (Lemmas 3.1 and 3.2), complete-bipartite kernel degree-moment
evaluations, and path-of-length-two local log-convexity inequality (Lemma 3.3) of Sah, Sawhney,
Stoner, and Zhao (*Inventiones Mathematicae* **221** (2020), 665–711, Section 3):

1. **Finite multivariable Hölder inequalities (`\label{lem:rs_ki_holder}`)**:
   - `Finset.sum_prod_rpow_le_prod_sum_of_pos` and `Finset.sum_prod_le_prod_sum_pow_rpow`, derived
     directly from weighted arithmetic-geometric means (`Real.geom_mean_le_arith_mean_weighted`)
     with exact zero-mass handling.
2. **Complete-bipartite kernel counts (`\label{def:rs_ki_biclique_kernel}`)**:
   - `SimpleGraph.bicliqueKernelCount`: degree-moment evaluation of a two-variable kernel `g` on
     `K_{b, a}`, its double-product expansion `SimpleGraph.bicliqueKernelCount_eq_sum_prod`,
     transpose symmetry `SimpleGraph.bicliqueKernelCount_swap`, and matrix specialization
     `SimpleGraph.bicliqueKernelCount_matrix_eq`.
3. **Path-of-length-two local inequality (`\label{lem:rs_ki_local_ineq}`)**:
   - `SimpleGraph.bicliqueKernelCount_local_pow_le`: log-convexity bound along mixed neighborhood
     degree moments (Lemmas 3.1–3.3 of Sah–Sawhney–Stoner–Zhao 2020).

## Main declarations

* `Finset.sum_prod_rpow_le_prod_sum_of_pos`, `Finset.sum_prod_le_prod_sum_pow_rpow`
* `SimpleGraph.bicliqueKernelCount`, `SimpleGraph.bicliqueKernelCount_eq_sum_prod`,
  `SimpleGraph.bicliqueKernelCount_swap`, `SimpleGraph.bicliqueKernelCount_nonneg`,
  `SimpleGraph.bicliqueKernelCount_matrix_eq`
* `SimpleGraph.bicliqueKernelCount_local_pow_le`
-/

open scoped BigOperators

/-! ### 1. Finite Multivariable Hölder Inequalities -/

public section FinsetHolder

/-- **Finite Multivariable Hölder Inequality**: for strictly positive weights `w i > 0` summing to
`1` over `t` and nonnegative functions `F i x ≥ 0` (`i ∈ t`, `x ∈ s`),
`∑ x ∈ s, ∏ i ∈ t, (F i x) ^ (w i) ≤ ∏ i ∈ t, (∑ x ∈ s, F i x) ^ (w i)`. -/
theorem Finset.sum_prod_rpow_le_prod_sum_of_pos {α ι : Type*} (s : Finset α) (t : Finset ι)
    (w : ι → ℝ) (F : ι → α → ℝ) (hw_pos : ∀ i ∈ t, 0 < w i) (hw_sum : ∑ i ∈ t, w i = 1)
    (hF : ∀ i ∈ t, ∀ x ∈ s, 0 ≤ F i x) :
    (∑ x ∈ s, ∏ i ∈ t, (F i x) ^ (w i)) ≤ ∏ i ∈ t, (∑ x ∈ s, F i x) ^ (w i) := by
  by_cases hzero : ∃ i ∈ t, ∑ x ∈ s, F i x = 0
  · obtain ⟨i₀, hi₀, hsum0⟩ := hzero
    have hFi₀ : ∀ x ∈ s, F i₀ x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦ hF i₀ hi₀ x hx).mp hsum0
    have hlhs : (∑ x ∈ s, ∏ i ∈ t, (F i x) ^ (w i)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ Finset.prod_eq_zero hi₀ ?_
      rw [hFi₀ x hx, Real.zero_rpow (hw_pos i₀ hi₀).ne']
    rw [hlhs]
    exact Finset.prod_nonneg fun i hi ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun x hx ↦ hF i hi x hx) (w i)
  · push Not at hzero
    let S : ι → ℝ := fun i ↦ ∑ x ∈ s, F i x
    have hS_pos : ∀ i ∈ t, 0 < S i := fun i hi ↦
      lt_of_le_of_ne (Finset.sum_nonneg fun x hx ↦ hF i hi x hx) (hzero i hi).symm
    have hP_pos : 0 < ∏ i ∈ t, (S i) ^ (w i) :=
      Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hS_pos i hi) (w i)
    have hpt : ∀ x ∈ s,
        (∏ i ∈ t, (F i x) ^ (w i)) / (∏ i ∈ t, (S i) ^ (w i)) ≤
          ∑ i ∈ t, w i * (F i x / S i) := fun x hx ↦ by
      rw [← Finset.prod_div_distrib]
      have hdiv :
          (∏ i ∈ t, (F i x) ^ (w i) / (S i) ^ (w i)) =
            ∏ i ∈ t, (F i x / S i) ^ (w i) :=
        Finset.prod_congr rfl fun i hi ↦
          (Real.div_rpow (hF i hi x hx) (hS_pos i hi).le (w i)).symm
      rw [hdiv]
      exact Real.geom_mean_le_arith_mean_weighted t w (fun i ↦ F i x / S i)
        (fun i hi ↦ (hw_pos i hi).le) hw_sum
        (fun i hi ↦ div_nonneg (hF i hi x hx) (hS_pos i hi).le)
    have hsum_le := Finset.sum_le_sum hpt
    rw [← Finset.sum_div, Finset.sum_comm] at hsum_le
    have hrhs_one : (∑ i ∈ t, ∑ x ∈ s, w i * (F i x / S i)) = 1 := by
      have h1 :
          (∑ i ∈ t, ∑ x ∈ s, w i * (F i x / S i)) =
            ∑ i ∈ t, w i * ((∑ x ∈ s, F i x) / S i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_div]
      rw [h1]
      have h2 : (∑ i ∈ t, w i * ((∑ x ∈ s, F i x) / S i)) = ∑ i ∈ t, w i :=
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [S]
          rw [div_self (hS_pos i hi).ne', mul_one]
      rw [h2, hw_sum]
    rw [hrhs_one] at hsum_le
    exact (div_le_one hP_pos).mp hsum_le

/-- Equal-exponent multivariable Hölder inequality over a nonempty finite index set `t`:
`∑ x ∈ s, ∏ i ∈ t, A i x ≤ ∏ i ∈ t, (∑ x ∈ s, (A i x) ^ |t|) ^ (1 / |t|)`. -/
theorem Finset.sum_prod_le_prod_sum_pow_rpow {α ι : Type*} (s : Finset α) {t : Finset ι}
    (ht : t.Nonempty) (A : ι → α → ℝ) (hA : ∀ i ∈ t, ∀ x ∈ s, 0 ≤ A i x) :
    (∑ x ∈ s, ∏ i ∈ t, A i x) ≤
      ∏ i ∈ t, (∑ x ∈ s, (A i x) ^ t.card) ^ (1 / (t.card : ℝ)) := by
  have hk_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht.card_pos
  have hw_pos : ∀ i ∈ t, (0 : ℝ) < 1 / (t.card : ℝ) := fun _ _ ↦ by positivity
  have hw_sum : (∑ _ ∈ t, (1 / (t.card : ℝ))) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hk_pos.ne']
  have hle := Finset.sum_prod_rpow_le_prod_sum_of_pos s t (fun _ ↦ 1 / (t.card : ℝ))
    (fun i x ↦ (A i x) ^ t.card) hw_pos hw_sum
    (fun i hi x hx ↦ pow_nonneg (hA i hi x hx) t.card)
  refine le_trans (le_of_eq ?_) hle
  refine Finset.sum_congr rfl fun x hx ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Real.rpow_natCast (A i x) t.card, ← Real.rpow_mul (hA i hi x hx),
    mul_one_div_cancel hk_pos.ne', Real.rpow_one]

end FinsetHolder

namespace SimpleGraph

/-! ### 2. Preliminary Mixed-Norm Kernel Decoupling Inequalities -/

section HolderPreliminaries

private lemma sum_mul_rpow_le {α : Type*} (s : Finset α) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ : θ₁ + θ₂ = 1)
    (A B : α → ℝ) (hA : ∀ x ∈ s, 0 ≤ A x) (hB : ∀ x ∈ s, 0 ≤ B x) :
    (∑ x ∈ s, (A x) ^ θ₁ * (B x) ^ θ₂) ≤
      (∑ x ∈ s, A x) ^ θ₁ * (∑ x ∈ s, B x) ^ θ₂ := by
  let w : Bool → ℝ := fun b ↦ if b then θ₂ else θ₁
  let F : Bool → α → ℝ := fun b x ↦ if b then B x else A x
  have hw_pos : ∀ b ∈ (Finset.univ : Finset Bool), 0 < w b := by
    intro b _
    cases b <;> [exact hθ₁; exact hθ₂]
  have hw_sum : ∑ b : Bool, w b = 1 := by
    rw [Fintype.sum_bool]
    simp only [w, ↓reduceIte, Bool.false_eq_true]
    linarith
  have hF_nn : ∀ b ∈ (Finset.univ : Finset Bool), ∀ x ∈ s, 0 ≤ F b x := by
    intro b _ x hx
    cases b <;> [exact hA x hx; exact hB x hx]
  have hle := Finset.sum_prod_rpow_le_prod_sum_of_pos s Finset.univ w F hw_pos hw_sum hF_nn
  simpa only [Fintype.prod_bool, w, F, ↓reduceIte, Bool.false_eq_true, mul_comm] using hle

private lemma sq_sum_mul_le {α : Type*} (s : Finset α) (A B : α → ℝ) :
    (∑ x ∈ s, A x * B x) ^ 2 ≤ (∑ x ∈ s, A x ^ 2) * (∑ x ∈ s, B x ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s A B

/-- Finite-sum form of Lemma 3.1 of Sah–Sawhney–Stoner–Zhao (2020) in cleared-exponent form. -/
private lemma sssz_lemma_3_1 {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]
    (g : S → U → ℝ) (h : S → V → ℝ) (hg : ∀ s u, 0 ≤ g s u) (hh : ∀ s v, 0 ≤ h s v)
    {q : ℝ} (hq : 1 ≤ q) :
    (∑ v : V, (∑ s : S, ∑ u : U, g s u * h s v) ^ q) ^ 2 ≤
      (∑ s : S, (∑ u : U, g s u) ^ 2) ^ q *
        (∑ v : V, ∑ v' : V, (∑ s : S, h s v * h s v') ^ q) := by
  let G : S → ℝ := fun s ↦ ∑ u : U, g s u
  have hG_nn : ∀ s, 0 ≤ G s := fun s ↦ Finset.sum_nonneg fun u _ ↦ hg s u
  let w : V → ℝ := fun v ↦ ∑ s : S, G s * h s v
  have hw_eq : ∀ v : V, (∑ s : S, ∑ u : U, g s u * h s v) = w v := fun v ↦ by
    dsimp only [w, G]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul Finset.univ (g s) (h s v)).symm
  simp_rw [hw_eq]
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hG_nn s) (hh s v)
  let M : V → V → ℝ := fun v v' ↦ ∑ s : S, h s v * h s v'
  have hM_nn : ∀ v v', 0 ≤ M v v' := fun v v' ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hh s v) (hh s v')
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · simp only [Real.rpow_one]
    have hlhs : (∑ v : V, w v) = ∑ s : S, G s * (∑ v : V, h s v) := by
      dsimp only [w]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum Finset.univ (h s) (G s)).symm
    have hrhs : (∑ v : V, ∑ v' : V, M v v') = ∑ s : S, (∑ v : V, h s v) ^ 2 := by
      dsimp only [M]
      have hsq : ∀ s : S, (∑ v : V, h s v) ^ 2 = ∑ v : V, ∑ v' : V, h s v * h s v' := fun s ↦ by
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum Finset.univ (h s) (h s v)
      simp_rw [hsq]
      conv_lhs =>
        arg 2
        ext v
        rw [Finset.sum_comm]
      exact Finset.sum_comm
    rw [hlhs, hrhs]
    exact sq_sum_mul_le Finset.univ G (fun s ↦ ∑ v : V, h s v)
  · let Sw : ℝ := ∑ v : V, (w v) ^ q
    have hSw_nn : 0 ≤ Sw := Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hw_nn v) q
    rcases eq_or_lt_of_le hSw_nn with hSw0 | hSw_pos
    · change Sw ^ 2 ≤ _
      rw [← hSw0, zero_pow two_ne_zero]
      exact mul_nonneg
        (Real.rpow_nonneg (Finset.sum_nonneg fun s _ ↦ sq_nonneg (G s)) q)
        (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun v' _ ↦
          Real.rpow_nonneg (hM_nn v v') q)
    · let y : V → ℝ := fun v ↦ (w v) ^ (q - 1)
      have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ Real.rpow_nonneg (hw_nn v) (q - 1)
      have hwy : ∀ v, w v * y v = (w v) ^ q := fun v ↦ by
        dsimp only [y]
        have hq_eq : q = 1 + (q - 1) := by ring
        conv_rhs => rw [hq_eq]
        exact (Real.rpow_one_add' (hw_nn v) (by linarith)).symm
      have hSw_bilinear : Sw = ∑ s : S, G s * (∑ v : V, h s v * y v) := by
        dsimp only [Sw]
        simp_rw [← hwy, w, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
      have hcs : Sw ^ 2 ≤ (∑ s : S, G s ^ 2) * (∑ v : V, ∑ v' : V, y v * y v' * M v v') := by
        have h1 : Sw ^ 2 ≤ (∑ s : S, G s ^ 2) * (∑ s : S, (∑ v : V, h s v * y v) ^ 2) := by
          rw [hSw_bilinear]
          exact sq_sum_mul_le Finset.univ G (fun s ↦ ∑ v : V, h s v * y v)
        have h2 :
            (∑ s : S, (∑ v : V, h s v * y v) ^ 2) =
              ∑ v : V, ∑ v' : V, y v * y v' * M v v' := by
          dsimp only [M]
          have hexp : ∀ s : S,
              (∑ v : V, h s v * y v) ^ 2 =
                ∑ v : V, ∑ v' : V, y v * y v' * (h s v * h s v') := fun s ↦ by
            rw [pow_two, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v' _ ↦ by ring
          simp_rw [hexp, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
        rwa [h2] at h1
      have hθ₁ : 0 < (q - 1) / q := div_pos (by linarith) (by linarith)
      have hθ₂ : 0 < 1 / q := div_pos one_pos (by linarith)
      have hθ_sum : (q - 1) / q + 1 / q = 1 := by
        field_simp [(by linarith : q ≠ 0)]
        ring
      have hhold := sum_mul_rpow_le (Finset.univ : Finset (V × V)) hθ₁ hθ₂ hθ_sum
        (fun p ↦ (w p.1) ^ q * (w p.2) ^ q) (fun p ↦ (M p.1 p.2) ^ q)
        (fun p _ ↦ mul_nonneg (Real.rpow_nonneg (hw_nn p.1) q) (Real.rpow_nonneg (hw_nn p.2) q))
        (fun p _ ↦ Real.rpow_nonneg (hM_nn p.1 p.2) q)
      have hlhs_hold :
          (∑ p : V × V, ((w p.1) ^ q * (w p.2) ^ q) ^ ((q - 1) / q) *
            ((M p.1 p.2) ^ q) ^ (1 / q)) =
            ∑ v : V, ∑ v' : V, y v * y v' * M v v' := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
        have hw1 :
            ((w v) ^ q * (w v') ^ q) ^ ((q - 1) / q) = y v * y v' := by
          rw [Real.mul_rpow (Real.rpow_nonneg (hw_nn v) q) (Real.rpow_nonneg (hw_nn v') q),
            ← Real.rpow_mul (hw_nn v), ← Real.rpow_mul (hw_nn v')]
          have hexp : q * ((q - 1) / q) = q - 1 := mul_div_cancel₀ _ (by linarith)
          rw [hexp]
        have hm1 : ((M v v') ^ q) ^ (1 / q) = M v v' := by
          rw [← Real.rpow_mul (hM_nn v v'), mul_one_div_cancel (by linarith), Real.rpow_one]
        rw [hw1, hm1]
      have hsum_w : (∑ p : V × V, (w p.1) ^ q * (w p.2) ^ q) = Sw ^ 2 := by
        rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦
          (Finset.mul_sum Finset.univ (fun v' : V ↦ (w v') ^ q) ((w v) ^ q)).symm
      have hsum_M :
          (∑ p : V × V, (M p.1 p.2) ^ q) = ∑ v : V, ∑ v' : V, (M v v') ^ q :=
        Fintype.sum_prod_type _
      rw [hlhs_hold, hsum_w, hsum_M] at hhold
      have hquad_nn : 0 ≤ ∑ v : V, ∑ v' : V, y v * y v' * M v v' :=
        Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun v' _ ↦
          mul_nonneg (mul_nonneg (hy_nn v) (hy_nn v')) (hM_nn v v')
      have hcs_q := Real.rpow_le_rpow (sq_nonneg Sw) hcs (by linarith : 0 ≤ q)
      rw [Real.mul_rpow (Finset.sum_nonneg fun s _ ↦ sq_nonneg (G s)) hquad_nn] at hcs_q
      have hhold_q := Real.rpow_le_rpow hquad_nn hhold (by linarith : 0 ≤ q)
      rw [Real.mul_rpow (Real.rpow_nonneg (sq_nonneg Sw) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun v _ ↦
          Finset.sum_nonneg fun v' _ ↦ Real.rpow_nonneg (hM_nn v v') q) _),
        ← Real.rpow_mul (sq_nonneg Sw),
        ← Real.rpow_mul (Finset.sum_nonneg fun v _ ↦
          Finset.sum_nonneg fun v' _ ↦ Real.rpow_nonneg (hM_nn v v') q),
        div_mul_cancel₀ _ (by linarith), one_div_mul_cancel (by linarith),
        Real.rpow_one] at hhold_q
      have hcomb :
          (Sw ^ 2) ^ q ≤
            (∑ s : S, G s ^ 2) ^ q * ((Sw ^ 2) ^ (q - 1) *
              ∑ v : V, ∑ v' : V, (M v v') ^ q) :=
        hcs_q.trans (mul_le_mul_of_nonneg_left hhold_q
          (Real.rpow_nonneg (Finset.sum_nonneg fun s _ ↦ sq_nonneg (G s)) q))
      have hSw_split : (Sw ^ 2) ^ q = Sw ^ 2 * (Sw ^ 2) ^ (q - 1) := by
        have hq_eq : q = 1 + (q - 1) := by ring
        conv_lhs => rw [hq_eq]
        exact Real.rpow_one_add' (sq_nonneg Sw) (by linarith)
      rw [hSw_split] at hcomb
      have hpos_fac : 0 < (Sw ^ 2) ^ (q - 1) :=
        Real.rpow_pos_of_pos (sq_pos_of_pos hSw_pos) (q - 1)
      have hcomb' :
          Sw ^ 2 * (Sw ^ 2) ^ (q - 1) ≤
            ((∑ s : S, G s ^ 2) ^ q * ∑ v : V, ∑ v' : V, (M v v') ^ q) *
              (Sw ^ 2) ^ (q - 1) := by
        linarith
      exact le_of_mul_le_mul_right hcomb' hpos_fac

/-- Finite-sum form of Lemma 3.2 of Sah–Sawhney–Stoner–Zhao (2020) in cleared-exponent form. -/
private lemma sssz_lemma_3_2 {S T U V : Type*} [Fintype S] [Fintype T] [Fintype U] [Fintype V]
    (f : S → T → ℝ) (g : S → T → U → ℝ) (h : S → T → V → ℝ)
    (hf : ∀ s t, 0 ≤ f s t) (hg : ∀ s t u, 0 ≤ g s t u) (hh : ∀ s t v, 0 ≤ h s t v)
    {q : ℝ} (hq : 1 ≤ q) :
    (∑ t : T, ∑ v : V, (∑ s : S, ∑ u : U, f s t * g s t u * h s t v) ^ q) ^ 2 ≤
      (∑ t : T, (∑ s : S, f s t * (∑ u : U, g s t u) ^ 2) ^ q) *
        (∑ t : T, ∑ v : V, ∑ v' : V, (∑ s : S, f s t * h s t v * h s t v') ^ q) := by
  let Z : T → ℝ := fun t ↦ ∑ v : V, (∑ s : S, ∑ u : U, f s t * g s t u * h s t v) ^ q
  let X : T → ℝ := fun t ↦ (∑ s : S, f s t * (∑ u : U, g s t u) ^ 2) ^ q
  let Y : T → ℝ := fun t ↦ ∑ v : V, ∑ v' : V, (∑ s : S, f s t * h s t v * h s t v') ^ q
  have hX_nn : ∀ t, 0 ≤ X t := fun t ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hf s t) (sq_nonneg _)) q
  have hY_nn : ∀ t, 0 ≤ Y t := fun t ↦
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun v' _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (mul_nonneg (hf s t) (hh s t v)) (hh s t v')) q
  have hZ_nn : ∀ t, 0 ≤ Z t := fun t ↦
    Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun s _ ↦
      Finset.sum_nonneg fun u _ ↦ mul_nonneg (mul_nonneg (hf s t) (hg s t u)) (hh s t v)) q
  have hpt : ∀ t : T, Z t ≤ Real.sqrt (X t) * Real.sqrt (Y t) := fun t ↦ by
    let g' : S → U → ℝ := fun s u ↦ Real.sqrt (f s t) * g s t u
    let h' : S → V → ℝ := fun s v ↦ Real.sqrt (f s t) * h s t v
    have hl31 := sssz_lemma_3_1 g' h'
      (fun s u ↦ mul_nonneg (Real.sqrt_nonneg _) (hg s t u))
      (fun s v ↦ mul_nonneg (Real.sqrt_nonneg _) (hh s t v)) hq
    have hZ_eq : (∑ v : V, (∑ s : S, ∑ u : U, g' s u * h' s v) ^ q) = Z t := by
      dsimp only [Z, g', h']
      refine Finset.sum_congr rfl fun v _ ↦ congrArg (· ^ q)
        (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_)
      have hsq : Real.sqrt (f s t) * Real.sqrt (f s t) = f s t := Real.mul_self_sqrt (hf s t)
      calc
        (Real.sqrt (f s t) * g s t u) * (Real.sqrt (f s t) * h s t v)
          = (Real.sqrt (f s t) * Real.sqrt (f s t)) * g s t u * h s t v := by ring
        _ = f s t * g s t u * h s t v := by rw [hsq]
    have hX_eq : (∑ s : S, (∑ u : U, g' s u) ^ 2) ^ q = X t := by
      dsimp only [X, g']
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (hf s t)]
    have hY_eq : (∑ v : V, ∑ v' : V, (∑ s : S, h' s v * h' s v') ^ q) = Y t := by
      dsimp only [Y, h']
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun v' _ ↦
        congrArg (· ^ q) (Finset.sum_congr rfl fun s _ ↦ ?_)
      have hsq : Real.sqrt (f s t) * Real.sqrt (f s t) = f s t := Real.mul_self_sqrt (hf s t)
      calc
        (Real.sqrt (f s t) * h s t v) * (Real.sqrt (f s t) * h s t v')
          = (Real.sqrt (f s t) * Real.sqrt (f s t)) * h s t v * h s t v' := by ring
        _ = f s t * h s t v * h s t v' := by rw [hsq]
    rw [hZ_eq, hX_eq, hY_eq] at hl31
    rw [← Real.sqrt_mul (hX_nn t)]
    exact (Real.le_sqrt (hZ_nn t) (mul_nonneg (hX_nn t) (hY_nn t))).mpr hl31
  have hsum_Z : ∑ t : T, Z t ≤ ∑ t : T, Real.sqrt (X t) * Real.sqrt (Y t) :=
    Finset.sum_le_sum fun t _ ↦ hpt t
  have hsq_Z :
      (∑ t : T, Z t) ^ 2 ≤ (∑ t : T, Real.sqrt (X t) * Real.sqrt (Y t)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun t _ ↦ hZ_nn t) hsum_Z 2
  have hcs := sq_sum_mul_le Finset.univ (fun t ↦ Real.sqrt (X t)) (fun t ↦ Real.sqrt (Y t))
  have hX_sq : (∑ t : T, Real.sqrt (X t) ^ 2) = ∑ t : T, X t :=
    Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (hX_nn t)
  have hY_sq : (∑ t : T, Real.sqrt (Y t) ^ 2) = ∑ t : T, Y t :=
    Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (hY_nn t)
  rw [hX_sq, hY_sq] at hcs
  exact hsq_Z.trans hcs

private lemma log_convex_seq_pow_le {F : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hF_nn : ∀ k, 0 ≤ F k)
    (hF_pos : 0 < F 1 → ∀ k ≤ n, 0 < F k)
    (hconv : ∀ k, k + 2 ≤ n → F (k + 1) ^ 2 ≤ F k * F (k + 2)) :
    F 1 ^ n ≤ F 0 ^ (n - 1) * F n := by
  rcases eq_or_lt_of_le (hF_nn 1) with hF1_zero | hF1_pos
  · rw [← hF1_zero, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (hF_nn 0) _) (hF_nn n)
  · have hpos := hF_pos hF1_pos
    have hstep : ∀ k, k + 1 ≤ n → F 1 * F k ≤ F 0 * F (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [mul_comm]
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hc := hconv k hk
        have hpos_succ : 0 < F (k + 1) := hpos (k + 1) (by omega)
        have hpos_succ2 : 0 < F (k + 2) := hpos (k + 2) hk
        have h1 : F 1 * F (k + 1) ^ 2 ≤ F 1 * (F k * F (k + 2)) :=
          mul_le_mul_of_nonneg_left hc hF1_pos.le
        have h2 : (F 1 * F k) * F (k + 2) ≤ (F 0 * F (k + 1)) * F (k + 2) :=
          mul_le_mul_of_nonneg_right ih' hpos_succ2.le
        have h3 : (F 1 * F (k + 1)) * F (k + 1) ≤ (F 0 * F (k + 2)) * F (k + 1) := by
          linarith
        exact le_of_mul_le_mul_right h3 hpos_succ
    have hpow : ∀ m, m + 1 ≤ n → F 1 ^ (m + 1) ≤ F 0 ^ m * F (m + 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        have hst := hstep (m + 1) hm
        have h0_nn : 0 ≤ F 0 ^ m := pow_nonneg (hF_nn 0) m
        calc
          F 1 ^ (m + 2) = F 1 ^ (m + 1) * F 1 := pow_succ (F 1) (m + 1)
          _ ≤ (F 0 ^ m * F (m + 1)) * F 1 := mul_le_mul_of_nonneg_right ih' hF1_pos.le
          _ = F 0 ^ m * (F 1 * F (m + 1)) := by ring
          _ ≤ F 0 ^ m * (F 0 * F (m + 2)) := mul_le_mul_of_nonneg_left hst h0_nn
          _ = F 0 ^ (m + 1) * F (m + 2) := by
            rw [pow_succ]
            ring
    have hn_eq : (n - 1) + 1 = n := by omega
    simpa only [hn_eq] using hpow (n - 1) (by omega)

end HolderPreliminaries

/-! ### 3. Complete-Bipartite Kernel Counts and the Local Inequality -/

public section BicliqueKernelLocal

/-- Complete-bipartite degree-moment evaluation of a kernel `g : V₁ → V₂ → ℝ` at degrees `(a, b)`
(`b` vertices in `V₁` each of degree `a`, and `a` vertices in `V₂` each of degree `b`):
`∑_{x : Fin b → V₁} (∑_{y : V₂} ∏_{i : Fin b} g (x i) y) ^ a`. -/
@[expose]
noncomputable def bicliqueKernelCount {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a b : ℕ) (g : V₁ → V₂ → ℝ) : ℝ :=
  ∑ x : Fin b → V₁, (∑ y : V₂, ∏ i : Fin b, g (x i) y) ^ a

/-- Definitional unfolding of `SimpleGraph.bicliqueKernelCount`. -/
theorem bicliqueKernelCount_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a b : ℕ) (g : V₁ → V₂ → ℝ) :
    bicliqueKernelCount a b g =
      ∑ x : Fin b → V₁, (∑ y : V₂, ∏ i : Fin b, g (x i) y) ^ a := rfl

/-- Double-product expansion of `SimpleGraph.bicliqueKernelCount`. -/
lemma bicliqueKernelCount_eq_sum_prod {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a b : ℕ) (g : V₁ → V₂ → ℝ) :
    bicliqueKernelCount a b g =
      ∑ x : Fin b → V₁, ∑ y : Fin a → V₂, ∏ i : Fin b, ∏ j : Fin a, g (x i) (y j) := by
  rw [bicliqueKernelCount]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpow :
      (∑ y : V₂, ∏ i : Fin b, g (x i) y) ^ a =
        ∏ _ : Fin a, ∑ y : V₂, ∏ i : Fin b, g (x i) y := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.prod_comm

/-- Transpose symmetry of `SimpleGraph.bicliqueKernelCount`: swapping `(a, b)` and transposing the
kernel `g` preserves `bicliqueKernelCount`. -/
theorem bicliqueKernelCount_swap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a b : ℕ) (g : V₁ → V₂ → ℝ) :
    bicliqueKernelCount a b g = bicliqueKernelCount b a (Function.swap g) := by
  rw [bicliqueKernelCount_eq_sum_prod, bicliqueKernelCount_eq_sum_prod, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ Finset.prod_comm

/-- Nonnegativity of `SimpleGraph.bicliqueKernelCount` for nonnegative kernels. -/
lemma bicliqueKernelCount_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a b : ℕ) {g : V₁ → V₂ → ℝ} (hg : ∀ x y, 0 ≤ g x y) :
    0 ≤ bicliqueKernelCount a b g :=
  Finset.sum_nonneg fun _ _ ↦ pow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hg _ _) a

/-- Agreement of `SimpleGraph.bicliqueKernelCount` on a symmetric matrix `W` with
`(_root_.completeBipartiteGraph (Fin b) (Fin a)).matrixHomCount W`. -/
theorem bicliqueKernelCount_matrix_eq {V : Type*} [Fintype V] (a b : ℕ)
    {W : Matrix V V ℝ} (hW : W.IsSymm) :
    bicliqueKernelCount a b (fun x y ↦ W x y) =
      (_root_.completeBipartiteGraph (Fin b) (Fin a)).matrixHomCount W := by
  rw [matrixHomCount_completeBipartiteGraph_eq_sum hW, Fintype.card_fin]
  rfl

/-- **Path-of-Length-Two Local Inequality** (Sah–Sawhney–Stoner–Zhao 2020, Lemma 3.3): for any
nonnegative kernels `f₁₂ : V₁ → V₂ → ℝ` and `f₂₃ : V₂ → V₃ → ℝ` and integers `1 ≤ β ≤ Δ` and
`2 ≤ γ`, defining `f₂₃^x y z := (f₁₂ x y) ^ (1 / (γ - 1 : ℝ)) * f₂₃ y z`, one has
`(∑ x : V₁, bicliqueKernelCount (γ - 1) β (f₂₃^x) ^ (Δ / β)) ^ γ ≤
  bicliqueKernelCount γ β f₂₃ ^ ((γ - 1) * (Δ / β)) * bicliqueKernelCount Δ γ f₁₂`. -/
theorem bicliqueKernelCount_local_pow_le {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (f₁₂ : V₁ → V₂ → ℝ) (f₂₃ : V₂ → V₃ → ℝ)
    (hf₁₂ : ∀ x y, 0 ≤ f₁₂ x y) (hf₂₃ : ∀ y z, 0 ≤ f₂₃ y z)
    {β Δ γ : ℕ} (hβ : 1 ≤ β) (hβΔ : β ≤ Δ) (hγ : 2 ≤ γ) :
    (∑ x : V₁,
        (bicliqueKernelCount (γ - 1) β
          (fun y z ↦ (f₁₂ x y) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * f₂₃ y z)) ^
          ((Δ : ℝ) / (β : ℝ))) ^ γ ≤
      ((bicliqueKernelCount γ β f₂₃) ^ ((Δ : ℝ) / (β : ℝ))) ^ (γ - 1) *
        bicliqueKernelCount Δ γ f₁₂ := by
  let q : ℝ := (Δ : ℝ) / (β : ℝ)
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  have hq_ge : 1 ≤ q := (one_le_div hβ_pos).mpr (Nat.cast_le.mpr hβΔ)
  have hq_pos : 0 < q := by linarith
  let M : ℕ → ℕ → ℝ := fun i j ↦
    ∑ x : Fin i → V₁,
      (∑ z : Fin j → V₃,
        (∑ y : V₂, (∏ a : Fin i, f₁₂ (x a) y) * (∏ b : Fin j, f₂₃ y (z b))) ^ β) ^ q
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
          (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)) β) q
  let F₁₂ : V₁ → (Fin β → V₂) → ℝ := fun x₀ s ↦ ∏ r : Fin β, f₁₂ x₀ (s r)
  let F₂₃ : (Fin β → V₂) → V₃ → ℝ := fun s z₀ ↦ ∏ r : Fin β, f₂₃ (s r) z₀
  have hF₁₂_nn : ∀ x₀ s, 0 ≤ F₁₂ x₀ s := fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _
  have hF₂₃_nn : ∀ s z₀, 0 ≤ F₂₃ s z₀ := fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _
  have hM_expand : ∀ i j,
      M i j = ∑ x : Fin i → V₁,
        (∑ s : Fin β → V₂, ∑ z : Fin j → V₃,
          (∏ a : Fin i, F₁₂ (x a) s) * (∏ b : Fin j, F₂₃ s (z b))) ^ q := fun i j ↦ by
    dsimp only [M]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (· ^ q) ?_
    have dinner : ∀ z : Fin j → V₃,
        (∑ y : V₂, (∏ a : Fin i, f₁₂ (x a) y) * (∏ b : Fin j, f₂₃ y (z b))) ^ β =
          ∑ s : Fin β → V₂, (∏ a : Fin i, F₁₂ (x a) s) * (∏ b : Fin j, F₂₃ s (z b)) :=
      fun z ↦ by
        have hp :
            (∑ y : V₂, (∏ a : Fin i, f₁₂ (x a) y) * (∏ b : Fin j, f₂₃ y (z b))) ^ β =
              ∏ _ : Fin β, ∑ y : V₂, (∏ a : Fin i, f₁₂ (x a) y) * (∏ b : Fin j, f₂₃ y (z b)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hp, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        · exact Finset.prod_comm
        · exact Finset.prod_comm
    simp_rw [dinner]
    exact Finset.sum_comm
  have hM_step : ∀ i j, M (i + 1) (j + 1) ^ 2 ≤ M i (j + 2) * M (i + 2) j := fun i j ↦ by
    let S' := (Fin β → V₂) × (Fin j → V₃)
    let T' := Fin i → V₁
    let fw : S' → T' → ℝ := fun st t ↦
      (∏ a : Fin i, F₁₂ (t a) st.1) * (∏ b : Fin j, F₂₃ st.1 (st.2 b))
    let g' : S' → T' → V₃ → ℝ := fun st _ u ↦ F₂₃ st.1 u
    let h' : S' → T' → V₁ → ℝ := fun st _ v ↦ F₁₂ v st.1
    have h32 := sssz_lemma_3_2 fw g' h'
      (fun st _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hF₁₂_nn _ _)
        (Finset.prod_nonneg fun _ _ ↦ hF₂₃_nn _ _))
      (fun st _ u ↦ hF₂₃_nn st.1 u)
      (fun st _ v ↦ hF₁₂_nn v st.1) hq_ge
    let eX1 : V₁ × (Fin i → V₁) ≃ (Fin (i + 1) → V₁) :=
      Fin.consEquiv (fun _ : Fin (i + 1) ↦ V₁)
    let eX2 : V₁ × (Fin (i + 1) → V₁) ≃ (Fin (i + 2) → V₁) :=
      Fin.consEquiv (fun _ : Fin (i + 2) ↦ V₁)
    let eZ1 : V₃ × (Fin j → V₃) ≃ (Fin (j + 1) → V₃) :=
      Fin.consEquiv (fun _ : Fin (j + 1) ↦ V₃)
    let eZ2 : V₃ × (Fin (j + 1) → V₃) ≃ (Fin (j + 2) → V₃) :=
      Fin.consEquiv (fun _ : Fin (j + 2) ↦ V₃)
    let eX2' : (Fin i → V₁) × (V₁ × V₁) ≃ (Fin (i + 2) → V₁) :=
      (Equiv.prodComm (Fin i → V₁) (V₁ × V₁)).trans
        ((Equiv.prodAssoc V₁ V₁ (Fin i → V₁)).trans
          ((Equiv.prodCongr (Equiv.refl V₁) eX1).trans eX2))
    let eZ2' : (Fin j → V₃) × (V₃ × V₃) ≃ (Fin (j + 2) → V₃) :=
      (Equiv.prodComm (Fin j → V₃) (V₃ × V₃)).trans
        ((Equiv.prodAssoc V₃ V₃ (Fin j → V₃)).trans
          ((Equiv.prodCongr (Equiv.refl V₃) eZ1).trans eZ2))
    have hlhs :
        (∑ t : T', ∑ v : V₁, (∑ st : S', ∑ u : V₃, fw st t * g' st t u * h' st t v) ^ q) =
          M (i + 1) (j + 1) := by
      rw [hM_expand, ← eX1.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun v _ ↦
        congrArg (· ^ q) ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← eZ1.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun wz _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [fw, g', h', eX1, eZ1, Fin.consEquiv_apply]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hrhs1 :
        (∑ t : T', (∑ st : S', fw st t * (∑ u : V₃, g' st t u) ^ 2) ^ q) = M i (j + 2) := by
      rw [hM_expand]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (· ^ q) ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← eZ2'.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun wz _ ↦ ?_
      rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      have heZ2'_app : eZ2' (wz, (u, u')) = Fin.cons u (Fin.cons u' wz) := rfl
      rw [heZ2'_app]
      dsimp only [fw, g']
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hrhs2 :
        (∑ t : T', ∑ v : V₁, ∑ v' : V₁,
          (∑ st : S', fw st t * h' st t v * h' st t v') ^ q) = M (i + 2) j := by
      rw [hM_expand, ← eX2'.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun v' _ ↦
        congrArg (· ^ q) ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun wz _ ↦ ?_
      have heX2'_app : eX2' (t, (v, v')) = Fin.cons v (Fin.cons v' t) := rfl
      rw [heX2'_app]
      dsimp only [fw, h']
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rwa [hlhs, hrhs1, hrhs2] at h32
  have hM_pos_all : 0 < M 1 (γ - 1) → ∀ i j, 0 < M i j := by
    intro hM1 i j
    obtain ⟨x₀, _, hx₀⟩ :
        ∃ x₀ ∈ (Finset.univ : Finset (Fin 1 → V₁)),
          0 < (∑ z : Fin (γ - 1) → V₃,
            (∑ y : V₂, (∏ a : Fin 1, f₁₂ (x₀ a) y) *
              (∏ b : Fin (γ - 1), f₂₃ y (z b))) ^ β) ^ q := by
      by_contra! hall
      have hz : M 1 (γ - 1) = 0 := Finset.sum_eq_zero fun x hx ↦
        le_antisymm (hall x hx) (Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
              (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
              (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)) β) q)
      exact hM1.ne' hz
    have hsum_z_pos :
        0 < ∑ z : Fin (γ - 1) → V₃,
          (∑ y : V₂, (∏ a : Fin 1, f₁₂ (x₀ a) y) * (∏ b : Fin (γ - 1), f₂₃ y (z b))) ^ β := by
      by_contra hnot
      have hz0 :
          (∑ z : Fin (γ - 1) → V₃,
            (∑ y : V₂, (∏ a : Fin 1, f₁₂ (x₀ a) y) *
              (∏ b : Fin (γ - 1), f₂₃ y (z b))) ^ β) = 0 :=
        le_antisymm (not_lt.mp hnot) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
            (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
            (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)) β)
      rw [hz0, Real.zero_rpow hq_pos.ne'] at hx₀
      exact lt_irrefl 0 hx₀
    obtain ⟨z₀, _, hz₀⟩ := (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ pow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
        (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)) β).mp hsum_z_pos
    have hy_sum_pos :
        0 < ∑ y : V₂, (∏ a : Fin 1, f₁₂ (x₀ a) y) * (∏ b : Fin (γ - 1), f₂₃ y (z₀ b)) := by
      by_contra hnot
      have hy0 := le_antisymm (not_lt.mp hnot) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _) (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _))
      rw [hy0, zero_pow (by omega)] at hz₀
      exact lt_irrefl 0 hz₀
    obtain ⟨y₀, _, hy₀⟩ := (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
      (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)).mp hy_sum_pos
    let x_star : V₁ := x₀ 0
    let z_star : V₃ := z₀ ⟨0, by omega⟩
    have hx_star : 0 < f₁₂ x_star y₀ := by
      by_contra hnot
      have hx_z : f₁₂ x_star y₀ = 0 := le_antisymm (not_lt.mp hnot) (hf₁₂ _ _)
      have hp0 : (∏ a : Fin 1, f₁₂ (x₀ a) y₀) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ 0) hx_z
      rw [hp0, zero_mul] at hy₀
      exact lt_irrefl 0 hy₀
    have hz_star : 0 < f₂₃ y₀ z_star := by
      by_contra hnot
      have hz_z : f₂₃ y₀ z_star = 0 := le_antisymm (not_lt.mp hnot) (hf₂₃ _ _)
      have hp0 : (∏ b : Fin (γ - 1), f₂₃ y₀ (z₀ b)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) hz_z
      rw [hp0, mul_zero] at hy₀
      exact lt_irrefl 0 hy₀
    let x_c : Fin i → V₁ := fun _ ↦ x_star
    let z_c : Fin j → V₃ := fun _ ↦ z_star
    have hprod_pos :
        0 < (∏ a : Fin i, f₁₂ (x_c a) y₀) * (∏ b : Fin j, f₂₃ y₀ (z_c b)) :=
      mul_pos (Finset.prod_pos fun _ _ ↦ hx_star) (Finset.prod_pos fun _ _ ↦ hz_star)
    have hsum_y :
        0 < ∑ y : V₂, (∏ a : Fin i, f₁₂ (x_c a) y) * (∏ b : Fin j, f₂₃ y (z_c b)) :=
      hprod_pos.trans_le (Finset.single_le_sum
        (f := fun y : V₂ ↦ (∏ a : Fin i, f₁₂ (x_c a) y) * (∏ b : Fin j, f₂₃ y (z_c b)))
        (fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
          (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)) (Finset.mem_univ y₀))
    have hsum_z :
        0 < ∑ z : Fin j → V₃,
          (∑ y : V₂, (∏ a : Fin i, f₁₂ (x_c a) y) * (∏ b : Fin j, f₂₃ y (z b))) ^ β :=
      (pow_pos hsum_y β).trans_le (Finset.single_le_sum
        (f := fun z : Fin j → V₃ ↦
          (∑ y : V₂, (∏ a : Fin i, f₁₂ (x_c a) y) * (∏ b : Fin j, f₂₃ y (z b))) ^ β)
        (fun _ _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
          (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)) β) (Finset.mem_univ z_c))
    exact (Real.rpow_pos_of_pos hsum_z q).trans_le (Finset.single_le_sum
      (f := fun x : Fin i → V₁ ↦
        (∑ z : Fin j → V₃,
          (∑ y : V₂, (∏ a : Fin i, f₁₂ (x a) y) * (∏ b : Fin j, f₂₃ y (z b))) ^ β) ^ q)
      (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _)
          (Finset.prod_nonneg fun _ _ ↦ hf₂₃ _ _)) β) q) (Finset.mem_univ x_c))
  let Fseq : ℕ → ℝ := fun k ↦ M k (γ - k)
  have hFseq_conv : ∀ k, k + 2 ≤ γ → Fseq (k + 1) ^ 2 ≤ Fseq k * Fseq (k + 2) := by
    intro k hk
    dsimp only [Fseq]
    have h1 : γ - (k + 1) = (γ - (k + 2)) + 1 := by omega
    have h2 : γ - k = (γ - (k + 2)) + 2 := by omega
    rw [h1, h2]
    exact hM_step k (γ - (k + 2))
  have hbound := log_convex_seq_pow_le hγ (fun k ↦ hM_nn k (γ - k))
    (fun h1 k _ ↦ hM_pos_all h1 k (γ - k)) hFseq_conv
  have hF0 : Fseq 0 = (bicliqueKernelCount γ β f₂₃) ^ q := by
    dsimp only [Fseq, M]
    rw [Nat.sub_zero, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    rw [bicliqueKernelCount_swap γ β f₂₃, bicliqueKernelCount]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg (· ^ β) (Finset.sum_congr rfl fun y _ ↦ ?_)
    simp [Function.swap]
  have hFγ : Fseq γ = bicliqueKernelCount Δ γ f₁₂ := by
    dsimp only [Fseq, M]
    rw [Nat.sub_self, bicliqueKernelCount]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hprod0 : ∀ y : V₂, (∏ b : Fin 0, f₂₃ y ((default : Fin 0 → V₃) b)) = 1 :=
      fun _ ↦ Finset.prod_empty
    simp_rw [hprod0, mul_one]
    have hsum_nn : 0 ≤ ∑ y : V₂, ∏ a : Fin γ, f₁₂ (x a) y :=
      Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf₁₂ _ _
    rw [← Real.rpow_natCast _ β, ← Real.rpow_mul hsum_nn]
    dsimp only [q]
    rw [mul_div_cancel₀ _ hβ_pos.ne', Real.rpow_natCast]
  have hF1 :
      Fseq 1 =
        ∑ x : V₁,
          (bicliqueKernelCount (γ - 1) β
            (fun y z ↦ (f₁₂ x y) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * f₂₃ y z)) ^ q := by
    dsimp only [Fseq, M]
    let e1 : V₁ ≃ (Fin 1 → V₁) :=
      { toFun := fun x _ ↦ x
        invFun := fun g ↦ g 0
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ rfl }
    rw [← e1.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (· ^ q) ?_
    rw [bicliqueKernelCount_swap (γ - 1) β, bicliqueKernelCount]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg (· ^ β) (Finset.sum_congr rfl fun y _ ↦ ?_)
    have hγ1_pos : (0 : ℝ) < (γ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [Fin.prod_univ_one]
    dsimp only [e1, Function.swap, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast ((f₁₂ x y) ^ (1 / ((γ - 1 : ℕ) : ℝ))) (γ - 1),
      ← Real.rpow_mul (hf₁₂ x y), one_div_mul_cancel hγ1_pos.ne', Real.rpow_one]
  change Fseq 1 ^ γ ≤ Fseq 0 ^ (γ - 1) * Fseq γ at hbound
  rwa [hF1, hF0, hFγ] at hbound

end BicliqueKernelLocal

end SimpleGraph
