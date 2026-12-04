module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Combinatorics.Enumerative.MultivariateFaaDiBruno.MultiIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Christoffel--Darboux Repulsion, Graded-Lex Prefixes, and Multivariate OP Kernels

Univariate Christoffel--Darboux repulsion identities and support bounds, graded-lex multi-index
rank and prefix slice bounds, and multivariate product OP kernel repulsion bounds (with a
non-factorization witness on `[-1, 1]^2`).

## Main declarations

* `Polynomial.IsMonicOrthogonalOn.{integrableOn_christoffelDarbouxKernel_sq,
  integral_christoffelDarbouxKernel_sq, integrableOn_sub_sq_mul_christoffelDarbouxKernel_sq,
  integral_sub_sq_mul_christoffelDarbouxKernel_sq,
  integral_sub_sq_mul_christoffelDarbouxKernel_sq_iter,
  monicRecBeta_le_sq_of_subset_Icc, integral_sub_sq_mul_christoffelDarbouxKernel_sq_le}`
* `Fin.{gradedLexRank, gradedLexPrefix, gradedLexRank_strictMono, gradedLexRank_lt_iff,
  gradedLexRank_injective, mem_gradedLexPrefix_iff, mem_gradedLexPrefix_of_gradedLexLt,
  mem_gradedLexPrefix_of_le, card_gradedLexPrefix,
  card_image_update_gradedLexPrefix_pow_le, card_image_update_gradedLexPrefix_le}`
* `Polynomial.{orthoProdBasis, prodOPKernel, prodOPKernel_box_eq_prod, gradedLexOPKernel,
  exists_gradedLexOPKernel_two_four_ne_tensor_prod,
  integrableOn_coord_sub_sq_mul_prodOPKernel_sq, integral_coord_sub_sq_mul_prodOPKernel_sq,
  integral_sq_norm_sub_mul_gradedLexOPKernel_sq_le,
  integral_sq_norm_sub_mul_gradedLexOPKernel_sq_div}`
-/

public section

open PaperLib.Polynomial

open Finset MeasureTheory
open scoped Polynomial

/-! ### 1. Univariate Christoffel--Darboux Repulsion -/

namespace Polynomial

private lemma integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x, ((f₁ x + f₂ x) + f₃ x) ∂μ = (∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ) + ∫ x, f₃ x ∂μ := by
  have h₁₂ : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    ∫ x, ((f₁ x + f₂ x) + (f₃ x + f₄ x)) ∂μ =
      (∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ) := by
  have h₁₂ : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h₃₄ : Integrable (fun x ↦ f₃ x + f₄ x) μ := h₃.add h₄
  rw [integral_add h₁₂ h₃₄, integral_add h₁ h₂, integral_add h₃ h₄]

namespace IsMonicOrthogonalOn

private lemma kernel_sq_expand (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (w : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    (christoffelDarbouxKernel P h n p.1 p.2) ^ 2 * (w p.1 * w p.2) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (h j * h k)⁻¹ *
        (((P j).eval p.1 * (P k).eval p.1 * w p.1) *
          ((P j).eval p.2 * (P k).eval p.2 * w p.2)) := by
  simp only [christoffelDarbouxKernel_def, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section Repulsion1D

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P h)

include hO

private lemma integrableOn_mul_prod_eval {a b c d : ℕ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((P a).eval p.1 * (P b).eval p.1 * w p.1) *
      ((P c).eval p.2 * (P d).eval p.2 * w p.2)) (s ×ˢ s) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (hO.integrable a b).mul_prod (hO.integrable c d)

private lemma setIntegral_mul_prod_eval {a b c d : ℕ} :
    ∫ p in s ×ˢ s, ((P a).eval p.1 * (P b).eval p.1 * w p.1) *
        ((P c).eval p.2 * (P d).eval p.2 * w p.2) =
      (if a = b then h b else 0) * (if c = d then h d else 0) := by
  rw [Measure.volume_eq_prod]
  exact (setIntegral_prod_mul (fun x ↦ (P a).eval x * (P b).eval x * w x)
    (fun y ↦ (P c).eval y * (P d).eval y * w y) s s).trans (by rw [hO.ortho a b, hO.ortho c d])

/-- The squared Christoffel--Darboux kernel weighted by `w(x) * w(y)` is integrable on `s ×ˢ s`.
-/
theorem integrableOn_christoffelDarbouxKernel_sq (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (christoffelDarbouxKernel P h n p.1 p.2) ^ 2 * (w p.1 * w p.2)) (s ×ˢ s) := by
  simp_rw [kernel_sq_expand]
  exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (hO.integrableOn_mul_prod_eval (a := j) (b := k) (c := j) (d := k)).const_mul _

/-- The `L²(s × s, w ⊗ w)` squared norm of the `n`-th Christoffel--Darboux kernel equals `n`.
-/
theorem integral_christoffelDarbouxKernel_sq (n : ℕ) :
    ∫ p in s ×ˢ s, (christoffelDarbouxKernel P h n p.1 p.2) ^ 2 * (w p.1 * w p.2) = (n : ℝ) := by
  simp_rw [kernel_sq_expand]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (hO.integrableOn_mul_prod_eval (a := j) (b := k) (c := j) (d := k)).const_mul _]
  have hrow : ∀ j ∈ Finset.range n, (∫ p in s ×ˢ s, ∑ k ∈ Finset.range n, (h j * h k)⁻¹ *
      (((P j).eval p.1 * (P k).eval p.1 * w p.1) * ((P j).eval p.2 * (P k).eval p.2 * w p.2))) =
      1 := fun j hj ↦ by
    rw [integral_finsetSum _ fun k _ ↦
        (hO.integrableOn_mul_prod_eval (a := j) (b := k) (c := j) (d := k)).const_mul _,
      Finset.sum_eq_single j]
    · have hj0 := hO.normSq_ne_zero j
      rw [integral_const_mul, hO.setIntegral_mul_prod_eval]; simp; field_simp [hj0]
    · intro k _ hkj; rw [integral_const_mul, hO.setIntegral_mul_prod_eval]; simp [Ne.symm hkj]
    · exact fun hnj ↦ absurd hj hnj
  rw [Finset.sum_congr rfl hrow]; simp

private lemma sub_sq_mul_cd_sq_eq (m : ℕ) (x y : ℝ) :
    (x - y) ^ 2 * (christoffelDarbouxKernel P h (m + 1) x y) ^ 2 * (w x * w y) =
      ((h m)⁻¹ ^ 2 * (((P (m + 1)).eval x * (P (m + 1)).eval x * w x) *
          ((P m).eval y * (P m).eval y * w y)) +
        (-2 * (h m)⁻¹ ^ 2) * (((P (m + 1)).eval x * (P m).eval x * w x) *
          ((P (m + 1)).eval y * (P m).eval y * w y))) +
      (h m)⁻¹ ^ 2 * (((P m).eval x * (P m).eval x * w x) *
        ((P (m + 1)).eval y * (P (m + 1)).eval y * w y)) := by
  rw [show (x - y) ^ 2 * (christoffelDarbouxKernel P h (m + 1) x y) ^ 2 =
    ((x - y) * christoffelDarbouxKernel P h (m + 1) x y) ^ 2 by ring, hO.christoffelDarboux m]; ring

/-- The repulsion integrand `(x - y)^2 K_n(x, y)^2 w(x) w(y)` is integrable on `s ×ˢ s`. -/
theorem integrableOn_sub_sq_mul_christoffelDarbouxKernel_sq (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (p.1 - p.2) ^ 2 * (christoffelDarbouxKernel P h n p.1 p.2) ^ 2 * (w p.1 * w p.2))
      (s ×ˢ s) := by
  cases n with
  | zero => simp [christoffelDarbouxKernel_zero]
  | succ m =>
    simp_rw [hO.sub_sq_mul_cd_sq_eq m]
    exact (((hO.integrableOn_mul_prod_eval (a := m + 1) (b := m + 1) (c := m) (d := m)).const_mul
      _).add ((hO.integrableOn_mul_prod_eval (a := m + 1) (b := m) (c := m + 1)
        (d := m)).const_mul _)).add
      ((hO.integrableOn_mul_prod_eval (a := m) (b := m) (c := m + 1) (d := m + 1)).const_mul _)

/-- **Univariate Christoffel--Darboux repulsion identity**:
`∫ p in s ×ˢ s, (p.1 - p.2)^2 K_n(p.1, p.2)^2 w(p.1) w(p.2) = 2 * β_n`. -/
theorem integral_sub_sq_mul_christoffelDarbouxKernel_sq (n : ℕ) :
    ∫ p in s ×ˢ s, (p.1 - p.2) ^ 2 * (christoffelDarbouxKernel P h n p.1 p.2) ^ 2 *
      (w p.1 * w p.2) = 2 * monicRecBeta h n := by
  cases n with
  | zero => simp [christoffelDarbouxKernel_zero, monicRecBeta_zero]
  | succ m =>
    have h1 := (hO.integrableOn_mul_prod_eval (a := m + 1) (b := m + 1) (c := m) (d := m)).const_mul
      ((h m)⁻¹ ^ 2)
    have h2 := (hO.integrableOn_mul_prod_eval (a := m + 1) (b := m) (c := m + 1) (d := m)).const_mul
      (-2 * (h m)⁻¹ ^ 2)
    have h3 := (hO.integrableOn_mul_prod_eval (a := m) (b := m) (c := m + 1) (d := m + 1)).const_mul
      ((h m)⁻¹ ^ 2)
    simp_rw [hO.sub_sq_mul_cd_sq_eq m]
    rw [integral_add3 h1 h2 h3, integral_const_mul, integral_const_mul, integral_const_mul,
      hO.setIntegral_mul_prod_eval, hO.setIntegral_mul_prod_eval, hO.setIntegral_mul_prod_eval]
    have hm0 := hO.normSq_ne_zero m
    simp [monicRecBeta_succ]; field_simp [hm0]; ring

/-- Iterated-integral form of the univariate Christoffel--Darboux repulsion identity. -/
theorem integral_sub_sq_mul_christoffelDarbouxKernel_sq_iter (n : ℕ) :
    ∫ x in s, ∫ y in s, (x - y) ^ 2 * (christoffelDarbouxKernel P h n x y) ^ 2 * (w x * w y) =
      2 * monicRecBeta h n := by
  have hprod := hO.integrableOn_sub_sq_mul_christoffelDarbouxKernel_sq n
  rw [IntegrableOn, Measure.volume_eq_prod] at hprod
  rw [← hO.integral_sub_sq_mul_christoffelDarbouxKernel_sq n, Measure.volume_eq_prod]
  exact (MeasureTheory.setIntegral_prod _ hprod).symm

/-- Whenever `s ⊆ [-R, R]` and `w ≥ 0` on `s`, every off-diagonal recurrence coefficient
satisfies `β_n ≤ R^2` for `n ≥ 1`. -/
theorem monicRecBeta_le_sq_of_subset_Icc (hs : MeasurableSet s) {R : ℝ}
    (hsub : s ⊆ Set.Icc (-R) R) (hw : ∀ x ∈ s, 0 ≤ w x) {n : ℕ} (hn : 1 ≤ n) :
    monicRecBeta h n ≤ R ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [monicRecBeta_succ, div_le_iff₀ (hO.normSq_pos m)]
  let α := monicRecAlpha s w P h m; let β := monicRecBeta h m
  let Q : ℝ[X] := C α * P m + C β * P (m - 1)
  have hXP : ∀ x, (X * P m).eval x = (P (m + 1)).eval x + Q.eval x := fun x ↦ by
    have hr := congrArg (eval x) (hO.three_term_recurrence m)
    simp only [eval_add, eval_mul, eval_C, Q] at hr ⊢; linarith
  have hQ_ortho : ∫ x in s, Q.eval x * (P (m + 1)).eval x * w x = 0 := by
    rw [show (fun x ↦ Q.eval x * (P (m + 1)).eval x * w x) = fun x ↦
        α * ((P m).eval x * (P (m + 1)).eval x * w x) +
          β * ((P (m - 1)).eval x * (P (m + 1)).eval x * w x) by
        ext x; simp only [Q, eval_add, eval_mul, eval_C]; ring,
      integral_add ((hO.integrable m (m + 1)).const_mul α)
        ((hO.integrable (m - 1) (m + 1)).const_mul β),
      integral_const_mul, integral_const_mul, hO.integral_mul_eq_zero (by omega),
      hO.integral_mul_eq_zero (by omega)]; ring
  have hlow : h (m + 1) ≤ ∫ x in s, (X * P m).eval x * (X * P m).eval x * w x := by
    have hsplit : (fun x ↦ (X * P m).eval x * (X * P m).eval x * w x) = fun x ↦
        ((P (m + 1)).eval x * (P (m + 1)).eval x * w x +
          2 * (Q.eval x * (P (m + 1)).eval x * w x)) + Q.eval x * Q.eval x * w x := by
      ext x; rw [hXP x]; ring
    have hQ0 : 0 ≤ ∫ x in s, Q.eval x * Q.eval x * w x :=
      setIntegral_nonneg hs fun x hx ↦ mul_nonneg (mul_self_nonneg _) (hw x hx)
    rw [hsplit, integral_add3 (hO.integrable (m + 1) (m + 1))
        ((hO.integrableOn_eval_mul_eval_mul_weight Q (P (m + 1))).const_mul 2)
        (hO.integrableOn_eval_mul_eval_mul_weight Q Q),
      integral_const_mul, hQ_ortho, hO.ortho (m + 1) (m + 1)]
    simp only [↓reduceIte, mul_zero, add_zero]; linarith
  have hup : ∫ x in s, (X * P m).eval x * (X * P m).eval x * w x ≤ R ^ 2 * h m := by
    refine (setIntegral_mono_on (hO.integrableOn_eval_mul_eval_mul_weight (X * P m) (X * P m))
      ((hO.integrable m m).const_mul (R ^ 2)) hs fun x hx ↦ ?_).trans_eq ?_
    · obtain ⟨_, _⟩ := hsub hx
      have hx2 : (X * P m).eval x * (X * P m).eval x * w x =
          x ^ 2 * ((P m).eval x * (P m).eval x * w x) := by simp [eval_mul, eval_X]; ring
      rw [hx2]; exact mul_le_mul_of_nonneg_right (by nlinarith)
        (mul_nonneg (mul_self_nonneg _) (hw x hx))
    · rw [integral_const_mul, hO.ortho m m]; simp
  exact hlow.trans hup

/-- Whenever `s ⊆ [-R, R]` and `w ≥ 0` on `s`, the univariate Christoffel--Darboux repulsion
integral is bounded above by `2 * R ^ 2` for all `n : ℕ`. -/
theorem integral_sub_sq_mul_christoffelDarbouxKernel_sq_le (hs : MeasurableSet s)
    {R : ℝ} (hsub : s ⊆ Set.Icc (-R) R) (hw : ∀ x ∈ s, 0 ≤ w x) (n : ℕ) :
    ∫ p in s ×ˢ s, (p.1 - p.2) ^ 2 * (christoffelDarbouxKernel P h n p.1 p.2) ^ 2 *
      (w p.1 * w p.2) ≤ 2 * R ^ 2 := by
  rw [hO.integral_sub_sq_mul_christoffelDarbouxKernel_sq n]
  cases n with
  | zero => rw [monicRecBeta_zero, mul_zero]; positivity
  | succ m => linarith [hO.monicRecBeta_le_sq_of_subset_Icc hs hsub hw (Nat.succ_pos m)]

end Repulsion1D

end IsMonicOrthogonalOn

end Polynomial

/-! ### 2. Graded-Lex Multi-Index Order, Prefixes, and Slice Count Bounds -/

namespace Fin

section GradedLex

open PaperLib.Fin

/-- The graded-lexicographic rank of a multi-index `α : Fin d → ℕ`, counting the number of
multi-indices strictly preceding `α` in `Fin.gradedLexLt`. -/
@[expose] noncomputable def gradedLexRank (d : ℕ) (α : Fin d → ℕ) : ℕ :=
  (@Finset.filter _ (fun β ↦ gradedLexLt β α) (Classical.decPred _)
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (multiDegree α))).card

/-- Definitional equation for `Fin.gradedLexRank`. -/
theorem gradedLexRank_def (d : ℕ) (α : Fin d → ℕ) :
    gradedLexRank d α = (@Finset.filter _ (fun β ↦ gradedLexLt β α) (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (multiDegree α))).card := rfl

private lemma coord_le_multiDegree {d : ℕ} (α : Fin d → ℕ) (i : Fin d) : α i ≤ multiDegree α :=
  Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma multiDegree_le_of_gradedLexLt {d : ℕ} {β α : Fin d → ℕ}
    (h : gradedLexLt β α) : multiDegree β ≤ multiDegree α := by
  rcases (gradedLexLt_def β α).mp h with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

private lemma gradedLexRank_eq_card_filter_of_le {d : ℕ} {α : Fin d → ℕ} {N : ℕ}
    (hN : multiDegree α ≤ N) :
    gradedLexRank d α = (@Finset.filter _ (fun β ↦ gradedLexLt β α) (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic N)).card := by
  classical
  rw [gradedLexRank_def]; congr 1; ext β
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨fun ⟨hβ, hlt⟩ ↦ ⟨fun i ↦ (hβ i).trans hN, hlt⟩,
    fun ⟨_, hlt⟩ ↦ ⟨fun i ↦ (coord_le_multiDegree β i).trans (multiDegree_le_of_gradedLexLt hlt),
      hlt⟩⟩

/-- The graded-lex rank of the zero multi-index is `0`. -/
@[simp]
theorem gradedLexRank_zero (d : ℕ) : gradedLexRank d 0 = 0 := by
  classical
  rw [gradedLexRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β _ hlt
  have hdeg := multiDegree_le_of_gradedLexLt hlt
  rw [multiDegree_zero, Nat.le_zero, multiDegree_eq_zero_iff] at hdeg
  subst hdeg; exact gradedLexLt_irrefl 0 hlt

/-- Every coordinate `α i` is bounded above by `gradedLexRank d α`. -/
theorem coord_le_gradedLexRank {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    α i ≤ gradedLexRank d α := by
  classical
  let f : ℕ → Fin d → ℕ := fun k ↦ Function.update α i k
  have hinj : Function.Injective f := fun _ _ heq ↦ by simpa [f] using congr_fun heq i
  have hsub : (Finset.range (α i)).image f ⊆ (@Finset.filter _ (fun β ↦ gradedLexLt β α)
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (multiDegree α))) := by
    intro β hβ; rcases Finset.mem_image.mp hβ with ⟨k, hk, rfl⟩
    have hki : k < α i := Finset.mem_range.mp hk
    have hdeg_lt : multiDegree (f k) < multiDegree α :=
      Finset.sum_lt_sum (fun j _ ↦ if hj : j = i then by subst hj; simpa [f] using hki.le else by
        simp [f, hj]) ⟨i, Finset.mem_univ i, by simpa [f] using hki⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun j ↦ Finset.mem_Iic.mpr ((coord_le_multiDegree (f k) j).trans hdeg_lt.le),
      (gradedLexLt_def (f k) α).mpr (Or.inl hdeg_lt)⟩
  calc α i = (Finset.range (α i)).card := (Finset.card_range _).symm
    _ = ((Finset.range (α i)).image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ gradedLexRank d α := Finset.card_le_card hsub

/-- `Fin.gradedLexRank d` is strictly monotone with respect to `Fin.gradedLexLt`. -/
theorem gradedLexRank_strictMono {d : ℕ} {β α : Fin d → ℕ} (h : gradedLexLt β α) :
    gradedLexRank d β < gradedLexRank d α := by
  classical
  have hβα := multiDegree_le_of_gradedLexLt h
  rw [gradedLexRank_eq_card_filter_of_le hβα, gradedLexRank_eq_card_filter_of_le le_rfl]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨β, ?_, by simp⟩)
  · intro γ hγ; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hγ ⊢
    exact ⟨hγ.1, gradedLexLt_trans hγ.2 h⟩
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    exact ⟨fun i ↦ (coord_le_multiDegree β i).trans hβα, h⟩

/-- Rank comparison characterizes `Fin.gradedLexLt`. -/
@[simp]
theorem gradedLexRank_lt_iff {d : ℕ} {β α : Fin d → ℕ} :
    gradedLexRank d β < gradedLexRank d α ↔ gradedLexLt β α :=
  ⟨fun hlt ↦ match gradedLexLt_trichotomy β α with
    | Or.inl h => h | Or.inr (Or.inl rfl) => False.elim (lt_irrefl _ hlt)
    | Or.inr (Or.inr h) => False.elim (lt_asymm hlt (gradedLexRank_strictMono h)),
   gradedLexRank_strictMono⟩

/-- `Fin.gradedLexRank d` is injective on `Fin d → ℕ`. -/
theorem gradedLexRank_injective {d : ℕ} : Function.Injective (gradedLexRank d) := fun β α heq ↦
  match gradedLexLt_trichotomy β α with
  | Or.inl h => False.elim ((gradedLexRank_strictMono h).ne heq)
  | Or.inr (Or.inl h) => h
  | Or.inr (Or.inr h) => False.elim ((gradedLexRank_strictMono h).ne heq.symm)

/-- The `p`-element graded-lex prefix in `Fin d → ℕ`, consisting of all multi-indices of
`Fin.gradedLexRank` strictly less than `p`. -/
@[expose] noncomputable def gradedLexPrefix (d p : ℕ) : Finset (Fin d → ℕ) :=
  @Finset.filter _ (fun α ↦ gradedLexRank d α < p) (Classical.decPred _)
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic p)

/-- Definitional equation for `Fin.gradedLexPrefix`. -/
theorem gradedLexPrefix_def (d p : ℕ) :
    gradedLexPrefix d p = @Finset.filter _ (fun α ↦ gradedLexRank d α < p) (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic p) := rfl

/-- The empty graded-lex prefix `gradedLexPrefix d 0`. -/
@[simp] theorem gradedLexPrefix_zero (d : ℕ) : gradedLexPrefix d 0 = ∅ := by
  classical
  simp [gradedLexPrefix_def]

/-- Membership in `Fin.gradedLexPrefix d p` is equivalent to `gradedLexRank d α < p`. -/
@[simp]
theorem mem_gradedLexPrefix_iff {d p : ℕ} {α : Fin d → ℕ} :
    α ∈ gradedLexPrefix d p ↔ gradedLexRank d α < p := by
  classical
  simp only [gradedLexPrefix_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  exact fun hlt i ↦ ((coord_le_gradedLexRank α i).trans_lt hlt).le

/-- Graded-lex prefixes are downward closed under `Fin.gradedLexLt`. -/
theorem mem_gradedLexPrefix_of_gradedLexLt {d p : ℕ} {β α : Fin d → ℕ}
    (h : gradedLexLt β α) (hα : α ∈ gradedLexPrefix d p) : β ∈ gradedLexPrefix d p :=
  mem_gradedLexPrefix_iff.mpr ((gradedLexRank_strictMono h).trans (mem_gradedLexPrefix_iff.mp hα))

/-- Graded-lex prefixes are coordinatewise downward closed. -/
theorem mem_gradedLexPrefix_of_le {d p : ℕ} {β α : Fin d → ℕ}
    (hle : ∀ i, β i ≤ α i) (hα : α ∈ gradedLexPrefix d p) : β ∈ gradedLexPrefix d p := by
  by_cases hEq : β = α
  · rwa [hEq]
  · obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
      by_contra hall; push Not at hall; exact hEq (funext fun i ↦ le_antisymm (hle i) (hall i))
    exact mem_gradedLexPrefix_of_gradedLexLt
      ((gradedLexLt_def β α).mpr (Or.inl (Finset.sum_lt_sum (fun j _ ↦ hle j)
        ⟨i, mem_univ i, hi⟩))) hα

private lemma exists_gradedLexRank_eq {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∃ α : Fin d → ℕ, gradedLexRank d α = r := by
  classical
  let D : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic r).filter fun α ↦ multiDegree α ≤ r
  have hD_card : r + 1 ≤ D.card := by
    let i₀ : Fin d := ⟨0, hd⟩; let inj : ℕ → Fin d → ℕ := fun m ↦ Pi.single i₀ m
    have hsub : (Finset.Iic r).image inj ⊆ D := by
      intro α hα; rcases Finset.mem_image.mp hα with ⟨m, hm, rfl⟩
      have hmr : m ≤ r := Finset.mem_Iic.mp hm
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ Finset.mem_Iic.mpr (if hj : j = i₀ then by subst hj; simpa [inj] using hmr
        else by simp [inj, hj]), by simpa [inj, multiDegree_def] using hmr⟩
    calc r + 1 = (Finset.Iic r).card := (Nat.card_Iic r).symm
      _ = ((Finset.Iic r).image inj).card := (Finset.card_image_of_injective _
        fun _ _ e ↦ by simpa [inj] using congr_fun e i₀).symm
      _ ≤ D.card := Finset.card_le_card hsub
  let codeEmb : (Fin d → ℕ) ↪ ℕ ×ₗ Lex (Fin d → ℕ) :=
    ⟨fun α ↦ toLex (multiDegree α, toLex α),
      fun _ _ huv ↦ ofLex_inj.1 (congr_arg Prod.snd (congr_arg ofLex huv))⟩
  let E := D.image codeEmb
  have hcardE : E.card = D.card := Finset.card_image_of_injective _ codeEmb.injective
  let idx : Fin D.card := ⟨r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hD_card⟩
  rcases Finset.mem_image.mp (E.orderEmbOfFin_mem hcardE idx) with ⟨α, hαD, hα_code⟩
  refine ⟨α, ?_⟩
  have hα_deg : multiDegree α ≤ r := (Finset.mem_filter.mp hαD).2
  rw [gradedLexRank_eq_card_filter_of_le hα_deg]
  have hflt : (@Finset.filter _ (fun β ↦ gradedLexLt β α) (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic r)) = D.filter (fun β ↦ gradedLexLt β α) := by
    ext β; simp only [D, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    exact ⟨fun ⟨hβ, hlt⟩ ↦ ⟨⟨hβ, (multiDegree_le_of_gradedLexLt hlt).trans hα_deg⟩, hlt⟩,
      fun ⟨⟨hβ, _⟩, hlt⟩ ↦ ⟨hβ, hlt⟩⟩
  have hmap_eq : (D.filter (fun β ↦ gradedLexLt β α)).image codeEmb =
      (Finset.Iio idx).image (E.orderEmbOfFin hcardE) := by
    ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Iio]; constructor
    · rintro ⟨β, ⟨hβD, hlt⟩, rfl⟩
      let j := (E.orderIsoOfFin hcardE).symm ⟨codeEmb β, Finset.mem_image.mpr ⟨β, hβD, rfl⟩⟩
      have hj : E.orderEmbOfFin hcardE j = codeEmb β := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congr_arg Subtype.val ((E.orderIsoOfFin hcardE).apply_symm_apply _)
      refine ⟨j, (E.orderEmbOfFin hcardE).lt_iff_lt.mp ?_, hj⟩
      rw [hj, ← hα_code]; exact (gradedLexLt_iff β α).mp hlt
    · rintro ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp (E.orderEmbOfFin_mem hcardE j) with ⟨β, hβD, hβ_code⟩
      refine ⟨β, ⟨hβD, (gradedLexLt_iff β α).mpr ?_⟩, hβ_code⟩
      change codeEmb β < codeEmb α
      rw [hβ_code, hα_code]; exact (E.orderEmbOfFin hcardE).strictMono hj
  have hc1 := congr_arg Finset.card hmap_eq
  rw [Finset.card_image_of_injective _ codeEmb.injective,
    Finset.card_image_of_injective _ (E.orderEmbOfFin hcardE).injective, Fin.card_Iio] at hc1
  exact hflt ▸ hc1

/-- For `0 < d`, the graded-lex prefix `gradedLexPrefix d p` has exact cardinality `p`. -/
theorem card_gradedLexPrefix {d : ℕ} (hd : 0 < d) (p : ℕ) : (gradedLexPrefix d p).card = p := by
  have himg : (gradedLexPrefix d p).image (gradedLexRank d) = Finset.range p := by
    ext r; simp only [Finset.mem_image, mem_gradedLexPrefix_iff, Finset.mem_range]
    exact ⟨fun ⟨_, hα, heq⟩ ↦ heq ▸ hα,
      fun hr ↦ let ⟨α, hα⟩ := exists_gradedLexRank_eq hd r; ⟨α, hα ▸ hr, hα⟩⟩
  rw [← Finset.card_image_of_injective _ gradedLexRank_injective, himg, Finset.card_range]

/-- **Nat-form graded-lex coordinate-slice count bound**: projecting `gradedLexPrefix d p`
along coordinate `i` via `α ↦ Function.update α i 0` yields `S_i` satisfying
`S_i.card ^ d ≤ (2 * d) ^ (d * (d - 1)) * p ^ (d - 1)`. -/
theorem card_image_update_gradedLexPrefix_pow_le {d : ℕ} (hd : 0 < d) (p : ℕ) (i : Fin d) :
    ((gradedLexPrefix d p).image (fun α ↦ Function.update α i 0)).card ^ d ≤
      (2 * d) ^ (d * (d - 1)) * p ^ (d - 1) := by
  set S_i := (gradedLexPrefix d p).image (fun α ↦ Function.update α i 0)
  by_cases hp : p = 0
  · subst hp; simp [S_i, zero_pow hd.ne']
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  set D : ℕ := (gradedLexPrefix d p).sup multiDegree
  let proj : (Fin d → ℕ) → ({j : Fin d // j ≠ i} → ℕ) := fun β j ↦ β j.1
  have hproj_inj : Set.InjOn proj (S_i : Set (Fin d → ℕ)) := by
    rintro β₁ hβ₁ β₂ hβ₂ heq
    rcases Finset.mem_image.mp hβ₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hβ₂ with ⟨_, _, rfl⟩
    ext j; exact if hj : j = i then by subst hj; simp else by
      simpa [proj, hj] using congr_fun heq ⟨j, hj⟩
  have hproj_sub :
      S_i.image proj ⊆ Fintype.piFinset fun _ : {j : Fin d // j ≠ i} ↦ Finset.Iic D := by
    intro γ hγ; rcases Finset.mem_image.mp hγ with ⟨β, hβ, rfl⟩
    rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩
    exact Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Iic.mpr (by
      simpa [proj, Function.update_of_ne j.2] using
        (coord_le_multiDegree α j.1).trans (Finset.le_sup (f := multiDegree) hα))
  have hSi_le : S_i.card ≤ (D + 1) ^ (d - 1) := by
    have hcard_sub : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    calc S_i.card = (S_i.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
      _ ≤ (Fintype.piFinset fun _ : {j : Fin d // j ≠ i} ↦ Finset.Iic D).card :=
        Finset.card_le_card hproj_sub
      _ = (D + 1) ^ (d - 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_sub, Nat.card_Iic]
  by_cases hD : D < 2 * d
  · calc S_i.card ^ d ≤ ((2 * d) ^ (d - 1)) ^ d :=
          Nat.pow_le_pow_left (hSi_le.trans (Nat.pow_le_pow_left hD (d - 1))) d
      _ = (2 * d) ^ (d * (d - 1)) * 1 := by rw [← pow_mul, mul_comm (d - 1) d, mul_one]
      _ ≤ (2 * d) ^ (d * (d - 1)) * p ^ (d - 1) :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow (d - 1) p hp_pos)
  · have hD_ge : 2 * d ≤ D := Nat.le_of_not_lt hD
    obtain ⟨α₀, hα₀_mem, hα₀_sup⟩ := Finset.exists_mem_eq_sup _
      (by rw [← Finset.card_pos, card_gradedLexPrefix hd p]; exact hp_pos) multiDegree
    let m : ℕ := (D - 1) / d
    have hbox_sub : (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic m) ⊆ gradedLexPrefix d p := by
      intro γ hγ
      have hdeg_le : multiDegree γ ≤ d * m :=
        (Finset.sum_le_sum fun j _ ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hγ j)).trans_eq
          (by simp)
      exact mem_gradedLexPrefix_of_gradedLexLt ((gradedLexLt_def γ α₀).mpr (Or.inl (by
        rw [← hα₀_sup]
        exact lt_of_le_of_lt (hdeg_le.trans (Nat.mul_div_le (D - 1) d)) (by omega)))) hα₀_mem
    have hm_pow : (m + 1) ^ d ≤ p := by
      calc (m + 1) ^ d = (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic m).card := by
            rw [Fintype.card_piFinset_const, Nat.card_Iic]
        _ ≤ (gradedLexPrefix d p).card := Finset.card_le_card hbox_sub
        _ = p := card_gradedLexPrefix hd p
    have hD_lt : D - 1 < d * (m + 1) := Nat.lt_mul_div_succ (D - 1) hd
    have hDp1 : D + 1 ≤ 2 * d * (m + 1) := by
      have h1 : D ≤ d * (m + 1) := by omega
      have _h2 : 1 ≤ d * (m + 1) := le_trans (by omega : 1 ≤ 2 * d) (hD_ge.trans h1)
      linarith
    calc S_i.card ^ d ≤ ((D + 1) ^ (d - 1)) ^ d := Nat.pow_le_pow_left hSi_le d
      _ ≤ ((2 * d * (m + 1)) ^ (d - 1)) ^ d :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hDp1 (d - 1)) d
      _ = (2 * d) ^ (d * (d - 1)) * ((m + 1) ^ d) ^ (d - 1) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (d - 1) d]
      _ ≤ (2 * d) ^ (d * (d - 1)) * p ^ (d - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pow (d - 1))

/-- **Real-form graded-lex coordinate-slice count bound**: for `0 < d` and `0 < p`,
the slice projection cardinality is at most `(2 * d) ^ (d - 1) * p ^ (1 - 1 / d)`. -/
theorem card_image_update_gradedLexPrefix_le {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (i : Fin d) :
    (((gradedLexPrefix d p).image (fun α ↦ Function.update α i 0)).card : ℝ) ≤
      (2 * (d : ℝ)) ^ (d - 1) * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hcast : ((((gradedLexPrefix d p).image (fun α ↦ Function.update α i 0)).card : ℝ)) ^ d ≤
      (2 * (d : ℝ)) ^ (d * (d - 1)) * (p : ℝ) ^ (d - 1) := by
    exact_mod_cast card_image_update_gradedLexPrefix_pow_le hd p i
  have hpow : ((p : ℝ) ^ (1 - 1 / (d : ℝ))) ^ d = (p : ℝ) ^ (d - 1) := by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (Nat.cast_nonneg p),
      show (1 - 1 / (d : ℝ)) * d = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hd), Nat.cast_one]
        field_simp [Nat.cast_ne_zero.mpr hd.ne'],
      Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ hd.ne' (by positivity)
    (hcast.trans_eq (by rw [mul_comm d (d - 1), pow_mul, ← hpow, ← mul_pow]))

end GradedLex

end Fin

/-! ### 3. Multivariate Product OP Kernels and Non-Factorization Witness -/

namespace Polynomial

section ProductKernel

variable {d : ℕ}

/-- Orthonormal product polynomial basis function on `Fin d → ℝ`:
`Φ_α(x) = ∏ i, P_i(α_i)(x_i) / √(h_i(α_i))`. -/
@[expose] noncomputable def orthoProdBasis (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (P i (α i)).eval (x i) / Real.sqrt (h i (α i))

/-- Definitional equation for `Polynomial.orthoProdBasis`. -/
theorem orthoProdBasis_def (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ) (α : Fin d → ℕ)
    (x : Fin d → ℝ) :
    orthoProdBasis P h α x = ∏ i : Fin d, (P i (α i)).eval (x i) / Real.sqrt (h i (α i)) := rfl

/-- Multivariate product orthogonal polynomial reproducing kernel associated with a finite
multi-index set `S : Finset (Fin d → ℕ)`: `K_S(x, y) = ∑ α ∈ S, Φ_α(x) Φ_α(y)`. -/
@[expose] noncomputable def prodOPKernel (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (S : Finset (Fin d → ℕ)) (x y : Fin d → ℝ) : ℝ :=
  ∑ α ∈ S, orthoProdBasis P h α x * orthoProdBasis P h α y

/-- Definitional equation for `Polynomial.prodOPKernel`. -/
theorem prodOPKernel_def (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (S : Finset (Fin d → ℕ)) (x y : Fin d → ℝ) :
    prodOPKernel P h S x y = ∑ α ∈ S, orthoProdBasis P h α x * orthoProdBasis P h α y := rfl

/-- Symmetry of `prodOPKernel` in `(x, y)`. -/
theorem prodOPKernel_comm (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (S : Finset (Fin d → ℕ)) (x y : Fin d → ℝ) :
    prodOPKernel P h S x y = prodOPKernel P h S y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- On a Cartesian box `∏ i, range (m i)`, when `0 ≤ h i k` for all `i, k`, `prodOPKernel`
factors as the product of the univariate Christoffel--Darboux kernels. -/
theorem prodOPKernel_box_eq_prod {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hh : ∀ i k, 0 ≤ h i k) (m : Fin d → ℕ) (x y : Fin d → ℝ) :
    prodOPKernel P h (Fintype.piFinset fun i ↦ Finset.range (m i)) x y =
      ∏ i : Fin d, christoffelDarbouxKernel (P i) (h i) (m i) (x i) (y i) := by
  simp only [christoffelDarbouxKernel_def, prodOPKernel_def, orthoProdBasis_def]
  rw [Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [div_mul_div_comm, Real.mul_self_sqrt (hh i (α i))]

/-- The `p`-th graded-lex multivariate orthogonal polynomial reproducing kernel
`prodOPKernel P h (Fin.gradedLexPrefix d p)`. -/
@[expose] noncomputable def gradedLexOPKernel (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (p : ℕ) (x y : Fin d → ℝ) : ℝ :=
  prodOPKernel P h (Fin.gradedLexPrefix d p) x y

/-- Definitional equation for `Polynomial.gradedLexOPKernel`. -/
theorem gradedLexOPKernel_def (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (p : ℕ) (x y : Fin d → ℝ) :
    gradedLexOPKernel P h p x y = prodOPKernel P h (Fin.gradedLexPrefix d p) x y := rfl

/-- Symmetry of `gradedLexOPKernel` in `(x, y)`. -/
theorem gradedLexOPKernel_comm (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (p : ℕ) (x y : Fin d → ℝ) :
    gradedLexOPKernel P h p x y = gradedLexOPKernel P h p y x :=
  prodOPKernel_comm P h (Fin.gradedLexPrefix d p) x y

end ProductKernel

section NonFactorizationWitness

private noncomputable def monicLegendre (n : ℕ) : ℝ[X] :=
  C ((algebraMap ℚ ℝ (legendre n).leadingCoeff)⁻¹) * (legendre n).map (algebraMap ℚ ℝ)

private noncomputable def monicLegendreNormSq (n : ℕ) : ℝ :=
  1 / ((2 * n + 1 : ℝ) * (algebraMap ℚ ℝ (legendre n).leadingCoeff) ^ 2)

private lemma leadingCoeff_legendre_real_pos (n : ℕ) :
    0 < algebraMap ℚ ℝ (legendre n).leadingCoeff :=
  Rat.cast_pos_of_pos (leadingCoeff_legendre_pos n)

private lemma eval_monicLegendre_div_sqrt (n : ℕ) (x : ℝ) :
    (monicLegendre n).eval x / Real.sqrt (monicLegendreNormSq n) = probLegendreFun (-1) 1 n x := by
  have hc := leadingCoeff_legendre_real_pos n
  have hsqrt : Real.sqrt (monicLegendreNormSq n) =
      (Real.sqrt (2 * (n : ℝ) + 1) * algebraMap ℚ ℝ (legendre n).leadingCoeff)⁻¹ := by
    rw [monicLegendreNormSq, one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hc.le]
  rw [monicLegendre, eval_mul, eval_C, eval_map, ← aeval_def, hsqrt, div_inv_eq_mul,
    probLegendreFun_def, show (2 * x - (-1 + 1)) / (1 - -1 : ℝ) = x by ring]
  field_simp [hc.ne']

private lemma isMonicOrthogonalOn_monicLegendre :
    IsMonicOrthogonalOn (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ))
      monicLegendre monicLegendreNormSq := by
  have hc_pos := leadingCoeff_legendre_real_pos
  refine
    { monic := fun n ↦ by
        rw [monicLegendre, Monic, leadingCoeff_C_mul_of_isUnit
            (IsUnit.mk0 _ (inv_ne_zero (hc_pos n).ne')),
          leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℚ ℝ)),
          inv_mul_cancel₀ (hc_pos n).ne']
      natDegree := fun n ↦ by
        rw [monicLegendre, natDegree_C_mul (inv_ne_zero (hc_pos n).ne'), natDegree_map_legendre]
      integrable := fun m n ↦ (((monicLegendre m).continuous.mul
        (monicLegendre n).continuous).mul continuous_const).continuousOn.integrableOn_Icc
      integrable_mul_x := fun m n ↦ (((continuous_id.mul (monicLegendre m).continuous).mul
        (monicLegendre n).continuous).mul continuous_const).continuousOn.integrableOn_Icc
      normSq_pos := fun n ↦ by have hcn := hc_pos n; rw [monicLegendreNormSq]; positivity
      ortho := fun m n ↦ ?_ }
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    show (fun x : ℝ ↦ (monicLegendre m).eval x * (monicLegendre n).eval x * (1 / 2)) = fun x ↦
        (((algebraMap ℚ ℝ (legendre m).leadingCoeff)⁻¹ *
            (algebraMap ℚ ℝ (legendre n).leadingCoeff)⁻¹ / 2) *
          (aeval x (legendre m) * aeval x (legendre n))) by
      ext x; simp only [monicLegendre, eval_mul, eval_C, eval_map, ← aeval_def]; ring,
    intervalIntegral.integral_const_mul, integral_aeval_legendre_mul]
  split_ifs with hmn
  · subst hmn; have hc0 := (hc_pos m).ne'; rw [monicLegendreNormSq]; field_simp [hc0]
  · simp

private lemma gradedLexRank_two_zero_two_le : Fin.gradedLexRank 2 ![0, 2] ≤ 3 := by
  classical
  rw [Fin.gradedLexRank_eq_card_filter_of_le (N := 2) (by
    simp [PaperLib.Fin.multiDegree_def, Fin.sum_univ_two])]
  have hsub : (@Finset.filter _ (fun β ↦ PaperLib.Fin.gradedLexLt β ![0, 2]) (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Iic 2)) ⊆
      ({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → ℕ)) := by
    intro β hβ
    have hsum_lt : β 0 + β 1 < 2 := by
      rcases (PaperLib.Fin.gradedLexLt_def β ![0, 2]).mp (Finset.mem_filter.mp hβ).2 with
        hdeg_lt | ⟨hdeg_eq, i, hi_eq, hi_lt⟩
      · simpa [PaperLib.Fin.multiDegree_def, Fin.sum_univ_two] using hdeg_lt
      · fin_cases i
        · simp at hi_lt
        · have h0 : β 0 = 0 := by simpa using hi_eq 0 (by decide)
          have h1 : β 1 < 2 := by simpa using hi_lt
          simp [PaperLib.Fin.multiDegree_def, Fin.sum_univ_two, h0] at hdeg_eq; omega
    rw [show β = ![β 0, β 1] by ext k; fin_cases k <;> rfl]
    rcases (by omega : β 0 = 0 ∨ β 0 = 1) with h0 | h0 <;>
      rcases (by omega : β 1 = 0 ∨ β 1 = 1) with h1 | h1 <;> simp [h0, h1] at hsum_lt ⊢
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Non-factorization witness (`d = 2, m = 2, p = 4`)**: on `[-1, 1]²` for Legendre
polynomials, `![0, 2] ∈ Fin.gradedLexPrefix 2 4`, `![1, 1] ∉ Fin.gradedLexPrefix 2 4`, and at
`x = y = ![0, 1]`, the graded-lex kernel evaluates to `9` whereas the product of `m = 2`
coordinatewise Christoffel--Darboux kernels evaluates to `4`. -/
theorem exists_gradedLexOPKernel_two_four_ne_tensor_prod :
    ∃ (P : Fin 2 → ℕ → ℝ[X]) (h : Fin 2 → ℕ → ℝ),
      (∀ i, IsMonicOrthogonalOn (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)) (P i) (h i)) ∧
      (∀ α x, orthoProdBasis P h α x =
        tensorProbLegendreFun (fun _ ↦ -1) (fun _ ↦ 1) α x) ∧
      (![0, 2] ∈ Fin.gradedLexPrefix 2 4) ∧ (![1, 1] ∉ Fin.gradedLexPrefix 2 4) ∧
      (gradedLexOPKernel P h 4 ![0, 1] ![0, 1] = 9) ∧
      (∏ i : Fin 2, christoffelDarbouxKernel (P i) (h i) 2 (![0, 1] i) (![0, 1] i) = 4) ∧
      (gradedLexOPKernel P h 4 ![0, 1] ![0, 1] ≠
        ∏ i : Fin 2, christoffelDarbouxKernel (P i) (h i) 2 (![0, 1] i) (![0, 1] i)) := by
  let P : Fin 2 → ℕ → ℝ[X] := fun _ ↦ monicLegendre
  let h : Fin 2 → ℕ → ℝ := fun _ ↦ monicLegendreNormSq
  have h02_mem : ![0, 2] ∈ Fin.gradedLexPrefix 2 4 :=
    Fin.mem_gradedLexPrefix_iff.mpr (Nat.lt_succ_of_le gradedLexRank_two_zero_two_le)
  have hS : Fin.gradedLexPrefix 2 4 = {![0, 0], ![0, 1], ![1, 0], ![0, 2]} := by
    refine (Finset.eq_of_subset_of_card_le (fun α hα ↦ ?_) ?_).symm
    · rcases by simpa using hα with rfl | rfl | rfl | rfl <;> first
      | exact h02_mem
      | exact Fin.mem_gradedLexPrefix_of_gradedLexLt ((PaperLib.Fin.gradedLexLt_def _ _).mpr
          (Or.inl (by simp [PaperLib.Fin.multiDegree_def, Fin.sum_univ_two]))) h02_mem
    · rw [Fin.card_gradedLexPrefix (by omega)]; decide
  have hbasis : ∀ α : Fin 2 → ℕ, orthoProdBasis P h α ![0, 1] =
      probLegendreFun (-1) 1 (α 0) 0 * probLegendreFun (-1) 1 (α 1) 1 := fun α ↦ by
    simp [orthoProdBasis_def, P, h, Fin.prod_univ_two, eval_monicLegendre_div_sqrt]
  have h00 := probLegendreFun_zero (-1) 1 0; have h01 := probLegendreFun_zero (-1) 1 1
  have h10 : probLegendreFun (-1) 1 1 0 = 0 := by rw [probLegendreFun_one]; norm_num
  have h11 : probLegendreFun (-1) 1 1 1 = Real.sqrt 3 := by rw [probLegendreFun_one]; norm_num
  have h21 : probLegendreFun (-1) 1 2 1 = Real.sqrt 5 := by rw [probLegendreFun_two]; norm_num
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hglex : gradedLexOPKernel P h 4 ![0, 1] ![0, 1] = 9 := by
    rw [gradedLexOPKernel_def, prodOPKernel_def, hS, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hbasis, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11, h21]
    linarith [hsq3, hsq5]
  have hbox_val :
      ∏ i : Fin 2, christoffelDarbouxKernel (P i) (h i) 2 (![0, 1] i) (![0, 1] i) = 4 := by
    rw [← prodOPKernel_box_eq_prod
      (fun _ k ↦ (isMonicOrthogonalOn_monicLegendre.normSq_pos k).le)
      (fun _ : Fin 2 ↦ 2) ![0, 1] ![0, 1] (P := P) (h := h)]
    have hbox_set : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 2) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      ext α; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hα ↦ ?_, by rintro (rfl | rfl | rfl | rfl) k <;> fin_cases k <;> decide⟩
      rw [show α = ![α 0, α 1] by ext k; fin_cases k <;> rfl]
      rcases (by have := hα 0; omega : α 0 = 0 ∨ α 0 = 1) with h0 | h0 <;>
        rcases (by have := hα 1; omega : α 1 = 0 ∨ α 1 = 1) with h1 | h1 <;> simp [h0, h1]
    rw [prodOPKernel_def, hbox_set, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hbasis, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11]
    linarith [hsq3]
  refine ⟨P, h, fun _ ↦ isMonicOrthogonalOn_monicLegendre,
    fun α x ↦ by simp [orthoProdBasis_def, tensorProbLegendreFun_def, P, h,
      eval_monicLegendre_div_sqrt],
    h02_mem, by rw [hS]; decide, hglex, hbox_val, by rw [hglex, hbox_val]; norm_num⟩

end NonFactorizationWitness

/-! ### 4. Exact Slice Collapse and General-`d` Graded-Lex Repulsion Bounds -/

section RepulsionGeneralD

variable {d : ℕ}

private lemma integrable_pi_eval_mul {s : Fin d → Set ℝ} {w : Fin d → ℝ → ℝ}
    {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hO : ∀ j, IsMonicOrthogonalOn (s j) (w j) (P j) (h j)) (Q₁ Q₂ : Fin d → ℝ[X]) :
    Integrable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, ((Q₁ j).eval (x j) * (Q₂ j).eval (x j) *
      w j (x j))) (Measure.pi fun j : Fin d ↦ (volume : Measure ℝ).restrict (s j)) :=
  Integrable.fintype_prod fun j ↦ (hO j).integrableOn_eval_mul_eval_mul_weight (Q₁ j) (Q₂ j)

private lemma pi_eval_coord_mul (P : Fin d → ℕ → ℝ[X]) (w : Fin d → ℝ → ℝ)
    (i : Fin d) (k : ℕ) (α β : Fin d → ℕ) (x : Fin d → ℝ) :
    (∏ j : Fin d, (((if j = i then X ^ k * P j (α j) else P j (α j)).eval (x j) *
        (P j (β j)).eval (x j) * w j (x j)))) =
      x i ^ k * ∏ j : Fin d, ((P j (α j)).eval (x j) * (P j (β j)).eval (x j) * w j (x j)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, eval_mul, eval_pow, eval_X]
  have he : ∏ j ∈ Finset.univ.erase i,
      ((if j = i then X ^ k * P j (α j) else P j (α j)).eval (x j) *
        (P j (β j)).eval (x j) * w j (x j)) =
      ∏ j ∈ Finset.univ.erase i, ((P j (α j)).eval (x j) * (P j (β j)).eval (x j) * w j (x j)) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [he]; ring

/-- The coordinatewise repulsion integrand `(x_i - y_i)^2 K_S(x, y)^2 w(x) w(y)` is
integrable on `(Set.univ.pi s) ×ˢ (Set.univ.pi s)`. -/
theorem integrableOn_coord_sub_sq_mul_prodOPKernel_sq
    {s : Fin d → Set ℝ} {w : Fin d → ℝ → ℝ} {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hO : ∀ j, IsMonicOrthogonalOn (s j) (w j) (P j) (h j))
    (S : Finset (Fin d → ℕ)) (i : Fin d) :
    IntegrableOn (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (q.1 i - q.2 i) ^ 2 * (prodOPKernel P h S q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j))))
      ((Set.univ.pi s) ×ˢ (Set.univ.pi s)) := by
  classical
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let c : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun α β ↦
    (∏ j : Fin d, (Real.sqrt (h j (α j)))⁻¹) * (∏ j : Fin d, (Real.sqrt (h j (β j)))⁻¹)
  let M : ℕ → (Fin d → ℕ) → Fin d → ℝ[X] := fun k α j ↦
    if j = i then X ^ k * P j (α j) else P j (α j)
  let G : ℕ → (Fin d → ℕ) → (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun k α β x ↦
    ∏ j : Fin d, ((M k α j).eval (x j) * (P j (β j)).eval (x j) * w j (x j))
  have hG0 : ∀ α β (x : Fin d → ℝ), G 0 α β x =
      ∏ j : Fin d, ((P j (α j)).eval (x j) * (P j (β j)).eval (x j) * w j (x j)) :=
    fun α β x ↦ by simp [G, M]
  have hΦ : ∀ α β (x : Fin d → ℝ), orthoProdBasis P h α x * orthoProdBasis P h β x *
      (∏ j : Fin d, w j (x j)) = c α β * G 0 α β x := fun α β x ↦ by
    rw [hG0]; simp only [orthoProdBasis_def, c, div_eq_mul_inv, Finset.prod_mul_distrib]; ring
  have hexp : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (q.1 i - q.2 i) ^ 2 *
        (prodOPKernel P h S q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j)))) =
      fun q ↦ ∑ α ∈ S, ∑ β ∈ S, (c α β) ^ 2 * ((G 2 α β q.1 * G 0 α β q.2 +
        (-2) * (G 1 α β q.1 * G 1 α β q.2)) + G 0 α β q.1 * G 2 α β q.2) := by
    ext q; simp only [prodOPKernel_def, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hG : ∀ k x, G k α β x = x i ^ k * G 0 α β x := fun k x ↦ by
      rw [hG0]; dsimp only [G, M]; exact pi_eval_coord_mul P w i k α β x
    rw [hG 2 q.1, hG 1 q.1, hG 1 q.2, hG 2 q.2, pow_one]
    have hmul : (orthoProdBasis P h α q.1 * orthoProdBasis P h α q.2 *
        (orthoProdBasis P h β q.1 * orthoProdBasis P h β q.2)) *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j))) =
        (c α β * G 0 α β q.1) * (c α β * G 0 α β q.2) := by
      rw [← hΦ α β q.1, ← hΦ α β q.2]; ring
    linear_combination (q.1 i - q.2 i) ^ 2 * hmul
  rw [hexp]
  refine integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ ?_
  have hg : ∀ k, Integrable (G k α β)
      (Measure.pi fun j : Fin d ↦ (volume : Measure ℝ).restrict (s j)) := fun k ↦
    integrable_pi_eval_mul hO (M k α) (fun j ↦ P j (β j))
  exact (((hg 2).mul_prod (hg 0)).add (((hg 1).mul_prod (hg 1)).const_mul (-2))).add
    ((hg 0).mul_prod (hg 2)) |>.const_mul ((c α β) ^ 2)

private lemma filter_update_eq_image_range (S : Finset (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ γ : Fin d → ℕ, (∀ j, γ j ≤ α j) → γ ∈ S) (i : Fin d) (β : Fin d → ℕ) :
    S.filter (fun α ↦ Function.update α i 0 = β) =
      (Finset.range (S.filter fun α ↦ Function.update α i 0 = β).card).image
        (fun k ↦ Function.update β i k) := by
  classical
  let F := S.filter (fun α ↦ Function.update α i 0 = β)
  have hinj : Set.InjOn (fun α : Fin d → ℕ ↦ α i) (F : Set (Fin d → ℕ)) := by
    intro α₁ hα₁ α₂ hα₂ heq
    have h1 := (Finset.mem_filter.mp hα₁).2; have h2 := (Finset.mem_filter.mp hα₂).2
    ext j; exact if hj : j = i then by subst hj; exact heq else by
      simpa [hj] using (congr_fun h1 j).trans (congr_fun h2 j).symm
  have hA_eq : F.image (fun α ↦ α i) = Finset.range F.card := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ Finset.mem_range.mpr ?_)
      (by rw [Finset.card_range, Finset.card_image_of_injOn hinj])
    rcases Finset.mem_image.mp hm with ⟨α, hαF, rfl⟩
    rcases Finset.mem_filter.mp hαF with ⟨hαS, hαβ⟩
    have hsub : (Finset.Iic (α i)).image (fun k ↦ Function.update α i k) ⊆ F := by
      intro γ hγ; rcases Finset.mem_image.mp hγ with ⟨k, hk, rfl⟩
      refine Finset.mem_filter.mpr ⟨hS α hαS _ fun j ↦
        if hj : j = i then by subst hj; simpa using Finset.mem_Iic.mp hk else by simp [hj],
        by ext j; by_cases hj : j = i <;> simp [hj, ← hαβ]⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ e ↦ by simpa using congr_fun e i),
      Nat.card_Iic] at hle; omega
  ext α; simp only [Finset.mem_image, Finset.mem_range]; constructor
  · intro hαF; have hαβ := (Finset.mem_filter.mp hαF).2
    exact ⟨α i, Finset.mem_range.mp (hA_eq ▸ Finset.mem_image.mpr ⟨α, hαF, rfl⟩),
      by ext j; by_cases hj : j = i <;> simp [hj, ← hαβ]⟩
  · rintro ⟨k, hk, rfl⟩
    rcases Finset.mem_image.mp (hA_eq ▸ Finset.mem_range.mpr hk) with ⟨α, hαF, rfl⟩
    have hαβ := (Finset.mem_filter.mp hαF).2
    rwa [show Function.update β i (α i) = α by ext j; by_cases hj : j = i <;> simp [hj, ← hαβ]]

private noncomputable def sliceFun (P : Fin d → ℕ → ℝ[X]) (h : Fin d → ℕ → ℝ)
    (w : Fin d → ℝ → ℝ) (i : Fin d) (a b : ℕ) (β γ : Fin d → ℕ) (j : Fin d) : ℝ → ℝ :=
  if j = i then fun t ↦ (P j a).eval t * (P j b).eval t * w j t
  else fun t ↦ ((P j (β j)).eval t * (P j (γ j)).eval t * w j t) /
    (Real.sqrt (h j (β j)) * Real.sqrt (h j (γ j)))

private lemma sliceMode_eq_prod {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    {w : Fin d → ℝ → ℝ} (i : Fin d) (a b : ℕ) (β γ : Fin d → ℕ) (x : Fin d → ℝ) :
    ((P i a).eval (x i) * ∏ j ∈ Finset.univ.erase i,
        (P j (β j)).eval (x j) / Real.sqrt (h j (β j))) *
      ((P i b).eval (x i) * ∏ j ∈ Finset.univ.erase i,
        (P j (γ j)).eval (x j) / Real.sqrt (h j (γ j))) * ∏ j : Fin d, w j (x j) =
      ∏ j : Fin d, sliceFun P h w i a b β γ j (x j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have he : ∏ j ∈ Finset.univ.erase i, sliceFun P h w i a b β γ j (x j) =
      ∏ j ∈ Finset.univ.erase i, (((P j (β j)).eval (x j) / Real.sqrt (h j (β j))) *
        ((P j (γ j)).eval (x j) / Real.sqrt (h j (γ j))) * w j (x j)) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [sliceFun, Finset.ne_of_mem_erase hj]; ring
  rw [he, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; simp only [sliceFun, ↓reduceIte]; ring

private lemma integrable_sliceFun {s : Fin d → Set ℝ} {w : Fin d → ℝ → ℝ}
    {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hO : ∀ j, IsMonicOrthogonalOn (s j) (w j) (P j) (h j))
    (i : Fin d) (a b : ℕ) (β γ : Fin d → ℕ) :
    Integrable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, sliceFun P h w i a b β γ j (x j))
      (Measure.pi fun j : Fin d ↦ (volume : Measure ℝ).restrict (s j)) := by
  refine Integrable.fintype_prod fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [sliceFun, ↓reduceIte]; exact (hO j).integrable a b
  · simp only [sliceFun, hj, ↓reduceIte]; exact ((hO j).integrable (β j) (γ j)).div_const _

private lemma integral_sliceFun {s : Fin d → Set ℝ} {w : Fin d → ℝ → ℝ}
    {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hO : ∀ j, IsMonicOrthogonalOn (s j) (w j) (P j) (h j))
    (i : Fin d) (a b : ℕ) {β γ : Fin d → ℕ} (hβi : β i = 0) (hγi : γ i = 0) :
    ∫ x : Fin d → ℝ, (∏ j : Fin d, sliceFun P h w i a b β γ j (x j))
        ∂(Measure.pi fun j : Fin d ↦ (volume : Measure ℝ).restrict (s j)) =
      if β = γ ∧ a = b then h i a else 0 := by
  rw [integral_fintype_prod_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hcongr : ∏ j ∈ Finset.univ.erase i, ∫ t in s j, sliceFun P h w i a b β γ j t =
      ∏ j ∈ Finset.univ.erase i, ∫ t in s j, ((P j (β j)).eval t * (P j (γ j)).eval t *
        w j t) / (Real.sqrt (h j (β j)) * Real.sqrt (h j (γ j))) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [sliceFun, Finset.ne_of_mem_erase hj]
  have hi_eq : ∫ t in s i, sliceFun P h w i a b β γ i t = if a = b then h i a else 0 := by
    simp only [sliceFun, ↓reduceIte]; rw [(hO i).ortho a b]
    split_ifs with hab <;> [subst hab; skip] <;> rfl
  have herase_eq : ∏ j ∈ Finset.univ.erase i,
      ∫ t in s j, ((P j (β j)).eval t * (P j (γ j)).eval t * w j t) /
        (Real.sqrt (h j (β j)) * Real.sqrt (h j (γ j))) = if β = γ then (1 : ℝ) else 0 := by
    have hterm : ∀ j ∈ Finset.univ.erase i, ∫ t in s j, ((P j (β j)).eval t * (P j (γ j)).eval t *
        w j t) / (Real.sqrt (h j (β j)) * Real.sqrt (h j (γ j))) =
        if β j = γ j then 1 else 0 := fun j _ ↦ by
      rw [integral_div, (hO j).ortho (β j) (γ j)]
      split_ifs with hbg
      · rw [hbg, Real.mul_self_sqrt ((hO j).normSq_pos (γ j)).le,
          div_self ((hO j).normSq_ne_zero (γ j))]
      · simp
    rw [Finset.prod_congr rfl hterm]; split_ifs with hβγ
    · subst hβγ; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hβγ
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun e ↦ hj (by rw [e, hβi, hγi]),
        Finset.mem_univ j⟩) (by simp [hj])
  rw [hcongr, hi_eq, herase_eq]
  by_cases hβγ : β = γ <;> by_cases hab : a = b <;> simp [hβγ, hab]

/-- **Exact slice collapse identity**: for any coordinatewise downward-closed index set `S`,
the coordinate-`i` repulsion integral of `prodOPKernel P h S` decomposes as the sum of
univariate repulsion integrals `2 * β^{(i)}_{n_β}` over all projected coordinate slices `β`. -/
theorem integral_coord_sub_sq_mul_prodOPKernel_sq
    {s : Fin d → Set ℝ} {w : Fin d → ℝ → ℝ} {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hO : ∀ j, IsMonicOrthogonalOn (s j) (w j) (P j) (h j)) {S : Finset (Fin d → ℕ)}
    (hS : ∀ α ∈ S, ∀ γ : Fin d → ℕ, (∀ j, γ j ≤ α j) → γ ∈ S) (i : Fin d) :
    ∫ q in (Set.univ.pi s) ×ˢ (Set.univ.pi s),
      (q.1 i - q.2 i) ^ 2 * (prodOPKernel P h S q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j))) =
      ∑ β ∈ S.image (fun α ↦ Function.update α i 0),
        2 * monicRecBeta (h i) ((S.filter fun α ↦ Function.update α i 0 = β).card) := by
  classical
  let μ := Measure.pi fun j : Fin d ↦ (volume : Measure ℝ).restrict (s j)
  let T := S.image (fun α ↦ Function.update α i 0)
  let n : (Fin d → ℕ) → ℕ := fun β ↦ (S.filter fun α ↦ Function.update α i 0 = β).card
  let φ : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun β x ↦
    ∏ j ∈ Finset.univ.erase i, (P j (β j)).eval (x j) / Real.sqrt (h j (β j))
  let U : (Fin d → ℕ) → ℕ → (Fin d → ℝ) → ℝ := fun β a x ↦ (P i a).eval (x i) * φ β x
  have hslice_sum : ∀ β ∈ T, ∀ x y : Fin d → ℝ,
      (∑ α ∈ S.filter (fun α ↦ Function.update α i 0 = β),
        orthoProdBasis P h α x * orthoProdBasis P h α y) =
      (φ β x * φ β y) * christoffelDarbouxKernel (P i) (h i) (n β) (x i) (y i) := by
    intro β _ x y
    rw [filter_update_eq_image_range S hS i β,
      Finset.sum_image (fun _ _ _ _ heq ↦ by simpa using congr_fun heq i)]
    simp only [christoffelDarbouxKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsp : ∀ z, orthoProdBasis P h (Function.update β i k) z =
        ((P i k).eval (z i) / Real.sqrt (h i k)) * φ β z := fun z ↦ by
      rw [orthoProdBasis_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hsq : Real.sqrt (h i k) * Real.sqrt (h i k) = h i k :=
      Real.mul_self_sqrt ((hO i).normSq_pos k).le
    rw [hsp x, hsp y]
    calc ((P i k).eval (x i) / Real.sqrt (h i k) * φ β x) *
          ((P i k).eval (y i) / Real.sqrt (h i k) * φ β y)
        = (φ β x * φ β y) * ((P i k).eval (x i) * (P i k).eval (y i) /
            (Real.sqrt (h i k) * Real.sqrt (h i k))) := by ring
      _ = (φ β x * φ β y) * ((P i k).eval (x i) * (P i k).eval (y i) / h i k) := by rw [hsq]
  let Rβ : (Fin d → ℕ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun β x y ↦ if n β = 0 then 0
    else (h i (n β - 1))⁻¹ * (U β (n β) x * U β (n β - 1) y - U β (n β - 1) x * U β (n β) y)
  have hker_eq : ∀ x y : Fin d → ℝ, (x i - y i) * prodOPKernel P h S x y = ∑ β ∈ T, Rβ β x y :=
    fun x y ↦ by
      rw [prodOPKernel_def, ← Finset.sum_fiberwise_of_maps_to (g := fun α ↦ Function.update α i 0)
        (t := T) (fun α hα ↦ Finset.mem_image_of_mem _ hα), Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [hslice_sum β hβ x y, mul_left_comm, (hO i).christoffelDarboux_general (n β) (x i) (y i)]
      dsimp only [Rβ]; split_ifs <;> [simp; (simp only [U]; ring)]
  have hsq_eq : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (q.1 i - q.2 i) ^ 2 * (prodOPKernel P h S q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j)))) =
      fun q ↦ ∑ β ∈ T, ∑ γ ∈ T, Rβ β q.1 q.2 * Rβ γ q.1 q.2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j))) := by
    ext q
    rw [show (q.1 i - q.2 i) ^ 2 * (prodOPKernel P h S q.1 q.2) ^ 2 =
        ((q.1 i - q.2 i) * prodOPKernel P h S q.1 q.2) ^ 2 by ring,
      hker_eq q.1 q.2, sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_mul _ _ _
  have hpair : ∀ β ∈ T, ∀ γ ∈ T, Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Rβ β q.1 q.2 * Rβ γ q.1 q.2 * ((∏ j, w j (q.1 j)) * (∏ j, w j (q.2 j)))) (μ.prod μ) ∧
      ∫ q : (Fin d → ℝ) × (Fin d → ℝ), Rβ β q.1 q.2 * Rβ γ q.1 q.2 *
        ((∏ j, w j (q.1 j)) * (∏ j, w j (q.2 j))) ∂(μ.prod μ) =
        if β = γ then 2 * monicRecBeta (h i) (n β) else 0 := by
    intro β hβ γ hγ
    have hβi : β i = 0 := by rcases Finset.mem_image.mp hβ with ⟨α, _, rfl⟩; simp
    have hγi : γ i = 0 := by rcases Finset.mem_image.mp hγ with ⟨α, _, rfl⟩; simp
    have hβ_ne : n β ≠ 0 := by
      rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
      rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩; exact ⟨α, Finset.mem_filter.mpr ⟨hα, rfl⟩⟩
    have hγ_ne : n γ ≠ 0 := by
      rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
      rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩; exact ⟨α, Finset.mem_filter.mpr ⟨hα, rfl⟩⟩
    let c₀ := (h i (n β - 1))⁻¹ * (h i (n γ - 1))⁻¹
    let f : ℕ → ℕ → (Fin d → ℝ) → ℝ := fun a b x ↦ ∏ j : Fin d, sliceFun P h w i a b β γ j (x j)
    have hf_int : ∀ a b, Integrable (f a b) μ := fun a b ↦ integrable_sliceFun hO i a b β γ
    have hf_val : ∀ a b, ∫ x, f a b x ∂μ = if β = γ ∧ a = b then h i a else 0 :=
      fun a b ↦ integral_sliceFun hO i a b hβi hγi
    have i1 := ((hf_int (n β) (n γ)).mul_prod (hf_int (n β - 1) (n γ - 1))).const_mul c₀
    have i2 := ((hf_int (n β) (n γ - 1)).mul_prod (hf_int (n β - 1) (n γ))).const_mul (-c₀)
    have i3 := ((hf_int (n β - 1) (n γ)).mul_prod (hf_int (n β) (n γ - 1))).const_mul (-c₀)
    have i4 := ((hf_int (n β - 1) (n γ - 1)).mul_prod (hf_int (n β) (n γ))).const_mul c₀
    have hrew : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        Rβ β q.1 q.2 * Rβ γ q.1 q.2 * ((∏ j, w j (q.1 j)) * (∏ j, w j (q.2 j)))) =
        fun q ↦ (c₀ * (f (n β) (n γ) q.1 * f (n β - 1) (n γ - 1) q.2) +
            (-c₀) * (f (n β) (n γ - 1) q.1 * f (n β - 1) (n γ) q.2)) +
          ((-c₀) * (f (n β - 1) (n γ) q.1 * f (n β) (n γ - 1) q.2) +
            c₀ * (f (n β - 1) (n γ - 1) q.1 * f (n β) (n γ) q.2)) := by
      ext q; simp only [f, ← sliceMode_eq_prod, c₀, Rβ, hβ_ne, hγ_ne, ↓reduceIte, U]; ring
    refine ⟨hrew ▸ (i1.add i2).add (i3.add i4), ?_⟩
    rw [hrew, integral_add4 i1 i2 i3 i4, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_prod_mul (f (n β) (n γ)) (f (n β - 1) (n γ - 1)),
      integral_prod_mul (f (n β) (n γ - 1)) (f (n β - 1) (n γ)),
      integral_prod_mul (f (n β - 1) (n γ)) (f (n β) (n γ - 1)),
      integral_prod_mul (f (n β - 1) (n γ - 1)) (f (n β) (n γ)),
      hf_val, hf_val, hf_val, hf_val]
    by_cases hβγ : β = γ
    · subst hβγ
      have hne1 : n β ≠ n β - 1 := by omega
      have hne2 : n β - 1 ≠ n β := hne1.symm
      have hm0 := (hO i).normSq_ne_zero (n β - 1)
      simp only [hne1, hne2, and_self, and_false, ↓reduceIte, monicRecBeta_def, hβ_ne, c₀]
      field_simp [hm0]; ring
    · simp [hβγ]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi]
  change ∫ q : (Fin d → ℝ) × (Fin d → ℝ), _ ∂(μ.prod μ) = _
  rw [hsq_eq, integral_finsetSum _ fun β hβ ↦
    integrable_finsetSum _ fun γ hγ ↦ (hpair β hβ γ hγ).1]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [integral_finsetSum _ fun γ hγ ↦ (hpair β hβ γ hγ).1, Finset.sum_eq_single β]
  · simpa using (hpair β hβ β hβ).2
  · exact fun γ hγ hγβ ↦ by simpa [Ne.symm hγβ] using (hpair β hβ γ hγ).2
  · exact fun hnβ ↦ absurd hβ hnβ

/-- **General-`d` graded-lex Christoffel--Darboux repulsion bound**: for `0 < d`, `0 < p`,
monic orthogonal systems on measurable sets `s j ⊆ [-R, R]` with `w j ≥ 0` on `s j`,
the total repulsion integral against `gradedLexOPKernel P h p` is at most
`2 * d * R^2 * (2 * d)^(d - 1) * p^(1 - 1 / d)`. -/
theorem integral_sq_norm_sub_mul_gradedLexOPKernel_sq_le {d p : ℕ}
    (hd : 0 < d) (hp : 0 < p) {s : Fin d → Set ℝ} {w : Fin d → ℝ → ℝ}
    {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hO : ∀ j, IsMonicOrthogonalOn (s j) (w j) (P j) (h j))
    (hs : ∀ j, MeasurableSet (s j)) {R : ℝ} (hsub : ∀ j, s j ⊆ Set.Icc (-R) R)
    (hw : ∀ j, ∀ x ∈ s j, 0 ≤ w j x) :
    ∫ q in (Set.univ.pi s) ×ˢ (Set.univ.pi s),
      (∑ i : Fin d, (q.1 i - q.2 i) ^ 2) * (gradedLexOPKernel P h p q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j))) ≤
      2 * (d : ℝ) * R ^ 2 * (2 * (d : ℝ)) ^ (d - 1) * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hfun : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (∑ i : Fin d, (q.1 i - q.2 i) ^ 2) *
        (gradedLexOPKernel P h p q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j)))) =
      fun q ↦ ∑ i : Fin d, (q.1 i - q.2 i) ^ 2 *
        (prodOPKernel P h (Fin.gradedLexPrefix d p) q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j))) := by
    ext q; simp only [gradedLexOPKernel_def, Finset.sum_mul]
  rw [hfun, integral_finsetSum _ fun i _ ↦
    integrableOn_coord_sub_sq_mul_prodOPKernel_sq hO (Fin.gradedLexPrefix d p) i]
  have hcoord : ∀ i : Fin d,
      ∫ q in (Set.univ.pi s) ×ˢ (Set.univ.pi s),
        (q.1 i - q.2 i) ^ 2 * (prodOPKernel P h (Fin.gradedLexPrefix d p) q.1 q.2) ^ 2 *
          ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j))) ≤
        2 * R ^ 2 * ((2 * (d : ℝ)) ^ (d - 1) * (p : ℝ) ^ (1 - 1 / (d : ℝ))) := fun i ↦ by
    rw [integral_coord_sub_sq_mul_prodOPKernel_sq hO
      (fun _ hα _ hle ↦ Fin.mem_gradedLexPrefix_of_le hle hα) i]
    have hterm : ∀ β ∈ (Fin.gradedLexPrefix d p).image (fun α ↦ Function.update α i 0),
        2 * monicRecBeta (h i) (((Fin.gradedLexPrefix d p).filter fun α ↦
          Function.update α i 0 = β).card) ≤ 2 * R ^ 2 := fun β _ ↦ by
      cases ((Fin.gradedLexPrefix d p).filter fun α ↦ Function.update α i 0 = β).card with
      | zero => rw [monicRecBeta_zero, mul_zero]; positivity
      | succ m => exact mul_le_mul_of_nonneg_left ((hO i).monicRecBeta_le_sq_of_subset_Icc (hs i)
          (hsub i) (hw i) (Nat.succ_pos m)) (by norm_num)
    calc ∑ β ∈ (Fin.gradedLexPrefix d p).image (fun α ↦ Function.update α i 0),
          2 * monicRecBeta (h i)
            (((Fin.gradedLexPrefix d p).filter fun α ↦ Function.update α i 0 = β).card)
          ≤ ∑ _β ∈ (Fin.gradedLexPrefix d p).image (fun α ↦ Function.update α i 0),
              (2 * R ^ 2) := Finset.sum_le_sum hterm
      _ = (((Fin.gradedLexPrefix d p).image (fun α ↦ Function.update α i 0)).card : ℝ) *
            (2 * R ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (d : ℝ)) ^ (d - 1) * (p : ℝ) ^ (1 - 1 / (d : ℝ))) * (2 * R ^ 2) :=
        mul_le_mul_of_nonneg_right (Fin.card_image_update_gradedLexPrefix_le hd hp i)
          (by positivity)
      _ = 2 * R ^ 2 * ((2 * (d : ℝ)) ^ (d - 1) * (p : ℝ) ^ (1 - 1 / (d : ℝ))) := by ring
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- **Normalized general-`d` graded-lex Christoffel--Darboux repulsion bound**: dividing
`integral_sq_norm_sub_mul_gradedLexOPKernel_sq_le` by `p^2` yields the decay rate
`2 * d * R^2 * (2 * d)^(d - 1) * p^(-(1 + 1 / d))`. -/
theorem integral_sq_norm_sub_mul_gradedLexOPKernel_sq_div {d p : ℕ}
    (hd : 0 < d) (hp : 0 < p) {s : Fin d → Set ℝ} {w : Fin d → ℝ → ℝ}
    {P : Fin d → ℕ → ℝ[X]} {h : Fin d → ℕ → ℝ}
    (hO : ∀ j, IsMonicOrthogonalOn (s j) (w j) (P j) (h j))
    (hs : ∀ j, MeasurableSet (s j)) {R : ℝ} (hsub : ∀ j, s j ⊆ Set.Icc (-R) R)
    (hw : ∀ j, ∀ x ∈ s j, 0 ≤ w j x) :
    (∫ q in (Set.univ.pi s) ×ˢ (Set.univ.pi s),
      (∑ i : Fin d, (q.1 i - q.2 i) ^ 2) * (gradedLexOPKernel P h p q.1 q.2) ^ 2 *
        ((∏ j : Fin d, w j (q.1 j)) * (∏ j : Fin d, w j (q.2 j)))) / (p : ℝ) ^ 2 ≤
      2 * (d : ℝ) * R ^ 2 * (2 * (d : ℝ)) ^ (d - 1) * (p : ℝ) ^ (-(1 + 1 / (d : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hle := integral_sq_norm_sub_mul_gradedLexOPKernel_sq_le hd hp hO hs hsub hw
  refine (div_le_div_of_nonneg_right hle (by positivity)).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_two (p : ℝ), ← Real.rpow_sub hp_pos]
  congr 2; ring

end RepulsionGeneralD

end Polynomial
