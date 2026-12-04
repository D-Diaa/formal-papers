/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PaperLib.Analysis.Approximation.MuntzSzasz

/-!
# Prefix Gram Determinants, Subspace-Monotone Projection Bounds, and Measurable Gram Projections

This module develops three foundational tools around Gram matrices and orthogonal projections in
Hilbert and inner product spaces under standard Lean axioms, building on
`PaperLib.Analysis.Approximation.MuntzSzasz`:

1. **Prefix Gram span and unconditional Gram determinant factorization**: for any finite family
   $v : \mathrm{Fin}\, n \to H$ (with no linear independence assumption), the prefix spans
   $E_j = \mathrm{span}_{\mathbb{k}}\{v_0, \dots, v_{j-1}\}$ induce orthogonal projections whose
   squared residual norms factor the Gram determinant:
   $\det G_{\mathbb{k}}(v) = \prod_{j < n} \|v_j - P_{E_j} v_j\|^2$, together with the $0 < n$
   and $(m+1)$-tuple forms separating $\|v_0\|^2$.
2. **Variational and subspace-monotonicity projection bounds**: squared-distance minimization
   over a subspace admitting an orthogonal projection, antitonicity in the subspace, and the
   shifted-subspace inequality $\|x - P_{W_2} x\|^2 \le \|y - P_{W_1} y\|^2$ whenever
   $W_1 \le W_2$ and $y - x \in W_2$.
3. **Measurable Gram projection functional**: encoding $\|w - P_{\mathrm{span}(v)} w\|^2$ as
   a countable rational infimum `Matrix.gramTupleProjSq` / `Matrix.gramProjSq` of clamped
   quadratic forms `Matrix.gramQuadSq` on real matrices, proving nonnegativity, nonnegative
   homogeneity, Borel measurability, exact equality on real Gram matrices, and concrete
   non-degenerate and degenerate witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `Submodule.gramPrefixSpan`: the prefix span $\mathrm{span}_{\mathbb{k}}\{v_0, \dots, v_{j-1}\}$
  for $j : \mathrm{Fin}\, n$.
* `Matrix.optionFinEquivFinSucc`: the canonical equivalence `Option (Fin m) ≃ Fin (m + 1)`.
* `Matrix.gramQuadSq`: the clamped quadratic residual functional on real matrices indexed by
  `Option κ`.
* `Matrix.gramTupleProjSq`, `Matrix.gramProjSq`: measurable rational-infimum projection
  functionals on real matrices.

## Main results

* `Submodule.instHasOrthogonalProjectionGramPrefixSpan`: every prefix Gram span admits an
  orthogonal projection.
* `Matrix.norm_sub_starProjection_sq_eq_det_gram_div`: real Gram determinant ratio formula.
* `Matrix.det_gram_eq_prod_norm_sub_starProjection`,
  `Matrix.det_gram_real_eq_prod_norm_sub_starProjection`,
  `Matrix.det_gram_eq_norm_sq_mul_prod_of_pos`, `Matrix.det_gram_succ_eq_norm_sq_mul_prod`:
  unconditional Gram determinant factorization into prefix projection residuals.
* `Submodule.norm_sub_starProjection_sq_le`, `Submodule.norm_sub_starProjection_sq_anti`,
  `Submodule.norm_sub_starProjection_sq_le_of_sub_mem`: variational and shifted subspace-monotone
  projection bounds.
* `Matrix.measurable_gramTupleProjSq`, `Matrix.measurable_gramProjSq`,
  `Matrix.norm_sub_starProjection_sq_eq_gramTupleProjSq`,
  `Matrix.norm_sub_starProjection_sq_eq_gramProjSq`: Borel measurability and exact Hilbert-space
  projection distance representation.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics, vol. 169, Springer, 1997,
  doi:10.1007/978-1-4612-0653-8, ISBN 978-0-387-94846-1.

## Tags

Gram matrix, Gram determinant, orthogonal projection, measurable functional
-/

public section

open scoped InnerProductSpace

namespace Submodule

/-! ### 1. Prefix Gram span -/

section GramPrefixSpan

variable {𝕜 H : Type*} [Semiring 𝕜] [AddCommMonoid H] [Module 𝕜 H]

/-- The prefix Gram span $\mathrm{span}_{\mathbb{k}}\{v_0, \dots, v_{j-1}\} \subseteq H$
of the vectors preceding index $j : \mathrm{Fin}\, n$. -/
@[expose] def gramPrefixSpan {n : ℕ} (v : Fin n → H) (j : Fin n) : Submodule 𝕜 H :=
  Submodule.span 𝕜 (Set.range fun k : Fin j.1 ↦ v ⟨k.1, Nat.lt_trans k.2 j.2⟩)

/-- Definitional expansion of `Submodule.gramPrefixSpan`. -/
theorem gramPrefixSpan_def {n : ℕ} (v : Fin n → H) (j : Fin n) :
    gramPrefixSpan (𝕜 := 𝕜) v j =
      Submodule.span 𝕜 (Set.range fun k : Fin j.1 ↦ v ⟨k.1, Nat.lt_trans k.2 j.2⟩) :=
  rfl

/-- Membership characterization for `Submodule.gramPrefixSpan`. -/
theorem mem_gramPrefixSpan_iff {n : ℕ} (v : Fin n → H) (j : Fin n) (x : H) :
    x ∈ gramPrefixSpan (𝕜 := 𝕜) v j ↔
      ∃ c : Fin j.1 → 𝕜, ∑ k : Fin j.1, c k • v ⟨k.1, Nat.lt_trans k.2 j.2⟩ = x :=
  Submodule.mem_span_range_iff_exists_fun 𝕜

/-- At index $0$, the prefix Gram span is the trivial submodule $\bot$. -/
@[simp]
theorem gramPrefixSpan_zero {n : ℕ} (hn : 0 < n) (v : Fin n → H) :
    gramPrefixSpan (𝕜 := 𝕜) v ⟨0, hn⟩ = ⊥ := by
  simp [gramPrefixSpan_def]

/-- At index `0 : Fin n` (when `NeZero n`), the prefix Gram span is the trivial submodule
$\bot$. -/
@[simp]
theorem gramPrefixSpan_zero_of_neZero {n : ℕ} [NeZero n] (v : Fin n → H) :
    gramPrefixSpan (𝕜 := 𝕜) v 0 = ⊥ :=
  gramPrefixSpan_zero (Nat.pos_of_neZero n) v

/-- Passing to `Fin.castSucc` on a family of length $n + 1$ restricts the prefix Gram span to
the initial $n$ vectors `v ∘ Fin.castSucc`. -/
theorem gramPrefixSpan_castSucc {n : ℕ} (v : Fin (n + 1) → H) (j : Fin n) :
    gramPrefixSpan (𝕜 := 𝕜) v j.castSucc = gramPrefixSpan (𝕜 := 𝕜) (v ∘ Fin.castSucc) j :=
  rfl

/-- Stepping from `j.castSucc` to `j.succ` adjoins `v j.castSucc` to the prefix Gram span. -/
theorem gramPrefixSpan_succ {n : ℕ} (v : Fin (n + 1) → H) (j : Fin n) :
    gramPrefixSpan (𝕜 := 𝕜) v j.succ =
      gramPrefixSpan (𝕜 := 𝕜) v j.castSucc ⊔ (𝕜 ∙ v j.castSucc) := by
  have hrange :
      (Set.range fun k : Fin j.succ.val ↦ v ⟨k.val, Nat.lt_trans k.isLt j.succ.isLt⟩) =
        insert (v j.castSucc)
          (Set.range fun k : Fin j.castSucc.val ↦
            v ⟨k.val, Nat.lt_trans k.isLt j.castSucc.isLt⟩) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      refine Fin.lastCases ?_ ?_ (k : Fin (j.val + 1))
      · exact Or.inl rfl
      · intro k₀
        exact Or.inr ⟨k₀, rfl⟩
    · rintro (rfl | ⟨k₀, rfl⟩)
      · exact ⟨Fin.last j.val, rfl⟩
      · exact ⟨k₀.castSucc, rfl⟩
  rw [gramPrefixSpan_def, gramPrefixSpan_def, hrange, Submodule.span_insert, sup_comm]

/-- At `Fin.last n`, the prefix Gram span equals the full span of `v ∘ Fin.castSucc`. -/
theorem gramPrefixSpan_last {n : ℕ} (v : Fin (n + 1) → H) :
    gramPrefixSpan (𝕜 := 𝕜) v (Fin.last n) = Submodule.span 𝕜 (Set.range (v ∘ Fin.castSucc)) :=
  rfl

/-- Prefix Gram spans are monotone in the index `j : Fin n`. -/
theorem gramPrefixSpan_mono {n : ℕ} (v : Fin n → H) :
    Monotone (gramPrefixSpan (𝕜 := 𝕜) v) := by
  intro i j hij
  rw [gramPrefixSpan_def, gramPrefixSpan_def]
  refine Submodule.span_mono ?_
  rintro x ⟨k, rfl⟩
  exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hij⟩, rfl⟩

/-- Every prefix Gram span in an inner product space is finite-dimensional, hence admits an
orthogonal projection (`Submodule.starProjection`). -/
instance instHasOrthogonalProjectionGramPrefixSpan {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {n : ℕ} (v : Fin n → H) (j : Fin n) :
    (gramPrefixSpan (𝕜 := 𝕜) v j).HasOrthogonalProjection := by
  rw [gramPrefixSpan_def]
  exact instHasOrthogonalProjectionSpanRange _

end GramPrefixSpan

/-! ### 2. Variational and subspace-monotonicity projection bounds -/

section VariationalBounds

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Variational characterization of the orthogonal projection: the squared residual norm
$\lVert w - P_W w \rVert^2$ minimizes $\lVert w - x \rVert^2$ over all $x \in W$. -/
theorem norm_sub_starProjection_sq_le (W : Submodule 𝕜 H) [W.HasOrthogonalProjection]
    (w : H) {x : H} (hx : x ∈ W) :
    ‖w - (W.starProjection w : H)‖ ^ 2 ≤ ‖w - x‖ ^ 2 := by
  have horth : ⟪w - (W.starProjection w : H), (W.starProjection w : H) - x⟫_𝕜 = 0 :=
    W.starProjection_inner_eq_zero w _ (W.sub_mem (W.starProjection_apply_mem w) hx)
  have hsplit : (w - (W.starProjection w : H)) + ((W.starProjection w : H) - x) = w - x := by
    abel
  have hpyth : ‖w - x‖ ^ 2 =
      ‖w - (W.starProjection w : H)‖ ^ 2 + ‖(W.starProjection w : H) - x‖ ^ 2 := by
    rw [← hsplit]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  linarith [sq_nonneg ‖(W.starProjection w : H) - x‖]

/-- Finite-span form of the variational orthogonal projection bound:
$\lVert w - P_{\mathrm{span}(v)} w \rVert^2 \le \lVert w - \sum_i c_i v_i \rVert^2$. -/
theorem norm_sub_starProjection_span_range_sq_le {ι : Type*} [Fintype ι] (v : ι → H)
    (w : H) (c : ι → 𝕜) :
    ‖w - ((Submodule.span 𝕜 (Set.range v)).starProjection w : H)‖ ^ 2 ≤
      ‖w - ∑ i, c i • v i‖ ^ 2 :=
  norm_sub_starProjection_sq_le (Submodule.span 𝕜 (Set.range v)) w
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Squared projection residual norms are antitone with respect to subspace inclusion:
if $W_1 \le W_2$, then $\lVert w - P_{W_2} w \rVert^2 \le \lVert w - P_{W_1} w \rVert^2$. -/
theorem norm_sub_starProjection_sq_anti {W₁ W₂ : Submodule 𝕜 H} [W₁.HasOrthogonalProjection]
    [W₂.HasOrthogonalProjection] (hW : W₁ ≤ W₂) (w : H) :
    ‖w - (W₂.starProjection w : H)‖ ^ 2 ≤ ‖w - (W₁.starProjection w : H)‖ ^ 2 :=
  norm_sub_starProjection_sq_le W₂ w (hW (W₁.starProjection_apply_mem w))

/-- Shifted subspace-monotonicity bound: if $W_1 \le W_2$ and $y - x \in W_2$, then
$\lVert x - P_{W_2} x \rVert^2 \le \lVert y - P_{W_1} y \rVert^2$. -/
theorem norm_sub_starProjection_sq_le_of_sub_mem {W₁ W₂ : Submodule 𝕜 H}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection] (hW : W₁ ≤ W₂)
    {x y : H} (hyx : y - x ∈ W₂) :
    ‖x - (W₂.starProjection x : H)‖ ^ 2 ≤ ‖y - (W₁.starProjection y : H)‖ ^ 2 := by
  have hmem : (W₁.starProjection y : H) - (y - x) ∈ W₂ :=
    W₂.sub_mem (hW (W₁.starProjection_apply_mem y)) hyx
  have heq : x - ((W₁.starProjection y : H) - (y - x)) = y - (W₁.starProjection y : H) := by
    abel
  simpa only [heq] using norm_sub_starProjection_sq_le W₂ x hmem

end VariationalBounds

end Submodule

namespace Matrix

/-! ### 3. Real Gram ratio and unconditional Gram determinant factorization -/

section GramDetFactorization

/-- Real Gram determinant ratio formula for the squared orthogonal projection residual
$\lVert w - P_{\mathrm{span}(v)} w \rVert^2$, specializing
`Matrix.norm_sub_starProjection_sq_eq_re_det_gram_div` to $\mathbb{R}$. -/
theorem norm_sub_starProjection_sq_eq_det_gram_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v) (w : H) :
    ‖w - ((Submodule.span ℝ (Set.range v)).starProjection w : H)‖ ^ 2 =
      (Matrix.gram ℝ (Fin.snoc v w)).det / (Matrix.gram ℝ v).det :=
  norm_sub_starProjection_sq_eq_re_det_gram_div hv w

/-- Unconditional Gram determinant factorization over any `[RCLike 𝕜]`: without any linear
independence assumption,
$\det G_{\mathbb{k}}(v) = \prod_{j : \mathrm{Fin}\, n} \lVert v_j - P_{E_j} v_j \rVert^2$. -/
theorem det_gram_eq_prod_norm_sub_starProjection {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {n : ℕ} (v : Fin n → H) :
    (Matrix.gram 𝕜 v).det = ∏ j : Fin n,
      ((‖v j - ((Submodule.gramPrefixSpan (𝕜 := 𝕜) v j).starProjection (v j) : H)‖ ^ 2 :
        ℝ) : 𝕜) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let v₀ : Fin m → H := v ∘ Fin.castSucc
    have hv_snoc : Fin.snoc v₀ (v (Fin.last m)) = v := by
      ext j
      exact Fin.lastCases (by simp) (fun k ↦ by simp [v₀]) j
    have hdet :
        (Matrix.gram 𝕜 v).det =
          (Matrix.gram 𝕜 v₀).det *
            ((‖v (Fin.last m) -
              ((Submodule.span 𝕜 (Set.range v₀)).starProjection (v (Fin.last m)) : H)‖ ^ 2 :
              ℝ) : 𝕜) := by
      conv_lhs => rw [← hv_snoc]
      exact det_gram_snoc v₀ (v (Fin.last m))
    rw [hdet, ih v₀, Fin.prod_univ_castSucc]
    have hlast :
        ((Submodule.span 𝕜 (Set.range v₀)).starProjection (v (Fin.last m)) : H) =
          ((Submodule.gramPrefixSpan (𝕜 := 𝕜) v (Fin.last m)).starProjection
            (v (Fin.last m)) : H) := rfl
    rw [hlast]
    congr 1

/-- Unconditional real Gram determinant factorization:
$\det G_{\mathbb{R}}(v) = \prod_{j : \mathrm{Fin}\, n} \lVert v_j - P_{E_j} v_j \rVert^2$. -/
theorem det_gram_real_eq_prod_norm_sub_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (v : Fin n → H) :
    (Matrix.gram ℝ v).det = ∏ j : Fin n,
      ‖v j - ((Submodule.gramPrefixSpan (𝕜 := ℝ) v j).starProjection (v j) : H)‖ ^ 2 :=
  det_gram_eq_prod_norm_sub_starProjection v

/-- First-factor separated form of the unconditional Gram determinant factorization for $0 < n$:
$\det G_{\mathbb{k}}(v) = \lVert v_0 \rVert^2 \prod_{j > 0} \lVert v_j - P_{E_j} v_j \rVert^2$. -/
theorem det_gram_eq_norm_sq_mul_prod_of_pos {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {n : ℕ} (hn : 0 < n) (v : Fin n → H) :
    (Matrix.gram 𝕜 v).det = ((‖v ⟨0, hn⟩‖ ^ 2 : ℝ) : 𝕜) *
      ∏ j ∈ Finset.Ioi ⟨0, hn⟩,
        ((‖v j - ((Submodule.gramPrefixSpan (𝕜 := 𝕜) v j).starProjection (v j) : H)‖ ^ 2 :
          ℝ) : 𝕜) := by
  have huniv : (Finset.univ : Finset (Fin n)) = insert ⟨0, hn⟩ (Finset.Ioi ⟨0, hn⟩) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, true_iff]
    by_cases hj : j = ⟨0, hn⟩
    · exact Or.inl hj
    · exact Or.inr (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)))
  rw [det_gram_eq_prod_norm_sub_starProjection, huniv, Finset.prod_insert (by simp)]
  simp [Submodule.gramPrefixSpan_zero (𝕜 := 𝕜) hn v]

/-- Successor-dimension form of the unconditional Gram determinant factorization:
$\det G_{\mathbb{k}}(v) = \lVert v_0 \rVert^2 \prod_{j : \mathrm{Fin}\, m}
\lVert v_{j+1} - P_{E_{j+1}} v_{j+1} \rVert^2$. -/
theorem det_gram_succ_eq_norm_sq_mul_prod {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {m : ℕ} (v : Fin (m + 1) → H) :
    (Matrix.gram 𝕜 v).det = ((‖v 0‖ ^ 2 : ℝ) : 𝕜) * ∏ j : Fin m,
      ((‖v j.succ -
        ((Submodule.gramPrefixSpan (𝕜 := 𝕜) v j.succ).starProjection (v j.succ) : H)‖ ^ 2 :
        ℝ) : 𝕜) := by
  rw [det_gram_eq_prod_norm_sub_starProjection, Fin.prod_univ_succ]
  have hzero : Submodule.gramPrefixSpan (𝕜 := 𝕜) v 0 = ⊥ :=
    Submodule.gramPrefixSpan_zero (𝕜 := 𝕜) (Nat.zero_lt_succ m) v
  simp [hzero]

end GramDetFactorization

/-! ### 4. Measurable Gram projection functional -/

section MeasurableGramProjection

/-- Equivalence `Option (Fin m) ≃ Fin (m + 1)` mapping `none ↦ Fin.last m` and
`some k ↦ k.castSucc`. -/
@[expose] def optionFinEquivFinSucc (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun := Option.elim' (Fin.last m) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv x := by cases x <;> simp
  right_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)

/-- Definitional expansion of `Matrix.optionFinEquivFinSucc`. -/
theorem optionFinEquivFinSucc_def (m : ℕ) :
    (optionFinEquivFinSucc m : Option (Fin m) → Fin (m + 1)) =
      Option.elim' (Fin.last m) Fin.castSucc :=
  rfl

/-- Forward evaluation of `Matrix.optionFinEquivFinSucc`. -/
@[simp, grind =]
theorem optionFinEquivFinSucc_apply (m : ℕ) (x : Option (Fin m)) :
    optionFinEquivFinSucc m x = Option.elim' (Fin.last m) Fin.castSucc x :=
  rfl

/-- Inverse evaluation of `Matrix.optionFinEquivFinSucc`. -/
@[simp, grind =]
theorem optionFinEquivFinSucc_symm_apply (m : ℕ) (y : Fin (m + 1)) :
    (optionFinEquivFinSucc m).symm y = Fin.lastCases none some y :=
  rfl

/-- Evaluating `Fin.snoc v w` along `optionFinEquivFinSucc m` yields `Option.elim' w v`. -/
theorem snoc_optionFinEquivFinSucc {α : Type*} {m : ℕ} (v : Fin m → α) (w : α)
    (x : Option (Fin m)) :
    Fin.snoc (α := fun _ ↦ α) v w (optionFinEquivFinSucc m x) = Option.elim' w v x := by
  cases x <;> simp

/-- Clamped quadratic residual functional on an `(Option κ) × (Option κ)` real matrix:
$\max\bigl(0,\, G_{\bot,\bot} - 2 \sum_i c_i G_{\bot, i} +
\sum_{i, j} c_i c_j G_{i, j}\bigr)$. -/
@[expose] def gramQuadSq {κ : Type*} [Fintype κ] (G : Matrix (Option κ) (Option κ) ℝ)
    (c : κ → ℝ) : ℝ :=
  max 0 (G none none - 2 * ∑ i, c i * G none (some i) +
    ∑ i, ∑ j, c i * c j * G (some i) (some j))

/-- Definitional expansion of `Matrix.gramQuadSq`. -/
theorem gramQuadSq_def {κ : Type*} [Fintype κ] (G : Matrix (Option κ) (Option κ) ℝ) (c : κ → ℝ) :
    gramQuadSq G c = max 0 (G none none - 2 * ∑ i, c i * G none (some i) +
      ∑ i, ∑ j, c i * c j * G (some i) (some j)) :=
  rfl

/-- Nonnegativity of `Matrix.gramQuadSq`. -/
@[simp]
theorem gramQuadSq_nonneg {κ : Type*} [Fintype κ] (G : Matrix (Option κ) (Option κ) ℝ)
    (c : κ → ℝ) : 0 ≤ gramQuadSq G c :=
  le_max_left _ _

/-- `Matrix.gramQuadSq` vanishes on the zero matrix. -/
@[simp, grind =]
theorem gramQuadSq_zero {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    gramQuadSq (0 : Matrix (Option κ) (Option κ) ℝ) c = 0 := by
  simp [gramQuadSq_def]

/-- Positive homogeneity of `Matrix.gramQuadSq` under nonnegative scalar multiplication. -/
theorem gramQuadSq_smul {κ : Type*} [Fintype κ] {a : ℝ} (ha : 0 ≤ a)
    (G : Matrix (Option κ) (Option κ) ℝ) (c : κ → ℝ) :
    gramQuadSq (a • G) c = a * gramQuadSq G c := by
  rw [gramQuadSq_def, gramQuadSq_def]
  have hlin :
      (a • G) none none - 2 * ∑ i, c i * (a • G) none (some i) +
          ∑ i, ∑ j, c i * c j * (a • G) (some i) (some j) =
        a * (G none none - 2 * ∑ i, c i * G none (some i) +
          ∑ i, ∑ j, c i * c j * G (some i) (some j)) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    simp_rw [show ∀ i, c i * (a * G none (some i)) = a * (c i * G none (some i)) from
        fun i ↦ by ring,
      show ∀ i j, c i * c j * (a * G (some i) (some j)) =
        a * (c i * c j * G (some i) (some j)) from fun i j ↦ by ring,
      ← Finset.mul_sum]
    ring
  rw [hlin]
  simpa [mul_zero] using (mul_max_of_nonneg (0 : ℝ) _ ha).symm

/-- Exact evaluation of `Matrix.gramQuadSq` on a real Gram matrix
`Matrix.gram ℝ (Option.elim' w v)`: it equals $\lVert w - \sum_i c_i v_i \rVert^2$. -/
theorem gramQuadSq_gram {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype κ] (w : H) (v : κ → H) (c : κ → ℝ) :
    gramQuadSq (Matrix.gram ℝ (Option.elim' w v)) c = ‖w - ∑ i, c i • v i‖ ^ 2 := by
  have hexp :
      ‖w - ∑ i, c i • v i‖ ^ 2 =
        Matrix.gram ℝ (Option.elim' w v) none none -
          2 * ∑ i, c i * Matrix.gram ℝ (Option.elim' w v) none (some i) +
          ∑ i, ∑ j, c i * c j * Matrix.gram ℝ (Option.elim' w v) (some i) (some j) := by
    rw [norm_sub_sq_real]
    simp_rw [← real_inner_self_eq_norm_sq]
    simp only [Matrix.gram_apply, Option.elim'_none, Option.elim'_some, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [conj_trivial]
    ring
  rw [gramQuadSq_def, ← hexp, max_eq_right (sq_nonneg _)]

/-- Measurable Gram projection functional on `(Option κ) × (Option κ)` real matrices, defined as
the infimum of `Matrix.gramQuadSq G` over rational coefficient tuples `κ → ℚ`. -/
@[expose] noncomputable def gramTupleProjSq (κ : Type*) [Fintype κ]
    (G : Matrix (Option κ) (Option κ) ℝ) : ℝ :=
  sInf (Set.range fun c : κ → ℚ ↦ gramQuadSq G (Rat.cast ∘ c))

/-- Definitional expansion of `Matrix.gramTupleProjSq`. -/
theorem gramTupleProjSq_def (κ : Type*) [Fintype κ] (G : Matrix (Option κ) (Option κ) ℝ) :
    gramTupleProjSq κ G = sInf (Set.range fun c : κ → ℚ ↦ gramQuadSq G (Rat.cast ∘ c)) :=
  rfl

private theorem bddBelow_range_gramQuadSq {κ : Type*} [Fintype κ]
    (G : Matrix (Option κ) (Option κ) ℝ) :
    BddBelow (Set.range fun c : κ → ℚ ↦ gramQuadSq G (Rat.cast ∘ c)) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact gramQuadSq_nonneg G _⟩

/-- Nonnegativity of `Matrix.gramTupleProjSq`. -/
@[simp]
theorem gramTupleProjSq_nonneg (κ : Type*) [Fintype κ] (G : Matrix (Option κ) (Option κ) ℝ) :
    0 ≤ gramTupleProjSq κ G :=
  le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨c, rfl⟩; exact gramQuadSq_nonneg G _)

/-- `Matrix.gramTupleProjSq` vanishes on the zero matrix. -/
@[simp, grind =]
theorem gramTupleProjSq_zero (κ : Type*) [Fintype κ] :
    gramTupleProjSq κ 0 = 0 := by
  have hrange : (Set.range fun c : κ → ℚ ↦ gramQuadSq 0 (Rat.cast ∘ c)) = {0} := by
    ext x
    simp
  rw [gramTupleProjSq_def, hrange, csInf_singleton]

/-- Nonnegative homogeneity of `Matrix.gramTupleProjSq`. -/
@[simp, grind =]
theorem gramTupleProjSq_smul (κ : Type*) [Fintype κ] {a : ℝ} (ha : 0 ≤ a)
    (G : Matrix (Option κ) (Option κ) ℝ) :
    gramTupleProjSq κ (a • G) = a * gramTupleProjSq κ G := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' ha_pos]
      refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨c, rfl⟩
      rw [div_le_iff₀' ha_pos, ← gramQuadSq_smul ha]
      exact csInf_le (bddBelow_range_gramQuadSq (a • G)) ⟨c, rfl⟩
    · refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨c, rfl⟩
      dsimp only
      rw [gramQuadSq_smul ha]
      exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_range_gramQuadSq G) ⟨c, rfl⟩) ha

/-- Borel measurability of `Matrix.gramTupleProjSq κ`. -/
@[fun_prop]
theorem measurable_gramTupleProjSq (κ : Type*) [Fintype κ] :
    Measurable (gramTupleProjSq κ) := by
  refine measurable_of_Iio fun r ↦ ?_
  have hpre :
      gramTupleProjSq κ ⁻¹' Set.Iio r =
        ⋃ c : κ → ℚ, {G : Matrix (Option κ) (Option κ) ℝ | gramQuadSq G (Rat.cast ∘ c) < r} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [gramTupleProjSq_def, csInf_lt_iff (bddBelow_range_gramQuadSq G) ⟨_, 0, rfl⟩]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨_, ⟨c, rfl⟩, hc⟩⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun c ↦ ?_
  have hmeas : Measurable fun G : Matrix (Option κ) (Option κ) ℝ ↦ gramQuadSq G (Rat.cast ∘ c) := by
    simp only [gramQuadSq_def]
    refine measurable_const.max ?_
    refine (Matrix.measurable_apply.sub ?_).add ?_
    · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
      exact measurable_const.mul Matrix.measurable_apply
    · refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      exact measurable_const.mul Matrix.measurable_apply
  exact hmeas measurableSet_Iio

/-- Measurable Gram projection functional on `(m + 1) × (m + 1)` real matrices, obtained by
reindexing `Matrix.gramTupleProjSq (Fin m)` along `Matrix.optionFinEquivFinSucc m`. -/
@[expose] noncomputable def gramProjSq (m : ℕ) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  gramTupleProjSq (Fin m) (G.submatrix (optionFinEquivFinSucc m) (optionFinEquivFinSucc m))

/-- Definitional expansion of `Matrix.gramProjSq`. -/
theorem gramProjSq_def (m : ℕ) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    gramProjSq m G =
      gramTupleProjSq (Fin m) (G.submatrix (optionFinEquivFinSucc m) (optionFinEquivFinSucc m)) :=
  rfl

/-- Nonnegativity of `Matrix.gramProjSq`. -/
@[simp]
theorem gramProjSq_nonneg (m : ℕ) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    0 ≤ gramProjSq m G :=
  gramTupleProjSq_nonneg (Fin m) _

/-- `Matrix.gramProjSq` vanishes on the zero matrix. -/
@[simp, grind =]
theorem gramProjSq_zero (m : ℕ) : gramProjSq m 0 = 0 := by
  simp [gramProjSq_def]

/-- Nonnegative homogeneity of `Matrix.gramProjSq`. -/
@[simp, grind =]
theorem gramProjSq_smul (m : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    gramProjSq m (a • G) = a * gramProjSq m G := by
  rw [gramProjSq_def, gramProjSq_def, Matrix.submatrix_smul]
  exact gramTupleProjSq_smul (Fin m) ha _

/-- Borel measurability of `Matrix.gramProjSq m`. -/
@[fun_prop]
theorem measurable_gramProjSq (m : ℕ) : Measurable (gramProjSq m) := by
  have hsub : Measurable fun G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦
      G.submatrix (optionFinEquivFinSucc m) (optionFinEquivFinSucc m) :=
    Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply
  exact (measurable_gramTupleProjSq (Fin m)).comp hsub

/-- Exact Gram representation for arbitrary finite-indexed spans over $\mathbb{R}$:
$\lVert w - P_{\mathrm{span}(v)} w \rVert^2 = \mathrm{gramTupleProjSq}(\kappa, G(w, v_0, \dots))$.
-/
theorem norm_sub_starProjection_sq_eq_gramTupleProjSq {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype κ] (w : H) (v : κ → H) :
    ‖w - ((Submodule.span ℝ (Set.range v)).starProjection w : H)‖ ^ 2 =
      gramTupleProjSq κ (Matrix.gram ℝ (Option.elim' w v)) := by
  let G := Matrix.gram ℝ (Option.elim' w v)
  let d := ‖w - ((Submodule.span ℝ (Set.range v)).starProjection w : H)‖ ^ 2
  refine le_antisymm ?_ ?_
  -- Step 1: Lower bound via the variational projection inequality on rational combinations.
  · rw [gramTupleProjSq_def]
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    rw [gramQuadSq_gram]
    exact Submodule.norm_sub_starProjection_span_range_sq_le v w (Rat.cast ∘ q)
  -- Step 2: Upper bound by approximating the optimal span coefficients with rationals.
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      ((Submodule.span ℝ (Set.range v)).starProjection_apply_mem w)
    let φ : (κ → ℝ) → ℝ := fun x ↦ ‖w - ∑ i, x i • v i‖ ^ 2
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_c : φ c = d := by simp [φ, d, hc]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hnhds : φ ⁻¹' Set.Iio (d + ε) ∈ nhds c :=
      hφ_cont.continuousAt.preimage_mem_nhds
        (by rw [hφ_c]; exact Iio_mem_nhds (lt_add_of_pos_right d hε))
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, U, hU_mem, hU_sub⟩ := hnhds
    have hrat : ∀ i : κ, ∃ q : ℚ, (q : ℝ) ∈ U i := fun i ↦ by
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hU_mem i)
      obtain ⟨q, hq₁, _⟩ := exists_rat_btwn (lt_add_of_pos_right (c i) hδ_pos)
      refine ⟨q, hδ_ball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq₁)]
      linarith
    choose q hq using hrat
    have hφq : φ (Rat.cast ∘ q) < d + ε := hU_sub fun i _ ↦ hq i
    have hle : gramTupleProjSq κ G ≤ φ (Rat.cast ∘ q) := by
      dsimp only [φ]
      rw [gramTupleProjSq_def, ← gramQuadSq_gram w v (Rat.cast ∘ q)]
      exact csInf_le (bddBelow_range_gramQuadSq G) ⟨q, rfl⟩
    exact lt_of_le_of_lt hle hφq

/-- Exact Gram representation for `(m + 1)`-tuple Gram matrices over $\mathbb{R}$:
$\lVert w - P_{\mathrm{span}(v)} w \rVert^2 = \mathrm{gramProjSq}(m, G(v_0, \dots, v_{m-1}, w))$. -/
theorem norm_sub_starProjection_sq_eq_gramProjSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (v : Fin m → H) (w : H) :
    ‖w - ((Submodule.span ℝ (Set.range v)).starProjection w : H)‖ ^ 2 =
      gramProjSq m (Matrix.gram ℝ (Fin.snoc v w)) := by
  rw [gramProjSq_def]
  have hsub :
      (Matrix.gram ℝ (Fin.snoc v w)).submatrix (optionFinEquivFinSucc m)
        (optionFinEquivFinSucc m) = Matrix.gram ℝ (Option.elim' w v) := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.gram_apply, snoc_optionFinEquivFinSucc]
  rw [hsub]
  exact norm_sub_starProjection_sq_eq_gramTupleProjSq w v

end MeasurableGramProjection

end Matrix

/-! ### 5. Concrete witnesses on EuclideanSpace ℝ (Fin 2) -/

section Witnesses

namespace Matrix

private theorem gramPrefixSpan_finTwo_one {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (v : Fin 2 → H) : Submodule.gramPrefixSpan (𝕜 := ℝ) v 1 = ℝ ∙ v 0 := by
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, Submodule.gramPrefixSpan_succ, Fin.castSucc_zero,
    Submodule.gramPrefixSpan_zero_of_neZero, bot_sup_eq]

/-- Non-degenerate orthogonal witness on `EuclideanSpace ℝ (Fin 2)`: the standard basis `(e₀, e₁)`
has unit prefix-projection residuals, unit Gram determinant, and `gramProjSq 1 (gram ℝ e) = 1`. -/
theorem gram_euclideanFinTwo_orth_witness :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    ‖e 1 - ((Submodule.gramPrefixSpan (𝕜 := ℝ) e 1).starProjection (e 1) :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ∧
      (Matrix.gram ℝ e).det = 1 ∧
      Matrix.gramProjSq 1 (Matrix.gram ℝ e) = 1 := by
  intro e
  have horth : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have hspan1 : Submodule.gramPrefixSpan (𝕜 := ℝ) e 1 = ℝ ∙ e 0 := gramPrefixSpan_finTwo_one e
  have hproj1 :
      ((Submodule.gramPrefixSpan (𝕜 := ℝ) e 1).starProjection (e 1) :
        EuclideanSpace ℝ (Fin 2)) = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (zero_mem _) fun x hx ↦ ?_
    rw [hspan1, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have h01 : ⟪e 1, e 0⟫_ℝ = 0 := horth.2 (by decide)
    simp [inner_smul_right, h01]
  have hres1 :
      ‖e 1 - ((Submodule.gramPrefixSpan (𝕜 := ℝ) e 1).starProjection (e 1) :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [hproj1, sub_zero, horth.1 1, one_pow]
  have hdet : (Matrix.gram ℝ e).det = 1 := by
    rw [Matrix.det_gram_succ_eq_norm_sq_mul_prod]
    simp [horth.1 0, hres1]
  have hprojSq : Matrix.gramProjSq 1 (Matrix.gram ℝ e) = 1 := by
    have he_snoc : Fin.snoc (e ∘ Fin.castSucc) (e 1) = e := by
      ext i
      fin_cases i <;> rfl
    rw [← he_snoc, ← Matrix.norm_sub_starProjection_sq_eq_gramProjSq]
    exact hres1
  exact ⟨hres1, hdet, hprojSq⟩

/-- Degenerate collinear witness on `EuclideanSpace ℝ (Fin 2)`: the repeated pair `(e₀, e₀)` has
zero second residual, zero Gram determinant, and `gramProjSq 1 (gram ℝ ![e₀, e₀]) = 0`. -/
theorem gram_euclideanFinTwo_collinear_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    ‖v 1 - ((Submodule.gramPrefixSpan (𝕜 := ℝ) v 1).starProjection (v 1) :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 ∧
      (Matrix.gram ℝ v).det = 0 ∧
      Matrix.gramProjSq 1 (Matrix.gram ℝ v) = 0 := by
  intro e₀ v
  have hspan1 : Submodule.gramPrefixSpan (𝕜 := ℝ) v 1 = ℝ ∙ e₀ := gramPrefixSpan_finTwo_one v
  have hres1 :
      ‖v 1 - ((Submodule.gramPrefixSpan (𝕜 := ℝ) v 1).starProjection (v 1) :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by
    have hmem : v 1 ∈ Submodule.gramPrefixSpan (𝕜 := ℝ) v 1 := by
      rw [hspan1]
      exact Submodule.mem_span_singleton_self (R := ℝ) e₀
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self, norm_zero, zero_pow two_ne_zero]
  have hdet : (Matrix.gram ℝ v).det = 0 := by
    rw [Matrix.det_gram_succ_eq_norm_sq_mul_prod]
    simp [hres1]
  have hprojSq : Matrix.gramProjSq 1 (Matrix.gram ℝ v) = 0 := by
    have hv_snoc : Fin.snoc (v ∘ Fin.castSucc) (v 1) = v := by
      ext i
      fin_cases i <;> rfl
    rw [← hv_snoc, ← Matrix.norm_sub_starProjection_sq_eq_gramProjSq]
    exact hres1
  exact ⟨hres1, hdet, hprojSq⟩

end Matrix

namespace Submodule

/-- Nontrivial shifted subspace-monotonicity witness on `EuclideanSpace ℝ (Fin 2)`: with
$W_1 = \perp \le W_2 = \mathbb{R} e_0$, $x = e_1$, and $y = e_0 + e_1$, we have $y - x \in W_2$
and strict inequality $1 = \lVert x - P_{W_2} x \rVert^2 < \lVert y - P_{W_1} y \rVert^2 = 2$. -/
theorem norm_sub_starProjection_sq_euclideanFinTwo_witness :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
    let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 0
    (e 0 + e 1) - e 1 ∈ W₂ ∧
      ‖e 1 - (W₂.starProjection (e 1) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ∧
      ‖(e 0 + e 1) - (W₁.starProjection (e 0 + e 1) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ∧
      ‖e 1 - (W₂.starProjection (e 1) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 <
        ‖(e 0 + e 1) - (W₁.starProjection (e 0 + e 1) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
  intro e W₁ W₂
  have horth := e.orthonormal
  have hsub : (e 0 + e 1) - e 1 ∈ W₂ := by
    simp [W₂]
  have hx : ‖e 1 - (W₂.starProjection (e 1) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    have h01 : ⟪e 0, e 1⟫_ℝ = 0 := horth.2 (by decide)
    rw [Submodule.starProjection_singleton, h01, zero_div, zero_smul, sub_zero, horth.1 1, one_pow]
  have hy :
      ‖(e 0 + e 1) - (W₁.starProjection (e 0 + e 1) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    have h01 : ⟪e 0, e 1⟫_ℝ = 0 := horth.2 (by decide)
    rw [Submodule.starProjection_bot, zero_apply, sub_zero]
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h01, horth.1 0, horth.1 1]
    norm_num
  exact ⟨hsub, hx, hy, by linarith⟩

end Submodule

end Witnesses
