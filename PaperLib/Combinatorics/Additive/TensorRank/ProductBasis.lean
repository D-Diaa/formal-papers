module

public import PaperLib.Combinatorics.Additive.TensorRank.Basic
public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Product-Basis Tensor Expansions, Marginals, and Support Entropy

This module develops product-basis coordinate expansions for order-`r` tensors, marginal
probability distributions on finite product grids, support entropy, the variational Gibbs entropy
inequality, and concrete binary witnesses in the `Tensor` namespace under standard Lean axioms:

1. **Product-basis expansion and support (`Tensor.basisCoeff`, `Tensor.basisSupport`)**: Given
   bases `B : Fin r → Module.Basis (Fin q) F (X → F)` over a commutative semiring `F` and a tensor
   `T : (Fin r → X) → F`, `Tensor.basisCoeff B T : (Fin r → Fin q) → F` extracts the unique
   expansion coefficients of `T` in the product basis `x ↦ ∏ i, B i (α i) (x i)`, and
   `Tensor.basisSupport B T` records the finite support `{α | basisCoeff B T α ≠ 0}` (nonempty iff
   `T ≠ 0`).
2. **Marginals, support extension, and support entropy (`Tensor.marginal`, `Tensor.extendSupp`,
   `Tensor.supportEntropy`)**: For `Γ : Finset (Fin r → Fin q)`, `Tensor.supportEntropy Γ` takes
   the supremum over all probability distributions `μ` on `Γ` of the minimum coordinate marginal
   Shannon entropy across `i : Fin r`. On nonempty `Γ` with `1 ≤ r`, compactness of
   `Convexity.StdSimplex ℝ Γ` guarantees attainment, `0 ≤ supportEntropy Γ ≤ Real.log q`, and when
   `1 ≤ q`, `supportEntropy Γ = Real.log q` holds iff `Γ` supports a distribution with uniform
   marginals.
3. **Variational Gibbs entropy inequality (`Tensor.finiteShannonEntropy_le_log_sum_exp_sub`)** and
   **concrete witnesses** on `Fin 3 → Fin 2` over `ZMod 3` contrasting uniform-marginal diagonal
   supports (`supportEntropy = Real.log 2`) with singleton and skewed supports
   (`supportEntropy = 0 < Real.log 2`).

## Main declarations

* `Tensor.basisCoeff`, `Tensor.basisCoeff_zero_mode`, `Tensor.basisCoeff_succ_mode`,
  `Tensor.tensor_eq_sum_basisCoeff`, `Tensor.eq_basisCoeff_of_tensor_eq`,
  `Tensor.basisCoeff_zero_tensor`, `Tensor.basisCoeff_piBasisFun`, `Tensor.basisSupport`,
  `Tensor.basisSupport_def`, `Tensor.mem_basisSupport`, `Tensor.tensor_eq_sum_basisSupport`,
  `Tensor.basisSupport_zero`, `Tensor.basisSupport_nonempty_iff`,
  `Tensor.basisSupport_eq_empty_iff`: product-basis coefficient and support API.
* `Tensor.marginal`, `Tensor.marginal_def`, `Tensor.marginal_apply`, `Tensor.marginal_nonneg`,
  `Tensor.sum_marginal`, `ProbabilityTheory.IsProbDist.marginal`, `Tensor.extendSupp`,
  `Tensor.extendSupp_def`, `Tensor.extendSupp_apply`, `Tensor.extendSupp_of_mem`,
  `Tensor.extendSupp_of_notMem`, `Tensor.extendSupp_nonneg`, `Tensor.sum_extendSupp`,
  `ProbabilityTheory.IsProbDist.extendSupp`, `Tensor.marginal_extendSupp_eq`: coordinate marginals
  and zero-extension API.
* `Tensor.supportEntropy`, `Tensor.supportEntropy_def`, `Tensor.supportEntropy_zero_mode`,
  `Tensor.supportEntropy_eq_zero_of_empty`, `Tensor.supportEntropy_empty`,
  `Tensor.supportEntropy_singleton`, `Tensor.le_supportEntropy_of_isProbDist`,
  `Tensor.exists_isProbDist_supportEntropy_eq`, `Tensor.supportEntropy_nonneg`,
  `Tensor.supportEntropy_le_log_card`, `Tensor.supportEntropy_eq_log_iff_exists_uniform_marginals`:
  support entropy attainment, bounds, and uniform-marginal characterization.
* `Tensor.finiteShannonEntropy_le_log_sum_exp_sub`: variational Gibbs entropy inequality.
* `Tensor.supportEntropy_diag_finThree_finTwo`, `Tensor.supportEntropy_singleton_finThree_finTwo`,
  `Tensor.supportEntropy_pair_finThree_finTwo_lt_log`: concrete witnesses on `Fin 3 → Fin 2`.
-/

public section

open Finset InformationTheory ProbabilityTheory

namespace Tensor

/-! ### 1. Product-Basis Expansion and Support -/

section ProductBasis

/-- Recursive coordinate extraction of a tensor `T : (Fin r → X) → F` in the product basis
induced by `B : Fin r → Module.Basis (Fin q) F (X → F)`. -/
noncomputable def basisCoeff :
    {r q : ℕ} → {X F : Type*} → [CommSemiring F] →
      (Fin r → Module.Basis (Fin q) F (X → F)) → ((Fin r → X) → F) → (Fin r → Fin q) → F
  | 0, _, _, _, _, _, T, _ => T Fin.elim0
  | _ + 1, _, _, _, _, B, T, α =>
      basisCoeff (fun i ↦ B i.succ)
        (fun x' ↦ (B 0).repr (fun u ↦ T (Fin.cons u x')) (α 0))
        (fun i ↦ α i.succ)

/-- Base-case evaluation of `Tensor.basisCoeff` at `r = 0`. -/
theorem basisCoeff_zero_mode {q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin 0 → Module.Basis (Fin q) F (X → F)) (T : (Fin 0 → X) → F) (α : Fin 0 → Fin q) :
    basisCoeff B T α = T Fin.elim0 := by rfl

/-- Inductive recurrence of `Tensor.basisCoeff` at `r + 1`. -/
theorem basisCoeff_succ_mode {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin (r + 1) → Module.Basis (Fin q) F (X → F)) (T : (Fin (r + 1) → X) → F)
    (α : Fin (r + 1) → Fin q) :
    basisCoeff B T α =
      basisCoeff (fun i ↦ B i.succ)
        (fun x' ↦ (B 0).repr (fun u ↦ T (Fin.cons u x')) (α 0))
        (fun i ↦ α i.succ) := by rfl

/-- Every tensor `T : (Fin r → X) → F` expands in the product basis of
`B : Fin r → Module.Basis (Fin q) F (X → F)` with coefficients `Tensor.basisCoeff B T`. -/
theorem tensor_eq_sum_basisCoeff :
    ∀ {r q : ℕ} {X F : Type*} [CommSemiring F]
      (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) (x : Fin r → X),
      T x = ∑ α : Fin r → Fin q, basisCoeff B T α * ∏ i : Fin r, B i (α i) (x i)
  | 0, _, _, _, _, B, T, x => by
    rw [Fintype.sum_unique]; simp [basisCoeff_zero_mode, Subsingleton.elim x Fin.elim0]
  | r + 1, q, X, F, _, B, T, x => by
    let f : X → F := fun u ↦ T (Fin.cons u (Fin.tail x))
    have hTx : f (x 0) = T x := congrArg T (Fin.cons_self_tail x)
    have hf : T x = ∑ a₀ : Fin q, (B 0).repr f a₀ * B 0 a₀ (x 0) := by
      have hrepr := congrFun ((B 0).sum_repr f) (x 0)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrepr
      rw [← hTx, ← hrepr]
    rw [hf]
    let T' : Fin q → (Fin r → X) → F :=
      fun a₀ x' ↦ (B 0).repr (fun u ↦ T (Fin.cons u x')) a₀
    have hstep : ∀ a₀ : Fin q,
        (B 0).repr f a₀ * B 0 a₀ (x 0) =
          ∑ α' : Fin r → Fin q,
            basisCoeff (fun i ↦ B i.succ) (T' a₀) α' *
              (B 0 a₀ (x 0) * ∏ i : Fin r, B i.succ (α' i) (x i.succ)) := fun a₀ ↦ by
      have hT' : (B 0).repr f a₀ = T' a₀ (Fin.tail x) := rfl
      rw [hT', tensor_eq_sum_basisCoeff (fun i ↦ B i.succ) (T' a₀) (Fin.tail x), Finset.sum_mul]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      simp only [Fin.tail]; ring
    simp_rw [hstep]; rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin q)) _ _ fun p ↦ by
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [basisCoeff_succ_mode]; rfl

/-- Uniqueness of product-basis coefficients: any family `c : (Fin r → Fin q) → F` expanding `T`
coincides with `Tensor.basisCoeff B T`. -/
theorem eq_basisCoeff_of_tensor_eq :
    ∀ {r q : ℕ} {X F : Type*} [CommSemiring F]
      (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F)
      (c : (Fin r → Fin q) → F),
      (∀ x, T x = ∑ α : Fin r → Fin q, c α * ∏ i : Fin r, B i (α i) (x i)) →
      c = basisCoeff B T
  | 0, _, _, _, _, B, T, c, hc => by
    ext α; have h0 := hc Fin.elim0; rw [Fintype.sum_unique] at h0
    simp only [Fin.prod_univ_zero, mul_one] at h0
    rw [basisCoeff_zero_mode, Subsingleton.elim α default, ← h0]
  | r + 1, q, X, F, _, B, T, c, hc => by
    ext α
    have hsub : ∀ a₀ : Fin q,
        (fun α' : Fin r → Fin q ↦ c (Fin.cons a₀ α')) =
          basisCoeff (fun i ↦ B i.succ)
            (fun x' ↦ (B 0).repr (fun u ↦ T (Fin.cons u x')) a₀) := fun a₀ ↦ by
      refine eq_basisCoeff_of_tensor_eq (fun i ↦ B i.succ) _ _ fun x' ↦ ?_
      have hslice : (fun u : X ↦ T (Fin.cons u x')) =
          ∑ b : Fin q,
            (∑ β' : Fin r → Fin q, c (Fin.cons b β') * ∏ i : Fin r, B i.succ (β' i) (x' i)) •
              B 0 b := by
        ext u; rw [hc (Fin.cons u x')]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ α : Fin (r + 1) → Fin q,
            c α * ∏ i : Fin (r + 1), B i (α i) ((Fin.cons u x' : Fin (r + 1) → X) i) =
            ∑ p : Fin q × (Fin r → Fin q),
              (c (Fin.cons p.1 p.2) * ∏ i : Fin r, B i.succ (p.2 i) (x' i)) * B 0 p.1 u := by
          refine (Fintype.sum_equiv
            (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin q)) _ _ fun p ↦ ?_).symm
          simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
        rw [hsum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun b _ ↦ by dsimp only; exact (Finset.sum_mul _ _ _).symm
      rw [hslice, (B 0).repr_sum_self]
    have hα := congrFun (hsub (α 0)) (Fin.tail α)
    rw [basisCoeff_succ_mode]; conv_lhs => rw [← Fin.cons_self_tail α]
    exact hα

/-- The product-basis coefficients of the zero tensor vanish identically. -/
@[simp] theorem basisCoeff_zero_tensor {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) :
    basisCoeff B (0 : (Fin r → X) → F) = 0 :=
  (eq_basisCoeff_of_tensor_eq B 0 0 fun x ↦ by simp).symm

/-- For the standard coordinate bases `Pi.basisFun F (Fin q)`, `Tensor.basisCoeff` recovers `T`. -/
theorem basisCoeff_piBasisFun :
    ∀ {r q : ℕ} {F : Type*} [CommSemiring F] (T : (Fin r → Fin q) → F) (α : Fin r → Fin q),
      basisCoeff (fun _ : Fin r ↦ Pi.basisFun F (Fin q)) T α = T α
  | 0, _, _, _, T, α => by rw [basisCoeff_zero_mode, Subsingleton.elim α Fin.elim0]
  | _ + 1, _, _, _, T, α => by
    rw [basisCoeff_succ_mode]; simp only [Pi.basisFun_repr]
    rw [basisCoeff_piBasisFun (fun x' ↦ T (Fin.cons (α 0) x')) (fun i ↦ α i.succ),
      show (fun i ↦ α i.succ) = Fin.tail α from rfl, Fin.cons_self_tail]

/-- The product-basis support of `T : (Fin r → X) → F` relative to
`B : Fin r → Module.Basis (Fin q) F (X → F)`. -/
noncomputable def basisSupport {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) :
    Finset (Fin r → Fin q) :=
  @Finset.filter (Fin r → Fin q) (fun α ↦ basisCoeff B T α ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Tensor.basisSupport`. -/
theorem basisSupport_def {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) :
    basisSupport B T =
      @Finset.filter (Fin r → Fin q) (fun α ↦ basisCoeff B T α ≠ 0) (Classical.decPred _)
        Finset.univ := by rfl

/-- Membership characterization for `Tensor.basisSupport`. -/
@[simp, grind =] theorem mem_basisSupport {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) (α : Fin r → Fin q) :
    α ∈ basisSupport B T ↔ basisCoeff B T α ≠ 0 := by
  rw [basisSupport_def, @Finset.mem_filter _ _ (Classical.decPred _) _]; simp

/-- Expansion of `T` restricted to `Tensor.basisSupport B T`. -/
theorem tensor_eq_sum_basisSupport {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) (x : Fin r → X) :
    T x = ∑ α ∈ basisSupport B T, basisCoeff B T α * ∏ i : Fin r, B i (α i) (x i) := by
  classical
  rw [tensor_eq_sum_basisCoeff B T x, basisSupport_def, Finset.filter_congr_decidable]
  exact (Finset.sum_filter_of_ne (p := fun α ↦ basisCoeff B T α ≠ 0)
    fun α _ hnz h0 ↦ hnz (by rw [h0, zero_mul])).symm

/-- The product-basis support of the zero tensor is empty. -/
@[simp] theorem basisSupport_zero {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) :
    basisSupport B (0 : (Fin r → X) → F) = ∅ := by ext α; simp

/-- A tensor is nonzero if and only if its product-basis support is nonempty. -/
theorem basisSupport_nonempty_iff {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) :
    (basisSupport B T).Nonempty ↔ T ≠ 0 := by
  refine ⟨by rintro ⟨α, hα⟩ rfl; simp at hα, fun hT ↦ ?_⟩
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  exact hT (funext fun x ↦ by
    rw [tensor_eq_sum_basisSupport B T x, hempty, Finset.sum_empty, Pi.zero_apply])

/-- The product-basis support of `T` is empty if and only if `T = 0`. -/
@[simp] theorem basisSupport_eq_empty_iff {r q : ℕ} {X F : Type*} [CommSemiring F]
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) :
    basisSupport B T = ∅ ↔ T = 0 := by
  rw [← Finset.not_nonempty_iff_eq_empty, basisSupport_nonempty_iff, not_not]

end ProductBasis

/-! ### 2. Marginal Distributions and Support Entropy -/

/-- The `i`-th coordinate marginal of `μ : (Fin r → Fin q) → ℝ`. -/
def marginal {r q : ℕ} (μ : (Fin r → Fin q) → ℝ) (i : Fin r) (a : Fin q) : ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α : Fin r → Fin q ↦ α i = a), μ α

/-- Definitional unfolding of `Tensor.marginal`. -/
theorem marginal_def {r q : ℕ} (μ : (Fin r → Fin q) → ℝ) (i : Fin r) :
    marginal μ i = fun a ↦ ∑ α ∈ Finset.univ.filter (fun α : Fin r → Fin q ↦ α i = a), μ α := by
  rfl

/-- Pointwise evaluation of `Tensor.marginal`. -/
@[simp, grind =] theorem marginal_apply {r q : ℕ} (μ : (Fin r → Fin q) → ℝ) (i : Fin r)
    (a : Fin q) :
    marginal μ i a = ∑ α ∈ Finset.univ.filter (fun α : Fin r → Fin q ↦ α i = a), μ α := by rfl

/-- Nonnegativity of `Tensor.marginal` when `μ` is pointwise nonnegative. -/
theorem marginal_nonneg {r q : ℕ} {μ : (Fin r → Fin q) → ℝ} (hμ : ∀ α, 0 ≤ μ α)
    (i : Fin r) (a : Fin q) : 0 ≤ marginal μ i a := Finset.sum_nonneg fun α _ ↦ hμ α

/-- Total mass preservation for `Tensor.marginal`. -/
theorem sum_marginal {r q : ℕ} (μ : (Fin r → Fin q) → ℝ) (i : Fin r) :
    ∑ a : Fin q, marginal μ i a = ∑ α : Fin r → Fin q, μ α := by
  simpa only [marginal_apply] using
    Finset.sum_fiberwise (Finset.univ : Finset (Fin r → Fin q)) (fun α ↦ α i) μ

/-- Zero-extension of a function `μ : Γ → ℝ` from a finite subset `Γ : Finset (Fin r → Fin q)`
to `Fin r → Fin q`. -/
def extendSupp {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (μ : Γ → ℝ) (α : Fin r → Fin q) : ℝ :=
  if h : α ∈ Γ then μ ⟨α, h⟩ else 0

/-- Definitional unfolding of `Tensor.extendSupp`. -/
theorem extendSupp_def {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (μ : Γ → ℝ) :
    extendSupp Γ μ = fun α ↦ if h : α ∈ Γ then μ ⟨α, h⟩ else 0 := by rfl

/-- Pointwise unfolding of `Tensor.extendSupp`. -/
theorem extendSupp_apply {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (μ : Γ → ℝ) (α : Fin r → Fin q) :
    extendSupp Γ μ α = if h : α ∈ Γ then μ ⟨α, h⟩ else 0 := by rfl

/-- Evaluation of `Tensor.extendSupp` on elements of `Γ`. -/
@[simp, grind =] theorem extendSupp_of_mem {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (μ : Γ → ℝ)
    {α : Fin r → Fin q} (hα : α ∈ Γ) : extendSupp Γ μ α = μ ⟨α, hα⟩ := by simp [extendSupp_def, hα]

/-- Evaluation of `Tensor.extendSupp` outside `Γ`. -/
@[simp, grind =] theorem extendSupp_of_notMem {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (μ : Γ → ℝ)
    {α : Fin r → Fin q} (hα : α ∉ Γ) : extendSupp Γ μ α = 0 := by simp [extendSupp_def, hα]

/-- Nonnegativity of `Tensor.extendSupp` when `μ` is pointwise nonnegative. -/
theorem extendSupp_nonneg {r q : ℕ} {Γ : Finset (Fin r → Fin q)} {μ : Γ → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (α : Fin r → Fin q) : 0 ≤ extendSupp Γ μ α := by
  by_cases hα : α ∈ Γ <;> simp [hα, hμ]

/-- Total sum preservation under `Tensor.extendSupp`. -/
theorem sum_extendSupp {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (μ : Γ → ℝ) :
    ∑ α : Fin r → Fin q, extendSupp Γ μ α = ∑ x : Γ, μ x := by
  rw [← Finset.sum_subset (Finset.subset_univ Γ) fun α _ hα ↦ extendSupp_of_notMem Γ μ hα,
    ← Finset.sum_coe_sort Γ]
  exact Finset.sum_congr rfl fun x _ ↦ extendSupp_of_mem Γ μ x.2

/-- Marginal of a zero-extended function `Tensor.extendSupp Γ μ` expressed as a fiber sum on `Γ`. -/
theorem marginal_extendSupp_eq {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (μ : Γ → ℝ)
    (i : Fin r) (a : Fin q) :
    marginal (extendSupp Γ μ) i a = ∑ x ∈ Finset.univ.filter (fun x : Γ ↦ x.1 i = a), μ x := by
  rw [marginal_apply]
  have hsub : Γ.filter (fun α ↦ α i = a) ⊆
      (Finset.univ : Finset (Fin r → Fin q)).filter (fun α ↦ α i = a) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun α _ ↦ ⟨α, (Finset.mem_filter.mp ‹_›).1⟩)
      (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      (fun α hα ↦ extendSupp_of_mem Γ μ (Finset.mem_filter.mp hα).1)
  · intro α hα hnmem
    exact extendSupp_of_notMem Γ μ fun hm ↦
      hnmem (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hα).2⟩)

end Tensor

namespace ProbabilityTheory
/-- Every marginal of a probability distribution on `Fin r → Fin q` is a probability distribution
on `Fin q`. -/
theorem IsProbDist.marginal {r q : ℕ} {μ : (Fin r → Fin q) → ℝ}
    (hμ : IsProbDist μ) (i : Fin r) : IsProbDist (Tensor.marginal μ i) :=
  isProbDist_iff.mpr ⟨Tensor.marginal_nonneg hμ.nonneg i,
    (Tensor.sum_marginal μ i).trans hμ.sum_eq_one⟩

/-- Extending a probability distribution on `Γ` by zero outside `Γ` produces a probability
distribution on `Fin r → Fin q`. -/
theorem IsProbDist.extendSupp {r q : ℕ} {Γ : Finset (Fin r → Fin q)}
    {μ : Γ → ℝ} (hμ : IsProbDist μ) : IsProbDist (Tensor.extendSupp Γ μ) :=
  isProbDist_iff.mpr ⟨Tensor.extendSupp_nonneg hμ.nonneg,
    (Tensor.sum_extendSupp Γ μ).trans hμ.sum_eq_one⟩
end ProbabilityTheory

namespace Tensor

section SupportEntropy

/-- The *support entropy* of `Γ : Finset (Fin r → Fin q)`: for `1 ≤ r`, the supremum over all
probability distributions `μ` on `Γ` of the minimum marginal Shannon entropy across the `r` modes
(and `0` when `r = 0`). -/
noncomputable def supportEntropy {r q : ℕ} (Γ : Finset (Fin r → Fin q)) : ℝ :=
  if hr : 1 ≤ r then
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    sSup {v : ℝ | ∃ μ : Γ → ℝ, IsProbDist μ ∧
      v = Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i))}
  else 0

/-- Definitional unfolding of `Tensor.supportEntropy`. -/
theorem supportEntropy_def {r q : ℕ} (Γ : Finset (Fin r → Fin q)) :
    supportEntropy Γ =
      if hr : 1 ≤ r then
        have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
        sSup {v : ℝ | ∃ μ : Γ → ℝ, IsProbDist μ ∧
          v = Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i))}
      else 0 := by rfl

/-- At `r = 0`, `Tensor.supportEntropy` vanishes. -/
@[simp] theorem supportEntropy_zero_mode {q : ℕ} (Γ : Finset (Fin 0 → Fin q)) :
    supportEntropy Γ = 0 := by simp [supportEntropy_def]

private lemma bddAbove_supportEntropy_set {r q : ℕ} (Γ : Finset (Fin r → Fin q)) (hr : 1 ≤ r) :
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    BddAbove {v : ℝ | ∃ μ : Γ → ℝ, IsProbDist μ ∧
      v = Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i))} := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  refine ⟨Real.log q, ?_⟩; rintro v ⟨μ, hμ, rfl⟩
  let i₀ : Fin r := Classical.arbitrary (Fin r)
  calc Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i))
      ≤ finiteShannonEntropy (marginal (extendSupp Γ μ) i₀) :=
        Finset.inf'_le _ (Finset.mem_univ i₀)
    _ ≤ Real.log (Fintype.card (Fin q)) :=
        finiteShannonEntropy_le_log_card (hμ.extendSupp.marginal i₀)
    _ = Real.log q := by simp

/-- When `Γ` is empty, `Tensor.supportEntropy Γ` vanishes. -/
theorem supportEntropy_eq_zero_of_empty {r q : ℕ} {Γ : Finset (Fin r → Fin q)}
    (hΓ : ¬ Γ.Nonempty) : supportEntropy Γ = 0 := by
  rw [supportEntropy_def]; split_ifs with hr
  · dsimp only; have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have hempty : {v : ℝ | ∃ μ : Γ → ℝ, IsProbDist μ ∧
        v = Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i))} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro μ hμ _; obtain ⟨x⟩ := hμ.nonempty; exact hΓ ⟨x.1, x.2⟩
    rw [hempty, Real.sSup_empty]
  · rfl

/-- The support entropy of the empty set is `0`. -/
@[simp] theorem supportEntropy_empty {r q : ℕ} :
    supportEntropy (∅ : Finset (Fin r → Fin q)) = 0 :=
  supportEntropy_eq_zero_of_empty Finset.not_nonempty_empty

/-- Every probability distribution `μ` on `Γ` gives a lower bound on `supportEntropy Γ`. -/
theorem le_supportEntropy_of_isProbDist {r q : ℕ} {Γ : Finset (Fin r → Fin q)} (hr : 1 ≤ r)
    {μ : Γ → ℝ} (hμ : IsProbDist μ) :
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i)) ≤
        supportEntropy Γ := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  rw [supportEntropy_def]; split_ifs
  exact le_csSup (bddAbove_supportEntropy_set Γ hr) ⟨μ, hμ, rfl⟩

/-- When `Γ` is nonempty and `1 ≤ r`, `Tensor.supportEntropy Γ` is attained by a probability
distribution on `Γ` (by compactness of `Convexity.StdSimplex ℝ Γ`). -/
theorem exists_isProbDist_supportEntropy_eq {r q : ℕ} {Γ : Finset (Fin r → Fin q)}
    (hΓ : Γ.Nonempty) (hr : 1 ≤ r) :
    ∃ μ : Γ → ℝ, IsProbDist μ ∧
      supportEntropy Γ =
        have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i)) := by
  classical
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  obtain ⟨α₀, hα₀⟩ := hΓ
  have hne : (Set.univ : Set (Convexity.StdSimplex ℝ Γ)).Nonempty :=
    ⟨Convexity.StdSimplex.single ⟨α₀, hα₀⟩, Set.mem_univ _⟩
  let g : Convexity.StdSimplex ℝ Γ → ℝ := fun t ↦
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ (t.weights : Γ → ℝ)) i))
  have hg_cont : Continuous g := by
    have hw : Continuous (fun t : Convexity.StdSimplex ℝ Γ ↦ (t.weights : Γ → ℝ)) :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Γ).continuous
    have hext : Continuous (fun μ : Γ → ℝ ↦ extendSupp Γ μ) := by
      refine continuous_pi fun α ↦ ?_
      by_cases hα : α ∈ Γ
      · simpa only [extendSupp_def, hα, dite_true] using continuous_apply (⟨α, hα⟩ : Γ)
      · simpa only [extendSupp_def, hα, dite_false] using continuous_const
    have hmarg : ∀ i : Fin r, Continuous (fun ν : (Fin r → Fin q) → ℝ ↦ marginal ν i) := fun i ↦
      continuous_pi fun a ↦ continuous_finsetSum _ fun α _ ↦ continuous_apply α
    have hent : ∀ i : Fin r, Continuous
        (fun t : Convexity.StdSimplex ℝ Γ ↦
          finiteShannonEntropy (marginal (extendSupp Γ (t.weights : Γ → ℝ)) i)) := fun i ↦ by
      have hcoord : Continuous (fun ν : Fin q → ℝ ↦ finiteShannonEntropy ν) := by
        simp_rw [finiteShannonEntropy_eq_sum_negMulLog]
        exact continuous_finsetSum _ fun a _ ↦ Real.continuous_negMulLog.comp (continuous_apply a)
      exact hcoord.comp ((hmarg i).comp (hext.comp hw))
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ hent i
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn hne hg_cont.continuousOn
  refine ⟨(t₀.weights : Γ → ℝ), isProbDist_weights t₀, ?_⟩
  rw [supportEntropy_def]; split_ifs
  refine le_antisymm ?_ (le_csSup (bddAbove_supportEntropy_set Γ hr)
    ⟨(t₀.weights : Γ → ℝ), isProbDist_weights t₀, rfl⟩)
  refine csSup_le ⟨g t₀, (t₀.weights : Γ → ℝ), isProbDist_weights t₀, rfl⟩ ?_
  rintro v ⟨μ, hμ, rfl⟩; obtain ⟨t, ht⟩ := isProbDist_iff_mem_stdSimplex.mp hμ
  have hle : g t ≤ g t₀ := ht₀ (Set.mem_univ t); simpa only [g, ht] using hle

/-- Support entropy is always nonnegative. -/
theorem supportEntropy_nonneg {r q : ℕ} (Γ : Finset (Fin r → Fin q)) :
    0 ≤ supportEntropy Γ := by
  by_cases hr : 1 ≤ r
  · by_cases hΓ : Γ.Nonempty
    · obtain ⟨μ, hμ, heq⟩ := exists_isProbDist_supportEntropy_eq hΓ hr
      have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr; rw [heq]
      exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
        finiteShannonEntropy_nonneg (hμ.extendSupp.marginal i)
    · rw [supportEntropy_eq_zero_of_empty hΓ]
  · rw [supportEntropy_def]; split_ifs; exact le_rfl

/-- Support entropy is bounded above by `Real.log q`. -/
theorem supportEntropy_le_log_card {r q : ℕ} (Γ : Finset (Fin r → Fin q)) :
    supportEntropy Γ ≤ Real.log q := by
  have hlog_nn : 0 ≤ Real.log q := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hq0))
  by_cases hr : 1 ≤ r
  · by_cases hΓ : Γ.Nonempty
    · obtain ⟨μ, hμ, heq⟩ := exists_isProbDist_supportEntropy_eq hΓ hr
      have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
      let i₀ : Fin r := Classical.arbitrary (Fin r); rw [heq]
      calc Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i))
          ≤ finiteShannonEntropy (marginal (extendSupp Γ μ) i₀) :=
            Finset.inf'_le _ (Finset.mem_univ i₀)
        _ ≤ Real.log (Fintype.card (Fin q)) :=
            finiteShannonEntropy_le_log_card (hμ.extendSupp.marginal i₀)
        _ = Real.log q := by simp
    · rw [supportEntropy_eq_zero_of_empty hΓ]; exact hlog_nn
  · rw [supportEntropy_def]; split_ifs; exact hlog_nn

/-- The support entropy of any singleton `{α}` vanishes. -/
@[simp] theorem supportEntropy_singleton {r q : ℕ} (α : Fin r → Fin q) :
    supportEntropy ({α} : Finset (Fin r → Fin q)) = 0 := by
  by_cases hr : 1 ≤ r
  · obtain ⟨μ, hμ, heq⟩ := exists_isProbDist_supportEntropy_eq (Finset.singleton_nonempty α) hr
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have hent_zero : ∀ i : Fin r,
        finiteShannonEntropy (marginal (extendSupp ({α} : Finset _) μ) i) = 0 := fun i ↦ by
      rw [show marginal (extendSupp ({α} : Finset _) μ) i = Pi.single (α i) (1 : ℝ) from by
        ext a; rw [marginal_extendSupp_eq]
        by_cases ha : α i = a
        · subst ha
          rw [Pi.single_eq_same, Finset.filter_true_of_mem fun x _ ↦ by
            rw [Finset.mem_singleton.mp x.2], hμ.sum_eq_one]
        · rw [Pi.single_eq_of_ne (Ne.symm ha)]
          exact Finset.sum_eq_zero fun x hx ↦
            absurd ((congrArg (fun f ↦ f i) (Finset.mem_singleton.mp x.2)).symm.trans
              (Finset.mem_filter.mp hx).2) ha]
      exact finiteShannonEntropy_pi_single (α i)
    rw [heq]; simp [hent_zero]
  · rw [supportEntropy_def]; simp [hr]

/-- For a nonempty support `Γ : Finset (Fin r → Fin q)` with `1 ≤ r` and `1 ≤ q`,
`supportEntropy Γ = Real.log q` if and only if `Γ` supports a probability distribution whose
marginals are all uniform. -/
theorem supportEntropy_eq_log_iff_exists_uniform_marginals {r q : ℕ}
    (Γ : Finset (Fin r → Fin q)) (hΓ : Γ.Nonempty) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    supportEntropy Γ = Real.log q ↔
      ∃ μ : Γ → ℝ, IsProbDist μ ∧ ∀ i a, marginal (extendSupp Γ μ) i a = (q : ℝ)⁻¹ := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hq_pos : 0 < q := hq
  constructor
  · intro heq
    obtain ⟨μ, hμ, hsupp⟩ := exists_isProbDist_supportEntropy_eq hΓ hr
    refine ⟨μ, hμ, fun i ↦ ?_⟩
    have hlog : finiteShannonEntropy (marginal (extendSupp Γ μ) i) =
        Real.log (Fintype.card (Fin q)) := by
      refine le_antisymm (finiteShannonEntropy_le_log_card (hμ.extendSupp.marginal i)) ?_
      have hinf : Real.log q ≤ finiteShannonEntropy (marginal (extendSupp Γ μ) i) := by
        rw [← heq, hsupp]; exact Finset.inf'_le _ (Finset.mem_univ i)
      simpa using hinf
    simpa using (finiteShannonEntropy_eq_log_card_iff (hμ.extendSupp.marginal i)).mp hlog
  · rintro ⟨μ, hμ, hunif⟩
    refine le_antisymm (supportEntropy_le_log_card Γ) ?_
    have hent : ∀ i : Fin r, finiteShannonEntropy (marginal (extendSupp Γ μ) i) = Real.log q :=
      fun i ↦ by
        simpa [hq_pos.ne'] using (finiteShannonEntropy_eq_log_card_iff
          (hμ.extendSupp.marginal i)).mpr (by simpa using hunif i)
    let i₀ : Fin r := Classical.arbitrary (Fin r)
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i)) = Real.log q :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq (hent i₀))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hent i).ge)
    exact hinf.symm.trans_le (le_supportEntropy_of_isProbDist hr hμ)

end SupportEntropy

/-! ### 3. Variational Gibbs Entropy Inequality -/

section GibbsVariational

/-- **Variational Gibbs entropy inequality**: for every probability distribution `ν` on a finite
type `α`, weight function `w : α → ℝ`, and `lam : ℝ`,
`finiteShannonEntropy ν ≤ Real.log (∑ a : α, Real.exp (lam * w a)) - lam * ∑ a : α, ν a * w a`. -/
theorem finiteShannonEntropy_le_log_sum_exp_sub {α : Type*} [Fintype α] {ν : α → ℝ}
    (hν : IsProbDist ν) (w : α → ℝ) (lam : ℝ) :
    finiteShannonEntropy ν ≤
      Real.log (∑ a : α, Real.exp (lam * w a)) - lam * ∑ a : α, ν a * w a := by
  have _ : Nonempty α := hν.nonempty
  set Z : ℝ := ∑ a : α, Real.exp (lam * w a)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let g : α → ℝ := fun a ↦ Real.exp (lam * w a) / Z
  have hg_sum : ∑ a : α, g a = 1 := by dsimp only [g]; rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hpt : ∀ a : α, -(ν a * Real.log (ν a)) ≤ -(ν a * Real.log (g a)) + (g a - ν a) := fun a ↦ by
    rcases eq_or_lt_of_le (hν.nonneg a) with ha0 | ha_pos
    · rw [← ha0]; simp only [zero_mul, neg_zero, sub_zero, zero_add]
      exact div_nonneg (Real.exp_pos _).le hZ_pos.le
    · have hg_pos : 0 < g a := div_pos (Real.exp_pos _) hZ_pos
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hg_pos ha_pos)) ha_pos.le
      rw [Real.log_div hg_pos.ne' ha_pos.ne', mul_sub, mul_sub, mul_one,
        mul_div_cancel₀ _ ha_pos.ne'] at hmul; linarith
  have hsum : finiteShannonEntropy ν ≤
      (∑ a : α, -(ν a * Real.log (g a))) + ∑ a : α, (g a - ν a) := by
    rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ hpt a
  have hdiff0 : ∑ a : α, (g a - ν a) = 0 := by
    rw [Finset.sum_sub_distrib, hg_sum, hν.sum_eq_one, sub_self]
  have hcross : ∑ a : α, -(ν a * Real.log (g a)) =
      Real.log Z - lam * ∑ a : α, ν a * w a := by
    have hterm : ∀ a : α, -(ν a * Real.log (g a)) =
        ν a * Real.log Z - lam * (ν a * w a) := fun a ↦ by
      dsimp only [g]; rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hν.sum_eq_one,
      one_mul]
  linarith

end GibbsVariational

/-! ### 4. Concrete Witnesses on `Fin 3 → Fin 2` -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 3 → Fin 2`: the binary diagonal support
`{0, 1}` (of cardinality `2`) coincides with `basisSupport` of the diagonal indicator over `ZMod 3`
in the standard basis, carries uniform marginals, and attains `supportEntropy = Real.log 2`. -/
theorem supportEntropy_diag_finThree_finTwo :
    let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
      fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
    let T : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if ∀ i, x i = x 0 then 1 else 0
    let Γ : Finset (Fin 3 → Fin 2) := {fun _ ↦ 0, fun _ ↦ 1}
    Nontrivial Γ ∧
    basisSupport B T = Γ ∧
    (∃ μ : Γ → ℝ, IsProbDist μ ∧ ∀ i a, marginal (extendSupp Γ μ) i a = (2 : ℝ)⁻¹) ∧
    supportEntropy Γ = Real.log 2 := by
  let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
    fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
  let T : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if ∀ i, x i = x 0 then 1 else 0
  let Γ : Finset (Fin 3 → Fin 2) := {fun _ ↦ 0, fun _ ↦ 1}
  have hne01 : (fun _ : Fin 3 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 3 ↦ (1 : Fin 2)) := fun h ↦ by
    have := congrFun h 0; simp at this
  have hnt : Nontrivial Γ :=
    ⟨⟨⟨fun _ ↦ 0, by simp [Γ]⟩, ⟨fun _ ↦ 1, by simp [Γ]⟩, fun h ↦ hne01 (congrArg Subtype.val h)⟩⟩
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hsupp : basisSupport B T = Γ := by
    ext α; rw [mem_basisSupport, basisCoeff_piBasisFun]
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton, T]
    refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp [h10]⟩
    have hall : ∀ i, α i = α 0 := by by_contra hnot; simp [hnot] at h
    by_cases h0 : α 0 = 0
    · left; funext i; exact (hall i).trans h0
    · have h1 : α 0 = 1 := by omega
      right; funext i; exact (hall i).trans h1
  let μ : Γ → ℝ := fun _ ↦ 1 / 2
  have hμ : IsProbDist μ := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_pair hne01]; norm_num⟩
  have hunif : ∀ i a, marginal (extendSupp Γ μ) i a = (2 : ℝ)⁻¹ := fun i a ↦ by
    rw [marginal_apply]
    fin_cases a
    · rw [Finset.sum_eq_single (fun _ ↦ 0)]
      · simp [Γ, μ]
      · intro α hα hne
        have h1 : α ≠ fun _ ↦ 1 := fun h ↦ by
          have := (Finset.mem_filter.mp hα).2; rw [h] at this; simp at this
        rw [extendSupp_of_notMem Γ μ (by simp [Γ, hne, h1])]
      · intro h; exfalso; apply h; simp
    · rw [Finset.sum_eq_single (fun _ ↦ 1)]
      · simp [Γ, μ]
      · intro α hα hne
        have h0 : α ≠ fun _ ↦ 0 := fun h ↦ by
          have := (Finset.mem_filter.mp hα).2; rw [h] at this; simp at this
        rw [extendSupp_of_notMem Γ μ (by simp [Γ, h0, hne])]
      · intro h; exfalso; apply h; simp
  have hent := (supportEntropy_eq_log_iff_exists_uniform_marginals Γ
    ⟨fun _ ↦ 0, by simp [Γ]⟩ (by omega) (by omega)).mpr ⟨μ, hμ, hunif⟩
  exact ⟨hnt, hsupp, ⟨μ, hμ, hunif⟩, by simpa using hent⟩

/-- Strict-inequality singleton witness on `Fin 3 → Fin 2`: `{![0, 0, 0]}` has vanishing support
entropy `0 < Real.log 2`. -/
theorem supportEntropy_singleton_finThree_finTwo :
    supportEntropy ({![0, 0, 0]} : Finset (Fin 3 → Fin 2)) = 0 ∧
    (0 : ℝ) < Real.log 2 ∧
    supportEntropy ({![0, 0, 0]} : Finset (Fin 3 → Fin 2)) < Real.log 2 := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨supportEntropy_singleton _, hlog, by simpa using hlog⟩

/-- Negative `[Nontrivial]` witness on `Fin 3 → Fin 2`: the `2`-element support
`Γ := {![0, 0, 0], ![0, 0, 1]}` fixes mode `0` to `0`, forcing `supportEntropy Γ = 0 < Real.log 2`
and ruling out uniform marginals. -/
theorem supportEntropy_pair_finThree_finTwo_lt_log :
    let Γ : Finset (Fin 3 → Fin 2) := {![0, 0, 0], ![0, 0, 1]}
    Nontrivial Γ ∧
    supportEntropy Γ = 0 ∧
    supportEntropy Γ < Real.log 2 ∧
    ¬ ∃ μ : Γ → ℝ, IsProbDist μ ∧ ∀ i a, marginal (extendSupp Γ μ) i a = (2 : ℝ)⁻¹ := by
  let Γ : Finset (Fin 3 → Fin 2) := {![0, 0, 0], ![0, 0, 1]}
  have hne : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have hnt : Nontrivial Γ :=
    ⟨⟨⟨![0, 0, 0], by simp [Γ]⟩, ⟨![0, 0, 1], by simp [Γ]⟩,
      fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hneΓ : Γ.Nonempty := ⟨![0, 0, 0], by simp [Γ]⟩
  obtain ⟨μ, hμ, heq⟩ := exists_isProbDist_supportEntropy_eq hneΓ (by omega)
  have hx0 : ∀ x : Γ, x.1 0 = 0 := fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> rfl
  have hm0 : marginal (extendSupp Γ μ) 0 0 = 1 := by
    rw [marginal_extendSupp_eq, Finset.filter_true_of_mem fun x _ ↦ hx0 x, hμ.sum_eq_one]
  have hm1 : marginal (extendSupp Γ μ) 0 1 = 0 := by
    rw [marginal_extendSupp_eq]
    exact Finset.sum_eq_zero fun x hx ↦
      absurd ((hx0 x).symm.trans (Finset.mem_filter.mp hx).2) (by decide)
  have hent0 : finiteShannonEntropy (marginal (extendSupp Γ μ) 0) = 0 := by
    rw [finiteShannonEntropy_def, Fin.sum_univ_two, hm0, hm1]; simp
  have hzero : supportEntropy Γ = 0 := le_antisymm
    (by rw [heq]; exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans_eq hent0)
    (supportEntropy_nonneg Γ)
  have hlt : supportEntropy Γ < Real.log 2 := hzero ▸ Real.log_pos one_lt_two
  have hno : ¬ ∃ ν : Γ → ℝ, IsProbDist ν ∧
      ∀ i a, marginal (extendSupp Γ ν) i a = (2 : ℝ)⁻¹ := fun hex ↦ by
    have heq2 := (supportEntropy_eq_log_iff_exists_uniform_marginals Γ hneΓ (by omega)
      (by omega)).mpr hex
    rw [Nat.cast_ofNat] at heq2; linarith
  exact ⟨hnt, hzero, hlt, hno⟩

end Witnesses

end Tensor
