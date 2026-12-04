module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# The Graded Golod–Shafarevich Inequality and Growth Theorem

This module develops the homogeneous grading on the finitely generated noncommutative free
associative algebra `FreeAlgebra k (Fin m)` and proves the graded Golod–Shafarevich dimension
inequality, rational growth bound, and non-vanishing criterion for quotients by homogeneous
two-sided ideals over an arbitrary field `k`.

## Overview

1. **Graded structure on `FreeAlgebra k (Fin m)` (`PaperLib.FreeAlgebra.grade`,
   `PaperLib.FreeAlgebra.proj`)**:
   Using the word basis `FreeAlgebra.basisFreeMonoid k (Fin m)`, we define the degree-`n`
   homogeneous submodule `PaperLib.FreeAlgebra.grade k m n`, prove
   `FiniteDimensional k (grade k m n)` and `Module.finrank k (grade k m n) = m ^ n`, establish
   the right-generator decomposition
   `grade k m (n + 1) = ⨆ i : Fin m, (grade k m n).map (LinearMap.mulRight k (ι k i))`, and define
   the homogeneous projections `PaperLib.FreeAlgebra.proj k m n` together with finite-degree
   decomposition, multiplicative convolution (`proj_mul_eq_sum`), triple-product projection
   (`proj_mul_homog_mul`), and homogeneous-ideal invariance
   (`mem_homogRelIdeal_iff_forall_proj_mem`).
2. **Graded Golod–Shafarevich inequality and growth theorem**:
   For any homogeneous relation family `f : κ → FreeAlgebra k (Fin m)` with degrees `d : κ → ℕ`
   (`∀ t, 2 ≤ d t` and finite degree fibers `{t | d t = j}` of cardinality `r j`), letting
   `I = TwoSidedIdeal.span (Set.range f)` and
   `b n = PaperLib.FreeAlgebra.homogQuotDim I n`, we prove:
   - the complement decomposition `PaperLib.FreeAlgebra.homogRelIdealPiece_le_sup_complement`
     of `I_n`;
   - `PaperLib.FreeAlgebra.homogQuotDim_zero_of_two_le` (`b 0 = 1`);
   - the Golod–Shafarevich inequality `PaperLib.FreeAlgebra.golodShafarevich_inequality`:
     `m * b (n - 1) ≤ b n + ∑ j ∈ Finset.Icc 2 n, r j * b (n - j)` for `n ≥ 1`;
   - the rational growth bound `PaperLib.FreeAlgebra.golodShafarevich_growth`: if `t : ℚ`
     satisfies `0 < t` and `∑ j ∈ Icc 2 n, r j * t ^ j ≤ m * t - 1` for all `n ≥ 1`, then
     `(b (n - 1) : ℚ) ≤ t * (b n : ℚ)` for all `n ≥ 1`;
   - the non-vanishing criterion `PaperLib.FreeAlgebra.one_le_homogQuotDim_of_golodShafarevich`:
     when moreover `t ≤ 1`, `1 ≤ b n` for all `n : ℕ`.

## Main declarations

- `PaperLib.FreeAlgebra.grade`, `PaperLib.FreeAlgebra.grade_def`,
  `PaperLib.FreeAlgebra.basisFreeMonoid_mem_grade`, `PaperLib.FreeAlgebra.one_mem_grade_zero`,
  `PaperLib.FreeAlgebra.ι_mem_grade_one`, `PaperLib.FreeAlgebra.mul_mem_grade`,
  `PaperLib.FreeAlgebra.finiteDimensional_grade`, `PaperLib.FreeAlgebra.finrank_grade`,
  `PaperLib.FreeAlgebra.grade_succ_eq_iSup_mulRight`.
- `PaperLib.FreeAlgebra.proj`, `PaperLib.FreeAlgebra.proj_def`,
  `PaperLib.FreeAlgebra.proj_basisFreeMonoid`, `PaperLib.FreeAlgebra.proj_mem_grade`,
  `PaperLib.FreeAlgebra.proj_eq_self_of_mem_grade`,
  `PaperLib.FreeAlgebra.proj_eq_zero_of_mem_grade_ne`,
  `PaperLib.FreeAlgebra.mem_grade_iff_proj_eq_self`, `PaperLib.FreeAlgebra.exists_sum_proj_eq`,
  `PaperLib.FreeAlgebra.exists_deg_bound_and_sum_proj`,
  `PaperLib.FreeAlgebra.eq_zero_iff_forall_proj_eq_zero`, `PaperLib.FreeAlgebra.proj_mul_eq_sum`,
  `PaperLib.FreeAlgebra.proj_mul_homog_mul`.
- `PaperLib.FreeAlgebra.homogRelIdealPiece`, `PaperLib.FreeAlgebra.homogRelIdealPiece_def`,
  `PaperLib.FreeAlgebra.mem_homogRelIdealPiece`,
  `PaperLib.FreeAlgebra.finiteDimensional_homogRelIdealPiece`, `PaperLib.FreeAlgebra.homogQuotDim`,
  `PaperLib.FreeAlgebra.homogQuotDim_def`,
  `PaperLib.FreeAlgebra.homogQuotDim_add_finrank_homogRelIdealPiece`,
  `PaperLib.FreeAlgebra.proj_mem_span_of_homog`,
  `PaperLib.FreeAlgebra.mem_homogRelIdeal_iff_forall_proj_mem`,
  `PaperLib.FreeAlgebra.homogRelIdealPiece_le_sup_complement`,
  `PaperLib.FreeAlgebra.homogQuotDim_zero_of_two_le`,
  `PaperLib.FreeAlgebra.golodShafarevich_inequality`,
  `PaperLib.FreeAlgebra.golodShafarevich_growth`,
  `PaperLib.FreeAlgebra.one_le_homogQuotDim_of_golodShafarevich`.
-/

public section

open scoped BigOperators

universe u

/-! ### 1. Graded Structure on `FreeAlgebra k (Fin m)` -/

namespace PaperLib.FreeAlgebra

open _root_.FreeAlgebra

section Grading

variable (k : Type u) [Field k] (m : ℕ)

/-- Equivalence between words of length `n` in `Fin m` and tuples `Fin n → Fin m`. -/
private def lengthWordEquiv (n : ℕ) :
    {w : FreeMonoid (Fin m) // w.toList.length = n} ≃ (Fin n → Fin m) where
  toFun w := fun i ↦ w.1.toList[i.1]'(w.2.symm ▸ i.2)
  invFun f := ⟨FreeMonoid.ofList (List.ofFn f), by simp⟩
  left_inv w := by
    apply Subtype.ext
    apply FreeMonoid.ext
    refine List.ext_getElem (by simp [w.2]) fun i hi₁ hi₂ ↦ ?_
    simp
  right_inv f := by
    ext i
    simp

/-- The degree-`n` homogeneous `k`-submodule of `FreeAlgebra k (Fin m)`, spanned by word basis
vectors of length `n`. -/
noncomputable def grade (n : ℕ) : Submodule k (FreeAlgebra k (Fin m)) :=
  Submodule.span k (FreeAlgebra.basisFreeMonoid k (Fin m) ''
    {w : FreeMonoid (Fin m) | w.toList.length = n})

theorem grade_def (n : ℕ) :
    grade k m n = Submodule.span k (FreeAlgebra.basisFreeMonoid k (Fin m) ''
      {w : FreeMonoid (Fin m) | w.toList.length = n}) := by
  rfl

/-- A word basis vector of length `n` belongs to `grade k m n`. -/
theorem basisFreeMonoid_mem_grade {n : ℕ} {w : FreeMonoid (Fin m)} (hw : w.toList.length = n) :
    basisFreeMonoid k (Fin m) w ∈ grade k m n :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- `1` belongs to `grade k m 0`. -/
theorem one_mem_grade_zero : (1 : FreeAlgebra k (Fin m)) ∈ grade k m 0 := by
  have h : basisFreeMonoid k (Fin m) (1 : FreeMonoid (Fin m)) = 1 := by
    rw [TauCeti.basisFreeMonoid_apply]
    simp
  rw [← h]
  exact basisFreeMonoid_mem_grade k m rfl

/-- Every generator `ι k i` belongs to `grade k m 1`. -/
theorem ι_mem_grade_one (i : Fin m) : ι k i ∈ grade k m 1 := by
  have h : basisFreeMonoid k (Fin m) (FreeMonoid.of i) = ι k i := by
    rw [TauCeti.basisFreeMonoid_apply]
    simp
  rw [← h]
  exact basisFreeMonoid_mem_grade k m rfl

/-- Product of two word basis vectors is the word basis vector of their concatenation. -/
private theorem basisFreeMonoid_mul (w₁ w₂ : FreeMonoid (Fin m)) :
    basisFreeMonoid k (Fin m) w₁ * basisFreeMonoid k (Fin m) w₂ =
      basisFreeMonoid k (Fin m) (w₁ * w₂) := by
  simp only [TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_mul, List.map_append,
    List.prod_append]

/-- Product of homogeneous elements in `grade k m a` and `grade k m b` lies in
`grade k m (a + b)`. -/
theorem mul_mem_grade {a b : ℕ} {x y : FreeAlgebra k (Fin m)}
    (hx : x ∈ grade k m a) (hy : y ∈ grade k m b) :
    x * y ∈ grade k m (a + b) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w₁, hw₁, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w₂, hw₂, rfl⟩ := hv
      rw [basisFreeMonoid_mul]
      exact basisFreeMonoid_mem_grade k m (by
        rw [FreeMonoid.toList_mul, List.length_append, hw₁, hw₂])
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

/-- The word basis of `grade k m n` indexed by words of length `n`. -/
private noncomputable def gradeBasis (n : ℕ) :
    Module.Basis {w : FreeMonoid (Fin m) // w.toList.length = n} k (grade k m n) :=
  (Module.Basis.span ((basisFreeMonoid k (Fin m)).linearIndependent.comp
    (Subtype.val : {w : FreeMonoid (Fin m) // w.toList.length = n} → FreeMonoid (Fin m))
    Subtype.val_injective)).map (LinearEquiv.ofEq _ _ (by
      rw [grade_def, Set.range_comp, Subtype.range_coe_subtype]))

/-- Every homogeneous component `grade k m n` is finite-dimensional over `k`. -/
instance finiteDimensional_grade (n : ℕ) : FiniteDimensional k (grade k m n) := by
  let hfin : Fintype {w : FreeMonoid (Fin m) // w.toList.length = n} :=
    Fintype.ofEquiv (Fin n → Fin m) (lengthWordEquiv m n).symm
  exact Module.Finite.of_basis (gradeBasis k m n)

/-- The `k`-dimension of the degree-`n` homogeneous component of `FreeAlgebra k (Fin m)` is
`m ^ n`. -/
@[simp]
theorem finrank_grade (n : ℕ) : Module.finrank k (grade k m n) = m ^ n := by
  let hfin : Fintype {w : FreeMonoid (Fin m) // w.toList.length = n} :=
    Fintype.ofEquiv (Fin n → Fin m) (lengthWordEquiv m n).symm
  rw [Module.finrank_eq_card_basis (gradeBasis k m n),
    Fintype.card_congr (lengthWordEquiv m n), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Right-generator decomposition of `grade k m (n + 1)`: every homogeneous element of degree
`n + 1` is a sum of right multiples of elements of `grade k m n` by the generators `ι k i`. -/
theorem grade_succ_eq_iSup_mulRight (n : ℕ) :
    grade k m (n + 1) =
      ⨆ i : Fin m, (grade k m n).map (LinearMap.mulRight k (ι k i)) := by
  refine le_antisymm ?_ ?_
  · rw [grade_def, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rcases w.toList.eq_nil_or_concat' with hnil | ⟨u, a, hua⟩
    · simp [hnil] at hw
    · have hw_eq : w = FreeMonoid.ofList u * FreeMonoid.of a := FreeMonoid.ext hua
      have hu_len : (FreeMonoid.ofList u).toList.length = n := by
        have hlen : u.length + 1 = n + 1 := by
          simpa [hua, List.length_append] using hw
        simpa [FreeMonoid.toList_ofList] using Nat.succ.inj hlen
      have hmul : basisFreeMonoid k (Fin m) w =
          basisFreeMonoid k (Fin m) (FreeMonoid.ofList u) * ι k a := by
        rw [hw_eq, ← basisFreeMonoid_mul]
        congr 1
        rw [TauCeti.basisFreeMonoid_apply]
        simp
      rw [SetLike.mem_coe, hmul]
      exact Submodule.mem_iSup_of_mem a
        ⟨basisFreeMonoid k (Fin m) (FreeMonoid.ofList u),
          basisFreeMonoid_mem_grade k m hu_len, rfl⟩
  · refine iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    exact mul_mem_grade k m hx (ι_mem_grade_one k m i)

/-- The `k`-linear homogeneous projection onto degree `n` in `FreeAlgebra k (Fin m)`. -/
noncomputable def proj (n : ℕ) : FreeAlgebra k (Fin m) →ₗ[k] FreeAlgebra k (Fin m) :=
  (basisFreeMonoid k (Fin m)).constr k fun w ↦
    if w.toList.length = n then basisFreeMonoid k (Fin m) w else 0

theorem proj_def (n : ℕ) :
    proj k m n = (basisFreeMonoid k (Fin m)).constr k fun w ↦
      if w.toList.length = n then basisFreeMonoid k (Fin m) w else 0 := by
  rfl

/-- Evaluation of `proj k m n` on a word basis vector `basisFreeMonoid k (Fin m) w`. -/
@[grind =]
theorem proj_basisFreeMonoid (n : ℕ) (w : FreeMonoid (Fin m)) :
    proj k m n (basisFreeMonoid k (Fin m) w) =
      if w.toList.length = n then basisFreeMonoid k (Fin m) w else 0 := by
  rw [proj_def, Module.Basis.constr_basis]

/-- Every image of `proj k m n` lies in `grade k m n`. -/
theorem proj_mem_grade (n : ℕ) (x : FreeAlgebra k (Fin m)) :
    proj k m n x ∈ grade k m n := by
  rw [← (basisFreeMonoid k (Fin m)).linearCombination_repr x,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  rw [map_smul, proj_basisFreeMonoid]
  split_ifs with hw
  · exact Submodule.smul_mem _ _ (basisFreeMonoid_mem_grade k m hw)
  · rw [smul_zero]; exact Submodule.zero_mem _

/-- `proj k m n` fixes elements of `grade k m n`. -/
theorem proj_eq_self_of_mem_grade {n : ℕ} {x : FreeAlgebra k (Fin m)} (hx : x ∈ grade k m n) :
    proj k m n x = x := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    have hw' : w.toList.length = n := hw
    rw [proj_basisFreeMonoid, ite_eq_left_iff]
    intro hne
    exact absurd hw' hne
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  | smul r _ _ ih => rw [map_smul, ih]

/-- `proj k m n` annihilates elements of `grade k m d` when `d ≠ n`. -/
theorem proj_eq_zero_of_mem_grade_ne {n d : ℕ} {x : FreeAlgebra k (Fin m)}
    (hx : x ∈ grade k m d) (hne : d ≠ n) :
    proj k m n x = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    have hw' : w.toList.length = d := hw
    rw [proj_basisFreeMonoid, ite_eq_right_iff]
    intro heq
    exact absurd (hw'.symm.trans heq) hne
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul r _ _ ih => rw [map_smul, ih, smul_zero]

/-- `proj k m n x` equals `x` if and only if `x ∈ grade k m n`. -/
theorem mem_grade_iff_proj_eq_self {n : ℕ} {x : FreeAlgebra k (Fin m)} :
    x ∈ grade k m n ↔ proj k m n x = x :=
  ⟨proj_eq_self_of_mem_grade k m, fun h ↦ h ▸ proj_mem_grade k m n x⟩

/-- Every element of `FreeAlgebra k (Fin m)` has a finite degree bound `N` above which all
homogeneous projections vanish, and equals the sum of its homogeneous components of degree `≤ N`. -/
theorem exists_deg_bound_and_sum_proj (x : FreeAlgebra k (Fin m)) :
    ∃ N : ℕ, (∀ j : ℕ, N < j → proj k m j x = 0) ∧
      ∑ j ∈ Finset.range (N + 1), proj k m j x = x := by
  classical
  let s := ((basisFreeMonoid k (Fin m)).repr x).support
  refine ⟨s.sup (fun w ↦ w.toList.length), ?_, ?_⟩
  · intro j hj
    rw [← (basisFreeMonoid k (Fin m)).linearCombination_repr x,
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [map_smul, proj_basisFreeMonoid]
    have hle : w.toList.length ≤ s.sup (fun u ↦ u.toList.length) :=
      Finset.le_sup (f := fun u : FreeMonoid (Fin m) ↦ u.toList.length) hw
    have hne : w.toList.length ≠ j := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  · conv_lhs =>
      rw [← (basisFreeMonoid k (Fin m)).linearCombination_repr x,
        Finsupp.linearCombination_apply, Finsupp.sum]
    conv_rhs =>
      rw [← (basisFreeMonoid k (Fin m)).linearCombination_repr x,
        Finsupp.linearCombination_apply, Finsupp.sum]
    simp_rw [map_sum, map_smul, proj_basisFreeMonoid]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hlt : w.toList.length < s.sup (fun u ↦ u.toList.length) + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun u : FreeMonoid (Fin m) ↦ u.toList.length) hw)
    rw [Finset.sum_eq_single w.toList.length]
    · simp
    · intro n _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot

/-- Every element of `FreeAlgebra k (Fin m)` equals the sum of its homogeneous components up to a
finite degree bound. -/
theorem exists_sum_proj_eq (x : FreeAlgebra k (Fin m)) :
    ∃ N : ℕ, ∑ n ∈ Finset.range N, proj k m n x = x := by
  obtain ⟨N, _, hsum⟩ := exists_deg_bound_and_sum_proj k m x
  exact ⟨N + 1, hsum⟩

/-- An element of `FreeAlgebra k (Fin m)` vanishes if and only if all of its homogeneous
projections vanish. -/
theorem eq_zero_iff_forall_proj_eq_zero (x : FreeAlgebra k (Fin m)) :
    x = 0 ↔ ∀ n : ℕ, proj k m n x = 0 := by
  refine ⟨fun h n ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_sum_proj_eq k m x
  rw [← hN]
  exact Finset.sum_eq_zero fun n _ ↦ h n

/-- Degree-`n` projection of a product is the convolution of the projections of the factors. -/
theorem proj_mul_eq_sum (n : ℕ) (x y : FreeAlgebra k (Fin m)) :
    proj k m n (x * y) =
      ∑ p ∈ Finset.antidiagonal n, proj k m p.1 x * proj k m p.2 y := by
  have hL : ∀ w₁ w₂ : FreeMonoid (Fin m),
      proj k m n (basisFreeMonoid k (Fin m) w₁ * basisFreeMonoid k (Fin m) w₂) =
        ∑ p ∈ Finset.antidiagonal n,
          proj k m p.1 (basisFreeMonoid k (Fin m) w₁) *
            proj k m p.2 (basisFreeMonoid k (Fin m) w₂) := by
    intro w₁ w₂
    rw [basisFreeMonoid_mul, proj_basisFreeMonoid, FreeMonoid.toList_mul, List.length_append]
    by_cases h : w₁.toList.length + w₂.toList.length = n
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne,
        Finset.sum_eq_single (w₁.toList.length, w₂.toList.length)]
      · rw [proj_basisFreeMonoid, proj_basisFreeMonoid,
          ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
          ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, basisFreeMonoid_mul]
      · intro p _ hne
        rw [proj_basisFreeMonoid, proj_basisFreeMonoid]
        by_cases h1 : w₁.toList.length = p.1
        · have h2 : w₂.toList.length ≠ p.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h1, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr h) hnot
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
      symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [proj_basisFreeMonoid, proj_basisFreeMonoid]
      by_cases h1 : w₁.toList.length = p.1
      · have h2 : w₂.toList.length ≠ p.2 := fun h2 ↦ h (by omega)
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h1, zero_mul]
  let lhs : FreeAlgebra k (Fin m) →ₗ[k] FreeAlgebra k (Fin m) →ₗ[k] FreeAlgebra k (Fin m) :=
    LinearMap.mk₂ k (fun a b ↦ proj k m n (a * b))
      (fun a₁ a₂ b ↦ by rw [add_mul, map_add])
      (fun r a b ↦ by rw [smul_mul_assoc, map_smul])
      (fun a b₁ b₂ ↦ by rw [mul_add, map_add])
      (fun r a b ↦ by rw [mul_smul_comm, map_smul])
  let rhs : FreeAlgebra k (Fin m) →ₗ[k] FreeAlgebra k (Fin m) →ₗ[k] FreeAlgebra k (Fin m) :=
    LinearMap.mk₂ k
      (fun a b ↦ ∑ p ∈ Finset.antidiagonal n, proj k m p.1 a * proj k m p.2 b)
      (fun a₁ a₂ b ↦ by simp_rw [map_add, add_mul, Finset.sum_add_distrib])
      (fun r a b ↦ by simp_rw [map_smul, smul_mul_assoc, ← Finset.smul_sum])
      (fun a b₁ b₂ ↦ by simp_rw [map_add, mul_add, Finset.sum_add_distrib])
      (fun r a b ↦ by simp_rw [map_smul, mul_smul_comm, ← Finset.smul_sum])
  have heq : lhs = rhs :=
    (basisFreeMonoid k (Fin m)).ext fun w₁ ↦
      (basisFreeMonoid k (Fin m)).ext fun w₂ ↦ hL w₁ w₂
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- Degree-`n` projection of a triple product `a * g * b` with `g ∈ grade k m d`. -/
theorem proj_mul_homog_mul {d : ℕ} {g : FreeAlgebra k (Fin m)}
    (hg : g ∈ grade k m d) (n : ℕ) (a b : FreeAlgebra k (Fin m)) :
    proj k m n (a * g * b) =
      if d ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - d), proj k m p.1 a * g * proj k m p.2 b
      else 0 := by
  rw [proj_mul_eq_sum]
  have h1 : ∀ q : ℕ × ℕ, proj k m q.1 (a * g) =
      if d ≤ q.1 then proj k m (q.1 - d) a * g else 0 := fun q ↦ by
    rw [proj_mul_eq_sum]
    by_cases hdq : d ≤ q.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdq h]
      rw [Finset.sum_eq_single (q.1 - d, d)]
      · rw [proj_eq_self_of_mem_grade k m hg]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        have hp2 : p.2 ≠ d := fun h2 ↦ hne (Prod.ext (by omega) h2)
        rw [proj_eq_zero_of_mem_grade_ne k m hg hp2.symm, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hdq)) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdq]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ d := by omega
      rw [proj_eq_zero_of_mem_grade_ne k m hg hp2.symm, mul_zero]
  simp_rw [h1]
  by_cases hdn : d ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdn h]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal n) (fun q ↦ d ≤ q.1)]
    have hzero : ∑ q ∈ (Finset.antidiagonal n).filter (fun q ↦ ¬ d ≤ q.1),
        (if d ≤ q.1 then proj k m (q.1 - d) a * g else 0) * proj k m q.2 b = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hnd : ¬ d ≤ q.1 := (Finset.mem_filter.mp hq).2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnd, zero_mul]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_nbij' (fun p ↦ (p.1 + d, p.2)) (fun q ↦ (q.1 - d, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, Nat.le_add_left d p.1⟩
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hq
      rw [Finset.mem_antidiagonal]
      omega
    · intro p _; exact Prod.ext (Nat.add_sub_cancel p.1 d) rfl
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact Prod.ext (Nat.sub_add_cancel hq.2) rfl
    · intro p _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left d p.1) h, Nat.add_sub_cancel]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    have hndq : ¬ d ≤ q.1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndq, zero_mul]

end Grading

/-! ### 2. The Graded Golod–Shafarevich Inequality and Growth Theorem -/

section GolodShafarevich

variable {k : Type u} [Field k] {m : ℕ}

/-- The degree-`n` homogeneous piece `I_n = grade k m n ⊓ I` of a two-sided ideal `I` in
`FreeAlgebra k (Fin m)`. -/
noncomputable def homogRelIdealPiece (I : TwoSidedIdeal (FreeAlgebra k (Fin m))) (n : ℕ) :
    Submodule k (FreeAlgebra k (Fin m)) :=
  grade k m n ⊓ I.asIdeal.restrictScalars k

theorem homogRelIdealPiece_def (I : TwoSidedIdeal (FreeAlgebra k (Fin m))) (n : ℕ) :
    homogRelIdealPiece (k := k) (m := m) I n = grade k m n ⊓ I.asIdeal.restrictScalars k := by
  rfl

/-- Membership characterization of `homogRelIdealPiece`. -/
@[simp, grind =]
theorem mem_homogRelIdealPiece {I : TwoSidedIdeal (FreeAlgebra k (Fin m))} {n : ℕ}
    {x : FreeAlgebra k (Fin m)} :
    x ∈ homogRelIdealPiece (k := k) (m := m) I n ↔ x ∈ grade k m n ∧ x ∈ I := by
  rw [homogRelIdealPiece_def, Submodule.mem_inf, Submodule.restrictScalars_mem,
    TwoSidedIdeal.mem_asIdeal]

/-- Every `homogRelIdealPiece I n` is finite-dimensional over `k`. -/
instance finiteDimensional_homogRelIdealPiece (I : TwoSidedIdeal (FreeAlgebra k (Fin m)))
    (n : ℕ) : FiniteDimensional k (homogRelIdealPiece (k := k) (m := m) I n) :=
  Submodule.finiteDimensional_inf_left _ _

/-- The `n`-th graded quotient dimension
`b n = finrank k (grade k m n ⧸ (homogRelIdealPiece I n).comap (grade k m n).subtype)`. -/
noncomputable def homogQuotDim (I : TwoSidedIdeal (FreeAlgebra k (Fin m))) (n : ℕ) : ℕ :=
  Module.finrank k (grade k m n ⧸
    (homogRelIdealPiece (k := k) (m := m) I n).comap (grade k m n).subtype)

theorem homogQuotDim_def (I : TwoSidedIdeal (FreeAlgebra k (Fin m))) (n : ℕ) :
    homogQuotDim (k := k) (m := m) I n =
      Module.finrank k (grade k m n ⧸
        (homogRelIdealPiece (k := k) (m := m) I n).comap (grade k m n).subtype) := by
  rfl

/-- Dimension identity `b n + finrank I_n = m ^ n`. -/
theorem homogQuotDim_add_finrank_homogRelIdealPiece
    (I : TwoSidedIdeal (FreeAlgebra k (Fin m))) (n : ℕ) :
    homogQuotDim (k := k) (m := m) I n +
      Module.finrank k (homogRelIdealPiece (k := k) (m := m) I n) = m ^ n := by
  have h := Submodule.finrank_quotient_add_finrank
    ((homogRelIdealPiece (k := k) (m := m) I n).comap (grade k m n).subtype)
  have hle : homogRelIdealPiece (k := k) (m := m) I n ≤ grade k m n := by
    rw [homogRelIdealPiece_def]
    exact inf_le_left
  have hcomap :
      Module.finrank k ((homogRelIdealPiece (k := k) (m := m) I n).comap (grade k m n).subtype) =
        Module.finrank k (homogRelIdealPiece (k := k) (m := m) I n) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr hle]
  rw [← homogQuotDim_def, hcomap, finrank_grade] at h
  exact h

/-- A two-sided ideal generated by homogeneous elements is closed under all degree projections
`proj k m n`. -/
theorem proj_mem_span_of_homog {κ : Type*} {f : κ → FreeAlgebra k (Fin m)} {d : κ → ℕ}
    (hf : ∀ t, f t ∈ grade k m (d t)) {x : FreeAlgebra k (Fin m)}
    (hx : x ∈ TwoSidedIdeal.span (Set.range f)) (n : ℕ) :
    proj k m n x ∈ TwoSidedIdeal.span (Set.range f) := by
  let I := TwoSidedIdeal.span (Set.range f)
  have hpred : ∀ z ∈ I, ∀ r, proj k m r z ∈ I := by
    intro z hz
    rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hz
    refine AddSubgroup.closure_induction (p := fun z _ ↦ ∀ r, proj k m r z ∈ I) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨_, ⟨a, -, _, ⟨t, rfl⟩, rfl⟩, b, -, rfl⟩ r
      rw [proj_mul_homog_mul k m (hf t)]
      split_ifs with h
      · refine sum_mem fun p _ ↦ ?_
        exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (TwoSidedIdeal.subset_span ⟨t, rfl⟩))
      · exact I.zero_mem
    · intro r; rw [map_zero]; exact I.zero_mem
    · intro _ _ _ _ ih₁ ih₂ r; rw [map_add]; exact I.add_mem (ih₁ r) (ih₂ r)
    · intro _ _ ih r; rw [map_neg]; exact I.neg_mem (ih r)
  exact hpred x hx n

/-- Homogeneous ideal characterization: an element `x` lies in a two-sided ideal generated by
homogeneous elements if and only if every homogeneous projection `proj k m n x` lies in it. -/
theorem mem_homogRelIdeal_iff_forall_proj_mem {κ : Type*} {f : κ → FreeAlgebra k (Fin m)}
    {d : κ → ℕ} (hf : ∀ t, f t ∈ grade k m (d t)) {x : FreeAlgebra k (Fin m)} :
    x ∈ TwoSidedIdeal.span (Set.range f) ↔
      ∀ n : ℕ, proj k m n x ∈ TwoSidedIdeal.span (Set.range f) := by
  refine ⟨fun hx n ↦ proj_mem_span_of_homog hf hx n, fun h ↦ ?_⟩
  obtain ⟨N, hsum⟩ := exists_sum_proj_eq k m x
  rw [← hsum]
  exact sum_mem fun n _ ↦ h n

/-- **Key ideal decomposition for the Golod–Shafarevich inequality**:
given a homogeneous relation family `f : κ → FreeAlgebra k (Fin m)` of degrees `d t ≥ 2`, let
`I = TwoSidedIdeal.span (Set.range f)`. For any family of `k`-complements `V r ≤ grade k m r`
satisfying `I_r ⊔ V r = grade k m r`, every degree-`n` element of `I` (`n ≥ 1`) lies in
`(⨆ i : Fin m, I_{n-1} * x_i) ⊔ (⨆_{t : d t ≤ n} V_{n - d t} * f t)`. -/
theorem homogRelIdealPiece_le_sup_complement {κ : Type*} {f : κ → FreeAlgebra k (Fin m)}
    {d : κ → ℕ} (hd : ∀ t, 2 ≤ d t) (hf : ∀ t, f t ∈ grade k m (d t))
    (V : ℕ → Submodule k (FreeAlgebra k (Fin m)))
    (hV_sup : ∀ r, homogRelIdealPiece (k := k) (m := m) (TwoSidedIdeal.span (Set.range f)) r ⊔
      V r = grade k m r)
    {n : ℕ} (hn : 1 ≤ n) :
    homogRelIdealPiece (k := k) (m := m) (TwoSidedIdeal.span (Set.range f)) n ≤
      (⨆ i : Fin m, (homogRelIdealPiece (k := k) (m := m) (TwoSidedIdeal.span (Set.range f))
        (n - 1)).map (LinearMap.mulRight k (FreeAlgebra.ι k i))) ⊔
      (⨆ t : {t : κ // d t ≤ n}, (V (n - d t.1)).map (LinearMap.mulRight k (f t.1))) := by
  let I := TwoSidedIdeal.span (Set.range f)
  let R₁ : Submodule k (FreeAlgebra k (Fin m)) :=
    ⨆ i : Fin m, (homogRelIdealPiece (k := k) (m := m) I (n - 1)).map
      (LinearMap.mulRight k (FreeAlgebra.ι k i))
  let R₂ : Submodule k (FreeAlgebra k (Fin m)) :=
    ⨆ t : {t : κ // d t ≤ n}, (V (n - d t.1)).map (LinearMap.mulRight k (f t.1))
  intro x hx
  rw [mem_homogRelIdealPiece] at hx
  have hproj : proj k m n x = x := proj_eq_self_of_mem_grade k m hx.1
  rw [← hproj]
  have hxI := hx.2
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hxI
  refine AddSubgroup.closure_induction (p := fun z _ ↦ proj k m n z ∈ R₁ ⊔ R₂) ?_ ?_ ?_ ?_ hxI
  · rintro _ ⟨_, ⟨a, -, _, ⟨t, rfl⟩, rfl⟩, b, -, rfl⟩
    rw [proj_mul_homog_mul k m (hf t)]
    split_ifs with hdn
    · refine Submodule.sum_mem _ fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · -- Case `deg b = 0`: split `proj a = u_I + u_V` and handle each piece.
        have hp1 : p.1 = n - d t := by omega
        have hpb : proj k m p.2 b ∈ grade k m 0 := hp2 ▸ proj_mem_grade k m p.2 b
        have hpb_scalar : ∃ c : k, c • (1 : FreeAlgebra k (Fin m)) = proj k m p.2 b := by
          have hspan : grade k m 0 = Submodule.span k {(1 : FreeAlgebra k (Fin m))} := by
            rw [grade_def]
            congr 1
            ext y
            simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨w, hw, rfl⟩
              have hw1 : w = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero hw)
              subst hw1
              rw [TauCeti.basisFreeMonoid_apply]; simp
            · rintro rfl
              exact ⟨1, rfl, by rw [TauCeti.basisFreeMonoid_apply]; simp⟩
          rw [hspan, Submodule.mem_span_singleton] at hpb
          exact hpb
        obtain ⟨c, hc⟩ := hpb_scalar
        rw [← hc, mul_smul_comm, mul_one]
        refine Submodule.smul_mem _ c ?_
        have hpa : proj k m p.1 a ∈ homogRelIdealPiece (k := k) (m := m) I (n - d t) ⊔
            V (n - d t) := by
          rw [hV_sup, ← hp1]
          exact proj_mem_grade k m p.1 a
        rw [Submodule.mem_sup] at hpa
        obtain ⟨uI, huI, uV, huV, hu_eq⟩ := hpa
        rw [← hu_eq, add_mul]
        refine Submodule.add_mem _ ?_ ?_
        · -- `uI * f t ∈ R₁`: write `f t ∈ grade k m (d t)` using right-generator decomposition.
          have hft_mem : f t ∈ ⨆ i : Fin m, (grade k m (d t - 1)).map
              (LinearMap.mulRight k (FreeAlgebra.ι k i)) := by
            have hd1 : d t = (d t - 1) + 1 := by have := hd t; omega
            rw [← grade_succ_eq_iSup_mulRight, ← hd1]
            exact hf t
          refine Submodule.mem_sup_left ?_
          refine Submodule.iSup_induction (fun i ↦
            (grade k m (d t - 1)).map (LinearMap.mulRight k (FreeAlgebra.ι k i)))
            (motive := fun z ↦ uI * z ∈ R₁) hft_mem ?_ ?_ ?_
          · intro i z hz
            obtain ⟨g, hg, rfl⟩ := hz
            rw [LinearMap.mulRight_apply, ← mul_assoc]
            refine Submodule.mem_iSup_of_mem i ⟨uI * g, ?_, rfl⟩
            rw [SetLike.mem_coe, mem_homogRelIdealPiece]
            rw [mem_homogRelIdealPiece] at huI
            have hdeg : (n - d t) + (d t - 1) = n - 1 := by have := hd t; omega
            exact ⟨hdeg ▸ mul_mem_grade k m huI.1 hg, I.mul_mem_right _ _ huI.2⟩
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro z₁ z₂ ih₁ ih₂; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
        · -- `uV * f t ∈ R₂`
          exact Submodule.mem_sup_right
            (Submodule.mem_iSup_of_mem ⟨t, hdn⟩ ⟨uV, huV, rfl⟩)
      · -- Case `deg b ≥ 1`: factor off the rightmost generator of `proj b` into `R₁`.
        have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero hp2
        have hpb_mem : proj k m p.2 b ∈ ⨆ i : Fin m, (grade k m (p.2 - 1)).map
            (LinearMap.mulRight k (FreeAlgebra.ι k i)) := by
          have hp2_eq : p.2 = (p.2 - 1) + 1 := by omega
          rw [← grade_succ_eq_iSup_mulRight, ← hp2_eq]
          exact proj_mem_grade k m p.2 b
        refine Submodule.mem_sup_left ?_
        refine Submodule.iSup_induction (fun i ↦
          (grade k m (p.2 - 1)).map (LinearMap.mulRight k (FreeAlgebra.ι k i)))
          (motive := fun z ↦ proj k m p.1 a * f t * z ∈ R₁) hpb_mem ?_ ?_ ?_
        · intro i z hz
          obtain ⟨g, hg, rfl⟩ := hz
          rw [LinearMap.mulRight_apply, ← mul_assoc]
          refine Submodule.mem_iSup_of_mem i ⟨proj k m p.1 a * f t * g, ?_, rfl⟩
          rw [SetLike.mem_coe, mem_homogRelIdealPiece]
          have hdeg : p.1 + d t + (p.2 - 1) = n - 1 := by omega
          refine ⟨hdeg ▸ mul_mem_grade k m (mul_mem_grade k m (proj_mem_grade k m p.1 a) (hf t)) hg,
            I.mul_mem_right _ _ (I.mul_mem_left _ _ (TwoSidedIdeal.subset_span ⟨t, rfl⟩))⟩
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro z₁ z₂ ih₁ ih₂; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    · exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ ih₁ ih₂; rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  · intro _ _ ih; rw [map_neg]; exact Submodule.neg_mem _ ih

/-- A finite supremum of finite-dimensional submodules is finite-dimensional. -/
private theorem finiteDimensional_iSup_finset {V : Type*} [AddCommGroup V] [Module k V]
    {α : Type*} (s : Finset α) (p : α → Submodule k V) [∀ a, FiniteDimensional k (p a)] :
    FiniteDimensional k (↥(⨆ a ∈ s, p a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ a ∈ (∅ : Finset α), p a) = ⊥ := by
      rw [eq_bot_iff]
      exact iSup₂_le fun _ ha ↦ absurd ha (Finset.notMem_empty _)
    rw [hbot]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    exact Submodule.finiteDimensional_sup (p a) (⨆ b ∈ s, p b)

/-- Subadditivity of `Module.finrank` over finite suprema of finite-dimensional submodules. -/
private theorem finrank_iSup_finset_le {V : Type*} [AddCommGroup V] [Module k V] {α : Type*}
    (s : Finset α) (p : α → Submodule k V) [∀ a, FiniteDimensional k (p a)] :
    Module.finrank k (↥(⨆ a ∈ s, p a)) ≤ ∑ a ∈ s, Module.finrank k (p a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ a ∈ (∅ : Finset α), p a) = ⊥ := by
      rw [eq_bot_iff]
      exact iSup₂_le fun _ ha ↦ absurd ha (Finset.notMem_empty _)
    rw [hbot, finrank_bot, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hfd : FiniteDimensional k (↥(⨆ b ∈ s, p b)) := finiteDimensional_iSup_finset s p
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ b ∈ s, p b)
    omega

/-- Subadditivity of `Module.finrank` over a `Fintype`-indexed supremum of finite-dimensional
submodules. -/
private theorem finrank_iSup_fintype_le {V : Type*} [AddCommGroup V] [Module k V] {α : Type*}
    [Fintype α] (p : α → Submodule k V) [∀ a, FiniteDimensional k (p a)] :
    Module.finrank k (↥(⨆ a : α, p a)) ≤ ∑ a : α, Module.finrank k (p a) := by
  have heq : (⨆ a : α, p a) = ⨆ a ∈ (Finset.univ : Finset α), p a := by
    simp only [Finset.mem_univ, iSup_pos]
  rw [heq]
  exact finrank_iSup_finset_le Finset.univ p

/-- In degree `0`, a two-sided ideal generated by homogeneous elements of degree `≥ 2` has trivial
degree-`0` intersection, so `homogQuotDim I 0 = 1`. -/
theorem homogQuotDim_zero_of_two_le {κ : Type*} {f : κ → FreeAlgebra k (Fin m)} {d : κ → ℕ}
    (hd : ∀ t, 2 ≤ d t) (hf : ∀ t, f t ∈ grade k m (d t)) :
    homogQuotDim (k := k) (m := m) (TwoSidedIdeal.span (Set.range f)) 0 = 1 := by
  let I := TwoSidedIdeal.span (Set.range f)
  have hI0 : homogRelIdealPiece (k := k) (m := m) I 0 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_homogRelIdealPiece] at hx
    have hproj : proj k m 0 x = x := proj_eq_self_of_mem_grade k m hx.1
    rw [Submodule.mem_bot, ← hproj]
    have hxI := hx.2
    rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hxI
    refine AddSubgroup.closure_induction (p := fun z _ ↦ proj k m 0 z = 0) ?_ ?_ ?_ ?_ hxI
    · rintro _ ⟨_, ⟨a, -, _, ⟨t, rfl⟩, rfl⟩, b, -, rfl⟩
      rw [proj_mul_homog_mul k m (hf t), ite_eq_right_iff]
      intro hle
      have := hd t
      omega
    · exact map_zero _
    · intro _ _ _ _ ih₁ ih₂; rw [map_add, ih₁, ih₂, add_zero]
    · intro _ _ ih; rw [map_neg, ih, neg_zero]
  have h := homogQuotDim_add_finrank_homogRelIdealPiece (k := k) (m := m) I 0
  rw [hI0, finrank_bot, add_zero, pow_zero] at h
  exact h

/-- **Graded Golod–Shafarevich dimension inequality**:
for any family of homogeneous relations `f : κ → FreeAlgebra k (Fin m)` of degrees `d t ≥ 2` with
finite degree fibers `{t | d t = j}` of cardinality `r j = Nat.card {t // d t = j}`, the graded
quotient dimensions `b n = homogQuotDim (TwoSidedIdeal.span (Set.range f)) n` satisfy
`m * b (n - 1) ≤ b n + ∑ j ∈ Finset.Icc 2 n, r j * b (n - j)` for every `n ≥ 1`. -/
theorem golodShafarevich_inequality {κ : Type*} {f : κ → FreeAlgebra k (Fin m)} {d : κ → ℕ}
    (hd : ∀ t, 2 ≤ d t) (hf : ∀ t, f t ∈ grade k m (d t))
    (hfin : ∀ j : ℕ, Set.Finite {t : κ | d t = j}) {n : ℕ} (hn : 1 ≤ n) :
    m * homogQuotDim (k := k) (m := m) (TwoSidedIdeal.span (Set.range f)) (n - 1) ≤
      homogQuotDim (k := k) (m := m) (TwoSidedIdeal.span (Set.range f)) n +
        ∑ j ∈ Finset.Icc 2 n,
          Nat.card {t : κ // d t = j} *
            homogQuotDim (k := k) (m := m) (TwoSidedIdeal.span (Set.range f)) (n - j) := by
  classical
  set I := TwoSidedIdeal.span (Set.range f)
  -- Choose a complement `V r ≤ grade k m r` of `I_r` inside `grade k m r` for each `r`.
  have hex : ∀ r : ℕ, ∃ V : Submodule k (FreeAlgebra k (Fin m)),
      homogRelIdealPiece (k := k) (m := m) I r ⊔ V = grade k m r ∧
      Module.finrank k V = homogQuotDim (k := k) (m := m) I r ∧
      FiniteDimensional k V := by
    intro r
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl
      ((homogRelIdealPiece (k := k) (m := m) I r).comap (grade k m r).subtype)
    refine ⟨W.map (grade k m r).subtype, ?_, ?_, inferInstance⟩
    · have h1 : ((homogRelIdealPiece (k := k) (m := m) I r).comap (grade k m r).subtype ⊔ W).map
          (grade k m r).subtype = (⊤ : Submodule k (grade k m r)).map (grade k m r).subtype :=
        congrArg (Submodule.map (grade k m r).subtype) hW.sup_eq_top
      have hle_piece : homogRelIdealPiece (k := k) (m := m) I r ≤ grade k m r := by
        rw [homogRelIdealPiece_def]
        exact inf_le_left
      rw [Submodule.map_sup, Submodule.map_comap_subtype, inf_eq_right.mpr hle_piece,
        Submodule.map_top, Submodule.range_subtype] at h1
      exact h1
    · rw [Submodule.finrank_map_subtype_eq]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        ((homogRelIdealPiece (k := k) (m := m) I r).comap (grade k m r).subtype) W
      rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
      have h2 := Submodule.finrank_quotient_add_finrank
        ((homogRelIdealPiece (k := k) (m := m) I r).comap (grade k m r).subtype)
      rw [homogQuotDim_def]
      omega
  choose V hV_sup hV_dim hV_fin using hex
  have hV_fd : ∀ r, FiniteDimensional k (V r) := hV_fin
  -- Apply the key ideal decomposition.
  have hle := homogRelIdealPiece_le_sup_complement hd hf V hV_sup hn
  -- Show `{t : κ // d t ≤ n}` is finite because each degree fiber `{t | d t = j}` is finite.
  have hfin_le : Set.Finite {t : κ | d t ≤ n} := by
    have hsub : {t : κ | d t ≤ n} ⊆ ⋃ j ∈ Finset.Icc 2 n, {t : κ | d t = j} := by
      intro t ht
      refine Set.mem_iUnion₂.mpr ⟨d t, Finset.mem_Icc.mpr ⟨hd t, ht⟩, rfl⟩
    exact ((Finset.Icc 2 n).finite_toSet.biUnion fun j _ ↦ hfin j).subset hsub
  let hft_le : Fintype {t : κ // d t ≤ n} := hfin_le.fintype
  -- Bound the finrank of `R₁ ⊔ R₂`.
  let R₁ : Submodule k (FreeAlgebra k (Fin m)) :=
    ⨆ i : Fin m, (homogRelIdealPiece (k := k) (m := m) I (n - 1)).map
      (LinearMap.mulRight k (FreeAlgebra.ι k i))
  let R₂ : Submodule k (FreeAlgebra k (Fin m)) :=
    ⨆ t : {t : κ // d t ≤ n}, (V (n - d t.1)).map (LinearMap.mulRight k (f t.1))
  have hfd_R₁ : FiniteDimensional k R₁ := by
    have heq : R₁ = ⨆ i ∈ (Finset.univ : Finset (Fin m)),
        (homogRelIdealPiece (k := k) (m := m) I (n - 1)).map
          (LinearMap.mulRight k (FreeAlgebra.ι k i)) := by
      simp only [R₁, Finset.mem_univ, iSup_pos]
    rw [heq]
    exact finiteDimensional_iSup_finset Finset.univ _
  have hfd_R₂ : FiniteDimensional k R₂ := by
    have heq : R₂ = ⨆ t ∈ (Finset.univ : Finset {t : κ // d t ≤ n}),
        (V (n - d t.1)).map (LinearMap.mulRight k (f t.1)) := by
      simp only [R₂, Finset.mem_univ, iSup_pos]
    rw [heq]
    exact finiteDimensional_iSup_finset Finset.univ _
  have hIn_le : Module.finrank k (homogRelIdealPiece (k := k) (m := m) I n) ≤
      Module.finrank k R₁ + Module.finrank k R₂ := by
    have h1 : Module.finrank k (homogRelIdealPiece (k := k) (m := m) I n) ≤
        Module.finrank k (↥(R₁ ⊔ R₂)) := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
    omega
  have hR₁_le : Module.finrank k R₁ ≤
      m * Module.finrank k (homogRelIdealPiece (k := k) (m := m) I (n - 1)) := by
    have h1 : Module.finrank k R₁ ≤ ∑ i : Fin m,
        Module.finrank k ((homogRelIdealPiece (k := k) (m := m) I (n - 1)).map
          (LinearMap.mulRight k (FreeAlgebra.ι k i))) :=
      finrank_iSup_fintype_le (k := k) _
    have h2 : ∑ i : Fin m,
        Module.finrank k ((homogRelIdealPiece (k := k) (m := m) I (n - 1)).map
          (LinearMap.mulRight k (FreeAlgebra.ι k i))) ≤
        ∑ _i : Fin m, Module.finrank k (homogRelIdealPiece (k := k) (m := m) I (n - 1)) :=
      Finset.sum_le_sum fun i _ ↦ Submodule.finrank_map_le _ _
    simpa [Finset.sum_const, smul_eq_mul] using h1.trans h2
  have hR₂_le : Module.finrank k R₂ ≤ ∑ j ∈ Finset.Icc 2 n,
      Nat.card {t : κ // d t = j} * homogQuotDim (k := k) (m := m) I (n - j) := by
    have h1 : Module.finrank k R₂ ≤ ∑ t : {t : κ // d t ≤ n},
        Module.finrank k ((V (n - d t.1)).map (LinearMap.mulRight k (f t.1))) :=
      finrank_iSup_fintype_le (k := k) _
    have h2 : ∑ t : {t : κ // d t ≤ n},
        Module.finrank k ((V (n - d t.1)).map (LinearMap.mulRight k (f t.1))) ≤
        ∑ t : {t : κ // d t ≤ n}, homogQuotDim (k := k) (m := m) I (n - d t.1) :=
      Finset.sum_le_sum fun t _ ↦ (Submodule.finrank_map_le _ _).trans (hV_dim _).le
    have h3 : ∑ t : {t : κ // d t ≤ n}, homogQuotDim (k := k) (m := m) I (n - d t.1) =
        ∑ j ∈ Finset.Icc 2 n,
          Nat.card {t : κ // d t = j} * homogQuotDim (k := k) (m := m) I (n - j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : {t : κ // d t ≤ n} ↦ d t.1)
        (t := Finset.Icc 2 n) (fun t _ ↦ Finset.mem_Icc.mpr ⟨hd t.1, t.2⟩)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
        Finset.sum_const, smul_eq_mul]
      congr 1
      have hhj := (Finset.mem_Icc.mp hj).2
      let hft_j : Fintype {t : κ // d t = j} := (hfin j).fintype
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun t ↦ ⟨t.1.1, (Finset.mem_filter.mp t.2).2⟩
          invFun := fun t ↦
            ⟨⟨t.1, le_of_eq_of_le t.2 hhj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
          left_inv := fun t ↦ by ext; rfl
          right_inv := fun t ↦ by ext; rfl }
    exact h1.trans (h2.trans h3.le)
  have hdim_n := homogQuotDim_add_finrank_homogRelIdealPiece (k := k) (m := m) I n
  have hdim_prev := homogQuotDim_add_finrank_homogRelIdealPiece (k := k) (m := m) I (n - 1)
  have hpow : m * m ^ (n - 1) = m ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hmul_prev : m * homogQuotDim (k := k) (m := m) I (n - 1) +
      m * Module.finrank k (homogRelIdealPiece (k := k) (m := m) I (n - 1)) = m ^ n := by
    rw [← mul_add, hdim_prev, hpow]
  omega

/-- **Golod–Shafarevich rational growth theorem**:
if `b : ℕ → ℕ` and `r : ℕ → ℕ` satisfy the Golod–Shafarevich recurrence
`m * b (n - 1) ≤ b n + ∑ j ∈ Finset.Icc 2 n, r j * b (n - j)` for all `n ≥ 1`, and `t : ℚ`
satisfies `0 < t` and
`∀ n ≥ 1, ∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * t ^ j ≤ (m : ℚ) * t - 1`, then
`(b (n - 1) : ℚ) ≤ t * (b n : ℚ)` for all `n ≥ 1`. -/
theorem golodShafarevich_growth {m : ℕ} {b r : ℕ → ℕ} {t : ℚ} (ht : 0 < t)
    (hrec : ∀ n, 1 ≤ n → m * b (n - 1) ≤ b n + ∑ j ∈ Finset.Icc 2 n, r j * b (n - j))
    (hser : ∀ n, 1 ≤ n → ∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * t ^ j ≤ (m : ℚ) * t - 1) :
    ∀ n, 1 ≤ n → (b (n - 1) : ℚ) ≤ t * (b n : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    -- From the IH, for every `2 ≤ j ≤ n`, `(b (n - j) : ℚ) ≤ t ^ (j - 1) * b (n - 1)`.
    have hstep : ∀ j, 2 ≤ j → j ≤ n → (b (n - j) : ℚ) ≤ t ^ (j - 1) * (b (n - 1) : ℚ) := by
      intro j hj hjn
      obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
      have hs1 : 1 ≤ s := by omega
      clear hj
      induction s with
      | zero => omega
      | succ s ihs =>
        by_cases hs : s = 0
        · subst hs
          simp only [zero_add, Nat.add_sub_cancel, pow_one]
          exact ih (n - 1) (by omega) (by omega)
        · have hprev : (b (n - (s + 1)) : ℚ) ≤ t ^ s * (b (n - 1) : ℚ) :=
            ihs (by omega) (by omega)
          have h1 : (b (n - (s + 2)) : ℚ) ≤ t * (b (n - (s + 1)) : ℚ) := by
            have := ih (n - (s + 1)) (by omega) (by omega)
            rwa [show n - (s + 1) - 1 = n - (s + 2) by omega] at this
          calc (b (n - (s + 2)) : ℚ) ≤ t * (b (n - (s + 1)) : ℚ) := h1
            _ ≤ t * (t ^ s * (b (n - 1) : ℚ)) :=
              mul_le_mul_of_nonneg_left hprev ht.le
            _ = t ^ (s + 1) * (b (n - 1) : ℚ) := by rw [← mul_assoc, pow_succ']
    have hrec_q : (m : ℚ) * (b (n - 1) : ℚ) ≤
        (b n : ℚ) + ∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * (b (n - j) : ℚ) := by
      exact_mod_cast hrec n hn
    have hsum_le : ∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * (b (n - j) : ℚ) ≤
        (∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * t ^ (j - 1)) * (b (n - 1) : ℚ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep j hj.1 hj.2) (Nat.cast_nonneg _)
    have hmul_t : t * ∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * t ^ (j - 1) =
        ∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * t ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcomb : ((m : ℚ) * t) * (b (n - 1) : ℚ) ≤
        t * (b n : ℚ) + (∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * t ^ j) * (b (n - 1) : ℚ) := by
      have h := mul_le_mul_of_nonneg_left (hrec_q.trans (add_le_add_right hsum_le (b n : ℚ))) ht.le
      rw [mul_add, ← mul_assoc, ← mul_assoc, hmul_t, mul_comm t (m : ℚ)] at h
      exact h
    have hser_mul : (∑ j ∈ Finset.Icc 2 n, (r j : ℚ) * t ^ j) * (b (n - 1) : ℚ) ≤
        ((m : ℚ) * t - 1) * (b (n - 1) : ℚ) :=
      mul_le_mul_of_nonneg_right (hser n hn) (Nat.cast_nonneg _)
    have hcomb2 : ((m : ℚ) * t) * (b (n - 1) : ℚ) ≤
        t * (b n : ℚ) + ((m : ℚ) * t - 1) * (b (n - 1) : ℚ) :=
      hcomb.trans (add_le_add_right hser_mul _)
    have hsub : ((m : ℚ) * t) * (b (n - 1) : ℚ) - ((m : ℚ) * t - 1) * (b (n - 1) : ℚ) =
        (b (n - 1) : ℚ) := by
      rw [← sub_mul, sub_sub_cancel, one_mul]
    rw [← hsub]
    exact sub_le_iff_le_add.mpr hcomb2

/-- **Golod–Shafarevich non-vanishing theorem**:
under the hypotheses of the graded Golod–Shafarevich inequality with `0 < t`, `t ≤ 1`, and
`∀ n ≥ 1, ∑ j ∈ Icc 2 n, r j * t ^ j ≤ m * t - 1`, every graded quotient dimension satisfies
`1 ≤ homogQuotDim (TwoSidedIdeal.span (Set.range f)) n` (in particular, the quotient is
infinite-dimensional). -/
theorem one_le_homogQuotDim_of_golodShafarevich {κ : Type*} {f : κ → FreeAlgebra k (Fin m)}
    {d : κ → ℕ} (hd : ∀ t, 2 ≤ d t) (hf : ∀ t, f t ∈ grade k m (d t))
    (hfin : ∀ j : ℕ, Set.Finite {t : κ | d t = j}) {t : ℚ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hser : ∀ n, 1 ≤ n →
      ∑ j ∈ Finset.Icc 2 n, (Nat.card {s : κ // d s = j} : ℚ) * t ^ j ≤ (m : ℚ) * t - 1) :
    ∀ n : ℕ, 1 ≤ homogQuotDim (k := k) (m := m) (TwoSidedIdeal.span (Set.range f)) n := by
  let b := homogQuotDim (k := k) (m := m) (TwoSidedIdeal.span (Set.range f))
  have hgrow : ∀ n, 1 ≤ n → (b (n - 1) : ℚ) ≤ t * (b n : ℚ) :=
    golodShafarevich_growth ht
      (fun n hn ↦ golodShafarevich_inequality hd hf hfin hn) hser
  have hb0 : b 0 = 1 := homogQuotDim_zero_of_two_le hd hf
  intro n
  induction n with
  | zero => exact hb0.ge
  | succ n ih =>
    have hstep : (b n : ℚ) ≤ t * (b (n + 1) : ℚ) := by
      simpa using hgrow (n + 1) (Nat.succ_pos n)
    have h1 : (1 : ℚ) ≤ (b n : ℚ) := by exact_mod_cast ih
    have h2 : (1 : ℚ) ≤ (b (n + 1) : ℚ) := by
      calc (1 : ℚ) ≤ (b n : ℚ) := h1
        _ ≤ t * (b (n + 1) : ℚ) := hstep
        _ ≤ 1 * (b (n + 1) : ℚ) := mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg _)
        _ = (b (n + 1) : ℚ) := one_mul _
    exact_mod_cast h2

end GolodShafarevich

end PaperLib.FreeAlgebra
