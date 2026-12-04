module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Geometry.Hyperbolic.KleinBall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Kernels of Hyperbolic Type

This module develops the theory of real continuous symmetric kernels of positive type,
conditionally negative type, and hyperbolic type on an arbitrary topological space `X`, together
with their strict variants, the associated visual kernels, the triangle inequality for
`Real.arcosh ∘ K`, the canonical hyperboloid model `cosh (dist p q)` over any real inner product
space, and the pointwise-convergence topology and closedness of the space of kernels of hyperbolic
type.

All results are proved under standard Lean axioms.

## Main declarations

- `PositiveDefinite.IsRealKernel`, `PositiveDefinite.IsPositiveTypeKernel`,
  `PositiveDefinite.isPositiveTypeKernel_iff_posSemidef`,
  `PositiveDefinite.IsStrictlyPositiveTypeKernel`: continuous real symmetric kernels, positive-type
  and strictly positive-type kernels, equivalence with `Matrix.PosSemidef`, and 2×2 Cauchy–Schwarz
  bounds.
- `PositiveDefinite.IsConditionallyNegativeTypeKernel`,
  `PositiveDefinite.IsStrictlyConditionallyNegativeTypeKernel`: continuous conditionally negative
  and strictly conditionally negative type kernels vanishing on the diagonal.
- `PositiveDefinite.visualKernel`, `PositiveDefinite.IsHyperbolicTypeKernel`,
  `PositiveDefinite.isHyperbolicTypeKernel_iff_visualKernel_isPositiveTypeKernel`,
  `PositiveDefinite.IsHyperbolicTypeKernel.one_le`,
  `PositiveDefinite.IsHyperbolicTypeKernel.arcosh_triangle`,
  `PositiveDefinite.IsStrictlyHyperbolicTypeKernel`: visual kernels, kernels of hyperbolic and
  strictly hyperbolic type, functorial pullback, and the hyperbolic cosine triangle inequality.
- `PositiveDefinite.isHyperbolicTypeKernel_cosh_dist_hyperboloid`: `fun p q ↦ Real.cosh (dist p q)`
  on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is a kernel of hyperbolic type for every
    real inner product space
  `E`.
- `PositiveDefinite.HyperbolicTypeKernel`, `PositiveDefinite.isClosed_setOf_forall_nonneg_eval`,
  `PositiveDefinite.isClosed_setOf_isHyperbolicTypeKernel`: the topological space of hyperbolic-type
  kernels equipped with the pointwise-convergence topology and closedness in the product topology.
- `PositiveDefinite.isHyperbolicTypeKernel_cosh_dist_real`,
  `PositiveDefinite.not_isHyperbolicTypeKernel_const_two`,
  `PositiveDefinite.not_isHyperbolicTypeKernel_discrete_delta`: concrete positive and negative
  examples.
-/

public section
open PaperLib.Geometry.Hyperbolic.Hyperboloid

open Filter Set Topology

namespace PositiveDefinite

/-! ### Private helpers -/

private lemma exists_injective_quadratic_eq {X : Type*} (K : X → X → ℝ) {n : ℕ}
    (x : Fin n → X) (c : Fin n → ℝ) :
    ∃ (m : ℕ) (y : Fin m → X) (d : Fin m → ℝ),
      Function.Injective y ∧
        (∑ k, d k = ∑ i, c i) ∧
        (∑ i, ∑ j, c i * c j * K (x i) (x j) = ∑ k, ∑ l, d k * d l * K (y k) (y l)) := by
  classical
  let s : Finset X := Finset.univ.image x
  let m : ℕ := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  let y : Fin m → X := fun k ↦ (e k).1
  let d : Fin m → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = y k), c i
  refine ⟨m, y, d, ?_, ?_, ?_⟩
  · intro k l hkl
    exact e.injective (Subtype.ext hkl)
  · have hpart :
        ∑ k : Fin m, d k =
          ∑ z ∈ s, ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z), c i := by
      dsimp only [d, y]
      rw [← Finset.sum_coe_sort s]
      exact Equiv.sum_comp e (fun z : s ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z.1), c i)
    rw [hpart]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
      c
  · have hinner : ∀ i : Fin n,
        ∑ j : Fin n, c i * c j * K (x i) (x j) =
          ∑ l : Fin m, c i * d l * K (x i) (y l) := by
      intro i
      have h1 :
          ∑ l : Fin m, c i * d l * K (x i) (y l) =
            ∑ z ∈ s, ∑ j ∈ Finset.univ.filter (fun j ↦ x j = z),
              c i * c j * K (x i) (x j) := by
        have hstep :
            ∀ l : Fin m,
              c i * d l * K (x i) (y l) =
                ∑ j ∈ Finset.univ.filter (fun j ↦ x j = y l),
                  c i * c j * K (x i) (x j) := by
          intro l
          dsimp only [d]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2]
        simp_rw [hstep]
        dsimp only [y]
        rw [← Finset.sum_coe_sort s]
        exact Equiv.sum_comp e
          (fun z : s ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ x j = z.1),
            c i * c j * K (x i) (x j))
      rw [h1]
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun j _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ j))
        (fun j ↦ c i * c j * K (x i) (x j))
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have houter : ∀ l : Fin m,
        ∑ i : Fin n, c i * d l * K (x i) (y l) =
          ∑ k : Fin m, d k * d l * K (y k) (y l) := by
      intro l
      have h1 :
          ∑ k : Fin m, d k * d l * K (y k) (y l) =
            ∑ z ∈ s, ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z),
              c i * d l * K (x i) (y l) := by
        have hstep :
            ∀ k : Fin m,
              d k * d l * K (y k) (y l) =
                ∑ i ∈ Finset.univ.filter (fun i ↦ x i = y k),
                  c i * d l * K (x i) (y l) := by
          intro k
          dsimp only [d]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        simp_rw [hstep]
        dsimp only [y]
        rw [← Finset.sum_coe_sort s]
        exact Equiv.sum_comp e
          (fun z : s ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z.1),
            c i * d l * K (x i) (y l))
      rw [h1]
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
        (fun i ↦ c i * d l * K (x i) (y l))
    simp_rw [houter]
    rw [Finset.sum_comm]

private lemma tendsto_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Real continuous symmetric kernels, positive type, and conditionally negative type -/

section RealAndPositiveType

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : X → X → ℝ}

/-- A real-valued kernel `K : X → X → ℝ` on a topological space `X` is a **real kernel** if it is
jointly continuous and symmetric. -/
def IsRealKernel (K : X → X → ℝ) : Prop :=
  Continuous (Function.uncurry K) ∧ ∀ x y, K x y = K y x

/-- Definitional unfolding of `PositiveDefinite.IsRealKernel`. -/
theorem isRealKernel_def (K : X → X → ℝ) :
    IsRealKernel K = (Continuous (Function.uncurry K) ∧ ∀ x y, K x y = K y x) := by rfl

/-- Characterization of `PositiveDefinite.IsRealKernel`. -/
@[grind =]
theorem isRealKernel_iff {K : X → X → ℝ} :
    IsRealKernel K ↔ Continuous (Function.uncurry K) ∧ ∀ x y, K x y = K y x := Iff.rfl

/-- A real kernel is jointly continuous. -/
theorem IsRealKernel.continuous (hK : IsRealKernel K) : Continuous (Function.uncurry K) := hK.1

/-- A real kernel is symmetric. -/
theorem IsRealKernel.symm (hK : IsRealKernel K) (x y : X) : K x y = K y x := hK.2 x y

/-- Fixing the first argument of a real kernel yields a continuous function. -/
theorem IsRealKernel.continuous_right (hK : IsRealKernel K) (x : X) :
    Continuous (fun y ↦ K x y) :=
  hK.1.comp (continuous_const.prodMk continuous_id)

/-- Fixing the second argument of a real kernel yields a continuous function. -/
theorem IsRealKernel.continuous_left (hK : IsRealKernel K) (y : X) :
    Continuous (fun x ↦ K x y) :=
  hK.1.comp (continuous_id.prodMk continuous_const)

/-- Constant kernels are real kernels. -/
theorem IsRealKernel.const (c : ℝ) : IsRealKernel (fun _ _ : X ↦ c) :=
  ⟨continuous_const, fun _ _ ↦ rfl⟩

/-- Pullback of a real kernel along a continuous map. -/
theorem IsRealKernel.comp {f : Y → X} (hK : IsRealKernel K) (hf : Continuous f) :
    IsRealKernel (fun x y ↦ K (f x) (f y)) :=
  ⟨hK.1.comp (hf.prodMap hf), fun x y ↦ hK.2 (f x) (f y)⟩

/-- A real kernel `K : X → X → ℝ` is of **positive type** if every finite quadratic form
`∑ i, ∑ j, c i * c j * K (x i) (x j)` is nonnegative. -/
def IsPositiveTypeKernel (K : X → X → ℝ) : Prop :=
  IsRealKernel K ∧
    ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j)

/-- Definitional unfolding of `PositiveDefinite.IsPositiveTypeKernel`. -/
theorem isPositiveTypeKernel_def (K : X → X → ℝ) :
    IsPositiveTypeKernel K =
      (IsRealKernel K ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j)) := by rfl

/-- Characterization of `PositiveDefinite.IsPositiveTypeKernel`. -/
@[grind =]
theorem isPositiveTypeKernel_iff {K : X → X → ℝ} :
    IsPositiveTypeKernel K ↔
      IsRealKernel K ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j) := Iff.rfl

/-- Every positive-type kernel is a real kernel. -/
theorem IsPositiveTypeKernel.isRealKernel (hK : IsPositiveTypeKernel K) : IsRealKernel K := hK.1

/-- Nonnegativity of finite quadratic forms indexed by `Fin n`. -/
theorem IsPositiveTypeKernel.fin_sum_nonneg (hK : IsPositiveTypeKernel K) {n : ℕ}
    (x : Fin n → X) (c : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j) :=
  hK.2 n x c

/-- Nonnegativity of finite quadratic forms over any `Fintype`. -/
theorem IsPositiveTypeKernel.sum_nonneg {ι : Type*} [Fintype ι] (hK : IsPositiveTypeKernel K)
    (x : ι → X) (c : ι → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := hK.2 (Fintype.card ι) (x ∘ e) (c ∘ e)
  refine h.trans_eq ?_
  calc
    ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
        c (e i) * c (e j) * K (x (e i)) (x (e j))
      = ∑ i : Fin (Fintype.card ι), ∑ j : ι, c (e i) * c j * K (x (e i)) (x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Equiv.sum_comp e (fun j ↦ c (e i) * c j * K (x (e i)) (x j))
    _ = ∑ i : ι, ∑ j : ι, c i * c j * K (x i) (x j) :=
          Equiv.sum_comp e (fun i ↦ ∑ j : ι, c i * c j * K (x i) (x j))

/-- A positive-type kernel is positive semidefinite as an `X × X` real matrix. -/
theorem IsPositiveTypeKernel.posSemidef (hK : IsPositiveTypeKernel K) : Matrix.PosSemidef K := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  refine ⟨fun a b ↦ by simpa using hK.1.2 a b, ?_⟩
  intro ι _ v c
  refine (hK.sum_nonneg v c).trans_eq ?_
  congr 1; ext i; congr 1; ext j
  simp [mul_comm, mul_left_comm]

/-- A real kernel is of positive type if and only if it is positive semidefinite in the sense of
`Matrix.PosSemidef`. -/
theorem isPositiveTypeKernel_iff_posSemidef :
    IsPositiveTypeKernel K ↔ IsRealKernel K ∧ Matrix.PosSemidef K := by
  refine ⟨fun hK ↦ ⟨hK.isRealKernel, hK.posSemidef⟩, fun ⟨hreal, hpsd⟩ ↦ ⟨hreal, ?_⟩⟩
  rw [TauCeti.posSemidef_iff_finite_sum] at hpsd
  intro n x c
  refine (hpsd.2 x c).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm, mul_left_comm]

/-- Diagonal entries of a positive-type kernel are nonnegative. -/
theorem IsPositiveTypeKernel.diag_nonneg (hK : IsPositiveTypeKernel K) (x : X) : 0 ≤ K x x := by
  have h := hK.2 1 (fun _ ↦ x) (fun _ ↦ 1)
  simpa using h

/-- The 2×2 Cauchy–Schwarz inequality `K x y ^ 2 ≤ K x x * K y y` for positive-type kernels. -/
theorem IsPositiveTypeKernel.sq_le_mul_diag (hK : IsPositiveTypeKernel K) (x y : X) :
    K x y ^ 2 ≤ K x x * K y y := by
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * K x x + 2 * a * b * K x y + b ^ 2 * K y y := by
    intro a b
    have h := hK.2 2 ![x, y] ![a, b]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [hK.1.2 y x] at h
    linarith
  by_cases hy : K y y = 0
  · have hlin : ∀ t : ℝ, 0 ≤ K x x + 2 * t * K x y := by
      intro t
      have h := hquad 1 t
      rw [hy] at h
      linarith
    have hzero : K x y = 0 := by
      by_contra hne
      have h := hlin (-(K x x + 1) / (2 * K x y))
      have hmul : 2 * (-(K x x + 1) / (2 * K x y)) * K x y = -(K x x + 1) := by
        field_simp [hne]
      linarith
    rw [hzero, hy]; norm_num
  · have hy_pos : 0 < K y y := lt_of_le_of_ne (hK.diag_nonneg y) (Ne.symm hy)
    have h := hquad (K y y) (-K x y)
    have hfac :
        K y y ^ 2 * K x x + 2 * K y y * (-K x y) * K x y + (-K x y) ^ 2 * K y y =
          K y y * (K x x * K y y - K x y ^ 2) := by ring
    rw [hfac] at h
    have hsub : 0 ≤ K x x * K y y - K x y ^ 2 := nonneg_of_mul_nonneg_right h hy_pos
    linarith

/-- Square-root form of the 2×2 Cauchy–Schwarz inequality for positive-type kernels. -/
theorem IsPositiveTypeKernel.abs_le_sqrt_mul_diag (hK : IsPositiveTypeKernel K) (x y : X) :
    |K x y| ≤ Real.sqrt (K x x * K y y) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hK.sq_le_mul_diag x y)

/-- Pullback of a positive-type kernel along a continuous map. -/
theorem IsPositiveTypeKernel.comp {f : Y → X} (hK : IsPositiveTypeKernel K) (hf : Continuous f) :
    IsPositiveTypeKernel (fun x y ↦ K (f x) (f y)) :=
  ⟨hK.1.comp hf, fun n x c ↦ hK.2 n (f ∘ x) c⟩

/-- A real kernel `K : X → X → ℝ` is of **strictly positive type** if every nonzero quadratic form
on distinct points is strictly positive. -/
def IsStrictlyPositiveTypeKernel (K : X → X → ℝ) : Prop :=
  IsRealKernel K ∧
    ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
      ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * K (x i) (x j)

/-- Definitional unfolding of `PositiveDefinite.IsStrictlyPositiveTypeKernel`. -/
theorem isStrictlyPositiveTypeKernel_def (K : X → X → ℝ) :
    IsStrictlyPositiveTypeKernel K =
      (IsRealKernel K ∧
        ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
          ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * K (x i) (x j)) := by rfl

/-- Characterization of `PositiveDefinite.IsStrictlyPositiveTypeKernel`. -/
@[grind =]
theorem isStrictlyPositiveTypeKernel_iff {K : X → X → ℝ} :
    IsStrictlyPositiveTypeKernel K ↔
      IsRealKernel K ∧
        ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
          ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * K (x i) (x j) := Iff.rfl

/-- Every strictly positive-type kernel is a real kernel. -/
theorem IsStrictlyPositiveTypeKernel.isRealKernel (hK : IsStrictlyPositiveTypeKernel K) :
    IsRealKernel K := hK.1

/-- Every strictly positive-type kernel is of positive type. -/
theorem IsStrictlyPositiveTypeKernel.isPositiveTypeKernel (hK : IsStrictlyPositiveTypeKernel K) :
    IsPositiveTypeKernel K := by
  refine ⟨hK.1, fun n x c ↦ ?_⟩
  rcases exists_injective_quadratic_eq K x c with ⟨m, y, d, hy, -, hsum⟩
  rw [hsum]
  by_cases hd : d = 0
  · simp [hd]
  · exact (hK.2 m y hy d hd).le

/-- Diagonal entries of a strictly positive-type kernel are strictly positive. -/
theorem IsStrictlyPositiveTypeKernel.diag_pos (hK : IsStrictlyPositiveTypeKernel K) (x : X) :
    0 < K x x := by
  have h := hK.2 1 (fun _ ↦ x) (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ 1)
    (fun h0 ↦ one_ne_zero (congr_fun h0 0))
  simpa using h

/-- A real kernel `K : X → X → ℝ` is of **conditionally negative type** if it vanishes on the
diagonal and satisfies `TauCeti.IsConditionallyNegDef K`. -/
def IsConditionallyNegativeTypeKernel (K : X → X → ℝ) : Prop :=
  IsRealKernel K ∧ (∀ x, K x x = 0) ∧ TauCeti.IsConditionallyNegDef K

/-- Definitional unfolding of `PositiveDefinite.IsConditionallyNegativeTypeKernel`. -/
theorem isConditionallyNegativeTypeKernel_def (K : X → X → ℝ) :
    IsConditionallyNegativeTypeKernel K =
      (IsRealKernel K ∧ (∀ x, K x x = 0) ∧ TauCeti.IsConditionallyNegDef K) := by rfl

/-- Characterization of `PositiveDefinite.IsConditionallyNegativeTypeKernel`. -/
@[grind =]
theorem isConditionallyNegativeTypeKernel_iff {K : X → X → ℝ} :
    IsConditionallyNegativeTypeKernel K ↔
      IsRealKernel K ∧ (∀ x, K x x = 0) ∧ TauCeti.IsConditionallyNegDef K := Iff.rfl

/-- Every conditionally negative-type kernel is a real kernel. -/
theorem IsConditionallyNegativeTypeKernel.isRealKernel
    (hK : IsConditionallyNegativeTypeKernel K) : IsRealKernel K := hK.1

/-- A conditionally negative-type kernel vanishes on the diagonal. -/
theorem IsConditionallyNegativeTypeKernel.diag_eq_zero
    (hK : IsConditionallyNegativeTypeKernel K) (x : X) : K x x = 0 := hK.2.1 x

/-- A conditionally negative-type kernel satisfies `TauCeti.IsConditionallyNegDef`. -/
theorem IsConditionallyNegativeTypeKernel.isConditionallyNegDef
    (hK : IsConditionallyNegativeTypeKernel K) : TauCeti.IsConditionallyNegDef K := hK.2.2

/-- A real kernel `K : X → X → ℝ` is of **strictly conditionally negative type** if it vanishes on
the diagonal and every nonzero zero-sum quadratic form on distinct points is strictly negative. -/
def IsStrictlyConditionallyNegativeTypeKernel (K : X → X → ℝ) : Prop :=
  IsRealKernel K ∧ (∀ x, K x x = 0) ∧
    ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
      ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * K (x i) (x j) < 0

/-- Definitional unfolding of `PositiveDefinite.IsStrictlyConditionallyNegativeTypeKernel`. -/
theorem isStrictlyConditionallyNegativeTypeKernel_def (K : X → X → ℝ) :
    IsStrictlyConditionallyNegativeTypeKernel K =
      (IsRealKernel K ∧ (∀ x, K x x = 0) ∧
        ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
          ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, c i = 0 →
            ∑ i, ∑ j, c i * c j * K (x i) (x j) < 0) := by rfl

/-- Characterization of `PositiveDefinite.IsStrictlyConditionallyNegativeTypeKernel`. -/
@[grind =]
theorem isStrictlyConditionallyNegativeTypeKernel_iff {K : X → X → ℝ} :
    IsStrictlyConditionallyNegativeTypeKernel K ↔
      IsRealKernel K ∧ (∀ x, K x x = 0) ∧
        ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
          ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, c i = 0 →
            ∑ i, ∑ j, c i * c j * K (x i) (x j) < 0 := Iff.rfl

/-- Every strictly conditionally negative-type kernel is a real kernel. -/
theorem IsStrictlyConditionallyNegativeTypeKernel.isRealKernel
    (hK : IsStrictlyConditionallyNegativeTypeKernel K) : IsRealKernel K := hK.1

/-- A strictly conditionally negative-type kernel vanishes on the diagonal. -/
theorem IsStrictlyConditionallyNegativeTypeKernel.diag_eq_zero
    (hK : IsStrictlyConditionallyNegativeTypeKernel K) (x : X) : K x x = 0 := hK.2.1 x

/-- Every strictly conditionally negative-type kernel is of conditionally negative type. -/
theorem IsStrictlyConditionallyNegativeTypeKernel.isConditionallyNegativeTypeKernel
    (hK : IsStrictlyConditionallyNegativeTypeKernel K) :
    IsConditionallyNegativeTypeKernel K := by
  refine ⟨hK.1, hK.2.1, TauCeti.isConditionallyNegDef_iff.mpr ⟨hK.1.2, ?_⟩⟩
  intro n x c hc
  rcases exists_injective_quadratic_eq K x c with ⟨m, y, d, hy, hd_sum, hsum⟩
  rw [hsum]
  by_cases hd : d = 0
  · simp [hd]
  · exact (hK.2.2 m y hy d hd (hd_sum.trans hc)).le

end RealAndPositiveType

/-! ### Visual kernel and kernels of hyperbolic type -/

section VisualAndHyperbolicType

variable {X Y : Type*}

/-- The **visual kernel** of `K` based at `x₀`: `(x, y) ↦ K x₀ x * K x₀ y - K x y`. -/
def visualKernel (K : X → X → ℝ) (x₀ x y : X) : ℝ :=
  K x₀ x * K x₀ y - K x y

/-- Definitional unfolding of `PositiveDefinite.visualKernel`. -/
theorem visualKernel_def (K : X → X → ℝ) (x₀ : X) :
    visualKernel K x₀ = fun x y ↦ K x₀ x * K x₀ y - K x y := by rfl

/-- Evaluation formula for `PositiveDefinite.visualKernel`. -/
@[simp, grind =]
theorem visualKernel_apply (K : X → X → ℝ) (x₀ x y : X) :
    visualKernel K x₀ x y = K x₀ x * K x₀ y - K x y := by rfl

/-- The visual kernel of a symmetric kernel is symmetric. -/
theorem visualKernel_comm {K : X → X → ℝ} (hsymm : ∀ a b, K a b = K b a) (x₀ x y : X) :
    visualKernel K x₀ x y = visualKernel K x₀ y x := by
  simp only [visualKernel_apply]
  rw [hsymm x y, mul_comm (K x₀ x)]

/-- When `K x₀ x₀ = 1`, the visual kernel vanishes when the left argument is `x₀`. -/
theorem visualKernel_self_left {K : X → X → ℝ} {x₀ : X} (hdiag : K x₀ x₀ = 1) (y : X) :
    visualKernel K x₀ x₀ y = 0 := by
  simp [visualKernel_apply, hdiag]

/-- When `K x₀ x₀ = 1` and `K x₀ x = K x x₀`, the visual kernel vanishes when the right argument
is `x₀`. -/
theorem visualKernel_self_right {K : X → X → ℝ} {x₀ x : X} (hdiag : K x₀ x₀ = 1)
    (hsymm : K x₀ x = K x x₀) : visualKernel K x₀ x x₀ = 0 := by
  rw [visualKernel_apply, hdiag, mul_one, hsymm, sub_self]

private lemma sum_visualKernel_eq (K : X → X → ℝ) (x₀ : X) {n : ℕ}
    (x : Fin n → X) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * visualKernel K x₀ (x i) (x j) =
      (∑ k, c k * K x₀ (x k)) ^ 2 - ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
  have hterm : ∀ i j : Fin n,
      c i * c j * visualKernel K x₀ (x i) (x j) =
        (c i * K x₀ (x i)) * (c j * K x₀ (x j)) - c i * c j * K (x i) (x j) := by
    intro i j
    simp only [visualKernel_apply]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  rw [sq, Finset.sum_mul_sum]

variable [TopologicalSpace X] [TopologicalSpace Y] {K : X → X → ℝ}

/-- The visual kernel of a real kernel is a real kernel. -/
theorem IsRealKernel.visualKernel (hK : IsRealKernel K) (x₀ : X) :
    IsRealKernel (visualKernel K x₀) := by
  refine ⟨?_, fun x y ↦ visualKernel_comm hK.2 x₀ x y⟩
  have h1 : Continuous (fun p : X × X ↦ K x₀ p.1) := (hK.continuous_right x₀).comp continuous_fst
  have h2 : Continuous (fun p : X × X ↦ K x₀ p.2) := (hK.continuous_right x₀).comp continuous_snd
  exact (h1.mul h2).sub hK.1

/-- A real kernel `K : X → X → ℝ` is of **hyperbolic type** if it is nonnegative, equals `1` on
the diagonal, and satisfies `∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ (∑ k, c k * K x₀ (x k)) ^ 2`
for every basepoint `x₀ : X` and finite weighted tuple `(x, c)`. -/
def IsHyperbolicTypeKernel (K : X → X → ℝ) : Prop :=
  IsRealKernel K ∧ (∀ x y, 0 ≤ K x y) ∧ (∀ x, K x x = 1) ∧
    ∀ (x₀ : X) (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ (∑ k, c k * K x₀ (x k)) ^ 2

/-- Definitional unfolding of `PositiveDefinite.IsHyperbolicTypeKernel`. -/
theorem isHyperbolicTypeKernel_def (K : X → X → ℝ) :
    IsHyperbolicTypeKernel K =
      (IsRealKernel K ∧ (∀ x y, 0 ≤ K x y) ∧ (∀ x, K x x = 1) ∧
        ∀ (x₀ : X) (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ (∑ k, c k * K x₀ (x k)) ^ 2) := by rfl

/-- Characterization of `PositiveDefinite.IsHyperbolicTypeKernel`. -/
@[grind =]
theorem isHyperbolicTypeKernel_iff {K : X → X → ℝ} :
    IsHyperbolicTypeKernel K ↔
      IsRealKernel K ∧ (∀ x y, 0 ≤ K x y) ∧ (∀ x, K x x = 1) ∧
        ∀ (x₀ : X) (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ (∑ k, c k * K x₀ (x k)) ^ 2 := Iff.rfl

/-- A kernel is of hyperbolic type if and only if it is a nonnegative real kernel equal to `1` on
the diagonal whose visual kernel at every basepoint is of positive type. -/
theorem isHyperbolicTypeKernel_iff_visualKernel_isPositiveTypeKernel :
    IsHyperbolicTypeKernel K ↔
      IsRealKernel K ∧ (∀ x y, 0 ≤ K x y) ∧ (∀ x, K x x = 1) ∧
        ∀ x₀ : X, IsPositiveTypeKernel (visualKernel K x₀) := by
  refine ⟨fun ⟨hreal, hnn, hdiag, hhyp⟩ ↦ ⟨hreal, hnn, hdiag, fun x₀ ↦ ⟨hreal.visualKernel x₀, ?_⟩⟩,
    fun ⟨hreal, hnn, hdiag, hvis⟩ ↦ ⟨hreal, hnn, hdiag, ?_⟩⟩
  · intro n x c
    rw [sum_visualKernel_eq]
    exact sub_nonneg.mpr (hhyp x₀ n x c)
  · intro x₀ n x c
    have h := (hvis x₀).2 n x c
    rw [sum_visualKernel_eq] at h
    exact sub_nonneg.mp h

/-- Every kernel of hyperbolic type is a real kernel. -/
theorem IsHyperbolicTypeKernel.isRealKernel (hK : IsHyperbolicTypeKernel K) :
    IsRealKernel K := hK.1

/-- Every kernel of hyperbolic type is jointly continuous. -/
theorem IsHyperbolicTypeKernel.continuous (hK : IsHyperbolicTypeKernel K) :
    Continuous (Function.uncurry K) := hK.1.1

/-- Every kernel of hyperbolic type is symmetric. -/
theorem IsHyperbolicTypeKernel.symm (hK : IsHyperbolicTypeKernel K) (x y : X) :
    K x y = K y x := hK.1.2 x y

/-- Every kernel of hyperbolic type is nonnegative. -/
theorem IsHyperbolicTypeKernel.nonneg (hK : IsHyperbolicTypeKernel K) (x y : X) :
    0 ≤ K x y := hK.2.1 x y

/-- Every kernel of hyperbolic type equals `1` on the diagonal. -/
theorem IsHyperbolicTypeKernel.diag_eq_one (hK : IsHyperbolicTypeKernel K) (x : X) :
    K x x = 1 := hK.2.2.1 x

/-- At every basepoint `x₀`, the visual kernel of a hyperbolic-type kernel is of positive type. -/
theorem IsHyperbolicTypeKernel.visualKernel_isPositiveTypeKernel
    (hK : IsHyperbolicTypeKernel K) (x₀ : X) : IsPositiveTypeKernel (visualKernel K x₀) :=
  (isHyperbolicTypeKernel_iff_visualKernel_isPositiveTypeKernel.mp hK).2.2.2 x₀

/-- At every basepoint `x₀`, the visual kernel of a hyperbolic-type kernel is positive
semidefinite. -/
theorem IsHyperbolicTypeKernel.visualKernel_posSemidef
    (hK : IsHyperbolicTypeKernel K) (x₀ : X) : Matrix.PosSemidef (visualKernel K x₀) :=
  (hK.visualKernel_isPositiveTypeKernel x₀).posSemidef

/-- Every kernel of hyperbolic type is bounded below by `1` everywhere. -/
theorem IsHyperbolicTypeKernel.one_le (hK : IsHyperbolicTypeKernel K) (x y : X) :
    1 ≤ K x y := by
  have h := hK.2.2.2 x 1 (fun _ ↦ y) (fun _ ↦ 1)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
    hK.diag_eq_one y] at h
  have hsq : (1 : ℝ) ^ 2 ≤ K x y ^ 2 := by simpa using h
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg zero_le_one, abs_of_nonneg (hK.nonneg x y)] at habs

/-- The constant kernel `1` is of hyperbolic type on every topological space. -/
theorem IsHyperbolicTypeKernel.const_one :
    IsHyperbolicTypeKernel (fun _ _ : X ↦ (1 : ℝ)) := by
  refine ⟨IsRealKernel.const 1, fun _ _ ↦ zero_le_one, fun _ ↦ rfl, fun _ n _ c ↦ ?_⟩
  have h : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (1 : ℝ) = (∑ k : Fin n, c k * 1) ^ 2 := by
    simp only [mul_one, sq, Finset.sum_mul_sum]
  exact h.le

/-- Pullback of a kernel of hyperbolic type along a continuous map. -/
theorem IsHyperbolicTypeKernel.comp {f : Y → X} (hK : IsHyperbolicTypeKernel K)
    (hf : Continuous f) : IsHyperbolicTypeKernel (fun x y ↦ K (f x) (f y)) :=
  ⟨hK.1.comp hf, fun x y ↦ hK.2.1 (f x) (f y), fun x ↦ hK.2.2.1 (f x),
    fun x₀ n x c ↦ hK.2.2.2 (f x₀) n (f ∘ x) c⟩

/-- **Hyperbolic triangle inequality**: for every kernel `K` of hyperbolic type, `Real.arcosh ∘ K`
satisfies the triangle inequality `arcosh (K x z) ≤ arcosh (K x y) + arcosh (K y z)`. -/
theorem IsHyperbolicTypeKernel.arcosh_triangle (hK : IsHyperbolicTypeKernel K) (x y z : X) :
    Real.arcosh (K x z) ≤ Real.arcosh (K x y) + Real.arcosh (K y z) := by
  set a := Real.arcosh (K x y)
  set b := Real.arcosh (K y z)
  set c := Real.arcosh (K x z)
  have ha0 : 0 ≤ a := Real.arcosh_nonneg (hK.one_le x y)
  have hb0 : 0 ≤ b := Real.arcosh_nonneg (hK.one_le y z)
  have hc0 : 0 ≤ c := Real.arcosh_nonneg (hK.one_le x z)
  have hca : Real.cosh a = K x y := Real.cosh_arcosh (hK.one_le x y)
  have hcb : Real.cosh b = K y z := Real.cosh_arcosh (hK.one_le y z)
  have hcc : Real.cosh c = K x z := Real.cosh_arcosh (hK.one_le x z)
  have hcs := (hK.visualKernel_isPositiveTypeKernel y).sq_le_mul_diag x z
  simp only [visualKernel_apply, hK.symm y x, hK.diag_eq_one x, hK.diag_eq_one z] at hcs
  rw [← hca, ← hcb, ← hcc] at hcs
  have hsa : Real.cosh a * Real.cosh a - 1 = Real.sinh a ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq a]
  have hsb : Real.cosh b * Real.cosh b - 1 = Real.sinh b ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq b]
  rw [hsa, hsb, ← mul_pow] at hcs
  have hsinh_nn : 0 ≤ Real.sinh a * Real.sinh b :=
    mul_nonneg (Real.sinh_nonneg_iff.mpr ha0) (Real.sinh_nonneg_iff.mpr hb0)
  have habs : |Real.cosh a * Real.cosh b - Real.cosh c| ≤ Real.sinh a * Real.sinh b := by
    simpa [abs_of_nonneg hsinh_nn] using sq_le_sq.mp hcs
  have hle : -(Real.sinh a * Real.sinh b) ≤ Real.cosh a * Real.cosh b - Real.cosh c :=
    (abs_le.mp habs).1
  have hcosh : Real.cosh c ≤ Real.cosh (a + b) := by
    rw [Real.cosh_add]; linarith
  simpa [abs_of_nonneg hc0, abs_of_nonneg (add_nonneg ha0 hb0)] using Real.cosh_le_cosh.mp hcosh

/-- Pointwise limits of kernels of hyperbolic type are of hyperbolic type whenever the limit is
jointly continuous. -/
theorem IsHyperbolicTypeKernel.of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {K : ι → X → X → ℝ} {L : X → X → ℝ}
    (hK : ∀ᶠ i in l, IsHyperbolicTypeKernel (K i))
    (hlim : ∀ x y : X, Tendsto (fun i ↦ K i x y) l (𝓝 (L x y)))
    (hcont : Continuous (Function.uncurry L)) :
    IsHyperbolicTypeKernel L := by
  refine ⟨⟨hcont, fun x y ↦ ?_⟩, fun x y ↦ ?_, fun x ↦ ?_, fun x₀ n x c ↦ ?_⟩
  · exact tendsto_nhds_unique (hlim x y)
      ((hlim y x).congr' (hK.mono fun i hi ↦ (hi.symm x y).symm))
  · exact ge_of_tendsto (hlim x y) (hK.mono fun i hi ↦ hi.nonneg x y)
  · exact tendsto_nhds_unique (hlim x x)
      (tendsto_const_nhds.congr' (hK.mono fun i hi ↦ (hi.diag_eq_one x).symm))
  · have hlhs :
        Tendsto (fun i ↦ ∑ a : Fin n, ∑ b : Fin n, c a * c b * K i (x a) (x b)) l
          (𝓝 (∑ a : Fin n, ∑ b : Fin n, c a * c b * L (x a) (x b))) :=
      tendsto_sum_real Finset.univ fun a _ ↦ tendsto_sum_real Finset.univ fun b _ ↦
        tendsto_const_nhds.mul (hlim (x a) (x b))
    have hrhs :
        Tendsto (fun i ↦ (∑ k : Fin n, c k * K i x₀ (x k)) ^ 2) l
          (𝓝 ((∑ k : Fin n, c k * L x₀ (x k)) ^ 2)) :=
      (tendsto_sum_real Finset.univ fun k _ ↦ tendsto_const_nhds.mul (hlim x₀ (x k))).pow 2
    exact le_of_tendsto_of_tendsto hlhs hrhs (hK.mono fun i hi ↦ hi.2.2.2 x₀ n x c)

/-- A kernel `K : X → X → ℝ` is of **strictly hyperbolic type** if it is of hyperbolic type and,
for every basepoint `x₀ : X`, the restriction of `visualKernel K x₀` to `{z : X // z ≠ x₀}` is of
strictly positive type. -/
def IsStrictlyHyperbolicTypeKernel (K : X → X → ℝ) : Prop :=
  IsHyperbolicTypeKernel K ∧
    ∀ x₀ : X, IsStrictlyPositiveTypeKernel
      (fun x y : {z : X // z ≠ x₀} ↦ visualKernel K x₀ x.1 y.1)

/-- Definitional unfolding of `PositiveDefinite.IsStrictlyHyperbolicTypeKernel`. -/
theorem isStrictlyHyperbolicTypeKernel_def (K : X → X → ℝ) :
    IsStrictlyHyperbolicTypeKernel K =
      (IsHyperbolicTypeKernel K ∧
        ∀ x₀ : X, IsStrictlyPositiveTypeKernel
          (fun x y : {z : X // z ≠ x₀} ↦ visualKernel K x₀ x.1 y.1)) := by rfl

/-- Characterization of `PositiveDefinite.IsStrictlyHyperbolicTypeKernel`. -/
@[grind =]
theorem isStrictlyHyperbolicTypeKernel_iff {K : X → X → ℝ} :
    IsStrictlyHyperbolicTypeKernel K ↔
      IsHyperbolicTypeKernel K ∧
        ∀ x₀ : X, IsStrictlyPositiveTypeKernel
          (fun x y : {z : X // z ≠ x₀} ↦ visualKernel K x₀ x.1 y.1) := Iff.rfl

/-- Every kernel of strictly hyperbolic type is of hyperbolic type. -/
theorem IsStrictlyHyperbolicTypeKernel.isHyperbolicTypeKernel
    (hK : IsStrictlyHyperbolicTypeKernel K) : IsHyperbolicTypeKernel K := hK.1

/-- For a strictly hyperbolic-type kernel, the restricted visual kernel at every basepoint is of
strictly positive type. -/
theorem IsStrictlyHyperbolicTypeKernel.visualKernel_isStrictlyPositiveTypeKernel
    (hK : IsStrictlyHyperbolicTypeKernel K) (x₀ : X) :
    IsStrictlyPositiveTypeKernel (fun x y : {z : X // z ≠ x₀} ↦ visualKernel K x₀ x.1 y.1) :=
  hK.2 x₀

/-- Off the diagonal, every kernel of strictly hyperbolic type is strictly greater than `1`. -/
theorem IsStrictlyHyperbolicTypeKernel.one_lt_of_ne (hK : IsStrictlyHyperbolicTypeKernel K)
    {x y : X} (hxy : x ≠ y) : 1 < K x y := by
  have hpos := (hK.2 x).diag_pos ⟨y, hxy.symm⟩
  simp only [visualKernel_apply, hK.1.diag_eq_one y] at hpos
  have hsq : (1 : ℝ) ^ 2 < K x y ^ 2 := by nlinarith
  have habs := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg zero_le_one, abs_of_nonneg (hK.1.nonneg x y)] at habs

end VisualAndHyperbolicType

/-! ### Canonical hyperboloid model -/

section HyperboloidModel

open TauCeti
open PaperLib.Geometry.Hyperbolic

/-- **Hyperboloid model theorem**: for every real inner product space `E`, the kernel
`(p, q) ↦ Real.cosh (dist p q)` on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is of
  hyperbolic type. -/
theorem isHyperbolicTypeKernel_cosh_dist_hyperboloid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsHyperbolicTypeKernel (fun p q : HyperboloidSpace E ↦ Real.cosh (dist p q)) := by
  rw [isHyperbolicTypeKernel_iff_visualKernel_isPositiveTypeKernel]
  have hreal : IsRealKernel (fun p q : HyperboloidSpace E ↦ Real.cosh (dist p q)) :=
    ⟨Real.continuous_cosh.comp continuous_dist, fun p q ↦ by simp [dist_comm]⟩
  refine ⟨hreal, fun p q ↦ (Real.cosh_pos _).le, fun p ↦ by simp, fun p₀ ↦ ?_⟩
  refine ⟨hreal.visualKernel p₀, fun n p c ↦ ?_⟩
  let r : hyperboloid E := p₀.toHyperboloid
  let v : Fin n → Hyperboloid.tangent r :=
    fun i ↦ Hyperboloid.tangentProjection r ((p i).toHyperboloid : ℝ × E)
  let w : Hyperboloid.tangent r := ∑ i : Fin n, c i • v i
  have hw : 0 ≤ lorentzForm (w : ℝ × E) w := Hyperboloid.lorentzForm_tangent_nonneg r w
  have hw_coe : (w : ℝ × E) = ∑ i : Fin n, c i • (v i : ℝ × E) := by
    simp [w]
  refine hw.trans_eq ?_
  rw [hw_coe, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hproj := Hyperboloid.lorentzForm_tangentProjection_apply r
    ((p i).toHyperboloid : ℝ × E) ((p j).toHyperboloid : ℝ × E)
  have hpi : lorentzForm (r : ℝ × E) (p i).toHyperboloid = -Real.cosh (dist p₀ (p i)) := by
    linarith [HyperboloidSpace.cosh_dist p₀ (p i)]
  have hpj : lorentzForm (r : ℝ × E) (p j).toHyperboloid = -Real.cosh (dist p₀ (p j)) := by
    linarith [HyperboloidSpace.cosh_dist p₀ (p j)]
  have hpij :
      lorentzForm ((p i).toHyperboloid : ℝ × E) (p j).toHyperboloid =
        -Real.cosh (dist (p i) (p j)) := by
    linarith [HyperboloidSpace.cosh_dist (p i) (p j)]
  dsimp only [v]
  rw [lorentzForm_comm, hproj, hpi, hpj, hpij, visualKernel_apply]
  ring

end HyperboloidModel

/-! ### Space of kernels of hyperbolic type and pointwise closedness -/

section SpaceAndClosedness

/-- The subtype of all kernels of hyperbolic type on a topological space `X`, equipped with the
topology of pointwise convergence. -/
@[expose] def HyperbolicTypeKernel (X : Type*) [TopologicalSpace X] : Type _ :=
  {K : X → X → ℝ // IsHyperbolicTypeKernel K}

/-- Definitional unfolding of `PositiveDefinite.HyperbolicTypeKernel`. -/
theorem hyperbolicTypeKernel_def (X : Type*) [TopologicalSpace X] :
    HyperbolicTypeKernel X = {K : X → X → ℝ // IsHyperbolicTypeKernel K} := by rfl

namespace HyperbolicTypeKernel

variable {X : Type*} [TopologicalSpace X]

/-- Coercion from a `HyperbolicTypeKernel X` to its underlying kernel `X → X → ℝ`. -/
instance instCoeFun : CoeFun (HyperbolicTypeKernel X) (fun _ ↦ X → X → ℝ) :=
  ⟨Subtype.val⟩

/-- Construct an element of `HyperbolicTypeKernel X` from a kernel and a proof that it is of
hyperbolic type. -/
def mk (K : X → X → ℝ) (hK : IsHyperbolicTypeKernel K) : HyperbolicTypeKernel X :=
  ⟨K, hK⟩

/-- Every element of `HyperbolicTypeKernel X` satisfies `IsHyperbolicTypeKernel`. -/
theorem isHyperbolicTypeKernel (K : HyperbolicTypeKernel X) :
    IsHyperbolicTypeKernel (K : X → X → ℝ) := K.2

/-- Coercing `HyperbolicTypeKernel.mk K hK` recovers `K`. -/
@[simp, grind =]
theorem coe_mk (K : X → X → ℝ) (hK : IsHyperbolicTypeKernel K) :
    ((mk K hK : HyperbolicTypeKernel X) : X → X → ℝ) = K := by rfl

/-- Evaluation of `HyperbolicTypeKernel.mk K hK`. -/
@[simp, grind =]
theorem mk_apply (K : X → X → ℝ) (hK : IsHyperbolicTypeKernel K) (x y : X) :
    mk K hK x y = K x y := by rfl

/-- Reinterpret `HyperbolicTypeKernel X` as `{K : X → X → ℝ // IsHyperbolicTypeKernel K}`. -/
def toSubtype : HyperbolicTypeKernel X ≃ {K : X → X → ℝ // IsHyperbolicTypeKernel K} :=
  Equiv.refl _

/-- Reinterpret `{K : X → X → ℝ // IsHyperbolicTypeKernel K}` as `HyperbolicTypeKernel X`. -/
def ofSubtype : {K : X → X → ℝ // IsHyperbolicTypeKernel K} ≃ HyperbolicTypeKernel X :=
  Equiv.refl _

/-- Definitional unfolding of `HyperbolicTypeKernel.toSubtype`. -/
theorem toSubtype_def :
    (toSubtype : HyperbolicTypeKernel X ≃ {K : X → X → ℝ // IsHyperbolicTypeKernel K}) =
      Equiv.refl _ := by rfl

/-- Definitional unfolding of `HyperbolicTypeKernel.ofSubtype`. -/
theorem ofSubtype_def :
    (ofSubtype : {K : X → X → ℝ // IsHyperbolicTypeKernel K} ≃ HyperbolicTypeKernel X) =
      Equiv.refl _ := by rfl

/-- Round-trip identity `toSubtype (ofSubtype K) = K`. -/
@[simp, grind =]
theorem toSubtype_ofSubtype (K : {K : X → X → ℝ // IsHyperbolicTypeKernel K}) :
    toSubtype (ofSubtype K) = K := by rfl

/-- Round-trip identity `ofSubtype (toSubtype K) = K`. -/
@[simp, grind =]
theorem ofSubtype_toSubtype (K : HyperbolicTypeKernel X) :
    ofSubtype (toSubtype K) = K := by rfl

/-- Coercion of `ofSubtype K` agrees with `K.1`. -/
@[simp, grind =]
theorem coe_ofSubtype (K : {K : X → X → ℝ // IsHyperbolicTypeKernel K}) :
    ((ofSubtype K : HyperbolicTypeKernel X) : X → X → ℝ) = K.1 := by rfl

/-- Underlying function of `toSubtype K` agrees with `(K : X → X → ℝ)`. -/
@[simp, grind =]
theorem val_toSubtype (K : HyperbolicTypeKernel X) :
    (toSubtype K).1 = (K : X → X → ℝ) := by rfl

/-- The pointwise-convergence (subtype of product) topology on `HyperbolicTypeKernel X`. -/
instance instTopologicalSpace : TopologicalSpace (HyperbolicTypeKernel X) :=
  TopologicalSpace.induced (fun K : HyperbolicTypeKernel X ↦ (K : X → X → ℝ)) inferInstance

/-- The coercion `HyperbolicTypeKernel X → (X → X → ℝ)` is a topological inducing map. -/
theorem isInducing_coe :
    IsInducing (fun K : HyperbolicTypeKernel X ↦ (K : X → X → ℝ)) := ⟨rfl⟩

/-- Convergence in `HyperbolicTypeKernel X` is equivalent to pointwise convergence. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {K : ι → HyperbolicTypeKernel X}
    {L : HyperbolicTypeKernel X} :
    Tendsto K l (𝓝 L) ↔ ∀ x y : X, Tendsto (fun i ↦ K i x y) l (𝓝 (L x y)) := by
  rw [isInducing_coe.tendsto_nhds_iff, tendsto_pi_nhds]
  refine forall_congr' fun x ↦ ?_
  exact tendsto_pi_nhds

/-- Extensionality for `HyperbolicTypeKernel X`. -/
@[ext]
theorem ext {K L : HyperbolicTypeKernel X} (h : ∀ x y, K x y = L x y) : K = L :=
  Subtype.ext (funext fun x ↦ funext fun y ↦ h x y)

/-- Lower bound `1 ≤ K x y` for elements of `HyperbolicTypeKernel X`. -/
theorem one_le (K : HyperbolicTypeKernel X) (x y : X) : 1 ≤ K x y :=
  K.isHyperbolicTypeKernel.one_le x y

/-- Diagonal normalization `K x x = 1` for elements of `HyperbolicTypeKernel X`. -/
theorem diag_eq_one (K : HyperbolicTypeKernel X) (x : X) : K x x = 1 :=
  K.isHyperbolicTypeKernel.diag_eq_one x

/-- Symmetry `K x y = K y x` for elements of `HyperbolicTypeKernel X`. -/
theorem symm (K : HyperbolicTypeKernel X) (x y : X) : K x y = K y x :=
  K.isHyperbolicTypeKernel.symm x y

/-- Joint continuity of elements of `HyperbolicTypeKernel X`. -/
theorem continuous (K : HyperbolicTypeKernel X) :
    Continuous (Function.uncurry (fun x y ↦ K x y)) :=
  K.isHyperbolicTypeKernel.continuous

/-- The constant kernel `1` as an element of `HyperbolicTypeKernel X`. -/
def constOne : HyperbolicTypeKernel X :=
  mk (fun _ _ ↦ 1) IsHyperbolicTypeKernel.const_one

/-- Definitional unfolding of `HyperbolicTypeKernel.constOne`. -/
theorem constOne_def :
    (constOne : HyperbolicTypeKernel X) = mk (fun _ _ ↦ 1) IsHyperbolicTypeKernel.const_one := by
  rfl

/-- Evaluation of `HyperbolicTypeKernel.constOne`. -/
@[simp, grind =]
theorem constOne_apply (x y : X) : (constOne : HyperbolicTypeKernel X) x y = 1 := by rfl

instance instInhabited : Inhabited (HyperbolicTypeKernel X) :=
  ⟨constOne⟩

end HyperbolicTypeKernel

/-- Any subset of `X → ℝ` defined by a family of non-strict continuous inequalities on finite
tuples of point evaluations is closed in the product topology. -/
theorem isClosed_setOf_forall_nonneg_eval {X ι : Type*} {n : ι → ℕ}
    (pts : ∀ i, Fin (n i) → X) (F : ∀ i, (Fin (n i) → ℝ) → ℝ)
    (hF : ∀ i, Continuous (F i)) :
    IsClosed {f : X → ℝ | ∀ i, 0 ≤ F i (fun k ↦ f (pts i k))} := by
  have hset :
      {f : X → ℝ | ∀ i, 0 ≤ F i (fun k ↦ f (pts i k))} =
        ⋂ i : ι, (fun f : X → ℝ ↦ F i (fun k ↦ f (pts i k))) ⁻¹' Ici 0 := by
    ext f
    simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_Ici.preimage ?_
  exact (hF i).comp (continuous_pi fun k ↦ continuous_apply (pts i k))

/-- On a discrete topological space `X`, the set of kernels of hyperbolic type is closed in
`X → X → ℝ` equipped with the product (pointwise-convergence) topology. -/
theorem isClosed_setOf_isHyperbolicTypeKernel {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] :
    IsClosed {K : X → X → ℝ | IsHyperbolicTypeKernel K} := by
  have heval : ∀ x y : X, Continuous (fun K : X → X → ℝ ↦ K x y) := fun x y ↦
    (continuous_apply y).comp (continuous_apply x)
  have hset :
      {K : X → X → ℝ | IsHyperbolicTypeKernel K} =
        (⋂ x : X, ⋂ y : X, {K : X → X → ℝ | K x y = K y x}) ∩
          (⋂ x : X, ⋂ y : X, {K : X → X → ℝ | 0 ≤ K x y}) ∩
          (⋂ x : X, {K : X → X → ℝ | K x x = 1}) ∩
          (⋂ x₀ : X, ⋂ n : ℕ, ⋂ x : Fin n → X, ⋂ c : Fin n → ℝ,
            {K : X → X → ℝ |
              ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ (∑ k, c k * K x₀ (x k)) ^ 2}) := by
    ext K
    simp only [mem_ofPred_eq, isHyperbolicTypeKernel_iff, isRealKernel_iff, mem_inter_iff,
      mem_iInter, continuous_of_discreteTopology, true_and]
    tauto
  rw [hset]
  refine (((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (heval x y) (heval y x)).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const (heval x y))).inter
    (isClosed_iInter fun x ↦
      isClosed_eq (heval x x) continuous_const)).inter ?_
  refine isClosed_iInter fun x₀ ↦ isClosed_iInter fun n ↦
    isClosed_iInter fun x ↦ isClosed_iInter fun c ↦ isClosed_le ?_ ?_
  · exact continuous_sum_real Finset.univ fun i _ ↦ continuous_sum_real Finset.univ fun j _ ↦
      continuous_const.mul (heval (x i) (x j))
  · exact (continuous_sum_real Finset.univ fun k _ ↦
      continuous_const.mul (heval x₀ (x k))).pow 2

end SpaceAndClosedness

/-! ### Concrete positive and negative witnesses -/

section ConcreteWitnesses

/-- The hyperbolic cosine distance kernel `(x, y) ↦ Real.cosh |x - y|` on `ℝ` is of hyperbolic
type. -/
theorem isHyperbolicTypeKernel_cosh_dist_real :
    IsHyperbolicTypeKernel (fun x y : ℝ ↦ Real.cosh |x - y|) := by
  rw [isHyperbolicTypeKernel_iff_visualKernel_isPositiveTypeKernel]
  have hreal : IsRealKernel (fun x y : ℝ ↦ Real.cosh |x - y|) := by
    refine ⟨?_, fun x y ↦ by simp [abs_sub_comm]⟩
    exact Real.continuous_cosh.comp (continuous_abs.comp (continuous_fst.sub continuous_snd))
  refine ⟨hreal, fun x y ↦ (Real.cosh_pos _).le, fun x ↦ by simp, fun x₀ ↦ ?_⟩
  refine ⟨hreal.visualKernel x₀, fun n x c ↦ ?_⟩
  have hvis : ∀ a b : ℝ,
      visualKernel (fun u v : ℝ ↦ Real.cosh |u - v|) x₀ a b =
        Real.sinh (x₀ - a) * Real.sinh (x₀ - b) := by
    intro a b
    simp only [visualKernel_apply, Real.cosh_abs]
    have hsub : Real.cosh (a - b) =
        Real.cosh (x₀ - b) * Real.cosh (x₀ - a) - Real.sinh (x₀ - b) * Real.sinh (x₀ - a) := by
      rw [← Real.cosh_sub]; congr 1; ring
    rw [hsub]
    ring
  simp_rw [hvis]
  have hsq :
      ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * (Real.sinh (x₀ - x i) * Real.sinh (x₀ - x j)) =
        (∑ i : Fin n, c i * Real.sinh (x₀ - x i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsq]
  exact sq_nonneg _

/-- The constant kernel `2` on `Bool` is not of hyperbolic type (it fails diagonal
normalization). -/
theorem not_isHyperbolicTypeKernel_const_two :
    ¬ IsHyperbolicTypeKernel (fun _ _ : Bool ↦ (2 : ℝ)) := by
  intro h
  have h1 := h.diag_eq_one false
  norm_num at h1

/-- The Kronecker delta kernel on `Bool` is symmetric, nonnegative, and `1` on the diagonal, yet
not of hyperbolic type (it fails `1 ≤ K x y`). -/
theorem not_isHyperbolicTypeKernel_discrete_delta :
    ¬ IsHyperbolicTypeKernel (fun x y : Bool ↦ if x = y then (1 : ℝ) else 0) := by
  intro h
  have h1 := h.one_le false true
  norm_num at h1

end ConcreteWitnesses

end PositiveDefinite
