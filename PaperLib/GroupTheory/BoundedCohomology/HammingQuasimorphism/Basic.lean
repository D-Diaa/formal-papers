module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.InformationTheory.Hamming

/-!
# Hamming Quasimorphisms, Diagonal Rank Isometries, and Torsion-Free Rational Separations

This module develops foundational infrastructure for Hamming-metric quasimorphisms from additive
groups into finite-support coordinate spaces `ι → Q`, connecting them to matrix rank metrics on
diagonal matrices, positive-characteristic / finite-exponent bounds, the open Kazhdan–Ziegler
rank-quasimorphism problem (`PaperLib.Matrix.KazhdanZieglerRankQuasimorphismAt`,
`PaperLib.Matrix.KazhdanZieglerRankQuasimorphism`), and rational separation of finite nonzero
subsets in torsion-free abelian groups via `ℚ ⊗[ℤ] Q`.

## Main declarations

* `PaperLib.Hamming.hammingDist_add_left`, `PaperLib.Hamming.hammingDist_add_right`,
  `PaperLib.Hamming.hammingNorm_nsmul_le`, `PaperLib.Hamming.hammingNorm_zsmul_le`,
  `PaperLib.Hamming.hammingNorm_zsmul_of_isAddTorsionFree`,
  `PaperLib.Hamming.hammingNorm_le_card_of_support_subset`: translation invariance, scaling bounds,
  torsion-free scaling invariance, and coordinate-support bounds for Hamming weight and distance.
* `PaperLib.Matrix.rank_diagonal_eq_hammingNorm`, `PaperLib.Matrix.rank_diagonal_eq_ncard`,
  `PaperLib.Matrix.rank_diagonal_sub_eq_hammingDist`,
  `PaperLib.Matrix.rank_diagonal_sub_eq_ncard`: rank-metric isometry formulas for diagonal matrices
  over a field.
* `PaperLib.Matrix.KazhdanZieglerRankQuasimorphismAt`,
  `PaperLib.Matrix.KazhdanZieglerRankQuasimorphism`,
  `PaperLib.Matrix.kazhdanZieglerRankQuasimorphismAt_of_le`,
  `PaperLib.Matrix.rank_sub_zsmul_one_eq_zero_of_rank_defect_le_zero`,
  `PaperLib.Matrix.exists_kazhdanZieglerRankQuasimorphismAt_zero`,
  `PaperLib.Matrix.kazhdanZieglerRankQuasimorphismAt_zero`,
  `PaperLib.Matrix.le_of_forall_rank_defect_le`,
  `PaperLib.Matrix.le_of_kazhdanZieglerRankQuasimorphismAt`: canonical `Prop` predicates for the
  open Kazhdan–Ziegler rank-quasimorphism problem together with defect monotonicity, explicit
  `C = 0` base case, and `c ≤ C` lower bounds.
* `PaperLib.AddGroup.IsHammingQuasimorphismWith`, `PaperLib.AddGroup.IsHammingHomApprox`:
  predicates for `c`-Hamming-quasimorphisms and `C`-homomorphism approximations, with `ncard` and
  `hammingNorm` characterizations, closure properties, coboundary estimates, the arbitrary-
  homomorphism lower-bound witness
  `PaperLib.AddGroup.exists_isHammingQuasimorphismWith_ncard_sub_hom_eq`, uniform `c ≤ C` lower
  bounds `PaperLib.AddGroup.le_of_forall_isHammingQuasimorphismWith_exists_homApprox`, and
  finite-exponent / positive-characteristic bounds.
* `PaperLib.AddCommGroup.ratTensorMk_injective`,
  `PaperLib.AddCommGroup.exists_addMonoidHom_rat_ne_zero`,
  `PaperLib.AddCommGroup.exists_addMonoidHom_rat_ne_zero_set`: injectivity of
  `q ↦ (1 : ℚ) ⊗ₜ[ℤ] q` and existence of additive homomorphisms `Q →+ ℚ` separating finite sets of
  nonzero elements in a torsion-free abelian group.

## References

* D. Kazhdan and T. Ziegler, *Approximate cohomology*, Selecta Math. (2017),
  `doi:10.1007/s00029-017-0335-5`.
* W. T. Gowers and O. Hatami, *Inverse and stability theorems for approximate representations of
  finite groups*, Sb. Math. (2017), `doi:10.1070/sm8872`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer (1996),
  `doi:10.1007/978-1-4419-8594-1`.
* S. Lang, *Algebra*, Springer (2002), `doi:10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib

namespace Hamming

section Support

variable {ι Q : Type*} [Fintype ι]

section AddGroup

variable [AddGroup Q] [DecidableEq Q]

/-- Left translation in an additive group preserves Hamming distance. -/
@[scoped simp]
theorem hammingDist_add_left (a x y : ι → Q) : hammingDist (a + x) (a + y) = hammingDist x y :=
  hammingDist_comp (fun i q ↦ a i + q) (fun i ↦ add_right_injective (a i))

/-- Right translation in an additive group preserves Hamming distance. -/
@[scoped simp]
theorem hammingDist_add_right (x y a : ι → Q) : hammingDist (x + a) (y + a) = hammingDist x y :=
  hammingDist_comp (fun i q ↦ q + a i) (fun i ↦ add_left_injective (a i))

/-- Integer scalar multiplication does not increase Hamming weight. -/
theorem hammingNorm_zsmul_le (k : ℤ) (x : ι → Q) : hammingNorm (k • x) ≤ hammingNorm x :=
  hammingNorm_comp_le_hammingNorm (fun _ q ↦ k • q) (fun _ ↦ zsmul_zero k)

end AddGroup

/-- Natural scalar multiplication in an additive monoid does not increase Hamming weight. -/
theorem hammingNorm_nsmul_le [AddMonoid Q] [DecidableEq Q] (n : ℕ) (x : ι → Q) :
    hammingNorm (n • x) ≤ hammingNorm x :=
  hammingNorm_comp_le_hammingNorm (fun _ q ↦ n • q) (fun _ ↦ nsmul_zero n)

/-- Nonzero integer scalar multiplication preserves Hamming weight over a torsion-free abelian
group. -/
theorem hammingNorm_zsmul_of_isAddTorsionFree [AddCommGroup Q] [IsAddTorsionFree Q] [DecidableEq Q]
    {k : ℤ} (hk : k ≠ 0) (x : ι → Q) : hammingNorm (k • x) = hammingNorm x :=
  hammingNorm_comp (fun _ q ↦ k • q)
    (fun _ _ _ h ↦ sub_eq_zero.mp ((IsAddTorsionFree.zsmul_eq_zero_iff_right hk).mp
      (by dsimp only at h; rw [smul_sub, h, sub_self])))
    (fun _ ↦ zsmul_zero k)

/-- If every nonzero coordinate of `x` belongs to `s`, then `hammingNorm x ≤ s.card`. -/
theorem hammingNorm_le_card_of_support_subset [Zero Q] [DecidableEq Q]
    {x : ι → Q} {s : Finset ι} (h : ∀ i, x i ≠ 0 → i ∈ s) :
    hammingNorm x ≤ s.card :=
  Finset.card_le_card fun i hi ↦ h i (by simpa using hi)

end Support

end Hamming

namespace Matrix

open _root_.Matrix

section DiagonalRank

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- The rank of a diagonal matrix over a field equals the Hamming weight of its diagonal. -/
theorem rank_diagonal_eq_hammingNorm [DecidableEq F] (w : ι → F) :
    (diagonal w).rank = hammingNorm w := by
  rw [rank_diagonal, hammingNorm, Fintype.card_subtype]

/-- The rank of a diagonal matrix over a field equals the cardinality of the support of its
diagonal, without requiring `[DecidableEq F]`. -/
theorem rank_diagonal_eq_ncard (w : ι → F) :
    (diagonal w).rank = (Function.support w).ncard := by
  classical
  rw [rank_diagonal_eq_hammingNorm, TauCeti.hammingNorm_eq_ncard_support]

/-- The rank of the difference of two diagonal matrices over a field equals the Hamming distance
between their diagonals. -/
theorem rank_diagonal_sub_eq_hammingDist [DecidableEq F] (u v : ι → F) :
    (diagonal u - diagonal v).rank = hammingDist u v := by
  rw [diagonal_sub, rank_diagonal_eq_hammingNorm]
  change hammingNorm (u - v) = hammingDist u v
  rw [TauCeti.hammingDist_eq_hammingNorm_sub]

/-- The rank of the difference of two diagonal matrices over a field equals the support
cardinality of their difference, without requiring `[DecidableEq F]`. -/
theorem rank_diagonal_sub_eq_ncard (u v : ι → F) :
    (diagonal u - diagonal v).rank = (Function.support (u - v)).ncard := by
  classical
  rw [rank_diagonal_sub_eq_hammingDist, hammingDist_comm, TauCeti.hammingDist_eq_ncard_support_sub]

end DiagonalRank

section KazhdanZiegler

/-- The **Kazhdan–Ziegler rank-quasimorphism problem** at defect bound `c : ℕ`: there exists a
uniform constant `C : ℕ` (independent of `n` and `f`) such that every `ℤ → Matrix (Fin n) (Fin n) ℂ`
whose additivity defect has rank at most `c` lies within rank distance `C` of `x ↦ x • g` for some
matrix `g`. -/
def KazhdanZieglerRankQuasimorphismAt (c : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (f : ℤ → Matrix (Fin n) (Fin n) ℂ),
    (∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ c) →
      ∃ g : Matrix (Fin n) (Fin n) ℂ, ∀ x : ℤ, (f x - x • g).rank ≤ C

/-- Definitional unfolding of `PaperLib.Matrix.KazhdanZieglerRankQuasimorphismAt`. -/
theorem kazhdanZieglerRankQuasimorphismAt_def (c : ℕ) :
    KazhdanZieglerRankQuasimorphismAt c =
      ∃ C : ℕ, ∀ (n : ℕ) (f : ℤ → Matrix (Fin n) (Fin n) ℂ),
        (∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ c) →
          ∃ g : Matrix (Fin n) (Fin n) ℂ, ∀ x : ℤ, (f x - x • g).rank ≤ C := propext Iff.rfl

/-- Characterization of `PaperLib.Matrix.KazhdanZieglerRankQuasimorphismAt c`. -/
theorem kazhdanZieglerRankQuasimorphismAt_iff {c : ℕ} :
    KazhdanZieglerRankQuasimorphismAt c ↔
      ∃ C : ℕ, ∀ (n : ℕ) (f : ℤ → Matrix (Fin n) (Fin n) ℂ),
        (∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ c) →
          ∃ g : Matrix (Fin n) (Fin n) ℂ, ∀ x : ℤ, (f x - x • g).rank ≤ C := Iff.rfl

/-- The **Kazhdan–Ziegler rank-quasimorphism problem** across all defect bounds `c : ℕ`. -/
def KazhdanZieglerRankQuasimorphism : Prop :=
  ∀ c : ℕ, KazhdanZieglerRankQuasimorphismAt c

/-- Definitional unfolding of `PaperLib.Matrix.KazhdanZieglerRankQuasimorphism`. -/
theorem kazhdanZieglerRankQuasimorphism_def :
    KazhdanZieglerRankQuasimorphism = ∀ c : ℕ, KazhdanZieglerRankQuasimorphismAt c :=
  propext Iff.rfl

/-- Characterization of `PaperLib.Matrix.KazhdanZieglerRankQuasimorphism`. -/
theorem kazhdanZieglerRankQuasimorphism_iff :
    KazhdanZieglerRankQuasimorphism ↔ ∀ c : ℕ, KazhdanZieglerRankQuasimorphismAt c := Iff.rfl

/-- Monotonicity of `PaperLib.Matrix.KazhdanZieglerRankQuasimorphismAt`: if the problem holds at
defect bound `c₂` and `c₁ ≤ c₂`, then it holds at defect bound `c₁`. -/
theorem kazhdanZieglerRankQuasimorphismAt_of_le {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (h : KazhdanZieglerRankQuasimorphismAt c₂) : KazhdanZieglerRankQuasimorphismAt c₁ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n f hf ↦ hC n f fun x y ↦ (hf x y).trans hc⟩

private lemma eq_zero_of_rank_le_zero {F : Type*} [Field F] {m k : Type*} [Fintype k]
    {A : Matrix m k F} (hA : A.rank ≤ 0) : A = 0 := by
  have hrank0 : A.rank = 0 := Nat.eq_zero_of_le_zero hA
  rw [rank_eq_finrank_span_cols] at hrank0
  have : Module.Finite F (Submodule.span F (Set.range A.col)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hbot := Submodule.finrank_eq_zero.mp hrank0
  ext i j
  have hcol : A.col j ∈ (⊥ : Submodule F (m → F)) :=
    hbot ▸ Submodule.subset_span ⟨j, rfl⟩
  rw [Submodule.mem_bot] at hcol
  exact congrFun hcol i

/-- Explicit `c = 0` rank-quasimorphism rigidity over any field `F`: every map
`f : ℤ → Matrix m k F` whose additivity defect has rank `0` everywhere satisfies
`(f x - x • f 1).rank = 0` for all `x : ℤ`. -/
theorem rank_sub_zsmul_one_eq_zero_of_rank_defect_le_zero {F : Type*} [Field F]
    {m k : Type*} [Fintype k] {f : ℤ → Matrix m k F}
    (hf : ∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ 0) (x : ℤ) :
    (f x - x • f 1).rank = 0 := by
  have hadd : ∀ a b : ℤ, f (a + b) = f a + f b := fun a b ↦ by
    have hzero := eq_zero_of_rank_le_zero (hf a b)
    rw [sub_sub, sub_eq_zero] at hzero
    exact hzero
  let h : ℤ →+ Matrix m k F :=
    { toFun := f
      map_zero' := by
        have h0 : f 0 + 0 = f 0 + f 0 := by simpa using hadd 0 0
        exact (add_left_cancel h0).symm
      map_add' := hadd }
  have hx : f x = x • f 1 := by
    calc f x = h (x • 1) := by rw [smul_eq_mul, mul_one]; rfl
      _ = x • f 1 := h.map_zsmul x 1
  rw [hx, sub_self, rank_zero]

/-- Explicit `C = 0` solution of `PaperLib.Matrix.KazhdanZieglerRankQuasimorphismAt 0`: every
`0`-rank-quasimorphism `ℤ → Matrix (Fin n) (Fin n) ℂ` lies within rank distance `C = 0` of
`x ↦ x • g` (with `g = f 1`). -/
theorem exists_kazhdanZieglerRankQuasimorphismAt_zero :
    ∃ C : ℕ,
      (∀ (n : ℕ) (f : ℤ → Matrix (Fin n) (Fin n) ℂ),
        (∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ 0) →
          ∃ g : Matrix (Fin n) (Fin n) ℂ, ∀ x : ℤ, (f x - x • g).rank ≤ C) ∧
      C = 0 := by
  refine ⟨0, fun n f hf ↦ ⟨f 1, fun x ↦ ?_⟩, rfl⟩
  rw [rank_sub_zsmul_one_eq_zero_of_rank_defect_le_zero hf x]

/-- Unconditional base case `c = 0` of `PaperLib.Matrix.KazhdanZieglerRankQuasimorphismAt`: every
zero-defect rank-quasimorphism is an exact additive homomorphism `x ↦ x • f 1` (`C = 0`). -/
theorem kazhdanZieglerRankQuasimorphismAt_zero : KazhdanZieglerRankQuasimorphismAt 0 := by
  obtain ⟨C, hC, _⟩ := exists_kazhdanZieglerRankQuasimorphismAt_zero
  exact ⟨C, hC⟩

end KazhdanZiegler

end Matrix

namespace AddGroup

/-- A map `f : A → ι → Q` is a `c`-Hamming-quasimorphism if for all `x, y : A`, the coboundary
`f (x + y) - f x - f y` is nonzero on at most `c` coordinates. -/
def IsHammingQuasimorphismWith {ι A Q : Type*} [Finite ι] [Add A] [AddCommGroup Q]
    (c : ℕ) (f : A → ι → Q) : Prop :=
  let _ := ‹Finite ι›
  ∀ x y : A, (Function.support (f (x + y) - f x - f y)).ncard ≤ c

/-- An additive homomorphism `h : A →+ ι → Q` is a `C`-approximation of `f : A → ι → Q` if
`f x` and `h x` differ on at most `C` coordinates for every `x : A`. -/
def IsHammingHomApprox {ι A Q : Type*} [Finite ι] [AddMonoid A] [AddCommGroup Q]
    (C : ℕ) (f : A → ι → Q) (h : A →+ ι → Q) : Prop :=
  let _ := ‹Finite ι›
  ∀ x : A, (Function.support (f x - h x)).ncard ≤ C

section Quasimorphism

variable {ι A Q : Type*} [Finite ι]

section Add

variable [Add A] [AddCommGroup Q]

/-- Definitional unfolding of `PaperLib.AddGroup.IsHammingQuasimorphismWith`. -/
theorem isHammingQuasimorphismWith_def (c : ℕ) (f : A → ι → Q) :
    IsHammingQuasimorphismWith c f =
      (∀ x y : A, (Function.support (f (x + y) - f x - f y)).ncard ≤ c) := propext Iff.rfl

/-- Characterization of `PaperLib.AddGroup.IsHammingQuasimorphismWith` via `Set.ncard`. -/
theorem isHammingQuasimorphismWith_iff_ncard {c : ℕ} {f : A → ι → Q} :
    IsHammingQuasimorphismWith c f ↔
      ∀ x y : A, (Function.support (f (x + y) - f x - f y)).ncard ≤ c := Iff.rfl

/-- Monotonicity of `PaperLib.AddGroup.IsHammingQuasimorphismWith` in the defect bound
`c₁ ≤ c₂`. -/
theorem IsHammingQuasimorphismWith.mono {c₁ c₂ : ℕ} {f : A → ι → Q}
    (hf : IsHammingQuasimorphismWith c₁ f) (hc : c₁ ≤ c₂) :
    IsHammingQuasimorphismWith c₂ f :=
  fun x y ↦ (hf x y).trans hc

/-- A map `f : A → ι → Q` is a `0`-Hamming-quasimorphism iff `f (x + y) = f x + f y` for all
`x, y : A`. -/
theorem isHammingQuasimorphismWith_zero_iff_map_add {f : A → ι → Q} :
    IsHammingQuasimorphismWith 0 f ↔ ∀ x y : A, f (x + y) = f x + f y := by
  simp only [isHammingQuasimorphismWith_iff_ncard, Nat.le_zero,
    Set.ncard_eq_zero (Set.toFinite _), Function.support_eq_empty_iff, sub_sub, sub_eq_zero]

/-- Pointwise sum of a `c₁`-Hamming-quasimorphism and a `c₂`-Hamming-quasimorphism is a
`(c₁ + c₂)`-Hamming-quasimorphism. -/
theorem IsHammingQuasimorphismWith.add {c₁ c₂ : ℕ} {f₁ f₂ : A → ι → Q}
    (hf₁ : IsHammingQuasimorphismWith c₁ f₁) (hf₂ : IsHammingQuasimorphismWith c₂ f₂) :
    IsHammingQuasimorphismWith (c₁ + c₂) (f₁ + f₂) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro x y
  have hsplit : (f₁ + f₂) (x + y) - (f₁ + f₂) x - (f₁ + f₂) y =
      (f₁ (x + y) - f₁ x - f₁ y) + (f₂ (x + y) - f₂ x - f₂ y) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [← TauCeti.hammingNorm_eq_ncard_support, hsplit]
  refine (TauCeti.hammingNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [TauCeti.hammingNorm_eq_ncard_support] using hf₁ x y
  · simpa [TauCeti.hammingNorm_eq_ncard_support] using hf₂ x y

/-- Postcomposing every coordinate of a `c`-Hamming-quasimorphism with an additive homomorphism
`φ : Q →+ Q'` yields a `c`-Hamming-quasimorphism. -/
theorem IsHammingQuasimorphismWith.postcomp_addHom {Q' : Type*} [AddCommGroup Q']
    {c : ℕ} {f : A → ι → Q} (hf : IsHammingQuasimorphismWith c f) (φ : Q →+ Q') :
    IsHammingQuasimorphismWith c (fun x i ↦ φ (f x i)) := by
  intro x y
  refine (Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)).trans (hf x y)
  simp only [Function.mem_support, Pi.sub_apply, ne_eq] at hi ⊢
  intro h0
  apply hi
  rw [← map_sub, ← map_sub, h0, map_zero]

/-- For any subset `S : Set ι` with `S.ncard ≤ c`, every map `f : A → ι → Q` vanishing outside
`S` (`∀ x i, i ∉ S → f x i = 0`) is a `c`-Hamming-quasimorphism. -/
theorem IsHammingQuasimorphismWith.of_eq_zero_of_notMem {S : Set ι} {c : ℕ}
    (hSc : S.ncard ≤ c) {f : A → ι → Q} (hf : ∀ (x : A) (i : ι), i ∉ S → f x i = 0) :
    IsHammingQuasimorphismWith c f := by
  intro x y
  refine (Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite S)).trans hSc
  by_contra hiS
  simp only [Function.mem_support, Pi.sub_apply, ne_eq, hf _ i hiS, sub_zero, not_true_eq_false]
    at hi

/-- Any map `f : A → ι → Q` whose supports are all contained in a finset `s : Finset ι` is an
`s.card`-Hamming-quasimorphism. -/
theorem IsHammingQuasimorphismWith.of_support_subset_finset {s : Finset ι} {f : A → ι → Q}
    (hs : ∀ x : A, Function.support (f x) ⊆ s) :
    IsHammingQuasimorphismWith s.card f :=
  of_eq_zero_of_notMem (S := (s : Set ι)) (Set.ncard_coe_finset s).le fun x _ hi ↦
    Function.notMem_support.mp fun hmem ↦ hi (hs x hmem)

end Add

section AddMonoid

variable [AddMonoid A] [AddCommGroup Q]

/-- Over an additive monoid `A`, `f : A → ι → Q` is a `0`-Hamming-quasimorphism iff `f` equals
an additive group homomorphism `h : A →+ ι → Q`. -/
theorem isHammingQuasimorphismWith_zero_iff {f : A → ι → Q} :
    IsHammingQuasimorphismWith 0 f ↔ ∃ h : A →+ ι → Q, f = h := by
  rw [isHammingQuasimorphismWith_zero_iff_map_add]
  constructor
  · intro hadd
    refine ⟨{ toFun := f, map_zero' := ?_, map_add' := hadd }, rfl⟩
    have h0 : f 0 + 0 = f 0 + f 0 := by simpa using hadd 0 0
    exact (add_left_cancel h0).symm
  · rintro ⟨h, rfl⟩ x y
    exact map_add h x y

/-- Precomposing a `c`-Hamming-quasimorphism with an additive homomorphism `α : B →+ A` yields a
`c`-Hamming-quasimorphism on `B`. -/
theorem IsHammingQuasimorphismWith.comp_addHom {B : Type*} [AddMonoid B]
    {c : ℕ} {f : A → ι → Q} (hf : IsHammingQuasimorphismWith c f) (α : B →+ A) :
    IsHammingQuasimorphismWith c (f ∘ α) := by
  intro x y
  simpa [Function.comp_apply, map_add] using hf (α x) (α y)

/-- Any `c`-Hamming-quasimorphism satisfies `|supp (f 0)| ≤ c`. -/
theorem IsHammingQuasimorphismWith.ncard_map_zero_le {c : ℕ} {f : A → ι → Q}
    (hf : IsHammingQuasimorphismWith c f) : (Function.support (f 0)).ncard ≤ c := by
  have h0 := hf 0 0
  rw [zero_add, sub_self, zero_sub, Function.support_neg] at h0
  exact h0

/-- Iterated coboundary bound: for `1 ≤ u` and `v : A`,
`|supp (f (u • v) - u • f v)| ≤ (u - 1) * c`. -/
theorem IsHammingQuasimorphismWith.ncard_map_nsmul_sub_le {c : ℕ} {f : A → ι → Q}
    (hf : IsHammingQuasimorphismWith c f) {u : ℕ} (hu : 1 ≤ u) (v : A) :
    (Function.support (f (u • v) - u • f v)).ncard ≤ (u - 1) * c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  induction u, hu using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : f ((k + 1) • v) - (k + 1) • f v =
        (f (k • v + v) - f (k • v) - f v) + (f (k • v) - k • f v) := by
      rw [succ_nsmul, succ_nsmul]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
    rw [← TauCeti.hammingNorm_eq_ncard_support, hsplit]
    have hstep : hammingNorm (f (k • v + v) - f (k • v) - f v) ≤ c := by
      simpa [TauCeti.hammingNorm_eq_ncard_support] using hf (k • v) v
    have hih : hammingNorm (f (k • v) - k • f v) ≤ (k - 1) * c := by
      simpa [TauCeti.hammingNorm_eq_ncard_support] using ih
    refine (TauCeti.hammingNorm_add_le _ _).trans ?_
    calc hammingNorm (f (k • v + v) - f (k • v) - f v) + hammingNorm (f (k • v) - k • f v)
        ≤ c + (k - 1) * c := add_le_add hstep hih
      _ = (1 + (k - 1)) * c := by ring
      _ = ((k + 1) - 1) * c := by congr 1; omega

/-- Definitional unfolding of `PaperLib.AddGroup.IsHammingHomApprox`. -/
theorem isHammingHomApprox_def (C : ℕ) (f : A → ι → Q) (h : A →+ ι → Q) :
    IsHammingHomApprox C f h = ∀ x : A, (Function.support (f x - h x)).ncard ≤ C :=
  propext Iff.rfl

/-- Characterization of `PaperLib.AddGroup.IsHammingHomApprox` via `Set.ncard`. -/
theorem isHammingHomApprox_iff_ncard {C : ℕ} {f : A → ι → Q} {h : A →+ ι → Q} :
    IsHammingHomApprox C f h ↔ ∀ x : A, (Function.support (f x - h x)).ncard ≤ C := Iff.rfl

/-- Monotonicity of `PaperLib.AddGroup.IsHammingHomApprox` in the approximation bound
`C₁ ≤ C₂`. -/
theorem IsHammingHomApprox.mono {C₁ C₂ : ℕ} {f : A → ι → Q} {h : A →+ ι → Q}
    (hf : IsHammingHomApprox C₁ f h) (hC : C₁ ≤ C₂) : IsHammingHomApprox C₂ f h :=
  fun x ↦ (hf x).trans hC

/-- Any map admitting a `C`-homomorphism approximation is a `(3 * C)`-Hamming-quasimorphism. -/
theorem IsHammingHomApprox.isHammingQuasimorphismWith {C : ℕ} {f : A → ι → Q} {h : A →+ ι → Q}
    (hf : IsHammingHomApprox C f h) : IsHammingQuasimorphismWith (3 * C) f := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro x y
  have hsplit : f (x + y) - f x - f y =
      (f (x + y) - h (x + y)) + (-(f x - h x) + -(f y - h y)) := by
    rw [map_add]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    abel
  rw [← TauCeti.hammingNorm_eq_ncard_support, hsplit]
  have hxy : hammingNorm (f (x + y) - h (x + y)) ≤ C := by
    simpa [TauCeti.hammingNorm_eq_ncard_support] using hf (x + y)
  have hx : hammingNorm (f x - h x) ≤ C := by
    simpa [TauCeti.hammingNorm_eq_ncard_support] using hf x
  have hy : hammingNorm (f y - h y) ≤ C := by
    simpa [TauCeti.hammingNorm_eq_ncard_support] using hf y
  refine (TauCeti.hammingNorm_add_le _ _).trans ?_
  refine (add_le_add le_rfl (TauCeti.hammingNorm_add_le (-(f x - h x)) (-(f y - h y)))).trans ?_
  rw [TauCeti.hammingNorm_neg, TauCeti.hammingNorm_neg]
  omega

end AddMonoid

section AddGroupDomain

variable [AddGroup A] [AddCommGroup Q]

/-- Any `c`-Hamming-quasimorphism on an additive group satisfies
`|supp (f (-x) + f x)| ≤ 2 * c`. -/
theorem IsHammingQuasimorphismWith.ncard_map_neg_add_le {c : ℕ} {f : A → ι → Q}
    (hf : IsHammingQuasimorphismWith c f) (x : A) :
    (Function.support (f (-x) + f x)).ncard ≤ 2 * c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hsplit : f (-x) + f x = f 0 + -(f (x + -x) - f x - f (-x)) := by
    rw [add_neg_cancel]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    abel
  rw [← TauCeti.hammingNorm_eq_ncard_support, hsplit]
  refine (TauCeti.hammingNorm_add_le _ _).trans ?_
  rw [TauCeti.hammingNorm_neg, two_mul]
  refine add_le_add ?_ ?_
  · simpa [TauCeti.hammingNorm_eq_ncard_support] using hf.ncard_map_zero_le
  · simpa [TauCeti.hammingNorm_eq_ncard_support] using hf x (-x)

end AddGroupDomain

section Int

variable [AddCommGroup Q]

/-- If `f : ℤ → ι → Q` admits a `C`-homomorphism approximation `h`, then the canonical linear
approximation `x ↦ x • f 1` has distance at most `2 * C` from `f`. -/
theorem ncard_sub_zsmul_one_le_two_mul_of_isHammingHomApprox {C : ℕ} {f : ℤ → ι → Q}
    {h : ℤ →+ ι → Q} (hf : IsHammingHomApprox C f h) (x : ℤ) :
    (Function.support (f x - x • f 1)).ncard ≤ 2 * C := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hhx : h x = x • h 1 := by
    calc h x = h (x • 1) := by rw [smul_eq_mul, mul_one]
      _ = x • h 1 := h.map_zsmul x 1
  have hsplit : f x - x • f 1 = (f x - h x) + -(x • (f 1 - h 1)) := by
    rw [hhx, smul_sub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    abel
  rw [← TauCeti.hammingNorm_eq_ncard_support, hsplit]
  refine (TauCeti.hammingNorm_add_le _ _).trans ?_
  rw [TauCeti.hammingNorm_neg]
  refine (add_le_add le_rfl (Hamming.hammingNorm_zsmul_le x (f 1 - h 1))).trans ?_
  have hx : hammingNorm (f x - h x) ≤ C := by
    simpa [TauCeti.hammingNorm_eq_ncard_support] using hf x
  have h1 : hammingNorm (f 1 - h 1) ≤ C := by
    simpa [TauCeti.hammingNorm_eq_ncard_support] using hf 1
  omega

/-- Iterated coboundary bound on `ℤ`: for `1 ≤ u` and `v : ℤ`,
`|supp (f (u * v) - u • f v)| ≤ (u - 1) * c`. -/
theorem IsHammingQuasimorphismWith.ncard_map_nsmul_mul_sub_le {c : ℕ} {f : ℤ → ι → Q}
    (hf : IsHammingQuasimorphismWith c f) {u : ℕ} (hu : 1 ≤ u) (v : ℤ) :
    (Function.support (f ((u : ℤ) * v) - u • f v)).ncard ≤ (u - 1) * c := by
  simpa [nsmul_eq_mul] using hf.ncard_map_nsmul_sub_le hu v

/-- Finite-exponent bound: if `0 < p` annihilates `Q` (`∀ q : Q, p • q = 0`), then every
`c`-Hamming-quasimorphism `f : ℤ → ι → Q` satisfies
`|supp (f x - x • f 1)| ≤ 2 * (p - 1) * c`. -/
theorem IsHammingQuasimorphismWith.ncard_sub_zsmul_one_le_of_nsmul_eq_zero {c p : ℕ}
    {f : ℤ → ι → Q} (hf : IsHammingQuasimorphismWith c f) (hp : 0 < p)
    (hq : ∀ q : Q, p • q = 0) (x : ℤ) :
    (Function.support (f x - x • f 1)).ncard ≤ 2 * (p - 1) * c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp
  let k : ℤ := x / (p : ℤ)
  let r : ℕ := (x % (p : ℤ)).toNat
  have hr_nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x hp0
  have hr_cast : (r : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < p := by
    rw [← Int.ofNat_lt, hr_cast]
    exact Int.emod_lt_of_pos x hp_pos
  have hx_eq : x = (p : ℤ) * k + (r : ℤ) := by
    rw [hr_cast]
    exact (Int.mul_ediv_add_emod x p).symm
  have hnsmul_zero : ∀ y : ι → Q, p • y = 0 := fun y ↦ funext fun i ↦ hq (y i)
  have hx_smul : x • f 1 = r • f 1 := by
    rw [hx_eq, add_smul, mul_comm (p : ℤ) k, mul_smul, natCast_zsmul, hnsmul_zero,
      zsmul_zero, zero_add, natCast_zsmul]
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hpk : f ((p : ℤ) * k) = f ((p : ℤ) * k) - p • f k := by
      rw [hnsmul_zero, sub_zero]
    rw [hx_smul, hr0, zero_smul, sub_zero, hx_eq, hr0, Nat.cast_zero, add_zero, hpk]
    exact (hf.ncard_map_nsmul_mul_sub_le hp k).trans (Nat.mul_le_mul_right c (by omega))
  · have hsplit : f x - x • f 1 =
        (f ((p : ℤ) * k + (r : ℤ)) - f ((p : ℤ) * k) - f (r : ℤ)) +
          (f ((p : ℤ) * k) - p • f k) + (f ((r : ℤ) * 1) - r • f 1) := by
      rw [hx_smul, hx_eq, hnsmul_zero, sub_zero, mul_one]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
    rw [← TauCeti.hammingNorm_eq_ncard_support, hsplit]
    have h1 : hammingNorm (f ((p : ℤ) * k + (r : ℤ)) - f ((p : ℤ) * k) - f (r : ℤ)) ≤ c := by
      simpa [TauCeti.hammingNorm_eq_ncard_support] using hf ((p : ℤ) * k) (r : ℤ)
    have h2 : hammingNorm (f ((p : ℤ) * k) - p • f k) ≤ (p - 1) * c := by
      simpa [TauCeti.hammingNorm_eq_ncard_support] using hf.ncard_map_nsmul_mul_sub_le hp k
    have h3 : hammingNorm (f ((r : ℤ) * 1) - r • f 1) ≤ (r - 1) * c := by
      simpa [TauCeti.hammingNorm_eq_ncard_support] using hf.ncard_map_nsmul_mul_sub_le hr_pos 1
    have hr_le : r - 1 ≤ p - 2 := by omega
    calc hammingNorm _
        ≤ hammingNorm (f ((p : ℤ) * k + (r : ℤ)) - f ((p : ℤ) * k) - f (r : ℤ)) +
            hammingNorm (f ((p : ℤ) * k) - p • f k) +
            hammingNorm (f ((r : ℤ) * 1) - r • f 1) :=
          (TauCeti.hammingNorm_add_le _ _).trans
            (add_le_add (TauCeti.hammingNorm_add_le _ _) le_rfl)
      _ ≤ c + (p - 1) * c + (r - 1) * c := add_le_add (add_le_add h1 h2) h3
      _ ≤ c + (p - 1) * c + (p - 2) * c := by gcongr
      _ = (1 + (p - 1) + (p - 2)) * c := by ring
      _ = 2 * (p - 1) * c := by congr 1; omega

end Int

end Quasimorphism

section FintypeDomain

variable {ι A Q : Type*} [Fintype ι]

/-- Characterization of `PaperLib.AddGroup.IsHammingQuasimorphismWith` via `hammingNorm` when `ι`
is a `Fintype` and `Q` has decidable equality. -/
theorem isHammingQuasimorphismWith_iff [Add A] [AddCommGroup Q] [DecidableEq Q] {c : ℕ}
    {f : A → ι → Q} :
    IsHammingQuasimorphismWith c f ↔
      ∀ x y : A, hammingNorm (f (x + y) - f x - f y) ≤ c := by
  simp only [isHammingQuasimorphismWith_iff_ncard, TauCeti.hammingNorm_eq_ncard_support]

/-- Characterization of `PaperLib.AddGroup.IsHammingHomApprox` via `hammingNorm` when `ι` is a
`Fintype` and `Q` has decidable equality. -/
theorem isHammingHomApprox_iff [AddMonoid A] [AddCommGroup Q] [DecidableEq Q] {C : ℕ}
    {f : A → ι → Q} {h : A →+ ι → Q} :
    IsHammingHomApprox C f h ↔ ∀ x : A, hammingNorm (f x - h x) ≤ C := by
  simp only [isHammingHomApprox_iff_ncard, TauCeti.hammingNorm_eq_ncard_support]

/-- Decidable-equality `hammingNorm` specialization of
`PaperLib.AddGroup.ncard_sub_zsmul_one_le_two_mul_of_isHammingHomApprox`. -/
theorem hammingNorm_sub_zsmul_one_le_two_mul_of_isHammingHomApprox [AddCommGroup Q]
    [DecidableEq Q] {C : ℕ} {f : ℤ → ι → Q} {h : ℤ →+ ι → Q} (hf : IsHammingHomApprox C f h)
    (x : ℤ) :
    hammingNorm (f x - x • f 1) ≤ 2 * C := by
  rw [TauCeti.hammingNorm_eq_ncard_support]
  exact ncard_sub_zsmul_one_le_two_mul_of_isHammingHomApprox hf x

/-- Positive-characteristic bound: over a ring `K` of characteristic `p > 0`, every
`c`-Hamming-quasimorphism `f : ℤ → ι → K` satisfies
`hammingNorm (f x - x • f 1) ≤ 2 * (p - 1) * c`. -/
theorem IsHammingQuasimorphismWith.hammingNorm_sub_zsmul_one_le_of_charP {K : Type*} [Ring K]
    [DecidableEq K] {c p : ℕ} [CharP K p] {f : ℤ → ι → K}
    (hf : IsHammingQuasimorphismWith c f) (hp : 0 < p) (x : ℤ) :
    hammingNorm (f x - x • f 1) ≤ 2 * (p - 1) * c := by
  rw [TauCeti.hammingNorm_eq_ncard_support]
  exact hf.ncard_sub_zsmul_one_le_of_nsmul_eq_zero hp
    (fun q ↦ by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]) x

end FintypeDomain

section Witness

/-- Lower-bound witness over any finite coordinate set `ι` with `c ≤ Nat.card ι` and any
nontrivial abelian group `Q`: there exists a `c`-Hamming-quasimorphism `f : ℤ → ι → Q` that
lies at distance `c` from every additive homomorphism `h : ℤ →+ ι → Q` (at `x = 0`). -/
theorem exists_isHammingQuasimorphismWith_ncard_sub_hom_eq {ι Q : Type*} [Finite ι]
    [AddCommGroup Q] [Nontrivial Q] {c : ℕ} (hc : c ≤ Nat.card ι) :
    ∃ f : ℤ → ι → Q, IsHammingQuasimorphismWith c f ∧
      ∀ h : ℤ →+ ι → Q, (Function.support (f 0 - h 0)).ncard = c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := exists_ne (0 : Q)
  have hcf : c ≤ Fintype.card ι := by simpa [Nat.card_eq_fintype_card] using hc
  obtain ⟨s, -, hs_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hcf
  let f : ℤ → ι → Q := fun x i ↦ if x = 0 ∧ i ∈ s then q else 0
  refine ⟨f, ?_, fun h ↦ ?_⟩
  · rw [← hs_card]
    refine IsHammingQuasimorphismWith.of_support_subset_finset fun x i hi ↦ ?_
    simp only [f, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hi
    exact hi.1.2
  · have hsupp : Function.support (f 0 - h 0) = (s : Set ι) := by
      ext i
      simp [f, hq]
    rw [hsupp, Set.ncard_coe_finset, hs_card]

/-- Whenever `Q` is a nontrivial abelian group and `c ≤ Nat.card ι`, any constant `C : ℕ`
uniformly bounding the distance from every `c`-Hamming-quasimorphism `ℤ → ι → Q` to some additive
homomorphism satisfies `c ≤ C`. -/
theorem le_of_forall_isHammingQuasimorphismWith_exists_homApprox {ι Q : Type*} [Finite ι]
    [AddCommGroup Q] [Nontrivial Q] {c C : ℕ} (hc : c ≤ Nat.card ι)
    (hC : ∀ f : ℤ → ι → Q, IsHammingQuasimorphismWith c f →
      ∃ h : ℤ →+ ι → Q, IsHammingHomApprox C f h) :
    c ≤ C := by
  obtain ⟨f, hf, hh⟩ := exists_isHammingQuasimorphismWith_ncard_sub_hom_eq (ι := ι) (Q := Q) hc
  obtain ⟨h, happrox⟩ := hC f hf
  simpa only [hh h] using happrox 0

/-- `hammingNorm` specialization of
`PaperLib.AddGroup.le_of_forall_isHammingQuasimorphismWith_exists_homApprox` over a
`[Fintype ι]`. -/
theorem le_of_forall_isHammingQuasimorphismWith_exists_hammingNorm_le {ι Q : Type*} [Fintype ι]
    [AddCommGroup Q] [Nontrivial Q] [DecidableEq Q] {c C : ℕ} (hc : c ≤ Fintype.card ι)
    (hC : ∀ f : ℤ → ι → Q, IsHammingQuasimorphismWith c f →
      ∃ h : ℤ →+ ι → Q, ∀ x : ℤ, hammingNorm (f x - h x) ≤ C) :
    c ≤ C := by
  refine le_of_forall_isHammingQuasimorphismWith_exists_homApprox (ι := ι) (Q := Q)
    (Nat.card_eq_fintype_card (α := ι) ▸ hc) fun f hf ↦ ?_
  obtain ⟨h, hh⟩ := hC f hf
  exact ⟨h, isHammingHomApprox_iff.mpr hh⟩

end Witness

end AddGroup

namespace Matrix

open _root_.Matrix

/-- Matrix rank-quasimorphism lower bound over any field `F`: whenever `c ≤ n`, any constant
`C : ℕ` bounding the rank distance from `f x` to `x • g` for all `c`-rank-quasimorphisms
`f : ℤ → Matrix (Fin n) (Fin n) F` satisfies `c ≤ C`. -/
theorem le_of_forall_rank_defect_le {F : Type*} [Field F] {c C n : ℕ} (hcn : c ≤ n)
    (hC : ∀ f : ℤ → Matrix (Fin n) (Fin n) F,
      (∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ c) →
        ∃ g : Matrix (Fin n) (Fin n) F, ∀ x : ℤ, (f x - x • g).rank ≤ C) :
    c ≤ C := by
  obtain ⟨v, hv, hv0⟩ := AddGroup.exists_isHammingQuasimorphismWith_ncard_sub_hom_eq
    (ι := Fin n) (Q := F) (c := c) (by simpa using hcn)
  let f : ℤ → Matrix (Fin n) (Fin n) F := fun x ↦ diagonal (v x)
  have hf : ∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ c := fun x y ↦ by
    have hsub : f (x + y) - f x - f y = diagonal (v (x + y) - v x - v y) := by
      simp [f, diagonal_sub]
    rw [hsub, rank_diagonal_eq_ncard]
    exact hv x y
  obtain ⟨g, hg⟩ := hC f hf
  have h0 := hg 0
  rw [zero_zsmul, sub_zero] at h0
  have hv0' := hv0 (0 : ℤ →+ Fin n → F)
  rw [AddMonoidHom.zero_apply, sub_zero] at hv0'
  simpa [f, rank_diagonal_eq_ncard, hv0'] using h0

/-- Any constant `C : ℕ` witnessing an affirmative answer to the Kazhdan–Ziegler
rank-quasimorphism problem at defect bound `c` satisfies `c ≤ C`. -/
theorem le_of_kazhdanZieglerRankQuasimorphismAt {c C : ℕ}
    (hC : ∀ (n : ℕ) (f : ℤ → Matrix (Fin n) (Fin n) ℂ),
      (∀ x y : ℤ, (f (x + y) - f x - f y).rank ≤ c) →
        ∃ g : Matrix (Fin n) (Fin n) ℂ, ∀ x : ℤ, (f x - x • g).rank ≤ C) :
    c ≤ C :=
  le_of_forall_rank_defect_le (F := ℂ) (n := c) le_rfl (hC c)

end Matrix

namespace AddCommGroup

open scoped TensorProduct

/-- For any torsion-free abelian group `Q`, the canonical rationalization map
`q ↦ (1 : ℚ) ⊗ₜ[ℤ] q` from `Q` to `ℚ ⊗[ℤ] Q` is injective. -/
theorem ratTensorMk_injective {Q : Type*} [AddCommGroup Q] [IsAddTorsionFree Q] :
    Function.Injective (fun q : Q ↦ (1 : ℚ) ⊗ₜ[ℤ] q) := by
  intro q₁ q₂ h
  have hmk : TensorProduct.mk ℤ ℚ Q 1 q₁ = TensorProduct.mk ℤ ℚ Q 1 q₂ := h
  obtain ⟨c, hc⟩ :=
    (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ Q 1)).mp hmk
  have hc0 : (c : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  have hsub : (c : ℤ) • (q₁ - q₂) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact hc
  exact sub_eq_zero.mp ((IsAddTorsionFree.zsmul_eq_zero_iff_right hc0).mp hsub)

/-- Given a finite family of nonzero elements `v : ι → Q` in a torsion-free abelian group `Q`,
there exists an additive homomorphism `φ : Q →+ ℚ` separating every `v i` from `0`. -/
theorem exists_addMonoidHom_rat_ne_zero {ι Q : Type*} [Finite ι] [AddCommGroup Q]
    [IsAddTorsionFree Q] (v : ι → Q) (hv : ∀ i, v i ≠ 0) :
    ∃ φ : Q →+ ℚ, ∀ i, φ (v i) ≠ 0 := by
  let ιQ : Q →+ ℚ ⊗[ℤ] Q := (TensorProduct.mk ℤ ℚ Q 1).toAddMonoidHom
  have hιQ_ne : ∀ i, ιQ (v i) ≠ 0 :=
    fun i h0 ↦ hv i (ratTensorMk_injective (h0.trans (map_zero ιQ).symm))
  obtain ⟨ξ, hξ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun i ↦ ιQ (v i)) hιQ_ne
  exact ⟨ξ.toAddMonoidHom.comp ιQ, fun i ↦ hξ i⟩

/-- Given a finite set `s : Set Q` of nonzero elements in a torsion-free abelian group `Q`, there
exists an additive homomorphism `φ : Q →+ ℚ` separating every element of `s` from `0`. -/
theorem exists_addMonoidHom_rat_ne_zero_set {Q : Type*} [AddCommGroup Q] [IsAddTorsionFree Q]
    {s : Set Q} (hs : s.Finite) (hs0 : ∀ q ∈ s, q ≠ 0) :
    ∃ φ : Q →+ ℚ, ∀ q ∈ s, φ q ≠ 0 := by
  have : Finite s := hs.to_subtype
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_rat_ne_zero (Subtype.val : s → Q) fun q ↦ hs0 q.1 q.2
  exact ⟨φ, fun q hq ↦ hφ ⟨q, hq⟩⟩

end AddCommGroup

end PaperLib
