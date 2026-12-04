module

public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import PaperLib.Algebra.NonAssociative.Structurable.AdmissibleTriple
public import PaperLib.Algebra.NonAssociative.Structurable.CompositionTensor
public import PaperLib.Algebra.NonAssociative.Structurable.Hermitian
public import PaperLib.Algebra.NonAssociative.Structurable.SmirnovOctonion
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.Prod

/-!
# Simple and Semisimple Structurable Algebras and Smirnov's Six Classes

Ideal-theoretic foundations for nonassociative algebras with involution (star-ideals, simplicity,
derived series, solvability, semisimplicity, `IsSimple.isSemisimple`, and
`isSimple_of_isSimpleRing`), Smirnov's six classes (`S1`--`S6`) of simple structurable algebras over
a field `K`, and concrete positive/negative witnesses over `ℚ`, all proved under standard Lean
axioms.

## Main declarations

- `IsStarIdeal`, `HasNonZeroMul`, `IsSimple`, `prodSubmodule`, `derivedSeries`,
  `IsSolvableStarIdeal`, `IsSemisimple`, `IsSimple.isSemisimple`, `isSimple_of_isSimpleRing`
- `IsMulStarEquiv`, `IsMulStarEquiv.isSimple_iff`, `IsSmirnovAssociative`, `IsSmirnovJordan`,
  `IsSmirnovHermitian`, `IsSmirnovCompositionTensor`, `IsSmirnovAdmissibleTriple`,
  `IsSmirnovOctonion`, `IsSmirnovSimple`, `IsSmirnovSemisimple`,
  `trivialStar_of_isSmirnovJordan`, `IsSmirnovSimple.toIsSmirnovSemisimple`,
  `isSmirnovAssociative_of_ring`, `isSmirnovAssociative_of_isSimpleRing`,
  `isSimple_smirnovAlgebra`, `IsSmirnovSimple.isSimple`, `IsSmirnovSimple.isSemisimple`
- Witnesses: `isSimple_field`, `isSemisimple_field`, `not_isSimple_prod`, `isSemisimple_prod_field`,
  `not_isSemisimple_of_mul_eq_zero`, `not_isSemisimple_hermitianAlgebra_zero_rat`,
  `isSimple_spinFactor_dotBilin`, `isSimple_hermitianAlgebra_selfForm_matrixRat2`,
  `isSimple_quaternion_tensor_rat`, `isSmirnovSimple_rat`,
  `isSmirnovSimple_spinFactor_dotBilin_rat`, `isSmirnovSimple_hermitianAlgebra_matrixRat2`,
  `isSmirnovSimple_quaternion_tensor_rat`, `isSmirnovSimple_zornTriple_rat`,
  `isSmirnovSimple_smirnovAlgebra`, `isSmirnovSimple_smirnovAlgebra_rat`,
  `not_isSmirnovAssociative_prod_rat`, `not_isSmirnovSimple_prod_rat`,
  `not_isSmirnovSimple_hermitianAlgebra_zero_rat`, `not_isSimple_hermitianAlgebra_selfForm_rat`,
  `not_isSmirnovSimple_hermitianAlgebra_selfForm_rat`, `not_isSimple_prod_tensor_prod_rat`,
  `not_isSmirnovSimple_prod_tensor_prod_rat`

## References

- B. N. Allison, *A class of nonassociative algebras with involution containing the class of Jordan
  algebras*, Math. Ann. **237** (1978), 133--156.
- O. N. Smirnov, *Simple and semisimple structurable algebras*, Algebra and Logic **29** (1990),
  377--394.
- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press, 1966.
-/

public section

namespace PaperLib.StructurableAlgebra

open _root_.StructurableAlgebra
open scoped TensorProduct Quaternion

universe u

/-! ### 1. Star-ideals, simplicity, derived series, solvability, and semisimplicity -/

section NonZeroMul
/-- Predicate asserting that multiplication on `A` is not identically zero. -/
@[expose] def HasNonZeroMul (A : Type*) [Mul A] [Zero A] : Prop := ∃ x y : A, x * y ≠ 0
/-- Characterization of `HasNonZeroMul A`. -/
@[grind =] theorem hasNonZeroMul_iff (A : Type*) [Mul A] [Zero A] :
    HasNonZeroMul A ↔ ∃ x y : A, x * y ≠ 0 := Iff.rfl
/-- Every type with nonzero multiplication is nontrivial. -/
theorem HasNonZeroMul.nontrivial {A : Type*} [Mul A] [Zero A] (h : HasNonZeroMul A) :
    Nontrivial A := by obtain ⟨x, y, hxy⟩ := h; exact ⟨⟨x * y, 0, hxy⟩⟩
/-- Every nontrivial unital nonassociative ring has nonzero multiplication (`1 * 1 = 1 ≠ 0`). -/
theorem hasNonZeroMul_of_nontrivial (A : Type*) [NonAssocRing A] [Nontrivial A] :
    HasNonZeroMul A := ⟨1, 1, by simp⟩
end NonZeroMul

section ProdAndDerived
variable (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
/-- Product submodule `I * J` spanned by `{x * y | x ∈ I, y ∈ J}`. -/
@[expose] def prodSubmodule (I J : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, x * y = z}
/-- Definitional unfolding of `prodSubmodule`. -/
theorem prodSubmodule_def (I J : Submodule R A) :
    prodSubmodule R I J = Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, x * y = z} := rfl
/-- The derived series $I^{(0)} = I$, $I^{(n+1)} = I^{(n)} I^{(n)}$ of a submodule `I`. -/
@[expose] def derivedSeries (I : Submodule R A) : ℕ → Submodule R A
  | 0 => I
  | n + 1 => prodSubmodule R (derivedSeries I n) (derivedSeries I n)
/-- Base step of `derivedSeries`. -/
@[simp, grind =] theorem derivedSeries_zero (I : Submodule R A) : derivedSeries R I 0 = I := rfl
/-- Recursive step of `derivedSeries`. -/
@[simp, grind =] theorem derivedSeries_succ (I : Submodule R A) (n : ℕ) :
    derivedSeries R I (n + 1) = prodSubmodule R (derivedSeries R I n) (derivedSeries R I n) := rfl
variable {R}
/-- If `x ∈ I` and `y ∈ J`, then `x * y ∈ prodSubmodule R I J`. -/
theorem mul_mem_prodSubmodule {I J : Submodule R A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ prodSubmodule R I J := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
end ProdAndDerived

section StarIdeals
variable (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [StarRing A] [Module R A]
/-- An `R`-submodule `I` closed under left/right multiplication and `star`. -/
@[expose] def IsStarIdeal (I : Submodule R A) : Prop :=
  (∀ a : A, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, x * a ∈ I) ∧ (∀ x ∈ I, star x ∈ I)
/-- Characterization of `IsStarIdeal R I`. -/
@[grind =] theorem isStarIdeal_iff {I : Submodule R A} :
    IsStarIdeal R I ↔
      (∀ a : A, ∀ x ∈ I, a * x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, x * a ∈ I) ∧ (∀ x ∈ I, star x ∈ I) :=
  Iff.rfl
/-- The zero submodule `⊥` is always a star-ideal. -/
theorem isStarIdeal_bot : IsStarIdeal R (⊥ : Submodule R A) := by
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Submodule.mem_bot] at hx ⊢; rw [hx, mul_zero]
  · rw [Submodule.mem_bot] at hx ⊢; rw [hx, zero_mul]
  · rw [Submodule.mem_bot] at hx ⊢; rw [hx, star_zero]
/-- The whole algebra `⊤` is always a star-ideal. -/
theorem isStarIdeal_top : IsStarIdeal R (⊤ : Submodule R A) :=
  ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩
/-- A star-ideal whose derived series reaches `⊥` in finitely many steps. -/
@[expose] def IsSolvableStarIdeal (I : Submodule R A) : Prop :=
  IsStarIdeal R I ∧ ∃ n : ℕ, derivedSeries R I n = ⊥
/-- Characterization of `IsSolvableStarIdeal R I`. -/
theorem isSolvableStarIdeal_iff {I : Submodule R A} :
    IsSolvableStarIdeal R I ↔ IsStarIdeal R I ∧ ∃ n : ℕ, derivedSeries R I n = ⊥ := Iff.rfl
/-- The zero submodule `⊥` is always a solvable star-ideal. -/
theorem isSolvableStarIdeal_bot : IsSolvableStarIdeal R (⊥ : Submodule R A) :=
  ⟨isStarIdeal_bot R, 0, rfl⟩
variable (A)
/-- A nonassociative `R`-algebra with involution is *simple* if it has nonzero multiplication and
its only star-ideals are `⊥` and `⊤`. -/
@[expose] def IsSimple : Prop :=
  HasNonZeroMul A ∧ ∀ I : Submodule R A, IsStarIdeal R I → I = ⊥ ∨ I = ⊤
/-- Characterization of `IsSimple R A`. -/
theorem isSimple_iff :
    IsSimple R A ↔ HasNonZeroMul A ∧ ∀ I : Submodule R A, IsStarIdeal R I → I = ⊥ ∨ I = ⊤ := Iff.rfl
/-- A nonassociative `R`-algebra with involution is *semisimple* if it is nontrivial and has no
nonzero solvable star-ideals. -/
@[expose] def IsSemisimple : Prop :=
  Nontrivial A ∧ ∀ I : Submodule R A, IsSolvableStarIdeal R I → I = ⊥
/-- Characterization of `IsSemisimple R A`. -/
theorem isSemisimple_iff :
    IsSemisimple R A ↔ Nontrivial A ∧ ∀ I : Submodule R A, IsSolvableStarIdeal R I → I = ⊥ :=
  Iff.rfl
variable {R A}
/-- Every simple algebra with involution is nontrivial. -/
theorem IsSimple.nontrivial (h : IsSimple R A) : Nontrivial A := h.1.nontrivial
/-- Applying `star` sends `prodSubmodule R I J` into `prodSubmodule R J I` when `I, J` are
`star`-invariant and `star` is `R`-linear. -/
theorem star_mem_prodSubmodule [IsLinearStar R A] {I J : Submodule R A}
    (hI : ∀ x ∈ I, star x ∈ I) (hJ : ∀ y ∈ J, star y ∈ J)
    {z : A} (hz : z ∈ prodSubmodule R I J) : star z ∈ prodSubmodule R J I := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, y, hy, rfl⟩; rw [star_mul]; exact mul_mem_prodSubmodule (hJ y hy) (hI x hx)
  · rw [star_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [star_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [IsLinearStar.star_smul]; exact Submodule.smul_mem _ r hu
/-- In any nonassociative `R`-algebra with `R`-linear involution, `⊤ * ⊤` is a star-ideal. -/
theorem isStarIdeal_prodSubmodule_top [IsLinearStar R A] :
    IsStarIdeal R (prodSubmodule R (⊤ : Submodule R A) ⊤) :=
  ⟨fun _ _ _ ↦ mul_mem_prodSubmodule Submodule.mem_top Submodule.mem_top,
   fun _ _ _ ↦ mul_mem_prodSubmodule Submodule.mem_top Submodule.mem_top,
   fun _ hz ↦ star_mem_prodSubmodule (fun _ _ ↦ Submodule.mem_top)
     (fun _ _ ↦ Submodule.mem_top) hz⟩
/-- In any simple algebra with `R`-linear involution, the derived series of `⊤` is `⊤`. -/
theorem derivedSeries_top_eq_top [IsLinearStar R A] (h : IsSimple R A) (n : ℕ) :
    derivedSeries R (⊤ : Submodule R A) n = ⊤ := by
  have hsq : prodSubmodule R (⊤ : Submodule R A) ⊤ = ⊤ := by
    rcases h.2 _ isStarIdeal_prodSubmodule_top with hbot | htop
    · exfalso; obtain ⟨x, y, hxy⟩ := h.1
      have hmem : x * y ∈ (⊥ : Submodule R A) :=
        hbot ▸ mul_mem_prodSubmodule (R := R) (I := ⊤) (J := ⊤) Submodule.mem_top Submodule.mem_top
      exact hxy ((Submodule.mem_bot R).mp hmem)
    · exact htop
  induction n with
  | zero => rfl
  | succ _ ih => rw [derivedSeries_succ, ih, hsq]
/-- Every simple algebra with `R`-linear involution is semisimple (without associativity). -/
theorem IsSimple.isSemisimple [IsLinearStar R A] (h : IsSimple R A) : IsSemisimple R A := by
  refine ⟨h.nontrivial, fun I hI ↦ ?_⟩
  rcases h.2 I hI.1 with rfl | rfl
  · rfl
  · exfalso; obtain ⟨n, hn⟩ := hI.2; have : Nontrivial A := h.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    have hmem : x ∈ (⊥ : Submodule R A) := by
      rw [← hn, derivedSeries_top_eq_top h n]; exact Submodule.mem_top
    exact hx ((Submodule.mem_bot R).mp hmem)
end StarIdeals

section StarIdealsAssoc
variable {R A : Type*} [Semiring R] [NonUnitalRing A] [StarRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsLinearStar R A]
/-- In an associative `R`-algebra with `R`-linear involution, `I * I` of a star-ideal is a
star-ideal. -/
theorem isStarIdeal_prodSubmodule {I : Submodule R A} (hI : IsStarIdeal R I) :
    IsStarIdeal R (prodSubmodule R I I) := by
  refine ⟨fun a z hz ↦ ?_, fun z hz a ↦ ?_, fun _ hz ↦ star_mem_prodSubmodule hI.2.2 hI.2.2 hz⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, y, hy, rfl⟩; rw [← mul_assoc]; exact mul_mem_prodSubmodule (hI.1 a x hx) hy
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, y, hy, rfl⟩; rw [mul_assoc]; exact mul_mem_prodSubmodule hx (hI.2.1 y hy a)
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu
/-- In an associative `R`-algebra with `R`-linear involution, `derivedSeries R I n` is a
star-ideal. -/
theorem isStarIdeal_derivedSeries {I : Submodule R A} (hI : IsStarIdeal R I) (n : ℕ) :
    IsStarIdeal R (derivedSeries R I n) := by
  induction n with
  | zero => exact hI
  | succ _ ih => exact isStarIdeal_prodSubmodule ih
end StarIdealsAssoc

/-! ### 2. Multiplicative star-equivalences and Smirnov's six simple classes -/

section MulStarEquiv
variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Star A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Star B] [Module R B]
/-- Predicate asserting that `e : A ≃ₗ[R] B` preserves both multiplication and `star`. -/
@[expose] def IsMulStarEquiv (e : A ≃ₗ[R] B) : Prop :=
  (∀ x y : A, e (x * y) = e x * e y) ∧ (∀ x : A, e (star x) = star (e x))
/-- Characterization of `IsMulStarEquiv`. -/
@[grind =] theorem isMulStarEquiv_iff (e : A ≃ₗ[R] B) :
    IsMulStarEquiv e ↔
      (∀ x y : A, e (x * y) = e x * e y) ∧ (∀ x : A, e (star x) = star (e x)) := Iff.rfl
/-- A multiplicative star-equivalence preserves products. -/
theorem IsMulStarEquiv.map_mul {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) (x y : A) :
    e (x * y) = e x * e y := he.1 x y
/-- A multiplicative star-equivalence preserves `star`. -/
theorem IsMulStarEquiv.map_star {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) (x : A) :
    e (star x) = star (e x) := he.2 x
/-- The inverse of a multiplicative star-equivalence is a multiplicative star-equivalence. -/
theorem IsMulStarEquiv.symm {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) : IsMulStarEquiv e.symm :=
  ⟨fun _ _ ↦ e.injective <| by simp only [LinearEquiv.apply_symm_apply, he.1],
   fun _ ↦ e.injective <| by simp only [LinearEquiv.apply_symm_apply, he.2]⟩
/-- Composition of multiplicative star-equivalences is a multiplicative star-equivalence. -/
theorem IsMulStarEquiv.trans {C : Type*} [NonUnitalNonAssocSemiring C] [Star C] [Module R C]
    {e₁ : A ≃ₗ[R] B} {e₂ : B ≃ₗ[R] C} (h₁ : IsMulStarEquiv e₁) (h₂ : IsMulStarEquiv e₂) :
    IsMulStarEquiv (e₁.trans e₂) :=
  ⟨fun _ _ ↦ by simp only [LinearEquiv.trans_apply, h₁.1, h₂.1],
   fun _ ↦ by simp only [LinearEquiv.trans_apply, h₁.2, h₂.2]⟩
end MulStarEquiv

/-- The identity linear equivalence is a multiplicative star-equivalence. -/
theorem isMulStarEquiv_refl (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Star A]
    [Module R A] : IsMulStarEquiv (LinearEquiv.refl R A) := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
/-- Any multiplicative star-equivalence between unital algebras automatically preserves `1`. -/
theorem IsMulStarEquiv.map_one {R A B : Type*} [Semiring R] [NonAssocSemiring A] [Star A]
    [Module R A] [NonAssocSemiring B] [Star B] [Module R B] {e : A ≃ₗ[R] B}
    (he : IsMulStarEquiv e) : e 1 = 1 := by
  have h := he.1 1 (e.symm 1)
  rw [one_mul, LinearEquiv.apply_symm_apply, mul_one] at h; exact h.symm
private lemma isSimple_of_isMulStarEquiv {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [StarRing A] [Module R A]
    [NonUnitalNonAssocRing B] [StarRing B] [Module R B]
    {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) (hB : IsSimple R B) : IsSimple R A := by
  refine ⟨?_, fun I hI ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hB.1
    refine ⟨e.symm x, e.symm y, fun h ↦ hxy ?_⟩
    have h' := congrArg e h
    simpa only [he.1, LinearEquiv.apply_symm_apply, map_zero] using h'
  · let J : Submodule R B := I.map e.toLinearMap
    have hJ : IsStarIdeal R J := by
      refine ⟨fun b _ hx ↦ ?_, fun _ hx b ↦ ?_, fun _ hx ↦ ?_⟩
      · rcases hx with ⟨x, hx, rfl⟩
        exact ⟨e.symm b * x, hI.1 (e.symm b) x hx, by simp [he.1]⟩
      · rcases hx with ⟨x, hx, rfl⟩
        exact ⟨x * e.symm b, hI.2.1 x hx (e.symm b), by simp [he.1]⟩
      · rcases hx with ⟨x, hx, rfl⟩
        exact ⟨star x, hI.2.2 x hx, by simp [he.2]⟩
    rcases hB.2 J hJ with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hfx : e x ∈ (⊥ : Submodule R B) := hbot ▸ ⟨x, hx, rfl⟩
      exact (Submodule.mem_bot R).mpr (e.map_eq_zero_iff.mp ((Submodule.mem_bot R).mp hfx))
    · right
      rw [eq_top_iff]
      intro x _
      have hxJ : e x ∈ J := htop ▸ Submodule.mem_top
      rcases hxJ with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy

/-- Invariance of `IsSimple` under any multiplicative `R`-linear star-equivalence. -/
theorem IsMulStarEquiv.isSimple_iff {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [StarRing A] [Module R A]
    [NonUnitalNonAssocRing B] [StarRing B] [Module R B]
    {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) : IsSimple R A ↔ IsSimple R B :=
  ⟨isSimple_of_isMulStarEquiv he.symm, isSimple_of_isMulStarEquiv he⟩

/-- Every associative simple ring equipped with a `StarRing` structure is star-simple over any
base semiring `R`. -/
theorem isSimple_of_isSimpleRing (R A : Type*) [Semiring R] [Ring A] [StarRing A] [Module R A]
    [IsSimpleRing A] : IsSimple R A := by
  refine ⟨hasNonZeroMul_of_nontrivial A, fun I hI ↦ ?_⟩
  let J : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' (I : Set A) I.zero_mem I.add_mem
      (fun {x} hx ↦ by simpa using hI.1 (-1 : A) x hx)
      (fun {a x} hx ↦ hI.1 a x hx)
      (fun {x a} hx ↦ hI.2.1 x hx a)
  rcases eq_bot_or_eq_top J with hbot | htop
  · left
    rw [eq_bot_iff]
    intro x hx
    have hxJ : x ∈ J := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mpr hx
    rw [hbot, TwoSidedIdeal.mem_bot] at hxJ
    exact (Submodule.mem_bot R).mpr hxJ
  · right
    rw [eq_top_iff]
    intro x _
    have hxJ : x ∈ J := htop ▸ TwoSidedIdeal.mem_top A
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp hxJ

section SmirnovClasses
variable (K A : Type u) [Field K] [NonAssocRing A] [StarRing A] [Module K A]

/-- **Smirnov's associative class**: star-simple associative unital `K`-algebra with `K`-linear
involution. -/
@[expose] def IsSmirnovAssociative : Prop :=
  ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Module K B) (_ : IsScalarTower K B B)
    (_ : SMulCommClass K B B) (_ : IsLinearStar K B) (e : A ≃ₗ[K] B),
    IsSimple K B ∧ IsMulStarEquiv e
/-- Definitional unfolding of `IsSmirnovAssociative`. -/
theorem isSmirnovAssociative_def : IsSmirnovAssociative K A ↔
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Module K B) (_ : IsScalarTower K B B)
      (_ : SMulCommClass K B B) (_ : IsLinearStar K B) (e : A ≃ₗ[K] B),
      IsSimple K B ∧ IsMulStarEquiv e :=
  Iff.rfl
/-- **Smirnov's commutative Jordan class**: star-simple unital commutative Jordan `K`-algebra
carrying the trivial involution. -/
@[expose] def IsSmirnovJordan : Prop :=
  ∃ (J : Type u) (_ : NonAssocCommRing J) (_ : IsCommJordan J) (_ : StarRing J)
    (_ : TrivialStar J) (_ : Module K J) (_ : IsScalarTower K J J) (_ : SMulCommClass K J J)
    (e : A ≃ₗ[K] J), IsSimple K J ∧ IsMulStarEquiv e
/-- Definitional unfolding of `IsSmirnovJordan`. -/
theorem isSmirnovJordan_def : IsSmirnovJordan K A ↔
    ∃ (J : Type u) (_ : NonAssocCommRing J) (_ : IsCommJordan J) (_ : StarRing J)
      (_ : TrivialStar J) (_ : Module K J) (_ : IsScalarTower K J J) (_ : SMulCommClass K J J)
      (e : A ≃ₗ[K] J), IsSimple K J ∧ IsMulStarEquiv e := Iff.rfl
/-- **Smirnov's Hermitian-form class**: star-simple `HermitianAlgebra h` of a nondegenerate
hermitian form `h` over a central simple associative `K`-algebra with `K`-linear involution
`(E, star)` (including exchange involutions on `B × Bᵒᵖ`). -/
@[expose] def IsSmirnovHermitian : Prop :=
  ∃ (E W : Type u) (_ : Ring E) (_ : StarRing E) (_ : Module K E)
    (_ : IsScalarTower K E E) (_ : SMulCommClass K E E) (_ : IsLinearStar K E) (_ : AddCommGroup W)
    (_ : Module K W) (_ : Module E W) (_ : IsScalarTower K E W) (_ : SMulCommClass K E W)
    (h : AssocHermitianForm E W) (e : A ≃ₗ[K] HermitianAlgebra h),
    IsSimple K E ∧
      (∀ z ∈ NonAssocRing.commCenter K E, star z = z → ∃ α : K, z = α • (1 : E)) ∧
      h.IsNondegenerate ∧ IsSimple K (HermitianAlgebra h) ∧ IsMulStarEquiv e
/-- Definitional unfolding of `IsSmirnovHermitian`. -/
theorem isSmirnovHermitian_def : IsSmirnovHermitian K A ↔
    ∃ (E W : Type u) (_ : Ring E) (_ : StarRing E) (_ : Module K E)
      (_ : IsScalarTower K E E) (_ : SMulCommClass K E E) (_ : IsLinearStar K E)
      (_ : AddCommGroup W) (_ : Module K W) (_ : Module E W) (_ : IsScalarTower K E W)
      (_ : SMulCommClass K E W) (h : AssocHermitianForm E W) (e : A ≃ₗ[K] HermitianAlgebra h),
      IsSimple K E ∧
        (∀ z ∈ NonAssocRing.commCenter K E, star z = z → ∃ α : K, z = α • (1 : E)) ∧
        h.IsNondegenerate ∧ IsSimple K (HermitianAlgebra h) ∧ IsMulStarEquiv e := Iff.rfl
/-- **Smirnov's composition-tensor class**: star-simple algebra star-isomorphic to a tensor
product `G₁ ⊗[K] G₂` of two composition algebras over `K`. -/
@[expose] def IsSmirnovCompositionTensor : Prop :=
  ∃ (G₁ G₂ : Type u) (_ : NonAssocRing G₁) (_ : StarRing G₁) (_ : Module K G₁)
    (_ : IsScalarTower K G₁ G₁) (_ : SMulCommClass K G₁ G₁) (_ : IsLinearStar K G₁)
    (_ : NonAssocRing G₂) (_ : StarRing G₂) (_ : Module K G₂) (_ : IsScalarTower K G₂ G₂)
    (_ : SMulCommClass K G₂ G₂) (_ : IsLinearStar K G₂) (_ : IsCompositionAlgebra K G₁)
    (_ : IsCompositionAlgebra K G₂) (e : A ≃ₗ[K] TensorProduct K G₁ G₂),
    IsSimple K A ∧
      (∀ x y : A, e (x * y) = e x * e y) ∧
      (∀ (g₁ : G₁) (g₂ : G₂), e.symm (star g₁ ⊗ₜ[K] star g₂) = star (e.symm (g₁ ⊗ₜ[K] g₂)))
/-- Definitional unfolding of `IsSmirnovCompositionTensor`. -/
theorem isSmirnovCompositionTensor_def : IsSmirnovCompositionTensor K A ↔
    ∃ (G₁ G₂ : Type u) (_ : NonAssocRing G₁) (_ : StarRing G₁) (_ : Module K G₁)
      (_ : IsScalarTower K G₁ G₁) (_ : SMulCommClass K G₁ G₁) (_ : IsLinearStar K G₁)
      (_ : NonAssocRing G₂) (_ : StarRing G₂) (_ : Module K G₂) (_ : IsScalarTower K G₂ G₂)
      (_ : SMulCommClass K G₂ G₂) (_ : IsLinearStar K G₂) (_ : IsCompositionAlgebra K G₁)
      (_ : IsCompositionAlgebra K G₂) (e : A ≃ₗ[K] TensorProduct K G₁ G₂),
      IsSimple K A ∧
        (∀ x y : A, e (x * y) = e x * e y) ∧
        (∀ (g₁ : G₁) (g₂ : G₂), e.symm (star g₁ ⊗ₜ[K] star g₂) = star (e.symm (g₁ ⊗ₜ[K] g₂))) :=
  Iff.rfl
/-- **Smirnov's admissible-triple matrix class**: matrix algebra `AdmissibleMatrix t` of an
admissible cubic triple over `K` with `6` (and hence `2`) invertible. -/
@[expose] def IsSmirnovAdmissibleTriple : Prop :=
  ∃ (_ : Invertible (6 : K)) (J J' : Type u) (_ : AddCommGroup J) (_ : Module K J)
    (_ : AddCommGroup J') (_ : Module K J') (t : CubicTriple K J J')
    (e : A ≃ₗ[K] AdmissibleMatrix t),
    let _ : Invertible (2 : K) :=
      ⟨3 * ⅟(6 : K),
        by calc (3 * ⅟(6 : K)) * (2 : K) = (6 : K) * ⅟(6 : K) := by ring
          _ = 1 := mul_invOf_self 6,
        by calc (2 : K) * (3 * ⅟(6 : K)) = (6 : K) * ⅟(6 : K) := by ring
          _ = 1 := mul_invOf_self 6⟩
    IsAdmissibleTriple t ∧ IsMulStarEquiv e
/-- Definitional unfolding of `IsSmirnovAdmissibleTriple`. -/
theorem isSmirnovAdmissibleTriple_def : IsSmirnovAdmissibleTriple K A ↔
    ∃ (_ : Invertible (6 : K)) (J J' : Type u) (_ : AddCommGroup J) (_ : Module K J)
      (_ : AddCommGroup J') (_ : Module K J') (t : CubicTriple K J J')
      (e : A ≃ₗ[K] AdmissibleMatrix t),
      let _ : Invertible (2 : K) :=
        ⟨3 * ⅟(6 : K),
          by calc (3 * ⅟(6 : K)) * (2 : K) = (6 : K) * ⅟(6 : K) := by ring
            _ = 1 := mul_invOf_self 6,
          by calc (2 : K) * (3 * ⅟(6 : K)) = (6 : K) * ⅟(6 : K) := by ring
            _ = 1 := mul_invOf_self 6⟩
      IsAdmissibleTriple t ∧ IsMulStarEquiv e := Iff.rfl
/-- **Smirnov's $35$-dimensional octonion class**: the standard Cayley--Dickson $35$-dimensional
Smirnov octonion algebra `SmirnovAlgebra K` built from `TauCeti.CayleyDickson ℍ[K]`, which
coincides with the unique split $35$-dimensional Smirnov algebra $T(C)$ over any algebraically
closed field `K` with `2 ≠ 0` and furnishes a canonical non-split model over `ℚ`. -/
@[expose] def IsSmirnovOctonion : Prop :=
  ∃ (_ : Invertible (2 : K)) (e : A ≃ₗ[K] SmirnovAlgebra K), IsMulStarEquiv e
/-- Definitional unfolding of `IsSmirnovOctonion`. -/
theorem isSmirnovOctonion_def : IsSmirnovOctonion K A ↔
    ∃ (_ : Invertible (2 : K)) (e : A ≃ₗ[K] SmirnovAlgebra K), IsMulStarEquiv e := Iff.rfl
/-- **Smirnov's simple list**: nontrivial and belonging to one of the six canonical simple
structurable families over `K`. -/
@[expose] def IsSmirnovSimple : Prop :=
  Nontrivial A ∧
    (IsSmirnovAssociative K A ∨ IsSmirnovJordan K A ∨ IsSmirnovHermitian K A ∨
      IsSmirnovCompositionTensor K A ∨ IsSmirnovAdmissibleTriple K A ∨ IsSmirnovOctonion K A)
/-- Definitional unfolding of `IsSmirnovSimple`. -/
theorem isSmirnovSimple_def : IsSmirnovSimple K A ↔ Nontrivial A ∧
    (IsSmirnovAssociative K A ∨ IsSmirnovJordan K A ∨ IsSmirnovHermitian K A ∨
      IsSmirnovCompositionTensor K A ∨ IsSmirnovAdmissibleTriple K A ∨ IsSmirnovOctonion K A) :=
  Iff.rfl
/-- **Smirnov's semisimple list**: nontrivial and isomorphic to a finite direct product of
algebras satisfying `IsSmirnovSimple K`. -/
@[expose] def IsSmirnovSemisimple : Prop :=
  Nontrivial A ∧
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i)) (_ : ∀ i, StarRing (B i))
      (_ : ∀ i, Module K (B i)) (_ : ∀ i, IsScalarTower K (B i) (B i))
      (_ : ∀ i, SMulCommClass K (B i) (B i)) (_ : ∀ i, IsLinearStar K (B i))
      (e : A ≃ₗ[K] (∀ i : Fin n, B i)), (∀ i, IsSmirnovSimple K (B i)) ∧ IsMulStarEquiv e
/-- Definitional unfolding of `IsSmirnovSemisimple`. -/
theorem isSmirnovSemisimple_def : IsSmirnovSemisimple K A ↔ Nontrivial A ∧
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i)) (_ : ∀ i, StarRing (B i))
      (_ : ∀ i, Module K (B i)) (_ : ∀ i, IsScalarTower K (B i) (B i))
      (_ : ∀ i, SMulCommClass K (B i) (B i)) (_ : ∀ i, IsLinearStar K (B i))
      (e : A ≃ₗ[K] (∀ i : Fin n, B i)), (∀ i, IsSmirnovSimple K (B i)) ∧ IsMulStarEquiv e :=
  Iff.rfl

variable {K A}
/-- Every algebra satisfying `IsSmirnovAssociative` is associative. -/
theorem mul_assoc_of_isSmirnovAssociative (h : IsSmirnovAssociative K A) (x y z : A) :
    x * y * z = x * (y * z) := by
  obtain ⟨_, _, _, _, _, _, _, e, -, he⟩ := h; apply e.injective; simp only [he.1, mul_assoc]
/-- Every algebra satisfying `IsSmirnovJordan` is commutative. -/
theorem mul_comm_of_isSmirnovJordan (h : IsSmirnovJordan K A) (x y : A) : x * y = y * x := by
  obtain ⟨_, _, _, _, _, _, _, _, e, -, he⟩ := h
  apply e.injective; rw [he.1, he.1, mul_comm]
/-- Every algebra satisfying `IsSmirnovJordan` carries the trivial involution `star x = x`. -/
theorem trivialStar_of_isSmirnovJordan (h : IsSmirnovJordan K A) (x : A) : star x = x := by
  obtain ⟨_, _, _, _, _, _, _, _, e, -, he⟩ := h
  apply e.injective; rw [he.2, star_trivial]
/-- Every algebra satisfying `IsSmirnovOctonion` has `K`-dimension `35`. -/
theorem finrank_eq_of_isSmirnovOctonion (h : IsSmirnovOctonion K A) : Module.finrank K A = 35 := by
  obtain ⟨_, e, _⟩ := h; rw [e.finrank_eq, SmirnovAlgebra.finrank_smirnovAlgebra]
/-- Every algebra satisfying `IsSmirnovSimple K A` satisfies `IsSmirnovSemisimple K A` via the
single-factor product `Fin 1 → A`. -/
theorem IsSmirnovSimple.toIsSmirnovSemisimple [IsScalarTower K A A] [SMulCommClass K A A]
    [IsLinearStar K A] (h : IsSmirnovSimple K A) : IsSmirnovSemisimple K A := by
  let e : A ≃ₗ[K] (Fin 1 → A) :=
    { toFun := fun a _ ↦ a, invFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  exact ⟨h.1, 1, fun _ ↦ A, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, e, fun _ ↦ h,
    ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
end SmirnovClasses

/-- Every star-simple unital associative `K`-algebra with `K`-linear involution satisfies
`IsSmirnovAssociative K A`. -/
theorem isSmirnovAssociative_of_ring (K A : Type u) [Field K] [Ring A] [StarRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [IsLinearStar K A] (hsimple : IsSimple K A) :
    IsSmirnovAssociative K A :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearEquiv.refl K A, hsimple, isMulStarEquiv_refl K A⟩

/-- Every simple associative ring with a `K`-linear `StarRing` involution satisfies
`IsSmirnovAssociative K A`. -/
theorem isSmirnovAssociative_of_isSimpleRing (K A : Type u) [Field K] [Ring A] [StarRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [IsLinearStar K A]
    [IsSimpleRing A] : IsSmirnovAssociative K A :=
  isSmirnovAssociative_of_ring K A (isSimple_of_isSimpleRing K A)

private lemma smirnov_diag_symTensor_val {K : Type*} [Field K] [Invertible (2 : K)]
    (i p q : Fin 7) :
    (symTensor (ImagOct.basisVec (R := K) i) (ImagOct.basisVec i)).val p q =
      if p = i ∧ q = i then 1 else 0 := by
  rw [symTensor_apply, ImagOct.basisVec_toFun, ImagOct.basisVec_toFun]
  by_cases hp : p = i <;> by_cases hq : q = i <;> simp [hp, hq, ← two_mul]

private lemma smirnov_sum_diag_symTensor {K : Type*} [Field K] [Invertible (2 : K)] :
    (∑ i : Fin 7, SmirnovAlgebra.ofH
      (symTensor (ImagOct.basisVec (R := K) i) (ImagOct.basisVec i))) =
      (-(16 : K)) • (1 : SmirnovAlgebra K) := by
  have h16 : (16 : K) * (⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K)) = 1 := by
    calc (16 : K) * (⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K)) =
        ((2 : K) * ⅟(2 : K)) ^ 4 := by ring
      _ = 1 := by rw [mul_invOf_self]; ring
  ext p q
  · simp only [SmirnovAlgebra.smul_h, SmirnovAlgebra.one_h, SmirnovSym.smul_val,
      SmirnovAlgebra.oneMatrix_apply, smul_eq_mul]
    have hsum : (∑ i : Fin 7, (symTensor (ImagOct.basisVec (R := K) i)
        (ImagOct.basisVec i)).val p q) =
        ∑ i : Fin 7, (if p = i ∧ q = i then (1 : K) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ smirnov_diag_symTensor_val i p q
    change (∑ i : Fin 7, (symTensor (ImagOct.basisVec (R := K) i)
        (ImagOct.basisVec i)).val p q) =
      -(16 : K) * (if p = q then -(⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K)) else 0)
    rw [hsum]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, ↓reduceIte, mul_neg, neg_mul, neg_neg, h16]
      rw [Finset.sum_eq_single p (fun i _ hpi ↦ by simp [Ne.symm hpi])
        (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
      simp
    · simp only [hpq, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hpi : p = i
        · subst hpi; simp [Ne.symm hpq]
        · simp [hpi]
  · have hs : (∑ i : Fin 7, SmirnovAlgebra.ofH
        (symTensor (ImagOct.basisVec (R := K) i) (ImagOct.basisVec i))).s = 0 := by
      rw [Fin.sum_univ_seven]
      simp only [SmirnovAlgebra.add_s, SmirnovAlgebra.ofH_s, add_zero]
    simp [hs]

private lemma smirnov_ofH_mem_of_mem {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (SmirnovAlgebra K)} (hI : IsStarIdeal K I) {x : SmirnovAlgebra K}
    (hx : x ∈ I) : SmirnovAlgebra.ofH x.h ∈ I := by
  have hsum : x + star x = (2 : K) • SmirnovAlgebra.ofH x.h := by
    ext <;> simp [two_smul]
  have hmem := I.smul_mem (⅟(2 : K)) (I.add_mem hx (hI.2.2 x hx))
  rwa [hsum, smul_smul, invOf_mul_self, one_smul] at hmem

private lemma smirnov_ofS_mem_of_mem {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (SmirnovAlgebra K)} (hI : IsStarIdeal K I) {x : SmirnovAlgebra K}
    (hx : x ∈ I) : SmirnovAlgebra.ofS x.s ∈ I := by
  have hdiff : x - star x = (2 : K) • SmirnovAlgebra.ofS x.s := by
    ext <;> simp [two_smul]
  have hmem := I.smul_mem (⅟(2 : K)) (I.sub_mem hx (hI.2.2 x hx))
  rwa [hdiff, smul_smul, invOf_mul_self, one_smul] at hmem

private lemma smirnov_one_mem_of_basisVec {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (SmirnovAlgebra K)} (hI : IsStarIdeal K I) {i : Fin 7}
    (hi : SmirnovAlgebra.ofS (ImagOct.basisVec i) ∈ I) :
    (1 : SmirnovAlgebra K) ∈ I := by
  let Eii : SmirnovSym K := symTensor (ImagOct.basisVec i) (ImagOct.basisVec i)
  have hEii : SmirnovAlgebra.ofH Eii ∈ I := by
    have hsq : SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) i) *
        SmirnovAlgebra.ofS (ImagOct.basisVec i) = SmirnovAlgebra.ofH Eii := by
      ext <;> simp [SmirnovAlgebra.mul_def, SmirnovAlgebra.odot_def, Eii]
    exact hsq ▸ hI.1 _ _ hi
  have hall : ∀ p : Fin 7, SmirnovAlgebra.ofS (ImagOct.basisVec p) ∈ I := by
    intro p
    have hprod : SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) p) * SmirnovAlgebra.ofH Eii +
        SmirnovAlgebra.ofH Eii * SmirnovAlgebra.ofS (ImagOct.basisVec p) =
        (2 : K) • SmirnovAlgebra.ofS
          (SmirnovAlgebra.odotSH (ImagOct.basisVec p) Eii) := by
      ext <;> simp [SmirnovAlgebra.mul_def, SmirnovAlgebra.odot_def,
        SmirnovAlgebra.bracket_def, two_smul]
    have hodot : SmirnovAlgebra.odotSH (ImagOct.basisVec (R := K) p) Eii =
        (if p = i then -(4 : K) else -(2 : K)) • ImagOct.basisVec p := by
      ext r
      simp only [SmirnovAlgebra.odotSH_apply, ImagOct.smul_toFun, smul_eq_mul,
        ImagOct.basisVec_toFun]
      have htr : (∑ a : Fin 7, Eii.val a a) = 1 := by
        have hsum : (∑ a : Fin 7, Eii.val a a) =
            ∑ a : Fin 7, (if a = i ∧ a = i then (1 : K) else 0) :=
          Finset.sum_congr rfl fun a _ ↦ smirnov_diag_symTensor_val i a a
        rw [hsum, Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai])
          (fun hi' ↦ (hi' (Finset.mem_univ i)).elim)]
        simp
      have hrow : (∑ a : Fin 7, Eii.val r a * (if a = p then (1 : K) else 0)) = Eii.val r p := by
        rw [Finset.sum_eq_single p (fun a _ hap ↦ by simp [hap])
          (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
        simp
      rw [htr, hrow, smirnov_diag_symTensor_val]
      by_cases hpi : p = i
      · subst hpi
        by_cases hrp : r = p <;> simp [hrp]; ring
      · by_cases hrp : r = p <;> by_cases hri : r = i <;> simp [hpi, hrp, hri]
    have hmem2 : (2 : K) • SmirnovAlgebra.ofS
        (SmirnovAlgebra.odotSH (ImagOct.basisVec p) Eii) ∈ I :=
      hprod ▸ I.add_mem (hI.1 _ _ hEii) (hI.2.1 _ hEii _)
    have hmem : SmirnovAlgebra.ofS
        ((if p = i then -(4 : K) else -(2 : K)) • ImagOct.basisVec p) ∈ I := by
      have hm := I.smul_mem (⅟(2 : K)) hmem2
      rwa [smul_smul, invOf_mul_self, one_smul, hodot] at hm
    by_cases hpi : p = i
    · have hcoef : (if p = i then -(4 : K) else -(2 : K)) = -(4 : K) := by simp [hpi]
      rw [hcoef, map_smul] at hmem
      have hmem' := I.smul_mem (-(⅟(2 : K) * ⅟(2 : K))) hmem
      have h4 : -(⅟(2 : K) * ⅟(2 : K)) * -(4 : K) = 1 := by
        calc -(⅟(2 : K) * ⅟(2 : K)) * -(4 : K) = ((2 : K) * ⅟(2 : K)) ^ 2 := by ring
          _ = 1 := by rw [mul_invOf_self]; ring
      rwa [smul_smul, h4, one_smul] at hmem'
    · have hcoef : (if p = i then -(4 : K) else -(2 : K)) = -(2 : K) := by simp [hpi]
      rw [hcoef, map_smul] at hmem
      have hmem' := I.smul_mem (-⅟(2 : K)) hmem
      have h2 : (-⅟(2 : K)) * -(2 : K) = 1 := by
        calc (-⅟(2 : K)) * -(2 : K) = (2 : K) * ⅟(2 : K) := by ring
          _ = 1 := mul_invOf_self 2
      rwa [smul_smul, h2, one_smul] at hmem'
  have hallH : ∀ p : Fin 7,
      SmirnovAlgebra.ofH (symTensor (ImagOct.basisVec (R := K) p) (ImagOct.basisVec p)) ∈ I := by
    intro p
    have hsq : SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) p) *
        SmirnovAlgebra.ofS (ImagOct.basisVec p) =
        SmirnovAlgebra.ofH (symTensor (ImagOct.basisVec p) (ImagOct.basisVec p)) := by
      ext <;> simp [SmirnovAlgebra.mul_def, SmirnovAlgebra.odot_def]
    exact hsq ▸ hI.1 _ _ (hall p)
  have hsum : (-(16 : K)) • (1 : SmirnovAlgebra K) ∈ I :=
    smirnov_sum_diag_symTensor (K := K) ▸ I.sum_mem fun p _ ↦ hallH p
  have h16 : (-(⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K))) * -(16 : K) = 1 := by
    calc (-(⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K))) * -(16 : K) =
        ((2 : K) * ⅟(2 : K)) ^ 4 := by ring
      _ = 1 := by rw [mul_invOf_self]; ring
  have hm := I.smul_mem (-(⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K))) hsum
  rwa [smul_smul, h16, one_smul] at hm

private lemma smirnov_one_mem_of_ofS {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (SmirnovAlgebra K)} (hI : IsStarIdeal K I) {s : ImagOct K}
    (hs0 : s ≠ 0) (hs : SmirnovAlgebra.ofS s ∈ I) : (1 : SmirnovAlgebra K) ∈ I := by
  have hex : ∃ j : Fin 7, s.toFun j ≠ 0 := by
    by_contra hall; push Not at hall; exact hs0 (ImagOct.ext (funext hall))
  obtain ⟨j, hj⟩ := hex
  have hbr : ∀ {u : ImagOct K} (v : ImagOct K), SmirnovAlgebra.ofS u ∈ I →
      SmirnovAlgebra.ofS (malcevBracket u v) ∈ I := by
    intro u v hu
    have heq : SmirnovAlgebra.ofS u * SmirnovAlgebra.ofS v -
        SmirnovAlgebra.ofS v * SmirnovAlgebra.ofS u =
        SmirnovAlgebra.ofS (malcevBracket u v) := by
      rw [SmirnovAlgebra.commutator_eq_bracket]; ext <;> simp [SmirnovAlgebra.bracket_def]
    exact heq ▸ I.sub_mem (hI.2.1 _ hu _) (hI.1 _ _ hu)
  have hdbl : SmirnovAlgebra.ofS (malcevBracket (malcevBracket s (ImagOct.basisVec j))
      (ImagOct.basisVec j)) ∈ I := hbr _ (hbr _ hs)
  have hid : malcevBracket (malcevBracket s (ImagOct.basisVec (R := K) j)) (ImagOct.basisVec j) =
      -(4 : K) • s + (4 * s.toFun j) • ImagOct.basisVec j := by
    have hform : malcevForm (ImagOct.basisVec (R := K) j) (ImagOct.basisVec j) = -(4 : K) := by
      simp
    rw [malcevBracket_double_right, hform, malcevForm_comm, malcevForm_basisVec_left]
    ext k; simp only [ImagOct.sub_toFun, ImagOct.add_toFun, ImagOct.smul_toFun, smul_eq_mul]; ring
  have hmem : (4 * s.toFun j) • SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) j) ∈ I := by
    have heq : (4 : K) • SmirnovAlgebra.ofS s + SmirnovAlgebra.ofS
        (malcevBracket (malcevBracket s (ImagOct.basisVec (R := K) j)) (ImagOct.basisVec j)) =
        (4 * s.toFun j) • SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) j) := by
      rw [hid, map_add, map_smul, map_smul]
      ext k <;> simp only [SmirnovAlgebra.add_h, SmirnovAlgebra.add_s, SmirnovAlgebra.smul_h,
        SmirnovAlgebra.smul_s, SmirnovAlgebra.ofS_h, SmirnovAlgebra.ofS_s, smul_zero, add_zero,
        ImagOct.add_toFun, ImagOct.smul_toFun, smul_eq_mul]
      ring
    exact heq ▸ I.add_mem (I.smul_mem 4 hs) hdbl
  have h2ne : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h4j : (4 : K) * s.toFun j ≠ 0 := by
    refine mul_ne_zero ?_ hj
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  have hbasis : SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) j) ∈ I := by
    have hm := I.smul_mem (4 * s.toFun j)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ h4j, one_smul] at hm
  exact smirnov_one_mem_of_basisVec hI hbasis

private lemma smirnov_one_mem_of_ofH {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (SmirnovAlgebra K)} (hI : IsStarIdeal K I) {M : SmirnovSym K}
    (hM0 : M ≠ 0) (hM : SmirnovAlgebra.ofH M ∈ I) : (1 : SmirnovAlgebra K) ∈ I := by
  have hoff : ∀ {N : SmirnovSym K}, SmirnovAlgebra.ofH N ∈ I →
      (∃ p q : Fin 7, p ≠ q ∧ N.val p q ≠ 0) → (1 : SmirnovAlgebra K) ∈ I := by
    rintro N hN ⟨p, q, hpq, hNpq⟩
    have hprod : SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) p) * SmirnovAlgebra.ofH N +
        SmirnovAlgebra.ofH N * SmirnovAlgebra.ofS (ImagOct.basisVec p) =
        (2 : K) • SmirnovAlgebra.ofS (SmirnovAlgebra.odotSH (ImagOct.basisVec p) N) := by
      ext <;> simp [SmirnovAlgebra.mul_def, SmirnovAlgebra.odot_def,
        SmirnovAlgebra.bracket_def, two_smul]
    have hodotI : SmirnovAlgebra.ofS (SmirnovAlgebra.odotSH (ImagOct.basisVec (R := K) p) N) ∈
        I := by
      have hm := I.smul_mem (⅟(2 : K)) (hprod ▸ I.add_mem (hI.1 _ _ hN) (hI.2.1 _ hN _))
      rwa [smul_smul, invOf_mul_self, one_smul] at hm
    have hq0 : (SmirnovAlgebra.odotSH (ImagOct.basisVec (R := K) p) N).toFun q ≠ 0 := by
      have hq_zero : (if q = p then (1 : K) else 0) = 0 := by simp [hpq.symm]
      rw [SmirnovAlgebra.odotSH_apply, ImagOct.basisVec_toFun, hq_zero]
      have hrow : (∑ i : Fin 7, N.val q i * (ImagOct.basisVec (R := K) p).toFun i) =
          N.val q p := by
        rw [Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip])
          (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
        simp
      rw [hrow, mul_zero, zero_sub, neg_ne_zero, N.symm q p]
      exact mul_ne_zero (Invertible.ne_zero 2) hNpq
    exact smirnov_one_mem_of_ofS hI (fun h0 ↦ hq0 (by simp [h0])) hodotI
  by_cases hdiag : ∃ p q : Fin 7, p ≠ q ∧ M.val p q ≠ 0
  · exact hoff hM hdiag
  · push Not at hdiag
    by_cases hscalar : ∃ i : Fin 7, i ≠ 0 ∧ M.val 0 0 ≠ M.val i i
    · obtain ⟨i, hi0, hM0i⟩ := hscalar
      let M' := SmirnovAlgebra.bracketSH (ImagOct.basisVec (R := K) (octTarget 0 i)) M
      have hM'I : SmirnovAlgebra.ofH M' ∈ I := by
        have hcomm : SmirnovAlgebra.ofS (ImagOct.basisVec (R := K) (octTarget 0 i)) *
            SmirnovAlgebra.ofH M -
            SmirnovAlgebra.ofH M * SmirnovAlgebra.ofS (ImagOct.basisVec (octTarget 0 i)) =
            SmirnovAlgebra.ofH M' := by
          rw [SmirnovAlgebra.commutator_eq_bracket]
          ext <;> simp [SmirnovAlgebra.bracket_def, M']
        exact hcomm ▸ I.sub_mem (hI.1 _ _ hM) (hI.2.1 _ hM _)
      have hM'0i : M'.val 0 i ≠ 0 := by
        rw [SmirnovAlgebra.bracketSH_malcevBasis_target_zero_apply M hi0]
        have hsign : (octSign 0 i : K) ≠ 0 := by
          have hs : octSign 0 i * octSign 0 i = 1 := octSign_mul_self hi0.symm
          intro h0
          have hs0 := congrArg (Int.cast (R := K)) hs
          simp only [Int.cast_mul, Int.cast_one, h0, mul_zero] at hs0
          exact zero_ne_one hs0
        exact mul_ne_zero (mul_ne_zero (Invertible.ne_zero 2) hsign) (sub_ne_zero.mpr hM0i)
      exact hoff hM'I ⟨0, i, hi0.symm, hM'0i⟩
    · push Not at hscalar
      have hM00 : M.val 0 0 ≠ 0 := by
        intro h0
        apply hM0
        ext p q
        by_cases hpq : p = q
        · subst hpq
          by_cases hp0 : p = 0
          · subst hp0; simp [h0]
          · simp [← hscalar p hp0, h0]
        · simp [hdiag p q hpq]
      have hsc : SmirnovAlgebra.ofH M = (-(16 : K) * M.val 0 0) • (1 : SmirnovAlgebra K) := by
        have h16 : (16 : K) * (⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K)) = 1 := by
          calc (16 : K) * (⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K) * ⅟(2 : K)) =
              ((2 : K) * ⅟(2 : K)) ^ 4 := by ring
            _ = 1 := by rw [mul_invOf_self]; ring
        ext p q
        · simp only [SmirnovAlgebra.ofH_h, SmirnovAlgebra.smul_h, SmirnovAlgebra.one_h,
            SmirnovSym.smul_val, SmirnovAlgebra.oneMatrix_apply, smul_eq_mul]
          by_cases hpq : p = q
          · subst hpq
            simp only [↓reduceIte, mul_neg, neg_mul, neg_neg]
            have hpd : M.val p p = M.val 0 0 := by
              by_cases hp0 : p = 0
              · subst hp0; rfl
              · exact (hscalar p hp0).symm
            rw [hpd]
            calc M.val 0 0 = 1 * M.val 0 0 := (one_mul _).symm
              _ = (16 * (⅟2 * ⅟2 * ⅟2 * ⅟2)) * M.val 0 0 := by rw [h16]
              _ = 16 * M.val 0 0 * (⅟2 * ⅟2 * ⅟2 * ⅟2) := by ring
          · simp [hpq, hdiag p q hpq]
        · simp
      have h2ne : (2 : K) ≠ 0 := Invertible.ne_zero 2
      have h16ne : -(16 : K) * M.val 0 0 ≠ 0 := by
        refine mul_ne_zero (neg_ne_zero.mpr ?_) hM00
        rw [show (16 : K) = 2 * 2 * 2 * 2 by norm_num]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne) h2ne
      have hm := I.smul_mem (-(16 : K) * M.val 0 0)⁻¹ (hsc ▸ hM)
      rwa [smul_smul, inv_mul_cancel₀ h16ne, one_smul] at hm

/-- Over any field `K` in which `2` is invertible, Smirnov's $35$-dimensional octonion algebra
`SmirnovAlgebra K` is star-simple. -/
theorem isSimple_smirnovAlgebra (K : Type*) [Field K] [Invertible (2 : K)] :
    IsSimple K (SmirnovAlgebra K) := by
  refine ⟨hasNonZeroMul_of_nontrivial (SmirnovAlgebra K), fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have h1 : (1 : SmirnovAlgebra K) ∈ I := by
      by_cases hs : x.s = 0
      · have hh : x.h ≠ 0 := fun hh0 ↦ hx0 (SmirnovAlgebra.ext hh0 hs)
        exact smirnov_one_mem_of_ofH hI hh (smirnov_ofH_mem_of_mem hI hxI)
      · exact smirnov_one_mem_of_ofS hI hs (smirnov_ofS_mem_of_mem hI hxI)
    rw [eq_top_iff]
    intro y _
    simpa only [mul_one] using hI.1 y 1 h1

private lemma isSimple_admissibleMatrix {K J J' : Type*} [Field K] [AddCommGroup J] [Module K J]
    [AddCommGroup J'] [Module K J'] [Invertible (2 : K)] [Invertible (6 : K)]
    {t : CubicTriple K J J'} (ht : IsAdmissibleTriple t) :
    IsSimple K (AdmissibleMatrix t) := by
  refine ⟨hasNonZeroMul_of_nontrivial (AdmissibleMatrix t), fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have he11_of_smul : ∀ c : K, c ≠ 0 → c • AdmissibleMatrix.e11 t ∈ I →
        AdmissibleMatrix.e11 t ∈ I := fun c hc hmem ↦ by
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using I.smul_mem c⁻¹ hmem
    have he11_of_a : ∀ y ∈ I, y.a ≠ 0 → AdmissibleMatrix.e11 t ∈ I := fun y hyI hya ↦ by
      have hprod : (AdmissibleMatrix.e11 t * y) * AdmissibleMatrix.e11 t =
          y.a • AdmissibleMatrix.e11 t := by ext <;> simp
      exact he11_of_smul y.a hya (hprod ▸ hI.2.1 _ (hI.1 _ y hyI) (AdmissibleMatrix.e11 t))
    have he11 : AdmissibleMatrix.e11 t ∈ I := by
      by_cases hxa : x.a = 0
      · by_cases hxb : x.b = 0
        · by_cases hxj : x.j = 0
          · have hxj' : x.j' ≠ 0 := fun hxj' ↦ hx0 (by ext <;> simp [hxa, hxb, hxj, hxj'])
            have hex : ∃ k : J, t.traceForm k x.j' ≠ 0 := by
              by_contra! hall
              exact hxj' (ht.traceForm_nondeg_right x.j' hall)
            obtain ⟨k, hk⟩ := hex
            have hprod : AdmissibleMatrix.ofJ t k * (x * AdmissibleMatrix.e11 t) =
                t.traceForm k x.j' • AdmissibleMatrix.e11 t := by
              ext <;> simp [hxa]
            exact he11_of_smul _ hk (hprod ▸ hI.1 _ _ (hI.2.1 x hxI _))
          · have hex : ∃ k' : J', t.traceForm x.j k' ≠ 0 := by
              by_contra! hall
              exact hxj (ht.traceForm_nondeg_left x.j hall)
            obtain ⟨k', hk'⟩ := hex
            have hprod : (AdmissibleMatrix.e11 t * x) * AdmissibleMatrix.ofJ' t k' =
                t.traceForm x.j k' • AdmissibleMatrix.e11 t := by
              ext <;> simp [hxa]
            exact he11_of_smul _ hk' (hprod ▸ hI.2.1 _ (hI.1 _ x hxI) _)
        · exact he11_of_a (star x) (hI.2.2 x hxI) hxb
      · exact he11_of_a x hxI hxa
    have he22 : AdmissibleMatrix.e22 t ∈ I := AdmissibleMatrix.star_e11 t ▸ hI.2.2 _ he11
    have hone : (1 : AdmissibleMatrix t) ∈ I :=
      AdmissibleMatrix.e11_add_e22 t ▸ I.add_mem he11 he22
    rw [eq_top_iff]
    intro y _
    simpa only [mul_one] using hI.1 y 1 hone

/-- Every algebra in Smirnov's simple list `IsSmirnovSimple K A` is star-simple over `K`. -/
theorem IsSmirnovSimple.isSimple {K A : Type u} [Field K] [NonAssocRing A] [StarRing A]
    [Module K A] (h : IsSmirnovSimple K A) : IsSimple K A := by
  rcases h.2 with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨_, _, _, _, _, _, _, _, hB, he⟩ := h1
    exact he.isSimple_iff.mpr hB
  · obtain ⟨_, _, _, _, _, _, _, _, _, hJ, he⟩ := h2
    exact he.isSimple_iff.mpr hJ
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, he⟩ := h3
    exact he.isSimple_iff.mpr hH
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hA, -, -⟩ := h4
    exact hA
  · obtain ⟨_, _, _, _, _, _, _, _, _, ht, he⟩ := h5
    let _ : Invertible (2 : K) :=
      ⟨3 * ⅟(6 : K),
        by calc (3 * ⅟(6 : K)) * (2 : K) = (6 : K) * ⅟(6 : K) := by ring
          _ = 1 := mul_invOf_self 6,
        by calc (2 : K) * (3 * ⅟(6 : K)) = (6 : K) * ⅟(6 : K) := by ring
          _ = 1 := mul_invOf_self 6⟩
    exact he.isSimple_iff.mpr (isSimple_admissibleMatrix ht)
  · obtain ⟨_, _, he⟩ := h6
    exact he.isSimple_iff.mpr (isSimple_smirnovAlgebra K)

/-- Every algebra in Smirnov's simple list `IsSmirnovSimple K A` with `K`-linear involution is
semisimple over `K`. -/
theorem IsSmirnovSimple.isSemisimple {K A : Type u} [Field K] [NonAssocRing A] [StarRing A]
    [Module K A] [IsLinearStar K A] (h : IsSmirnovSimple K A) : IsSemisimple K A :=
  h.isSimple.isSemisimple

/-! ### 3. Concrete positive and negative witnesses -/

section Witnesses

/-- Every field `K` equipped with a `StarRing` structure is simple. -/
theorem isSimple_field (K : Type*) [Field K] [StarRing K] : IsSimple K K := by
  refine ⟨hasNonZeroMul_of_nontrivial K, fun I _ ↦ ?_⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right; obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
    rw [eq_top_iff]; intro y _
    have hmem := I.smul_mem (y * x⁻¹) hxI
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at hmem
/-- Every field `K` equipped with a `StarRing` structure is semisimple (without assuming
`IsLinearStar K K`). -/
theorem isSemisimple_field (K : Type*) [Field K] [StarRing K] : IsSemisimple K K := by
  refine ⟨inferInstance, fun I ⟨_, n, hn⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hne
  have h1 : (1 : K) ∈ I := by
    simpa only [smul_eq_mul, inv_mul_cancel₀ hx0] using I.smul_mem x⁻¹ hxI
  have hidem : ∀ k : ℕ, (1 : K) ∈ derivedSeries K I k := fun k ↦ by
    induction k with
    | zero => exact h1
    | succ _ ih => rw [derivedSeries_succ, ← one_mul (1 : K)]; exact mul_mem_prodSubmodule ih ih
  exact one_ne_zero ((Submodule.mem_bot K).mp (hn ▸ hidem n))
/-- Negative simplicity witness: for any nontrivial commutative star-ring `R`, `R × R` is not
simple (`R × {0}` is a proper nonzero star-ideal). -/
theorem not_isSimple_prod (R : Type*) [CommRing R] [Nontrivial R] [StarRing R] :
    ¬ IsSimple R (R × R) := by
  intro h
  let I : Submodule R (R × R) := LinearMap.ker (LinearMap.snd R R R)
  have hI : IsStarIdeal R I :=
    ⟨fun _ _ hx ↦ by simp only [I, LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢; simp [hx],
     fun _ hx _ ↦ by simp only [I, LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢; simp [hx],
     fun _ hx ↦ by simp only [I, LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢; simp [hx]⟩
  rcases h.2 I hI with hbot | htop
  · have h10 : ((1 : R), (0 : R)) ∈ (⊥ : Submodule R (R × R)) := hbot ▸ rfl
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot R).mp h10))
  · exact one_ne_zero (htop.symm ▸ Submodule.mem_top : ((0 : R), (1 : R)) ∈ I)
/-- Separation witness: over any field `K` with `StarRing`, `K × K` is semisimple (despite failing
`IsSimple K (K × K)`). -/
theorem isSemisimple_prod_field (K : Type*) [Field K] [StarRing K] : IsSemisimple K (K × K) := by
  refine ⟨⟨⟨(1, 0), (0, 0), fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩⟩, fun I hI ↦ ?_⟩
  by_contra hne
  obtain ⟨⟨a, b⟩, habI, hab0⟩ := (Submodule.ne_bot_iff I).mp hne
  obtain ⟨n, hn⟩ := hI.2
  have hidem : ∀ e : K × K, e ∈ I → e * e = e → ∀ k : ℕ, e ∈ derivedSeries K I k := by
    intro e he hee k; induction k with
    | zero => exact he
    | succ _ ih => rw [derivedSeries_succ, ← hee]; exact mul_mem_prodSubmodule ih ih
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb0 ↦ hab0 (Prod.ext ha hb0)
    have h01 : ((0 : K), (1 : K)) ∈ I := by
      simpa [inv_mul_cancel₀ hb] using hI.1.1 (0, b⁻¹) (a, b) habI
    exact one_ne_zero (congrArg Prod.snd ((Submodule.mem_bot K).mp
      (hn ▸ hidem (0, 1) h01 (by ext <;> simp) n)))
  · have h10 : ((1 : K), (0 : K)) ∈ I := by
      simpa [inv_mul_cancel₀ ha] using hI.1.1 (a⁻¹, 0) (a, b) habI
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot K).mp
      (hn ▸ hidem (1, 0) h10 (by ext <;> simp) n)))
/-- Negative semisimplicity witness: any nontrivial algebra with identically zero multiplication is
not semisimple (`derivedSeries R ⊤ 1 = ⊥`). -/
theorem not_isSemisimple_of_mul_eq_zero (R A : Type*) [Semiring R] [NonUnitalNonAssocRing A]
    [StarRing A] [Module R A] [Nontrivial A] (hmul : ∀ x y : A, x * y = 0) :
    ¬ IsSemisimple R A := by
  intro hss
  have hsolv : IsSolvableStarIdeal R (⊤ : Submodule R A) := by
    refine ⟨isStarIdeal_top R, 1, eq_bot_iff.mpr ?_⟩
    rw [derivedSeries_succ, derivedSeries_zero, prodSubmodule_def, Submodule.span_le]
    rintro z ⟨x, -, y, -, rfl⟩; simp [hmul x y]
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx ((Submodule.mem_bot R).mp (hss.2 ⊤ hsolv ▸ Submodule.mem_top))
/-- Concrete unital negative semisimplicity witness: the degenerate Hermitian structurable algebra
`HermitianAlgebra (0 : AssocHermitianForm ℚ ℚ)` is not semisimple. -/
theorem not_isSemisimple_hermitianAlgebra_zero_rat :
    ¬ IsSemisimple ℚ (HermitianAlgebra (0 : AssocHermitianForm ℚ ℚ)) := by
  intro hss
  let h0 : AssocHermitianForm ℚ ℚ := 0
  let I : Submodule ℚ (HermitianAlgebra h0) := LinearMap.range (HermitianAlgebra.inr ℚ h0)
  have hI : IsStarIdeal ℚ I :=
    ⟨fun a _ ⟨w, hw⟩ ↦ ⟨star a.fst • w, by subst hw; ext <;> simp [h0]⟩,
     fun _ ⟨w, hw⟩ a ↦ ⟨a.fst • w, by subst hw; ext <;> simp [h0]⟩,
     fun _ ⟨w, hw⟩ ↦ ⟨w, by subst hw; ext <;> simp⟩⟩
  have hsolv : IsSolvableStarIdeal ℚ I := by
    refine ⟨hI, 1, eq_bot_iff.mpr ?_⟩
    rw [derivedSeries_succ, derivedSeries_zero, prodSubmodule_def, Submodule.span_le]
    rintro z ⟨_, ⟨w₁, rfl⟩, _, ⟨w₂, rfl⟩, rfl⟩
    have hmul0 : HermitianAlgebra.inr ℚ h0 w₁ * HermitianAlgebra.inr ℚ h0 w₂ = 0 := by
      ext <;> simp [h0]
    simp [hmul0]
  have h1 : HermitianAlgebra.inr ℚ h0 1 ∈ (⊥ : Submodule ℚ (HermitianAlgebra h0)) :=
    hss.2 I hsolv ▸ ⟨1, rfl⟩
  exact one_ne_zero (congrArg HermitianAlgebra.snd ((Submodule.mem_bot ℚ).mp h1))

section SpinFactorWitnesses
open scoped PaperLib.CommJordan

/-- Over any field `K`, the spin factor
`PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin K)` is star-simple. -/
theorem isSimple_spinFactor_dotBilin (K : Type*) [Field K] :
    IsSimple K (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin K)) := by
  refine ⟨hasNonZeroMul_of_nontrivial _, fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · exact Or.inr
      (PaperLib.CommJordan.ideal_eq_top_spinFactor_dotBilin hbot fun x hx y ↦ hI.2.1 x hx y)

end SpinFactorWitnesses

/-- `HermitianAlgebra (AssocHermitianForm.selfForm M₂(ℚ))` is star-simple over `ℚ`. -/
theorem isSimple_hermitianAlgebra_selfForm_matrixRat2 :
    IsSimple ℚ (HermitianAlgebra (AssocHermitianForm.selfForm (Matrix (Fin 2) (Fin 2) ℚ))) := by
  let E := Matrix (Fin 2) (Fin 2) ℚ
  let h := AssocHermitianForm.selfForm E
  refine ⟨hasNonZeroMul_of_nontrivial (HermitianAlgebra h), fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have hex : ∃ b : E, b ≠ 0 ∧ HermitianAlgebra.inl ℚ h b ∈ I := by
      by_cases hxf : x.fst = 0
      · have hxs : x.snd ≠ 0 := fun h0 ↦ hx0 (HermitianAlgebra.ext hxf h0)
        refine ⟨x.snd, hxs, ?_⟩
        have hx_eq : x = HermitianAlgebra.inr ℚ h x.snd := HermitianAlgebra.ext hxf rfl
        have hprod : HermitianAlgebra.inr ℚ h (1 : E) * x =
            HermitianAlgebra.inl ℚ h x.snd := by
          rw [hx_eq, HermitianAlgebra.inr_mul_inr]
          simp [h]
        exact hprod ▸ hI.1 _ x hxI
      · by_contra! hall
        have hall0 : ∀ a : E, a * x.fst - star x.fst * star a = 0 := by
          intro a
          have hmem : HermitianAlgebra.inl ℚ h a * x - star (HermitianAlgebra.inl ℚ h a * x) ∈
              I := I.sub_mem (hI.1 _ x hxI) (hI.2.2 _ (hI.1 _ x hxI))
          have heq : HermitianAlgebra.inl ℚ h a * x - star (HermitianAlgebra.inl ℚ h a * x) =
              HermitianAlgebra.inl ℚ h (a * x.fst - star x.fst * star a) := by
            ext <;> simp [star_mul]
          by_contra hne
          exact hall _ hne (heq ▸ hmem)
        have hsymm : star x.fst = x.fst := by
          have h1 := hall0 1
          simpa using (sub_eq_zero.mp h1).symm
        let e00 : E := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
        let e01 : E := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
        let e10 : E := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
        have h01 : x.fst 0 1 = 0 := by
          have hz := congrFun (congrFun (hall0 e00) 0) 1
          rw [hsymm] at hz
          simp only [Matrix.sub_apply, e00] at hz
          norm_num [E, Matrix.mul_apply, Fin.sum_univ_two] at hz
          exact hz
        have h10 : x.fst 1 0 = 0 := by
          have hz := congrFun (congrFun hsymm 1) 0
          simp only [Matrix.star_apply, star_trivial] at hz
          rw [← hz, h01]
        have h11 : x.fst 1 1 = 0 := by
          have hz := congrFun (congrFun (hall0 e01) 0) 1
          rw [hsymm] at hz
          simp only [Matrix.sub_apply, e01] at hz
          norm_num [E, Matrix.mul_apply, Fin.sum_univ_two] at hz
          exact hz
        have h00 : x.fst 0 0 = 0 := by
          have hz := congrFun (congrFun (hall0 e10) 1) 0
          rw [hsymm] at hz
          simp only [Matrix.sub_apply, e10] at hz
          norm_num [E, Matrix.mul_apply, Fin.sum_univ_two] at hz
          exact hz
        apply hxf
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    obtain ⟨b, hb0, hbI⟩ := hex
    let J : TwoSidedIdeal E :=
      TwoSidedIdeal.mk' {c : E | HermitianAlgebra.inl ℚ h c ∈ I}
        (by simp [I.zero_mem])
        (fun {c d} hc hd ↦ by
          change HermitianAlgebra.inl ℚ h (c + d) ∈ I
          simpa only [map_add] using I.add_mem hc hd)
        (fun {c} hc ↦ by
          change HermitianAlgebra.inl ℚ h (-c) ∈ I
          simpa only [map_neg] using I.neg_mem hc)
        (fun {a c} hc ↦ by
          change HermitianAlgebra.inl ℚ h (a * c) ∈ I
          rw [← HermitianAlgebra.inl_mul_inl]
          exact hI.1 _ _ hc)
        (fun {c a} hc ↦ by
          change HermitianAlgebra.inl ℚ h (c * a) ∈ I
          rw [← HermitianAlgebra.inl_mul_inl]
          exact hI.2.1 _ hc _)
    have hJne : J ≠ ⊥ := by
      intro hJbot
      have hbJ : b ∈ J := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ b).mpr hbI
      rw [hJbot, TwoSidedIdeal.mem_bot] at hbJ
      exact hb0 hbJ
    have hJtop : J = ⊤ := (eq_bot_or_eq_top J).resolve_left hJne
    have h1I : (1 : HermitianAlgebra h) ∈ I := by
      have h1J : (1 : E) ∈ J := hJtop ▸ TwoSidedIdeal.mem_top E
      dsimp only [J] at h1J
      rw [← HermitianAlgebra.inl_one (R := ℚ) (h := h)]
      exact (TwoSidedIdeal.mem_mk' {c : E | HermitianAlgebra.inl ℚ h c ∈ I}
        _ _ _ _ _ 1).mp h1J
    rw [eq_top_iff]
    intro y _
    simpa only [mul_one] using hI.1 y 1 h1I

private lemma quat_re_star_mul (i : Fin 4) (u : ℍ[ℚ]) :
    let q : Fin 4 → ℍ[ℚ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
    (star (q i) * u).re = QuaternionAlgebra.equivTuple (-1 : ℚ) 0 (-1) u i := by
  fin_cases i <;> simp [QuaternionAlgebra.equivTuple_apply]

private lemma quat_avg_left (u : ℍ[ℚ]) :
    let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
    let qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
    let w := u + qi * u * (-qi)
    w + qj * w * (-qj) = (4 * u.re) • (1 : ℍ[ℚ]) := by
  ext <;> simp; ring

private lemma quat_avg_right (v : ℍ[ℚ]) :
    let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
    let qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
    let w := v + qi * v * (-qi)
    w + qj * w * (-qj) = (4 * v.re) • (1 : ℍ[ℚ]) :=
  quat_avg_left v

/-- `ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]` is star-simple over `ℚ`. -/
theorem isSimple_quaternion_tensor_rat : IsSimple ℚ (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) := by
  refine ⟨hasNonZeroMul_of_nontrivial _, fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨z, hzI, hz0⟩ := (Submodule.ne_bot_iff I).mp hbot
    let b : Module.Basis (Fin 4) ℚ ℍ[ℚ] :=
      Module.Basis.ofEquivFun (QuaternionAlgebra.linearEquivTuple (-1 : ℚ) 0 (-1))
    let reL : ℍ[ℚ] →ₗ[ℚ] ℚ := QuaternionAlgebra.reₗ (-1 : ℚ) 0 (-1)
    have hb_eq : ∀ i : Fin 4, b i = (![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] :
        Fin 4 → ℍ[ℚ]) i := fun i ↦ by
      fin_cases i <;> ext <;> simp [b, Module.Basis.ofEquivFun,
        QuaternionAlgebra.equivTuple_symm_apply]
    have hcoord : ∀ (i : Fin 4) (u : ℍ[ℚ]), b.coord i u = (star (b i) * u).re := by
      intro i u
      rw [hb_eq i, quat_re_star_mul i u]
      rfl
    have hex : ∃ i j : Fin 4, b.coord i (sliceRight (b.coord j) z) ≠ 0 := by
      by_contra! hall
      have hs : ∀ j : Fin 4, sliceRight (b.coord j) z = 0 := fun j ↦
        b.ext_elem fun i ↦ by simpa [Module.Basis.coord_apply] using hall i j
      have hf : TensorProduct.equivFinsuppOfBasisRight b z = 0 := by
        refine Finsupp.ext fun j ↦ ?_
        rw [equivFinsuppOfBasisRight_apply_eq_sliceRight, hs j]
        rfl
      exact hz0 ((TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.mp hf)
    obtain ⟨i, j, hij⟩ := hex
    let z₁ : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ] := (star (b i) ⊗ₜ[ℚ] star (b j)) * z
    have hz₁I : z₁ ∈ I := hI.1 _ z hzI
    let coeff1 : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ] →ₗ[ℚ] ℚ := reL ∘ₗ sliceRight reL
    have hcoeff_mul : ∀ w : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ],
        coeff1 ((star (b i) ⊗ₜ[ℚ] star (b j)) * w) =
          b.coord i (sliceRight (b.coord j) w) := by
      intro w
      refine TensorProduct.inductionOn w (fun u v ↦ ?_) (fun w₁ w₂ hw₁ hw₂ ↦ ?_)
      · simp only [Algebra.TensorProduct.tmul_mul_tmul, coeff1, LinearMap.comp_apply,
          sliceRight_tmul, reL, QuaternionAlgebra.reₗ_apply, map_smul, smul_eq_mul]
        rw [hcoord i u, hcoord j v, mul_comm]
      · rw [mul_add, map_add, map_add, map_add, hw₁, hw₂]
    have hc1 : coeff1 z₁ ≠ 0 := by rwa [hcoeff_mul z]
    let avgL : ℍ[ℚ] → (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) →ₗ[ℚ] (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) := fun q ↦
      LinearMap.id + LinearMap.mulRight ℚ ((-q) ⊗ₜ[ℚ] (1 : ℍ[ℚ])) ∘ₗ
        LinearMap.mulLeft ℚ (q ⊗ₜ[ℚ] (1 : ℍ[ℚ]))
    let avgR : ℍ[ℚ] → (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) →ₗ[ℚ] (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) := fun q ↦
      LinearMap.id + LinearMap.mulRight ℚ ((1 : ℍ[ℚ]) ⊗ₜ[ℚ] (-q)) ∘ₗ
        LinearMap.mulLeft ℚ ((1 : ℍ[ℚ]) ⊗ₜ[ℚ] q)
    have havgL_mem : ∀ q w, w ∈ I → avgL q w ∈ I := fun q w hw ↦
      I.add_mem hw (hI.2.1 _ (hI.1 _ w hw) _)
    have havgR_mem : ∀ q w, w ∈ I → avgR q w ∈ I := fun q w hw ↦
      I.add_mem hw (hI.2.1 _ (hI.1 _ w hw) _)
    let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
    let qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
    have hproj : ∀ w : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ],
        avgR qj (avgR qi (avgL qj (avgL qi w))) =
          (16 * coeff1 w) • (1 : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) := by
      intro w
      refine TensorProduct.inductionOn w (fun u v ↦ ?_) (fun w₁ w₂ hw₁ hw₂ ↦ ?_)
      · have hL : avgL qj (avgL qi (u ⊗ₜ[ℚ] v)) = ((4 * u.re) • (1 : ℍ[ℚ])) ⊗ₜ[ℚ] v := by
          simp only [avgL, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
            LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, ← TensorProduct.add_tmul]
          rw [quat_avg_left u]
        have hR : avgR qj (avgR qi (((4 * u.re) • (1 : ℍ[ℚ])) ⊗ₜ[ℚ] v)) =
            (16 * (u.re * v.re)) • (1 : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) := by
          simp only [avgR, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
            LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, ← TensorProduct.tmul_add]
          rw [quat_avg_right v, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
            ← Algebra.TensorProduct.one_def, smul_smul]
          congr 1; ring
        rw [hL, hR]
        simp only [coeff1, LinearMap.comp_apply, sliceRight_tmul, reL,
          QuaternionAlgebra.reₗ_apply, map_smul, smul_eq_mul]
        congr 1; ring
      · rw [map_add, map_add, map_add, map_add, hw₁, hw₂, map_add, mul_add, add_smul]
    have h16I : (16 * coeff1 z₁) • (1 : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) ∈ I :=
      hproj z₁ ▸ havgR_mem qj _ (havgR_mem qi _ (havgL_mem qj _ (havgL_mem qi z₁ hz₁I)))
    have h16ne : (16 : ℚ) * coeff1 z₁ ≠ 0 := mul_ne_zero (by norm_num) hc1
    have h1I : (1 : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) ∈ I := by
      have hm := I.smul_mem (16 * coeff1 z₁)⁻¹ h16I
      rwa [smul_smul, inv_mul_cancel₀ h16ne, one_smul] at hm
    rw [eq_top_iff]
    intro y _
    simpa only [mul_one] using hI.1 y 1 h1I

/-- **Associative witness**: `ℚ` satisfies `IsSmirnovSimple ℚ ℚ`. -/
theorem isSmirnovSimple_rat : IsSmirnovSimple ℚ ℚ :=
  ⟨inferInstance, Or.inl (isSmirnovAssociative_of_ring ℚ ℚ (isSimple_field ℚ))⟩

section SpinFactorSmirnovWitness
open scoped PaperLib.CommJordan

/-- **Jordan spin-factor witness**:
`PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)` satisfies `IsSmirnovSimple ℚ`. -/
theorem isSmirnovSimple_spinFactor_dotBilin_rat :
    IsSmirnovSimple ℚ (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)) :=
  ⟨inferInstance, Or.inr <| Or.inl
    ⟨PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ), inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearEquiv.refl ℚ _, isSimple_spinFactor_dotBilin ℚ, isMulStarEquiv_refl ℚ _⟩⟩

end SpinFactorSmirnovWitness

private lemma commCenter_matrixRat2 (z : Matrix (Fin 2) (Fin 2) ℚ)
    (hz : z ∈ NonAssocRing.commCenter ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    ∃ α : ℚ, z = α • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have hcomm := NonAssocRing.mem_commCenter_iff.mp hz
  let e00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have h01 : z 0 1 = 0 := by
    have h := congrFun (congrFun (hcomm e00) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, e00] at h
    norm_num at h; linarith
  have h10 : z 1 0 = 0 := by
    have h := congrFun (congrFun (hcomm e00) 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, e00] at h
    norm_num at h; linarith
  have hdiag : z 0 0 = z 1 1 := by
    have h := congrFun (congrFun (hcomm e01) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, e01] at h
    norm_num at h; linarith
  refine ⟨z 0 0, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag]

/-- **Hermitian-form witness**: `HermitianAlgebra (AssocHermitianForm.selfForm M₂(ℚ))` satisfies
`IsSmirnovSimple ℚ`. -/
theorem isSmirnovSimple_hermitianAlgebra_matrixRat2 :
    IsSmirnovSimple ℚ
      (HermitianAlgebra (AssocHermitianForm.selfForm (Matrix (Fin 2) (Fin 2) ℚ))) :=
  ⟨inferInstance, Or.inr <| Or.inr <| Or.inl
    ⟨Matrix (Fin 2) (Fin 2) ℚ, Matrix (Fin 2) (Fin 2) ℚ, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      AssocHermitianForm.selfForm (Matrix (Fin 2) (Fin 2) ℚ), LinearEquiv.refl ℚ _,
      isSimple_of_isSimpleRing ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      fun z hz _ ↦ commCenter_matrixRat2 z hz,
      isNondegenerate_selfForm_matrixRat2, isSimple_hermitianAlgebra_selfForm_matrixRat2,
      isMulStarEquiv_refl ℚ _⟩⟩
/-- **Composition-tensor witness**: `ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]` satisfies `IsSmirnovSimple ℚ`. -/
theorem isSmirnovSimple_quaternion_tensor_rat : IsSmirnovSimple ℚ (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨inferInstance, Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨ℍ[ℚ], ℍ[ℚ], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, LinearEquiv.refl ℚ _,
      isSimple_quaternion_tensor_rat, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
/-- **Admissible-triple witness**: `AdmissibleMatrix (zornTriple ℚ)` satisfies
`IsSmirnovSimple ℚ`. -/
theorem isSmirnovSimple_zornTriple_rat :
    IsSmirnovSimple ℚ (AdmissibleMatrix (zornTriple ℚ)) := by
  let _ : Invertible (6 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (2 : ℚ) :=
    ⟨3 * ⅟(6 : ℚ),
      by calc (3 * ⅟(6 : ℚ)) * (2 : ℚ) = (6 : ℚ) * ⅟(6 : ℚ) := by ring
        _ = 1 := mul_invOf_self 6,
      by calc (2 : ℚ) * (3 * ⅟(6 : ℚ)) = (6 : ℚ) * ⅟(6 : ℚ) := by ring
        _ = 1 := mul_invOf_self 6⟩
  refine ⟨inferInstance, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨inferInstance, ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
      zornTriple ℚ, LinearEquiv.refl ℚ _, ?_, isMulStarEquiv_refl ℚ _⟩⟩
  exact isAdmissibleTriple_zornTriple ℚ
/-- **Smirnov octonion constructor**: over any field `K` with `2` invertible, `SmirnovAlgebra K`
satisfies `IsSmirnovSimple K`. -/
theorem isSmirnovSimple_smirnovAlgebra (K : Type u) [Field K] [Invertible (2 : K)] :
    IsSmirnovSimple K (SmirnovAlgebra K) :=
  ⟨inferInstance, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
    ⟨inferInstance, LinearEquiv.refl K _, isMulStarEquiv_refl K _⟩⟩
/-- **Smirnov octonion witness**: `SmirnovAlgebra ℚ` satisfies `IsSmirnovSimple ℚ`. -/
theorem isSmirnovSimple_smirnovAlgebra_rat :
    ∃ (_ : Invertible (2 : ℚ)), IsSmirnovSimple ℚ (SmirnovAlgebra ℚ) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨inferInstance, isSmirnovSimple_smirnovAlgebra ℚ⟩
section SpinFactorSeparation
open scoped PaperLib.CommJordan

/-- Cross-class separation witness:
`PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)` fails
`IsSmirnovAssociative ℚ`. -/
theorem not_isSmirnovAssociative_spinFactor_dotBilin_rat :
    ¬ IsSmirnovAssociative ℚ
      (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)) := by
  intro hassoc
  obtain ⟨x, y, z, hne⟩ := PaperLib.CommJordan.exists_mul_assoc_ne_spinFactor_dotBilin ℚ
  exact hne (mul_assoc_of_isSmirnovAssociative hassoc x y z)

end SpinFactorSeparation
/-- Cross-class separation witness: `HermitianAlgebra (AssocHermitianForm.selfForm M₂(ℚ))` fails
`IsSmirnovJordan ℚ`. -/
theorem not_isSmirnovJordan_hermitianAlgebra_matrixRat2 :
    ¬ IsSmirnovJordan ℚ
      (HermitianAlgebra (AssocHermitianForm.selfForm (Matrix (Fin 2) (Fin 2) ℚ))) := by
  intro hjord
  apply not_commutative_matrixRat2
  refine ⟨fun a b ↦ ?_⟩
  let h := AssocHermitianForm.selfForm (Matrix (Fin 2) (Fin 2) ℚ)
  have hm := congrArg HermitianAlgebra.fst
    (mul_comm_of_isSmirnovJordan hjord (HermitianAlgebra.inl ℚ h a) (HermitianAlgebra.inl ℚ h b))
  simpa using hm
/-- Cross-class separation witness: `ℚ` fails `IsSmirnovOctonion ℚ` (`finrank ℚ ℚ = 1 ≠ 35`). -/
theorem not_isSmirnovOctonion_rat : ¬ IsSmirnovOctonion ℚ ℚ := by
  intro hoct; have h := finrank_eq_of_isSmirnovOctonion hoct
  rw [Module.finrank_self] at h; norm_num at h

/-- Negative witness: `ℚ × ℚ` fails `IsSmirnovAssociative ℚ`. -/
theorem not_isSmirnovAssociative_prod_rat : ¬ IsSmirnovAssociative ℚ (ℚ × ℚ) := by
  rintro ⟨_, _, _, _, _, _, _, e, hB, he⟩
  exact not_isSimple_prod ℚ (he.isSimple_iff.mpr hB)

/-- Negative witness: `ℚ × ℚ` fails `IsSmirnovSimple ℚ`. -/
theorem not_isSmirnovSimple_prod_rat : ¬ IsSmirnovSimple ℚ (ℚ × ℚ) :=
  fun h ↦ not_isSimple_prod ℚ h.isSimple

/-- Negative witness: the degenerate Hermitian algebra
`HermitianAlgebra (0 : AssocHermitianForm ℚ ℚ)` fails `IsSmirnovSimple ℚ`. -/
theorem not_isSmirnovSimple_hermitianAlgebra_zero_rat :
    ¬ IsSmirnovSimple ℚ (HermitianAlgebra (0 : AssocHermitianForm ℚ ℚ)) :=
  fun h ↦ not_isSemisimple_hermitianAlgebra_zero_rat h.isSemisimple

/-- Negative witness: `HermitianAlgebra (AssocHermitianForm.selfForm ℚ)` over `ℚ` with trivial
star is not star-simple (`⟨1, 1⟩` spans a proper nonzero star-ideal). -/
theorem not_isSimple_hermitianAlgebra_selfForm_rat :
    ¬ IsSimple ℚ (HermitianAlgebra (AssocHermitianForm.selfForm ℚ)) := by
  intro hsimple
  let h := AssocHermitianForm.selfForm ℚ
  let u : HermitianAlgebra h := ⟨1, 1⟩
  let I : Submodule ℚ (HermitianAlgebra h) := Submodule.span ℚ {u}
  have hmul_u_left : ∀ a : HermitianAlgebra h, a * u = (a.fst + a.snd) • u := fun a ↦ by
    ext <;> simp [u, h, add_comm]
  have hmul_u_right : ∀ a : HermitianAlgebra h, u * a = (a.fst + a.snd) • u := fun a ↦ by
    ext <;> simp [u, h]
  have hI : IsStarIdeal ℚ I := by
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [mul_smul_comm, hmul_u_left a, smul_smul]
      exact Submodule.smul_mem I _ (Submodule.subset_span rfl)
    · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [smul_mul_assoc, hmul_u_right a, smul_smul]
      exact Submodule.smul_mem I _ (Submodule.subset_span rfl)
    · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      have hsu : star u = u := by ext <;> simp [u]
      rw [star_smul, hsu]
      exact Submodule.smul_mem I c (Submodule.subset_span rfl)
  rcases hsimple.2 I hI with hbot | htop
  · have hu0 : u = 0 := (Submodule.mem_bot ℚ).mp (hbot ▸ Submodule.subset_span rfl)
    exact one_ne_zero (congrArg HermitianAlgebra.fst hu0)
  · have h10 : (1 : HermitianAlgebra h) ∈ I := htop ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp h10 with ⟨c, hc⟩
    have hc1 : c = 1 := by simpa [u] using congrArg HermitianAlgebra.fst hc
    have hc0 : c = 0 := by simpa [u] using congrArg HermitianAlgebra.snd hc
    exact one_ne_zero (hc1.symm.trans hc0)

/-- Negative witness: `HermitianAlgebra (AssocHermitianForm.selfForm ℚ)` fails
`IsSmirnovSimple ℚ`. -/
theorem not_isSmirnovSimple_hermitianAlgebra_selfForm_rat :
    ¬ IsSmirnovSimple ℚ (HermitianAlgebra (AssocHermitianForm.selfForm ℚ)) :=
  fun h ↦ not_isSimple_hermitianAlgebra_selfForm_rat h.isSimple

/-- Negative witness: `(ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)` with the exchange involution `(a, b) ↦ (b, a)` on
`ℚ × ℚ` is not star-simple (`(1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)` generates a proper nonzero
star-ideal). -/
theorem not_isSimple_prod_tensor_prod_rat :
    let instStar : StarRing (ℚ × ℚ) :=
      { star := fun x ↦ (x.2, x.1), star_involutive := fun _ ↦ rfl,
        star_mul := fun x y ↦ Prod.ext (mul_comm x.2 y.2) (mul_comm x.1 y.1),
        star_add := fun _ _ ↦ rfl }
    let instMod : @StarModule ℚ (ℚ × ℚ) _ instStar.toStar _ :=
      @StarModule.mk ℚ (ℚ × ℚ) _ instStar.toStar _ fun r x ↦
        Prod.ext (congrArg (· * x.2) (star_trivial r).symm)
          (congrArg (· * x.1) (star_trivial r).symm)
    let instTP : StarRing ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :=
      @TensorProduct.instStarRing ℚ (ℚ × ℚ) (ℚ × ℚ) _ _ _ _ _ _ _ _ _ _
        instStar instStar instMod instMod
    ¬ @IsSimple ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) _ _ instTP _ := by
  intro instStar instMod instTP hsimple
  let e1 : ℚ × ℚ := (1, 0)
  let e2 : ℚ × ℚ := (0, 1)
  let g1 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := e1 ⊗ₜ[ℚ] e1
  let g2 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := e2 ⊗ₜ[ℚ] e2
  let I : Submodule ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) := Submodule.span ℚ ({g1, g2} : Set _)
  have ha1 : ∀ a : ℚ × ℚ, a * e1 = a.1 • e1 := fun a ↦ by ext <;> simp [e1]
  have ha2 : ∀ a : ℚ × ℚ, a * e2 = a.2 • e2 := fun a ↦ by ext <;> simp [e2]
  have h1a : ∀ a : ℚ × ℚ, e1 * a = a.1 • e1 := fun a ↦ by ext <;> simp [e1]
  have h2a : ∀ a : ℚ × ℚ, e2 * a = a.2 • e2 := fun a ↦ by ext <;> simp [e2]
  have hmul_left : ∀ (z : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) {x}, x ∈ I → z * x ∈ I := by
    intro z x hx
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact I.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact I.add_mem hu hv)
      (fun r u _ hu ↦ by rw [mul_smul_comm]; exact I.smul_mem r hu) hx
    intro y hy
    refine TensorProduct.inductionOn z (fun a b ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ by
      rw [add_mul]; exact I.add_mem hz₁ hz₂)
    rcases hy with rfl | rfl
    · have heq : (a ⊗ₜ[ℚ] b) * g1 = (a.1 * b.1) • g1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ha1 a, ha1 b,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm b.1 a.1]
      rw [heq]
      exact I.smul_mem _ (Submodule.subset_span (Set.mem_insert g1 _))
    · have heq : (a ⊗ₜ[ℚ] b) * g2 = (a.2 * b.2) • g2 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ha2 a, ha2 b,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm b.2 a.2]
      rw [heq]
      exact I.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem g1 rfl))
  have hmul_right : ∀ {x}, x ∈ I → ∀ z : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ), x * z ∈ I := by
    intro x hx z
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact I.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact I.add_mem hu hv)
      (fun r u _ hu ↦ by rw [smul_mul_assoc]; exact I.smul_mem r hu) hx
    intro y hy
    refine TensorProduct.inductionOn z (fun a b ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ by
      rw [mul_add]; exact I.add_mem hz₁ hz₂)
    rcases hy with rfl | rfl
    · have heq : g1 * (a ⊗ₜ[ℚ] b) = (a.1 * b.1) • g1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, h1a a, h1a b,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm b.1 a.1]
      rw [heq]
      exact I.smul_mem _ (Submodule.subset_span (Set.mem_insert g1 _))
    · have heq : g2 * (a ⊗ₜ[ℚ] b) = (a.2 * b.2) • g2 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, h2a a, h2a b,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm b.2 a.2]
      rw [heq]
      exact I.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem g1 rfl))
  have hstar_smul : ∀ (r : ℚ) (u : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)),
      @star _ instTP.toStar (r • u) = r • @star _ instTP.toStar u := fun r u ↦ by
    refine TensorProduct.inductionOn u (fun a b ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ ?_)
    · rw [TensorProduct.smul_tmul',
        @TensorProduct.star_tmul ℚ (ℚ × ℚ) (ℚ × ℚ) _ _ _ instStar.toStarAddMonoid _ instMod
          _ instStar.toStarAddMonoid _ instMod,
        @TensorProduct.star_tmul ℚ (ℚ × ℚ) (ℚ × ℚ) _ _ _ instStar.toStarAddMonoid _ instMod
          _ instStar.toStarAddMonoid _ instMod,
        @StarModule.star_smul ℚ (ℚ × ℚ) _ instStar.toStar _ instMod,
        star_trivial, TensorProduct.smul_tmul']
    · rw [smul_add, @star_add ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) _ instTP.toStarAddMonoid, hu₁, hu₂,
        @star_add ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) _ instTP.toStarAddMonoid, smul_add]
  have hstar : ∀ {x}, x ∈ I → @star _ instTP.toStar x ∈ I := by
    intro x hx
    refine Submodule.span_induction ?_
      (by rw [@star_zero ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) _ instTP.toStarAddMonoid]; exact I.zero_mem)
      (fun u v _ _ hu hv ↦ by
        rw [@star_add ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) _ instTP.toStarAddMonoid]; exact I.add_mem hu hv)
      (fun r u _ hu ↦ by rw [hstar_smul]; exact I.smul_mem r hu) hx
    rintro y (rfl | rfl)
    · have hs : @star _ instTP.toStar g1 = g2 := rfl
      rw [hs]
      exact Submodule.subset_span (Set.mem_insert_of_mem g1 rfl)
    · have hs : @star _ instTP.toStar g2 = g1 := rfl
      rw [hs]
      exact Submodule.subset_span (Set.mem_insert g1 _)
  have hI : @IsStarIdeal ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) _ _ instTP _ I :=
    ⟨fun a _ hx ↦ hmul_left a hx, fun _ hx a ↦ hmul_right hx a, fun _ hx ↦ hstar hx⟩
  rcases hsimple.2 I hI with hbot | htop
  · have hg1 : g1 = 0 := (Submodule.mem_bot ℚ).mp
      (hbot ▸ Submodule.subset_span (Set.mem_insert g1 _))
    have hf : (LinearMap.fst ℚ ℚ ℚ) (sliceLeft (LinearMap.fst ℚ ℚ ℚ) g1) = 0 := by
      rw [hg1, map_zero, map_zero]
    simp only [g1, sliceLeft_tmul, LinearMap.fst_apply, e1, map_smul, smul_eq_mul] at hf
    norm_num at hf
  · let φ : ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℚ] ℚ :=
      LinearMap.snd ℚ ℚ ℚ ∘ₗ sliceLeft (LinearMap.fst ℚ ℚ ℚ)
    have hφI : ∀ x ∈ I, φ x = 0 := fun x hx ↦ by
      refine Submodule.span_induction ?_ (map_zero φ)
        (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
        (fun r u _ hu ↦ by rw [map_smul, hu, smul_zero]) hx
      rintro y (rfl | rfl) <;> simp [φ, g1, g2, e1, e2]
    have h1 : φ (1 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = 0 := hφI 1 (htop ▸ Submodule.mem_top)
    rw [Algebra.TensorProduct.one_def] at h1
    simp [φ] at h1

/-- Negative witness: `(ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)` with the exchange involution `(a, b) ↦ (b, a)` on
`ℚ × ℚ` fails `IsSmirnovSimple ℚ`. -/
theorem not_isSmirnovSimple_prod_tensor_prod_rat :
    let instStar : StarRing (ℚ × ℚ) :=
      { star := fun x ↦ (x.2, x.1), star_involutive := fun _ ↦ rfl,
        star_mul := fun x y ↦ Prod.ext (mul_comm x.2 y.2) (mul_comm x.1 y.1),
        star_add := fun _ _ ↦ rfl }
    let instMod : @StarModule ℚ (ℚ × ℚ) _ instStar.toStar _ :=
      @StarModule.mk ℚ (ℚ × ℚ) _ instStar.toStar _ fun r x ↦
        Prod.ext (congrArg (· * x.2) (star_trivial r).symm)
          (congrArg (· * x.1) (star_trivial r).symm)
    let instTP : StarRing ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :=
      @TensorProduct.instStarRing ℚ (ℚ × ℚ) (ℚ × ℚ) _ _ _ _ _ _ _ _ _ _
        instStar instStar instMod instMod
    ¬ @IsSmirnovSimple ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) _ _ instTP _ := by
  intro instStar instMod instTP h
  exact not_isSimple_prod_tensor_prod_rat (@IsSmirnovSimple.isSimple _ _ _ _ instTP _ h)

end Witnesses

end PaperLib.StructurableAlgebra
