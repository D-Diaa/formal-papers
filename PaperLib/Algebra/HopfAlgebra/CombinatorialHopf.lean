module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-!
# Combinatorial Hopf Algebras and Character Groups

This module develops the Aguiar–Bergeron–Sottile framework of combinatorial Hopf algebras and
their character groups over an arbitrary commutative base ring `R`, proved under standard Lean
axioms.

## Main declarations

- `HopfAlgebra.Character`: transparent abbreviation `H →ₐ[R] R` for characters of an `R`-algebra
  `H`, inheriting the convolution group structure `WithConv (Character R H)` from
  `AlgHom.convGroupOfSemiring`.
- `HopfAlgebra.charOne_apply`, `HopfAlgebra.charInv_apply`, `HopfAlgebra.charGroupPrecomp`:
  unit, inverse, and contravariant functoriality of the character group along bialgebra
  homomorphisms.
- `HopfAlgebra.gradeSignEnd`, `HopfAlgebra.gradeSignAlgEquiv`, `HopfAlgebra.gradeSignBialgHom`:
  the grading sign involution `x ↦ (-1)^n • x` on an `ℕ`-graded algebra and connected `ℕ`-graded
  bialgebra.
- `HopfAlgebra.barChar`, `HopfAlgebra.barCharMonoidHom`: the character involution
  `ζ ↦ ζ ∘ gradeSignEnd` and its realization as an involutive group automorphism of the
  character group.
- `HopfAlgebra.IsEvenChar`, `HopfAlgebra.IsOddChar`, `HopfAlgebra.evenCharSubgroup`: even and
  odd characters, the subgroup of even characters, and closure properties of odd characters.
- `HopfAlgebra.IsGradedBialgHom`, `HopfAlgebra.IsCombinatorialHopfHom`: morphisms of graded
  bialgebras and combinatorial Hopf algebras, intertwining `barChar` and pulling back even and
  odd characters.
- `HopfAlgebra.barChar_polynomial_aeval`,
  `HopfAlgebra.polynomial_int_aeval_one_isOddChar_and_not_isEvenChar`,
  `HopfAlgebra.polynomial_int_aeval_zero_isEvenChar_and_isOddChar`: concrete witnesses on
  univariate polynomials `ℤ[X]`.
-/

public section

open scoped TensorProduct Polynomial
open Coalgebra Bialgebra WithConv

namespace HopfAlgebra

/-! ### 1. Character Group API -/

section CharacterGroup

/-- A character of an `R`-algebra `H` is an `R`-algebra homomorphism `H →ₐ[R] R`.
Declared as a transparent `abbrev` so `WithConv (Character R H)` inherits `Monoid` from
`Mathlib.RingTheory.Bialgebra.Convolution` and `Group` from `AlgHom.convGroupOfSemiring`. -/
abbrev Character (R : Type*) (H : Type*) [CommSemiring R] [Semiring H] [Algebra R H] :=
  H →ₐ[R] R

/-- The identity element of the character convolution monoid evaluates to the counit. -/
theorem charOne_apply {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] (x : H) :
    (1 : WithConv (Character R H)).ofConv x = Coalgebra.counit (R := R) x := by
  simp

/-- The convolution inverse of a character precomposes with the antipode `S`. -/
theorem charInv_apply {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    (ζ : WithConv (Character R H)) (x : H) :
    (ζ⁻¹).ofConv x = ζ.ofConv (HopfAlgebra.antipode R x) := by
  exact WithConv.algHom_inv_apply ζ x

/-- Pullback of characters along a bialgebra homomorphism `f : H₁ →ₐc[R] H₂`, forming a
contravariant monoid homomorphism (hence group homomorphism when `H₁`, `H₂` are Hopf algebras)
between convolution monoids of characters. -/
def charGroupPrecomp {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [Bialgebra R H₁] [Bialgebra R H₂] (f : H₁ →ₐc[R] H₂) :
    WithConv (Character R H₂) →* WithConv (Character R H₁) where
  toFun ζ := WithConv.toConv (ζ.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective
    ext x
    simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom]
    rw [charOne_apply, charOne_apply]
    exact DFunLike.congr_fun f.counit_comp x
  map_mul' ζ₁ ζ₂ := by
    apply WithConv.ofConv_injective
    simp only [WithConv.ofConv_toConv, AlgHom.convMul_def]
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ← BialgHom.map_comp_comulAlgHom f,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map ζ₁.ofConv ζ₂.ofConv),
      ← Algebra.TensorProduct.map_comp]

/-- Unfolding formula for the underlying function of `HopfAlgebra.charGroupPrecomp`. -/
theorem charGroupPrecomp_def {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [Bialgebra R H₁] [Bialgebra R H₂] (f : H₁ →ₐc[R] H₂) :
    ⇑(charGroupPrecomp f) = fun ζ ↦ WithConv.toConv (ζ.ofConv.comp f.toAlgHom) := by
  rfl

/-- Evaluation of `HopfAlgebra.charGroupPrecomp` on a character. -/
@[simp, grind =]
theorem charGroupPrecomp_apply {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [Bialgebra R H₁] [Bialgebra R H₂] (f : H₁ →ₐc[R] H₂)
    (ζ : WithConv (Character R H₂)) :
    charGroupPrecomp f ζ = WithConv.toConv (ζ.ofConv.comp f.toAlgHom) := by
  rfl

/-- Pulling back characters along the identity bialgebra homomorphism is the identity. -/
@[simp]
theorem charGroupPrecomp_id {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] :
    charGroupPrecomp (BialgHom.id R H) = MonoidHom.id (WithConv (Character R H)) := by
  ext ζ x
  simp

/-- Character pullback is contravariantly functorial under composition of bialgebra morphisms. -/
theorem charGroupPrecomp_comp {R H₁ H₂ H₃ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [Semiring H₃] [Bialgebra R H₁] [Bialgebra R H₂] [Bialgebra R H₃]
    (g : H₂ →ₐc[R] H₃) (f : H₁ →ₐc[R] H₂) :
    charGroupPrecomp (g.comp f) = (charGroupPrecomp f).comp (charGroupPrecomp g) := by
  ext ζ x
  simp

end CharacterGroup

/-! ### 2. Grading Sign Involution and Character Involution -/

section GradeSign

variable {R H : Type*} [CommRing R] [Ring H] [Algebra R H]

private noncomputable def gradeSignLinearMap (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] :
    H →ₗ[R] H :=
  (DirectSum.toModule R ℕ H fun n ↦ ((-1 : R) ^ n) • (ℋ n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℋ).toLinearMap

private lemma gradeSignLinearMap_of_mem_grade (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    {n : ℕ} {x : H} (hx : x ∈ ℋ n) :
    gradeSignLinearMap ℋ x = (-1 : R) ^ n • x := by
  change DirectSum.toModule R ℕ H (fun k ↦ ((-1 : R) ^ k) • (ℋ k).subtype)
      (DirectSum.decomposeLinearEquiv ℋ (⟨x, hx⟩ : ℋ n)) = (-1 : R) ^ n • x
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  rfl

private lemma gradeSignLinearMap_mul (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (x y : H) :
    gradeSignLinearMap ℋ (x * y) = gradeSignLinearMap ℋ x * gradeSignLinearMap ℋ y := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose ℋ x, ← DirectSum.sum_support_decompose ℋ y]
  conv_rhs => rw [← DirectSum.sum_support_decompose ℋ x, ← DirectSum.sum_support_decompose ℋ y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (DirectSum.decompose ℋ x i : H) ∈ ℋ i := (DirectSum.decompose ℋ x i).2
  have hj : (DirectSum.decompose ℋ y j : H) ∈ ℋ j := (DirectSum.decompose ℋ y j).2
  have hij : (DirectSum.decompose ℋ x i : H) * (DirectSum.decompose ℋ y j : H) ∈ ℋ (i + j) :=
    SetLike.GradedMul.mul_mem hi hj
  rw [gradeSignLinearMap_of_mem_grade ℋ hij, gradeSignLinearMap_of_mem_grade ℋ hi,
    gradeSignLinearMap_of_mem_grade ℋ hj, pow_add, smul_mul_smul_comm]

/-- The grading sign algebra endomorphism on an `ℕ`-graded `R`-algebra `(H, ℋ)`, acting on
homogeneous elements `x ∈ ℋ n` by `x ↦ (-1)^n • x`. -/
noncomputable def gradeSignEnd (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] : H →ₐ[R] H :=
  AlgHom.ofLinearMap (gradeSignLinearMap ℋ)
    (by
      rw [gradeSignLinearMap_of_mem_grade ℋ (SetLike.GradedOne.one_mem (A := ℋ))]
      simp)
    (gradeSignLinearMap_mul ℋ)

/-- General unfolding formula for `gradeSignEnd ℋ` on an arbitrary element `x : H` via its
homogeneous decomposition `DirectSum.decompose ℋ x`. -/
theorem gradeSignEnd_apply (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (x : H) :
    gradeSignEnd ℋ x =
      DirectSum.toModule R ℕ H (fun n ↦ ((-1 : R) ^ n) • (ℋ n).subtype)
        (DirectSum.decompose ℋ x) := by
  rfl

/-- On a homogeneous element `x ∈ ℋ n`, `gradeSignEnd ℋ` multiplies by `(-1 : R) ^ n`. -/
theorem gradeSignEnd_of_mem_grade (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    {n : ℕ} {x : H} (hx : x ∈ ℋ n) :
    gradeSignEnd ℋ x = (-1 : R) ^ n • x := by
  exact gradeSignLinearMap_of_mem_grade ℋ hx

private lemma linearMap_eq_on_graded {M : Type*} [AddCommMonoid M] [Module R M]
    (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (f g : H →ₗ[R] M)
    (h : ∀ n : ℕ, ∀ x ∈ ℋ n, f x = g x) (x : H) : f x = g x := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose ℋ x]
  conv_rhs => rw [← DirectSum.sum_support_decompose ℋ x]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ h n _ (DirectSum.decompose ℋ x n).2

/-- The grading sign endomorphism is an involution. -/
@[simp, grind =]
theorem gradeSignEnd_gradeSignEnd (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (x : H) :
    gradeSignEnd ℋ (gradeSignEnd ℋ x) = x :=
  linearMap_eq_graded_involution ℋ x
where
  linearMap_eq_graded_involution (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (x : H) :
      gradeSignEnd ℋ (gradeSignEnd ℋ x) = x :=
    linearMap_eq_on_graded ℋ ((gradeSignEnd ℋ).toLinearMap.comp (gradeSignEnd ℋ).toLinearMap)
      LinearMap.id (fun n y hy ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
        rw [gradeSignEnd_of_mem_grade ℋ hy,
          gradeSignEnd_of_mem_grade ℋ (Submodule.smul_mem (ℋ n) _ hy), smul_smul, ← mul_pow]
        simp) x

/-- Self-composition of `gradeSignEnd ℋ` is the identity algebra endomorphism. -/
theorem gradeSignEnd_comp_self (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] :
    (gradeSignEnd ℋ).comp (gradeSignEnd ℋ) = AlgHom.id R H := by
  ext x
  exact gradeSignEnd_gradeSignEnd ℋ x

/-- The grading sign involution packaged as an `R`-algebra automorphism `H ≃ₐ[R] H`. -/
noncomputable def gradeSignAlgEquiv (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] : H ≃ₐ[R] H :=
  AlgEquiv.ofAlgHom (gradeSignEnd ℋ) (gradeSignEnd ℋ)
    (gradeSignEnd_comp_self ℋ) (gradeSignEnd_comp_self ℋ)

/-- Forward evaluation of `HopfAlgebra.gradeSignAlgEquiv`. -/
@[simp, grind =]
theorem gradeSignAlgEquiv_apply (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (x : H) :
    gradeSignAlgEquiv ℋ x = gradeSignEnd ℋ x := by
  rfl

/-- Inverse evaluation of `HopfAlgebra.gradeSignAlgEquiv`. -/
@[simp, grind =]
theorem gradeSignAlgEquiv_symm_apply (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (x : H) :
    (gradeSignAlgEquiv ℋ).symm x = gradeSignEnd ℋ x := by
  rfl

/-- The underlying algebra homomorphism of `gradeSignAlgEquiv ℋ` is `gradeSignEnd ℋ`. -/
theorem toAlgHom_gradeSignAlgEquiv (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] :
    (gradeSignAlgEquiv ℋ).toAlgHom = gradeSignEnd ℋ := by
  ext x
  rfl

/-- Any grading-preserving `R`-algebra homomorphism commutes with `gradeSignEnd`. -/
theorem gradeSignEnd_comp_graded_hom {H₁ H₂ : Type*} [Ring H₁] [Ring H₂]
    [Algebra R H₁] [Algebra R H₂]
    (ℋ₁ : ℕ → Submodule R H₁) (ℋ₂ : ℕ → Submodule R H₂)
    [GradedAlgebra ℋ₁] [GradedAlgebra ℋ₂]
    (f : H₁ →ₐ[R] H₂) (hf : ∀ n : ℕ, ∀ x ∈ ℋ₁ n, f x ∈ ℋ₂ n) :
    (gradeSignEnd ℋ₂).comp f = f.comp (gradeSignEnd ℋ₁) := by
  classical
  ext x
  simp only [AlgHom.comp_apply]
  conv_lhs => rw [← DirectSum.sum_support_decompose ℋ₁ x]
  conv_rhs => rw [← DirectSum.sum_support_decompose ℋ₁ x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn : (DirectSum.decompose ℋ₁ x n : H₁) ∈ ℋ₁ n := (DirectSum.decompose ℋ₁ x n).2
  rw [gradeSignEnd_of_mem_grade ℋ₂ (hf n _ hn), gradeSignEnd_of_mem_grade ℋ₁ hn, map_smul]

end GradeSign

section GradeSignBialgebra

variable {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]

private lemma sum_submodule_le {M : Type*} [AddCommMonoid M] [Module R M]
    {ι : Type*} {s : Finset ι} {F : ι → Submodule R M} {K : Submodule R M}
    (hF : ∀ i ∈ s, F i ≤ K) :
    ∑ i ∈ s, F i ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (hF a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

/-- In a connected `ℕ`-graded `R`-bialgebra, `gradeSignEnd` commutes with comultiplication. -/
theorem comul_gradeSignEnd (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] (x : H) :
    TensorProduct.map (gradeSignEnd ℋ).toLinearMap (gradeSignEnd ℋ).toLinearMap
        (Coalgebra.comul (R := R) x) =
      Coalgebra.comul (R := R) (gradeSignEnd ℋ x) :=
  linearMap_eq_on_graded ℋ
    ((TensorProduct.map (gradeSignEnd ℋ).toLinearMap (gradeSignEnd ℋ).toLinearMap).comp
      (Coalgebra.comul (R := R) (A := H)))
    ((Coalgebra.comul (R := R) (A := H)).comp (gradeSignEnd ℋ).toLinearMap)
    (fun n y hy ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [gradeSignEnd_of_mem_grade ℋ hy, map_smul]
      let g : H ⊗[R] H →ₗ[R] H ⊗[R] H :=
        TensorProduct.map (gradeSignEnd ℋ).toLinearMap (gradeSignEnd ℋ).toLinearMap -
          ((-1 : R) ^ n) • LinearMap.id
      have hmem : Coalgebra.comul (R := R) y ∈ LinearMap.ker g := by
        refine sum_submodule_le (fun ij hij ↦ ?_)
          (Bialgebra.IsConnectedGraded.comul_mem_antidiagonal (ℬ := ℋ) hy)
        rw [Finset.mem_antidiagonal] at hij
        rintro _ ⟨t, rfl⟩
        rw [LinearMap.mem_ker]
        induction t using TensorProduct.inductionOn with
        | tmul u v =>
          simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            TensorProduct.map_tmul, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
          rw [gradeSignEnd_of_mem_grade ℋ u.2, gradeSignEnd_of_mem_grade ℋ v.2,
            TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_smul, ← pow_add, add_comm ij.2 ij.1, hij, sub_self]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]
      rw [LinearMap.mem_ker] at hmem
      exact sub_eq_zero.mp hmem) x

/-- In a connected `ℕ`-graded `R`-bialgebra, `gradeSignEnd` preserves the counit. -/
theorem counit_gradeSignEnd (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] (x : H) :
    Coalgebra.counit (R := R) (gradeSignEnd ℋ x) = Coalgebra.counit (R := R) x :=
  linearMap_eq_on_graded ℋ
    ((Coalgebra.counit (R := R) (A := H)).comp (gradeSignEnd ℋ).toLinearMap)
    (Coalgebra.counit (R := R) (A := H))
    (fun n y hy ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [gradeSignEnd_of_mem_grade ℋ hy, map_smul]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · rw [Bialgebra.IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℋ) hpos hy, smul_zero]) x

/-- The grading sign involution of a connected `ℕ`-graded `R`-bialgebra as a bialgebra
endomorphism `H →ₐc[R] H`. -/
noncomputable def gradeSignBialgHom (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] : H →ₐc[R] H :=
  BialgHom.ofAlgHom (gradeSignEnd ℋ)
    (by
      ext x
      exact counit_gradeSignEnd ℋ x)
    (by
      ext x
      exact comul_gradeSignEnd ℋ x)

/-- The underlying algebra homomorphism of `gradeSignBialgHom ℋ` is `gradeSignEnd ℋ`. -/
theorem gradeSignBialgHom_toAlgHom (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    (gradeSignBialgHom ℋ).toAlgHom = gradeSignEnd ℋ := by
  ext x
  rfl

/-- Pointwise evaluation of `gradeSignBialgHom ℋ`. -/
@[simp, grind =]
theorem gradeSignBialgHom_apply (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] (x : H) :
    gradeSignBialgHom ℋ x = gradeSignEnd ℋ x := by
  rfl

/-- Self-composition of `gradeSignBialgHom ℋ` is the identity bialgebra endomorphism. -/
theorem gradeSignBialgHom_comp_self (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    (gradeSignBialgHom ℋ).comp (gradeSignBialgHom ℋ) = BialgHom.id R H := by
  ext x
  exact gradeSignEnd_gradeSignEnd ℋ x

end GradeSignBialgebra

section BarChar

variable {R H : Type*} [CommRing R] [Ring H] [Algebra R H]

/-- The Aguiar–Bergeron–Sottile character involution `ζ̄ = ζ ∘ gradeSignEnd` on characters of
an `ℕ`-graded `R`-algebra `(H, ℋ)`. -/
noncomputable def barChar (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) : Character R H :=
  ζ.comp (gradeSignEnd ℋ)

/-- Unfolding formula for `HopfAlgebra.barChar`. -/
theorem barChar_def (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (ζ : Character R H) :
    barChar ℋ ζ = ζ.comp (gradeSignEnd ℋ) := by
  rfl

/-- Pointwise evaluation of `HopfAlgebra.barChar`. -/
@[simp, grind =]
theorem barChar_apply (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) (x : H) :
    barChar ℋ ζ x = ζ (gradeSignEnd ℋ x) := by
  rfl

/-- On a homogeneous element `x ∈ ℋ n`, `barChar ℋ ζ` evaluates to `(-1)^n * ζ x`. -/
theorem barChar_of_mem_grade (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) {n : ℕ} {x : H} (hx : x ∈ ℋ n) :
    barChar ℋ ζ x = (-1 : R) ^ n * ζ x := by
  rw [barChar_apply, gradeSignEnd_of_mem_grade ℋ hx, map_smul, smul_eq_mul]

/-- The character involution `barChar` is an involution: `barChar (barChar ζ) = ζ`. -/
@[simp, grind =]
theorem barChar_barChar (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] (ζ : Character R H) :
    barChar ℋ (barChar ℋ ζ) = ζ := by
  ext x
  simp

end BarChar

section BarCharMonoidHom

variable {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]

/-- The character involution `barChar` as an endomorphism of the convolution monoid (hence a
group automorphism when `H` is a Hopf algebra), realized via `charGroupPrecomp`. -/
noncomputable def barCharMonoidHom (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    WithConv (Character R H) →* WithConv (Character R H) :=
  charGroupPrecomp (gradeSignBialgHom ℋ)

/-- Unfolding formula for `HopfAlgebra.barCharMonoidHom`. -/
theorem barCharMonoidHom_def (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    barCharMonoidHom ℋ = charGroupPrecomp (gradeSignBialgHom ℋ) := by
  rfl

/-- Evaluation of `barCharMonoidHom ℋ` on a character in the convolution monoid. -/
@[simp, grind =]
theorem barCharMonoidHom_apply (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] (ζ : WithConv (Character R H)) :
    barCharMonoidHom ℋ ζ = WithConv.toConv (barChar ℋ ζ.ofConv) := by
  rfl

/-- `barCharMonoidHom ℋ` is an involution of the character convolution monoid. -/
theorem barCharMonoidHom_comp_self (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    (barCharMonoidHom ℋ).comp (barCharMonoidHom ℋ) =
      MonoidHom.id (WithConv (Character R H)) := by
  rw [barCharMonoidHom_def, ← charGroupPrecomp_comp, gradeSignBialgHom_comp_self,
    charGroupPrecomp_id]

/-- `barChar` fixes the convolution identity (the counit). -/
theorem barChar_convOne (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    barChar ℋ (1 : WithConv (Character R H)).ofConv =
      (1 : WithConv (Character R H)).ofConv := by
  have h := (barCharMonoidHom ℋ).map_one
  rw [barCharMonoidHom_apply] at h
  exact congrArg WithConv.ofConv h

/-- `barChar` is multiplicative with respect to the convolution product. -/
theorem barChar_convMul (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] (ζ₁ ζ₂ : WithConv (Character R H)) :
    WithConv.toConv (barChar ℋ (ζ₁ * ζ₂).ofConv) =
      WithConv.toConv (barChar ℋ ζ₁.ofConv) * WithConv.toConv (barChar ℋ ζ₂.ofConv) := by
  simpa only [barCharMonoidHom_apply] using (barCharMonoidHom ℋ).map_mul ζ₁ ζ₂

end BarCharMonoidHom

section BarCharHopf

/-- `barChar` commutes with convolution inversion in a connected `ℕ`-graded Hopf algebra. -/
theorem barChar_convInv {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]
    (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] [Bialgebra.IsConnectedGraded R ℋ]
    (ζ : WithConv (Character R H)) :
    WithConv.toConv (barChar ℋ (ζ⁻¹).ofConv) =
      (WithConv.toConv (barChar ℋ ζ.ofConv))⁻¹ := by
  simpa only [barCharMonoidHom_apply] using (barCharMonoidHom ℋ).map_inv ζ

end BarCharHopf

/-! ### 3. Even and Odd Characters -/

section EvenOdd

variable {R H : Type*} [CommRing R] [Ring H]

/-- A character `ζ` of an `ℕ`-graded `R`-algebra `(H, ℋ)` is even if `barChar ℋ ζ = ζ`. -/
def IsEvenChar [Algebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) : Prop :=
  barChar ℋ ζ = ζ

/-- Unfolding characterization of `HopfAlgebra.IsEvenChar`. -/
@[simp, grind =]
theorem isEvenChar_iff [Algebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) :
    IsEvenChar ℋ ζ ↔ barChar ℋ ζ = ζ := by
  rfl

/-- A character `ζ` is even iff `(-1)^n * ζ x = ζ x` for every homogeneous element `x ∈ ℋ n`. -/
theorem isEvenChar_iff_mem_grade [Algebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) :
    IsEvenChar ℋ ζ ↔ ∀ n : ℕ, ∀ x ∈ ℋ n, (-1 : R) ^ n * ζ x = ζ x := by
  rw [isEvenChar_iff]
  refine ⟨fun h n x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← barChar_of_mem_grade ℋ ζ hx, h]
  · ext x
    exact linearMap_eq_on_graded ℋ (barChar ℋ ζ).toLinearMap ζ.toLinearMap
      (fun n y hy ↦ by
        simp only [AlgHom.toLinearMap_apply]
        rw [barChar_of_mem_grade ℋ ζ hy, h n y hy]) x

/-- A character `ζ` of an `ℕ`-graded Hopf algebra `(H, ℋ)` is odd if `ζ̄ = ζ⁻¹` in the
character convolution group `WithConv (Character R H)`. -/
def IsOddChar [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) : Prop :=
  WithConv.toConv (barChar ℋ ζ) = (WithConv.toConv ζ)⁻¹

/-- Unfolding characterization of `HopfAlgebra.IsOddChar`. -/
@[simp, grind =]
theorem isOddChar_iff [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) :
    IsOddChar ℋ ζ ↔ WithConv.toConv (barChar ℋ ζ) = (WithConv.toConv ζ)⁻¹ := by
  rfl

/-- A character `ζ` is odd iff `ζ * ζ̄ = 1` in the character convolution group. -/
theorem isOddChar_iff_convMul [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    (ζ : Character R H) :
    IsOddChar ℋ ζ ↔ WithConv.toConv ζ * WithConv.toConv (barChar ℋ ζ) = 1 := by
  rw [isOddChar_iff, mul_eq_one_iff_inv_eq, eq_comm]

/-- The counit (convolution identity) is an even character. -/
theorem isEvenChar_one [Bialgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    IsEvenChar ℋ (1 : WithConv (Character R H)).ofConv := by
  exact barChar_convOne ℋ

/-- The convolution product of two even characters is even. -/
theorem isEvenChar_convMul [Bialgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] {ζ₁ ζ₂ : WithConv (Character R H)}
    (h₁ : IsEvenChar ℋ ζ₁.ofConv) (h₂ : IsEvenChar ℋ ζ₂.ofConv) :
    IsEvenChar ℋ (ζ₁ * ζ₂).ofConv := by
  rw [isEvenChar_iff] at h₁ h₂ ⊢
  apply WithConv.toConv_injective
  rw [barChar_convMul, h₁, h₂, WithConv.toConv_ofConv, WithConv.toConv_ofConv,
    WithConv.toConv_ofConv]

/-- The convolution inverse of an even character is even. -/
theorem isEvenChar_convInv [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] {ζ : WithConv (Character R H)}
    (h : IsEvenChar ℋ ζ.ofConv) :
    IsEvenChar ℋ (ζ⁻¹).ofConv := by
  rw [isEvenChar_iff] at h ⊢
  apply WithConv.toConv_injective
  rw [barChar_convInv, h, WithConv.toConv_ofConv, WithConv.toConv_ofConv]

/-- The subgroup of even characters inside the character convolution group. -/
noncomputable def evenCharSubgroup [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] : Subgroup (WithConv (Character R H)) where
  carrier := {ζ | IsEvenChar ℋ ζ.ofConv}
  one_mem' := isEvenChar_one ℋ
  mul_mem' := fun h₁ h₂ ↦ isEvenChar_convMul ℋ h₁ h₂
  inv_mem' := fun h ↦ isEvenChar_convInv ℋ h

/-- Membership characterization for `HopfAlgebra.evenCharSubgroup`. -/
@[simp, grind =]
theorem mem_evenCharSubgroup_iff [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] (ζ : WithConv (Character R H)) :
    ζ ∈ evenCharSubgroup ℋ ↔ IsEvenChar ℋ ζ.ofConv := by
  rfl

/-- The counit (convolution identity) is an odd character. -/
theorem isOddChar_one [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] :
    IsOddChar ℋ (1 : WithConv (Character R H)).ofConv := by
  rw [isOddChar_iff, barChar_convOne, WithConv.toConv_ofConv, inv_one]

/-- The convolution inverse of an odd character is odd. -/
theorem isOddChar_convInv [HopfAlgebra R H] (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]
    [Bialgebra.IsConnectedGraded R ℋ] {ζ : WithConv (Character R H)}
    (h : IsOddChar ℋ ζ.ofConv) :
    IsOddChar ℋ (ζ⁻¹).ofConv := by
  rw [isOddChar_iff] at h ⊢
  rw [barChar_convInv, h, WithConv.toConv_ofConv, WithConv.toConv_ofConv]

/-- The convolution product of two commuting odd characters is odd. -/
theorem isOddChar_convMul_of_commute [HopfAlgebra R H] (ℋ : ℕ → Submodule R H)
    [GradedAlgebra ℋ] [Bialgebra.IsConnectedGraded R ℋ]
    {ζ₁ ζ₂ : WithConv (Character R H)}
    (h₁ : IsOddChar ℋ ζ₁.ofConv) (h₂ : IsOddChar ℋ ζ₂.ofConv)
    (hcomm : Commute ζ₁ ζ₂) :
    IsOddChar ℋ (ζ₁ * ζ₂).ofConv := by
  rw [isOddChar_iff] at h₁ h₂ ⊢
  rw [barChar_convMul, h₁, h₂, WithConv.toConv_ofConv, WithConv.toConv_ofConv,
    WithConv.toConv_ofConv, mul_inv_rev, hcomm.inv_inv.eq]

/-- In a cocommutative connected `ℕ`-graded Hopf algebra, the convolution product of two odd
characters is odd. -/
theorem isOddChar_convMul [HopfAlgebra R H] [IsCocomm R H] (ℋ : ℕ → Submodule R H)
    [GradedAlgebra ℋ] [Bialgebra.IsConnectedGraded R ℋ]
    {ζ₁ ζ₂ : WithConv (Character R H)}
    (h₁ : IsOddChar ℋ ζ₁.ofConv) (h₂ : IsOddChar ℋ ζ₂.ofConv) :
    IsOddChar ℋ (ζ₁ * ζ₂).ofConv :=
  isOddChar_convMul_of_commute ℋ h₁ h₂ (mul_comm ζ₁ ζ₂)

end EvenOdd

/-! ### 4. Morphisms of Combinatorial Hopf Algebras -/

section CombinatorialHopfHom

/-- A bialgebra homomorphism `f : H₁ →ₐc[R] H₂` is graded if it maps each homogeneous component
`ℋ₁ n` into `ℋ₂ n`. -/
def IsGradedBialgHom {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [Bialgebra R H₁] [Bialgebra R H₂]
    (ℋ₁ : ℕ → Submodule R H₁) (ℋ₂ : ℕ → Submodule R H₂) (f : H₁ →ₐc[R] H₂) : Prop :=
  ∀ n : ℕ, ∀ x ∈ ℋ₁ n, f x ∈ ℋ₂ n

/-- Unfolding characterization of `HopfAlgebra.IsGradedBialgHom`. -/
@[simp, grind =]
theorem isGradedBialgHom_iff {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [Bialgebra R H₁] [Bialgebra R H₂]
    (ℋ₁ : ℕ → Submodule R H₁) (ℋ₂ : ℕ → Submodule R H₂) (f : H₁ →ₐc[R] H₂) :
    IsGradedBialgHom ℋ₁ ℋ₂ f ↔ ∀ n : ℕ, ∀ x ∈ ℋ₁ n, f x ∈ ℋ₂ n := by
  rfl

/-- The identity bialgebra homomorphism is graded. -/
theorem IsGradedBialgHom.id {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    (ℋ : ℕ → Submodule R H) :
    IsGradedBialgHom ℋ ℋ (BialgHom.id R H) := fun _ _ hx ↦ hx

/-- Composition of graded bialgebra homomorphisms is graded. -/
theorem IsGradedBialgHom.comp {R H₁ H₂ H₃ : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [Semiring H₃]
    [Bialgebra R H₁] [Bialgebra R H₂] [Bialgebra R H₃]
    {ℋ₁ : ℕ → Submodule R H₁} {ℋ₂ : ℕ → Submodule R H₂} {ℋ₃ : ℕ → Submodule R H₃}
    {g : H₂ →ₐc[R] H₃} {f : H₁ →ₐc[R] H₂}
    (hg : IsGradedBialgHom ℋ₂ ℋ₃ g) (hf : IsGradedBialgHom ℋ₁ ℋ₂ f) :
    IsGradedBialgHom ℋ₁ ℋ₃ (g.comp f) :=
  fun n x hx ↦ hg n (f x) (hf n x hx)

/-- A morphism of combinatorial Hopf algebras `(H₁, ζ₁) → (H₂, ζ₂)` is a graded bialgebra
homomorphism `f : H₁ →ₐc[R] H₂` intertwining the distinguished characters (`ζ₂ ∘ f = ζ₁`). -/
def IsCombinatorialHopfHom {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [Bialgebra R H₁] [Bialgebra R H₂]
    (ℋ₁ : ℕ → Submodule R H₁) (ℋ₂ : ℕ → Submodule R H₂)
    (ζ₁ : Character R H₁) (ζ₂ : Character R H₂) (f : H₁ →ₐc[R] H₂) : Prop :=
  IsGradedBialgHom ℋ₁ ℋ₂ f ∧ ζ₂.comp f.toAlgHom = ζ₁

/-- Unfolding characterization of `HopfAlgebra.IsCombinatorialHopfHom`. -/
@[simp, grind =]
theorem isCombinatorialHopfHom_iff {R H₁ H₂ : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [Bialgebra R H₁] [Bialgebra R H₂]
    (ℋ₁ : ℕ → Submodule R H₁) (ℋ₂ : ℕ → Submodule R H₂)
    (ζ₁ : Character R H₁) (ζ₂ : Character R H₂) (f : H₁ →ₐc[R] H₂) :
    IsCombinatorialHopfHom ℋ₁ ℋ₂ ζ₁ ζ₂ f ↔
      IsGradedBialgHom ℋ₁ ℋ₂ f ∧ ζ₂.comp f.toAlgHom = ζ₁ := by
  rfl

/-- The identity bialgebra homomorphism is a morphism of combinatorial Hopf algebras. -/
theorem IsCombinatorialHopfHom.id {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    (ℋ : ℕ → Submodule R H) (ζ : Character R H) :
    IsCombinatorialHopfHom ℋ ℋ ζ ζ (BialgHom.id R H) :=
  ⟨IsGradedBialgHom.id ℋ, by ext x; rfl⟩

/-- Composition of morphisms of combinatorial Hopf algebras is a morphism of combinatorial
Hopf algebras. -/
theorem IsCombinatorialHopfHom.comp {R H₁ H₂ H₃ : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [Semiring H₃]
    [Bialgebra R H₁] [Bialgebra R H₂] [Bialgebra R H₃]
    {ℋ₁ : ℕ → Submodule R H₁} {ℋ₂ : ℕ → Submodule R H₂} {ℋ₃ : ℕ → Submodule R H₃}
    {ζ₁ : Character R H₁} {ζ₂ : Character R H₂} {ζ₃ : Character R H₃}
    {g : H₂ →ₐc[R] H₃} {f : H₁ →ₐc[R] H₂}
    (hg : IsCombinatorialHopfHom ℋ₂ ℋ₃ ζ₂ ζ₃ g)
    (hf : IsCombinatorialHopfHom ℋ₁ ℋ₂ ζ₁ ζ₂ f) :
    IsCombinatorialHopfHom ℋ₁ ℋ₃ ζ₁ ζ₃ (g.comp f) :=
  ⟨hg.1.comp hf.1, by
    change ζ₃.comp (g.toAlgHom.comp f.toAlgHom) = ζ₁
    rw [← AlgHom.comp_assoc, hg.2, hf.2]⟩

/-- A morphism of combinatorial Hopf algebras intertwines the character involution `barChar`. -/
theorem IsCombinatorialHopfHom.barChar_comp {R H₁ H₂ : Type*} [CommRing R]
    [Ring H₁] [Ring H₂] [Bialgebra R H₁] [Bialgebra R H₂]
    {ℋ₁ : ℕ → Submodule R H₁} {ℋ₂ : ℕ → Submodule R H₂}
    [GradedAlgebra ℋ₁] [GradedAlgebra ℋ₂]
    {ζ₁ : Character R H₁} {ζ₂ : Character R H₂} {f : H₁ →ₐc[R] H₂}
    (hf : IsCombinatorialHopfHom ℋ₁ ℋ₂ ζ₁ ζ₂ f) :
    (barChar ℋ₂ ζ₂).comp f.toAlgHom = barChar ℋ₁ ζ₁ := by
  rw [barChar_def, barChar_def, AlgHom.comp_assoc,
    gradeSignEnd_comp_graded_hom ℋ₁ ℋ₂ f.toAlgHom hf.1, ← AlgHom.comp_assoc, hf.2]

/-- Pulling back an even character along a combinatorial Hopf algebra morphism yields an even
character. -/
theorem IsCombinatorialHopfHom.isEvenChar_of_target {R H₁ H₂ : Type*} [CommRing R]
    [Ring H₁] [Ring H₂] [Bialgebra R H₁] [Bialgebra R H₂]
    {ℋ₁ : ℕ → Submodule R H₁} {ℋ₂ : ℕ → Submodule R H₂}
    [GradedAlgebra ℋ₁] [GradedAlgebra ℋ₂]
    {ζ₁ : Character R H₁} {ζ₂ : Character R H₂} {f : H₁ →ₐc[R] H₂}
    (hf : IsCombinatorialHopfHom ℋ₁ ℋ₂ ζ₁ ζ₂ f) (h₂ : IsEvenChar ℋ₂ ζ₂) :
    IsEvenChar ℋ₁ ζ₁ := by
  rw [isEvenChar_iff] at h₂ ⊢
  rw [← hf.barChar_comp, h₂, hf.2]

/-- Pulling back an odd character along a combinatorial Hopf algebra morphism yields an odd
character. -/
theorem IsCombinatorialHopfHom.isOddChar_of_target {R H₁ H₂ : Type*} [CommRing R]
    [Ring H₁] [Ring H₂] [HopfAlgebra R H₁] [HopfAlgebra R H₂]
    {ℋ₁ : ℕ → Submodule R H₁} {ℋ₂ : ℕ → Submodule R H₂}
    [GradedAlgebra ℋ₁] [GradedAlgebra ℋ₂]
    {ζ₁ : Character R H₁} {ζ₂ : Character R H₂} {f : H₁ →ₐc[R] H₂}
    (hf : IsCombinatorialHopfHom ℋ₁ ℋ₂ ζ₁ ζ₂ f) (h₂ : IsOddChar ℋ₂ ζ₂) :
    IsOddChar ℋ₁ ζ₁ := by
  rw [isOddChar_iff] at h₂ ⊢
  calc
    WithConv.toConv (barChar ℋ₁ ζ₁)
        = WithConv.toConv ((barChar ℋ₂ ζ₂).comp f.toAlgHom) := by rw [hf.barChar_comp]
    _ = charGroupPrecomp f (WithConv.toConv (barChar ℋ₂ ζ₂)) := by simp
    _ = charGroupPrecomp f (WithConv.toConv ζ₂)⁻¹ := by rw [h₂]
    _ = (charGroupPrecomp f (WithConv.toConv ζ₂))⁻¹ := map_inv _ _
    _ = (WithConv.toConv ζ₁)⁻¹ := by simp [hf.2]

end CombinatorialHopfHom

/-! ### 5. Concrete Positive and Negative Witnesses on `Polynomial` -/

section PolynomialWitnesses

/-- On the polynomial bialgebra `R[X]`, `gradeSignEnd` sends the indeterminate `X` to `-X`. -/
theorem gradeSignEnd_polynomial_X {R : Type*} [CommRing R] :
    gradeSignEnd (Polynomial.monomialSubmodule R) (Polynomial.X : R[X]) = -Polynomial.X := by
  rw [gradeSignEnd_of_mem_grade (Polynomial.monomialSubmodule R)
    (Polynomial.X_mem_monomialSubmodule R)]
  simp

/-- On `R[X]`, the character involution `barChar` sends evaluation at `a` to evaluation at `-a`. -/
theorem barChar_polynomial_aeval {R : Type*} [CommRing R] (a : R) :
    barChar (Polynomial.monomialSubmodule R) (Polynomial.aeval a) = Polynomial.aeval (-a) := by
  apply Polynomial.algHom_ext
  simp [gradeSignEnd_polynomial_X]

/-- On `R[X]`, convolution of evaluation characters adds the evaluation points. -/
theorem polynomial_aeval_convMul {R : Type*} [CommRing R] (a b : R) :
    WithConv.toConv (Polynomial.aeval a : Character R R[X]) *
        WithConv.toConv (Polynomial.aeval b : Character R R[X]) =
      WithConv.toConv (Polynomial.aeval (a + b) : Character R R[X]) := by
  apply WithConv.ofConv_injective
  apply Polynomial.algHom_ext
  simp only [Polynomial.aeval_X]
  change (WithConv.toConv (Polynomial.aeval a : Character R R[X]) *
    WithConv.toConv (Polynomial.aeval b : Character R R[X])) Polynomial.X = a + b
  rw [AlgHom.convMul_apply, Polynomial.comul_X, map_add]
  simp

/-- Evaluation at `0` on `R[X]` is the convolution identity character (the counit). -/
theorem polynomial_aeval_zero_eq_convOne {R : Type*} [CommRing R] :
    (Polynomial.aeval (0 : R) : Character R R[X]) =
      (1 : WithConv (Character R R[X])).ofConv := by
  apply Polynomial.algHom_ext
  rw [Polynomial.aeval_X, charOne_apply, Polynomial.counit_X]

/-- Every evaluation character `Polynomial.aeval a` on `R[X]` is odd with respect to the
connected-graded Hopf algebra structure on `R[X]`. -/
theorem polynomial_aeval_isOddChar {R : Type*} [CommRing R] (a : R) :
    let _ : HopfAlgebra R R[X] :=
      Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule R)
    IsOddChar (Polynomial.monomialSubmodule R) (Polynomial.aeval a) := by
  let _ : HopfAlgebra R R[X] :=
    Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule R)
  rw [isOddChar_iff_convMul, barChar_polynomial_aeval, polynomial_aeval_convMul,
    add_neg_cancel, polynomial_aeval_zero_eq_convOne, WithConv.toConv_ofConv]

/-- Concrete witness on `ℤ[X]`: evaluation at `1` is an odd character and not an even
character. -/
theorem polynomial_int_aeval_one_isOddChar_and_not_isEvenChar :
    let _ : HopfAlgebra ℤ ℤ[X] :=
      Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule ℤ)
    IsOddChar (Polynomial.monomialSubmodule ℤ) (Polynomial.aeval (1 : ℤ)) ∧
      ¬ IsEvenChar (Polynomial.monomialSubmodule ℤ) (Polynomial.aeval (1 : ℤ)) := by
  let _ : HopfAlgebra ℤ ℤ[X] :=
    Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule ℤ)
  refine ⟨polynomial_aeval_isOddChar (1 : ℤ), fun h ↦ ?_⟩
  rw [isEvenChar_iff, barChar_polynomial_aeval] at h
  have hx := DFunLike.congr_fun h (Polynomial.X : ℤ[X])
  simp at hx

/-- Concrete witness on `ℤ[X]`: evaluation at `0` (the counit) is both even and odd. -/
theorem polynomial_int_aeval_zero_isEvenChar_and_isOddChar :
    let _ : HopfAlgebra ℤ ℤ[X] :=
      Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule ℤ)
    IsEvenChar (Polynomial.monomialSubmodule ℤ) (Polynomial.aeval (0 : ℤ)) ∧
      IsOddChar (Polynomial.monomialSubmodule ℤ) (Polynomial.aeval (0 : ℤ)) := by
  let _ : HopfAlgebra ℤ ℤ[X] :=
    Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule ℤ)
  refine ⟨?_, polynomial_aeval_isOddChar (0 : ℤ)⟩
  rw [isEvenChar_iff, barChar_polynomial_aeval, neg_zero]

end PolynomialWitnesses

end HopfAlgebra
