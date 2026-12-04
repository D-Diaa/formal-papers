module

public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import PaperLib.Algebra.DifferentialGraded.Derivation.Homotopy
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Derivation
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength

import Mathlib.GroupTheory.GroupAction.Ring
import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.Module.GradedModule.Finsupp

/-!
# Arbitrary-Degree Graded Derivations, Euler Operators, and Dual Contractions

This module develops the calculus of arbitrary-degree `ℤ`-graded derivations, degree-`0`
endomorphism derivations, word-length Euler and input-degree weight operators, and dual interior
contractions on the signed symmetric algebra `TauCeti.SignedSym G` of an internally `ℤ`-graded
module `G : TauCeti.InternalGrading R V ℤ` over an arbitrary commutative ring `R`:

- **Universal arbitrary-degree graded derivations**: for every shift `k : ℤ` and homogeneous
  `R`-linear map `δ : V →ₗ[R] SignedSym G` of degree `k`, `2 × 2` triangular matrices twist
  the `(1, 1)` entry by `TauCeti.InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k` and lift
  to `TauCeti.SignedSym.liftGradedDerivation`, yielding an `R`-linear equivalence
  `TauCeti.SignedSym.gradedDerivationEquivHomogeneous` between
  `TauCeti.gradedDerivationSubmodule (signedSymPiece G) k` and
  `TauCeti.LinearMap.homogeneousSubmodule G.piece (signedSymPiece G) k` that agrees at `k = 1` with
  `TauCeti.SignedSym.liftDerivation` and reduces graded commutator identities
  (`TauCeti.SignedSym.gradedEndBracket_eq_zero_iff_generator`) to generators.
- **Endomorphism derivations, word-length Euler operator, and input-degree weight operator**:
  `TauCeti.SignedSym.derivationOfEnd` extends any degree-`0` homogeneous endomorphism of `V` to an
  unsigned word-length-preserving derivation respecting commutator brackets. Specializing to
  `LinearMap.id` and `TauCeti.InternalGrading.degreeWeightEnd` defines
  `TauCeti.SignedSym.wordEulerDerivation` (acting as `n • ·` on `lengthPiece G n`) and
  `TauCeti.SignedSym.inputWeightDerivation` (acting as `p • ·` on `signedSymPiece G p`), which
  commute with each other.
- **Dual interior contractions and Clifford--Weyl supercommutators**: for every `d : ℤ`,
  `TauCeti.SignedSym.contractDual G d` extends functionals `φ ∈ G.dualPiece (-d)` along
  `x ↦ algebraMap R _ (φ.1 x)` as degree-`(-d)` graded derivations lowering word length
  by `1`, satisfying `[i_{G, d₁}(φ₁), i_{G, d₂}(φ₂)]_{gr} = 0`, odd `2`-torsion
  `2 • (i(φ) ∘ₗ i(φ)) = 0` (and square-zero under `[Invertible (2 : R)]`), and the
  Clifford--Weyl identity `[i_{G, d}(φ), μ_{ι_G(v)}]_{gr} = φ(v) • id` for `v ∈ G.piece p`.
- **Nontrivial witnesses**: over every nontrivial commutative ring `R`, explicit free graded module
  realizations witnessing `wordEulerDerivation G ≠ 0`,
  `inputWeightDerivation G ≠ wordEulerDerivation G`, and `contractDual G d φ ≠ 0`.

## Main declarations

- `TauCeti.SignedSym.liftGradedDerivation`,
  `TauCeti.SignedSym.isGradedDerivation_liftGradedDerivation`,
  `TauCeti.SignedSym.eq_liftGradedDerivation`,
  `TauCeti.SignedSym.existsUnique_gradedDerivation_extension`,
  `TauCeti.SignedSym.liftGradedDerivation_one_eq_liftDerivation`,
  `TauCeti.SignedSym.gradedDerivationEquivHomogeneous`,
  `TauCeti.SignedSym.gradedEndBracket_eq_liftGradedDerivation`,
  `TauCeti.SignedSym.gradedEndBracket_eq_zero_iff_generator`.
- `TauCeti.InternalGrading.degreeWeightEnd`,
  `TauCeti.InternalGrading.isHomogeneous_degreeWeightEnd`,
  `TauCeti.SignedSym.derivationOfEnd`, `TauCeti.SignedSym.gradedEndBracket_derivationOfEnd`,
  `TauCeti.SignedSym.wordEulerDerivation`,
  `TauCeti.SignedSym.wordEulerDerivation_of_mem_lengthPiece`,
  `TauCeti.SignedSym.inputWeightDerivation`,
  `TauCeti.SignedSym.inputWeightDerivation_of_mem_signedSymPiece`,
  `TauCeti.SignedSym.wordEulerDerivation_comp_inputWeightDerivation_comm`.
- `TauCeti.SignedSym.contractDual`, `TauCeti.SignedSym.isGradedDerivation_contractDual`,
  `TauCeti.SignedSym.contractDual_mem_lengthPiece`,
  `TauCeti.SignedSym.contractDual_eq_zero_of_mem_lengthPiece_zero`,
  `TauCeti.SignedSym.gradedEndBracket_contractDual`,
  `TauCeti.SignedSym.two_nsmul_contractDual_comp_self_of_odd`,
  `TauCeti.SignedSym.contractDual_comp_self_eq_zero_of_odd`,
  `TauCeti.SignedSym.contractDual_generator_mul_sub`,
  `TauCeti.SignedSym.gradedEndBracket_contractDual_mulLeft_generator`.
- `TauCeti.SignedSym.exists_nontrivial_wordEulerDerivation_ne_zero`,
  `TauCeti.SignedSym.exists_nontrivial_inputWeightDerivation_ne_wordEulerDerivation`,
  `TauCeti.SignedSym.exists_nontrivial_contractDual_ne_zero`.
-/

public section

open scoped DirectSum

/-! ### 1. Degree-weight endomorphism on internally `ℤ`-graded modules -/

namespace TauCeti.InternalGrading

section DegreeWeight

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- The **degree-weight endomorphism** of an internally `ℤ`-graded `R`-module `(V, G)`, acting on
each homogeneous piece `G.piece p` as multiplication by the integer degree `p`. -/
@[expose] noncomputable def degreeWeightEnd (G : InternalGrading R V ℤ) : V →ₗ[R] V :=
  DirectSum.coeLinearMap (fun p ↦ G.piece p) ∘ₗ
    DirectSum.toModule R ℤ (⨁ p : ℤ, G.piece p)
      (fun p ↦ DirectSum.lof R ℤ (fun q ↦ G.piece q) p ∘ₗ
        Module.End.smulLeft (p : R) (Set.intCast_mem_center R p)) ∘ₗ
    (DirectSum.decomposeLinearEquiv G.piece).toLinearMap

/-- Definitional formula for `TauCeti.InternalGrading.degreeWeightEnd`. -/
theorem degreeWeightEnd_def (G : InternalGrading R V ℤ) :
    G.degreeWeightEnd =
      DirectSum.coeLinearMap (fun p ↦ G.piece p) ∘ₗ
        DirectSum.toModule R ℤ (⨁ p : ℤ, G.piece p)
          (fun p ↦ DirectSum.lof R ℤ (fun q ↦ G.piece q) p ∘ₗ
            Module.End.smulLeft (p : R) (Set.intCast_mem_center R p)) ∘ₗ
        (DirectSum.decomposeLinearEquiv G.piece).toLinearMap :=
  rfl

/-- On a homogeneous element `x ∈ G.piece p`, `G.degreeWeightEnd` scales `x` by `p`. -/
theorem degreeWeightEnd_apply_of_mem (G : InternalGrading R V ℤ) {p : ℤ} {x : V}
    (hx : x ∈ G.piece p) :
    G.degreeWeightEnd x = p • x := by
  rw [degreeWeightEnd_def]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem (ℳ := G.piece) hx,
    ← DirectSum.lof_eq_of R ℤ (fun q : ℤ ↦ G.piece q)]
  simp [DirectSum.toModule_lof, Int.cast_smul_eq_zsmul]

/-- On the degree-`p` homogeneous component of any element `x : V`, `G.degreeWeightEnd` scales by
`p`. -/
@[simp, grind =]
theorem degreeWeightEnd_decompose (G : InternalGrading R V ℤ) (x : V) (p : ℤ) :
    G.degreeWeightEnd (DirectSum.decompose G.piece x p : V) =
      p • (DirectSum.decompose G.piece x p : V) :=
  degreeWeightEnd_apply_of_mem G (DirectSum.decompose G.piece x p).2

/-- The degree-weight endomorphism `G.degreeWeightEnd` is homogeneous of degree `0`. -/
theorem isHomogeneous_degreeWeightEnd (G : InternalGrading R V ℤ) :
    LinearMap.IsHomogeneous G.degreeWeightEnd G.piece G.piece 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun p x hx ↦ ?_
  rw [add_zero, degreeWeightEnd_apply_of_mem G hx]
  exact zsmul_mem hx p

end DegreeWeight

end TauCeti.InternalGrading

/-! ### 2. Universal arbitrary-degree graded derivations on `SignedSym G` -/

namespace TauCeti.SignedSym

section ArbitraryDegreeLift

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {G : InternalGrading R V ℤ}

private theorem eq_zero_of_signed_leibniz (s : ℤ → ℤˣ)
    {D : SignedSym G →ₗ[R] SignedSym G}
    (hD : ∀ ⦃p : ℤ⦄ ⦃a : SignedSym G⦄, a ∈ signedSymPiece G p → ∀ b : SignedSym G,
      D (a * b) = D a * b + s p • (a * D b))
    (hgen : ∀ x, D (generator G x) = 0) : D = 0 := by
  have hone : D 1 = 0 := by
    have h := hD (SetLike.GradedOne.one_mem (A := signedSymPiece G)) 1
    simp only [mul_one, one_mul, left_eq_add] at h
    exact (smul_eq_zero_iff_eq (s 0)).mp h
  have hhom : ∀ {p : ℤ} {a : SignedSym G}, a ∈ signedSymPiece G p → D a = 0 := fun ha ↦
    (homogeneous_induction G (P := fun p a ↦ a ∈ signedSymPiece G p ∧ D a = 0)
      ⟨SetLike.GradedOne.one_mem, hone⟩
      (fun _ x hx ↦ ⟨generator_mem_signedSymPiece G hx, hgen x⟩)
      (fun _ _ _ _ ha hb ↦ ⟨SetLike.mul_mem_graded ha.1 hb.1, by
        rw [hD ha.1, ha.2, hb.2, zero_mul, mul_zero, zero_add]; exact smul_zero _⟩)
      (fun _ ↦ ⟨zero_mem _, map_zero D⟩)
      (fun _ _ _ ha hb ↦ ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩)
      (fun _ r _ ha ↦ ⟨Submodule.smul_mem _ r ha.1, by rw [map_smul, ha.2, smul_zero]⟩) ha).2
  ext a
  induction a using DirectSum.Decomposition.inductionOn (signedSymPiece G) with
  | zero => simp
  | homogeneous a => exact hhom a.2
  | add a b ha hb => simp_all

private theorem mul_add_koszulTwistAlgEquiv_mul_comm (k : ℤ) {p q : ℤ}
    {a b a' b' : SignedSym G}
    (ha : a ∈ signedSymPiece G p) (hb : b ∈ signedSymPiece G q)
    (ha' : a' ∈ signedSymPiece G (p + k)) (hb' : b' ∈ signedSymPiece G (q + k)) :
    a' * b + InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k a * b' =
      ((p * q).negOnePow : ℤ) •
        (b' * a + InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k b * a') := by
  have h₁ : ((p + k) * q).negOnePow = (p * q).negOnePow * (k * q).negOnePow := by
    rw [← Int.negOnePow_add]; congr 1; ring
  have h₂ : (k * p).negOnePow * (p * (q + k)).negOnePow = (p * q).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨k * p, by ring⟩
  rw [InternalGrading.koszulTwistAlgEquiv_apply_of_mem (signedSymPiece G) k ha,
    InternalGrading.koszulTwistAlgEquiv_apply_of_mem (signedSymPiece G) k hb,
    smul_mul_assoc, smul_mul_assoc,
    mul_eq_uzpow_smul_mul G ha' hb, mul_eq_uzpow_smul_mul G ha hb',
    ← Int.negOnePow_def, ← Int.negOnePow_def, h₁, ← h₂]
  simp only [Units.smul_def, Units.val_mul, mul_smul]
  module

private noncomputable def gradedTriangular (k : ℤ) (δ : V →ₗ[R] SignedSym G) :
    V →ₗ[R] Matrix (Fin 2) (Fin 2) (SignedSym G) where
  toFun x := Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => generator G x | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => δ x
    | ⟨1, _⟩, ⟨1, _⟩ =>
        InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k (generator G x)
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r x := by ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem gradedTriangular_mul_gradedTriangular {k : ℤ} {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) {p q : ℤ} {x y : V}
    (hx : x ∈ G.piece p) (hy : y ∈ G.piece q) :
    gradedTriangular k δ x * gradedTriangular k δ y =
      ((-1 : ℤˣ) ^ (p * q)) • (gradedTriangular k δ y * gradedTriangular k δ x) := by
  have hgx := generator_mem_signedSymPiece G hx
  have hgy := generator_mem_signedSymPiece G hy
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [gradedTriangular, Matrix.mul_apply, Fin.sum_univ_two, Units.smul_def] using
      mul_eq_uzpow_smul_mul G hgx hgy
  · simp [gradedTriangular, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [gradedTriangular, Matrix.mul_apply, Fin.sum_univ_two, ← Int.negOnePow_def,
      Units.smul_def] using
      mul_add_koszulTwistAlgEquiv_mul_comm k hgx hgy (hδ.map_mem hx) (hδ.map_mem hy)
  · have key :
        InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k (generator G x) *
            InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k (generator G y) =
          ((-1 : ℤˣ) ^ (p * q)) •
            (InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k (generator G y) *
              InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k (generator G x)) := by
      rw [← map_mul (InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k),
        ← map_mul (InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k),
        generator_mul_generator G hx hy, map_zsmul_unit]
    simpa [gradedTriangular, Matrix.mul_apply, Fin.sum_univ_two, Units.smul_def] using key

private noncomputable def gradedTriangularLift (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) :
    SignedSym G →ₐ[R] Matrix (Fin 2) (Fin 2) (SignedSym G) :=
  lift G (gradedTriangular k δ) fun _ _ _ _ hx hy ↦
    gradedTriangular_mul_gradedTriangular hδ hx hy

private theorem gradedTriangularLift_entries (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) (a : SignedSym G) :
    gradedTriangularLift k δ hδ a 0 0 = a ∧
      gradedTriangularLift k δ hδ a 0 1 = 0 ∧
      gradedTriangularLift k δ hδ a 1 1 =
        InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k a := by
  induction a using SignedSym.induction with
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | generator x => simp [gradedTriangularLift, gradedTriangular]
  | mul a b ha hb =>
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, hb.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2.1, hb.2.1]
    · simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.2.2, hb.2.1, mul_zero, zero_add]
      rw [hb.2.2]
  | add a b ha hb => simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

/-- The **universal graded derivation** of degree `k : ℤ` on `SignedSym G` extending a degree-`k`
homogeneous `R`-linear map `δ : V →ₗ[R] SignedSym G`, defined as the `(1, 0)` entry of the
`2 × 2` lower-triangular matrix algebra lift twisting `(1, 1)` by
`InternalGrading.koszulTwistAlgEquiv (signedSymPiece G) k`. -/
noncomputable def liftGradedDerivation (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) :
    SignedSym G →ₗ[R] SignedSym G :=
  Matrix.entryLinearMap R (SignedSym G) (1 : Fin 2) (0 : Fin 2) ∘ₗ
    (gradedTriangularLift k δ hδ).toLinearMap

private theorem liftGradedDerivation_apply_entry (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) (a : SignedSym G) :
    liftGradedDerivation k δ hδ a = gradedTriangularLift k δ hδ a 1 0 :=
  rfl

/-- `liftGradedDerivation` extends the prescribed map `δ` on generators. -/
@[simp, grind =]
theorem liftGradedDerivation_generator (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) (x : V) :
    liftGradedDerivation k δ hδ (generator G x) = δ x := by
  simp [liftGradedDerivation_apply_entry, gradedTriangularLift, gradedTriangular]

/-- Global Koszul-twisted Leibniz rule for `liftGradedDerivation` on arbitrary elements. -/
theorem liftGradedDerivation_mul_koszulTwist (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) (a b : SignedSym G) :
    liftGradedDerivation k δ hδ (a * b) =
      liftGradedDerivation k δ hδ a * b +
        (InternalGrading.ofDecomposition (signedSymPiece G)).koszulTwist k a *
          liftGradedDerivation k δ hδ b := by
  rw [liftGradedDerivation_apply_entry, liftGradedDerivation_apply_entry,
    liftGradedDerivation_apply_entry, ← InternalGrading.koszulTwistAlgEquiv_apply]
  simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two,
    (gradedTriangularLift_entries k δ hδ a).2.2,
    (gradedTriangularLift_entries k δ hδ b).1]

/-- **Degree-`k` Koszul Leibniz rule**: for `a ∈ signedSymPiece G p` and `b : SignedSym G`,
`liftGradedDerivation k δ hδ (a * b) = D a * b + (-1)^(k * p) • (a * D b)`. -/
theorem liftGradedDerivation_mul (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k)
    {p : ℤ} {a : SignedSym G} (ha : a ∈ signedSymPiece G p) (b : SignedSym G) :
    liftGradedDerivation k δ hδ (a * b) =
      liftGradedDerivation k δ hδ a * b +
        (k * p).negOnePow • (a * liftGradedDerivation k δ hδ b) := by
  rw [liftGradedDerivation_mul_koszulTwist,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem (signedSymPiece G) ha k,
    smul_mul_assoc, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- `liftGradedDerivation k δ hδ` shifts total input degrees by `k`. -/
theorem isHomogeneous_liftGradedDerivation (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) :
    LinearMap.IsHomogeneous (liftGradedDerivation k δ hδ)
      (signedSymPiece G) (signedSymPiece G) k := by
  refine LinearMap.isHomogeneous_def.mpr fun p a ha ↦ ?_
  refine (homogeneous_induction G
    (P := fun p a ↦ a ∈ signedSymPiece G p ∧
      liftGradedDerivation k δ hδ a ∈ signedSymPiece G (p + k))
    ⟨SetLike.GradedOne.one_mem, by simp [liftGradedDerivation_apply_entry]⟩
    (fun p x hx ↦ ⟨generator_mem_signedSymPiece G hx, by simpa using hδ.map_mem hx⟩)
    (fun p q a b ha hb ↦ ⟨SetLike.mul_mem_graded ha.1 hb.1, by
      rw [liftGradedDerivation_mul k δ hδ ha.1]
      refine add_mem ?_ (Submodule.smul_of_tower_mem _ _ ?_)
      · simpa [add_right_comm] using SetLike.mul_mem_graded ha.2 hb.1
      · simpa [add_assoc] using SetLike.mul_mem_graded ha.1 hb.2⟩)
    (fun _ ↦ ⟨zero_mem _, by simp⟩)
    (fun _ _ _ ha hb ↦ ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩)
    (fun _ r _ ha ↦ ⟨Submodule.smul_mem _ r ha.1, by
      rw [map_smul]; exact Submodule.smul_mem _ r ha.2⟩) ha).2

/-- `liftGradedDerivation k δ hδ` is a graded derivation of degree `k` on `signedSymPiece G`. -/
theorem isGradedDerivation_liftGradedDerivation (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) :
    IsGradedDerivation (signedSymPiece G) k (liftGradedDerivation k δ hδ) where
  map_mem {_ _} ha := (isHomogeneous_liftGradedDerivation k δ hδ).map_mem ha
  leibniz {_ _} ha b := liftGradedDerivation_mul k δ hδ ha b

/-- `liftGradedDerivation k δ hδ` annihilates `1`. -/
@[simp, grind =]
theorem liftGradedDerivation_one (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) :
    liftGradedDerivation k δ hδ 1 = 0 :=
  (isGradedDerivation_liftGradedDerivation k δ hδ).map_one

/-- `liftGradedDerivation k δ hδ` annihilates scalars `algebraMap R (SignedSym G) r`. -/
@[simp, grind =]
theorem liftGradedDerivation_algebraMap (k : ℤ) (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) (r : R) :
    liftGradedDerivation k δ hδ (algebraMap R _ r) = 0 :=
  (isGradedDerivation_liftGradedDerivation k δ hδ).map_algebraMap r

/-- **Uniqueness of arbitrary-degree graded derivations**: any `R`-linear endomorphism `D'` of
`SignedSym G` satisfying the degree-`k` Koszul Leibniz rule and agreeing with `δ` on generators
equals `liftGradedDerivation k δ hδ`. -/
theorem eq_liftGradedDerivation {k : ℤ} {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k)
    {D' : SignedSym G →ₗ[R] SignedSym G}
    (hleibniz : ∀ ⦃p : ℤ⦄ ⦃a : SignedSym G⦄, a ∈ signedSymPiece G p →
      ∀ b : SignedSym G, D' (a * b) = D' a * b + (k * p).negOnePow • (a * D' b))
    (hgen : ∀ x, D' (generator G x) = δ x) :
    D' = liftGradedDerivation k δ hδ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_signed_leibniz (fun p ↦ (k * p).negOnePow)
    (fun {p a} ha b ↦ ?_) (fun x ↦ by simp [hgen])
  simp only [LinearMap.sub_apply, hleibniz ha, liftGradedDerivation_mul k δ hδ ha,
    sub_mul, mul_sub, Units.smul_def, zsmul_sub]
  abel

/-- **Universal existence and uniqueness** of degree-`k` graded derivation extensions on
`SignedSym G`. -/
theorem existsUnique_gradedDerivation_extension {k : ℤ} {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) k) :
    ∃! D : SignedSym G →ₗ[R] SignedSym G,
      IsGradedDerivation (signedSymPiece G) k D ∧ D ∘ₗ generator G = δ :=
  ⟨liftGradedDerivation k δ hδ,
    ⟨isGradedDerivation_liftGradedDerivation k δ hδ,
      LinearMap.ext (liftGradedDerivation_generator k δ hδ)⟩,
    fun _ hD ↦ eq_liftGradedDerivation hδ hD.1.leibniz
      fun x ↦ LinearMap.congr_fun hD.2 x⟩

/-- At degree `k = 1`, `liftGradedDerivation` agrees with `TauCeti.SignedSym.liftDerivation`. -/
@[simp]
theorem liftGradedDerivation_one_eq_liftDerivation (δ : V →ₗ[R] SignedSym G)
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1) :
    liftGradedDerivation 1 δ hδ = liftDerivation δ hδ (uzpow_one (-1)) := by
  symm
  refine eq_liftGradedDerivation hδ (fun {_ _} ha b ↦ ?_)
    (liftDerivation_generator hδ (uzpow_one (-1)))
  simpa only [one_mul, Int.negOnePow_def] using liftDerivation_mul hδ (uzpow_one (-1)) ha b

/-- Restriction along `generator G` defines an `R`-linear isomorphism between the `R`-submodule
`gradedDerivationSubmodule (signedSymPiece G) k` of degree-`k` graded derivations of `SignedSym G`
and the `R`-submodule `LinearMap.homogeneousSubmodule G.piece (signedSymPiece G) k` of degree-`k`
homogeneous `R`-linear maps `V →ₗ[R] SignedSym G`. -/
@[expose] noncomputable def gradedDerivationEquivHomogeneous (G : InternalGrading R V ℤ) (k : ℤ) :
    gradedDerivationSubmodule (signedSymPiece G) k ≃ₗ[R]
      LinearMap.homogeneousSubmodule (R := R) (S := R) G.piece (signedSymPiece G) k where
  toFun D := ⟨D.1 ∘ₗ generator G, LinearMap.mem_homogeneousSubmodule.mpr <| by
    simpa only [zero_add] using D.2.isHomogeneous.comp (isHomogeneous_signedSymGenerator G)⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  invFun δ := ⟨liftGradedDerivation k δ.1 (LinearMap.mem_homogeneousSubmodule.mp δ.2),
    isGradedDerivation_liftGradedDerivation k δ.1 (LinearMap.mem_homogeneousSubmodule.mp δ.2)⟩
  left_inv D := Subtype.ext <|
    (eq_liftGradedDerivation
      (by simpa only [zero_add] using D.2.isHomogeneous.comp (isHomogeneous_signedSymGenerator G))
      D.2.leibniz fun _ ↦ rfl).symm
  right_inv δ := Subtype.ext <| LinearMap.ext <|
    liftGradedDerivation_generator k δ.1 (LinearMap.mem_homogeneousSubmodule.mp δ.2)

/-- Explicit formula for `gradedDerivationEquivHomogeneous` on underlying linear maps. -/
@[simp, grind =]
theorem gradedDerivationEquivHomogeneous_apply (G : InternalGrading R V ℤ) (k : ℤ)
    (D : gradedDerivationSubmodule (signedSymPiece G) k) :
    (gradedDerivationEquivHomogeneous G k D : V →ₗ[R] SignedSym G) = D.1 ∘ₗ generator G :=
  rfl

/-- Explicit formula for `(gradedDerivationEquivHomogeneous G k).symm` on underlying linear
maps. -/
@[simp, grind =]
theorem gradedDerivationEquivHomogeneous_symm_apply (G : InternalGrading R V ℤ) (k : ℤ)
    (δ : LinearMap.homogeneousSubmodule (R := R) (S := R) G.piece (signedSymPiece G) k) :
    ((gradedDerivationEquivHomogeneous G k).symm δ : SignedSym G →ₗ[R] SignedSym G) =
      liftGradedDerivation k δ.1 (LinearMap.mem_homogeneousSubmodule.mp δ.2) :=
  rfl

/-- **Graded commutator as a lifted derivation**: for graded derivations `D₁` (degree `k₁`) and
`D₂` (degree `k₂`), `gradedEndBracket k₁ k₂ D₁ D₂` equals the lifted derivation of
`gradedEndBracket k₁ k₂ D₁ D₂ ∘ₗ generator G` in degree `k₁ + k₂`. -/
theorem gradedEndBracket_eq_liftGradedDerivation {k₁ k₂ : ℤ}
    {D₁ D₂ : SignedSym G →ₗ[R] SignedSym G}
    (hD₁ : IsGradedDerivation (signedSymPiece G) k₁ D₁)
    (hD₂ : IsGradedDerivation (signedSymPiece G) k₂ D₂) :
    gradedEndBracket k₁ k₂ D₁ D₂ =
      liftGradedDerivation (k₁ + k₂) (gradedEndBracket k₁ k₂ D₁ D₂ ∘ₗ generator G)
        (by simpa only [zero_add] using
          (hD₁.gradedEndBracket hD₂).isHomogeneous.comp (isHomogeneous_signedSymGenerator G)) :=
  eq_liftGradedDerivation _ (hD₁.gradedEndBracket hD₂).leibniz fun _ ↦ rfl

/-- **Graded commutator vanishing on generators**: two graded derivations `D₁` (degree `k₁`) and
`D₂` (degree `k₂`) on `SignedSym G` supercommute if and only if they supercommute on every
generator `generator G x`. -/
theorem gradedEndBracket_eq_zero_iff_generator {k₁ k₂ : ℤ}
    {D₁ D₂ : SignedSym G →ₗ[R] SignedSym G}
    (hD₁ : IsGradedDerivation (signedSymPiece G) k₁ D₁)
    (hD₂ : IsGradedDerivation (signedSymPiece G) k₂ D₂) :
    gradedEndBracket k₁ k₂ D₁ D₂ = 0 ↔
      ∀ x : V,
        D₁ (D₂ (generator G x)) = (k₁ * k₂).negOnePow • D₂ (D₁ (generator G x)) := by
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h (generator G x)
    rwa [gradedEndBracket_apply, LinearMap.zero_apply, sub_eq_zero] at hx
  · intro h
    refine eq_zero_of_signed_leibniz (fun p ↦ ((k₁ + k₂) * p).negOnePow)
      (hD₁.gradedEndBracket hD₂).leibniz fun x ↦ ?_
    rw [gradedEndBracket_apply, h x, sub_self]

end ArbitraryDegreeLift

/-! ### 3. Endomorphism derivations, word-length Euler operator, and input-degree weight operator -/

section EndomorphismAndEuler

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The **endomorphism derivation** `D_G(f)` on `SignedSym G` extending a degree-`0` homogeneous
`R`-linear endomorphism `f : V →ₗ[R] V` via `generator G ∘ₗ f`. -/
@[expose] noncomputable def derivationOfEnd (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) :
    SignedSym G →ₗ[R] SignedSym G :=
  liftGradedDerivation 0 ((generator G).comp f)
    (by simpa only [add_zero] using (isHomogeneous_signedSymGenerator G).comp hf)

/-- Definitional formula for `TauCeti.SignedSym.derivationOfEnd`. -/
theorem derivationOfEnd_def (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) :
    derivationOfEnd G f hf =
      liftGradedDerivation 0 ((generator G).comp f)
        (by simpa only [add_zero] using (isHomogeneous_signedSymGenerator G).comp hf) :=
  rfl

/-- `derivationOfEnd G f hf` sends `generator G x` to `generator G (f x)`. -/
@[simp, grind =]
theorem derivationOfEnd_generator (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) (x : V) :
    derivationOfEnd G f hf (generator G x) = generator G (f x) := by
  simp [derivationOfEnd_def]

/-- `derivationOfEnd G f hf` is a graded derivation of degree `0` on `signedSymPiece G`. -/
theorem isGradedDerivation_derivationOfEnd (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) :
    IsGradedDerivation (signedSymPiece G) 0 (derivationOfEnd G f hf) :=
  isGradedDerivation_liftGradedDerivation 0 _ _

/-- `derivationOfEnd G f hf` satisfies the unsigned Leibniz rule on `SignedSym G`. -/
theorem derivationOfEnd_mul (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) (a b : SignedSym G) :
    derivationOfEnd G f hf (a * b) =
      derivationOfEnd G f hf a * b + a * derivationOfEnd G f hf b := by
  rw [derivationOfEnd_def, liftGradedDerivation_mul_koszulTwist,
    InternalGrading.koszulTwist_zero, LinearMap.id_apply]

/-- `derivationOfEnd G f hf` annihilates `1`. -/
@[simp, grind =]
theorem derivationOfEnd_one (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) : derivationOfEnd G f hf 1 = 0 :=
  liftGradedDerivation_one 0 _ _

/-- `derivationOfEnd G f hf` annihilates scalars `algebraMap R (SignedSym G) r`. -/
@[simp, grind =]
theorem derivationOfEnd_algebraMap (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) (r : R) :
    derivationOfEnd G f hf (algebraMap R _ r) = 0 := liftGradedDerivation_algebraMap 0 _ _ r

/-- `derivationOfEnd G f hf` preserves every word-length piece `lengthPiece G n`. -/
theorem derivationOfEnd_mem_lengthPiece (G : InternalGrading R V ℤ) (f : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) {n : ℕ} {a : SignedSym G}
    (ha : a ∈ lengthPiece G n) :
    derivationOfEnd G f hf a ∈ lengthPiece G n := by
  refine (length_induction G
    (P := fun n a ↦ a ∈ lengthPiece G n ∧ derivationOfEnd G f hf a ∈ lengthPiece G n)
    (fun r ↦ ⟨by rw [lengthPiece_zero, Submodule.mem_one]; exact ⟨r, rfl⟩, by simp⟩)
    (fun _ _ _ ha hb ↦ ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩)
    (fun n x a ha ↦ ⟨by
      simpa only [add_comm 1 n] using SetLike.mul_mem_graded (generator_mem_lengthPiece G x) ha.1,
      by
        rw [derivationOfEnd_mul, derivationOfEnd_generator]
        refine add_mem ?_ ?_
        · simpa only [add_comm 1 n] using
            SetLike.mul_mem_graded (generator_mem_lengthPiece G (f x)) ha.1
        · simpa only [add_comm 1 n] using
            SetLike.mul_mem_graded (generator_mem_lengthPiece G x) ha.2⟩) ha).2

/-- **Lie bracket preservation**: `f ↦ derivationOfEnd G f` preserves commutator brackets of
degree-`0` homogeneous endomorphisms of `V`. -/
theorem gradedEndBracket_derivationOfEnd (G : InternalGrading R V ℤ)
    (f g : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0)
    (hg : LinearMap.IsHomogeneous g G.piece G.piece 0) :
    gradedEndBracket 0 0 (derivationOfEnd G f hf) (derivationOfEnd G g hg) =
      derivationOfEnd G (f ∘ₗ g - g ∘ₗ f)
        (by simpa only [add_zero] using (hf.comp hg).sub (hg.comp hf)) := by
  refine eq_liftGradedDerivation _
    ((isGradedDerivation_derivationOfEnd G f hf).gradedEndBracket
      (isGradedDerivation_derivationOfEnd G g hg)).leibniz
    fun x ↦ ?_
  simp only [gradedEndBracket_apply, zero_mul, Int.negOnePow_zero, one_smul,
    derivationOfEnd_generator, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]

/-- Explicit commutator formula `D_G(f) ∘ D_G(g) - D_G(g) ∘ D_G(f) = D_G(f ∘ g - g ∘ f)`. -/
theorem derivationOfEnd_comp_sub_comm (G : InternalGrading R V ℤ)
    (f g : V →ₗ[R] V)
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0)
    (hg : LinearMap.IsHomogeneous g G.piece G.piece 0) :
    derivationOfEnd G f hf ∘ₗ derivationOfEnd G g hg -
        derivationOfEnd G g hg ∘ₗ derivationOfEnd G f hf =
      derivationOfEnd G (f ∘ₗ g - g ∘ₗ f)
        (by simpa only [add_zero] using (hf.comp hg).sub (hg.comp hf)) := by
  rw [← gradedEndBracket_derivationOfEnd G f g hf hg]
  ext a
  simp [gradedEndBracket_apply]

/-- The **word-length Euler derivation** `E_G := D_G(id_V)` on `SignedSym G`. -/
@[expose] noncomputable def wordEulerDerivation (G : InternalGrading R V ℤ) :
    SignedSym G →ₗ[R] SignedSym G :=
  derivationOfEnd G LinearMap.id (LinearMap.isHomogeneous_id G.piece)

/-- Definitional formula for `TauCeti.SignedSym.wordEulerDerivation`. -/
theorem wordEulerDerivation_def (G : InternalGrading R V ℤ) :
    wordEulerDerivation G =
      derivationOfEnd G LinearMap.id (LinearMap.isHomogeneous_id G.piece) :=
  rfl

/-- `wordEulerDerivation G` fixes every generator `generator G x`. -/
@[simp, grind =]
theorem wordEulerDerivation_generator (G : InternalGrading R V ℤ) (x : V) :
    wordEulerDerivation G (generator G x) = generator G x := by
  simp [wordEulerDerivation_def]

/-- `wordEulerDerivation G` satisfies the unsigned Leibniz rule on `SignedSym G`. -/
theorem wordEulerDerivation_mul (G : InternalGrading R V ℤ) (a b : SignedSym G) :
    wordEulerDerivation G (a * b) =
      wordEulerDerivation G a * b + a * wordEulerDerivation G b :=
  derivationOfEnd_mul G LinearMap.id (LinearMap.isHomogeneous_id G.piece) a b

/-- `wordEulerDerivation G` annihilates `1`. -/
@[simp, grind =]
theorem wordEulerDerivation_one (G : InternalGrading R V ℤ) : wordEulerDerivation G 1 = 0 :=
  derivationOfEnd_one G LinearMap.id (LinearMap.isHomogeneous_id G.piece)

/-- `wordEulerDerivation G` annihilates scalars `algebraMap R (SignedSym G) r`. -/
@[simp, grind =]
theorem wordEulerDerivation_algebraMap (G : InternalGrading R V ℤ) (r : R) :
    wordEulerDerivation G (algebraMap R _ r) = 0 :=
  derivationOfEnd_algebraMap G LinearMap.id (LinearMap.isHomogeneous_id G.piece) r

/-- **Word-length Euler eigenvalue**: on `lengthPiece G n`, `wordEulerDerivation G` acts as scalar
multiplication by `n`. -/
theorem wordEulerDerivation_of_mem_lengthPiece (G : InternalGrading R V ℤ) {n : ℕ}
    {a : SignedSym G} (ha : a ∈ lengthPiece G n) :
    wordEulerDerivation G a = n • a := by
  refine length_induction G (P := fun n a ↦ wordEulerDerivation G a = n • a)
    (fun _ ↦ by simp)
    (fun _ _ _ ha hb ↦ by rw [map_add, ha, hb, nsmul_add])
    (fun _ _ _ ha ↦ ?_) ha
  rw [wordEulerDerivation_mul, wordEulerDerivation_generator, ha, mul_smul_comm, succ_nsmul']

/-- The **input-degree weight derivation** `W_G := D_G(G.degreeWeightEnd)` on `SignedSym G`. -/
@[expose] noncomputable def inputWeightDerivation (G : InternalGrading R V ℤ) :
    SignedSym G →ₗ[R] SignedSym G :=
  derivationOfEnd G G.degreeWeightEnd G.isHomogeneous_degreeWeightEnd

/-- Definitional formula for `TauCeti.SignedSym.inputWeightDerivation`. -/
theorem inputWeightDerivation_def (G : InternalGrading R V ℤ) :
    inputWeightDerivation G =
      derivationOfEnd G G.degreeWeightEnd G.isHomogeneous_degreeWeightEnd :=
  rfl

/-- `inputWeightDerivation G` sends `generator G x` to `generator G (G.degreeWeightEnd x)`. -/
@[simp, grind =]
theorem inputWeightDerivation_generator (G : InternalGrading R V ℤ) (x : V) :
    inputWeightDerivation G (generator G x) = generator G (G.degreeWeightEnd x) := by
  rw [inputWeightDerivation_def, derivationOfEnd_generator]

/-- On a homogeneous generator `x ∈ G.piece p`, `inputWeightDerivation G` scales `generator G x`
by `p`. -/
theorem inputWeightDerivation_generator_of_mem (G : InternalGrading R V ℤ) {p : ℤ} {x : V}
    (hx : x ∈ G.piece p) :
    inputWeightDerivation G (generator G x) = p • generator G x := by
  rw [inputWeightDerivation_generator, G.degreeWeightEnd_apply_of_mem hx, map_zsmul]

/-- `inputWeightDerivation G` satisfies the unsigned Leibniz rule on `SignedSym G`. -/
theorem inputWeightDerivation_mul (G : InternalGrading R V ℤ) (a b : SignedSym G) :
    inputWeightDerivation G (a * b) =
      inputWeightDerivation G a * b + a * inputWeightDerivation G b :=
  derivationOfEnd_mul G G.degreeWeightEnd G.isHomogeneous_degreeWeightEnd a b

/-- `inputWeightDerivation G` annihilates `1`. -/
@[simp, grind =]
theorem inputWeightDerivation_one (G : InternalGrading R V ℤ) : inputWeightDerivation G 1 = 0 :=
  derivationOfEnd_one G G.degreeWeightEnd G.isHomogeneous_degreeWeightEnd

/-- `inputWeightDerivation G` annihilates scalars `algebraMap R (SignedSym G) r`. -/
@[simp, grind =]
theorem inputWeightDerivation_algebraMap (G : InternalGrading R V ℤ) (r : R) :
    inputWeightDerivation G (algebraMap R _ r) = 0 :=
  derivationOfEnd_algebraMap G G.degreeWeightEnd G.isHomogeneous_degreeWeightEnd r

/-- **Input-degree weight eigenvalue**: on `signedSymPiece G p`, `inputWeightDerivation G` acts as
scalar multiplication by `p`. -/
theorem inputWeightDerivation_of_mem_signedSymPiece (G : InternalGrading R V ℤ) {p : ℤ}
    {a : SignedSym G} (ha : a ∈ signedSymPiece G p) :
    inputWeightDerivation G a = p • a := by
  refine homogeneous_induction G (P := fun p a ↦ inputWeightDerivation G a = p • a)
    (by simp)
    (fun _ _ hx ↦ inputWeightDerivation_generator_of_mem G hx)
    (fun _ _ _ _ ha hb ↦ ?_)
    (fun _ ↦ by simp)
    (fun _ _ _ ha hb ↦ by rw [map_add, ha, hb, zsmul_add])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_comm]) ha
  rw [inputWeightDerivation_mul, ha, hb, smul_mul_assoc, mul_smul_comm, add_zsmul]

/-- `wordEulerDerivation G` and `inputWeightDerivation G` commute as linear endomorphisms of
`SignedSym G`. -/
theorem wordEulerDerivation_comp_inputWeightDerivation_comm (G : InternalGrading R V ℤ) :
    wordEulerDerivation G ∘ₗ inputWeightDerivation G =
      inputWeightDerivation G ∘ₗ wordEulerDerivation G := by
  rw [← sub_eq_zero, wordEulerDerivation_def, inputWeightDerivation_def,
    derivationOfEnd_comp_sub_comm]
  exact (eq_liftGradedDerivation _ (isGradedDerivation_zero (signedSymPiece G) 0).leibniz
    fun _ ↦ by simp).symm

/-- Vanishing of the degree-`(0, 0)` graded commutator `[E_G, W_G]_{0, 0} = 0`. -/
@[simp]
theorem gradedEndBracket_wordEulerDerivation_inputWeightDerivation (G : InternalGrading R V ℤ) :
    gradedEndBracket 0 0 (wordEulerDerivation G) (inputWeightDerivation G) = 0 :=
  LinearMap.ext fun a ↦ by
    have h := LinearMap.congr_fun (wordEulerDerivation_comp_inputWeightDerivation_comm G) a
    simpa [gradedEndBracket_apply] using sub_eq_zero.mpr h

end EndomorphismAndEuler

/-! ### 4. Dual interior contractions and Clifford--Weyl supercommutators -/

section DualContraction

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a homogeneous functional `φ ∈ G.dualPiece (-d)`, the scalar assignment
`(Algebra.linearMap R (SignedSym G)).comp φ.1 : V →ₗ[R] SignedSym G` is homogeneous of input
degree `-d`. -/
theorem isHomogeneous_algebraLinearMap_comp_dualPiece (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) :
    LinearMap.IsHomogeneous ((Algebra.linearMap R (SignedSym G)).comp φ.1)
      G.piece (signedSymPiece G) (-d) := by
  refine LinearMap.isHomogeneous_def.mpr fun q x hx ↦ ?_
  by_cases hqd : q = d
  · subst hqd
    rw [add_neg_cancel]
    change algebraMap R (SignedSym G) (φ.1 x) ∈ signedSymPiece G 0
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
  · have hφ0 : φ.1 x = 0 :=
      G.dualPiece_apply_eq_zero_of_mem_piece_of_add_ne_zero φ.2 hx (by omega)
    change algebraMap R (SignedSym G) (φ.1 x) ∈ signedSymPiece G (q + -d)
    rw [hφ0, map_zero]
    exact zero_mem _

/-- **Graded interior contraction**
`i_{G, d} : G.dualPiece (-d) →ₗ[R] SignedSym G →ₗ[R] SignedSym G` extending
`x ↦ algebraMap R (SignedSym G) (φ.1 x)` as a graded derivation of degree `-d`. -/
@[expose] noncomputable def contractDual (G : InternalGrading R V ℤ) (d : ℤ) :
    G.dualPiece (-d) →ₗ[R] SignedSym G →ₗ[R] SignedSym G where
  toFun φ := liftGradedDerivation (-d) ((Algebra.linearMap R (SignedSym G)).comp φ.1)
    (isHomogeneous_algebraLinearMap_comp_dualPiece G d φ)
  map_add' φ₁ φ₂ := by
    symm
    refine eq_liftGradedDerivation
      (isHomogeneous_algebraLinearMap_comp_dualPiece G d (φ₁ + φ₂))
      ((isGradedDerivation_liftGradedDerivation (-d) _ _).add
        (isGradedDerivation_liftGradedDerivation (-d) _ _)).leibniz
      fun _ ↦ by simp
  map_smul' r φ := by
    symm
    refine eq_liftGradedDerivation
      (isHomogeneous_algebraLinearMap_comp_dualPiece G d (r • φ))
      ((isGradedDerivation_liftGradedDerivation (-d) _ _).smul r).leibniz
      fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one, mul_smul]

/-- Definitional formula for `TauCeti.SignedSym.contractDual`. -/
theorem contractDual_def (G : InternalGrading R V ℤ) (d : ℤ) (φ : G.dualPiece (-d)) :
    contractDual G d φ =
      liftGradedDerivation (-d) ((Algebra.linearMap R (SignedSym G)).comp φ.1)
        (isHomogeneous_algebraLinearMap_comp_dualPiece G d φ) :=
  rfl

/-- Evaluation of `contractDual G d φ` on a generator `generator G x`. -/
@[simp, grind =]
theorem contractDual_generator (G : InternalGrading R V ℤ) (d : ℤ) (φ : G.dualPiece (-d))
    (x : V) :
    contractDual G d φ (generator G x) = algebraMap R (SignedSym G) (φ.1 x) := by
  rw [contractDual_def, liftGradedDerivation_generator]
  rfl

/-- `contractDual G d φ` is a graded derivation of degree `-d` on `signedSymPiece G`. -/
theorem isGradedDerivation_contractDual (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) :
    IsGradedDerivation (signedSymPiece G) (-d) (contractDual G d φ) :=
  isGradedDerivation_liftGradedDerivation (-d) ((Algebra.linearMap R (SignedSym G)).comp φ.1)
    (isHomogeneous_algebraLinearMap_comp_dualPiece G d φ)

/-- `contractDual G d φ` lowers total input degree by `d`. -/
theorem isHomogeneous_contractDual (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) :
    LinearMap.IsHomogeneous (contractDual G d φ) (signedSymPiece G) (signedSymPiece G) (-d) :=
  (isGradedDerivation_contractDual G d φ).isHomogeneous

/-- `contractDual G d φ` annihilates `1`. -/
@[simp, grind =]
theorem contractDual_one (G : InternalGrading R V ℤ) (d : ℤ) (φ : G.dualPiece (-d)) :
    contractDual G d φ 1 = 0 := (isGradedDerivation_contractDual G d φ).map_one

/-- `contractDual G d φ` annihilates scalars `algebraMap R (SignedSym G) r`. -/
@[simp, grind =]
theorem contractDual_algebraMap (G : InternalGrading R V ℤ) (d : ℤ) (φ : G.dualPiece (-d))
    (r : R) : contractDual G d φ (algebraMap R (SignedSym G) r) = 0 :=
  (isGradedDerivation_contractDual G d φ).map_algebraMap r

/-- `contractDual G d φ` vanishes on the length-zero word piece `lengthPiece G 0`. -/
theorem contractDual_eq_zero_of_mem_lengthPiece_zero (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) {a : SignedSym G} (ha : a ∈ lengthPiece G 0) :
    contractDual G d φ a = 0 := by
  rw [lengthPiece_zero, Submodule.mem_one] at ha
  obtain ⟨r, rfl⟩ := ha
  exact contractDual_algebraMap G d φ r

/-- **Word-length lowering**: `contractDual G d φ` maps `lengthPiece G (n + 1)` into
`lengthPiece G n` for every `n : ℕ`. -/
theorem contractDual_mem_lengthPiece (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) :
    ∀ {n : ℕ} {a : SignedSym G}, a ∈ lengthPiece G (n + 1) →
      contractDual G d φ a ∈ lengthPiece G n := by
  have haux : ∀ (m : ℕ) (a : SignedSym G), a ∈ lengthPiece G m →
      (m = 0 → contractDual G d φ a = 0) ∧
        ∀ n : ℕ, m = n + 1 → contractDual G d φ a ∈ lengthPiece G n := fun m a ha ↦
    (length_induction G
      (P := fun m a ↦ a ∈ lengthPiece G m ∧
        (m = 0 → contractDual G d φ a = 0) ∧
        ∀ n : ℕ, m = n + 1 → contractDual G d φ a ∈ lengthPiece G n)
      (fun r ↦ ⟨by rw [lengthPiece_zero, Submodule.mem_one]; exact ⟨r, rfl⟩,
        fun _ ↦ contractDual_algebraMap G d φ r, fun _ hn ↦ by omega⟩)
      (fun _ _ _ ha hb ↦ ⟨add_mem ha.1 hb.1,
        fun hm ↦ by rw [map_add, ha.2.1 hm, hb.2.1 hm, add_zero],
        fun n hm ↦ by rw [map_add]; exact add_mem (ha.2.2 n hm) (hb.2.2 n hm)⟩)
      (fun m x a ha ↦ ⟨by
        simpa only [add_comm 1 m] using
          SetLike.mul_mem_graded (generator_mem_lengthPiece G x) ha.1,
        fun hm ↦ by omega, fun n hm ↦ by
          obtain rfl : m = n := Nat.succ.inj hm
          rw [contractDual_def, liftGradedDerivation_mul_koszulTwist, ← contractDual_def,
            contractDual_generator, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          refine add_mem (Submodule.smul_mem _ _ ha.1) ?_
          have htwist_gen :
              (InternalGrading.ofDecomposition (signedSymPiece G)).koszulTwist (-d)
                (generator G x) ∈ lengthPiece G 1 := by
            induction x using DirectSum.Decomposition.inductionOn G.piece with
            | zero => simp
            | homogeneous xp =>
              rw [InternalGrading.koszulTwist_ofDecomposition_apply_of_mem (signedSymPiece G)
                (generator_mem_signedSymPiece G xp.2) (-d), Int.cast_smul_eq_zsmul]
              exact zsmul_mem (generator_mem_lengthPiece G xp.1) _
            | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
          rcases m with _ | k
          · rw [ha.2.1 rfl, mul_zero]; exact zero_mem _
          · simpa only [add_comm 1 k] using
              SetLike.mul_mem_graded htwist_gen (ha.2.2 k rfl)⟩) ha).2
  exact fun {n a} ha ↦ (haux (n + 1) a ha).2 n rfl

/-- **Supercommutativity of dual contractions**: for any `d₁, d₂ : ℤ` and homogeneous
functionals `φ₁ ∈ G.dualPiece (-d₁)`, `φ₂ ∈ G.dualPiece (-d₂)`, the graded commutator
`gradedEndBracket (-d₁) (-d₂) (contractDual G d₁ φ₁) (contractDual G d₂ φ₂) = 0`. -/
@[simp]
theorem gradedEndBracket_contractDual (G : InternalGrading R V ℤ) (d₁ d₂ : ℤ)
    (φ₁ : G.dualPiece (-d₁)) (φ₂ : G.dualPiece (-d₂)) :
    gradedEndBracket (-d₁) (-d₂)
      (contractDual G d₁ φ₁) (contractDual G d₂ φ₂) = 0 := by
  rw [gradedEndBracket_eq_zero_iff_generator
    (isGradedDerivation_contractDual G d₁ φ₁)
    (isGradedDerivation_contractDual G d₂ φ₂)]
  intro x
  rw [contractDual_generator, contractDual_algebraMap, contractDual_generator,
    contractDual_algebraMap, Units.smul_def, zsmul_zero]

/-- Pointwise graded commutation law for dual interior contractions:
`i₁ (i₂ a) = (-1)^(d₁ * d₂) • i₂ (i₁ a)` for dual contractions `i₁`, `i₂`. -/
theorem contractDual_comp_contractDual_apply (G : InternalGrading R V ℤ) (d₁ d₂ : ℤ)
    (φ₁ : G.dualPiece (-d₁)) (φ₂ : G.dualPiece (-d₂)) (a : SignedSym G) :
    contractDual G d₁ φ₁ (contractDual G d₂ φ₂ a) =
      (d₁ * d₂).negOnePow • contractDual G d₂ φ₂ (contractDual G d₁ φ₁ a) := by
  have h := LinearMap.congr_fun (gradedEndBracket_contractDual G d₁ d₂ φ₁ φ₂) a
  rwa [gradedEndBracket_apply, neg_mul_neg, LinearMap.zero_apply, sub_eq_zero] at h

/-- **Unconditional `2`-torsion of odd dual contractions**: when `d` is odd,
`2 • (contractDual G d φ ∘ₗ contractDual G d φ) = 0` over every commutative ring `R`. -/
theorem two_nsmul_contractDual_comp_self_of_odd (G : InternalGrading R V ℤ) {d : ℤ} (hd : Odd d)
    (φ : G.dualPiece (-d)) :
    2 • (contractDual G d φ ∘ₗ contractDual G d φ) = 0 := by
  rw [← gradedEndBracket_self_of_odd hd.neg (contractDual G d φ)]
  exact gradedEndBracket_contractDual G d d φ φ

/-- **Square-zero law for odd dual contractions when `2` is invertible**: under
`[Invertible (2 : R)]` and `Odd d`, `contractDual G d φ ∘ₗ contractDual G d φ = 0`. -/
theorem contractDual_comp_self_eq_zero_of_odd (G : InternalGrading R V ℤ)
    [Invertible (2 : R)] {d : ℤ} (hd : Odd d) (φ : G.dualPiece (-d)) :
    contractDual G d φ ∘ₗ contractDual G d φ = 0 := by
  ext a
  refine eq_zero_of_eq_neg_of_invertible_two (R := R) ?_
  have h2 : contractDual G d φ ∘ₗ contractDual G d φ +
      contractDual G d φ ∘ₗ contractDual G d φ = 0 := by
    simpa only [two_nsmul] using two_nsmul_contractDual_comp_self_of_odd G hd φ
  have ha := LinearMap.congr_fun h2 a
  rwa [LinearMap.add_apply, LinearMap.zero_apply, add_eq_zero_iff_eq_neg] at ha

/-- **Clifford--Weyl contraction-creation identity** (pointwise form): for any `v ∈ G.piece p`,
`φ ∈ G.dualPiece (-d)`, and `b : SignedSym G`, subtracting `(-1)^(-d * p) • (ι(v) * i(φ)(b))`
from `i(φ)(ι_G(v) * b)` yields `φ.1 v • b`. -/
theorem contractDual_generator_mul_sub (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) {p : ℤ} {v : V} (hv : v ∈ G.piece p) (b : SignedSym G) :
    contractDual G d φ (generator G v * b) -
        (-d * p).negOnePow • (generator G v * contractDual G d φ b) =
      φ.1 v • b := by
  rw [(isGradedDerivation_contractDual G d φ).leibniz (generator_mem_signedSymPiece G hv) b,
    add_sub_cancel_right, contractDual_generator, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- **Clifford--Weyl graded commutator** (endomorphism form): for `v ∈ G.piece p` and
`φ ∈ G.dualPiece (-d)`, the graded commutator of `contractDual G d φ` (degree `-d`) with
`LinearMap.mulLeft R (generator G v)` (degree `p`) equals `φ.1 v • LinearMap.id`. -/
theorem gradedEndBracket_contractDual_mulLeft_generator (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) {p : ℤ} {v : V} (hv : v ∈ G.piece p) :
    gradedEndBracket (-d) p (contractDual G d φ) (LinearMap.mulLeft R (generator G v)) =
      φ.1 v • LinearMap.id := by
  ext b
  simpa only [gradedEndBracket_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using contractDual_generator_mul_sub G d φ hv b

/-- When `p ≠ d`, the Clifford--Weyl graded commutator between `contractDual G d φ` and left
multiplication by `generator G v` (`v ∈ G.piece p`) vanishes. -/
theorem gradedEndBracket_contractDual_mulLeft_generator_of_ne (G : InternalGrading R V ℤ) (d : ℤ)
    (φ : G.dualPiece (-d)) {p : ℤ} {v : V} (hv : v ∈ G.piece p) (hpd : p ≠ d) :
    gradedEndBracket (-d) p (contractDual G d φ) (LinearMap.mulLeft R (generator G v)) = 0 := by
  rw [gradedEndBracket_contractDual_mulLeft_generator G d φ hv,
    G.dualPiece_apply_eq_zero_of_mem_piece_of_add_ne_zero φ.2 hv (by omega), zero_smul]

end DualContraction

/-! ### 5. Non-vacuity and separation witnesses over nontrivial commutative rings -/

section Witnesses

private theorem finsupp_lapply_mem_dualPiece {R : Type*} [CommRing R] (g : Fin 2 → ℤ)
    (i : Fin 2) :
    (Finsupp.lapply i : Module.Dual R (Fin 2 →₀ R)) ∈
      (InternalGrading.finsupp R g).dualPiece (-(g i)) := by
  rw [InternalGrading.mem_dualPiece_iff]
  intro q x hx hq
  rw [neg_neg] at hq
  by_cases hxi : x i = 0
  · exact hxi
  · exact (hq ((InternalGrading.mem_finsupp_piece_iff.mp hx) i hxi).symm).elim

private theorem generator_finsupp_single_one_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (g : Fin 2 → ℤ) (i : Fin 2) :
    generator (InternalGrading.finsupp R g) (Finsupp.single i 1) ≠ 0 := by
  intro h0
  let G := InternalGrading.finsupp R g
  have hcon := congrArg
    (contractDual G (g i) ⟨Finsupp.lapply i, finsupp_lapply_mem_dualPiece g i⟩) h0
  rw [contractDual_generator, map_zero] at hcon
  have haug := congrArg (augmentation G) hcon
  rw [AlgHom.commutes, map_zero] at haug
  simp only [Finsupp.lapply_apply, Finsupp.single_eq_same] at haug
  exact one_ne_zero haug

/-- Non-vacuity witness for dual interior contractions: over every nontrivial commutative ring `R`
and every integer degree `d : ℤ`, there exist an internal grading `G` on `Fin 2 →₀ R` and a
functional `φ : G.dualPiece (-d)` such that `contractDual G d φ ≠ 0`. -/
theorem exists_nontrivial_contractDual_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (d : ℤ) :
    ∃ (G : InternalGrading R (Fin 2 →₀ R) ℤ) (φ : G.dualPiece (-d)),
      contractDual G d φ ≠ 0 := by
  let g : Fin 2 → ℤ := fun _ ↦ d
  let G : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R g
  refine ⟨G, ⟨Finsupp.lapply 0, finsupp_lapply_mem_dualPiece g 0⟩, fun hzero ↦ ?_⟩
  have happ := LinearMap.congr_fun hzero (generator G (Finsupp.single 0 1))
  rw [contractDual_generator, LinearMap.zero_apply] at happ
  have haug := congrArg (augmentation G) happ
  rw [AlgHom.commutes, map_zero] at haug
  simp only [Finsupp.lapply_apply, Finsupp.single_eq_same] at haug
  exact one_ne_zero haug

/-- Non-vacuity witness: over every nontrivial commutative ring `R`, the free rank-`2` graded
module `Fin 2 →₀ R` in degree `2` has nonzero word-length Euler derivation
`wordEulerDerivation G ≠ 0`. -/
theorem exists_nontrivial_wordEulerDerivation_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ G : InternalGrading R (Fin 2 →₀ R) ℤ, wordEulerDerivation G ≠ 0 := by
  let g : Fin 2 → ℤ := fun _ ↦ 2
  let G : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R g
  refine ⟨G, fun hzero ↦ ?_⟩
  have happ := LinearMap.congr_fun hzero (generator G (Finsupp.single 0 1))
  rw [wordEulerDerivation_generator, LinearMap.zero_apply] at happ
  exact generator_finsupp_single_one_ne_zero g 0 happ

/-- Non-tautology separation witness: over every nontrivial commutative ring `R`, there exists
an internal grading `G` on `Fin 2 →₀ R` with `inputWeightDerivation G ≠ wordEulerDerivation G`
and both `inputWeightDerivation G` and `wordEulerDerivation G` nonzero. -/
theorem exists_nontrivial_inputWeightDerivation_ne_wordEulerDerivation (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ G : InternalGrading R (Fin 2 →₀ R) ℤ,
      inputWeightDerivation G ≠ wordEulerDerivation G ∧
        inputWeightDerivation G ≠ 0 ∧ wordEulerDerivation G ≠ 0 := by
  let g : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  let G : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R g
  refine ⟨G, ?_, ?_, ?_⟩
  · intro heq
    have hx0 : Finsupp.single (0 : Fin 2) (1 : R) ∈ G.piece 0 :=
      InternalGrading.single_mem_finsupp_piece (A := R) (g := g) 0 1
    have happ := LinearMap.congr_fun heq (generator G (Finsupp.single 0 1))
    rw [inputWeightDerivation_generator_of_mem G hx0, zero_zsmul,
      wordEulerDerivation_generator] at happ
    exact generator_finsupp_single_one_ne_zero g 0 happ.symm
  · intro hW0
    have hx1 : Finsupp.single (1 : Fin 2) (1 : R) ∈ G.piece 1 :=
      InternalGrading.single_mem_finsupp_piece (A := R) (g := g) 1 1
    have happ := LinearMap.congr_fun hW0 (generator G (Finsupp.single 1 1))
    rw [inputWeightDerivation_generator_of_mem G hx1, one_zsmul, LinearMap.zero_apply] at happ
    exact generator_finsupp_single_one_ne_zero g 1 happ
  · intro hE0
    have happ := LinearMap.congr_fun hE0 (generator G (Finsupp.single 1 1))
    rw [wordEulerDerivation_generator, LinearMap.zero_apply] at happ
    exact generator_finsupp_single_one_ne_zero g 1 happ

end Witnesses

end TauCeti.SignedSym
