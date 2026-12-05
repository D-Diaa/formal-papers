module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.QuantumGroup.Quasitriangular.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Bicharacter Involution $R$-Matrices and Radford's Parametric Family on $H_4(R)$

We formalize central group-like involution bicharacter universal $R$-matrices
(`Bialgebra.bicharInvolutionElem`, `Bialgebra.UniversalRMatrix.ofGroupLikeInvolutions`), their
non-triangular specialization on the Klein four-group Hopf algebra `R[C₂ × C₂]`
(`Bialgebra.UniversalRMatrix.kleinFourRMatrix`,
`Bialgebra.UniversalRMatrix.not_isTriangular_kleinFourRMatrix`), and Radford's parametric
triangular family `HopfAlgebra.SweedlerFour.radfordRMatrix` on Sweedler's four-dimensional Hopf
algebra `HopfAlgebra.SweedlerFour R`.

## Main declarations

- `Bialgebra.bicharInvolutionElem`, `Bialgebra.UniversalRMatrix.ofGroupLikeInvolutions`,
  `Bialgebra.UniversalRMatrix.isTriangular_ofGroupLikeInvolutions_iff`.
- `Bialgebra.KleinFourGroup`, `Bialgebra.UniversalRMatrix.kleinFourRMatrix`,
  `Bialgebra.UniversalRMatrix.not_isTriangular_kleinFourRMatrix`.
- `HopfAlgebra.SweedlerFour.radfordRZero`, `HopfAlgebra.SweedlerFour.radfordRMatrix`,
  `HopfAlgebra.SweedlerFour.radfordRMatrix_rElem`,
  `HopfAlgebra.SweedlerFour.radfordRMatrix_invElem_factored`,
  `HopfAlgebra.SweedlerFour.radfordRMatrix_invElem`,
  `HopfAlgebra.SweedlerFour.isTriangular_radfordRMatrix`,
  `HopfAlgebra.SweedlerFour.radfordRMatrix_eq_iff`,
  `HopfAlgebra.SweedlerFour.not_bialgebraIsUniversalRMatrix_one`.
-/

@[expose] public section
open scoped TensorProduct
open PaperLib.Algebra.TensorProduct
  (include12 include13 include23 include12_tmul include13_tmul include23_tmul)

namespace Bialgebra
section BicharacterInvolutions
variable {R B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B] [Bialgebra R B]

/-- Involution bicharacter tensor `ℬ(g, h) = ½ (1 ⊗ 1 + 1 ⊗ h + g ⊗ 1 - g ⊗ h)`. -/
def bicharInvolutionElem (g h : B) : B ⊗[R] B :=
  ⅟(2 : R) • (1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] h + g ⊗ₜ[R] 1 - g ⊗ₜ[R] h)

/-- Equational definition of `Bialgebra.bicharInvolutionElem`. -/
theorem bicharInvolutionElem_def (g h : B) : bicharInvolutionElem (R := R) g h =
    ⅟(2 : R) • (1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] h + g ⊗ₜ[R] 1 - g ⊗ₜ[R] h) := rfl

private lemma bicharInvolutionElem_mul_self {g h : B} (hg : g ^ 2 = 1) (hh : h ^ 2 = 1) :
    bicharInvolutionElem (R := R) g h * bicharInvolutionElem (R := R) g h = 1 := by
  have hg' : g * g = 1 := by simpa [sq] using hg
  have hh' : h * h = 1 := by simpa [sq] using hh
  rw [bicharInvolutionElem_def, smul_mul_smul_comm,
    show (1 ⊗ₜ[R] (1 : B) + 1 ⊗ₜ[R] h + g ⊗ₜ[R] 1 - g ⊗ₜ[R] h) *
        (1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] h + g ⊗ₜ[R] 1 - g ⊗ₜ[R] h) = (4 : R) • (1 : B ⊗[R] B) by
      rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul,
        Algebra.TensorProduct.one_def]
      simp only [sub_mul, mul_sub, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, hg', hh']; abel,
    smul_smul, show ⅟(2 : R) * ⅟(2 : R) * 4 = 1 by
      calc ⅟(2 : R) * ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
        _ = 1 := by rw [invOf_mul_self, mul_one], one_smul]

/-- Swapping tensor factors turns `bicharInvolutionElem g h` into `bicharInvolutionElem h g`. -/
@[simp, grind =] theorem comm_bicharInvolutionElem (g h : B) :
    _root_.TensorProduct.comm R B B (bicharInvolutionElem (R := R) g h) =
      bicharInvolutionElem (R := R) h g := by
  rw [bicharInvolutionElem_def, bicharInvolutionElem_def]
  simp only [map_smul, map_sub, map_add, _root_.TensorProduct.comm_tmul]; congr 1; abel

private lemma bicharInvolutionElem_comul_left {g h : B}
    (hg_comul : Coalgebra.comul (R := R) g = g ⊗ₜ[R] g) (hh : h ^ 2 = 1) :
    Algebra.TensorProduct.assoc R R R B B B
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B))
          (bicharInvolutionElem (R := R) g h)) =
      include13 B (bicharInvolutionElem (R := R) g h) *
        include23 B (bicharInvolutionElem (R := R) g h) := by
  have hh' : h * h = 1 := by simpa [sq] using hh
  rw [bicharInvolutionElem_def]; simp only [map_smul, smul_mul_smul_comm]
  conv_lhs => rw [show ⅟(2 : R) = (⅟(2 : R) * ⅟(2 : R)) * 2 by
    calc ⅟(2 : R) = ⅟(2 : R) * (⅟(2 : R) * 2) := by rw [invOf_mul_self, mul_one]
      _ = (⅟(2 : R) * ⅟(2 : R)) * 2 := by ring, mul_smul, two_smul]
  congr 1; simp only [map_sub, map_add, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
    AlgHom.id_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, hg_comul,
    Algebra.TensorProduct.assoc_tmul, include13_tmul,
    include23_tmul, sub_mul, mul_sub, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hh']; abel

private lemma bicharInvolutionElem_comul_right {g h : B}
    (hg : g ^ 2 = 1) (hh_comul : Coalgebra.comul (R := R) h = h ⊗ₜ[R] h) :
    (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B))
        (bicharInvolutionElem (R := R) g h) =
      include13 B (bicharInvolutionElem (R := R) g h) *
        include12 B (bicharInvolutionElem (R := R) g h) := by
  have hg' : g * g = 1 := by simpa [sq] using hg
  rw [bicharInvolutionElem_def]; simp only [map_smul, smul_mul_smul_comm]
  conv_lhs => rw [show ⅟(2 : R) = (⅟(2 : R) * ⅟(2 : R)) * 2 by
    calc ⅟(2 : R) = ⅟(2 : R) * (⅟(2 : R) * 2) := by rw [invOf_mul_self, mul_one]
      _ = (⅟(2 : R) * ⅟(2 : R)) * 2 := by ring, mul_smul, two_smul]
  congr 1; simp only [map_sub, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Bialgebra.comulAlgHom_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, hh_comul,
    include13_tmul, include12_tmul,
    sub_mul, mul_sub, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, hg']; abel

/-- On a cocommutative `R`-bialgebra `B` (`2 ∈ Rˣ`), any pair of central group-like involutions
`g, h ∈ B` defines an involutive bicharacter universal $R$-matrix `ℬ(g, h)`. -/
def UniversalRMatrix.ofGroupLikeInvolutions [Coalgebra.IsCocomm R B] (g h : B)
    (hg_gl : IsGroupLikeElem R g) (hh_gl : IsGroupLikeElem R h) (hg_sq : g ^ 2 = 1)
    (hh_sq : h ^ 2 = 1) (hg_cent : ∀ x : B, Commute g x) (hh_cent : ∀ x : B, Commute h x) :
    UniversalRMatrix R B where
  rUnit := ⟨bicharInvolutionElem g h, bicharInvolutionElem g h,
    by exact bicharInvolutionElem_mul_self hg_sq hh_sq,
    by exact bicharInvolutionElem_mul_self hg_sq hh_sq⟩
  comulOp_mul_eq x := by
    rw [Coalgebra.comm_comul]
    exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun p q ↦ by
      change (p ⊗ₜ[R] q) * bicharInvolutionElem g h = bicharInvolutionElem g h * (p ⊗ₜ[R] q)
      exact (((((Commute.one_right p).tmul (Commute.one_right q)).add_right
        ((Commute.one_right p).tmul (hh_cent q).symm)).add_right
        ((hg_cent p).symm.tmul (Commute.one_right q))).sub_right
        ((hg_cent p).symm.tmul (hh_cent q).symm)).smul_right _ :
      LinearMap.mulRight R (bicharInvolutionElem g h) =
        LinearMap.mulLeft R (bicharInvolutionElem g h)) (Coalgebra.comul x)
  comul_left := by exact bicharInvolutionElem_comul_left hg_gl.comul_eq_tmul_self hh_sq
  comul_right := by exact bicharInvolutionElem_comul_right hg_sq hh_gl.comul_eq_tmul_self

section OfGroupLikeAPI
variable [Coalgebra.IsCocomm R B] (g h : B) (hg_gl : IsGroupLikeElem R g)
  (hh_gl : IsGroupLikeElem R h) (hg_sq : g ^ 2 = 1) (hh_sq : h ^ 2 = 1)
  (hg_cent : ∀ x : B, Commute g x) (hh_cent : ∀ x : B, Commute h x)
/-- The underlying tensor element of `ofGroupLikeInvolutions` is `bicharInvolutionElem g h`. -/
@[simp, grind =] theorem UniversalRMatrix.ofGroupLikeInvolutions_rElem :
    (UniversalRMatrix.ofGroupLikeInvolutions g h hg_gl hh_gl hg_sq hh_sq hg_cent hh_cent).rElem =
      bicharInvolutionElem g h := rfl

/-- The underlying inverse tensor element of `ofGroupLikeInvolutions` is
`bicharInvolutionElem g h`. -/
@[simp, grind =] theorem UniversalRMatrix.ofGroupLikeInvolutions_invElem :
    (UniversalRMatrix.ofGroupLikeInvolutions g h hg_gl hh_gl hg_sq hh_sq hg_cent hh_cent).invElem =
      bicharInvolutionElem g h := rfl

/-- `ℬ(g, h)` is triangular if and only if `ℬ(h, g) = ℬ(g, h)`. -/
theorem UniversalRMatrix.isTriangular_ofGroupLikeInvolutions_iff :
    (UniversalRMatrix.ofGroupLikeInvolutions g h hg_gl hh_gl hg_sq hh_sq hg_cent
      hh_cent).IsTriangular ↔
      bicharInvolutionElem (R := R) h g = bicharInvolutionElem (R := R) g h := by
  rw [UniversalRMatrix.isTriangular_iff_flipUnit_eq_inv, Units.ext_iff,
    UniversalRMatrix.coe_flipUnit, UniversalRMatrix.ofGroupLikeInvolutions_rElem,
    comm_bicharInvolutionElem]; rfl
end OfGroupLikeAPI
end BicharacterInvolutions

section KleinFourSpecialization
/-- Multiplicative Klein four-group `C₂ × C₂ = Multiplicative (ZMod 2 × ZMod 2)`. -/
abbrev KleinFourGroup : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- First generator `g₁ = (1, 0)` of `R[C₂ × C₂]`. -/
noncomputable def kleinFourGenLeft (R : Type*) [Semiring R] : MonoidAlgebra R KleinFourGroup :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1, 0)) 1

/-- Second generator `g₂ = (0, 1)` of `R[C₂ × C₂]`. -/
noncomputable def kleinFourGenRight (R : Type*) [Semiring R] : MonoidAlgebra R KleinFourGroup :=
  MonoidAlgebra.single (Multiplicative.ofAdd (0, 1)) 1

/-- Equational definition of `Bialgebra.kleinFourGenLeft`. -/
theorem kleinFourGenLeft_def (R : Type*) [Semiring R] :
    kleinFourGenLeft R = MonoidAlgebra.single (Multiplicative.ofAdd (1, 0)) 1 := rfl

/-- Equational definition of `Bialgebra.kleinFourGenRight`. -/
theorem kleinFourGenRight_def (R : Type*) [Semiring R] :
    kleinFourGenRight R = MonoidAlgebra.single (Multiplicative.ofAdd (0, 1)) 1 := rfl

/-- The first Klein four-group generator `g₁` is an involution: `g₁ ^ 2 = 1`. -/
@[simp, grind =] theorem kleinFourGenLeft_sq {R : Type*} [Semiring R] :
    kleinFourGenLeft R ^ 2 = 1 := by
  rw [sq, kleinFourGenLeft_def, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add,
    show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = 0 by ext <;> decide, ofAdd_zero,
    MonoidAlgebra.one_def]

/-- The second Klein four-group generator `g₂` is an involution: `g₂ ^ 2 = 1`. -/
@[simp, grind =] theorem kleinFourGenRight_sq {R : Type*} [Semiring R] :
    kleinFourGenRight R ^ 2 = 1 := by
  rw [sq, kleinFourGenRight_def, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add,
    show ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = 0 by ext <;> decide, ofAdd_zero,
    MonoidAlgebra.one_def]

/-- Bicharacter universal $R$-matrix `ℬ(g₁, g₂)` on `MonoidAlgebra R KleinFourGroup`. -/
noncomputable def UniversalRMatrix.kleinFourRMatrix (R : Type*) [CommRing R] [Invertible (2 : R)] :
    UniversalRMatrix R (MonoidAlgebra R KleinFourGroup) :=
  ofGroupLikeInvolutions (kleinFourGenLeft R) (kleinFourGenRight R)
    (MonoidAlgebra.isGroupLikeElem_single_one _) (MonoidAlgebra.isGroupLikeElem_single_one _)
    kleinFourGenLeft_sq kleinFourGenRight_sq (fun x ↦ Commute.all _ x) (fun x ↦ Commute.all _ x)

/-- Underlying tensor element of `kleinFourRMatrix R`. -/
@[simp, grind =] theorem UniversalRMatrix.kleinFourRMatrix_rElem (R : Type*) [CommRing R]
    [Invertible (2 : R)] : (kleinFourRMatrix R).rElem =
      bicharInvolutionElem (kleinFourGenLeft R) (kleinFourGenRight R) := rfl

/-- Underlying inverse tensor element of `kleinFourRMatrix R`. -/
@[simp, grind =] theorem UniversalRMatrix.kleinFourRMatrix_invElem (R : Type*) [CommRing R]
    [Invertible (2 : R)] : (kleinFourRMatrix R).invElem =
      bicharInvolutionElem (kleinFourGenLeft R) (kleinFourGenRight R) := rfl

/-- Over any nontrivial commutative ring `R` (`2 ∈ Rˣ`), `kleinFourRMatrix R` is not triangular. -/
theorem UniversalRMatrix.not_isTriangular_kleinFourRMatrix {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] : ¬ (kleinFourRMatrix R).IsTriangular := by
  rw [isTriangular_iff_flipUnit_eq_inv, Units.ext_iff, coe_flipUnit, ← invElem_def,
    kleinFourRMatrix_rElem, kleinFourRMatrix_invElem, comm_bicharInvolutionElem]; intro heq
  let c1 : MonoidAlgebra R KleinFourGroup →ₗ[R] R :=
    Finsupp.lapply (Multiplicative.ofAdd (1, 0)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let c0 : MonoidAlgebra R KleinFourGroup →ₗ[R] R :=
    Finsupp.lapply (1 : KleinFourGroup) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let φ := (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ _root_.TensorProduct.map c1 c0
  have h10 : (Multiplicative.ofAdd (1, 0) : KleinFourGroup) ≠ 1 := by decide
  have h01 : (Multiplicative.ofAdd (0, 1) : KleinFourGroup) ≠ 1 := by decide
  have hφ := congrArg (fun r ↦ (2 : R) * φ r) heq.symm
  simp only [bicharInvolutionElem_def, φ, map_smul, map_sub, map_add, LinearMap.comp_apply,
    _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul,
    show c0 (kleinFourGenLeft R) = 0 by simp [c0, kleinFourGenLeft_def, h10],
    show c0 (kleinFourGenRight R) = 0 by simp [c0, kleinFourGenRight_def, h01],
    show c1 1 = 0 by simp [c1, MonoidAlgebra.one_def],
    show c1 (kleinFourGenLeft R) = 1 by simp [c1, kleinFourGenLeft_def],
    show c1 (kleinFourGenRight R) = 0 by simp [c1, kleinFourGenRight_def],
    show c0 1 = 1 by simp [c0, MonoidAlgebra.one_def],
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, mul_invOf_self] at hφ
  exact one_ne_zero hφ

/-- Positive `[Nontrivial]` witness for `UniversalRMatrix.IsTriangular` on `ℚ[C₂ × C₂]`. -/
theorem UniversalRMatrix.exists_isTriangular_kleinFour :
    ∃ 𝓡 : UniversalRMatrix ℚ (MonoidAlgebra ℚ KleinFourGroup), 𝓡.IsTriangular :=
  ⟨trivialOfCocomm ℚ _, isTriangular_trivialOfCocomm⟩

/-- Negative `[Nontrivial]` witness for `UniversalRMatrix.IsTriangular` on `ℚ[C₂ × C₂]`. -/
theorem UniversalRMatrix.exists_not_isTriangular_kleinFour :
    ∃ 𝓡 : UniversalRMatrix ℚ (MonoidAlgebra ℚ KleinFourGroup), ¬ 𝓡.IsTriangular := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨kleinFourRMatrix ℚ, not_isTriangular_kleinFourRMatrix⟩
end KleinFourSpecialization
end Bialgebra

namespace HopfAlgebra.SweedlerFour
section UnipotentHelpers
variable {R : Type*} [CommRing R]
private lemma unipotent_gx_tmul_x_mul_sub (μ : R) :
    ((1 : SweedlerFour R ⊗[R] SweedlerFour R) + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x)) *
      (1 - μ • ((gx : SweedlerFour R) ⊗ₜ[R] x)) = 1 := by
  have hsq : ((gx : SweedlerFour R) ⊗ₜ[R] (x : SweedlerFour R)) * (gx ⊗ₜ[R] x) = 0 := by simp
  simp only [mul_sub, add_mul, mul_one, one_mul, smul_mul_smul_comm, hsq, smul_zero]; abel

private lemma unipotent_sub_mul_gx_tmul_x (μ : R) :
    ((1 : SweedlerFour R ⊗[R] SweedlerFour R) - μ • ((gx : SweedlerFour R) ⊗ₜ[R] x)) *
      (1 + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x)) = 1 := by
  simpa [neg_smul, sub_eq_add_neg] using unipotent_gx_tmul_x_mul_sub (-μ)
end UnipotentHelpers

section RadfordFamily
open Bialgebra
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Base involution universal $R$-matrix `ℛ₀ = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`. -/
noncomputable def radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R :=
  bicharInvolutionElem (g : SweedlerFour R) g

/-- Equational definition of `HopfAlgebra.SweedlerFour.radfordRZero`. -/
theorem radfordRZero_def : (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) =
    ⅟(2 : R) • (1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g + g ⊗ₜ[R] 1 - g ⊗ₜ[R] g) := rfl

private def radfordNilTerm : SweedlerFour R ⊗[R] SweedlerFour R :=
  ⅟(2 : R) • (x ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx)

private lemma radfordNilTerm_def : (radfordNilTerm : SweedlerFour R ⊗[R] SweedlerFour R) =
    ⅟(2 : R) • (x ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx) := rfl

/-- The base involution tensor `radfordRZero` squares to `1`. -/
@[simp, grind =] theorem radfordRZero_mul_self :
    (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) * radfordRZero = 1 :=
  bicharInvolutionElem_mul_self (by simp [sq]) (by simp [sq])

/-- The base involution tensor `radfordRZero` is symmetric under tensor swap. -/
@[simp, grind =] theorem comm_radfordRZero :
    _root_.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R) radfordRZero = radfordRZero :=
  comm_bicharInvolutionElem g g

private lemma radfordRZero_mul_gx_tmul_x :
    (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) * (gx ⊗ₜ[R] x) = radfordNilTerm := by
  rw [radfordRZero_def, radfordNilTerm_def, smul_mul_assoc]; congr 1
  simp only [sub_mul, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, g_mul_x, g_mul_gx]
  abel

private lemma gx_tmul_x_mul_radfordRZero : (gx ⊗ₜ[R] (x : SweedlerFour R)) * radfordRZero =
    -(⅟(2 : R) • (x ⊗ₜ[R] x + x ⊗ₜ[R] gx - gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx)) := by
  rw [radfordRZero_def, mul_smul_comm, ← smul_neg]; congr 1
  simp only [mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, gx_mul_g, x_mul_g, _root_.TensorProduct.tmul_neg, _root_.TensorProduct.neg_tmul]; abel

private lemma comulOp_mul_radford (μ : R) (w : SweedlerFour R) :
    _root_.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R) (Coalgebra.comul w) *
        (radfordRZero * (1 + μ • (gx ⊗ₜ[R] x))) =
      (radfordRZero * (1 + μ • (gx ⊗ₜ[R] x))) * Coalgebra.comul w := by
  let re := (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) * (1 + μ • (gx ⊗ₜ[R] x))
  have heq : re = radfordRZero + μ • radfordNilTerm := by
    change radfordRZero * (1 + μ • (gx ⊗ₜ[R] x)) = _
    rw [mul_add, mul_one, mul_smul_comm, radfordRZero_mul_gx_tmul_x]
  let Δop := (Algebra.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R)).toAlgHom.comp
    (Bialgebra.comulAlgHom R (SweedlerFour R))
  have hg : Δop g * re = re * Coalgebra.comul (g : SweedlerFour R) := by
    change _root_.TensorProduct.comm R _ _ (Coalgebra.comul (g : SweedlerFour R)) * re = _
    rw [comul_g, _root_.TensorProduct.comm_tmul, heq, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg (μ • ·) ?_)
    · rw [radfordRZero_def, mul_smul_comm, smul_mul_assoc]; congr 1
      simp only [mul_add, add_mul, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, g_mul_g]
    · rw [radfordNilTerm_def, mul_smul_comm, smul_mul_assoc]; congr 1
      simp only [mul_add, add_mul, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
        g_mul_x, g_mul_gx, x_mul_g, gx_mul_g, _root_.TensorProduct.tmul_neg,
        _root_.TensorProduct.neg_tmul, neg_neg]
  have hx : Δop x * re = re * Coalgebra.comul (x : SweedlerFour R) := by
    change _root_.TensorProduct.comm R _ _ (Coalgebra.comul (x : SweedlerFour R)) * re = _
    rw [heq]; simp only [radfordRZero_def, radfordNilTerm_def, comul_x, map_add,
      _root_.TensorProduct.comm_tmul, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g, g_mul_x,
      g_mul_gx, x_mul_g, gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, _root_.TensorProduct.zero_tmul,
      _root_.TensorProduct.tmul_zero, _root_.TensorProduct.neg_tmul,
      _root_.TensorProduct.tmul_neg, add_zero, sub_self, smul_zero, ← smul_add]; congr 1; abel
  have hgx : Δop gx * re = re * Coalgebra.comul (gx : SweedlerFour R) := by
    rw [← g_mul_x, map_mul, Bialgebra.comul_mul, mul_assoc, hx, ← mul_assoc, hg, mul_assoc]
  have h1 : Δop 1 * re = re * Coalgebra.comul (1 : SweedlerFour R) := by simp
  change Δop w * re = re * Coalgebra.comul w; rw [← basis_decomp w]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, hg, hx, hgx]

private lemma comul_left_radford (μ : R) :
    Algebra.TensorProduct.assoc R R R (SweedlerFour R) (SweedlerFour R) (SweedlerFour R)
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (SweedlerFour R))
          (AlgHom.id R (SweedlerFour R)))
          (radfordRZero * (1 + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x)))) =
      include13 (SweedlerFour R)
          (radfordRZero * (1 + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x))) *
        include23 (SweedlerFour R)
          (radfordRZero * (1 + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x))) := by
  let t : SweedlerFour R ⊗[R] SweedlerFour R :=
    (x : SweedlerFour R) ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx
  have heq : (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) * (1 + μ • (gx ⊗ₜ[R] x)) =
      radfordRZero + μ • radfordNilTerm := by
    rw [mul_add, mul_one, mul_smul_comm, radfordRZero_mul_gx_tmul_x]
  have h0 : Algebra.TensorProduct.assoc R R R (SweedlerFour R) (SweedlerFour R) (SweedlerFour R)
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (SweedlerFour R))
        (AlgHom.id R (SweedlerFour R))) radfordRZero) =
      include13 (SweedlerFour R) radfordRZero *
        include23 (SweedlerFour R) radfordRZero :=
    bicharInvolutionElem_comul_left comul_g (by simp [sq])
  have hNL : Algebra.TensorProduct.assoc R R R (SweedlerFour R) (SweedlerFour R) (SweedlerFour R)
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (SweedlerFour R))
        (AlgHom.id R (SweedlerFour R))) radfordNilTerm) =
      include13 (SweedlerFour R) radfordRZero *
        include23 (SweedlerFour R) radfordNilTerm +
      include13 (SweedlerFour R) radfordNilTerm *
        include23 (SweedlerFour R) radfordRZero := by
    rw [radfordNilTerm_def, radfordRZero_def]; simp only [map_smul, smul_mul_smul_comm]
    conv_lhs => rw [show ⅟(2 : R) = (⅟(2 : R) * ⅟(2 : R)) * 2 by
      calc ⅟(2 : R) = ⅟(2 : R) * (⅟(2 : R) * 2) := by rw [invOf_mul_self, mul_one]
        _ = (⅟(2 : R) * ⅟(2 : R)) * 2 := by ring, mul_smul, two_smul]
    rw [← smul_add]; congr 1
    simp only [map_sub, map_add, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
      AlgHom.id_apply, comul_x, comul_gx, _root_.TensorProduct.add_tmul,
      Algebra.TensorProduct.assoc_tmul, include13_tmul,
      include23_tmul, sub_mul, mul_sub, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_x, g_mul_gx, x_mul_g, gx_mul_g,
      _root_.TensorProduct.tmul_neg]; abel
  have hN : include13 (SweedlerFour R) (radfordNilTerm (R := R)) *
      include23 (SweedlerFour R) (radfordNilTerm (R := R)) = 0 := by
    rw [show radfordNilTerm = ⅟(2 : R) • t from rfl, map_smul, map_smul, smul_mul_smul_comm,
      show include13 (SweedlerFour R) t *
          include23 (SweedlerFour R) t = 0 by
        simp only [t, map_add, map_sub, include13_tmul,
          include23_tmul, add_mul, sub_mul, mul_add, mul_sub,
          Algebra.TensorProduct.tmul_mul_tmul, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx,
          _root_.TensorProduct.tmul_zero, add_zero, sub_self], smul_zero]
  rw [heq, map_add, map_smul, map_add, map_smul, map_add, map_smul, map_add, map_smul, h0, hNL,
    smul_add, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
    hN, smul_zero, add_zero]; abel

private lemma comul_right_radford (μ : R) :
    (Algebra.TensorProduct.map (AlgHom.id R (SweedlerFour R))
        (Bialgebra.comulAlgHom R (SweedlerFour R)))
        (radfordRZero * (1 + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x))) =
      include13 (SweedlerFour R)
          (radfordRZero * (1 + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x))) *
        include12 (SweedlerFour R)
          (radfordRZero * (1 + μ • ((gx : SweedlerFour R) ⊗ₜ[R] x))) := by
  let t : SweedlerFour R ⊗[R] SweedlerFour R :=
    (x : SweedlerFour R) ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx
  have heq : (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) * (1 + μ • (gx ⊗ₜ[R] x)) =
      radfordRZero + μ • radfordNilTerm := by
    rw [mul_add, mul_one, mul_smul_comm, radfordRZero_mul_gx_tmul_x]
  have h0 : (Algebra.TensorProduct.map (AlgHom.id R (SweedlerFour R))
      (Bialgebra.comulAlgHom R (SweedlerFour R))) radfordRZero =
      include13 (SweedlerFour R) radfordRZero *
        include12 (SweedlerFour R) radfordRZero :=
    bicharInvolutionElem_comul_right (by simp [sq]) comul_g
  have hNR : (Algebra.TensorProduct.map (AlgHom.id R (SweedlerFour R))
      (Bialgebra.comulAlgHom R (SweedlerFour R))) radfordNilTerm =
      include13 (SweedlerFour R) radfordRZero *
        include12 (SweedlerFour R) radfordNilTerm +
      include13 (SweedlerFour R) radfordNilTerm *
        include12 (SweedlerFour R) radfordRZero := by
    rw [radfordNilTerm_def, radfordRZero_def]; simp only [map_smul, smul_mul_smul_comm]
    conv_lhs => rw [show ⅟(2 : R) = (⅟(2 : R) * ⅟(2 : R)) * 2 by
      calc ⅟(2 : R) = ⅟(2 : R) * (⅟(2 : R) * 2) := by rw [invOf_mul_self, mul_one]
        _ = (⅟(2 : R) * ⅟(2 : R)) * 2 := by ring, mul_smul, two_smul]
    rw [← smul_add]; congr 1
    simp only [map_sub, map_add, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
      AlgHom.id_apply, comul_x, comul_gx, _root_.TensorProduct.tmul_add,
      include13_tmul, include12_tmul,
      sub_mul, mul_sub, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, g_mul_x, g_mul_gx, x_mul_g, gx_mul_g, _root_.TensorProduct.neg_tmul]; abel
  have hN : include13 (SweedlerFour R) (radfordNilTerm (R := R)) *
      include12 (SweedlerFour R) (radfordNilTerm (R := R)) = 0 := by
    rw [show radfordNilTerm = ⅟(2 : R) • t from rfl, map_smul, map_smul, smul_mul_smul_comm,
      show include13 (SweedlerFour R) t *
          include12 (SweedlerFour R) t = 0 by
        simp only [t, map_add, map_sub, include13_tmul,
          include12_tmul, add_mul, sub_mul, mul_add, mul_sub,
          Algebra.TensorProduct.tmul_mul_tmul, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx,
          _root_.TensorProduct.zero_tmul, add_zero, sub_self], smul_zero]
  rw [heq, map_add, map_smul, map_add, map_smul, map_add, map_smul, h0, hNR,
    smul_add, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
    hN, smul_zero, add_zero]; abel

/-- Radford's parametric universal $R$-matrix `ℛ_μ` on `HopfAlgebra.SweedlerFour R`. -/
noncomputable def radfordRMatrix (μ : R) : UniversalRMatrix R (SweedlerFour R) where
  rUnit := ⟨radfordRZero * (1 + μ • (gx ⊗ₜ[R] x)), (1 - μ • (gx ⊗ₜ[R] x)) * radfordRZero,
    by
      let u1 : SweedlerFour R ⊗[R] SweedlerFour R := 1 + μ • (gx ⊗ₜ[R] x)
      let u2 : SweedlerFour R ⊗[R] SweedlerFour R := 1 - μ • (gx ⊗ₜ[R] x)
      change radfordRZero * u1 * (u2 * radfordRZero) = 1
      rw [mul_assoc radfordRZero u1, ← mul_assoc u1 u2, unipotent_gx_tmul_x_mul_sub μ,
        one_mul, radfordRZero_mul_self],
    by
      let u1 : SweedlerFour R ⊗[R] SweedlerFour R := 1 + μ • (gx ⊗ₜ[R] x)
      let u2 : SweedlerFour R ⊗[R] SweedlerFour R := 1 - μ • (gx ⊗ₜ[R] x)
      change u2 * radfordRZero * (radfordRZero * u1) = 1
      rw [mul_assoc u2 radfordRZero, ← mul_assoc radfordRZero radfordRZero,
        radfordRZero_mul_self, one_mul, unipotent_sub_mul_gx_tmul_x]⟩
  comulOp_mul_eq := by exact comulOp_mul_radford μ
  comul_left := by exact comul_left_radford μ
  comul_right := by exact comul_right_radford μ

/-- Factored definition `(radfordRMatrix μ).rElem = ℛ₀ * (1 + μ • (gx ⊗ x))`. -/
theorem radfordRMatrix_def (μ : R) :
    (radfordRMatrix μ).rElem = radfordRZero * (1 + μ • (gx ⊗ₜ[R] x)) := rfl

/-- Explicit basis expansion of `(radfordRMatrix μ).rElem`:
`ℛ_μ = ℛ₀ + (μ / 2) (x ⊗ x - x ⊗ gx + gx ⊗ x + gx ⊗ gx)`. -/
@[simp, grind =] theorem radfordRMatrix_rElem (μ : R) :
    (radfordRMatrix μ).rElem = radfordRZero + (μ * ⅟(2 : R)) •
      (x ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx) := by
  rw [radfordRMatrix_def, mul_add, mul_one, mul_smul_comm, radfordRZero_mul_gx_tmul_x,
    radfordNilTerm_def, smul_smul]

/-- Factored inverse formula `(radfordRMatrix μ).invElem = (1 - μ (gx ⊗ x)) * ℛ₀`. -/
theorem radfordRMatrix_invElem_factored (μ : R) :
    (radfordRMatrix μ).invElem = (1 - μ • (gx ⊗ₜ[R] x)) * radfordRZero := rfl

/-- Explicit basis expansion of `(radfordRMatrix μ).invElem`:
`ℛ_μ⁻¹ = ℛ₀ + (μ / 2) (x ⊗ x + x ⊗ gx - gx ⊗ x + gx ⊗ gx)`. -/
@[simp, grind =] theorem radfordRMatrix_invElem (μ : R) :
    (radfordRMatrix μ).invElem = radfordRZero + (μ * ⅟(2 : R)) •
      (x ⊗ₜ[R] x + x ⊗ₜ[R] gx - gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx) := by
  rw [radfordRMatrix_invElem_factored, sub_mul, one_mul, smul_mul_assoc,
    gx_tmul_x_mul_radfordRZero, smul_neg, sub_neg_eq_add, smul_smul]

/-- Every universal $R$-matrix `radfordRMatrix μ` on `SweedlerFour R` is triangular. -/
theorem isTriangular_radfordRMatrix (μ : R) : (radfordRMatrix μ).IsTriangular := by
  rw [UniversalRMatrix.isTriangular_iff_comm_rElem_mul_rElem, radfordRMatrix_def]
  have hflip : _root_.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R)
      (radfordRZero * (1 + μ • (gx ⊗ₜ[R] x))) = radfordRZero * (1 + μ • (x ⊗ₜ[R] gx)) := by
    change (Algebra.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R)) _ = _
    rw [map_mul, map_add, map_one, map_smul]; congr 1; exact comm_radfordRZero
  have hconj : (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) * (x ⊗ₜ[R] gx) * radfordRZero =
      -((gx : SweedlerFour R) ⊗ₜ[R] x) := by
    let p : SweedlerFour R ⊗[R] SweedlerFour R :=
      (x : SweedlerFour R) ⊗ₜ[R] gx + x ⊗ₜ[R] x + gx ⊗ₜ[R] gx - gx ⊗ₜ[R] x
    let q : SweedlerFour R ⊗[R] SweedlerFour R :=
      (1 : SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g + g ⊗ₜ[R] 1 - g ⊗ₜ[R] g
    have h1 : (radfordRZero : SweedlerFour R ⊗[R] SweedlerFour R) * (x ⊗ₜ[R] gx) = ⅟(2 : R) • p :=
      by rw [radfordRZero_def, smul_mul_assoc]; congr 1
         simp only [p, sub_mul, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, g_mul_x,
           g_mul_gx]
    have h2 : p * q = -((4 : R) • ((gx : SweedlerFour R) ⊗ₜ[R] x)) := by
      rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
      simp only [p, q, sub_mul, mul_sub, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, x_mul_g, gx_mul_g, _root_.TensorProduct.tmul_neg, _root_.TensorProduct.neg_tmul]
      abel
    change radfordRZero * (x ⊗ₜ[R] gx) * (⅟(2 : R) • q) = _
    rw [h1, smul_mul_smul_comm, h2, smul_neg, smul_smul, show ⅟(2 : R) * ⅟(2 : R) * 4 = 1 by
      calc ⅟(2 : R) * ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
        _ = 1 := by rw [invOf_mul_self, mul_one], one_smul]
  rw [hflip, ← mul_assoc, show radfordRZero * ((1 : SweedlerFour R ⊗[R] SweedlerFour R) +
      μ • (x ⊗ₜ[R] gx)) * radfordRZero = 1 - μ • ((gx : SweedlerFour R) ⊗ₜ[R] x) by
    rw [mul_add, add_mul, mul_one, radfordRZero_mul_self, mul_smul_comm, smul_mul_assoc, hconj,
      smul_neg, sub_eq_add_neg], unipotent_sub_mul_gx_tmul_x]

/-- Injectivity of `radfordRMatrix` on `R`. -/
@[simp, grind =] theorem radfordRMatrix_eq_iff (μ₁ μ₂ : R) :
    radfordRMatrix μ₁ = radfordRMatrix μ₂ ↔ μ₁ = μ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  let φ := (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
    _root_.TensorProduct.map (cxHom (R := R)) cxHom
  have hφ := congrArg (fun z ↦ (2 : R) * φ z) (congrArg UniversalRMatrix.rElem h)
  have hφ0 : φ radfordRZero = 0 := by simp [φ, radfordRZero_def]
  simp only [radfordRMatrix_rElem, map_add, map_smul, hφ0, zero_add, φ, map_sub,
    LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe,
    _root_.TensorProduct.lid_tmul, cxHom_apply, x_cx, gx_cx,
    smul_eq_mul, mul_one, mul_zero, sub_zero, add_zero] at hφ
  calc μ₁ = μ₁ * (⅟(2 : R) * 2) := by rw [invOf_mul_self, mul_one]
    _ = (2 : R) * (μ₁ * ⅟(2 : R)) := by ring
    _ = (2 : R) * (μ₂ * ⅟(2 : R)) := hφ
    _ = μ₂ * (⅟(2 : R) * 2) := by ring
    _ = μ₂ := by rw [invOf_mul_self, mul_one]
end RadfordFamily

section Witnesses
open Bialgebra

/-- Over any nontrivial commutative ring `R`, `1` is not a universal $R$-matrix on
`SweedlerFour R`. -/
theorem not_bialgebraIsUniversalRMatrix_one {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ Bialgebra.IsUniversalRMatrix (1 : (SweedlerFour R ⊗[R] SweedlerFour R)ˣ) := by
  rw [Bialgebra.isUniversalRMatrix_one_iff]; exact fun h ↦ comm_comul_x_ne_comul_x (h x)

/-- Positive `[Nontrivial]` witness for `Bialgebra.IsUniversalRMatrix` on `SweedlerFour ℚ`. -/
theorem exists_isUniversalRMatrix_sweedlerFour :
    ∃ r : (SweedlerFour ℚ ⊗[ℚ] SweedlerFour ℚ)ˣ, Bialgebra.IsUniversalRMatrix r := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨(radfordRMatrix (0 : ℚ)).rUnit, (radfordRMatrix (0 : ℚ)).isUniversalRMatrix_rUnit⟩

/-- Negative `[Nontrivial]` witness for `Bialgebra.IsUniversalRMatrix` on `SweedlerFour ℚ`. -/
theorem exists_not_isUniversalRMatrix_sweedlerFour :
    ∃ r : (SweedlerFour ℚ ⊗[ℚ] SweedlerFour ℚ)ˣ, ¬ Bialgebra.IsUniversalRMatrix r :=
  ⟨1, not_bialgebraIsUniversalRMatrix_one⟩
end Witnesses
end HopfAlgebra.SweedlerFour

end
