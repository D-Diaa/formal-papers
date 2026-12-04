module

public import PaperLib.InformationTheory.Coding.PermutationCode.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.Topology.Compactification.OnePoint.Stabilizer

import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Tower
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Affine and Projective Semilinear Permutation Groups and Subfield Fixed-Point Bounds

This module formalizes the canonical one-dimensional affine and projective semilinear groups
$\mathrm{AGL}(1, R)$, $\mathrm{A\Gamma L}(1, R)$, $\mathrm{PGL}(2, F)$, and
$\mathrm{P\Gamma L}(2, F)$ on standard `Mathlib` and `TauCeti` carriers (`R ≃ᵃ[R] R`,
`PGL(2, F)`, `OnePoint F`, and `R ≃+* R`), together with their faithful actions, group orders,
stabilizer orders, two-point fixed-point cycle-length divisibility, Deza–Frankl optimality over
prime powers, and the Chu–Colbourn–Dukes and Bereg–Morales–Sudborough subfield fixed-point bounds
over finite Galois fields.

## Main declarations

* `PaperLib.AffineEquiv.conjRingEquiv`, `PaperLib.AffineEquiv.conjRingEquiv_apply`,
  `PaperLib.AffineEquiv.ringAutMulAut`, `PaperLib.AffineEquiv.ringAutMulAut_apply`.
* `PaperLib.AffineEquiv.Semilinear`: the one-dimensional affine semilinear group
  `AΓL(1, R) := (R ≃ᵃ[R] R) ⋊[PaperLib.AffineEquiv.ringAutMulAut] (R ≃+* R)`, with its `MulAction`
  on `R`, `PaperLib.AffineEquiv.Semilinear.faithfulSMul`,
  `PaperLib.AffineEquiv.Semilinear.natCard_affineEquiv_eq`,
  `PaperLib.AffineEquiv.Semilinear.natCard_eq`,
  `PaperLib.AffineEquiv.Semilinear.natCard_fixedPoints_le`, and
  `PaperLib.AffineEquiv.Semilinear.card_le_maxHammingCodeSize`.
* `PaperLib.Matrix.ProjGenLinGroup.ringAutMulAut`,
  `PaperLib.Matrix.ProjGenLinGroup.ringAutMulAut_apply`,
  `PaperLib.Matrix.ProjGenLinGroup.onePointMap`,
  `PaperLib.Matrix.ProjGenLinGroup.map_smul_onePointMap`,
  `PaperLib.Matrix.ProjGenLinGroup.Semilinear`: the two-dimensional projective semilinear group
  `PΓL(2, F) := PGL(2, F) ⋊[ringAutMulAut] (F ≃+* F)` acting on `OnePoint F`, with
  `PaperLib.Matrix.ProjGenLinGroup.Semilinear.faithfulSMul`,
  `PaperLib.Matrix.ProjGenLinGroup.Semilinear.natCard_fixedPoints_le`, and
  `PaperLib.Matrix.ProjGenLinGroup.Semilinear.card_le_maxHammingCodeSize`.
* `PaperLib.OnePoint.isSharplyMultiplyTransitive_pgl`, `PaperLib.OnePoint.natCard_pgl_eq`,
  `PaperLib.OnePoint.natCard_stabilizer_pgl_eq`, `PaperLib.OnePoint.natCard_pglSemilinear_eq`,
  `PaperLib.OnePoint.natCard_stabilizer_pglSemilinear_eq`,
  `PaperLib.OnePoint.dvd_pred_of_mem_cycleType_pgl_of_fixed`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_primePow_sub_one`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_primePow_add_one`.
* `PaperLib.Nat.largestProperDivisor`, `PaperLib.Nat.largestProperDivisor_def`,
  `PaperLib.FiniteField.ringEquivMulEquivAlgEquiv'`, `PaperLib.FiniteField.card_ringEquiv_eq`,
  `PaperLib.FiniteField.card_fixedPoints_ringEquiv_le`.
-/

public section

open scoped MatrixGroups

namespace PaperLib.AffineEquiv

open _root_.AffineEquiv

section Semilinear

variable {R : Type*} [Ring R]

/-- Conjugation of a one-dimensional affine self-equivalence `f : R ≃ᵃ[R] R` by a ring
automorphism `φ : R ≃+* R`, acting on `R` as `x ↦ φ (f (φ⁻¹ x))`. -/
def conjRingEquiv (φ : R ≃+* R) (f : R ≃ᵃ[R] R) : R ≃ᵃ[R] R where
  toEquiv := φ.symm.toEquiv.trans (f.toEquiv.trans φ.toEquiv)
  linear :=
    { toFun := fun x ↦ φ (f.linear (φ.symm x))
      invFun := fun x ↦ φ (f.linear.symm (φ.symm x))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul]
        rw [← smul_eq_mul, f.linear.map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
  map_vadd' := fun p v ↦ by
    change φ (f (φ.symm (v + p))) = φ (f.linear (φ.symm v)) + φ (f (φ.symm p))
    rw [map_add, ← vadd_eq_add, _root_.AffineEquiv.map_vadd, vadd_eq_add, map_add]

@[simp]
theorem conjRingEquiv_apply (φ : R ≃+* R) (f : R ≃ᵃ[R] R) (x : R) :
    conjRingEquiv φ f x = φ (f (φ.symm x)) := by
  rfl

/-- The group homomorphism `(R ≃+* R) →* MulAut (R ≃ᵃ[R] R)` defining the semidirect product
`AΓL(1, R) = AGL(1, R) ⋊ Aut(R)`. -/
def ringAutMulAut : (R ≃+* R) →* MulAut (R ≃ᵃ[R] R) where
  toFun φ :=
    { toFun := conjRingEquiv φ
      invFun := conjRingEquiv φ.symm
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp
      map_mul' := fun f g ↦ by ext x; simp }
  map_one' := by
    ext f x
    rfl
  map_mul' φ ψ := by
    ext f x
    rfl

@[simp]
theorem ringAutMulAut_apply (φ : R ≃+* R) (f : R ≃ᵃ[R] R) (x : R) :
    ringAutMulAut φ f x = φ (f (φ.symm x)) := by
  rfl

variable (R) in
/-- The one-dimensional affine semilinear group $\mathrm{A\Gamma L}(1, R) := \mathrm{AGL}(1, R)
\rtimes \mathrm{Aut}(R)$. -/
abbrev Semilinear := (R ≃ᵃ[R] R) ⋊[ringAutMulAut] (R ≃+* R)

namespace Semilinear

/-- Canonical semilinear action of $\mathrm{A\Gamma L}(1, R)$ on $R$, sending $(f, \varphi)$ and
$x \in R$ to $f(\varphi(x))$. -/
instance instMulAction : MulAction (Semilinear R) R where
  smul g x := g.left (g.right x)
  one_smul _ := rfl
  mul_smul g₁ g₂ x := by
    change (g₁.left * ringAutMulAut g₁.right g₂.left) ((g₁.right * g₂.right) x) =
      g₁.left (g₁.right (g₂.left (g₂.right x)))
    simp [coe_mul]

/-- Unfolding equation for the semilinear action of `PaperLib.AffineEquiv.Semilinear R` on `R`. -/
theorem smul_def (g : Semilinear R) (x : R) : g • x = g.left (g.right x) :=
  rfl

/-- The action of $\mathrm{A\Gamma L}(1, R)$ on $R$ is faithful for every ring $R$. -/
theorem faithfulSMul : FaithfulSMul (Semilinear R) R where
  eq_of_smul_eq_smul := by
    rintro ⟨f₁, φ₁⟩ ⟨f₂, φ₂⟩ h
    have h0 : f₁ 0 = f₂ 0 := by
      simpa [smul_def] using h 0
    have h1 : f₁ 1 = f₂ 1 := by
      simpa [smul_def] using h 1
    have hlin : f₁.linear = f₂.linear := by
      ext r
      have hlin1 : f₁.linear 1 = f₂.linear 1 := by
        have e1 := apply_eq_linear_add f₁ 1
        have e2 := apply_eq_linear_add f₂ 1
        rw [h1, h0, e2] at e1
        exact (add_right_cancel e1).symm
      calc f₁.linear r = f₁.linear (r • (1 : R)) := by rw [smul_eq_mul, mul_one]
        _ = r • f₁.linear 1 := f₁.linear.map_smul r 1
        _ = r • f₂.linear 1 := by rw [hlin1]
        _ = f₂.linear (r • (1 : R)) := (f₂.linear.map_smul r 1).symm
        _ = f₂.linear r := by rw [smul_eq_mul, mul_one]
    have hf : f₁ = f₂ := by
      ext x
      rw [apply_eq_linear_add f₁ x, apply_eq_linear_add f₂ x, hlin, h0]
    subst hf
    have hφ : φ₁ = φ₂ := by
      ext x
      exact f₁.injective (h x)
    subst hφ
    rfl

/-- Over a finite field $F$ of cardinality $q$, $|\mathrm{AGL}(1, F)| = q(q - 1)$. -/
theorem natCard_affineEquiv_eq {F : Type*} [Field F] [Fintype F] :
    Nat.card (F ≃ᵃ[F] F) = Fintype.card F * (Fintype.card F - 1) := by
  classical
  let e : (F ≃ᵃ[F] F) ≃ F × Fˣ :=
    { toFun := fun f ↦ ⟨f 0, Units.mk0 (f.linear 1) f.linear_one_ne_zero⟩
      invFun := fun p ↦
        AffineEquiv.constVAdd F F p.1 * AffineEquiv.homothetyUnitsMulHom 0 p.2
      left_inv := fun f ↦ by
        ext x
        simp [AffineEquiv.apply_eq_linear_one_mul_add f x, AffineMap.homothety_apply,
          mul_comm, add_comm]
      right_inv := fun ⟨b, a⟩ ↦
        Prod.ext (by simp) (Units.ext (by
          have h := AffineEquiv.apply_eq_linear_one_mul_add
            (AffineEquiv.constVAdd F F b * AffineEquiv.homothetyUnitsMulHom 0 a) 1
          simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.constVAdd_apply,
            vadd_eq_add] at h
          change (AffineEquiv.constVAdd F F b * AffineEquiv.homothetyUnitsMulHom 0 a).linear 1 =
            (a : F)
          have h1 : (AffineEquiv.homothetyUnitsMulHom 0 a) (1 : F) = (a : F) := by
            simp [AffineMap.homothety_apply]
          have h0 : (AffineEquiv.homothetyUnitsMulHom 0 a) (0 : F) = 0 := by
            simp
          rw [h1, h0] at h
          linear_combination -h)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_units]

/-- Over a finite field $F$ of cardinality $q$,
$|\mathrm{A\Gamma L}(1, F)| = |\mathrm{Aut}(F)|\,q(q - 1)$. -/
theorem natCard_eq {F : Type*} [Field F] [Fintype F] :
    Nat.card (Semilinear F) =
      Nat.card (F ≃+* F) * (Fintype.card F * (Fintype.card F - 1)) := by
  let e : Semilinear F ≃ (F ≃ᵃ[F] F) × (F ≃+* F) :=
    { toFun := fun g ↦ ⟨g.left, g.right⟩
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_affineEquiv_eq, mul_comm]

end Semilinear

end Semilinear

end PaperLib.AffineEquiv

namespace PaperLib.Matrix.ProjGenLinGroup

open _root_.Matrix _root_.Matrix.ProjGenLinGroup

section Semilinear

variable {F : Type*} [Field F]

/-- The group homomorphism `(F ≃+* F) →* MulAut PGL(2, F)` defining
`PΓL(2, F) = PGL(2, F) ⋊ Aut(F)`. -/
def ringAutMulAut : (F ≃+* F) →* MulAut PGL(2, F) where
  toFun φ :=
    { toFun := ProjGenLinGroup.map φ.toRingHom
      invFun := ProjGenLinGroup.map φ.symm.toRingHom
      left_inv := fun M ↦ by
        have hcomp : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id F := by ext x; simp
        change (ProjGenLinGroup.map φ.symm.toRingHom).comp
          (ProjGenLinGroup.map φ.toRingHom) M = M
        rw [← ProjGenLinGroup.map_comp, hcomp, ProjGenLinGroup.map_id, MonoidHom.id_apply]
      right_inv := fun M ↦ by
        have hcomp : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id F := by ext x; simp
        change (ProjGenLinGroup.map φ.toRingHom).comp
          (ProjGenLinGroup.map φ.symm.toRingHom) M = M
        rw [← ProjGenLinGroup.map_comp, hcomp, ProjGenLinGroup.map_id, MonoidHom.id_apply]
      map_mul' := fun M N ↦ map_mul (ProjGenLinGroup.map φ.toRingHom) M N }
  map_one' := by
    ext M
    change ProjGenLinGroup.map (RingHom.id F) M = M
    rw [ProjGenLinGroup.map_id, MonoidHom.id_apply]
  map_mul' φ ψ := by
    ext M
    change ProjGenLinGroup.map (φ.toRingHom.comp ψ.toRingHom) M =
      ProjGenLinGroup.map φ.toRingHom (ProjGenLinGroup.map ψ.toRingHom M)
    rw [ProjGenLinGroup.map_comp, MonoidHom.comp_apply]

@[simp]
theorem ringAutMulAut_apply (φ : F ≃+* F) (M : PGL(2, F)) :
    ringAutMulAut φ M = ProjGenLinGroup.map φ.toRingHom M := by
  rfl

/-- Extension of `φ : F ≃+* F` to the projective line `OnePoint F`, fixing `∞` and acting by `φ`
on `F`. -/
def onePointMap (φ : F ≃+* F) : OnePoint F ≃ OnePoint F :=
  Equiv.optionCongr φ.toEquiv

@[simp]
theorem onePointMap_infty (φ : F ≃+* F) : onePointMap φ OnePoint.infty = OnePoint.infty := by
  rfl

@[simp]
theorem onePointMap_coe (φ : F ≃+* F) (z : F) :
    onePointMap φ (z : OnePoint F) = (φ z : OnePoint F) := by
  rfl

@[simp]
theorem onePointMap_one : onePointMap (1 : F ≃+* F) = Equiv.refl (OnePoint F) := by
  ext x
  cases x <;> rfl

@[simp]
theorem onePointMap_mul (φ ψ : F ≃+* F) (x : OnePoint F) :
    onePointMap (φ * ψ) x = onePointMap φ (onePointMap ψ x) := by
  cases x <;> rfl

/-- Semilinear equivariance of `ProjGenLinGroup.map φ.toRingHom` with respect to
`onePointMap φ` on `OnePoint F`. -/
theorem map_smul_onePointMap [DecidableEq F] (φ : F ≃+* F) (M : PGL(2, F))
    (x : OnePoint F) :
    ProjGenLinGroup.map φ.toRingHom M • onePointMap φ x = onePointMap φ (M • x) := by
  induction M using ProjGenLinGroup.induction_on with
  | mk g =>
    rw [ProjGenLinGroup.map_mk, OnePoint.pglMk_smul, OnePoint.pglMk_smul]
    cases x with
    | infty =>
      change GeneralLinearGroup.map φ.toRingHom g • (OnePoint.infty : OnePoint F) =
        onePointMap φ (g • (OnePoint.infty : OnePoint F))
      rw [OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
      simp only [GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        map_eq_zero]
      split_ifs
      · rfl
      · simp only [onePointMap_coe, map_div₀]
    | coe z =>
      change GeneralLinearGroup.map φ.toRingHom g • ((φ z : F) : OnePoint F) =
        onePointMap φ (g • ((z : F) : OnePoint F))
      rw [OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite]
      simp only [GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        ← map_mul, ← map_add, map_eq_zero]
      split_ifs
      · rfl
      · simp only [onePointMap_coe, map_div₀]

variable (F) in
/-- The two-dimensional projective semilinear group $\mathrm{P\Gamma L}(2, F) := \mathrm{PGL}(2, F)
\rtimes \mathrm{Aut}(F)$. -/
abbrev Semilinear := PGL(2, F) ⋊[ringAutMulAut] (F ≃+* F)

namespace Semilinear

/-- Canonical semilinear action of $\mathrm{P\Gamma L}(2, F)$ on `OnePoint F`, sending
$(M, \varphi)$ and $x$ to $M \cdot \widehat{\varphi}(x)$. -/
instance instMulAction [DecidableEq F] : MulAction (Semilinear F) (OnePoint F) where
  smul h x := h.left • onePointMap h.right x
  one_smul x := by
    change (1 : PGL(2, F)) • onePointMap (1 : F ≃+* F) x = x
    rw [onePointMap_one, Equiv.refl_apply, one_smul]
  mul_smul h₁ h₂ x := by
    change (h₁.left * ringAutMulAut h₁.right h₂.left) • onePointMap (h₁.right * h₂.right) x =
      h₁.left • onePointMap h₁.right (h₂.left • onePointMap h₂.right x)
    rw [mul_smul, onePointMap_mul, ringAutMulAut_apply, map_smul_onePointMap]

/-- Unfolding equation for the semilinear action of `PaperLib.Matrix.ProjGenLinGroup.Semilinear F`
on `OnePoint F`. -/
theorem smul_def [DecidableEq F] (h : Semilinear F) (x : OnePoint F) :
    h • x = h.left • onePointMap h.right x :=
  rfl

/-- The action of $\mathrm{P\Gamma L}(2, F)$ on the projective line `OnePoint F` is faithful
for every field $F$. -/
theorem faithfulSMul [DecidableEq F] : FaithfulSMul (Semilinear F) (OnePoint F) where
  eq_of_smul_eq_smul := by
    rintro ⟨M₁, φ₁⟩ ⟨M₂, φ₂⟩ h
    have h0 : M₁ • ((0 : F) : OnePoint F) = M₂ • ((0 : F) : OnePoint F) := by
      simpa [smul_def] using h ((0 : F) : OnePoint F)
    have h1 : M₁ • ((1 : F) : OnePoint F) = M₂ • ((1 : F) : OnePoint F) := by
      simpa [smul_def] using h ((1 : F) : OnePoint F)
    have hinf : M₁ • (OnePoint.infty : OnePoint F) = M₂ • (OnePoint.infty : OnePoint F) := by
      simpa [smul_def] using h OnePoint.infty
    have hM : M₁ = M₂ := by
      have hne01 : M₁ • ((0 : F) : OnePoint F) ≠ M₁ • ((1 : F) : OnePoint F) :=
        (MulAction.injective M₁).ne (by simp)
      have hne0inf : M₁ • ((0 : F) : OnePoint F) ≠ M₁ • (OnePoint.infty : OnePoint F) :=
        (MulAction.injective M₁).ne (by simp)
      have hne1inf : M₁ • ((1 : F) : OnePoint F) ≠ M₁ • (OnePoint.infty : OnePoint F) :=
        (MulAction.injective M₁).ne (by simp)
      exact (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hne01 hne0inf hne1inf).unique
        ⟨rfl, rfl, rfl⟩ ⟨h0.symm, h1.symm, hinf.symm⟩
    subst hM
    have hφ : φ₁ = φ₂ := by
      ext z
      have hz := (MulAction.injective M₁) (h (z : OnePoint F))
      simpa [smul_def] using hz
    subst hφ
    rfl

end Semilinear

end Semilinear

end PaperLib.Matrix.ProjGenLinGroup

namespace PaperLib.OnePoint

open _root_.OnePoint _root_.Matrix

section PGLSharp

/-- `PGL(2, F)` acts sharply 3-transitively on the projective line `OnePoint F`. -/
theorem isSharplyMultiplyTransitive_pgl {F : Type*} [Field F] [DecidableEq F] :
    PaperLib.MulAction.IsSharplyMultiplyTransitive PGL(2, F) (OnePoint F) 3 := by
  intro f₁ f₂
  have h10 : f₁ 0 ≠ f₁ 1 := f₁.injective.ne (by decide)
  have h12 : f₁ 0 ≠ f₁ 2 := f₁.injective.ne (by decide)
  have h112 : f₁ 1 ≠ f₁ 2 := f₁.injective.ne (by decide)
  have h20 : f₂ 0 ≠ f₂ 1 := f₂.injective.ne (by decide)
  have h22 : f₂ 0 ≠ f₂ 2 := f₂.injective.ne (by decide)
  have h212 : f₂ 1 ≠ f₂ 2 := f₂.injective.ne (by decide)
  obtain ⟨g₁, hg₁, hu₁⟩ := existsUnique_pgl_smul_zero_one_infty_eq h10 h12 h112
  obtain ⟨g₂, hg₂, hu₂⟩ := existsUnique_pgl_smul_zero_one_infty_eq h20 h22 h212
  refine ⟨g₂ * g₁⁻¹, fun i ↦ ?_, fun g hg ↦ ?_⟩
  · fin_cases i
    · simp [mul_smul, ← hg₁.1, hg₂.1]
    · simp [mul_smul, ← hg₁.2.1, hg₂.2.1]
    · simp [mul_smul, ← hg₁.2.2, hg₂.2.2]
  · rw [eq_mul_inv_iff_mul_eq]
    refine hu₂ (g * g₁) ⟨?_, ?_, ?_⟩
    · rw [mul_smul, hg₁.1, hg 0]
    · rw [mul_smul, hg₁.2.1, hg 1]
    · rw [mul_smul, hg₁.2.2, hg 2]

/-- Over a finite field $F$ of cardinality $q$, $|\mathrm{PGL}(2, F)| = (q + 1)q(q - 1)$. -/
theorem natCard_pgl_eq {F : Type*} [Field F] [Fintype F] :
    Nat.card PGL(2, F) = (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) := by
  classical
  have hcard : Fintype.card (OnePoint F) = Fintype.card F + 1 := Fintype.card_option
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h3le : 3 ≤ Fintype.card (OnePoint F) := by omega
  have hmul := (isSharplyMultiplyTransitive_pgl (F := F)).natCard_mul_factorial h3le
  rw [hcard] at hmul
  have hsub : Fintype.card F + 1 - 3 = Fintype.card F - 2 := by omega
  rw [hsub] at hmul
  have hpos : 0 < (Fintype.card F - 2).factorial := Nat.factorial_pos _
  have hfact : (Fintype.card F + 1).factorial =
      ((Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1)) *
        (Fintype.card F - 2).factorial := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h2
    rw [hm]
    simp [Nat.factorial_succ, mul_assoc, mul_left_comm, mul_comm]
  rw [hfact] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem exists_pgl_smul_eq {F : Type*} [Field F] [DecidableEq F] [Finite F]
    (p y : OnePoint F) : ∃ M : PGL(2, F), M • p = y := by
  classical
  have : Fintype F := Fintype.ofFinite F
  by_cases hpy : p = y
  · subst hpy; exact ⟨1, one_smul _ _⟩
  · have hcard : 3 ≤ Fintype.card (OnePoint F) := by
      have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      change 3 ≤ Fintype.card (Option F)
      rw [Fintype.card_option]
      omega
    have hlt : ({p, y} : Finset (OnePoint F)).card < (Finset.univ : Finset (OnePoint F)).card := by
      calc ({p, y} : Finset (OnePoint F)).card ≤ 2 := Finset.card_insert_le _ _
        _ < 3 := by omega
        _ ≤ Fintype.card (OnePoint F) := hcard
        _ = (Finset.univ : Finset (OnePoint F)).card := (Finset.card_univ).symm
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨K₁, hK₁0, -, -⟩ :=
      exists_pgl_smul_eq_zero_one_infty hpy (Ne.symm hz.1) (Ne.symm hz.2)
    obtain ⟨K₂, hK₂0, -, -⟩ :=
      exists_pgl_smul_eq_zero_one_infty (Ne.symm hpy) (Ne.symm hz.2) (Ne.symm hz.1)
    refine ⟨K₂⁻¹ * K₁, ?_⟩
    rw [mul_smul, hK₁0, ← hK₂0, inv_smul_smul]

/-- Over a finite field $F$ of cardinality $q$, the stabilizer in $\mathrm{PGL}(2, F)$ of any
point $p \in \mathrm{OnePoint}\ F$ has order $q(q - 1)$. -/
theorem natCard_stabilizer_pgl_eq {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    (p : OnePoint F) :
    Nat.card (MulAction.stabilizer PGL(2, F) p) = Fintype.card F * (Fintype.card F - 1) := by
  classical
  have hcard : Fintype.card (OnePoint F) = Fintype.card F + 1 := Fintype.card_option
  have horb : MulAction.orbit PGL(2, F) p = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ exists_pgl_smul_eq p y
  have hind : (MulAction.stabilizer PGL(2, F) p).index = Fintype.card F + 1 := by
    rw [Subgroup.index, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer PGL(2, F) p),
      horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  have hst := Subgroup.index_mul_card (MulAction.stabilizer PGL(2, F) p)
  rw [hind, natCard_pgl_eq] at hst
  have hpos : 0 < Fintype.card F + 1 := by omega
  have hst' : (Fintype.card F + 1) * Nat.card (MulAction.stabilizer PGL(2, F) p) =
      (Fintype.card F + 1) * (Fintype.card F * (Fintype.card F - 1)) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left hpos hst'

/-- Over a finite field $F$ of cardinality $q$,
$|\mathrm{P\Gamma L}(2, F)| = |\mathrm{Aut}(F)|\,(q + 1)q(q - 1)$. -/
theorem natCard_pglSemilinear_eq {F : Type*} [Field F] [Fintype F] :
    Nat.card (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) =
      Nat.card (F ≃+* F) * ((Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1)) := by
  let e : PaperLib.Matrix.ProjGenLinGroup.Semilinear F ≃ PGL(2, F) × (F ≃+* F) :=
    { toFun := fun h ↦ ⟨h.left, h.right⟩
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_pgl_eq, mul_comm]

/-- Over a finite field $F$ of cardinality $q$, the stabilizer in $\mathrm{P\Gamma L}(2, F)$ of
any point $p \in \mathrm{OnePoint}\ F$ has order $|\mathrm{Aut}(F)|\,q(q - 1)$. -/
theorem natCard_stabilizer_pglSemilinear_eq {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    (p : OnePoint F) :
    Nat.card (MulAction.stabilizer (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) p) =
      Nat.card (F ≃+* F) * (Fintype.card F * (Fintype.card F - 1)) := by
  classical
  have hcard : Fintype.card (OnePoint F) = Fintype.card F + 1 := Fintype.card_option
  have horb : MulAction.orbit (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) p = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨M, rfl⟩ := exists_pgl_smul_eq p y
    refine ⟨SemidirectProduct.inl M, ?_⟩
    change (SemidirectProduct.inl M : PaperLib.Matrix.ProjGenLinGroup.Semilinear F) • p = M • p
    rw [PaperLib.Matrix.ProjGenLinGroup.Semilinear.smul_def]
    change M • PaperLib.Matrix.ProjGenLinGroup.onePointMap (1 : F ≃+* F) p = M • p
    rw [PaperLib.Matrix.ProjGenLinGroup.onePointMap_one, Equiv.refl_apply]
  have hind :
      (MulAction.stabilizer (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) p).index =
        Fintype.card F + 1 := by
    rw [Subgroup.index,
      ← Nat.card_congr
        (MulAction.orbitEquivQuotientStabilizer (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) p),
      horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  have hst :=
    Subgroup.index_mul_card (MulAction.stabilizer (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) p)
  rw [hind, natCard_pglSemilinear_eq] at hst
  have hpos : 0 < Fintype.card F + 1 := by omega
  have hst' : (Fintype.card F + 1) *
      Nat.card (MulAction.stabilizer (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) p) =
      (Fintype.card F + 1) * (Nat.card (F ≃+* F) * (Fintype.card F * (Fintype.card F - 1))) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left hpos hst'

/-- If $M \in \mathrm{PGL}(2, F)$ over a finite field $F$ of cardinality $q$ fixes two distinct
points of $\mathrm{OnePoint}\ F$, then every cycle length in the disjoint cycle decomposition of
the induced permutation on $\mathrm{OnePoint}\ F$ divides $q - 1$. -/
theorem dvd_pred_of_mem_cycleType_pgl_of_fixed {F : Type*} [Field F] [DecidableEq F]
    [DecidableEq (OnePoint F)] [Fintype F]
    (M : PGL(2, F))
    {p₁ p₂ : OnePoint F} (hne : p₁ ≠ p₂) (hp₁ : M • p₁ = p₁) (hp₂ : M • p₂ = p₂)
    {ℓ : ℕ} (hℓ : ℓ ∈ (MulAction.toPerm M : Equiv.Perm (OnePoint F)).cycleType) :
    ℓ ∣ Fintype.card F - 1 := by
  classical
  have h3 : ∃ p₃ : OnePoint F, p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    have hcard : 3 ≤ Fintype.card (OnePoint F) := by
      have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      change 3 ≤ Fintype.card (Option F)
      rw [Fintype.card_option]
      omega
    have hlt : ({p₁, p₂} : Finset (OnePoint F)).card <
        (Finset.univ : Finset (OnePoint F)).card := by
      calc ({p₁, p₂} : Finset (OnePoint F)).card ≤ 2 := Finset.card_insert_le _ _
        _ < 3 := by omega
        _ ≤ Fintype.card (OnePoint F) := hcard
        _ = (Finset.univ : Finset (OnePoint F)).card := (Finset.card_univ).symm
    obtain ⟨p₃, -, hp₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp₃
    exact ⟨p₃, Ne.symm hp₃.1, Ne.symm hp₃.2⟩
  obtain ⟨p₃, hp13, hp23⟩ := h3
  obtain ⟨K, hK₁, -, hK₂⟩ := exists_pgl_smul_eq_zero_one_infty hp13 hne hp23.symm
  let D : PGL(2, F) := K * M * K⁻¹
  have hD0 : D • ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) := by
    simp [D, mul_smul, ← hK₁, inv_smul_smul, hp₁]
  have hDinf : D • (OnePoint.infty : OnePoint F) = OnePoint.infty := by
    simp [D, mul_smul, ← hK₂, inv_smul_smul, hp₂]
  let Dsub : fixingSubgroup PGL(2, F) {((0 : F) : OnePoint F), OnePoint.infty} :=
    ⟨D, by
      simp only [mem_fixingSubgroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq]
      exact ⟨hD0, hDinf⟩⟩
  let u : Fˣ := pglFixingZeroInftyEquiv Dsub
  have hu_pow : u ^ (Fintype.card F - 1) = 1 := by
    rw [← Fintype.card_units]
    exact pow_card_eq_one
  have hD_pow : D ^ (Fintype.card F - 1) = 1 := by
    have hD_eq : D = (pglFixingZeroInftyEquiv.symm u : PGL(2, F)) :=
      congrArg Subtype.val (pglFixingZeroInftyEquiv.symm_apply_apply Dsub).symm
    rw [hD_eq]
    have hpow : (pglFixingZeroInftyEquiv.symm u : PGL(2, F)) ^ (Fintype.card F - 1) =
        (pglFixingZeroInftyEquiv.symm (u ^ (Fintype.card F - 1)) : PGL(2, F)) := by
      rw [map_pow, Subgroup.coe_pow]
    rw [hpow, hu_pow, map_one, OneMemClass.coe_one]
  have hM_pow : M ^ (Fintype.card F - 1) = 1 := by
    have hconj_pow : K * M ^ (Fintype.card F - 1) * K⁻¹ = 1 := by
      rw [← conj_pow, ← hD_pow]
    calc M ^ (Fintype.card F - 1)
        = K⁻¹ * (K * M ^ (Fintype.card F - 1) * K⁻¹) * K := by group
      _ = K⁻¹ * 1 * K := by rw [hconj_pow]
      _ = 1 := by simp
  have hperm_pow : (MulAction.toPerm M : Equiv.Perm (OnePoint F)) ^ (Fintype.card F - 1) = 1 := by
    rw [← MulAction.coe_toPermHom, ← map_pow, hM_pow, map_one]
  exact (Equiv.Perm.dvd_of_mem_cycleType hℓ).trans (orderOf_dvd_of_pow_eq_one hperm_pow)

end PGLSharp

end PaperLib.OnePoint

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section PrimePowerCodes

@[instance_reducible]
private def instMulActionAffineSelf (F : Type*) [Field F] : MulAction (F ≃ᵃ[F] F) F where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] instMulActionAffineSelf

@[instance_reducible]
private noncomputable def fintypeGaloisField (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    Fintype (GaloisField p k) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
    rw [GaloisField.card p k hk]
    exact pow_ne_zero k (Fact.out : p.Prime).ne_zero))

private theorem maxHammingCodeSize_primePow_sub_one_aux {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (hcard : Fintype.card F = p ^ k) :
    maxHammingCodeSize (p ^ k) (p ^ k - 1) = p ^ k * (p ^ k - 1) := by
  classical
  have : Finite (F ≃ᵃ[F] F) :=
    Finite.of_injective AffineEquiv.toEquiv AffineEquiv.toEquiv_injective
  have hsharp : PaperLib.MulAction.IsSharplyMultiplyTransitive (F ≃ᵃ[F] F) F 2 := by
    intro f₁ f₂
    have h01 : f₁ 0 ≠ f₁ 1 := f₁.injective.ne (by decide)
    have h01' : f₂ 0 ≠ f₂ 1 := f₂.injective.ne (by decide)
    let a : F := (f₂ 1 - f₂ 0) / (f₁ 1 - f₁ 0)
    have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr h01'.symm) (sub_ne_zero.mpr h01.symm)
    let b : F := f₂ 0 - a * f₁ 0
    let g : F ≃ᵃ[F] F :=
      AffineEquiv.constVAdd F F b * AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 a ha)
    have hg_apply (x : F) : g x = a * x + b := by
      simp [g, AffineEquiv.coe_mul, AffineMap.homothety_apply, mul_comm, add_comm]
    refine ⟨g, fun i ↦ ?_, fun g' hg' ↦ ?_⟩
    · fin_cases i
      · change g (f₁ 0) = f₂ 0
        simp [hg_apply, b]
      · change g (f₁ 1) = f₂ 1
        have hd : f₁ 1 - f₁ 0 ≠ 0 := sub_ne_zero.mpr h01.symm
        simp only [hg_apply, a, b]
        field_simp
        ring
    · have h0 : g' (f₁ 0) = f₂ 0 := hg' 0
      have h1 : g' (f₁ 1) = f₂ 1 := hg' 1
      ext x
      rw [AffineEquiv.apply_eq_linear_one_mul_add g' x, hg_apply]
      have ha' : g'.linear 1 = a := by
        have e0 := AffineEquiv.apply_eq_linear_one_mul_add g' (f₁ 0)
        have e1 := AffineEquiv.apply_eq_linear_one_mul_add g' (f₁ 1)
        rw [h0] at e0
        rw [h1] at e1
        have hsub : f₂ 1 - f₂ 0 = g'.linear 1 * (f₁ 1 - f₁ 0) := by
          rw [e1, e0]
          ring
        exact eq_div_of_mul_eq (sub_ne_zero.mpr h01.symm) hsub.symm
      have hb : g' 0 = b := by
        have e0 := AffineEquiv.apply_eq_linear_one_mul_add g' (f₁ 0)
        rw [h0, ha'] at e0
        dsimp only [b]
        linear_combination -e0
      rw [ha', hb]
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have h2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hres := maxHammingCodeSize_eq_of_isSharplyMultiplyTransitive
    (G := F ≃ᵃ[F] F) (α := F) (k := 2) (by omega) (by omega) hsharp
  have hmul := hsharp.natCard_mul_factorial (by omega)
  rw [hcard] at hres hmul
  have hsub : p ^ k - 2 + 1 = p ^ k - 1 := by omega
  rw [hsub] at hres
  have hcardG : (p ^ k).factorial / (p ^ k - 2).factorial = Nat.card (F ≃ᵃ[F] F) :=
    Nat.div_eq_of_eq_mul_left (Nat.factorial_pos _) hmul.symm
  rw [hres, hcardG, PaperLib.AffineEquiv.Semilinear.natCard_affineEquiv_eq, hcard]

/-- For every prime power $q$, $M(q, q - 1) = q(q - 1)$
(attained by $\mathrm{AGL}(1, \mathbb{F}_q)$). -/
theorem maxHammingCodeSize_primePow_sub_one {q : ℕ} (hq : IsPrimePow q) :
    maxHammingCodeSize q (q - 1) = q * (q - 1) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  have : Fact p.Prime := ⟨hp'⟩
  exact @maxHammingCodeSize_primePow_sub_one_aux (GaloisField p k) _
    (fintypeGaloisField p k hk.ne') p k hp' hk
    (by
      rw [← @Nat.card_eq_fintype_card _ (fintypeGaloisField p k hk.ne'),
        GaloisField.card p k hk.ne'])

private theorem maxHammingCodeSize_primePow_add_one_aux {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (hcard : Fintype.card F = p ^ k) :
    maxHammingCodeSize (p ^ k + 1) (p ^ k - 1) = (p ^ k + 1) * p ^ k * (p ^ k - 1) := by
  classical
  have : Finite PGL(2, F) := Quotient.finite _
  have hcard1 : Fintype.card (OnePoint F) = p ^ k + 1 := by
    change Fintype.card (Option F) = p ^ k + 1
    rw [Fintype.card_option, hcard]
  have h2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hres := maxHammingCodeSize_eq_of_isSharplyMultiplyTransitive
    (G := PGL(2, F)) (α := OnePoint F) (k := 3) (by omega) (by omega)
    PaperLib.OnePoint.isSharplyMultiplyTransitive_pgl
  have hmul :=
    PaperLib.OnePoint.isSharplyMultiplyTransitive_pgl (F := F).natCard_mul_factorial (by omega)
  rw [hcard1] at hres hmul
  have hsub : p ^ k + 1 - 3 + 1 = p ^ k - 1 := by omega
  rw [hsub] at hres
  have hcardG : (p ^ k + 1).factorial / (p ^ k + 1 - 3).factorial = Nat.card PGL(2, F) :=
    Nat.div_eq_of_eq_mul_left (Nat.factorial_pos _) hmul.symm
  rw [hres, hcardG, PaperLib.OnePoint.natCard_pgl_eq, hcard]

/-- For every prime power $q$, $M(q + 1, q - 1) = (q + 1)q(q - 1)$ (attained by
$\mathrm{PGL}(2, \mathbb{F}_q)$). -/
theorem maxHammingCodeSize_primePow_add_one {q : ℕ} (hq : IsPrimePow q) :
    maxHammingCodeSize (q + 1) (q - 1) = (q + 1) * q * (q - 1) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  have : Fact p.Prime := ⟨hp'⟩
  exact @maxHammingCodeSize_primePow_add_one_aux (GaloisField p k) _
    (fintypeGaloisField p k hk.ne') p k hp' hk
    (by
      rw [← @Nat.card_eq_fintype_card _ (fintypeGaloisField p k hk.ne'),
        GaloisField.card p k hk.ne'])

end PrimePowerCodes

end PaperLib.Equiv.Perm

namespace PaperLib.Nat

/-- The largest proper divisor $k^*$ of an integer $k \ge 2$, equal to $k / p_{\min}(k)$
(totalized as $k / p_{\min}(k)$ for all $k \in \mathbb{N}$). -/
def largestProperDivisor (k : ℕ) : ℕ :=
  k / k.minFac

/-- Unfolding equation for `PaperLib.Nat.largestProperDivisor`. -/
theorem largestProperDivisor_def (k : ℕ) :
    largestProperDivisor k = k / k.minFac := by
  rfl

/-- For every $k \in \mathbb{N}$, `largestProperDivisor k` divides $k$. -/
theorem largestProperDivisor_dvd (k : ℕ) :
    largestProperDivisor k ∣ k :=
  Nat.div_dvd_of_dvd (Nat.minFac_dvd k)

/-- For $k \ge 2$, the largest proper divisor of $k$ is at least $1$. -/
theorem one_le_largestProperDivisor {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ largestProperDivisor k := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : k.minFac ≤ k := Nat.minFac_le (by omega)
  exact Nat.div_pos hle hp.pos

/-- For $k \ge 2$, the largest proper divisor of $k$ is strictly less than $k$. -/
theorem largestProperDivisor_lt {k : ℕ} (hk : 2 ≤ k) :
    largestProperDivisor k < k := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  exact Nat.div_lt_self (by omega) hp.one_lt

/-- Every proper divisor $d < k$ of an integer $k \ge 2$ is at most `largestProperDivisor k`. -/
theorem dvd_largestProperDivisor {k d : ℕ} (hk : 2 ≤ k) (hd_dvd : d ∣ k) (hd_lt : d < k) :
    d ≤ largestProperDivisor k := by
  obtain ⟨m, rfl⟩ := hd_dvd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hd_lt
  have hm1 : m ≠ 1 := by rintro rfl; simp at hd_lt
  have hmin : (d * m).minFac ≤ m :=
    Nat.minFac_le_of_dvd (by omega) (dvd_mul_left m d)
  have hp : (d * m).minFac.Prime := Nat.minFac_prime (by omega)
  rw [largestProperDivisor_def]
  exact (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.mul_le_mul_left d hmin)

end PaperLib.Nat

namespace PaperLib.FiniteField

section ChuColbournDukes

/-- Every ring automorphism of a field $F$ equipped with a $\mathbb{Z}/p\mathbb{Z}$-algebra
structure is $\mathbb{Z}/p\mathbb{Z}$-linear, yielding a group isomorphism
$(F \simeq+* F) \simeq^* (F \simeqₐ[\mathbb{Z}/p\mathbb{Z}] F)$. -/
def ringEquivMulEquivAlgEquiv' (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] :
    (F ≃+* F) ≃* (F ≃ₐ[ZMod p] F) where
  toFun φ :=
    { φ with
      commutes' := fun r ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
        simp }
  invFun φ := φ.toRingEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem charP_of_card_eq_primePow {p k : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] (hcard : Fintype.card F = p ^ k) : CharP F p := by
  obtain ⟨q, hq⟩ := CharP.exists F
  have hq_ne : q ≠ 0 := by
    rintro rfl
    exact CharP.char_ne_zero_of_finite F 0 rfl
  have hqp : q.Prime := (CharP.char_is_prime_or_zero F q).resolve_right hq_ne
  have hdvd : q ∣ p ^ k := by
    rw [← hcard]
    exact (CharP.cast_eq_zero_iff F q (Fintype.card F)).mp (by simp)
  have hp : Nat.Prime p := Fact.out
  have hq_eq : q = p := by
    have hd : q ∣ p := hqp.dvd_of_dvd_pow hdvd
    exact ((Nat.Prime.dvd_iff_eq hp hqp.ne_one).mp hd).symm
  rwa [hq_eq] at hq

private theorem finrank_zmod_eq_of_card {p k : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ k) :
    Module.finrank (ZMod p) F = k := by
  have hm := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  rw [ZMod.card, hcard] at hm
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hm.symm

/-- The ring automorphism group of a finite field $F$ of cardinality $p^k$ has cardinality $k$. -/
theorem card_ringEquiv_eq {p k : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ k) :
    Nat.card (F ≃+* F) = k := by
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    rw [hcard] at h1
    simp at h1
  have hchar : CharP F p := charP_of_card_eq_primePow hcard
  let hAlg : Algebra (ZMod p) F := ZMod.algebra F p
  have hfin : Module.finrank (ZMod p) F = k := finrank_zmod_eq_of_card hcard
  have hpn_gt : 1 < p ^ k := Nat.one_lt_pow hk_ne (Fact.out : p.Prime).one_lt
  have hsplit : Polynomial.IsSplittingField (ZMod p) F
      (Polynomial.X ^ p ^ k - Polynomial.X) := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.splits_iff_card_roots, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.natDegree_X_pow_sub_X hpn_gt,
        ← hcard, FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def, Finset.card_univ]
    · rw [eq_top_iff]
      intro x _
      apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet]
      refine ⟨Polynomial.X_pow_sub_X_ne_zero hpn_gt, ?_⟩
      simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X, sub_eq_zero]
      rw [← hcard]
      exact FiniteField.pow_card x
  have hgal : IsGalois (ZMod p) F := IsGalois.of_separable_splitting_field
    (galois_poly_separable p (p ^ k) (dvd_pow_self p hk_ne))
  rw [Nat.card_congr (ringEquivMulEquivAlgEquiv' p F).toEquiv, IsGalois.card_aut_eq_finrank, hfin]

/-- Every non-identity ring automorphism of a finite field $F$ of cardinality $p^k$ ($k \ge 2$)
fixes at most $p^{k^*}$ elements of $F$. -/
theorem card_fixedPoints_ringEquiv_le {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = p ^ k)
    (φ : F ≃+* F) (hφ : φ ≠ 1) :
    Nat.card (Function.fixedPoints φ) ≤ p ^ PaperLib.Nat.largestProperDivisor k := by
  classical
  have hchar : CharP F p := charP_of_card_eq_primePow hcard
  let hAlg : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ : F ≃ₐ[ZMod p] F := ringEquivMulEquivAlgEquiv' p F φ
  have hψ : ψ ≠ 1 := fun h ↦
    hφ ((ringEquivMulEquivAlgEquiv' p F).injective (h.trans (map_one _).symm))
  let L : IntermediateField (ZMod p) F := IntermediateField.fixedField (Subgroup.zpowers ψ)
  have hfix_eq : Function.fixedPoints φ = (L : Set F) := by
    ext x
    simp only [Function.mem_fixedPoints_iff, SetLike.mem_coe, L,
      IntermediateField.mem_fixedField_iff, Subgroup.mem_zpowers_iff, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine ⟨fun hx m ↦ ?_, fun hm ↦ ?_⟩
    · induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add, zpow_one, AlgEquiv.mul_apply, show ψ x = φ x from rfl, hx, ih]
      | pred n ih =>
        have hψinv : ψ⁻¹ x = x := by
          apply ψ.injective
          change ψ (ψ.symm x) = ψ x
          rw [ψ.apply_symm_apply]
          exact hx.symm
        rw [zpow_neg] at ih
        rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_neg_one, AlgEquiv.mul_apply, hψinv, ih]
    · have hm1 := hm 1
      simpa [ψ, ringEquivMulEquivAlgEquiv'] using hm1
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    apply hψ
    ext x
    have hx : x ∈ L := htop ▸ IntermediateField.mem_top
    exact hx ⟨ψ, Subgroup.mem_zpowers ψ⟩
  let d : ℕ := Module.finrank (ZMod p) L
  have hfin : Module.finrank (ZMod p) F = k := finrank_zmod_eq_of_card hcard
  have hd_dvd : d ∣ k := by
    rw [← hfin]
    exact ⟨Module.finrank L F, (Module.finrank_mul_finrank (ZMod p) L F).symm⟩
  have hd_lt : d < k := by
    rw [← hfin]
    by_contra hge
    have hle : Module.finrank (ZMod p) F ≤ Module.finrank (ZMod p) L := by omega
    have hsub_top : L.toSubalgebra.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle)
    apply hL_ne_top
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    have hx : x ∈ (⊤ : Submodule (ZMod p) F) := Submodule.mem_top
    rw [← hsub_top] at hx
    exact hx
  have hd_le : d ≤ PaperLib.Nat.largestProperDivisor k :=
    PaperLib.Nat.dvd_largestProperDivisor hk hd_dvd hd_lt
  have hL_card : Fintype.card (L : Set F) = p ^ d := by
    change Fintype.card L = p ^ d
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card]
  rw [hfix_eq, Nat.card_eq_fintype_card, hL_card]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd_le

end ChuColbournDukes

end PaperLib.FiniteField

namespace PaperLib.AffineEquiv.Semilinear

/-- **Chu–Colbourn–Dukes fixed-point bound for $\mathrm{A\Gamma L}(1, F)$**: over a finite field $F$
of cardinality $p^k$ ($k \ge 2$), every non-identity element of $\mathrm{A\Gamma L}(1, F)$ fixes
at most $p^{k^*}$ elements of $F$. -/
theorem natCard_fixedPoints_le {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = p ^ k)
    (g : PaperLib.AffineEquiv.Semilinear F) (hg : g ≠ 1) :
    Nat.card (Function.fixedPoints (MulAction.toPerm g : Equiv.Perm F)) ≤
      p ^ PaperLib.Nat.largestProperDivisor k := by
  classical
  have hkstar1 : 1 ≤ PaperLib.Nat.largestProperDivisor k :=
    PaperLib.Nat.one_le_largestProperDivisor hk
  have hp2 : 2 ≤ p ^ PaperLib.Nat.largestProperDivisor k := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ PaperLib.Nat.largestProperDivisor k :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos hkstar1
  by_cases hle1 : Fintype.card (Function.fixedPoints (MulAction.toPerm g : Equiv.Perm F)) ≤ 1
  · rw [Nat.card_eq_fintype_card]
    omega
  push Not at hle1
  obtain ⟨x₁, x₂, hxne⟩ := Fintype.one_lt_card_iff.mp hle1
  have hx₁ : g • (x₁ : F) = x₁ := x₁.property
  have hx₂ : g • (x₂ : F) = x₂ := x₂.property
  have hx12 : (x₁ : F) ≠ x₂ := Subtype.coe_ne_coe.mpr hxne
  let t : F ≃ᵃ[F] F :=
    _root_.AffineEquiv.constVAdd F F (x₁ : F) *
      _root_.AffineEquiv.homothetyUnitsMulHom 0
        (Units.mk0 ((x₂ : F) - (x₁ : F)) (sub_ne_zero.mpr hx12.symm))
  have ht0 : t 0 = x₁ := by simp [t]
  have ht1 : t 1 = x₂ := by simp [t, AffineMap.homothety_apply]
  let inlT : PaperLib.AffineEquiv.Semilinear F := SemidirectProduct.inl t
  let g' : PaperLib.AffineEquiv.Semilinear F := inlT⁻¹ * g * inlT
  have hg'ne : g' ≠ 1 := by
    intro h1
    apply hg
    have hconj : g = inlT * g' * inlT⁻¹ := by
      simp [g', mul_assoc]
    rw [hconj, h1]
    simp
  have hg'0 : g' • (0 : F) = 0 := by
    have hinl : inlT • (0 : F) = x₁ := ht0
    have hinl_inv : inlT⁻¹ • (x₁ : F) = 0 := by
      rw [inv_smul_eq_iff]
      exact hinl.symm
    calc g' • (0 : F)
        = inlT⁻¹ • (g • (inlT • (0 : F))) := by
          simp [g', mul_smul]
      _ = inlT⁻¹ • (g • (x₁ : F)) := by rw [hinl]
      _ = inlT⁻¹ • (x₁ : F) := by rw [hx₁]
      _ = 0 := hinl_inv
  have hg'1 : g' • (1 : F) = 1 := by
    have hinl : inlT • (1 : F) = x₂ := ht1
    have hinl_inv : inlT⁻¹ • (x₂ : F) = 1 := by
      rw [inv_smul_eq_iff]
      exact hinl.symm
    calc g' • (1 : F)
        = inlT⁻¹ • (g • (inlT • (1 : F))) := by
          simp [g', mul_smul]
      _ = inlT⁻¹ • (g • (x₂ : F)) := by rw [hinl]
      _ = inlT⁻¹ • (x₂ : F) := by rw [hx₂]
      _ = 1 := hinl_inv
  have hleft_one : g'.left = 1 := by
    have hb : g'.left 0 = 0 := by simpa [smul_def] using hg'0
    have ha : g'.left.linear 1 = 1 := by
      have e1 := _root_.AffineEquiv.apply_eq_linear_one_mul_add g'.left 1
      have h1' : g'.left 1 = 1 := by simpa [smul_def] using hg'1
      rw [h1', hb, mul_one, add_zero] at e1
      exact e1.symm
    ext x
    rw [_root_.AffineEquiv.apply_eq_linear_one_mul_add g'.left x, ha, hb, one_mul, add_zero,
      _root_.AffineEquiv.coe_one, id_eq]
  have hright_ne : g'.right ≠ 1 := by
    intro hr
    apply hg'ne
    ext <;> simp [hleft_one, hr]
  have hcard_eq : Nat.card (Function.fixedPoints (MulAction.toPerm g : Equiv.Perm F)) =
      Nat.card (Function.fixedPoints (MulAction.toPerm g' : Equiv.Perm F)) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨t.symm x, ?_⟩
        invFun := fun y ↦ ⟨t y, ?_⟩
        left_inv := fun x ↦ Subtype.ext (t.apply_symm_apply x)
        right_inv := fun y ↦ Subtype.ext (t.symm_apply_apply y) }
    · have hx : g • (x : F) = x := x.property
      have hinl : inlT • t.symm (x : F) = (x : F) := t.apply_symm_apply (x : F)
      have hinl_inv : inlT⁻¹ • (x : F) = t.symm (x : F) := by
        rw [inv_smul_eq_iff]
        exact hinl.symm
      change g' • t.symm (x : F) = t.symm (x : F)
      calc g' • t.symm (x : F)
          = inlT⁻¹ • (g • (inlT • t.symm (x : F))) := by
            simp [g', mul_smul]
        _ = inlT⁻¹ • (g • (x : F)) := by rw [hinl]
        _ = inlT⁻¹ • (x : F) := by rw [hx]
        _ = t.symm (x : F) := hinl_inv
    · have hy : g' • (y : F) = y := y.property
      have hinl : inlT • (y : F) = t (y : F) := by simp [inlT, smul_def]
      have hact : g • t (y : F) = t (g' • (y : F)) := by
        calc g • t (y : F)
            = (inlT * g' * inlT⁻¹) • (inlT • (y : F)) := by
              simp [g', mul_assoc, hinl]
          _ = inlT • (g' • (y : F)) := by
              rw [mul_smul, mul_smul, inv_smul_smul]
          _ = t (g' • (y : F)) := by simp [inlT, smul_def]
      change g • t (y : F) = t (y : F)
      rw [hact, hy]
  have hfix_g' : Function.fixedPoints (MulAction.toPerm g' : Equiv.Perm F) =
      Function.fixedPoints g'.right := by
    ext x
    change g' • x = x ↔ g'.right x = x
    simp [smul_def, hleft_one]
  rw [hcard_eq, hfix_g']
  exact PaperLib.FiniteField.card_fixedPoints_ringEquiv_le hk hcard g'.right hright_ne

private theorem card_le_maxHammingCodeSize_aux {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hcard : Fintype.card F = p ^ k) :
    k * p ^ k * (p ^ k - 1) ≤
      PaperLib.Equiv.Perm.maxHammingCodeSize (p ^ k)
        (p ^ k - p ^ PaperLib.Nat.largestProperDivisor k) := by
  classical
  have : Finite (F ≃ᵃ[F] F) :=
    Finite.of_injective _root_.AffineEquiv.toEquiv _root_.AffineEquiv.toEquiv_injective
  have : Finite (F ≃+* F) :=
    Finite.of_injective RingEquiv.toEquiv fun f g h ↦ RingEquiv.ext (Equiv.congr_fun h)
  have : Finite (PaperLib.AffineEquiv.Semilinear F) :=
    Finite.of_equiv ((F ≃ᵃ[F] F) × (F ≃+* F))
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun g ↦ ⟨g.1, g.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have : FaithfulSMul (PaperLib.AffineEquiv.Semilinear F) F :=
    PaperLib.AffineEquiv.Semilinear.faithfulSMul
  have hkstar1 : 1 ≤ PaperLib.Nat.largestProperDivisor k :=
    PaperLib.Nat.one_le_largestProperDivisor hk
  have hkstar_lt : PaperLib.Nat.largestProperDivisor k < k :=
    PaperLib.Nat.largestProperDivisor_lt hk
  have hpk_le : p ^ PaperLib.Nat.largestProperDivisor k + 1 ≤ p ^ k :=
    Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hkstar_lt
  have hbound := PaperLib.Equiv.Perm.card_le_maxHammingCodeSize_of_fixedPoints_le
    (G := PaperLib.AffineEquiv.Semilinear F) (α := F)
    (k := p ^ PaperLib.Nat.largestProperDivisor k + 1)
    (by omega) (by rw [hcard]; omega)
    (fun g hg ↦ by
      simpa using natCard_fixedPoints_le hk hcard g hg)
  rw [hcard, Nat.add_sub_add_right, natCard_eq, PaperLib.FiniteField.card_ringEquiv_eq hcard, hcard]
    at hbound
  linarith

/-- **Chu–Colbourn–Dukes code-size lower bound**: for $q = p^k$ with $p$ prime and $k \ge 2$,
$M(q, q - p^{k^*}) \ge kq(q - 1)$. -/
theorem card_le_maxHammingCodeSize {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    k * p ^ k * (p ^ k - 1) ≤
      PaperLib.Equiv.Perm.maxHammingCodeSize (p ^ k)
        (p ^ k - p ^ PaperLib.Nat.largestProperDivisor k) := by
  let instFin : Fintype (GaloisField p k) :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
      rw [GaloisField.card p k (by omega)]
      exact pow_ne_zero k (Fact.out : p.Prime).ne_zero))
  exact @card_le_maxHammingCodeSize_aux (GaloisField p k) _ instFin p k _ hk
    (by rw [← @Nat.card_eq_fintype_card _ instFin, GaloisField.card p k (by omega)])

end PaperLib.AffineEquiv.Semilinear

namespace PaperLib.Matrix.ProjGenLinGroup.Semilinear

/-- **Bereg–Morales–Sudborough fixed-point bound for $\mathrm{P\Gamma L}(2, F)$**: over a finite
field $F$ of cardinality $p^k$ ($k \ge 2$), every non-identity element of
$\mathrm{P\Gamma L}(2, F)$ fixes at most $p^{k^*} + 1$ points of `OnePoint F`. -/
theorem natCard_fixedPoints_le {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hcard : Fintype.card F = p ^ k)
    (h : PaperLib.Matrix.ProjGenLinGroup.Semilinear F) (hh : h ≠ 1) :
    Nat.card (Function.fixedPoints (MulAction.toPerm h : Equiv.Perm (OnePoint F))) ≤
      p ^ PaperLib.Nat.largestProperDivisor k + 1 := by
  classical
  have hkstar1 : 1 ≤ PaperLib.Nat.largestProperDivisor k :=
    PaperLib.Nat.one_le_largestProperDivisor hk
  have hp2 : 2 ≤ p ^ PaperLib.Nat.largestProperDivisor k := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ PaperLib.Nat.largestProperDivisor k :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos hkstar1
  by_cases hle2 :
      Fintype.card (Function.fixedPoints (MulAction.toPerm h : Equiv.Perm (OnePoint F))) ≤ 2
  · rw [Nat.card_eq_fintype_card]
    omega
  push Not at hle2
  obtain ⟨s, -, hs_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hle2)
  have h1 : 0 < s.card := by omega
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (s.erase y₁).card := by rw [Finset.card_erase_of_mem hy₁]; omega
  obtain ⟨y₂, hy₂'⟩ := Finset.card_pos.mp h2
  have hy₂ : y₂ ∈ s := Finset.mem_of_mem_erase hy₂'
  have hy12 : y₁ ≠ y₂ := (Finset.ne_of_mem_erase hy₂').symm
  have h3 : 0 < ((s.erase y₁).erase y₂).card := by
    rw [Finset.card_erase_of_mem hy₂', Finset.card_erase_of_mem hy₁]; omega
  obtain ⟨y₃, hy₃''⟩ := Finset.card_pos.mp h3
  have hy₃' : y₃ ∈ s.erase y₁ := Finset.mem_of_mem_erase hy₃''
  have hy₃ : y₃ ∈ s := Finset.mem_of_mem_erase hy₃'
  have hy23 : y₂ ≠ y₃ := (Finset.ne_of_mem_erase hy₃'').symm
  have hy13 : y₁ ≠ y₃ := (Finset.ne_of_mem_erase hy₃').symm
  have hfix₁ : h • (y₁ : OnePoint F) = y₁ := y₁.property
  have hfix₂ : h • (y₂ : OnePoint F) = y₂ := y₂.property
  have hfix₃ : h • (y₃ : OnePoint F) = y₃ := y₃.property
  obtain ⟨K, hK0, hK1, hKinf⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
    (Subtype.coe_ne_coe.mpr hy12) (Subtype.coe_ne_coe.mpr hy13) (Subtype.coe_ne_coe.mpr hy23)
  let inlK : PaperLib.Matrix.ProjGenLinGroup.Semilinear F := SemidirectProduct.inl K
  have hinlK_smul (x : OnePoint F) : inlK • x = K • x := by
    rw [smul_def]
    change K • onePointMap (1 : F ≃+* F) x = K • x
    rw [onePointMap_one, Equiv.refl_apply]
  let h' : PaperLib.Matrix.ProjGenLinGroup.Semilinear F := inlK * h * inlK⁻¹
  have hh'ne : h' ≠ 1 := by
    intro h1
    apply hh
    have hconj : h = inlK⁻¹ * h' * inlK := by
      simp [h', mul_assoc]
    rw [hconj, h1]
    simp
  have hh'0 : h' • ((0 : F) : OnePoint F) = (0 : F) := by
    have hinl : inlK • (y₁ : OnePoint F) = ((0 : F) : OnePoint F) :=
      (hinlK_smul y₁).trans hK0
    calc h' • ((0 : F) : OnePoint F)
        = (inlK * h * inlK⁻¹) • (inlK • (y₁ : OnePoint F)) := by rw [hinl]
      _ = inlK • (h • (y₁ : OnePoint F)) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = inlK • (y₁ : OnePoint F) := by rw [hfix₁]
      _ = ((0 : F) : OnePoint F) := hinl
  have hh'1 : h' • ((1 : F) : OnePoint F) = (1 : F) := by
    have hinl : inlK • (y₂ : OnePoint F) = ((1 : F) : OnePoint F) :=
      (hinlK_smul y₂).trans hK1
    calc h' • ((1 : F) : OnePoint F)
        = (inlK * h * inlK⁻¹) • (inlK • (y₂ : OnePoint F)) := by rw [hinl]
      _ = inlK • (h • (y₂ : OnePoint F)) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = inlK • (y₂ : OnePoint F) := by rw [hfix₂]
      _ = ((1 : F) : OnePoint F) := hinl
  have hh'inf : h' • (OnePoint.infty : OnePoint F) = OnePoint.infty := by
    have hinl : inlK • (y₃ : OnePoint F) = (OnePoint.infty : OnePoint F) :=
      (hinlK_smul y₃).trans hKinf
    calc h' • (OnePoint.infty : OnePoint F)
        = (inlK * h * inlK⁻¹) • (inlK • (y₃ : OnePoint F)) := by rw [hinl]
      _ = inlK • (h • (y₃ : OnePoint F)) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = inlK • (y₃ : OnePoint F) := by rw [hfix₃]
      _ = (OnePoint.infty : OnePoint F) := hinl
  have hleft_one : h'.left = 1 := by
    refine (_root_.OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
      (by simp : ((0 : F) : OnePoint F) ≠ (1 : F))
      (by simp : ((0 : F) : OnePoint F) ≠ OnePoint.infty)
      (by simp : ((1 : F) : OnePoint F) ≠ OnePoint.infty)).unique
      ⟨?_, ?_, ?_⟩ ⟨by simp, by simp, by simp⟩
    · simpa [smul_def] using hh'0
    · simpa [smul_def] using hh'1
    · simpa [smul_def] using hh'inf
  have hright_ne : h'.right ≠ 1 := by
    intro hr
    apply hh'ne
    ext <;> simp [hleft_one, hr]
  have hcard_eq :
      Nat.card (Function.fixedPoints (MulAction.toPerm h : Equiv.Perm (OnePoint F))) =
        Nat.card (Function.fixedPoints (MulAction.toPerm h' : Equiv.Perm (OnePoint F))) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨K • (x : OnePoint F), ?_⟩
        invFun := fun y ↦ ⟨K⁻¹ • (y : OnePoint F), ?_⟩
        left_inv := fun x ↦ Subtype.ext (inv_smul_smul K _)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul K _) }
    · have hx : h • (x : OnePoint F) = (x : OnePoint F) := x.property
      change h' • (K • (x : OnePoint F)) = K • (x : OnePoint F)
      calc h' • (K • (x : OnePoint F))
          = (inlK * h * inlK⁻¹) • (inlK • (x : OnePoint F)) := by rw [hinlK_smul]
        _ = inlK • (h • (x : OnePoint F)) := by rw [mul_smul, mul_smul, inv_smul_smul]
        _ = inlK • (x : OnePoint F) := by rw [hx]
        _ = K • (x : OnePoint F) := hinlK_smul _
    · have hy : h' • (y : OnePoint F) = (y : OnePoint F) := y.property
      have hact : h • (K⁻¹ • (y : OnePoint F)) = K⁻¹ • (h' • (y : OnePoint F)) := by
        calc h • (K⁻¹ • (y : OnePoint F))
            = inlK⁻¹ • ((inlK * h * inlK⁻¹) • (inlK • (K⁻¹ • (y : OnePoint F)))) := by
              rw [mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
          _ = inlK⁻¹ • (inlK • (K⁻¹ • (h' • (y : OnePoint F)))) := by
              rw [(hinlK_smul (K⁻¹ • (y : OnePoint F))).trans (smul_inv_smul K _),
                (hinlK_smul (K⁻¹ • (h' • (y : OnePoint F)))).trans (smul_inv_smul K _)]
          _ = K⁻¹ • (h' • (y : OnePoint F)) := inv_smul_smul inlK _
      change h • (K⁻¹ • (y : OnePoint F)) = K⁻¹ • (y : OnePoint F)
      rw [hact, hy]
  let e : Option (Function.fixedPoints h'.right) ≃
      Function.fixedPoints (MulAction.toPerm h' : Equiv.Perm (OnePoint F)) :=
    { toFun
        | none => ⟨OnePoint.infty, by
            rw [Function.mem_fixedPoints_iff, MulAction.toPerm_apply, smul_def, hleft_one,
              one_smul, onePointMap_infty]⟩
        | some ⟨z, hz⟩ => ⟨(z : OnePoint F), by
            rw [Function.mem_fixedPoints_iff, MulAction.toPerm_apply, smul_def, hleft_one,
              one_smul, onePointMap_coe, _root_.OnePoint.coe_eq_coe]
            exact hz⟩
      invFun := fun ⟨x, hx⟩ ↦
        match (x : Option F), hx with
        | none, _ => none
        | some z, hz => some ⟨z, by
            change ((z : OnePoint F) ∈
              Function.fixedPoints (MulAction.toPerm h' : Equiv.Perm (OnePoint F))) at hz
            rw [Function.mem_fixedPoints_iff, MulAction.toPerm_apply, smul_def, hleft_one,
              one_smul, onePointMap_coe, _root_.OnePoint.coe_eq_coe] at hz
            exact hz⟩
      left_inv := fun u ↦ by cases u <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl }
  rw [hcard_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]
  exact Nat.succ_le_succ
    (PaperLib.FiniteField.card_fixedPoints_ringEquiv_le hk hcard h'.right hright_ne)

private theorem card_le_maxHammingCodeSize_aux {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hcard : Fintype.card F = p ^ k) :
    k * (p ^ k + 1) * p ^ k * (p ^ k - 1) ≤
      PaperLib.Equiv.Perm.maxHammingCodeSize (p ^ k + 1)
        (p ^ k - p ^ PaperLib.Nat.largestProperDivisor k) := by
  classical
  have : Finite PGL(2, F) := Quotient.finite _
  have : Finite (F ≃+* F) :=
    Finite.of_injective RingEquiv.toEquiv fun f g h ↦ RingEquiv.ext (Equiv.congr_fun h)
  have : Finite (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) :=
    Finite.of_equiv (PGL(2, F) × (F ≃+* F))
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun h ↦ ⟨h.1, h.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have : FaithfulSMul (PaperLib.Matrix.ProjGenLinGroup.Semilinear F) (OnePoint F) :=
    PaperLib.Matrix.ProjGenLinGroup.Semilinear.faithfulSMul
  have hcard1 : Fintype.card (OnePoint F) = p ^ k + 1 := by
    change Fintype.card (Option F) = p ^ k + 1
    rw [Fintype.card_option, hcard]
  have hkstar1 : 1 ≤ PaperLib.Nat.largestProperDivisor k :=
    PaperLib.Nat.one_le_largestProperDivisor hk
  have hkstar_lt : PaperLib.Nat.largestProperDivisor k < k :=
    PaperLib.Nat.largestProperDivisor_lt hk
  have hpk_le : p ^ PaperLib.Nat.largestProperDivisor k + 1 ≤ p ^ k :=
    Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hkstar_lt
  have hbound := PaperLib.Equiv.Perm.card_le_maxHammingCodeSize_of_fixedPoints_le
    (G := PaperLib.Matrix.ProjGenLinGroup.Semilinear F)
    (α := OnePoint F)
    (k := p ^ PaperLib.Nat.largestProperDivisor k + 2)
    (by omega) (by rw [hcard1]; omega)
    (fun h hh ↦ by
      simpa using natCard_fixedPoints_le hk hcard h hh)
  rw [hcard1, PaperLib.OnePoint.natCard_pglSemilinear_eq,
    PaperLib.FiniteField.card_ringEquiv_eq hcard, hcard] at hbound
  have hsub : p ^ k + 1 + 1 - (p ^ PaperLib.Nat.largestProperDivisor k + 2) =
      p ^ k - p ^ PaperLib.Nat.largestProperDivisor k := by omega
  rw [hsub] at hbound
  linarith

/-- **Bereg–Morales–Sudborough code-size lower bound**: for $q = p^k$ with $p$ prime and $k \ge 2$,
$M(q + 1, q - p^{k^*}) \ge k(q + 1)q(q - 1)$. -/
theorem card_le_maxHammingCodeSize {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    k * (p ^ k + 1) * p ^ k * (p ^ k - 1) ≤
      PaperLib.Equiv.Perm.maxHammingCodeSize (p ^ k + 1)
        (p ^ k - p ^ PaperLib.Nat.largestProperDivisor k) := by
  let instFin : Fintype (GaloisField p k) :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
      rw [GaloisField.card p k (by omega)]
      exact pow_ne_zero k (Fact.out : p.Prime).ne_zero))
  exact @card_le_maxHammingCodeSize_aux (GaloisField p k) _ instFin p k _ hk
    (by rw [← @Nat.card_eq_fintype_card _ instFin, GaloisField.card p k (by omega)])

end PaperLib.Matrix.ProjGenLinGroup.Semilinear
