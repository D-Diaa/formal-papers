module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Basis.Basic
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.BasisUnits

import Mathlib.Tactic.Ring

/-!
# Iwahori–Matsumoto Presentation, Universal Isomorphism, and One-Dimensional Characters

This module constructs the abstract generators-and-relations Iwahori–Matsumoto presentation
`PadicGroups.AffineHeckePresentation`, proves the canonical uniqueness and presentation
isomorphism theorems for `PadicGroups.IwahoriMatsumotoBasis`, and establishes the index and sign
characters:

1. **Canonical uniqueness isomorphism**: for any two $R$-algebras $A_1, A_2$ equipped with
   `H₁ : IwahoriMatsumotoBasis R q n A₁` and `H₂ : IwahoriMatsumotoBasis R q n A₂`, the linear
   equivalence sending `H₁.basis w ↦ H₂.basis w` upgrades to an $R$-algebra isomorphism
   `PadicGroups.iwahoriBasisAlgEquiv H₁ H₂ : A₁ ≃ₐ[R] A₂`.
2. **Abstract Iwahori–Matsumoto presentation and full isomorphism**: the quotient $R$-algebra
   `PadicGroups.AffineHeckePresentation R q n` of `FreeAlgebra R (AffineHeckeGen n)` modulo the
   quadratic, shift-inversion, $\omega$-conjugation, and length-additive braid relations satisfies
   the universal lift `PadicGroups.AffineHeckePresentation.lift`, is spanned by reduced-word
   elements `wordT`, and admits a canonical $R$-algebra isomorphism
   `PadicGroups.affineHeckeToBasisAlgEquiv H : AffineHeckePresentation R q n ≃ₐ[R] A` onto every
   `IwahoriMatsumotoBasis` model (specializing unconditionally to
   `PadicGroups.affineHeckeGroupAlgebraEquiv` at $q = 1$ and
   `PadicGroups.affineHeckeRankOneEquiv` at $n = 1$).
3. **One-dimensional characters**: unified scalar characters `PadicGroups.iwahoriScalarChar`, the
   index character `PadicGroups.iwahoriIndexChar` ($T_w \mapsto q^{\ell(w)}$), the sign character
   `PadicGroups.iwahoriSignChar` ($T_w \mapsto (-1)^{\ell(w)}$), and their universal counterparts
   `PadicGroups.AffineHeckePresentation.indexChar` and
   `PadicGroups.AffineHeckePresentation.signChar`.

## Main declarations

* `PadicGroups.iwahoriBasisAlgEquiv`, `PadicGroups.iwahoriBasisAlgEquiv_basis`,
  `PadicGroups.iwahoriBasisAlgEquiv_symm`
* `PadicGroups.AffineHeckeGen`, `PadicGroups.affineHeckeGenWeyl`,
  `PadicGroups.affineHeckeGenLength`, `PadicGroups.AffineHeckeRel`,
  `PadicGroups.AffineHeckePresentation`, `PadicGroups.AffineHeckePresentation.lift`,
  `PadicGroups.AffineHeckePresentation.wordT`,
  `PadicGroups.AffineHeckePresentation.span_range_wordT`
* `PadicGroups.affineHeckeToBasisAlgHom`, `PadicGroups.affineHeckeToBasisAlgHom_surjective`,
  `PadicGroups.affineHeckeToBasisAlgEquiv`, `PadicGroups.affineHeckeGroupAlgebraEquiv`,
  `PadicGroups.affineHeckeRankOneEquiv`
* `PadicGroups.iwahoriScalarChar`, `PadicGroups.iwahoriIndexChar`, `PadicGroups.iwahoriSignChar`,
  `PadicGroups.AffineHeckePresentation.indexChar`, `PadicGroups.AffineHeckePresentation.signChar`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
-/

@[expose] public section

namespace PadicGroups

/-! ### 1. Canonical Uniqueness Isomorphism Between `IwahoriMatsumotoBasis` Models -/

section BasisUniquenessIso

variable {R : Type*} [CommRing R] {q : R} {n : ℕ}
variable {A₁ A₂ : Type*} [Ring A₁] [Algebra R A₁] [Ring A₂] [Algebra R A₂]

theorem heckePres_linearMap_map_mul_of_basis {B : Type*} [Ring B] [Algebra R B]
    (b : Module.Basis (ExtendedAffineWeyl n) R A₁) (f : A₁ →ₗ[R] B)
    (hbasis : ∀ w₁ w₂ : ExtendedAffineWeyl n, f (b w₁ * b w₂) = f (b w₁) * f (b w₂))
    (x y : A₁) : f (x * y) = f x * f y := by
  have h1 : ∀ w₁ : ExtendedAffineWeyl n, ∀ z : A₁, f (b w₁ * z) = f (b w₁) * f z := by
    intro w₁
    have heq : f.comp (LinearMap.mul R A₁ (b w₁)) =
        (LinearMap.mul R B (f (b w₁))).comp f := b.ext fun w₂ ↦ hbasis w₁ w₂
    exact fun z ↦ LinearMap.congr_fun heq z
  have heq2 : f.comp ((LinearMap.mul R A₁).flip y) =
      ((LinearMap.mul R B).flip (f y)).comp f := b.ext fun w₁ ↦ h1 w₁ y
  exact LinearMap.congr_fun heq2 x

theorem heckePres_basis_equiv_map_mul (H₁ : IwahoriMatsumotoBasis R q n A₁)
    (H₂ : IwahoriMatsumotoBasis R q n A₂) (w₁ w₂ : ExtendedAffineWeyl n) :
    H₁.basis.equiv H₂.basis (Equiv.refl _) (H₁.basis w₁ * H₁.basis w₂) =
      H₂.basis w₁ * H₂.basis w₂ := by
  set Φ : A₁ ≃ₗ[R] A₂ := H₁.basis.equiv H₂.basis (Equiv.refl _)
  have hΦ : ∀ w : ExtendedAffineWeyl n, Φ (H₁.basis w) = H₂.basis w := fun w ↦ by simp [Φ]
  suffices h : ∀ k : ℕ, ∀ x y : ExtendedAffineWeyl n, iwahoriLength x = k →
      Φ (H₁.basis x * H₁.basis y) = H₂.basis x * H₂.basis y from h (iwahoriLength w₁) w₁ w₂ rfl
  intro k
  induction k with
  | zero =>
    intro x y hx
    have hadd := heckePres_iwahoriLength_add_of_zero_left hx y
    rw [H₁.mul_of_length_add x y hadd, H₂.mul_of_length_add x y hadd, hΦ]
  | succ k ih =>
    intro x y hx
    rcases heckePres_exists_right_descent (by omega : 0 < iwahoriLength x) with
      ⟨i, hi, hdesc⟩ | ⟨hn2, hdesc⟩
    · let u := x * simpleFiniteRefl i hi
      have hxu : u * simpleFiniteRefl i hi = x := by
        dsimp [u]
        rw [mul_assoc, simpleFiniteRefl_mul_self, mul_one]
      have hlen_u : iwahoriLength u = k := by
        dsimp [u]
        omega
      have hu_add : iwahoriLength (u * simpleFiniteRefl i hi) =
          iwahoriLength u + iwahoriLength (simpleFiniteRefl i hi) := by
        rw [hxu, heckePres_iwahoriLength_simple]
        omega
      have hx1 : H₁.basis x = H₁.basis u * H₁.basis (simpleFiniteRefl i hi) :=
        (congrArg H₁.basis hxu.symm).trans (H₁.mul_of_length_add u _ hu_add).symm
      have hx2 : H₂.basis x = H₂.basis u * H₂.basis (simpleFiniteRefl i hi) :=
        (congrArg H₂.basis hxu.symm).trans (H₂.mul_of_length_add u _ hu_add).symm
      rw [hx1, hx2, mul_assoc, mul_assoc]
      rcases heckePres_iwahoriLength_simple_mul_dichotomy i hi y with hasc | hdy
      · have hsy : iwahoriLength (simpleFiniteRefl i hi * y) =
            iwahoriLength (simpleFiniteRefl i hi) + iwahoriLength y := by
          rw [heckePres_iwahoriLength_simple]
          omega
        rw [H₁.mul_of_length_add _ y hsy, H₂.mul_of_length_add _ y hsy]
        exact ih u _ hlen_u
      · rw [iwahoriBasis_simpleFiniteRefl_mul_of_descent H₁ hdy,
          iwahoriBasis_simpleFiniteRefl_mul_of_descent H₂ hdy,
          ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
          mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
          map_add, map_smul, map_smul, ih u y hlen_u, ih u _ hlen_u]
    · let u := x * affineRefl n hn2
      have hxu : u * affineRefl n hn2 = x := by
        dsimp [u]
        rw [mul_assoc, affineRefl_mul_self, mul_one]
      have hlen_u : iwahoriLength u = k := by
        dsimp [u]
        omega
      have hu_add : iwahoriLength (u * affineRefl n hn2) =
          iwahoriLength u + iwahoriLength (affineRefl n hn2) := by
        rw [hxu, heckePres_iwahoriLength_affine]
        omega
      have hx1 : H₁.basis x = H₁.basis u * H₁.basis (affineRefl n hn2) :=
        (congrArg H₁.basis hxu.symm).trans (H₁.mul_of_length_add u _ hu_add).symm
      have hx2 : H₂.basis x = H₂.basis u * H₂.basis (affineRefl n hn2) :=
        (congrArg H₂.basis hxu.symm).trans (H₂.mul_of_length_add u _ hu_add).symm
      rw [hx1, hx2, mul_assoc, mul_assoc]
      rcases heckePres_iwahoriLength_affine_mul_dichotomy hn2 y with hasc | hdy
      · have hsy : iwahoriLength (affineRefl n hn2 * y) =
            iwahoriLength (affineRefl n hn2) + iwahoriLength y := by
          rw [heckePres_iwahoriLength_affine]
          omega
        rw [H₁.mul_of_length_add _ y hsy, H₂.mul_of_length_add _ y hsy]
        exact ih u _ hlen_u
      · rw [iwahoriBasis_affineRefl_mul_of_descent H₁ hdy,
          iwahoriBasis_affineRefl_mul_of_descent H₂ hdy,
          ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
          mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
          map_add, map_smul, map_smul, ih u y hlen_u, ih u _ hlen_u]

/-- Canonical `R`-algebra isomorphism `A₁ ≃ₐ[R] A₂` between any two models of
`IwahoriMatsumotoBasis R q n`, sending `H₁.basis w ↦ H₂.basis w`. -/
noncomputable def iwahoriBasisAlgEquiv (H₁ : IwahoriMatsumotoBasis R q n A₁)
    (H₂ : IwahoriMatsumotoBasis R q n A₂) : A₁ ≃ₐ[R] A₂ :=
  AlgEquiv.ofLinearEquiv (H₁.basis.equiv H₂.basis (Equiv.refl _))
    (by rw [← H₁.basis_one, Module.Basis.equiv_apply, Equiv.refl_apply, H₂.basis_one])
    (heckePres_linearMap_map_mul_of_basis H₁.basis
      (H₁.basis.equiv H₂.basis (Equiv.refl _)).toLinearMap fun w₁ w₂ ↦ by
        change H₁.basis.equiv H₂.basis (Equiv.refl _) (H₁.basis w₁ * H₁.basis w₂) =
          H₁.basis.equiv H₂.basis (Equiv.refl _) (H₁.basis w₁) *
            H₁.basis.equiv H₂.basis (Equiv.refl _) (H₁.basis w₂)
        rw [Module.Basis.equiv_apply, Module.Basis.equiv_apply, Equiv.refl_apply, Equiv.refl_apply]
        exact heckePres_basis_equiv_map_mul H₁ H₂ w₁ w₂)

@[simp]
theorem iwahoriBasisAlgEquiv_basis (H₁ : IwahoriMatsumotoBasis R q n A₁)
    (H₂ : IwahoriMatsumotoBasis R q n A₂) (w : ExtendedAffineWeyl n) :
    iwahoriBasisAlgEquiv H₁ H₂ (H₁.basis w) = H₂.basis w := by
  change H₁.basis.equiv H₂.basis (Equiv.refl _) (H₁.basis w) = H₂.basis w
  simp

@[simp]
theorem iwahoriBasisAlgEquiv_refl (H₁ : IwahoriMatsumotoBasis R q n A₁) :
    iwahoriBasisAlgEquiv H₁ H₁ = AlgEquiv.refl := by
  apply AlgEquiv.toLinearMap_injective
  exact H₁.basis.ext fun w ↦ iwahoriBasisAlgEquiv_basis H₁ H₁ w

@[simp]
theorem iwahoriBasisAlgEquiv_symm (H₁ : IwahoriMatsumotoBasis R q n A₁)
    (H₂ : IwahoriMatsumotoBasis R q n A₂) :
    (iwahoriBasisAlgEquiv H₁ H₂).symm = iwahoriBasisAlgEquiv H₂ H₁ := by
  apply AlgEquiv.toLinearMap_injective
  refine H₂.basis.ext fun w ↦ ?_
  apply (iwahoriBasisAlgEquiv H₁ H₂).injective
  change iwahoriBasisAlgEquiv H₁ H₂ ((iwahoriBasisAlgEquiv H₁ H₂).symm (H₂.basis w)) =
    iwahoriBasisAlgEquiv H₁ H₂ (iwahoriBasisAlgEquiv H₂ H₁ (H₂.basis w))
  rw [AlgEquiv.apply_symm_apply, iwahoriBasisAlgEquiv_basis, iwahoriBasisAlgEquiv_basis]

end BasisUniquenessIso

/-! ### 2. Abstract Generators-and-Relations Presentation `AffineHeckePresentation` -/

/-- Generators of the affine Iwahori–Hecke presentation of $\mathrm{GL}_n$: finite simple
reflections `s_i` (`i + 1 < n`), the affine reflection `s_0` (`2 ≤ n`), and the length-zero shift
`ω, ω⁻¹` (`1 ≤ n`). -/
inductive AffineHeckeGen (n : ℕ) : Type
  | simple (i : Fin n) (hi : i.val + 1 < n) : AffineHeckeGen n
  | affine (hn : 2 ≤ n) : AffineHeckeGen n
  | omega (hn : 1 ≤ n) : AffineHeckeGen n
  | omegaInv (hn : 1 ≤ n) : AffineHeckeGen n
  deriving DecidableEq

/-- Canonical extended affine Weyl group element represented by a generator `AffineHeckeGen n`. -/
def affineHeckeGenWeyl {n : ℕ} : AffineHeckeGen n → ExtendedAffineWeyl n
  | .simple i hi => simpleFiniteRefl i hi
  | .affine hn => affineRefl n hn
  | .omega hn => @omegaShift n ⟨by omega⟩
  | .omegaInv hn => (@omegaShift n ⟨by omega⟩)⁻¹

/-- Elementary length weight (`1` on reflections, `0` on `ω, ω⁻¹`) of `AffineHeckeGen n`. -/
def affineHeckeGenLength {n : ℕ} : AffineHeckeGen n → ℕ
  | .simple _ _ => 1
  | .affine _ => 1
  | .omega _ => 0
  | .omegaInv _ => 0

@[simp]
theorem iwahoriLength_affineHeckeGenWeyl {n : ℕ} (g : AffineHeckeGen n) :
    iwahoriLength (affineHeckeGenWeyl g) = affineHeckeGenLength g := by
  cases g with
  | simple i hi => exact heckePres_iwahoriLength_simple i hi
  | affine hn => exact heckePres_iwahoriLength_affine hn
  | omega hn =>
    have hnz : NeZero n := ⟨by omega⟩
    exact iwahoriLength_omegaShift n
  | omegaInv hn =>
    have hnz : NeZero n := ⟨by omega⟩
    exact (heckePres_iwahoriLength_eq_zero_iff (@omegaShift n hnz)⁻¹).mpr
      ⟨-1, (zpow_neg_one _).symm⟩

/-- Defining Iwahori–Matsumoto relations on `FreeAlgebra R (AffineHeckeGen n)`: quadratic
relations `(T_s + 1)(T_s - q) = 0`, shift inversion `T_ω T_{ω⁻¹} = 1 = T_{ω⁻¹} T_ω`, cyclic
`ω`-conjugation of simple reflections, and length-additive reduced-word braid relations. -/
inductive AffineHeckeRel (R : Type*) [CommRing R] (q : R) (n : ℕ) :
    FreeAlgebra R (AffineHeckeGen n) → FreeAlgebra R (AffineHeckeGen n) → Prop
  | quadratic_simple (i : Fin n) (hi : i.val + 1 < n) :
      AffineHeckeRel R q n
        ((FreeAlgebra.ι R (.simple i hi) + 1) *
          (FreeAlgebra.ι R (.simple i hi) - algebraMap R _ q)) 0
  | quadratic_affine (hn : 2 ≤ n) :
      AffineHeckeRel R q n
        ((FreeAlgebra.ι R (.affine hn) + 1) *
          (FreeAlgebra.ι R (.affine hn) - algebraMap R _ q)) 0
  | omega_mul_omegaInv (hn : 1 ≤ n) :
      AffineHeckeRel R q n
        (FreeAlgebra.ι R (.omega hn) * FreeAlgebra.ι R (.omegaInv hn)) 1
  | omegaInv_mul_omega (hn : 1 ≤ n) :
      AffineHeckeRel R q n
        (FreeAlgebra.ι R (.omegaInv hn) * FreeAlgebra.ι R (.omega hn)) 1
  | omega_conj_simple_zero (hn : 2 ≤ n) :
      AffineHeckeRel R q n
        (FreeAlgebra.ι R (.omega (by omega)) *
          FreeAlgebra.ι R (.simple ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn)) *
          FreeAlgebra.ι R (.omegaInv (by omega)))
        (FreeAlgebra.ι R (.affine hn))
  | omega_conj_simple_succ (i : ℕ) (hi : i + 2 < n) :
      AffineHeckeRel R q n
        (FreeAlgebra.ι R (.omega (by omega)) *
          FreeAlgebra.ι R (.simple ⟨i + 1, by omega⟩ hi) *
          FreeAlgebra.ι R (.omegaInv (by omega)))
        (FreeAlgebra.ι R (.simple ⟨i, by omega⟩ (heckePres_fin_succ_lt i hi)))
  | omega_conj_affine (hn : 2 ≤ n) :
      AffineHeckeRel R q n
        (FreeAlgebra.ι R (.omega (by omega)) *
          FreeAlgebra.ι R (.affine hn) *
          FreeAlgebra.ι R (.omegaInv (by omega)))
        (FreeAlgebra.ι R (.simple ⟨n - 2, by omega⟩ (heckePres_fin_sub_two_succ_lt hn)))
  | reduced_word_braid {L₁ L₂ : List (AffineHeckeGen n)}
      (hprod : (L₁.map affineHeckeGenWeyl).prod = (L₂.map affineHeckeGenWeyl).prod)
      (hlen₁ : iwahoriLength (L₁.map affineHeckeGenWeyl).prod = (L₁.map affineHeckeGenLength).sum)
      (hlen₂ : iwahoriLength (L₂.map affineHeckeGenWeyl).prod = (L₂.map affineHeckeGenLength).sum) :
      AffineHeckeRel R q n ((L₁.map (FreeAlgebra.ι R)).prod) ((L₂.map (FreeAlgebra.ι R)).prod)

/-- Universal generators-and-relations Iwahori–Matsumoto `R`-algebra at parameter `q ∈ R`. -/
def AffineHeckePresentation (R : Type*) [CommRing R] (q : R) (n : ℕ) : Type _ :=
  RingQuot (AffineHeckeRel R q n)

namespace AffineHeckePresentation

section Instances

variable {R : Type*} [CommRing R] {q : R} {n : ℕ}

/-- Ring structure on `AffineHeckePresentation R q n` inherited from `RingQuot`. -/
scoped instance instRing : Ring (AffineHeckePresentation R q n) :=
  inferInstanceAs (Ring (RingQuot (AffineHeckeRel R q n)))

/-- Inhabited instance on `AffineHeckePresentation R q n` with default element `0`. -/
scoped instance instInhabited : Inhabited (AffineHeckePresentation R q n) :=
  inferInstanceAs (Inhabited (RingQuot (AffineHeckeRel R q n)))

/-- Scalar `S`-algebra structure on `AffineHeckePresentation R q n` for any `[Algebra S R]`. -/
scoped instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S]
    [Algebra S R] : Algebra S (AffineHeckePresentation R q n) :=
  inferInstanceAs (Algebra S (RingQuot (AffineHeckeRel R q n)))

/-- Canonical `R`-algebra structure on `AffineHeckePresentation R q n`. -/
scoped instance instAlgebra : Algebra R (AffineHeckePresentation R q n) :=
  inferInstance

/-- Scalar-tower compatibility on `AffineHeckePresentation R q n`. -/
scoped instance instIsScalarTower {S T₀ : Type*} [CommSemiring S] [CommSemiring T₀]
    [SMul S T₀] [Algebra S R] [Algebra T₀ R] [IsScalarTower S T₀ R] :
    IsScalarTower S T₀ (AffineHeckePresentation R q n) :=
  inferInstanceAs (IsScalarTower S T₀ (RingQuot (AffineHeckeRel R q n)))

/-- Commuting scalar actions on `AffineHeckePresentation R q n`. -/
scoped instance instSMulCommClass {S T₀ : Type*} [CommSemiring S] [CommSemiring T₀]
    [Algebra S R] [Algebra T₀ R] :
    SMulCommClass S T₀ (AffineHeckePresentation R q n) :=
  inferInstanceAs (SMulCommClass S T₀ (RingQuot (AffineHeckeRel R q n)))

end Instances

section GeneratorsAndLift

variable (R : Type*) [CommRing R] (q : R) {n : ℕ}

/-- Quotient `R`-algebra map from `FreeAlgebra R (AffineHeckeGen n)` onto
`AffineHeckePresentation R q n`. -/
def mkAlgHom (n : ℕ) : FreeAlgebra R (AffineHeckeGen n) →ₐ[R] AffineHeckePresentation R q n :=
  RingQuot.mkAlgHom R (AffineHeckeRel R q n)

/-- Canonical image of a generator `g : AffineHeckeGen n` in `AffineHeckePresentation R q n`. -/
def gen (g : AffineHeckeGen n) : AffineHeckePresentation R q n :=
  mkAlgHom R q n (FreeAlgebra.ι R g)

/-- Finite simple reflection generator `T_{s_i}` in `AffineHeckePresentation R q n`. -/
def Tsimple (i : Fin n) (hi : i.val + 1 < n) : AffineHeckePresentation R q n :=
  gen R q (.simple i hi)

/-- Affine simple reflection generator `T_{s_0}` in `AffineHeckePresentation R q n`. -/
def Taffine (hn : 2 ≤ n) : AffineHeckePresentation R q n :=
  gen R q (.affine hn)

/-- Length-zero shift generator `T_ω` in `AffineHeckePresentation R q n`. -/
def Tomega (hn : 1 ≤ n) : AffineHeckePresentation R q n :=
  gen R q (.omega hn)

/-- Inverse length-zero shift generator `T_{ω⁻¹}` in `AffineHeckePresentation R q n`. -/
def TomegaInv (hn : 1 ≤ n) : AffineHeckePresentation R q n :=
  gen R q (.omegaInv hn)

variable {R q}

@[simp]
theorem mkAlgHom_ι (g : AffineHeckeGen n) : mkAlgHom R q n (FreeAlgebra.ι R g) = gen R q g := rfl

theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R q n) :=
  RingQuot.mkAlgHom_surjective R (AffineHeckeRel R q n)

private theorem mkAlgHom_rel {x y : FreeAlgebra R (AffineHeckeGen n)}
    (h : AffineHeckeRel R q n x y) : mkAlgHom R q n x = mkAlgHom R q n y :=
  RingQuot.mkAlgHom_rel R h

theorem Tsimple_quadratic (i : Fin n) (hi : i.val + 1 < n) :
    (Tsimple R q i hi + 1) * (Tsimple R q i hi - algebraMap R _ q) = 0 := by
  dsimp only [Tsimple]
  simpa only [map_mul, map_add, map_sub, map_one, map_zero, AlgHom.commutes, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.quadratic_simple (R := R) (q := q) i hi)

theorem Tsimple_sq (i : Fin n) (hi : i.val + 1 < n) :
    Tsimple R q i hi * Tsimple R q i hi =
      algebraMap R _ (q - 1) * Tsimple R q i hi + algebraMap R _ q :=
  heckePres_sq_of_quadratic _ q (Tsimple_quadratic i hi)

theorem Taffine_quadratic (hn : 2 ≤ n) :
    (Taffine R q hn + 1) * (Taffine R q hn - algebraMap R _ q) = 0 := by
  dsimp only [Taffine]
  simpa only [map_mul, map_add, map_sub, map_one, map_zero, AlgHom.commutes, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.quadratic_affine (R := R) (q := q) hn)

theorem Taffine_sq (hn : 2 ≤ n) :
    Taffine R q hn * Taffine R q hn =
      algebraMap R _ (q - 1) * Taffine R q hn + algebraMap R _ q :=
  heckePres_sq_of_quadratic _ q (Taffine_quadratic hn)

@[simp]
theorem Tomega_mul_TomegaInv (hn : 1 ≤ n) : Tomega R q hn * TomegaInv R q hn = 1 := by
  dsimp only [Tomega, TomegaInv]
  simpa only [map_mul, map_one, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.omega_mul_omegaInv (R := R) (q := q) hn)

@[simp]
theorem TomegaInv_mul_Tomega (hn : 1 ≤ n) : TomegaInv R q hn * Tomega R q hn = 1 := by
  dsimp only [Tomega, TomegaInv]
  simpa only [map_mul, map_one, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.omegaInv_mul_omega (R := R) (q := q) hn)

variable (R q)

/-- Explicit shift unit `T_ω ∈ (AffineHeckePresentation R q n)ˣ` for `1 ≤ n`. -/
def omegaUnit (hn : 1 ≤ n) : (AffineHeckePresentation R q n)ˣ where
  val := Tomega R q hn
  inv := TomegaInv R q hn
  val_inv := Tomega_mul_TomegaInv hn
  inv_val := TomegaInv_mul_Tomega hn

@[simp]
theorem coe_omegaUnit (hn : 1 ≤ n) :
    (omegaUnit R q hn : AffineHeckePresentation R q n) = Tomega R q hn := rfl

@[simp]
theorem coe_omegaUnit_inv (hn : 1 ≤ n) :
    (↑(omegaUnit R q hn)⁻¹ : AffineHeckePresentation R q n) = TomegaInv R q hn := rfl

variable {R q}

theorem Tomega_conj_Tsimple_zero (hn : 2 ≤ n) :
    Tomega R q (by omega) * Tsimple R q ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn) *
      TomegaInv R q (by omega) = Taffine R q hn := by
  dsimp only [Tomega, TomegaInv, Tsimple, Taffine]
  simpa only [map_mul, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.omega_conj_simple_zero (R := R) (q := q) hn)

theorem Tomega_conj_Tsimple_succ (i : ℕ) (hi : i + 2 < n) :
    Tomega R q (by omega) * Tsimple R q ⟨i + 1, by omega⟩ hi * TomegaInv R q (by omega) =
      Tsimple R q ⟨i, by omega⟩ (heckePres_fin_succ_lt i hi) := by
  dsimp only [Tomega, TomegaInv, Tsimple]
  simpa only [map_mul, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.omega_conj_simple_succ (R := R) (q := q) i hi)

theorem Tomega_conj_Taffine (hn : 2 ≤ n) :
    Tomega R q (by omega) * Taffine R q hn * TomegaInv R q (by omega) =
      Tsimple R q ⟨n - 2, by omega⟩ (heckePres_fin_sub_two_succ_lt hn) := by
  dsimp only [Tomega, TomegaInv, Taffine, Tsimple]
  simpa only [map_mul, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.omega_conj_affine (R := R) (q := q) hn)

theorem prod_map_gen_of_reduced {L₁ L₂ : List (AffineHeckeGen n)}
    (hprod : (L₁.map affineHeckeGenWeyl).prod = (L₂.map affineHeckeGenWeyl).prod)
    (hlen₁ : iwahoriLength (L₁.map affineHeckeGenWeyl).prod = (L₁.map affineHeckeGenLength).sum)
    (hlen₂ : iwahoriLength (L₂.map affineHeckeGenWeyl).prod = (L₂.map affineHeckeGenLength).sum) :
    (L₁.map (gen R q)).prod = (L₂.map (gen R q)).prod := by
  simpa only [map_list_prod, List.map_map, Function.comp_def, mkAlgHom_ι] using
    mkAlgHom_rel (AffineHeckeRel.reduced_word_braid (R := R) (q := q) hprod hlen₁ hlen₂)

/-- Distant finite Hecke generators commute: `T_{s_i} T_{s_j} = T_{s_j} T_{s_i}` for `i + 2 ≤ j`. -/
theorem Tsimple_comm {i j : Fin n} (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (hfar : i.val + 2 ≤ j.val) :
    Tsimple R q i hi * Tsimple R q j hj = Tsimple R q j hj * Tsimple R q i hi := by
  have hw := heckePres_simple_comm_weyl hi hj hfar
  have hl := heckePres_iwahoriLength_simple_comm hi hj hfar
  have h := prod_map_gen_of_reduced (R := R) (q := q)
    (L₁ := [.simple i hi, .simple j hj]) (L₂ := [.simple j hj, .simple i hi])
    (by simpa [affineHeckeGenWeyl] using hw)
    (by simpa [affineHeckeGenWeyl, affineHeckeGenLength] using hl)
    (by
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, affineHeckeGenWeyl,
        affineHeckeGenLength, List.sum_cons, List.sum_nil, add_zero, ← hw]
      exact hl)
  simpa [Tsimple] using h

/-- Adjacent finite Hecke braid relation `T_{s_i} T_{s_j} T_{s_i} = T_{s_j} T_{s_i} T_{s_j}` when
`i + 1 = j`. -/
theorem Tsimple_braid {i j : Fin n} (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (hadj : i.val + 1 = j.val) :
    Tsimple R q i hi * Tsimple R q j hj * Tsimple R q i hi =
      Tsimple R q j hj * Tsimple R q i hi * Tsimple R q j hj := by
  have hw := heckePres_simple_braid_weyl hi hj hadj
  have hl := heckePres_iwahoriLength_simple_braid hi hj hadj
  have h := prod_map_gen_of_reduced (R := R) (q := q)
    (L₁ := [.simple i hi, .simple j hj, .simple i hi])
    (L₂ := [.simple j hj, .simple i hi, .simple j hj])
    (by simpa [affineHeckeGenWeyl, mul_assoc] using hw)
    (by simpa [affineHeckeGenWeyl, affineHeckeGenLength, mul_assoc] using hl)
    (by
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, affineHeckeGenWeyl,
        affineHeckeGenLength, List.sum_cons, List.sum_nil, add_zero, ← mul_assoc, ← hw]
      exact hl)
  simpa [Tsimple, mul_assoc] using h

/-- Universal lift of `AffineHeckePresentation R q n` to any `R`-algebra `A`. -/
def lift {A : Type*} [Ring A] [Algebra R A] (f : AffineHeckeGen n → A)
    (hq_simple : ∀ (i : Fin n) (hi : i.val + 1 < n),
      (f (.simple i hi) + 1) * (f (.simple i hi) - algebraMap R A q) = 0)
    (hq_affine : ∀ (hn : 2 ≤ n),
      (f (.affine hn) + 1) * (f (.affine hn) - algebraMap R A q) = 0)
    (homega_inv : ∀ (hn : 1 ≤ n), f (.omega hn) * f (.omegaInv hn) = 1)
    (homegaInv_mul : ∀ (hn : 1 ≤ n), f (.omegaInv hn) * f (.omega hn) = 1)
    (hconj_zero : ∀ (hn : 2 ≤ n),
      f (.omega (by omega)) * f (.simple ⟨0, by omega⟩ (heckePres_fin_zero_succ_lt hn)) *
        f (.omegaInv (by omega)) = f (.affine hn))
    (hconj_succ : ∀ (i : ℕ) (hi : i + 2 < n),
      f (.omega (by omega)) * f (.simple ⟨i + 1, by omega⟩ hi) *
        f (.omegaInv (by omega)) = f (.simple ⟨i, by omega⟩ (heckePres_fin_succ_lt i hi)))
    (hconj_aff : ∀ (hn : 2 ≤ n),
      f (.omega (by omega)) * f (.affine hn) * f (.omegaInv (by omega)) =
        f (.simple ⟨n - 2, by omega⟩ (heckePres_fin_sub_two_succ_lt hn)))
    (hbraid : ∀ {L₁ L₂ : List (AffineHeckeGen n)},
      (L₁.map affineHeckeGenWeyl).prod = (L₂.map affineHeckeGenWeyl).prod →
      iwahoriLength (L₁.map affineHeckeGenWeyl).prod = (L₁.map affineHeckeGenLength).sum →
      iwahoriLength (L₂.map affineHeckeGenWeyl).prod = (L₂.map affineHeckeGenLength).sum →
      (L₁.map f).prod = (L₂.map f).prod) :
    AffineHeckePresentation R q n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (⟨i, hi⟩ | hn | hn | hn | hn | ⟨i, hi⟩ | hn | ⟨hprod, hlen₁, hlen₂⟩)
    · simpa only [map_mul, map_add, map_sub, map_one, map_zero, AlgHom.commutes,
        FreeAlgebra.lift_ι_apply] using hq_simple i hi
    · simpa only [map_mul, map_add, map_sub, map_one, map_zero, AlgHom.commutes,
        FreeAlgebra.lift_ι_apply] using hq_affine hn
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using homega_inv hn
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using homegaInv_mul hn
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hconj_zero hn
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hconj_succ i hi
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hconj_aff hn
    · have hcomp : ⇑(FreeAlgebra.lift R f) ∘ FreeAlgebra.ι R = f :=
        funext (FreeAlgebra.lift_ι_apply f)
      simpa only [map_list_prod, List.map_map, hcomp] using hbraid hprod hlen₁ hlen₂⟩

@[simp]
theorem lift_gen {A : Type*} [Ring A] [Algebra R A] {f : AffineHeckeGen n → A}
    {hqs hqa ho hoi hcz hcs hca hb} (g : AffineHeckeGen n) :
    lift f hqs hqa ho hoi hcz hcs hca hb (gen R q g) = f g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply f g)

@[simp]
theorem lift_Tsimple {A : Type*} [Ring A] [Algebra R A] {f : AffineHeckeGen n → A}
    {hqs hqa ho hoi hcz hcs hca hb} (i : Fin n) (hi : i.val + 1 < n) :
    lift f hqs hqa ho hoi hcz hcs hca hb (Tsimple R q i hi) = f (.simple i hi) :=
  lift_gen (.simple i hi)

@[simp]
theorem lift_Taffine {A : Type*} [Ring A] [Algebra R A] {f : AffineHeckeGen n → A}
    {hqs hqa ho hoi hcz hcs hca hb} (hn : 2 ≤ n) :
    lift f hqs hqa ho hoi hcz hcs hca hb (Taffine R q hn) = f (.affine hn) :=
  lift_gen (.affine hn)

@[simp]
theorem lift_Tomega {A : Type*} [Ring A] [Algebra R A] {f : AffineHeckeGen n → A}
    {hqs hqa ho hoi hcz hcs hca hb} (hn : 1 ≤ n) :
    lift f hqs hqa ho hoi hcz hcs hca hb (Tomega R q hn) = f (.omega hn) :=
  lift_gen (.omega hn)

@[simp]
theorem lift_TomegaInv {A : Type*} [Ring A] [Algebra R A] {f : AffineHeckeGen n → A}
    {hqs hqa ho hoi hcz hcs hca hb} (hn : 1 ≤ n) :
    lift f hqs hqa ho hoi hcz hcs hca hb (TomegaInv R q hn) = f (.omegaInv hn) :=
  lift_gen (.omegaInv hn)

@[ext]
theorem hom_ext {A : Type*} [Ring A] [Algebra R A]
    {F G : AffineHeckePresentation R q n →ₐ[R] A}
    (h : ∀ g : AffineHeckeGen n, F (gen R q g) = G (gen R q g)) : F = G :=
  RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext (funext h)

end GeneratorsAndLift

/-! ### 3. Reduced-Word Spanning and Universal Characters on `AffineHeckePresentation` -/

section WordSpanning

variable (R : Type*) [CommRing R] (q : R) {n : ℕ}

/-- Every `w : ExtendedAffineWeyl n` admits a length-reduced word in `AffineHeckeGen n`. -/
theorem exists_reducedGenWord {n : ℕ} (w : ExtendedAffineWeyl n) :
    ∃ L : List (AffineHeckeGen n),
      (L.map affineHeckeGenWeyl).prod = w ∧
        iwahoriLength w = (L.map affineHeckeGenLength).sum := by
  suffices h : ∀ k : ℕ, ∀ x : ExtendedAffineWeyl n, iwahoriLength x = k →
      ∃ L : List (AffineHeckeGen n),
        (L.map affineHeckeGenWeyl).prod = x ∧ k = (L.map affineHeckeGenLength).sum from
    h (iwahoriLength w) w rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨[], by simp [heckePres_eq_one_of_zero x], rfl⟩
    · have hnz : NeZero n := ⟨hn0⟩
      have hn1 : 1 ≤ n := NeZero.pos n
      obtain ⟨r, rfl⟩ := (heckePres_iwahoriLength_eq_zero_iff x).mp hx
      cases r with
      | ofNat m =>
        refine ⟨List.replicate m (.omega hn1), ?_, ?_⟩
        · simp [affineHeckeGenWeyl]
        · simp [affineHeckeGenLength]
      | negSucc m =>
        refine ⟨List.replicate (m + 1) (.omegaInv hn1), ?_, ?_⟩
        · simp [affineHeckeGenWeyl, inv_pow, zpow_negSucc]
        · simp [affineHeckeGenLength]
  | succ k ih =>
    intro x hx
    rcases heckePres_exists_left_descent (by omega : 0 < iwahoriLength x) with
      ⟨i, hi, hdesc⟩ | ⟨hn2, hdesc⟩
    · obtain ⟨L, hprod, hsum⟩ := ih (simpleFiniteRefl i hi * x) (by omega)
      refine ⟨.simple i hi :: L, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, affineHeckeGenWeyl, hprod,
          ← mul_assoc, simpleFiniteRefl_mul_self, one_mul]
      · simp [affineHeckeGenLength, ← hsum, add_comm]
    · obtain ⟨L, hprod, hsum⟩ := ih (affineRefl n hn2 * x) (by omega)
      refine ⟨.affine hn2 :: L, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, affineHeckeGenWeyl, hprod,
          ← mul_assoc, affineRefl_mul_self, one_mul]
      · simp [affineHeckeGenLength, ← hsum, add_comm]

/-- Canonical Matsumoto reduced-word element `T_w` in `AffineHeckePresentation R q n`. -/
noncomputable def wordT (w : ExtendedAffineWeyl n) : AffineHeckePresentation R q n :=
  ((Classical.choose (exists_reducedGenWord w)).map (gen R q)).prod

theorem wordT_eq_prod_of_reduced {L : List (AffineHeckeGen n)} {w : ExtendedAffineWeyl n}
    (hprod : (L.map affineHeckeGenWeyl).prod = w)
    (hlen : iwahoriLength w = (L.map affineHeckeGenLength).sum) :
    wordT R q w = (L.map (gen R q)).prod := by
  have hspec := Classical.choose_spec (exists_reducedGenWord w)
  exact prod_map_gen_of_reduced (R := R) (q := q) (hspec.1.trans hprod.symm)
    (hspec.1.symm ▸ hspec.2) (hprod.symm ▸ hlen)

@[simp]
theorem wordT_one : wordT R q (1 : ExtendedAffineWeyl n) = 1 :=
  wordT_eq_prod_of_reduced R q (L := []) (by simp) (by simp)

@[simp]
theorem wordT_gen (g : AffineHeckeGen n) :
    wordT R q (affineHeckeGenWeyl g) = gen R q g := by
  simpa using wordT_eq_prod_of_reduced R q (L := [g]) (by simp)
    (by simp [iwahoriLength_affineHeckeGenWeyl])

theorem wordT_mul_of_length_add (w₁ w₂ : ExtendedAffineWeyl n)
    (hadd : iwahoriLength (w₁ * w₂) = iwahoriLength w₁ + iwahoriLength w₂) :
    wordT R q w₁ * wordT R q w₂ = wordT R q (w₁ * w₂) := by
  set L₁ := Classical.choose (exists_reducedGenWord w₁)
  set L₂ := Classical.choose (exists_reducedGenWord w₂)
  have h1 := Classical.choose_spec (exists_reducedGenWord w₁)
  have h2 := Classical.choose_spec (exists_reducedGenWord w₂)
  have hprod : ((L₁ ++ L₂).map affineHeckeGenWeyl).prod = w₁ * w₂ := by
    rw [List.map_append, List.prod_append, h1.1, h2.1]
  have hlen : iwahoriLength (w₁ * w₂) = ((L₁ ++ L₂).map affineHeckeGenLength).sum := by
    rw [List.map_append, List.sum_append, ← h1.2, ← h2.2, hadd]
  rw [wordT_eq_prod_of_reduced R q hprod hlen, List.map_append, List.prod_append]
  rfl

private lemma gen_mul_wordT_mem_span (g : AffineHeckeGen n) (w : ExtendedAffineWeyl n) :
    gen R q g * wordT R q w ∈ Submodule.span R (Set.range (wordT R q (n := n))) := by
  rw [← wordT_gen R q g]
  cases g with
  | omega hn =>
    have hnz : NeZero n := ⟨by omega⟩
    rw [wordT_mul_of_length_add R q _ w]
    · exact Submodule.subset_span ⟨_, rfl⟩
    · simp [affineHeckeGenWeyl, heckePres_iwahoriLength_omega_mul]
  | omegaInv hn =>
    have hnz : NeZero n := ⟨by omega⟩
    rw [wordT_mul_of_length_add R q _ w]
    · exact Submodule.subset_span ⟨_, rfl⟩
    · have hz : iwahoriLength (@omegaShift n hnz)⁻¹ = 0 :=
        (heckePres_iwahoriLength_eq_zero_iff _).mpr ⟨-1, (zpow_neg_one _).symm⟩
      have hmul : iwahoriLength ((@omegaShift n hnz)⁻¹ * w) = iwahoriLength w := by
        simpa [zpow_neg_one] using heckePres_iwahoriLength_zpow_omega_mul (-1) w
      simp [affineHeckeGenWeyl, hz, hmul]
  | simple i hi =>
    rcases heckePres_iwahoriLength_simple_mul_dichotomy i hi w with hasc | hdesc
    · rw [wordT_mul_of_length_add R q _ w]
      · exact Submodule.subset_span ⟨_, rfl⟩
      · simp [affineHeckeGenWeyl, hasc, heckePres_iwahoriLength_simple, add_comm]
    · have hc : simpleFiniteRefl i hi * (simpleFiniteRefl i hi * w) = w := by
        rw [← mul_assoc, simpleFiniteRefl_mul_self, one_mul]
      have hadd_desc : iwahoriLength (simpleFiniteRefl i hi * (simpleFiniteRefl i hi * w)) =
          iwahoriLength (simpleFiniteRefl i hi) + iwahoriLength (simpleFiniteRefl i hi * w) := by
        rw [hc, heckePres_iwahoriLength_simple]
        omega
      have hfac : wordT R q w =
          wordT R q (simpleFiniteRefl i hi) * wordT R q (simpleFiniteRefl i hi * w) := by
        rw [wordT_mul_of_length_add R q _ _ hadd_desc, hc]
      have hsq : wordT R q (simpleFiniteRefl i hi) * wordT R q (simpleFiniteRefl i hi) =
          (q - 1) • wordT R q (simpleFiniteRefl i hi) + q • 1 := by
        have hs := Tsimple_sq (R := R) (q := q) i hi
        dsimp only [Tsimple] at hs
        rwa [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
          ← wordT_gen R q (.simple i hi)] at hs
      have hexp : wordT R q (affineHeckeGenWeyl (.simple i hi)) * wordT R q w =
          (q - 1) • wordT R q w + q • wordT R q (simpleFiniteRefl i hi * w) := by
        change wordT R q (simpleFiniteRefl i hi) * wordT R q w = _
        conv_lhs => rw [hfac]
        rw [← mul_assoc, hsq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← hfac]
      rw [hexp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  | affine hn =>
    rcases heckePres_iwahoriLength_affine_mul_dichotomy hn w with hasc | hdesc
    · rw [wordT_mul_of_length_add R q _ w]
      · exact Submodule.subset_span ⟨_, rfl⟩
      · simp [affineHeckeGenWeyl, hasc, heckePres_iwahoriLength_affine, add_comm]
    · have hc : affineRefl n hn * (affineRefl n hn * w) = w := by
        rw [← mul_assoc, affineRefl_mul_self, one_mul]
      have hadd_desc : iwahoriLength (affineRefl n hn * (affineRefl n hn * w)) =
          iwahoriLength (affineRefl n hn) + iwahoriLength (affineRefl n hn * w) := by
        rw [hc, heckePres_iwahoriLength_affine]
        omega
      have hfac : wordT R q w =
          wordT R q (affineRefl n hn) * wordT R q (affineRefl n hn * w) := by
        rw [wordT_mul_of_length_add R q _ _ hadd_desc, hc]
      have hsq : wordT R q (affineRefl n hn) * wordT R q (affineRefl n hn) =
          (q - 1) • wordT R q (affineRefl n hn) + q • 1 := by
        have hs := Taffine_sq (R := R) (q := q) hn
        dsimp only [Taffine] at hs
        rwa [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
          ← wordT_gen R q (.affine hn)] at hs
      have hexp : wordT R q (affineHeckeGenWeyl (.affine hn)) * wordT R q w =
          (q - 1) • wordT R q w + q • wordT R q (affineRefl n hn * w) := by
        change wordT R q (affineRefl n hn) * wordT R q w = _
        conv_lhs => rw [hfac]
        rw [← mul_assoc, hsq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← hfac]
      rw [hexp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- The reduced-word elements `{wordT R q w | w ∈ W̃_n}` span `AffineHeckePresentation R q n` as
an `R`-module. -/
theorem span_range_wordT :
    Submodule.span R (Set.range (wordT R q (n := n))) = ⊤ := by
  set S := Submodule.span R (Set.range (wordT R q (n := n)))
  rw [eq_top_iff]
  rintro z -
  obtain ⟨x, rfl⟩ := mkAlgHom_surjective (R := R) (q := q) (n := n) z
  have hind : ∀ y ∈ S, mkAlgHom R q n x * y ∈ S := by
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro y hy
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem r hy
    | grade1 g =>
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨w, rfl⟩
        exact gen_mul_wordT_mem_span R q g w
      · simp [S.zero_mem]
      · intro a b _ _ ha hb
        rw [mul_add]
        exact S.add_mem ha hb
      · intro r a _ ha
        rw [mul_smul_comm]
        exact S.smul_mem r ha
    | mul a b iha ihb =>
      intro y hy
      rw [map_mul, mul_assoc]
      exact iha _ (ihb y hy)
    | add a b iha ihb =>
      intro y hy
      rw [map_add, add_mul]
      exact S.add_mem (iha y hy) (ihb y hy)
  have h1 : (1 : AffineHeckePresentation R q n) ∈ S := by
    rw [← wordT_one R q]
    exact Submodule.subset_span ⟨1, rfl⟩
  simpa using hind 1 h1

private lemma prod_map_pow_genLength (c : R) :
    ∀ L : List (AffineHeckeGen n),
      (L.map (fun g ↦ c ^ affineHeckeGenLength g)).prod = c ^ (L.map affineHeckeGenLength).sum
  | [] => by simp
  | g :: L => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, prod_map_pow_genLength c L, pow_add]

/-- Universal scalar character on `AffineHeckePresentation R q n` associated to any root `c ∈ R`
of `(c + 1)(c - q) = 0`. -/
def scalarChar (n : ℕ) (c : R) (hc : (c + 1) * (c - q) = 0) :
    AffineHeckePresentation R q n →ₐ[R] R :=
  lift (fun g ↦ c ^ affineHeckeGenLength g)
    (fun _ _ ↦ by simpa [affineHeckeGenLength] using hc)
    (fun _ ↦ by simpa [affineHeckeGenLength] using hc)
    (fun _ ↦ by simp [affineHeckeGenLength])
    (fun _ ↦ by simp [affineHeckeGenLength])
    (fun _ ↦ by simp [affineHeckeGenLength])
    (fun _ _ ↦ by simp [affineHeckeGenLength])
    (fun _ ↦ by simp [affineHeckeGenLength])
    (fun {L₁ L₂} hprod hlen₁ hlen₂ ↦ by
      rw [prod_map_pow_genLength R c L₁, prod_map_pow_genLength R c L₂, ← hlen₁, ← hlen₂, hprod])

@[simp]
theorem scalarChar_wordT (c : R) (hc : (c + 1) * (c - q) = 0) (w : ExtendedAffineWeyl n) :
    scalarChar R q n c hc (wordT R q w) = c ^ iwahoriLength w := by
  have hspec := Classical.choose_spec (exists_reducedGenWord w)
  unfold wordT
  have hcomp : ⇑(scalarChar R q n c hc) ∘ gen R q = fun g ↦ c ^ affineHeckeGenLength g :=
    funext fun g ↦ lift_gen g
  rw [map_list_prod, List.map_map, hcomp, prod_map_pow_genLength R c, ← hspec.2]

/-- Universal index character `AffineHeckePresentation R q n →ₐ[R] R` sending `wordT w ↦ q^ℓ(w)`. -/
def indexChar (n : ℕ) : AffineHeckePresentation R q n →ₐ[R] R :=
  scalarChar R q n q (by ring)

/-- Universal sign character `AffineHeckePresentation R q n →ₐ[R] R` sending
`wordT w ↦ (-1)^ℓ(w)`. -/
def signChar (n : ℕ) : AffineHeckePresentation R q n →ₐ[R] R :=
  scalarChar R q n (-1) (by ring)

@[simp]
theorem indexChar_wordT (w : ExtendedAffineWeyl n) :
    indexChar R q n (wordT R q w) = q ^ iwahoriLength w :=
  scalarChar_wordT R q q (by ring) w

@[simp]
theorem signChar_wordT (w : ExtendedAffineWeyl n) :
    signChar R q n (wordT R q w) = (-1 : R) ^ iwahoriLength w :=
  scalarChar_wordT R q (-1) (by ring) w

end WordSpanning

end AffineHeckePresentation

open scoped AffineHeckePresentation

/-! ### 4. Canonical Presentation Isomorphism and Characters on `IwahoriMatsumotoBasis` -/

section PresentationToBasis

variable {R : Type*} [CommRing R] {q : R} {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

private lemma basis_prod_of_reduced (H : IwahoriMatsumotoBasis R q n A) :
    ∀ (L : List (AffineHeckeGen n)),
      iwahoriLength (L.map affineHeckeGenWeyl).prod = (L.map affineHeckeGenLength).sum →
      (L.map (fun g ↦ H.basis (affineHeckeGenWeyl g))).prod =
        H.basis ((L.map affineHeckeGenWeyl).prod)
  | [], _ => by simp [H.basis_one]
  | g :: L, hlen => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hlen ⊢
    have htri := heckePres_iwahoriLength_mul_le
      (affineHeckeGenWeyl g) (L.map affineHeckeGenWeyl).prod
    have htail_le : iwahoriLength (L.map affineHeckeGenWeyl).prod ≤
        (L.map affineHeckeGenLength).sum := by
      clear hlen htri
      induction L with
      | nil => simp
      | cons g' L' ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        have ht := heckePres_iwahoriLength_mul_le
          (affineHeckeGenWeyl g') (L'.map affineHeckeGenWeyl).prod
        rw [iwahoriLength_affineHeckeGenWeyl] at ht
        omega
    rw [iwahoriLength_affineHeckeGenWeyl] at htri
    have htail_eq : iwahoriLength (L.map affineHeckeGenWeyl).prod =
        (L.map affineHeckeGenLength).sum := by omega
    have hadd : iwahoriLength (affineHeckeGenWeyl g * (L.map affineHeckeGenWeyl).prod) =
        iwahoriLength (affineHeckeGenWeyl g) +
          iwahoriLength (L.map affineHeckeGenWeyl).prod := by
      rw [iwahoriLength_affineHeckeGenWeyl]
      omega
    rw [basis_prod_of_reduced H L htail_eq, H.mul_of_length_add _ _ hadd]

private lemma basis_omega_conj_mul_inv [NeZero n] (H : IwahoriMatsumotoBasis R q n A)
    (s : ExtendedAffineWeyl n) :
    H.basis (omegaShift n) * H.basis s * H.basis (omegaShift n)⁻¹ =
      H.basis (omegaShift n * s * (omegaShift n)⁻¹) := by
  rw [iwahoriBasis_omegaShift_mul]
  apply H.mul_of_length_add
  have hz : iwahoriLength (omegaShift n)⁻¹ = 0 :=
    (heckePres_iwahoriLength_eq_zero_iff _).mpr ⟨-1, (zpow_neg_one _).symm⟩
  rw [← zpow_neg_one (omegaShift n), heckePres_iwahoriLength_mul_zpow_omega, zpow_neg_one, hz,
    add_zero]

/-- Canonical `R`-algebra homomorphism from `AffineHeckePresentation R q n` to any algebra `A`
equipped with `H : IwahoriMatsumotoBasis R q n A`. -/
noncomputable def affineHeckeToBasisAlgHom (H : IwahoriMatsumotoBasis R q n A) :
    AffineHeckePresentation R q n →ₐ[R] A :=
  AffineHeckePresentation.lift (fun g ↦ H.basis (affineHeckeGenWeyl g))
    (fun i hi ↦ H.quadratic_finite i hi)
    (fun hn ↦ H.quadratic_affine hn)
    (fun hn ↦ by
      have hnz : NeZero n := ⟨by omega⟩
      exact iwahoriBasis_omegaShift_mul_inv H)
    (fun hn ↦ by
      have hnz : NeZero n := ⟨by omega⟩
      exact iwahoriBasis_omegaShift_inv_mul H)
    (fun hn ↦ by
      have hnz : NeZero n := ⟨by omega⟩
      exact (basis_omega_conj_mul_inv H _).trans
        (congrArg H.basis (heckePres_omega_conj_simple_zero hn)))
    (fun i hi ↦ by
      have hnz : NeZero n := ⟨by omega⟩
      exact (basis_omega_conj_mul_inv H _).trans
        (congrArg H.basis (heckePres_omega_conj_simple_succ i hi)))
    (fun hn ↦ by
      have hnz : NeZero n := ⟨by omega⟩
      exact (basis_omega_conj_mul_inv H _).trans
        (congrArg H.basis (heckePres_omega_conj_affine hn)))
    (fun {L₁ L₂} hprod hlen₁ hlen₂ ↦ by
      rw [basis_prod_of_reduced H L₁ hlen₁, basis_prod_of_reduced H L₂ hlen₂, hprod])

@[simp]
theorem affineHeckeToBasisAlgHom_gen (H : IwahoriMatsumotoBasis R q n A)
    (g : AffineHeckeGen n) :
    affineHeckeToBasisAlgHom H (AffineHeckePresentation.gen R q g) =
      H.basis (affineHeckeGenWeyl g) :=
  AffineHeckePresentation.lift_gen g

@[simp]
theorem affineHeckeToBasisAlgHom_wordT (H : IwahoriMatsumotoBasis R q n A)
    (w : ExtendedAffineWeyl n) :
    affineHeckeToBasisAlgHom H (AffineHeckePresentation.wordT R q w) = H.basis w := by
  have hspec := Classical.choose_spec (AffineHeckePresentation.exists_reducedGenWord w)
  unfold AffineHeckePresentation.wordT
  have hcomp : ⇑(affineHeckeToBasisAlgHom H) ∘ AffineHeckePresentation.gen R q =
      fun g ↦ H.basis (affineHeckeGenWeyl g) :=
    funext (affineHeckeToBasisAlgHom_gen H)
  rw [map_list_prod, List.map_map, hcomp,
    basis_prod_of_reduced H _ (hspec.1.symm ▸ hspec.2), hspec.1]

/-- `affineHeckeToBasisAlgHom H` is surjective onto any `IwahoriMatsumotoBasis` model `A`. -/
theorem affineHeckeToBasisAlgHom_surjective (H : IwahoriMatsumotoBasis R q n A) :
    Function.Surjective (affineHeckeToBasisAlgHom H) := by
  intro a
  let ψ : A →ₗ[R] AffineHeckePresentation R q n :=
    H.basis.constr R (AffineHeckePresentation.wordT R q)
  refine ⟨ψ a, ?_⟩
  have hid : (affineHeckeToBasisAlgHom H).toLinearMap.comp ψ = LinearMap.id :=
    H.basis.ext fun w ↦ by simp [ψ]
  exact LinearMap.congr_fun hid a

/-- Canonical Iwahori–Matsumoto presentation isomorphism
`AffineHeckePresentation R q n ≃ₐ[R] A` for any `H : IwahoriMatsumotoBasis R q n A`. -/
noncomputable def affineHeckeToBasisAlgEquiv (H : IwahoriMatsumotoBasis R q n A) :
    AffineHeckePresentation R q n ≃ₐ[R] A := by
  let ψ : A →ₗ[R] AffineHeckePresentation R q n :=
    H.basis.constr R (AffineHeckePresentation.wordT R q)
  have hleft_span : ∀ z ∈ Submodule.span R
      (Set.range (AffineHeckePresentation.wordT R q (n := n))),
      ψ (affineHeckeToBasisAlgHom H z) = z := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨w, rfl⟩
      simp [ψ]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro r x _ hx
      simp [hx]
  have hleft : Function.LeftInverse ψ (affineHeckeToBasisAlgHom H) := fun z ↦
    hleft_span z (by
      rw [AffineHeckePresentation.span_range_wordT R q]
      trivial)
  exact AlgEquiv.ofBijective (affineHeckeToBasisAlgHom H)
    ⟨hleft.injective, affineHeckeToBasisAlgHom_surjective H⟩

@[simp]
theorem affineHeckeToBasisAlgEquiv_apply (H : IwahoriMatsumotoBasis R q n A)
    (x : AffineHeckePresentation R q n) :
    affineHeckeToBasisAlgEquiv H x = affineHeckeToBasisAlgHom H x := rfl

theorem affineHeckeToBasisAlgEquiv_wordT (H : IwahoriMatsumotoBasis R q n A)
    (w : ExtendedAffineWeyl n) :
    affineHeckeToBasisAlgEquiv H (AffineHeckePresentation.wordT R q w) = H.basis w :=
  affineHeckeToBasisAlgHom_wordT H w

@[simp]
theorem affineHeckeToBasisAlgEquiv_symm_basis (H : IwahoriMatsumotoBasis R q n A)
    (w : ExtendedAffineWeyl n) :
    (affineHeckeToBasisAlgEquiv H).symm (H.basis w) =
      AffineHeckePresentation.wordT R q w := by
  apply (affineHeckeToBasisAlgEquiv H).injective
  rw [AlgEquiv.apply_symm_apply, affineHeckeToBasisAlgEquiv_wordT]

/-! ### 5. Scalar, Index, and Sign Characters on `IwahoriMatsumotoBasis` -/

/-- One-dimensional `R`-algebra character `A →ₐ[R] R` sending `H.basis w ↦ c ^ ℓ(w)` for any root
`c ∈ R` of `(c + 1)(c - q) = 0`. -/
noncomputable def iwahoriScalarChar (H : IwahoriMatsumotoBasis R q n A) (c : R)
    (hc : (c + 1) * (c - q) = 0) : A →ₐ[R] R :=
  (AffineHeckePresentation.scalarChar R q n c hc).comp
    (affineHeckeToBasisAlgEquiv H).symm.toAlgHom

@[simp]
theorem iwahoriScalarChar_basis (H : IwahoriMatsumotoBasis R q n A) (c : R)
    (hc : (c + 1) * (c - q) = 0) (w : ExtendedAffineWeyl n) :
    iwahoriScalarChar H c hc (H.basis w) = c ^ iwahoriLength w := by
  change AffineHeckePresentation.scalarChar R q n c hc
    ((affineHeckeToBasisAlgEquiv H).symm (H.basis w)) = c ^ iwahoriLength w
  rw [affineHeckeToBasisAlgEquiv_symm_basis, AffineHeckePresentation.scalarChar_wordT]

/-- The **index character** `A →ₐ[R] R` sending `H.basis w ↦ q ^ (iwahoriLength w)`. -/
noncomputable def iwahoriIndexChar (H : IwahoriMatsumotoBasis R q n A) : A →ₐ[R] R :=
  iwahoriScalarChar H q (by ring)

/-- The **sign character** `A →ₐ[R] R` sending `H.basis w ↦ (-1) ^ (iwahoriLength w)` (in
particular `T_{s_i}, T_{s_0} ↦ -1` and `T_ω ↦ 1`). -/
noncomputable def iwahoriSignChar (H : IwahoriMatsumotoBasis R q n A) : A →ₐ[R] R :=
  iwahoriScalarChar H (-1) (by ring)

@[simp]
theorem iwahoriIndexChar_basis (H : IwahoriMatsumotoBasis R q n A)
    (w : ExtendedAffineWeyl n) :
    iwahoriIndexChar H (H.basis w) = q ^ iwahoriLength w :=
  iwahoriScalarChar_basis H q (by ring) w

theorem iwahoriIndexChar_simpleFiniteRefl (H : IwahoriMatsumotoBasis R q n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    iwahoriIndexChar H (H.basis (simpleFiniteRefl i hi)) = q := by
  simp [iwahoriIndexChar_basis, heckePres_iwahoriLength_simple]

theorem iwahoriIndexChar_affineRefl (H : IwahoriMatsumotoBasis R q n A) (hn : 2 ≤ n) :
    iwahoriIndexChar H (H.basis (affineRefl n hn)) = q := by
  simp [iwahoriIndexChar_basis, heckePres_iwahoriLength_affine]

theorem iwahoriIndexChar_omegaShift [NeZero n] (H : IwahoriMatsumotoBasis R q n A) :
    iwahoriIndexChar H (H.basis (omegaShift n)) = 1 := by
  simp [iwahoriIndexChar_basis]

@[simp]
theorem iwahoriSignChar_basis (H : IwahoriMatsumotoBasis R q n A)
    (w : ExtendedAffineWeyl n) :
    iwahoriSignChar H (H.basis w) = (-1 : R) ^ iwahoriLength w :=
  iwahoriScalarChar_basis H (-1) (by ring) w

theorem iwahoriSignChar_simpleFiniteRefl (H : IwahoriMatsumotoBasis R q n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    iwahoriSignChar H (H.basis (simpleFiniteRefl i hi)) = -1 := by
  simp [iwahoriSignChar_basis, heckePres_iwahoriLength_simple]

theorem iwahoriSignChar_affineRefl (H : IwahoriMatsumotoBasis R q n A) (hn : 2 ≤ n) :
    iwahoriSignChar H (H.basis (affineRefl n hn)) = -1 := by
  simp [iwahoriSignChar_basis, heckePres_iwahoriLength_affine]

theorem iwahoriSignChar_omegaShift [NeZero n] (H : IwahoriMatsumotoBasis R q n A) :
    iwahoriSignChar H (H.basis (omegaShift n)) = 1 := by
  simp [iwahoriSignChar_basis]

theorem iwahoriIndexChar_comp_affineHeckeToBasisAlgHom (H : IwahoriMatsumotoBasis R q n A) :
    (iwahoriIndexChar H).comp (affineHeckeToBasisAlgHom H) =
      AffineHeckePresentation.indexChar R q n := by
  ext g
  simp [AffineHeckePresentation.indexChar, AffineHeckePresentation.scalarChar,
    iwahoriLength_affineHeckeGenWeyl]

theorem iwahoriSignChar_comp_affineHeckeToBasisAlgHom (H : IwahoriMatsumotoBasis R q n A) :
    (iwahoriSignChar H).comp (affineHeckeToBasisAlgHom H) =
      AffineHeckePresentation.signChar R q n := by
  ext g
  simp [AffineHeckePresentation.signChar, AffineHeckePresentation.scalarChar,
    iwahoriLength_affineHeckeGenWeyl]

end PresentationToBasis

/-- Canonical specialization `AffineHeckePresentation R 1 n ≃ₐ[R] R[W̃_n]` at `q = 1`. -/
noncomputable def affineHeckeGroupAlgebraEquiv (R : Type*) [CommRing R] (n : ℕ) :
    AffineHeckePresentation R 1 n ≃ₐ[R] MonoidAlgebra R (ExtendedAffineWeyl n) :=
  affineHeckeToBasisAlgEquiv (groupAlgebraIwahoriBasis R n)

/-- Canonical rank-one isomorphism `AffineHeckePresentation R q 1 ≃ₐ[R] R[W̃_1]` for arbitrary
`q ∈ R`. -/
noncomputable def affineHeckeRankOneEquiv (R : Type*) [CommRing R] (q : R) :
    AffineHeckePresentation R q 1 ≃ₐ[R] MonoidAlgebra R (ExtendedAffineWeyl 1) :=
  affineHeckeToBasisAlgEquiv (rankOneIwahoriBasis R q)

end PadicGroups
