module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.FormalGroup.Hazewinkel.Basic

import Mathlib.RingTheory.Ideal.Operations

/-!
# Height-Two Morava Stabilizer Algebras, Devinatz–Hopkins Recursions, and Cartier Actions

This module develops four algebraic pillars for height-two formal groups, their Morava stabilizer
algebras, the Devinatz–Hopkins logarithm recursion and transfer matrices, and Cartier coordinate
actions:

1. **Involutive Morava bases, $\sigma$-norms, Hilbert-90 quotients, and Witt-vector bases
   (`FormalGroup.sigmaNorm`, `FormalGroup.hilbert90Quotient`, `FormalGroup.IsHeightTwoMoravaBase`,
   `FormalGroup.wittVectorGaloisFieldTwo_isHeightTwoMoravaBase`,
   `FormalGroup.fractionRing_isHeightTwoMoravaBase`)**: $\sigma$-norm $x \mapsto x\,\sigma(x)$,
   Hilbert-90 quotient $u \mapsto \sigma(u) u^{-1}$, `IsHeightTwoMoravaBase σ π` ($\sigma^2 =
   \mathrm{id}$, $\sigma(\pi) = \pi$), $\mathbb{Z} \times \mathbb{Z}$ separation witnesses, the
   canonical $W(\mathbb{F}_{p^2})$ instantiation, and the lift to `FractionRing R`.
2. **Height-two Morava stabilizer algebra (`FormalGroup.HeightTwoStabilizerAlg`)**: the order
   $\mathcal{O}_D(R, \sigma, \pi) = R \oplus R\,S$ with $S^2 = \pi$ and $\sigma(\omega)\,S =
   S\,\omega$, its `Ring` instance, `ofScalar`, `genS`, conjugation `conj`, multiplicative reduced
   determinant `rdet` (`rdetHom`), exact unit criterion `isUnit_iff_isUnit_rdet`, explicit inverse
   `unitOfRdetUnit`, Jacobson-radical unit criterion `isUnit_of_isUnit_a0_of_mem_jacobson`, and
   injective unit embedding `inlUnit`.
3. **Devinatz–Hopkins recursion, Hazewinkel bridge, and unimodular transfer matrices
   (`FormalGroup.devinatzHopkinsLogCoeff`, `FormalGroup.hazewinkelLogCoeff_heightTwoDeform_eq`,
   `FormalGroup.devinatzHopkinsRescaledSeq`, `FormalGroup.devinatzHopkinsTransferMatrix`,
   `FormalGroup.devinatzHopkinsRatio`)**: two-term logarithm recursion, identification with
   `TauCeti.hazewinkelLogCoeff` at $(u_1, 1, 0, \dots)$, rescaled sequence
   $M_n = \pi^{\lfloor (n + 1) / 2 \rfloor} m_n$, determinant-$1$ transfer matrices $T_i$, partial
   products $P_n$, and Möbius fractional linear action on consecutive ratios.
4. **Devinatz–Gross–Hopkins Cartier coordinate actions (`HeightTwoStabilizerAlg.cartierMatrix`,
   `HeightTwoStabilizerAlg.cartierLinearAction`, `HeightTwoStabilizerAlg.cartierMoebiusAction`,
   `HeightTwoStabilizerAlg.bott_element_transform_iff`)**: $2 \times 2$ Cartier matrix, linear
   action on $M \times M$, opposite multiplicativity $C(g h) = C(h) C(g)$ and coordinate involution
   `coordInvolution`, Möbius ratio equivalence, and Bott-element transformation formulas.

## Main declarations

* `FormalGroup.sigmaNorm`, `FormalGroup.sigmaNormHom`, `FormalGroup.hilbert90Quotient`,
  `FormalGroup.mem_ker_hilbert90Quotient_iff`, `FormalGroup.sigmaNorm_hilbert90Quotient`,
  `FormalGroup.IsHeightTwoMoravaBase`, `FormalGroup.isHeightTwoMoravaBase_iff`,
  `FormalGroup.wittVectorGaloisFieldTwo_isHeightTwoMoravaBase`,
  `FormalGroup.fractionRingMapOfInvolutive`, `FormalGroup.fractionRing_isHeightTwoMoravaBase`.
* `FormalGroup.HeightTwoStabilizerAlg`, `FormalGroup.HeightTwoStabilizerAlg.instRing`,
  `FormalGroup.HeightTwoStabilizerAlg.ofScalar`, `FormalGroup.HeightTwoStabilizerAlg.genS`,
  `FormalGroup.HeightTwoStabilizerAlg.conj`, `FormalGroup.HeightTwoStabilizerAlg.rdet`,
  `FormalGroup.HeightTwoStabilizerAlg.rdetHom`,
  `FormalGroup.HeightTwoStabilizerAlg.isUnit_iff_isUnit_rdet`,
  `FormalGroup.HeightTwoStabilizerAlg.unitOfRdetUnit`,
  `FormalGroup.HeightTwoStabilizerAlg.isUnit_of_isUnit_a0_of_mem_jacobson`,
  `FormalGroup.HeightTwoStabilizerAlg.inlUnit`.
* `FormalGroup.devinatzHopkinsLogCoeff`, `FormalGroup.heightTwoDeformParam`,
  `FormalGroup.hazewinkelLogCoeff_heightTwoDeform_eq`, `FormalGroup.devinatzHopkinsRescaledSeq`,
  `FormalGroup.devinatzHopkinsRescaledSeq_eq_pow_mul_logCoeff`,
  `FormalGroup.devinatzHopkinsTransferMatrix`, `FormalGroup.det_devinatzHopkinsTransferMatrix`,
  `FormalGroup.devinatzHopkinsTransferProd`, `FormalGroup.devinatzHopkinsRescaledVec`,
  `FormalGroup.devinatzHopkinsRescaledVec_eq_transferProd_mulVec`, `FormalGroup.moebiusAction2x2`,
  `FormalGroup.devinatzHopkinsRatio`, `FormalGroup.devinatzHopkinsRatio_succ`,
  `FormalGroup.devinatzHopkinsRatio_eq_moebiusAction2x2_transferProd`.
* `FormalGroup.HeightTwoStabilizerAlg.cartierMatrix`,
  `FormalGroup.HeightTwoStabilizerAlg.cartierLinearAction`,
  `FormalGroup.HeightTwoStabilizerAlg.cartierNum`, `FormalGroup.HeightTwoStabilizerAlg.cartierDen`,
  `FormalGroup.HeightTwoStabilizerAlg.cartierMoebiusAction`,
  `FormalGroup.HeightTwoStabilizerAlg.coordInvolution`,
  `FormalGroup.HeightTwoStabilizerAlg.cartierMatrix_mul`,
  `FormalGroup.HeightTwoStabilizerAlg.div_eq_cartierMoebiusAction_iff`,
  `FormalGroup.HeightTwoStabilizerAlg.bott_element_transform_iff`,
  `FormalGroup.HeightTwoStabilizerAlg.bott_element_eq_div_of_isUnit`.
-/

@[expose] public section

namespace FormalGroup

/-! ### Involutive Morava bases, $\sigma$-norm, Hilbert-90 quotient, and Witt vectors -/

/-- A height-two Morava base $(R, \sigma, \pi)$ consists of a commutative ring $R$, an involutive
ring endomorphism $\sigma : R \to R$ ($\sigma^2 = \mathrm{id}$), and a $\sigma$-fixed element
$\pi \in R$ ($\sigma(\pi) = \pi$). -/
class IsHeightTwoMoravaBase {R : Type*} [CommRing R] (σ : R →+* R) (π : R) : Prop where
  /-- The endomorphism $\sigma$ is an involution: $\sigma(\sigma(x)) = x$ for all $x \in R$. -/
  involutive : Function.Involutive σ
  /-- The element $\pi$ is fixed by $\sigma$: $\sigma(\pi) = \pi$. -/
  map_pi : σ π = π

section MoravaBase
variable {R : Type*} [CommRing R]

/-- The $\sigma$-norm $N_\sigma(x) = x \cdot \sigma(x)$ for a ring endomorphism $\sigma$. -/
def sigmaNorm (σ : R →+* R) (x : R) : R := x * σ x

/-- Definitional unfolding of `FormalGroup.sigmaNorm`. -/
theorem sigmaNorm_def (σ : R →+* R) (x : R) : sigmaNorm σ x = x * σ x := rfl

@[simp, grind =] theorem sigmaNorm_zero (σ : R →+* R) : sigmaNorm σ 0 = 0 := by simp [sigmaNorm_def]

@[simp, grind =] theorem sigmaNorm_one (σ : R →+* R) : sigmaNorm σ 1 = 1 := by simp [sigmaNorm_def]

@[simp, grind =] theorem sigmaNorm_mul (σ : R →+* R) (x y : R) :
    sigmaNorm σ (x * y) = sigmaNorm σ x * sigmaNorm σ y := by
  simp only [sigmaNorm_def, map_mul]; ring

/-- The $\sigma$-norm bundled as a `MonoidWithZeroHom`. -/
def sigmaNormHom (σ : R →+* R) : R →*₀ R where
  toFun := sigmaNorm σ
  map_zero' := sigmaNorm_zero σ
  map_one' := sigmaNorm_one σ
  map_mul' := sigmaNorm_mul σ

/-- Definitional unfolding of `FormalGroup.sigmaNormHom`. -/
theorem sigmaNormHom_def (σ : R →+* R) :
    sigmaNormHom σ = ⟨⟨sigmaNorm σ, sigmaNorm_zero σ⟩, sigmaNorm_one σ, sigmaNorm_mul σ⟩ := rfl

@[simp, grind =] theorem sigmaNormHom_apply (σ : R →+* R) (x : R) :
    sigmaNormHom σ x = x * σ x := rfl

/-- If $x \in R$ is a unit, then its $\sigma$-norm $x \cdot \sigma(x)$ is a unit. -/
theorem isUnit_sigmaNorm_of_isUnit (σ : R →+* R) {x : R} (hx : IsUnit x) :
    IsUnit (sigmaNorm σ x) := hx.mul (hx.map σ)

/-- The Hilbert-90 quotient homomorphism $R^\times \to R^\times$, $u \mapsto \sigma(u) u^{-1}$. -/
def hilbert90Quotient (σ : R →+* R) : Rˣ →* Rˣ where
  toFun u := Units.map σ.toMonoidHom u * u⁻¹
  map_one' := by simp
  map_mul' u v := by simp only [map_mul, mul_inv]; ac_rfl

/-- Definitional unfolding of `FormalGroup.hilbert90Quotient`. -/
theorem hilbert90Quotient_def (σ : R →+* R) (u : Rˣ) :
    hilbert90Quotient σ u = Units.map σ.toMonoidHom u * u⁻¹ := rfl

@[simp, grind =] theorem val_hilbert90Quotient_apply (σ : R →+* R) (u : Rˣ) :
    (hilbert90Quotient σ u : R) = σ u * ↑u⁻¹ := rfl

/-- A unit `u : Rˣ` lies in the kernel of `hilbert90Quotient σ` iff `σ u = u`. -/
@[grind =] theorem mem_ker_hilbert90Quotient_iff (σ : R →+* R) (u : Rˣ) :
    u ∈ (hilbert90Quotient σ).ker ↔ σ u = u := by
  rw [MonoidHom.mem_ker, hilbert90Quotient_def, mul_inv_eq_one, Units.ext_iff]; rfl

/-- When $\sigma$ is involutive, every value of `hilbert90Quotient σ` has $\sigma$-norm $1$. -/
@[grind =]
theorem sigmaNorm_hilbert90Quotient {σ : R →+* R} (hσ : Function.Involutive σ) (u : Rˣ) :
    sigmaNorm σ (hilbert90Quotient σ u : R) = 1 := by
  rw [sigmaNorm_def, val_hilbert90Quotient_apply, map_mul, hσ (u : R)]
  calc
    σ (u : R) * ↑u⁻¹ * ((u : R) * σ ↑u⁻¹)
        = (σ (u : R) * σ ↑u⁻¹) * (↑u⁻¹ * (u : R)) := by ring
    _ = σ ((u : R) * ↑u⁻¹) * 1 := by rw [← map_mul, Units.inv_mul]
    _ = 1 := by simp

/-- Characterization of `IsHeightTwoMoravaBase σ π`: `σ` is involutive and fixes `π`. -/
@[simp, grind =] theorem isHeightTwoMoravaBase_iff (σ : R →+* R) (π : R) :
    IsHeightTwoMoravaBase σ π ↔ Function.Involutive σ ∧ σ π = π :=
  ⟨fun h ↦ ⟨h.involutive, h.map_pi⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Involution law $\sigma(\sigma(x)) = x$ for a height-two Morava base. -/
theorem sigma_sigma {σ : R →+* R} (π : R) [IsHeightTwoMoravaBase σ π] (x : R) :
    σ (σ x) = x := IsHeightTwoMoravaBase.involutive (π := π) x

@[simp, grind =] theorem sigma_pi {σ : R →+* R} {π : R} [IsHeightTwoMoravaBase σ π] :
    σ π = π := IsHeightTwoMoravaBase.map_pi (σ := σ) (π := π)

/-- Coordinate swap $(a, b) \mapsto (b, a)$ on $\mathbb{Z} \times \mathbb{Z}$, witnessing
nontriviality and non-tautology of `IsHeightTwoMoravaBase`. -/
def intProdSwapRingHom : ℤ × ℤ →+* ℤ × ℤ where
  toFun p := (p.2, p.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem intProdSwapRingHom_apply (p : ℤ × ℤ) :
    intProdSwapRingHom p = (p.2, p.1) := rfl

/-- Non-vacuity witness: on $\mathbb{Z} \times \mathbb{Z}$, coordinate swap is a nontrivial
involution (`σ ≠ id`) fixing $(p, p)$ for every $p \in \mathbb{Z}$. -/
theorem intProdSwap_isHeightTwoMoravaBase (p : ℤ) :
    IsHeightTwoMoravaBase intProdSwapRingHom (p, p) ∧
      intProdSwapRingHom ≠ RingHom.id (ℤ × ℤ) := by
  refine ⟨⟨fun ⟨_, _⟩ ↦ rfl, rfl⟩, fun h ↦ ?_⟩
  have h10 := DFunLike.congr_fun h (1, 0); simp at h10

/-- Non-tautology witness: on $\mathbb{Z} \times \mathbb{Z}$, $(1, 0)$ is not fixed by coordinate
swap, refuting `IsHeightTwoMoravaBase intProdSwapRingHom (1, 0)`. -/
theorem not_isHeightTwoMoravaBase_intProdSwap_one_zero :
    ¬ IsHeightTwoMoravaBase intProdSwapRingHom (1, 0) := fun h ↦ by
  have h1 : (0 : ℤ) = 1 := congrArg Prod.fst (h.map_pi : intProdSwapRingHom (1, 0) = (1, 0))
  omega

/-- Canonical Witt-vector instantiation: for every prime $p$, $W(\mathbb{F}_{p^2})$ with its
Frobenius endomorphism and uniformizer $p$ is a height-two Morava base. -/
theorem wittVectorGaloisFieldTwo_isHeightTwoMoravaBase (p : ℕ) [Fact p.Prime] :
    IsHeightTwoMoravaBase
      (WittVector.frobenius :
        WittVector p (GaloisField p 2) →+* WittVector p (GaloisField p 2))
      (p : WittVector p (GaloisField p 2)) := by
  refine ⟨fun x ↦ ?_, map_natCast _ p⟩
  ext n
  have hft : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide)]
  rw [WittVector.coeff_frobenius_charP, WittVector.coeff_frobenius_charP, ← pow_mul, ← sq,
    ← hcard, FiniteField.pow_card]
end MoravaBase

section FractionLift
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Lift of an involutive ring endomorphism $\sigma : R \to R$ on an integral domain $R$ to
`FractionRing R`. -/
noncomputable def fractionRingMapOfInvolutive (σ : R →+* R) (hσ : Function.Involutive σ) :
    FractionRing R →+* FractionRing R := IsFractionRing.map hσ.injective

/-- Definitional unfolding of `FormalGroup.fractionRingMapOfInvolutive`. -/
theorem fractionRingMapOfInvolutive_def (σ : R →+* R) (hσ : Function.Involutive σ) :
    fractionRingMapOfInvolutive σ hσ = IsFractionRing.map hσ.injective := rfl

@[simp, grind =] theorem fractionRingMapOfInvolutive_algebraMap (σ : R →+* R)
    (hσ : Function.Involutive σ) (x : R) :
    fractionRingMapOfInvolutive σ hσ (algebraMap R (FractionRing R) x) =
      algebraMap R (FractionRing R) (σ x) :=
  IsLocalization.map_eq (M := nonZeroDivisors R) (T := nonZeroDivisors R)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective σ hσ.injective) x

/-- Lifting a height-two Morava base $(R, \sigma, \pi)$ on an integral domain $R$ to
`FractionRing R` preserves `IsHeightTwoMoravaBase`. -/
theorem fractionRing_isHeightTwoMoravaBase (σ : R →+* R) (π : R) [h : IsHeightTwoMoravaBase σ π] :
    IsHeightTwoMoravaBase (fractionRingMapOfInvolutive σ h.involutive)
      (algebraMap R (FractionRing R) π) := by
  refine ⟨fun z ↦ ?_, by simp⟩
  have hcomp :
      (fractionRingMapOfInvolutive σ h.involutive).comp
          (fractionRingMapOfInvolutive σ h.involutive) =
        RingHom.id (FractionRing R) :=
    IsFractionRing.ringHom_ext (A := R) fun x ↦ by simp [h.involutive x]
  exact DFunLike.congr_fun hcomp z
end FractionLift

/-! ### Height-two Morava stabilizer algebra $\mathcal{O}_D(R, \sigma, \pi)$ -/

/-- The height-two Morava stabilizer algebra $\mathcal{O}_D(R, \sigma, \pi) = R \oplus R\,S$ over a
commutative ring $R$ with endomorphism $\sigma : R \to R$ and parameter $\pi \in R$, with twisted
multiplication determined by $S^2 = \pi$ and $\sigma(\omega)\,S = S\,\omega$. -/
@[ext]
structure HeightTwoStabilizerAlg {R : Type*} [CommRing R] (σ : R →+* R) (π : R) where
  /-- The scalar component $\alpha_0$ of $\alpha_0 + \alpha_1 S$. -/
  a0 : R
  /-- The $S$-component $\alpha_1$ of $\alpha_0 + \alpha_1 S$. -/
  a1 : R

namespace HeightTwoStabilizerAlg

section BasicOps
variable {R : Type*} [CommRing R] {σ : R →+* R} {π : R}

/-- Zero element $0 + 0 \cdot S$ of `HeightTwoStabilizerAlg σ π`. -/
instance instZero : Zero (HeightTwoStabilizerAlg σ π) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity $1 + 0 \cdot S$ of `HeightTwoStabilizerAlg σ π`. -/
instance instOne : One (HeightTwoStabilizerAlg σ π) := ⟨⟨1, 0⟩⟩

/-- Componentwise addition on `HeightTwoStabilizerAlg σ π`. -/
instance instAdd : Add (HeightTwoStabilizerAlg σ π) :=
  ⟨fun x y ↦ ⟨x.a0 + y.a0, x.a1 + y.a1⟩⟩

/-- Componentwise negation on `HeightTwoStabilizerAlg σ π`. -/
instance instNeg : Neg (HeightTwoStabilizerAlg σ π) := ⟨fun x ↦ ⟨-x.a0, -x.a1⟩⟩

/-- Componentwise subtraction on `HeightTwoStabilizerAlg σ π`. -/
instance instSub : Sub (HeightTwoStabilizerAlg σ π) :=
  ⟨fun x y ↦ ⟨x.a0 - y.a0, x.a1 - y.a1⟩⟩

/-- Natural-number scalar multiplication on `HeightTwoStabilizerAlg σ π`. -/
instance instSMulNat : SMul ℕ (HeightTwoStabilizerAlg σ π) :=
  ⟨fun n x ↦ ⟨n • x.a0, n • x.a1⟩⟩

/-- Integer scalar multiplication on `HeightTwoStabilizerAlg σ π`. -/
instance instSMulInt : SMul ℤ (HeightTwoStabilizerAlg σ π) :=
  ⟨fun n x ↦ ⟨n • x.a0, n • x.a1⟩⟩

/-- Twisted multiplication encoding $S^2 = \pi$ and $\sigma(\omega)\,S = S\,\omega$. -/
instance instMul : Mul (HeightTwoStabilizerAlg σ π) :=
  ⟨fun x y ↦ ⟨x.a0 * y.a0 + π * x.a1 * σ y.a1, x.a0 * y.a1 + x.a1 * σ y.a0⟩⟩

/-- Natural-number cast into `HeightTwoStabilizerAlg σ π`. -/
instance instNatCast : NatCast (HeightTwoStabilizerAlg σ π) := ⟨fun n ↦ ⟨n, 0⟩⟩

/-- Integer cast into `HeightTwoStabilizerAlg σ π`. -/
instance instIntCast : IntCast (HeightTwoStabilizerAlg σ π) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp, grind =] theorem zero_a0 : (0 : HeightTwoStabilizerAlg σ π).a0 = 0 := rfl

@[simp, grind =] theorem zero_a1 : (0 : HeightTwoStabilizerAlg σ π).a1 = 0 := rfl

@[simp, grind =] theorem one_a0 : (1 : HeightTwoStabilizerAlg σ π).a0 = 1 := rfl

@[simp, grind =] theorem one_a1 : (1 : HeightTwoStabilizerAlg σ π).a1 = 0 := rfl

@[simp, grind =] theorem add_a0 (x y : HeightTwoStabilizerAlg σ π) : (x + y).a0 = x.a0 + y.a0 := rfl

@[simp, grind =] theorem add_a1 (x y : HeightTwoStabilizerAlg σ π) : (x + y).a1 = x.a1 + y.a1 := rfl

@[simp, grind =] theorem neg_a0 (x : HeightTwoStabilizerAlg σ π) : (-x).a0 = -x.a0 := rfl

@[simp, grind =] theorem neg_a1 (x : HeightTwoStabilizerAlg σ π) : (-x).a1 = -x.a1 := rfl

@[simp, grind =] theorem sub_a0 (x y : HeightTwoStabilizerAlg σ π) : (x - y).a0 = x.a0 - y.a0 := rfl

@[simp, grind =] theorem sub_a1 (x y : HeightTwoStabilizerAlg σ π) : (x - y).a1 = x.a1 - y.a1 := rfl

@[simp, grind =] theorem nsmul_a0 (n : ℕ) (x : HeightTwoStabilizerAlg σ π) :
    (n • x).a0 = n • x.a0 := rfl

@[simp, grind =] theorem nsmul_a1 (n : ℕ) (x : HeightTwoStabilizerAlg σ π) :
    (n • x).a1 = n • x.a1 := rfl

@[simp, grind =] theorem zsmul_a0 (n : ℤ) (x : HeightTwoStabilizerAlg σ π) :
    (n • x).a0 = n • x.a0 := rfl

@[simp, grind =] theorem zsmul_a1 (n : ℤ) (x : HeightTwoStabilizerAlg σ π) :
    (n • x).a1 = n • x.a1 := rfl

@[simp, grind =] theorem mul_a0 (x y : HeightTwoStabilizerAlg σ π) :
    (x * y).a0 = x.a0 * y.a0 + π * x.a1 * σ y.a1 := rfl

@[simp, grind =] theorem mul_a1 (x y : HeightTwoStabilizerAlg σ π) :
    (x * y).a1 = x.a0 * y.a1 + x.a1 * σ y.a0 := rfl

@[simp, grind =] theorem natCast_a0 (n : ℕ) : (n : HeightTwoStabilizerAlg σ π).a0 = n := rfl

@[simp, grind =] theorem natCast_a1 (n : ℕ) : (n : HeightTwoStabilizerAlg σ π).a1 = 0 := rfl

@[simp, grind =] theorem intCast_a0 (n : ℤ) : (n : HeightTwoStabilizerAlg σ π).a0 = n := rfl

@[simp, grind =] theorem intCast_a1 (n : ℤ) : (n : HeightTwoStabilizerAlg σ π).a1 = 0 := rfl

/-- The canonical generator $S = 0 + 1 \cdot S \in \mathcal{O}_D(R, \sigma, \pi)$. -/
def genS (σ : R →+* R) (π : R) : HeightTwoStabilizerAlg σ π := ⟨0, 1⟩

@[simp, grind =] theorem genS_a0 : (genS σ π).a0 = 0 := rfl

@[simp, grind =] theorem genS_a1 : (genS σ π).a1 = 1 := rfl

/-- Conjugation $\overline{\alpha_0 + \alpha_1 S} = \sigma(\alpha_0) - \alpha_1 S$. -/
def conj (x : HeightTwoStabilizerAlg σ π) : HeightTwoStabilizerAlg σ π := ⟨σ x.a0, -x.a1⟩

/-- Definitional unfolding of `HeightTwoStabilizerAlg.conj`. -/
theorem conj_def (x : HeightTwoStabilizerAlg σ π) : x.conj = ⟨σ x.a0, -x.a1⟩ := rfl

@[simp, grind =] theorem conj_a0 (x : HeightTwoStabilizerAlg σ π) : x.conj.a0 = σ x.a0 := rfl

@[simp, grind =] theorem conj_a1 (x : HeightTwoStabilizerAlg σ π) : x.conj.a1 = -x.a1 := rfl

@[simp, grind =] theorem conj_zero : (0 : HeightTwoStabilizerAlg σ π).conj = 0 := by ext <;> simp

@[simp, grind =] theorem conj_one : (1 : HeightTwoStabilizerAlg σ π).conj = 1 := by ext <;> simp

@[simp, grind =] theorem conj_add (x y : HeightTwoStabilizerAlg σ π) :
    (x + y).conj = x.conj + y.conj := by ext <;> simp [add_comm]

@[simp, grind =] theorem conj_neg (x : HeightTwoStabilizerAlg σ π) :
    (-x).conj = -x.conj := by ext <;> simp

/-- The reduced determinant $\mathrm{rdet}(\alpha_0 + \alpha_1 S) =
\alpha_0 \sigma(\alpha_0) - \pi \alpha_1 \sigma(\alpha_1) \in R$. -/
def rdet (x : HeightTwoStabilizerAlg σ π) : R := x.a0 * σ x.a0 - π * x.a1 * σ x.a1

/-- Definitional unfolding of `HeightTwoStabilizerAlg.rdet`. -/
theorem rdet_def (x : HeightTwoStabilizerAlg σ π) :
    x.rdet = x.a0 * σ x.a0 - π * x.a1 * σ x.a1 := rfl

@[simp, grind =] theorem rdet_zero : (0 : HeightTwoStabilizerAlg σ π).rdet = 0 := by simp [rdet_def]

@[simp, grind =] theorem rdet_one : (1 : HeightTwoStabilizerAlg σ π).rdet = 1 := by simp [rdet_def]

@[simp, grind =] theorem rdet_genS : (genS σ π).rdet = -π := by simp [rdet_def]
end BasicOps

section RingStructure
variable {R : Type*} [CommRing R] {σ : R →+* R} {π : R} [IsHeightTwoMoravaBase σ π]

/-- Associative unital `Ring` structure on `HeightTwoStabilizerAlg σ π` over any height-two Morava
base $(R, \sigma, \pi)$. -/
instance instRing : Ring (HeightTwoStabilizerAlg σ π) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp <;> ring
  add_comm _ _ := by ext <;> simp [add_comm]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp <;> ring
  zsmul_neg' _ _ := by ext <;> simp [Int.negSucc_eq] <;> ring
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by
    ext
    · simp only [mul_a0, mul_a1, map_add, map_mul, sigma_sigma π]; ring
    · simp only [mul_a0, mul_a1, map_add, map_mul, sigma_sigma π, sigma_pi]; ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by
    ext <;> simp only [mul_a0, mul_a1, add_a0, add_a1, map_add] <;> ring
  right_distrib _ _ _ := by
    ext <;> simp only [mul_a0, mul_a1, add_a0, add_a1] <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp

variable (σ π) in
/-- Scalar ring homomorphism $R \hookrightarrow \mathcal{O}_D(R, \sigma, \pi)$,
$\omega \mapsto \omega + 0 \cdot S$. -/
def ofScalar : R →+* HeightTwoStabilizerAlg σ π where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp, grind =] theorem ofScalar_a0 (r : R) : (ofScalar σ π r).a0 = r := rfl

@[simp, grind =] theorem ofScalar_a1 (r : R) : (ofScalar σ π r).a1 = 0 := rfl

/-- The scalar embedding `ofScalar σ π` is injective. -/
theorem ofScalar_injective : Function.Injective (ofScalar σ π) := fun _ _ h ↦ congrArg a0 h

/-- Defining quadratic relation $S^2 = \pi$. -/
@[simp, grind =] theorem genS_mul_genS : genS σ π * genS σ π = ofScalar σ π π := by ext <;> simp

/-- Defining semilinear commutation relation $\sigma(\omega) S = S \omega$. -/
theorem ofScalar_sigma_mul_genS (ω : R) :
    ofScalar σ π (σ ω) * genS σ π = genS σ π * ofScalar σ π ω := by ext <;> simp

/-- Basis decomposition $x = \alpha_0 + \alpha_1 S$. -/
theorem eq_ofScalar_add_mul_genS (x : HeightTwoStabilizerAlg σ π) :
    x = ofScalar σ π x.a0 + ofScalar σ π x.a1 * genS σ π := by ext <;> simp

@[simp, grind =] theorem conj_conj (x : HeightTwoStabilizerAlg σ π) : x.conj.conj = x := by
  ext
  · simp [sigma_sigma π]
  · simp

/-- Conjugation is a ring anti-homomorphism: $\overline{x y} = \bar{y}\,\bar{x}$. -/
@[simp, grind =] theorem conj_mul_eq (x y : HeightTwoStabilizerAlg σ π) :
    (x * y).conj = y.conj * x.conj := by
  ext
  · simp only [conj_a0, conj_a1, mul_a0, map_add, map_mul, map_neg, sigma_sigma π, sigma_pi]; ring
  · simp only [conj_a0, conj_a1, mul_a1, sigma_sigma π]; ring

@[simp, grind =] theorem sigma_rdet (x : HeightTwoStabilizerAlg σ π) : σ x.rdet = x.rdet := by
  simp only [rdet_def, map_sub, map_mul, sigma_sigma π, sigma_pi]; ring

/-- Right norm identity $x \cdot \bar{x} = \mathrm{rdet}(x)$. -/
@[simp, grind =] theorem mul_conj (x : HeightTwoStabilizerAlg σ π) :
    x * x.conj = ofScalar σ π x.rdet := by
  ext
  · simp only [mul_a0, conj_a0, conj_a1, map_neg, ofScalar_a0, rdet_def]; ring
  · simp only [mul_a1, conj_a0, conj_a1, sigma_sigma π, ofScalar_a1]; ring

/-- Left norm identity $\bar{x} \cdot x = \mathrm{rdet}(x)$. -/
@[simp, grind =] theorem conj_mul (x : HeightTwoStabilizerAlg σ π) :
    x.conj * x = ofScalar σ π x.rdet := by
  ext
  · simp only [mul_a0, conj_a0, conj_a1, ofScalar_a0, rdet_def]; ring
  · simp only [mul_a1, conj_a0, conj_a1, ofScalar_a1]; ring

@[simp, grind =] theorem rdet_conj (x : HeightTwoStabilizerAlg σ π) : x.conj.rdet = x.rdet := by
  simp only [rdet_def, conj_a0, conj_a1, sigma_sigma π, map_neg]; ring

@[simp, grind =] theorem rdet_ofScalar (r : R) : (ofScalar σ π r).rdet = sigmaNorm σ r := by
  simp [rdet_def, sigmaNorm_def]

/-- Multiplicativity of the reduced determinant:
$\mathrm{rdet}(x y) = \mathrm{rdet}(x)\,\mathrm{rdet}(y)$. -/
@[simp, grind =] theorem rdet_mul (x y : HeightTwoStabilizerAlg σ π) :
    (x * y).rdet = x.rdet * y.rdet := by
  simp only [rdet_def, mul_a0, mul_a1, map_add, map_mul, sigma_sigma π, sigma_pi]; ring

variable (σ π) in
/-- The reduced determinant bundled as a `MonoidWithZeroHom`. -/
def rdetHom : HeightTwoStabilizerAlg σ π →*₀ R where
  toFun := rdet
  map_zero' := rdet_zero
  map_one' := rdet_one
  map_mul' := rdet_mul

@[simp, grind =] theorem rdetHom_apply (x : HeightTwoStabilizerAlg σ π) :
    rdetHom σ π x = x.rdet := rfl

/-- Elements fixed by $\sigma$ embed into the center of `HeightTwoStabilizerAlg σ π`. -/
theorem ofScalar_mul_comm_of_fixed {r : R} (hr : σ r = r) (x : HeightTwoStabilizerAlg σ π) :
    ofScalar σ π r * x = x * ofScalar σ π r := by ext <;> simp [hr, mul_comm]

/-- Explicit unit constructor in `(HeightTwoStabilizerAlg σ π)ˣ` from a unit witness for
`x.rdet`, with inverse `x.conj * ofScalar σ π ↑u⁻¹`. -/
def unitOfRdetUnit (x : HeightTwoStabilizerAlg σ π) {u : Rˣ} (hu : (u : R) = x.rdet) :
    (HeightTwoStabilizerAlg σ π)ˣ where
  val := x
  inv := x.conj * ofScalar σ π ↑u⁻¹
  val_inv := by rw [← mul_assoc, mul_conj, ← map_mul, ← hu, Units.mul_inv, map_one]
  inv_val := by
    have hσu : σ (↑u⁻¹ : R) = ↑u⁻¹ := by
      have h1 : σ (u : R) = (u : R) := by rw [hu, sigma_rdet]
      calc
        σ (↑u⁻¹ : R) = σ (↑u⁻¹ : R) * ((u : R) * ↑u⁻¹) := by simp
        _ = (σ (↑u⁻¹ : R) * σ (u : R)) * ↑u⁻¹ := by rw [h1, mul_assoc]
        _ = σ ((↑u⁻¹ : R) * (u : R)) * ↑u⁻¹ := by rw [← map_mul]
        _ = ↑u⁻¹ := by simp
    rw [mul_assoc, ofScalar_mul_comm_of_fixed hσu x, ← mul_assoc, conj_mul,
      ← map_mul, ← hu, Units.mul_inv, map_one]

@[simp, grind =] theorem val_unitOfRdetUnit (x : HeightTwoStabilizerAlg σ π) {u : Rˣ}
    (hu : (u : R) = x.rdet) : (unitOfRdetUnit x hu : HeightTwoStabilizerAlg σ π) = x := rfl

@[simp, grind =] theorem inv_unitOfRdetUnit (x : HeightTwoStabilizerAlg σ π) {u : Rˣ}
    (hu : (u : R) = x.rdet) :
    (↑(unitOfRdetUnit x hu)⁻¹ : HeightTwoStabilizerAlg σ π) = x.conj * ofScalar σ π ↑u⁻¹ := rfl

/-- Exact unit criterion: $x \in \mathcal{O}_D(R, \sigma, \pi)$ is a unit iff
$\mathrm{rdet}(x) \in R$ is a unit. -/
theorem isUnit_iff_isUnit_rdet (x : HeightTwoStabilizerAlg σ π) : IsUnit x ↔ IsUnit x.rdet :=
  ⟨fun hx ↦ hx.map (rdetHom σ π), fun ⟨u, hu⟩ ↦ ⟨unitOfRdetUnit x (u := u) hu, rfl⟩⟩

/-- Jacobson-radical unit criterion: if $\alpha_0 \in R^\times$ and $\pi \in J(R)$, then
$\alpha_0 + \alpha_1 S$ is a unit in $\mathcal{O}_D(R, \sigma, \pi)$. -/
theorem isUnit_of_isUnit_a0_of_mem_jacobson {x : HeightTwoStabilizerAlg σ π}
    (ha0 : IsUnit x.a0) (hπ : π ∈ Ring.jacobson R) : IsUnit x := by
  rw [isUnit_iff_isUnit_rdet, rdet_def]
  obtain ⟨u, hu⟩ := isUnit_sigmaNorm_of_isUnit σ ha0
  have h1 : IsUnit (π * (-(x.a1 * σ x.a1 * ↑u⁻¹)) + 1) := (Ring.mem_jacobson_iff.mp hπ) _
  have heq : x.a0 * σ x.a0 - π * x.a1 * σ x.a1 =
      (u : R) * (π * (-(x.a1 * σ x.a1 * ↑u⁻¹)) + 1) := by
    calc
      x.a0 * σ x.a0 - π * x.a1 * σ x.a1
          = (u : R) - π * x.a1 * σ x.a1 * ((u : R) * ↑u⁻¹) := by
            rw [Units.mul_inv, mul_one, hu, sigmaNorm_def]
      _ = (u : R) * (π * (-(x.a1 * σ x.a1 * ↑u⁻¹)) + 1) := by ring
  rw [heq]; exact u.isUnit.mul h1

/-- Nilpotent specialization: if $\alpha_0 \in R^\times$ and $\pi$ is nilpotent, then
$\alpha_0 + \alpha_1 S$ is a unit in $\mathcal{O}_D(R, \sigma, \pi)$. -/
theorem isUnit_of_isUnit_a0_of_isNilpotent {x : HeightTwoStabilizerAlg σ π}
    (ha0 : IsUnit x.a0) (hπ : IsNilpotent π) : IsUnit x := by
  refine isUnit_of_isUnit_a0_of_mem_jacobson ha0 ?_
  rw [← Ideal.jacobson_bot]
  exact Ideal.radical_le_jacobson (Ideal.mem_radical_iff.mpr hπ)

variable (σ π) in
/-- Canonical group homomorphism $R^\times \hookrightarrow \mathcal{O}_D(R, \sigma, \pi)^\times$. -/
def inlUnit : Rˣ →* (HeightTwoStabilizerAlg σ π)ˣ := Units.map (ofScalar σ π).toMonoidHom

@[simp, grind =] theorem val_inlUnit_apply (u : Rˣ) :
    (inlUnit σ π u : HeightTwoStabilizerAlg σ π) = ofScalar σ π u := rfl

/-- The unit subgroup embedding $R^\times \hookrightarrow \mathcal{O}_D(R, \sigma, \pi)^\times$
is injective. -/
theorem inlUnit_injective : Function.Injective (inlUnit σ π) := fun _ _ h ↦
  Units.ext (ofScalar_injective (congrArg Units.val h))
end RingStructure

end HeightTwoStabilizerAlg

/-! ### Devinatz–Hopkins logarithm recursion, Hazewinkel bridge, and transfer matrices -/

section DevinatzHopkins
variable {K : Type*} [CommRing K]

/-- The Devinatz–Hopkins height-two logarithm coefficient sequence $(m_n)_{n \ge 0}$:
$m_0 = 1$, $m_1 = u_1 \pi^{-1}$, and
$m_{n + 2} = u_1^{q^{n + 1}} \pi^{-1} m_{n + 1} + \pi^{-1} m_n$. -/
def devinatzHopkinsLogCoeff (π_inv : K) (q : ℕ) (u₁ : K) : ℕ → K
  | 0 => 1
  | 1 => u₁ * π_inv
  | n + 2 =>
      u₁ ^ (q ^ (n + 1)) * π_inv * devinatzHopkinsLogCoeff π_inv q u₁ (n + 1) +
        π_inv * devinatzHopkinsLogCoeff π_inv q u₁ n

@[simp, grind =] theorem devinatzHopkinsLogCoeff_zero (π_inv : K) (q : ℕ) (u₁ : K) :
    devinatzHopkinsLogCoeff π_inv q u₁ 0 = 1 := rfl

@[simp, grind =] theorem devinatzHopkinsLogCoeff_one (π_inv : K) (q : ℕ) (u₁ : K) :
    devinatzHopkinsLogCoeff π_inv q u₁ 1 = u₁ * π_inv := rfl

@[simp, grind =] theorem devinatzHopkinsLogCoeff_add_two (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsLogCoeff π_inv q u₁ (n + 2) =
      u₁ ^ (q ^ (n + 1)) * π_inv * devinatzHopkinsLogCoeff π_inv q u₁ (n + 1) +
        π_inv * devinatzHopkinsLogCoeff π_inv q u₁ n := rfl

/-- Height-two Lubin–Tate deformation parameter family $(u_1, 1, 0, 0, \dots)$. -/
def heightTwoDeformParam (u₁ : K) : ℕ+ → K :=
  fun k ↦ if k = 1 then u₁ else if k = 2 then 1 else 0

@[simp, grind =] theorem heightTwoDeformParam_apply (u₁ : K) (k : ℕ+) :
    heightTwoDeformParam u₁ k = if k = 1 then u₁ else if k = 2 then 1 else 0 := rfl

/-- Exact Hazewinkel bridge: over any commutative $\mathbb{Q}$-algebra $K$ and $p \ne 0$,
`TauCeti.hazewinkelLogCoeff p (heightTwoDeformParam u₁)` equals
`devinatzHopkinsLogCoeff ((p : ℚ)⁻¹ • 1) p u₁` termwise. -/
theorem hazewinkelLogCoeff_heightTwoDeform_eq [Algebra ℚ K] {p : ℕ} (hp : p ≠ 0)
    (u₁ : K) (n : ℕ) :
    TauCeti.hazewinkelLogCoeff p (heightTwoDeformParam u₁) n =
      devinatzHopkinsLogCoeff ((p : ℚ)⁻¹ • (1 : K)) p u₁ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [TauCeti.hazewinkelLogCoeff_one, devinatzHopkinsLogCoeff_one, heightTwoDeformParam_apply]
      simp [Algebra.smul_def, mul_comm]
    | n + 2 =>
      rw [TauCeti.hazewinkelLogCoeff_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero :
          ∑ i ∈ Finset.range n,
              TauCeti.hazewinkelLogCoeff p (heightTwoDeformParam u₁) i *
                heightTwoDeformParam u₁ (n + 1 - i).succPNat ^ p ^ i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' : i < n := Finset.mem_range.mp hi
        have h1 : (n + 1 - i).succPNat ≠ 1 := fun h ↦ by
          have hv := congrArg PNat.val h
          simp only [Nat.succPNat_coe, PNat.val_ofNat] at hv; omega
        have h2 : (n + 1 - i).succPNat ≠ 2 := fun h ↦ by
          have hv := congrArg PNat.val h
          simp only [Nat.succPNat_coe, PNat.val_ofNat] at hv; omega
        simp [heightTwoDeformParam_apply, h1, h2, zero_pow (pow_ne_zero i hp)]
      rw [hzero, _root_.zero_add,
        show (n + 1 - (n + 1)).succPNat = 1 from PNat.eq (by simp),
        show (n + 1 - n).succPNat = 2 from PNat.eq (by simp)]
      have h12 : (2 : ℕ+) ≠ 1 := by decide
      simp only [heightTwoDeformParam_apply, ↓reduceIte, h12, one_pow, mul_one]
      rw [ih n (by omega), ih (n + 1) (by omega), devinatzHopkinsLogCoeff_add_two, smul_add]
      simp only [Algebra.smul_def, mul_one]; ring

/-- The rescaled Devinatz–Hopkins sequence $(M_n)_{n \ge 0}$ with $M_0 = 1$, $M_1 = u_1$, and
coupled even/odd recurrences. -/
def devinatzHopkinsRescaledSeq (π_inv : K) (q : ℕ) (u₁ : K) : ℕ → K
  | 0 => 1
  | 1 => u₁
  | n + 2 =>
      if n % 2 = 0 then
        devinatzHopkinsRescaledSeq π_inv q u₁ n +
          π_inv * u₁ ^ (q ^ (n + 1)) * devinatzHopkinsRescaledSeq π_inv q u₁ (n + 1)
      else
        u₁ ^ (q ^ (n + 1)) * devinatzHopkinsRescaledSeq π_inv q u₁ (n - 1) +
          (1 + π_inv * u₁ ^ (q ^ n + q ^ (n + 1))) * devinatzHopkinsRescaledSeq π_inv q u₁ n

@[simp, grind =] theorem devinatzHopkinsRescaledSeq_zero (π_inv : K) (q : ℕ) (u₁ : K) :
    devinatzHopkinsRescaledSeq π_inv q u₁ 0 = 1 := by rw [devinatzHopkinsRescaledSeq]

@[simp, grind =] theorem devinatzHopkinsRescaledSeq_one (π_inv : K) (q : ℕ) (u₁ : K) :
    devinatzHopkinsRescaledSeq π_inv q u₁ 1 = u₁ := by rw [devinatzHopkinsRescaledSeq]

/-- Even-step recurrence: $M_{2(n+1)} = M_{2n} + \pi^{-1} u_1^{q^{2n+1}} M_{2n+1}$. -/
theorem devinatzHopkinsRescaledSeq_two_mul (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRescaledSeq π_inv q u₁ (2 * (n + 1)) =
      devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n) +
        π_inv * u₁ ^ (q ^ (2 * n + 1)) * devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n + 1) := by
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, devinatzHopkinsRescaledSeq]; simp

/-- Odd-step recurrence:
$M_{2(n+1)+1} = u_1^{q^{2n+2}} M_{2n} + (1 + \pi^{-1} u_1^{q^{2n+1} + q^{2n+2}}) M_{2n+1}$. -/
theorem devinatzHopkinsRescaledSeq_two_mul_add_one (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRescaledSeq π_inv q u₁ (2 * (n + 1) + 1) =
      u₁ ^ (q ^ (2 * n + 2)) * devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n) +
        (1 + π_inv * u₁ ^ (q ^ (2 * n + 1) + q ^ (2 * n + 2))) *
          devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n + 1) := by
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, devinatzHopkinsRescaledSeq]
  simp [show 2 * n + 1 - 1 = 2 * n by omega]

/-- Rescaling identity: whenever $\pi \cdot \pi^{-1} = 1$,
$M_n = \pi^{\lfloor (n + 1) / 2 \rfloor} m_n$ for all $n \in \mathbb{N}$. -/
theorem devinatzHopkinsRescaledSeq_eq_pow_mul_logCoeff {π π_inv : K} (hπ : π * π_inv = 1)
    (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRescaledSeq π_inv q u₁ n =
      π ^ ((n + 1) / 2) * devinatzHopkinsLogCoeff π_inv q u₁ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [devinatzHopkinsRescaledSeq_one, devinatzHopkinsLogCoeff_one]
      rw [show (1 + 1) / 2 = 1 from rfl, pow_one, mul_left_comm, hπ, mul_one]
    | n + 2 =>
      by_cases hn : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hstep : 2 * k + 2 = 2 * (k + 1) := by omega
        rw [hstep, devinatzHopkinsRescaledSeq_two_mul,
          ih (2 * k) (by omega), ih (2 * k + 1) (by omega), ← hstep,
          devinatzHopkinsLogCoeff_add_two, show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 2 + 1) / 2 = k + 1 by omega]
        set a := devinatzHopkinsLogCoeff π_inv q u₁ (2 * k)
        set b := devinatzHopkinsLogCoeff π_inv q u₁ (2 * k + 1)
        set s := u₁ ^ (q ^ (2 * k + 1))
        calc
          π ^ k * a + π_inv * s * (π ^ (k + 1) * b)
              = π ^ k * (π * π_inv) * a + π ^ (k + 1) * (s * π_inv * b) := by rw [hπ]; ring
          _ = π ^ (k + 1) * (s * π_inv * b + π_inv * a) := by rw [pow_succ]; ring
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hstep : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [hstep, devinatzHopkinsRescaledSeq_two_mul_add_one,
          ih (2 * k) (by omega), ih (2 * k + 1) (by omega), ← hstep,
          devinatzHopkinsLogCoeff_add_two, devinatzHopkinsLogCoeff_add_two,
          show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
          show (2 * k + 1 + 2 + 1) / 2 = k + 2 by omega,
          pow_add u₁ (q ^ (2 * k + 1)) (q ^ (2 * k + 2))]
        set a := devinatzHopkinsLogCoeff π_inv q u₁ (2 * k)
        set b := devinatzHopkinsLogCoeff π_inv q u₁ (2 * k + 1)
        set s := u₁ ^ (q ^ (2 * k + 1))
        set t := u₁ ^ (q ^ (2 * k + 2))
        calc
          t * (π ^ k * a) + (1 + π_inv * (s * t)) * (π ^ (k + 1) * b)
              = t * (π ^ k * (π * π_inv) * (π * π_inv) * a) +
                  (π ^ (k + 1) * (π * π_inv) +
                    π ^ (k + 1) * (π * π_inv) * (π_inv * (s * t))) * b := by
                rw [hπ]; ring
          _ = π ^ (k + 2) * (t * π_inv * (s * π_inv * b + π_inv * a) + π_inv * b) := by
                rw [pow_succ π (k + 1), pow_succ π k]; ring

/-- The $2 \times 2$ unimodular Devinatz–Hopkins transfer matrix $T_i \in \mathrm{SL}_2(K)$ for
$i \ge 1$ (and $1$ at $i = 0$). -/
def devinatzHopkinsTransferMatrix (π_inv : K) (q : ℕ) (u₁ : K) (i : ℕ) :
    Matrix (Fin 2) (Fin 2) K :=
  if i = 0 then 1
  else
    Matrix.of fun r c ↦ match r, c with
      | 0, 0 => 1 + π_inv * u₁ ^ (q ^ (2 * i) + q ^ (2 * i - 1))
      | 0, 1 => u₁ ^ (q ^ (2 * i))
      | 1, 0 => π_inv * u₁ ^ (q ^ (2 * i - 1))
      | 1, 1 => 1

@[simp, grind =] theorem devinatzHopkinsTransferMatrix_zero (π_inv : K) (q : ℕ) (u₁ : K) :
    devinatzHopkinsTransferMatrix π_inv q u₁ 0 = 1 := rfl

@[simp, grind =] theorem devinatzHopkinsTransferMatrix_succ_00 (π_inv : K) (q : ℕ) (u₁ : K)
    (n : ℕ) : devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1) 0 0 =
      1 + π_inv * u₁ ^ (q ^ (2 * (n + 1)) + q ^ (2 * n + 1)) := by
  simp [devinatzHopkinsTransferMatrix, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

@[simp, grind =] theorem devinatzHopkinsTransferMatrix_succ_01 (π_inv : K) (q : ℕ) (u₁ : K)
    (n : ℕ) : devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1) 0 1 =
      u₁ ^ (q ^ (2 * (n + 1))) := by simp [devinatzHopkinsTransferMatrix]

@[simp, grind =] theorem devinatzHopkinsTransferMatrix_succ_10 (π_inv : K) (q : ℕ) (u₁ : K)
    (n : ℕ) : devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1) 1 0 =
      π_inv * u₁ ^ (q ^ (2 * n + 1)) := by
  simp [devinatzHopkinsTransferMatrix, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

@[simp, grind =] theorem devinatzHopkinsTransferMatrix_succ_11 (π_inv : K) (q : ℕ) (u₁ : K)
    (n : ℕ) : devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1) 1 1 = 1 := by
  simp [devinatzHopkinsTransferMatrix]

/-- Every Devinatz–Hopkins transfer matrix has determinant $1$. -/
@[simp, grind =]
theorem det_devinatzHopkinsTransferMatrix (π_inv : K) (q : ℕ) (u₁ : K) (i : ℕ) :
    (devinatzHopkinsTransferMatrix π_inv q u₁ i).det = 1 := by
  cases i with
  | zero => simp
  | succ n =>
    rw [Matrix.det_fin_two, devinatzHopkinsTransferMatrix_succ_00,
      devinatzHopkinsTransferMatrix_succ_01, devinatzHopkinsTransferMatrix_succ_10,
      devinatzHopkinsTransferMatrix_succ_11, pow_add]; ring

/-- The partial product $P_n = T_n \cdots T_1$ of Devinatz–Hopkins transfer matrices. -/
def devinatzHopkinsTransferProd (π_inv : K) (q : ℕ) (u₁ : K) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | n + 1 =>
      devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1) *
        devinatzHopkinsTransferProd π_inv q u₁ n

@[simp, grind =] theorem devinatzHopkinsTransferProd_zero (π_inv : K) (q : ℕ) (u₁ : K) :
    devinatzHopkinsTransferProd π_inv q u₁ 0 = 1 := rfl

@[simp, grind =] theorem devinatzHopkinsTransferProd_succ (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsTransferProd π_inv q u₁ (n + 1) =
      devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1) *
        devinatzHopkinsTransferProd π_inv q u₁ n := rfl

/-- Every partial product of Devinatz–Hopkins transfer matrices has determinant $1$. -/
@[simp, grind =]
theorem det_devinatzHopkinsTransferProd (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    (devinatzHopkinsTransferProd π_inv q u₁ n).det = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [devinatzHopkinsTransferProd_succ, Matrix.det_mul,
      det_devinatzHopkinsTransferMatrix, ih, mul_one]

/-- The $n$-th rescaled vector $(M_{2n + 1}, M_{2n}) \in K^2$. -/
def devinatzHopkinsRescaledVec (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) : Fin 2 → K :=
  fun r ↦ match r with
    | 0 => devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n + 1)
    | 1 => devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n)

@[simp, grind =] theorem devinatzHopkinsRescaledVec_zero (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRescaledVec π_inv q u₁ n 0 =
      devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n + 1) := rfl

@[simp, grind =] theorem devinatzHopkinsRescaledVec_one (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRescaledVec π_inv q u₁ n 1 =
      devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n) := rfl

/-- One-step transfer matrix identity: $v_{n + 1} = T_{n + 1} v_n$. -/
theorem devinatzHopkinsRescaledVec_succ (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRescaledVec π_inv q u₁ (n + 1) =
      (devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1)).mulVec
        (devinatzHopkinsRescaledVec π_inv q u₁ n) := by
  funext r
  fin_cases r
  · change devinatzHopkinsRescaledVec π_inv q u₁ (n + 1) 0 =
      (devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1)).mulVec
        (devinatzHopkinsRescaledVec π_inv q u₁ n) 0
    simp only [devinatzHopkinsRescaledVec_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      devinatzHopkinsTransferMatrix_succ_00, devinatzHopkinsTransferMatrix_succ_01,
      devinatzHopkinsRescaledVec_one, devinatzHopkinsRescaledSeq_two_mul_add_one]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, add_comm (q ^ (2 * n + 2))]; ring
  · change devinatzHopkinsRescaledVec π_inv q u₁ (n + 1) 1 =
      (devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1)).mulVec
        (devinatzHopkinsRescaledVec π_inv q u₁ n) 1
    simp only [devinatzHopkinsRescaledVec_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      devinatzHopkinsTransferMatrix_succ_10, devinatzHopkinsTransferMatrix_succ_11,
      devinatzHopkinsRescaledVec_zero, devinatzHopkinsRescaledSeq_two_mul]; ring

/-- Iterated transfer matrix product formula: $v_n = P_n v_0$. -/
theorem devinatzHopkinsRescaledVec_eq_transferProd_mulVec (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRescaledVec π_inv q u₁ n =
      (devinatzHopkinsTransferProd π_inv q u₁ n).mulVec
        (devinatzHopkinsRescaledVec π_inv q u₁ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [devinatzHopkinsRescaledVec_succ, ih, devinatzHopkinsTransferProd_succ,
      Matrix.mulVec_mulVec]

/-- Möbius fractional linear action of a $2 \times 2$ matrix $A$ over $K$ via `Ring.inverse`:
$(A_{00} z + A_{01}) (A_{10} z + A_{11})^{-1}$. -/
noncomputable def moebiusAction2x2 (A : Matrix (Fin 2) (Fin 2) K) (z : K) : K :=
  (A 0 0 * z + A 0 1) * Ring.inverse (A 1 0 * z + A 1 1)

/-- Definitional unfolding of `FormalGroup.moebiusAction2x2`. -/
theorem moebiusAction2x2_def (A : Matrix (Fin 2) (Fin 2) K) (z : K) :
    moebiusAction2x2 A z = (A 0 0 * z + A 0 1) * Ring.inverse (A 1 0 * z + A 1 1) := rfl

@[simp, grind =] theorem moebiusAction2x2_one (z : K) :
    moebiusAction2x2 (1 : Matrix (Fin 2) (Fin 2) K) z = z := by simp [moebiusAction2x2_def]

/-- Projective compatibility: for $v = (v_0, v_1)$ with $v_1$ a unit,
$(A v)_0 (A v)_1^{-1} = A \cdot (v_0 v_1^{-1})$. -/
theorem moebiusAction2x2_mulVec_ratio (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K)
    (hv1 : IsUnit (v 1)) :
    A.mulVec v 0 * Ring.inverse (A.mulVec v 1) =
      moebiusAction2x2 A (v 0 * Ring.inverse (v 1)) := by
  rw [moebiusAction2x2_def]
  have hv_inv : Ring.inverse (v 1) * v 1 = 1 := Ring.inverse_mul_cancel _ hv1
  have hrow : ∀ r : Fin 2, A.mulVec v r = (A r 0 * (v 0 * Ring.inverse (v 1)) + A r 1) * v 1 := by
    intro r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc
      A r 0 * v 0 + A r 1 * v 1 = A r 0 * v 0 * (Ring.inverse (v 1) * v 1) + A r 1 * v 1 := by
        rw [hv_inv, mul_one]
      _ = (A r 0 * (v 0 * Ring.inverse (v 1)) + A r 1) * v 1 := by ring
  rw [hrow 0, hrow 1, Ring.inverse_mul (Or.inr hv1)]
  calc
    (A 0 0 * (v 0 * Ring.inverse (v 1)) + A 0 1) * v 1 *
        (Ring.inverse (v 1) * Ring.inverse (A 1 0 * (v 0 * Ring.inverse (v 1)) + A 1 1))
        = (A 0 0 * (v 0 * Ring.inverse (v 1)) + A 0 1) * (Ring.inverse (v 1) * v 1) *
            Ring.inverse (A 1 0 * (v 0 * Ring.inverse (v 1)) + A 1 1) := by ring
    _ = (A 0 0 * (v 0 * Ring.inverse (v 1)) + A 0 1) *
          Ring.inverse (A 1 0 * (v 0 * Ring.inverse (v 1)) + A 1 1) := by rw [hv_inv, mul_one]

/-- The $n$-th Devinatz–Hopkins consecutive ratio $r_n = M_{2n + 1} \cdot M_{2n}^{-1}$. -/
noncomputable def devinatzHopkinsRatio (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) : K :=
  devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n + 1) *
    Ring.inverse (devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n))

/-- Definitional unfolding of `FormalGroup.devinatzHopkinsRatio`. -/
theorem devinatzHopkinsRatio_def (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ) :
    devinatzHopkinsRatio π_inv q u₁ n =
      devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n + 1) *
        Ring.inverse (devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n)) := rfl

@[simp, grind =] theorem devinatzHopkinsRatio_zero (π_inv : K) (q : ℕ) (u₁ : K) :
    devinatzHopkinsRatio π_inv q u₁ 0 = u₁ := by simp [devinatzHopkinsRatio_def]

/-- One-step Möbius recurrence $r_{n + 1} = T_{n + 1} \cdot r_n$, guarded by invertibility of
$M_{2n}$. -/
theorem devinatzHopkinsRatio_succ (π_inv : K) (q : ℕ) (u₁ : K) (n : ℕ)
    (hn : IsUnit (devinatzHopkinsRescaledSeq π_inv q u₁ (2 * n))) :
    devinatzHopkinsRatio π_inv q u₁ (n + 1) =
      moebiusAction2x2 (devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1))
        (devinatzHopkinsRatio π_inv q u₁ n) := by
  have h := moebiusAction2x2_mulVec_ratio (devinatzHopkinsTransferMatrix π_inv q u₁ (n + 1))
    (devinatzHopkinsRescaledVec π_inv q u₁ n) hn
  rw [← devinatzHopkinsRescaledVec_succ] at h; exact h

/-- Closed-form Möbius product formula: $r_n = P_n \cdot u_1$. -/
theorem devinatzHopkinsRatio_eq_moebiusAction2x2_transferProd (π_inv : K) (q : ℕ) (u₁ : K)
    (n : ℕ) :
    devinatzHopkinsRatio π_inv q u₁ n =
      moebiusAction2x2 (devinatzHopkinsTransferProd π_inv q u₁ n) u₁ := by
  have h1 : IsUnit (devinatzHopkinsRescaledVec π_inv q u₁ 0 1) := by
    simp [devinatzHopkinsRescaledVec_one]
  have h := moebiusAction2x2_mulVec_ratio (devinatzHopkinsTransferProd π_inv q u₁ n)
    (devinatzHopkinsRescaledVec π_inv q u₁ 0) h1
  rw [← devinatzHopkinsRescaledVec_eq_transferProd_mulVec] at h
  simpa [devinatzHopkinsRatio_def] using h
end DevinatzHopkins

/-! ### Devinatz–Gross–Hopkins Cartier coordinate actions -/

namespace HeightTwoStabilizerAlg
section CartierAction
variable {R : Type*} [CommRing R] {σ : R →+* R} {π : R}

/-- The $2 \times 2$ Cartier action matrix of $g = \alpha_0 + \alpha_1 S$:
$C(g) = \begin{pmatrix} \sigma(\alpha_0) & \pi \alpha_1 \\ \sigma(\alpha_1) & \alpha_0
\end{pmatrix}$. -/
def cartierMatrix (g : HeightTwoStabilizerAlg σ π) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => σ g.a0
    | 0, 1 => π * g.a1
    | 1, 0 => σ g.a1
    | 1, 1 => g.a0

@[simp, grind =] theorem cartierMatrix_00 (g : HeightTwoStabilizerAlg σ π) :
    g.cartierMatrix 0 0 = σ g.a0 := rfl

@[simp, grind =] theorem cartierMatrix_01 (g : HeightTwoStabilizerAlg σ π) :
    g.cartierMatrix 0 1 = π * g.a1 := rfl

@[simp, grind =] theorem cartierMatrix_10 (g : HeightTwoStabilizerAlg σ π) :
    g.cartierMatrix 1 0 = σ g.a1 := rfl

@[simp, grind =] theorem cartierMatrix_11 (g : HeightTwoStabilizerAlg σ π) :
    g.cartierMatrix 1 1 = g.a0 := rfl

@[simp, grind =] theorem cartierMatrix_one : (1 : HeightTwoStabilizerAlg σ π).cartierMatrix = 1 :=
  by ext r c; fin_cases r <;> fin_cases c <;> simp

@[simp, grind =] theorem det_cartierMatrix (g : HeightTwoStabilizerAlg σ π) :
    g.cartierMatrix.det = g.rdet := by
  rw [Matrix.det_fin_two, cartierMatrix_00, cartierMatrix_01, cartierMatrix_10, cartierMatrix_11,
    rdet_def]; ring

/-- The Devinatz–Gross–Hopkins Cartier linear action of $g = \alpha_0 + \alpha_1 S$ on $M \times M$
for any $R$-module $M$:
$(\sigma(\alpha_0) x + \pi \alpha_1 y,\; \sigma(\alpha_1) x + \alpha_0 y)$. -/
def cartierLinearAction {M : Type*} [AddCommGroup M] [Module R M]
    (g : HeightTwoStabilizerAlg σ π) (p : M × M) : M × M :=
  (σ g.a0 • p.1 + (π * g.a1) • p.2, σ g.a1 • p.1 + g.a0 • p.2)

/-- Definitional unfolding of `HeightTwoStabilizerAlg.cartierLinearAction`. -/
theorem cartierLinearAction_def {M : Type*} [AddCommGroup M] [Module R M]
    (g : HeightTwoStabilizerAlg σ π) (p : M × M) :
    g.cartierLinearAction p =
      (σ g.a0 • p.1 + (π * g.a1) • p.2, σ g.a1 • p.1 + g.a0 • p.2) := rfl

@[simp, grind =] theorem cartierLinearAction_fst {M : Type*} [AddCommGroup M] [Module R M]
    (g : HeightTwoStabilizerAlg σ π) (p : M × M) :
    (g.cartierLinearAction p).1 = σ g.a0 • p.1 + (π * g.a1) • p.2 := rfl

@[simp, grind =] theorem cartierLinearAction_snd {M : Type*} [AddCommGroup M] [Module R M]
    (g : HeightTwoStabilizerAlg σ π) (p : M × M) :
    (g.cartierLinearAction p).2 = σ g.a1 • p.1 + g.a0 • p.2 := rfl

@[simp, grind =] theorem cartierLinearAction_one {M : Type*} [AddCommGroup M] [Module R M]
    (p : M × M) : (1 : HeightTwoStabilizerAlg σ π).cartierLinearAction p = p := by ext <;> simp

/-- The Cartier numerator $\sigma(\alpha_0) z + \pi \alpha_1$. -/
def cartierNum (g : HeightTwoStabilizerAlg σ π) (z : R) : R := σ g.a0 * z + π * g.a1

/-- The Cartier denominator $\sigma(\alpha_1) z + \alpha_0$. -/
def cartierDen (g : HeightTwoStabilizerAlg σ π) (z : R) : R := σ g.a1 * z + g.a0

@[simp, grind =] theorem cartierNum_def (g : HeightTwoStabilizerAlg σ π) (z : R) :
    g.cartierNum z = σ g.a0 * z + π * g.a1 := rfl

@[simp, grind =] theorem cartierDen_def (g : HeightTwoStabilizerAlg σ π) (z : R) :
    g.cartierDen z = σ g.a1 * z + g.a0 := rfl

/-- The Cartier Möbius action
$g \cdot z = (\sigma(\alpha_0) z + \pi \alpha_1) (\sigma(\alpha_1) z + \alpha_0)^{-1}$. -/
noncomputable def cartierMoebiusAction (g : HeightTwoStabilizerAlg σ π) (z : R) : R :=
  g.cartierNum z * Ring.inverse (g.cartierDen z)

/-- Definitional unfolding of `HeightTwoStabilizerAlg.cartierMoebiusAction`. -/
theorem cartierMoebiusAction_def (g : HeightTwoStabilizerAlg σ π) (z : R) :
    g.cartierMoebiusAction z = g.cartierNum z * Ring.inverse (g.cartierDen z) := rfl

/-- Agreement of `cartierMoebiusAction` with the $2 \times 2$ Möbius action of `cartierMatrix`. -/
theorem cartierMoebiusAction_eq_moebiusAction2x2 (g : HeightTwoStabilizerAlg σ π) (z : R) :
    g.cartierMoebiusAction z = moebiusAction2x2 g.cartierMatrix z := rfl

@[simp, grind =] theorem cartierMoebiusAction_one (z : R) :
    (1 : HeightTwoStabilizerAlg σ π).cartierMoebiusAction z = z := by
  simp [cartierMoebiusAction_def]

/-- Coordinatewise $\sigma$-involution $\alpha_0 + \alpha_1 S \mapsto \sigma(\alpha_0) +
\sigma(\alpha_1) S$. -/
def coordInvolution (g : HeightTwoStabilizerAlg σ π) : HeightTwoStabilizerAlg σ π :=
  ⟨σ g.a0, σ g.a1⟩

@[simp, grind =] theorem coordInvolution_a0 (g : HeightTwoStabilizerAlg σ π) :
    g.coordInvolution.a0 = σ g.a0 := rfl

@[simp, grind =] theorem coordInvolution_a1 (g : HeightTwoStabilizerAlg σ π) :
    g.coordInvolution.a1 = σ g.a1 := rfl

@[simp, grind =] theorem coordInvolution_coordInvolution [IsHeightTwoMoravaBase σ π]
    (g : HeightTwoStabilizerAlg σ π) : g.coordInvolution.coordInvolution = g := by
  ext <;> simp [sigma_sigma π]

@[simp, grind =] theorem coordInvolution_mul [IsHeightTwoMoravaBase σ π]
    (g h : HeightTwoStabilizerAlg σ π) :
    (g * h).coordInvolution = g.coordInvolution * h.coordInvolution := by
  ext <;> simp [map_add, map_mul]

/-- Opposite multiplicativity of the Cartier matrix representation: $C(g h) = C(h) C(g)$. -/
theorem cartierMatrix_mul [IsHeightTwoMoravaBase σ π] (g h : HeightTwoStabilizerAlg σ π) :
    (g * h).cartierMatrix = h.cartierMatrix * g.cartierMatrix := by
  ext r c
  fin_cases r <;> fin_cases c
  · change (g * h).cartierMatrix 0 0 = (h.cartierMatrix * g.cartierMatrix) 0 0
    simp only [cartierMatrix_00, mul_a0, map_add, map_mul, sigma_sigma π, sigma_pi,
      Matrix.mul_apply, Fin.sum_univ_two, cartierMatrix_01, cartierMatrix_10]; ring
  · change (g * h).cartierMatrix 0 1 = (h.cartierMatrix * g.cartierMatrix) 0 1
    simp only [cartierMatrix_01, mul_a1, Matrix.mul_apply, Fin.sum_univ_two,
      cartierMatrix_00, cartierMatrix_11]; ring
  · change (g * h).cartierMatrix 1 0 = (h.cartierMatrix * g.cartierMatrix) 1 0
    simp only [cartierMatrix_10, mul_a1, map_add, map_mul, sigma_sigma π,
      Matrix.mul_apply, Fin.sum_univ_two, cartierMatrix_00, cartierMatrix_11]; ring
  · change (g * h).cartierMatrix 1 1 = (h.cartierMatrix * g.cartierMatrix) 1 1
    simp only [cartierMatrix_11, mul_a0, Matrix.mul_apply, Fin.sum_univ_two,
      cartierMatrix_10, cartierMatrix_01]; ring

/-- The Cartier linear action is a right action: $(g h) \cdot p = h \cdot (g \cdot p)$. -/
theorem cartierLinearAction_mul [IsHeightTwoMoravaBase σ π]
    {M : Type*} [AddCommGroup M] [Module R M]
    (g h : HeightTwoStabilizerAlg σ π) (p : M × M) :
    (g * h).cartierLinearAction p = h.cartierLinearAction (g.cartierLinearAction p) := by
  ext
  · simp only [cartierLinearAction_fst, cartierLinearAction_snd, mul_a0, mul_a1, map_add, map_mul,
      sigma_sigma π, sigma_pi, smul_add, add_smul, smul_smul]; module
  · simp only [cartierLinearAction_fst, cartierLinearAction_snd, mul_a0, mul_a1, map_add, map_mul,
      sigma_sigma π, smul_add, add_smul, smul_smul]; module

@[simp, grind =] theorem map_cartierMatrix_eq_coordInvolution [IsHeightTwoMoravaBase σ π]
    (g : HeightTwoStabilizerAlg σ π) :
    g.cartierMatrix.map σ = g.coordInvolution.cartierMatrix := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

/-- Projective ratio equivalence: for units $y$ and $g.\mathrm{cartierDen}(z)$,
$x y^{-1} = g \cdot z \iff x \cdot g.\mathrm{cartierDen}(z) = y \cdot g.\mathrm{cartierNum}(z)$. -/
theorem div_eq_cartierMoebiusAction_iff (g : HeightTwoStabilizerAlg σ π)
    {x y z : R} (hy : IsUnit y) (hd : IsUnit (g.cartierDen z)) :
    x * Ring.inverse y = g.cartierMoebiusAction z ↔
      x * g.cartierDen z = y * g.cartierNum z := by
  rw [cartierMoebiusAction_def]
  constructor
  · intro h
    calc
      x * g.cartierDen z = x * (Ring.inverse y * y) * g.cartierDen z := by
        rw [Ring.inverse_mul_cancel y hy, mul_one]
      _ = (x * Ring.inverse y) * y * g.cartierDen z := by ring
      _ = (g.cartierNum z * Ring.inverse (g.cartierDen z)) * y * g.cartierDen z := by rw [h]
      _ = y * g.cartierNum z * (Ring.inverse (g.cartierDen z) * g.cartierDen z) := by ring
      _ = y * g.cartierNum z := by rw [Ring.inverse_mul_cancel _ hd, mul_one]
  · intro h
    calc
      x * Ring.inverse y
          = x * Ring.inverse y * (g.cartierDen z * Ring.inverse (g.cartierDen z)) := by
            rw [Ring.mul_inverse_cancel _ hd, mul_one]
      _ = (x * g.cartierDen z) * Ring.inverse y * Ring.inverse (g.cartierDen z) := by ring
      _ = (y * g.cartierNum z) * Ring.inverse y * Ring.inverse (g.cartierDen z) := by rw [h]
      _ = g.cartierNum z * (Ring.inverse y * y) * Ring.inverse (g.cartierDen z) := by ring
      _ = g.cartierNum z * Ring.inverse (g.cartierDen z) := by
            rw [Ring.inverse_mul_cancel y hy, mul_one]

/-- Bott-element transformation law: for $(x, y) \in R \times R$ with $y$ a unit, the
Cartier-transformed pair $p' = g \cdot (x, y)$ satisfies
$w \cdot p'_2 = p'_1 \iff w \cdot g.\mathrm{cartierDen}(x y^{-1}) =
g.\mathrm{cartierNum}(x y^{-1})$. -/
theorem bott_element_transform_iff (g : HeightTwoStabilizerAlg σ π)
    {x y w : R} (hy : IsUnit y) :
    let p' := g.cartierLinearAction (x, y)
    w * p'.2 = p'.1 ↔
      w * g.cartierDen (x * Ring.inverse y) = g.cartierNum (x * Ring.inverse y) := by
  dsimp only
  have hy_inv : Ring.inverse y * y = 1 := Ring.inverse_mul_cancel y hy
  have hp1 : (g.cartierLinearAction (x, y)).1 = g.cartierNum (x * Ring.inverse y) * y := by
    simp only [cartierLinearAction_fst, cartierNum_def, smul_eq_mul]
    calc
      σ g.a0 * x + π * g.a1 * y
          = σ g.a0 * x * (Ring.inverse y * y) + π * g.a1 * y := by rw [hy_inv, mul_one]
      _ = (σ g.a0 * (x * Ring.inverse y) + π * g.a1) * y := by ring
  have hp2 : (g.cartierLinearAction (x, y)).2 = g.cartierDen (x * Ring.inverse y) * y := by
    simp only [cartierLinearAction_snd, cartierDen_def, smul_eq_mul]
    calc
      σ g.a1 * x + g.a0 * y
          = σ g.a1 * x * (Ring.inverse y * y) + g.a0 * y := by rw [hy_inv, mul_one]
      _ = (σ g.a1 * (x * Ring.inverse y) + g.a0) * y := by ring
  rw [hp1, hp2, ← mul_assoc]
  exact hy.mul_left_inj

/-- Explicit Bott-element ratio formula: when $y$ is a unit,
$(g \cdot (x, y))_1 \cdot ((g \cdot (x, y))_2)^{-1} = g.\mathrm{cartierMoebiusAction}(x y^{-1})$. -/
theorem bott_element_eq_div_of_isUnit (g : HeightTwoStabilizerAlg σ π)
    {x y : R} (hy : IsUnit y) :
    (g.cartierLinearAction (x, y)).1 * Ring.inverse (g.cartierLinearAction (x, y)).2 =
      g.cartierMoebiusAction (x * Ring.inverse y) := by
  have h := moebiusAction2x2_mulVec_ratio g.cartierMatrix ![x, y] hy
  rw [cartierMoebiusAction_eq_moebiusAction2x2]
  convert h using 2
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cartierMatrix_00, cartierMatrix_01,
      Matrix.cons_val_zero, Matrix.cons_val_one, cartierLinearAction_fst, smul_eq_mul]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cartierMatrix_10, cartierMatrix_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, cartierLinearAction_snd, smul_eq_mul]
  · simp
end CartierAction
end HeightTwoStabilizerAlg

end FormalGroup
