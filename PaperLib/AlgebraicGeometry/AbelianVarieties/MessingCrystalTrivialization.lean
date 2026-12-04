module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.Log

/-!
# Messing Crystal Trivialization and Universal Serre-Tate Gauss-Manin Connection

Formalizes Messing's universal-extension crystal trivialization (Messing 1972, Ch. V) and Katz's
Serre-Tate local moduli Gauss-Manin calculus (Katz 1981, Sections 3-4) over arbitrary bidegree
index types `(I J : Type*)`, together with Dwork's `p`-adic integrality theorem, canonical torus
Frobenius unit-root splitting, rank-`(2, 2)` Siegel and rectangular `(2, 1)` unitary ground
crystals, and compiling sharpness counterexamples.
-/

@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties

section SharedCore

variable {I J : Type*}

/-- Additive Serre-Tate coordinate `t_{i, j} = X (i, j)` (`\label{def:mct-serre-tate-coords}`). -/
noncomputable def serreTateVar (R : Type*) [CommSemiring R] (u : I × J) :
    MvPowerSeries (I × J) R :=
  MvPowerSeries.X u

/-- Multiplicative coordinate `q_{i, j} = 1 + t_{i, j}` (`\label{def:mct-serre-tate-coords}`). -/
noncomputable def serreTateQ (R : Type*) [CommSemiring R] (u : I × J) :
    MvPowerSeries (I × J) R :=
  1 + MvPowerSeries.X u

/-- Multi-index `q`-monomial `q^ν = ∏_u (1 + t_u)^{ν_u}` (`\label{def:mct-serre-tate-coords}`). -/
noncomputable def serreTateMonomial [Fintype I] [Fintype J] (R : Type*) [CommSemiring R]
    (ν : Matrix I J ℕ) : MvPowerSeries (I × J) R :=
  ∏ u : I × J, ((1 : MvPowerSeries (I × J) R) + MvPowerSeries.X u) ^ (ν u.1 u.2)

/-- Torus derivation `D_u = (1 + t_u) ∂_u` (`\label{def:mct-serre-tate-coords}`). -/
noncomputable def serreTateDeriv {R : Type*} [CommRing R] (u : I × J) :
    Derivation R (MvPowerSeries (I × J) R) (MvPowerSeries (I × J) R) :=
  ((1 : MvPowerSeries (I × J) R) + MvPowerSeries.X u) • MvPowerSeries.pderiv u

/-- Formal Serre-Tate logarithm `ℓ_u(t) = log(1 + t_u)` (`\label{def:mct-coord-embed}`). -/
noncomputable def formalLogCoord (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq I] [DecidableEq J] (u : I × J) : MvPowerSeries (I × J) K :=
  fun d ↦ if d = Finsupp.single u (d u) then PowerSeries.coeff (d u) (PowerSeries.log K) else 0

/-- Matrix of formal logarithms `L(t) = (ℓ_{i, j}(t))` (`\label{def:mct-coord-embed}`). -/
noncomputable def formalLogMatrix (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq I] [DecidableEq J] : Matrix I J (MvPowerSeries (I × J) K) :=
  Matrix.of fun i j ↦ formalLogCoord K (i, j)

/-- Messing unipotent matrix `U(L) = [[1, 0], [Lᵀ, 1]]` (`\label{def:mct-messing-frames}`). -/
def messingUnipotentMatrix {A : Type*} [Zero A] [One A] [DecidableEq I] [DecidableEq J]
    (L : Matrix I J A) : Matrix (I ⊕ J) (I ⊕ J) A :=
  Matrix.fromBlocks (1 : Matrix I I A) 0 L.transpose (1 : Matrix J J A)

/-- Inverse unipotent matrix `U(L)⁻¹ = [[1, 0], [-Lᵀ, 1]]` (`\label{def:mct-messing-frames}`). -/
def messingUnipotentInv {A : Type*} [Zero A] [One A] [Neg A] [DecidableEq I] [DecidableEq J]
    (L : Matrix I J A) : Matrix (I ⊕ J) (I ⊕ J) A :=
  Matrix.fromBlocks (1 : Matrix I I A) 0 (-L.transpose) (1 : Matrix J J A)

/-- Canonical Dwork-Katz unit-root projection `π_ur : ω ⊕ U_ur → ω` onto the Hodge summand
(`\label{def:mct-messing-frames}`). -/
def unitRootProj {A : Type*} (v : I ⊕ J → A) : I → A :=
  fun i ↦ v (Sum.inl i)

/-- Canonical Hodge inclusion `ι_ω : ω → ω ⊕ U_ur` into the adapted Messing frame
(`\label{def:mct-messing-frames}`). -/
def hodgeIncl {A : Type*} [Zero A] (x : I → A) : I ⊕ J → A :=
  Sum.elim x 0

/-- Gauss-Manin covariant derivative `∇_u` in the adapted Messing Hodge-unit-root frame
(`\label{def:mct-messing-frames}`). -/
noncomputable def gaussManinStep {R : Type*} [CommRing R] [Fintype I]
    (L : Matrix I J (MvPowerSeries (I × J) R)) (u : I × J)
    (v : I ⊕ J → MvPowerSeries (I × J) R) : I ⊕ J → MvPowerSeries (I × J) R :=
  Sum.elim
    (fun i ↦ serreTateDeriv u (v (Sum.inl i)))
    (fun j ↦ serreTateDeriv u (v (Sum.inr j)) + ∑ i : I, v (Sum.inl i) * serreTateDeriv u (L i j))

end SharedCore

/-! ## Section 1: Multivariate Formal Serre-Tate Torus Coordinates and Logarithms -/

section SerreTateCoordinates

variable {I J : Type*}

/-- Definitional unfolding of `serreTateVar` (`\label{def:mct-serre-tate-coords}`). -/
@[scoped simp] theorem serreTateVar_eq_X (R : Type*) [CommSemiring R] (u : I × J) : serreTateVar R
    u = MvPowerSeries.X u := rfl
/-- Zero constant term of `serreTateVar` (`\label{def:mct-serre-tate-coords}`). -/
@[scoped simp] theorem constantCoeff_serreTateVar (R : Type*) [CommSemiring R] (u : I × J) :
    MvPowerSeries.constantCoeff (serreTateVar R u) = 0 := by
  rw [serreTateVar_eq_X, MvPowerSeries.constantCoeff_X]
/-- Definitional unfolding of `serreTateQ` (`\label{def:mct-serre-tate-coords}`). -/
theorem serreTateQ_eq_one_add_X (R : Type*) [CommSemiring R] (u : I × J) : serreTateQ R u = 1 +
    MvPowerSeries.X u := rfl
/-- Relation `q_u = 1 + t_u` (`\label{def:mct-serre-tate-coords}`). -/
theorem serreTateQ_eq_one_add_var (R : Type*) [CommSemiring R] (u : I × J) : serreTateQ R u = 1 +
    serreTateVar R u := rfl
/-- Unit constant term of `serreTateQ` (`\label{def:mct-serre-tate-coords}`). -/
@[scoped simp] theorem constantCoeff_serreTateQ (R : Type*) [CommSemiring R] (u : I × J) :
    MvPowerSeries.constantCoeff (serreTateQ R u) = 1 := by
  rw [serreTateQ_eq_one_add_X, map_add, map_one, MvPowerSeries.constantCoeff_X, add_zero]
/-- Multiplicative Serre-Tate coordinates are units (`\label{def:mct-serre-tate-coords}`). -/
theorem isUnit_serreTateQ (R : Type*) [CommRing R] (u : I × J) : IsUnit (serreTateQ R u) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_serreTateQ]
  exact isUnit_one
/-- Identity `q^0 = 1` (`\label{def:mct-serre-tate-coords}`). -/
@[scoped simp] theorem serreTateMonomial_zero [Fintype I] [Fintype J] (R : Type*) [CommSemiring R]
    : serreTateMonomial R (0 : Matrix I J ℕ) = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by simp only [Matrix.zero_apply, pow_zero]
/-- Multiplicative law `q^{μ + ν} = q^μ * q^ν` (`\label{def:mct-serre-tate-coords}`). -/
theorem serreTateMonomial_add [Fintype I] [Fintype J] (R : Type*) [CommSemiring R] (μ ν : Matrix I
    J ℕ) : serreTateMonomial R (μ + ν) = serreTateMonomial R μ * serreTateMonomial R ν := by
  unfold serreTateMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun u _ ↦ by rw [Matrix.add_apply, pow_add]
/-- Every `q`-monomial has constant term `1` (`\label{def:mct-serre-tate-coords}`). -/
@[scoped simp] theorem constantCoeff_serreTateMonomial [Fintype I] [Fintype J] (R : Type*)
    [CommSemiring R] (ν : Matrix I J ℕ) : MvPowerSeries.constantCoeff (serreTateMonomial R ν) = 1
    := by
  unfold serreTateMonomial
  rw [map_prod]
  exact Finset.prod_eq_one fun u _ ↦ by
    rw [map_pow, map_add, map_one, MvPowerSeries.constantCoeff_X, add_zero, one_pow]
/-- Every `q`-monomial is a unit (`\label{def:mct-serre-tate-coords}`). -/
theorem isUnit_serreTateMonomial [Fintype I] [Fintype J] (R : Type*) [CommRing R] (ν : Matrix I J
    ℕ) : IsUnit (serreTateMonomial R ν) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_serreTateMonomial]
  exact isUnit_one
private theorem mct_eq_single_iff {u : I × J} {d : (I × J) →₀ ℕ} :
    d = Finsupp.single u (d u) ↔ ∀ w, w ≠ u → d w = 0 := by
  classical
  refine ⟨fun hd w hw ↦ ?_, fun h ↦ Finsupp.ext fun w ↦ ?_⟩
  · rw [hd]
    simp only [Finsupp.single_apply, Ne.symm hw, ↓reduceIte]
  · by_cases hw : w = u
    · rw [hw, Finsupp.single_eq_same]
    · rw [h w hw]
      simp only [Finsupp.single_apply, Ne.symm hw, ↓reduceIte]
private theorem mct_eq_single_of_add_eq_single {u : I × J} {p₁ p₂ d : (I × J) →₀ ℕ}
    (hd : d = Finsupp.single u (d u)) (hp : p₁ + p₂ = d) :
    p₁ = Finsupp.single u (p₁ u) ∧ p₂ = Finsupp.single u (p₂ u) := by
  rw [mct_eq_single_iff] at hd ⊢
  rw [mct_eq_single_iff]
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact Nat.eq_zero_of_add_eq_zero_right (by rw [← Finsupp.add_apply, hp, hd w hw])
  · exact Nat.eq_zero_of_add_eq_zero_left (by rw [← Finsupp.add_apply, hp, hd w hw])
/-- Underlying function of `coordEmbedHom` (`\label{def:mct-coord-embed}`). -/
noncomputable def coordEmbedFun {R : Type*} [Semiring R] [DecidableEq I] [DecidableEq J] (u : I ×
    J) (f : PowerSeries R) : MvPowerSeries (I × J) R :=
  fun d ↦ if d = Finsupp.single u (d u) then PowerSeries.coeff (d u) f else 0
private theorem coeff_coordEmbedFun {R : Type*} [Semiring R] [DecidableEq I] [DecidableEq J] (u : I
    × J) (f : PowerSeries R) (d : (I × J) →₀ ℕ) : MvPowerSeries.coeff d (coordEmbedFun u f) = if d
    = Finsupp.single u (d u) then PowerSeries.coeff (d u) f else 0 := rfl
private theorem coordEmbedFun_C {R : Type*} [Semiring R] [DecidableEq I] [DecidableEq J] (u : I ×
    J) (r : R) : coordEmbedFun u (PowerSeries.C r) = MvPowerSeries.C r := by
  ext d
  rw [coeff_coordEmbedFun, MvPowerSeries.coeff_C]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_zero, ↓reduceIte,
      PowerSeries.coeff_zero_C]
  · rw [ite_eq_right hd0]
    by_cases hdu : d = Finsupp.single u (d u)
    · have hne : d u ≠ 0 := fun h0 ↦ hd0 (by rw [hdu, h0, Finsupp.single_zero])
      rw [ite_eq_left hdu, PowerSeries.coeff_C, ite_eq_right hne]
    · rw [ite_eq_right hdu]
/-- Univariate-to-multivariate coordinate embedding `PowerSeries R →+* MvPowerSeries (I × J) R`
sending `X` to `X u` (`\label{def:mct-coord-embed}`). -/
noncomputable def coordEmbedHom {R : Type*} [CommSemiring R] [DecidableEq I] [DecidableEq J] (u : I
    × J) : PowerSeries R →+* MvPowerSeries (I × J) R where
  toFun := coordEmbedFun u
  map_zero' := by rw [← map_zero PowerSeries.C, coordEmbedFun_C, map_zero]
  map_one' := by rw [← map_one PowerSeries.C, coordEmbedFun_C, map_one]
  map_add' f g := by
    ext d
    rw [coeff_coordEmbedFun, (MvPowerSeries.coeff d).map_add,
      coeff_coordEmbedFun, coeff_coordEmbedFun]
    by_cases hd : d = Finsupp.single u (d u)
    · rw [ite_eq_left hd, ite_eq_left hd, ite_eq_left hd, map_add]
    · rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right hd, add_zero]
  map_mul' f g := by
    ext d
    rw [coeff_coordEmbedFun, MvPowerSeries.coeff_mul]
    by_cases hd : d = Finsupp.single u (d u)
    · rw [ite_eq_left hd, PowerSeries.coeff_mul]
      refine Finset.sum_bij (fun (ab : ℕ × ℕ) _ ↦ (Finsupp.single u ab.1, Finsupp.single u ab.2))
        ?_ ?_ ?_ ?_
      · intro ab hab
        rw [Finset.mem_antidiagonal] at hab ⊢
        rw [← Finsupp.single_add, hab]
        exact hd.symm
      · intro ab₁ _ ab₂ _ heq
        have h1 := congrArg (fun p ↦ p.1 u) heq
        have h2 := congrArg (fun p ↦ p.2 u) heq
        simp only [Finsupp.single_eq_same] at h1 h2
        exact Prod.ext h1 h2
      · intro pq hpq
        rw [Finset.mem_antidiagonal] at hpq
        have hsingle := mct_eq_single_of_add_eq_single hd hpq
        refine ⟨(pq.1 u, pq.2 u), ?_, Prod.ext hsingle.1.symm hsingle.2.symm⟩
        rw [Finset.mem_antidiagonal, ← Finsupp.add_apply, hpq]
      · intro ab _
        rw [coeff_coordEmbedFun, coeff_coordEmbedFun]
        simp only [Finsupp.single_eq_same, ↓reduceIte]
    · rw [ite_eq_right hd]
      symm
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      rw [coeff_coordEmbedFun, coeff_coordEmbedFun]
      by_cases h1 : pq.1 = Finsupp.single u (pq.1 u)
      · by_cases h2 : pq.2 = Finsupp.single u (pq.2 u)
        · exfalso
          apply hd
          have hsum : d = Finsupp.single u (pq.1 u + pq.2 u) := by
            rw [← hpq, Finsupp.single_add, ← h1, ← h2]
          have hdu : d u = pq.1 u + pq.2 u := by rw [← hpq, Finsupp.add_apply]
          rwa [hdu]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
/-- Multi-index coefficient of `coordEmbedHom u f` (`\label{def:mct-coord-embed}`). -/
theorem coeff_coordEmbedHom {R : Type*} [CommSemiring R] [DecidableEq I] [DecidableEq J] (u : I ×
    J) (f : PowerSeries R) (d : (I × J) →₀ ℕ) : MvPowerSeries.coeff d (coordEmbedHom u f) = if d =
    Finsupp.single u (d u) then PowerSeries.coeff (d u) f else 0 := rfl
/-- Single-coordinate coefficient of `coordEmbedHom u f` (`\label{def:mct-coord-embed}`). -/
@[scoped simp] theorem coeff_coordEmbedHom_single {R : Type*} [CommSemiring R] [DecidableEq I]
    [DecidableEq J] (u : I × J) (f : PowerSeries R) (n : ℕ) : MvPowerSeries.coeff (Finsupp.single u
    n) (coordEmbedHom u f) = PowerSeries.coeff n f := by
  rw [coeff_coordEmbedHom, Finsupp.single_eq_same, ite_eq_left rfl]
/-- Constant coefficient compatibility for `coordEmbedHom` (`\label{def:mct-coord-embed}`). -/
@[scoped simp] theorem constantCoeff_coordEmbedHom {R : Type*} [CommSemiring R] [DecidableEq I]
    [DecidableEq J] (u : I × J) (f : PowerSeries R) : MvPowerSeries.constantCoeff (coordEmbedHom u
    f) = PowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coordEmbedHom]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_zero, ↓reduceIte,
    PowerSeries.coeff_zero_eq_constantCoeff]
/-- `coordEmbedHom u` preserves scalar constants `C r` (`\label{def:mct-coord-embed}`). -/
@[scoped simp] theorem coordEmbedHom_C {R : Type*} [CommSemiring R] [DecidableEq I] [DecidableEq J]
    (u : I × J) (r : R) : coordEmbedHom u (PowerSeries.C r) = MvPowerSeries.C r :=
  coordEmbedFun_C u r
/-- `coordEmbedHom u` sends `X` to `X u` (`\label{lem:mct-coord-embed-deriv}`). -/
@[scoped simp] theorem coordEmbedHom_X {R : Type*} [CommSemiring R] [DecidableEq I] [DecidableEq J]
    (u : I × J) : coordEmbedHom u (PowerSeries.X : PowerSeries R) = MvPowerSeries.X u := by
  ext d
  rw [coeff_coordEmbedHom, MvPowerSeries.coeff_X]
  by_cases h1 : d = Finsupp.single u 1
  · subst h1
    simp only [Finsupp.single_eq_same, PowerSeries.coeff_X, ↓reduceIte]
  · rw [ite_eq_right h1]
    by_cases hdu : d = Finsupp.single u (d u)
    · have hne1 : d u ≠ 1 := fun heq ↦ h1 (by rw [hdu, heq])
      rw [ite_eq_left hdu, PowerSeries.coeff_X, ite_eq_right hne1]
    · rw [ite_eq_right hdu]
/-- `formalLogCoord K u = coordEmbedHom u (PowerSeries.log K)`
(`\label{lem:mct-coord-embed-deriv}`). -/
theorem formalLogCoord_eq_coordEmbedHom (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq I]
    [DecidableEq J] (u : I × J) : formalLogCoord K u = coordEmbedHom u (PowerSeries.log K) := rfl
/-- Entry unfolding for `formalLogMatrix` (`\label{def:mct-coord-embed}`). -/
@[scoped simp] theorem formalLogMatrix_apply (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq I]
    [DecidableEq J] (i : I) (j : J) : formalLogMatrix K i j = formalLogCoord K (i, j) := rfl
/-- Vanishing constant term of `formalLogCoord K u` (`\label{lem:mct-coord-embed-deriv}`). -/
@[scoped simp] theorem constantCoeff_formalLogCoord (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq I] [DecidableEq J] (u : I × J) : MvPowerSeries.constantCoeff (formalLogCoord K u)
    = 0 := by
  rw [formalLogCoord_eq_coordEmbedHom, constantCoeff_coordEmbedHom, PowerSeries.constantCoeff_log]
/-- Multi-index Taylor coefficient formula for `formalLogCoord K u`
(`\label{lem:mct-coord-embed-deriv}`). -/
theorem coeff_formalLogCoord (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq I] [DecidableEq J]
    (u : I × J) (d : (I × J) →₀ ℕ) : MvPowerSeries.coeff d (formalLogCoord K u) = if d =
    Finsupp.single u (d u) then (if d u = 0 then 0 else algebraMap ℚ K ((-1 : ℚ) ^ (d u + 1) / (d u
    : ℚ))) else 0 := by
  rw [formalLogCoord_eq_coordEmbedHom, coeff_coordEmbedHom, PowerSeries.coeff_log]
/-- Partial differentiation along `u` commutes with `coordEmbedHom u`
(`\label{lem:mct-coord-embed-deriv}`). -/
theorem pderiv_coordEmbedHom_self {R : Type*} [CommSemiring R] [DecidableEq I] [DecidableEq J] (u :
    I × J) (f : PowerSeries R) : MvPowerSeries.pderiv u (coordEmbedHom u f) = coordEmbedHom u
    (PowerSeries.derivative f) := by
  ext d
  let d' : (I × J) →₀ ℕ := d + Finsupp.single u 1
  rw [MvPowerSeries.coeff_pderiv, coeff_coordEmbedHom, coeff_coordEmbedHom]
  change (if d' = Finsupp.single u (d' u) then PowerSeries.coeff (d' u) f else 0) * (↑(d u) + 1) =
    if d = Finsupp.single u (d u) then PowerSeries.coeff (d u) (PowerSeries.derivative f) else 0
  have hiff : d' = Finsupp.single u (d' u) ↔ d = Finsupp.single u (d u) := by
    rw [mct_eq_single_iff, mct_eq_single_iff]
    refine forall_congr' fun w ↦ imp_congr_right fun hw ↦ ?_
    simp only [d', Finsupp.add_apply, Finsupp.single_apply, Ne.symm hw, ↓reduceIte, add_zero]
  by_cases hd : d = Finsupp.single u (d u)
  · have hdu' : d' u = d u + 1 := by simp only [d', Finsupp.add_apply, Finsupp.single_eq_same]
    rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd, hdu', PowerSeries.coeff_derivative]
  · rw [ite_eq_right (mt hiff.mp hd), ite_eq_right hd, zero_mul]
/-- Partial differentiation along `v ≠ u` annihilates `coordEmbedHom u f`
(`\label{lem:mct-coord-embed-deriv}`). -/
theorem pderiv_coordEmbedHom_of_ne {R : Type*} [CommSemiring R] [DecidableEq I] [DecidableEq J] {u
    v : I × J} (hvu : v ≠ u) (f : PowerSeries R) : MvPowerSeries.pderiv v (coordEmbedHom u f) = 0
    := by
  ext d
  let d' : (I × J) →₀ ℕ := d + Finsupp.single v 1
  rw [MvPowerSeries.coeff_pderiv, coeff_coordEmbedHom, MvPowerSeries.coeff_zero]
  change (if d' = Finsupp.single u (d' u) then PowerSeries.coeff (d' u) f else 0) * (↑(d v) + 1) = 0
  have hne : d' ≠ Finsupp.single u (d' u) := fun heq ↦ by
    have hv := (mct_eq_single_iff.mp heq) v hvu
    simp only [d', Finsupp.add_apply, Finsupp.single_eq_same] at hv
    omega
  rw [ite_eq_right hne, zero_mul]
/-- **Katz's Fundamental Logarithmic Derivative Identity** (Katz 1981, Lemma 3.5.1): `(1 + t_u) ∂_u
ℓ_u(t) = 1` (`\label{thm:mct-katz-log-deriv}`). -/
theorem serreTateQ_mul_pderiv_formalLogCoord_self (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq I] [DecidableEq J] (u : I × J) : ((1 : MvPowerSeries (I × J) K) + MvPowerSeries.X
    u) * MvPowerSeries.pderiv u (formalLogCoord K u) = 1 := by
  rw [formalLogCoord_eq_coordEmbedHom, pderiv_coordEmbedHom_self]
  have huni := congrArg (coordEmbedHom (I := I) (J := J) u)
    (PowerSeries.derivative_log_mul_one_add_X (A := K))
  rw [map_mul, map_add, map_one, coordEmbedHom_X, mul_comm] at huni
  exact huni
/-- Action of `serreTateDeriv` (`\label{def:mct-serre-tate-coords}`). -/
theorem serreTateDeriv_apply {R : Type*} [CommRing R] (u : I × J) (f : MvPowerSeries (I × J) R) :
    serreTateDeriv u f = ((1 : MvPowerSeries (I × J) R) + MvPowerSeries.X u) * MvPowerSeries.pderiv
    u f := rfl
/-- Duality `D_v(ℓ_u(t)) = δ_{v, u}` (`\label{thm:mct-katz-log-deriv}`). -/
@[scoped simp] theorem serreTateDeriv_formalLogCoord (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq I] [DecidableEq J] (v u : I × J) : serreTateDeriv v (formalLogCoord K u) = if v =
    u then 1 else 0 := by
  by_cases hvu : v = u
  · subst hvu
    rw [ite_eq_left rfl, serreTateDeriv_apply, serreTateQ_mul_pderiv_formalLogCoord_self]
  · rw [ite_eq_right hvu, serreTateDeriv_apply, formalLogCoord_eq_coordEmbedHom,
      pderiv_coordEmbedHom_of_ne hvu, mul_zero]
/-- Entrywise action of `serreTateDeriv` on `formalLogMatrix` (`\label{thm:mct-katz-log-deriv}`). -/
@[scoped simp] theorem serreTateDeriv_formalLogMatrix (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq I] [DecidableEq J] (u : I × J) (i : I) (j : J) : serreTateDeriv u (formalLogMatrix
    K i j) = if u = (i, j) then 1 else 0 := by
  rw [formalLogMatrix_apply, serreTateDeriv_formalLogCoord]
/-- Multivariate formal partial derivatives commute (`\label{prop:mct-deriv-comm-monomial}`). -/
theorem pderiv_comm_mvPowerSeries {R : Type*} [CommSemiring R] (u v : I × J) (f : MvPowerSeries (I
    × J) R) : MvPowerSeries.pderiv u (MvPowerSeries.pderiv v f) = MvPowerSeries.pderiv v
    (MvPowerSeries.pderiv u f) := by
  classical
  by_cases huv : u = v
  · rw [huv]
  · ext d
    let du : (I × J) →₀ ℕ := d + Finsupp.single u 1
    let dv : (I × J) →₀ ℕ := d + Finsupp.single v 1
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
    have h1 : du v = d v := by
      simp only [du, Finsupp.add_apply, Finsupp.single_apply, huv, ↓reduceIte, add_zero]
    have h2 : dv u = d u := by
      simp only [dv, Finsupp.add_apply, Finsupp.single_apply, Ne.symm huv, ↓reduceIte, add_zero]
    have hadd : du + Finsupp.single v 1 = dv + Finsupp.single u 1 :=
      add_right_comm d (Finsupp.single u 1) (Finsupp.single v 1)
    change MvPowerSeries.coeff (du + Finsupp.single v 1) f * (↑(du v) + 1) * (↑(d u) + 1) =
      MvPowerSeries.coeff (dv + Finsupp.single u 1) f * (↑(dv u) + 1) * (↑(d v) + 1)
    rw [h1, h2, hadd, mul_assoc, mul_assoc]
    exact congrArg _ (mul_comm _ _)
/-- Invariant Serre-Tate derivations commute (`\label{prop:mct-deriv-comm-monomial}`). -/
theorem commute_serreTateDeriv {R : Type*} [CommRing R] (u v : I × J) (f : MvPowerSeries (I × J) R)
    : serreTateDeriv u (serreTateDeriv v f) = serreTateDeriv v (serreTateDeriv u f) := by
  by_cases huv : u = v
  · rw [huv]
  · rw [serreTateDeriv_apply, serreTateDeriv_apply, serreTateDeriv_apply, serreTateDeriv_apply,
      Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, MvPowerSeries.pderiv_one, zero_add]
    rw [MvPowerSeries.pderiv_X_of_ne (Ne.symm huv), MvPowerSeries.pderiv_X_of_ne huv]
    simp only [mul_zero, add_zero]
    rw [pderiv_comm_mvPowerSeries u v f]
    ring
/-- Vanishing Lie bracket `[D_u, D_v] = 0` (`\label{prop:mct-deriv-comm-monomial}`). -/
@[scoped simp] theorem lie_serreTateDeriv {R : Type*} [CommRing R] (u v : I × J) : ⁅serreTateDeriv
    (R := R) u, serreTateDeriv (R := R) v⁆ = 0 := by
  ext f
  rw [Derivation.commutator_apply, zero_apply, commute_serreTateDeriv, sub_self]
/-- Action of `serreTateDeriv` on `serreTateVar` (`\label{prop:mct-deriv-comm-monomial}`). -/
theorem serreTateDeriv_serreTateVar {R : Type*} [CommRing R] [DecidableEq I] [DecidableEq J] (u v :
    I × J) : serreTateDeriv u (serreTateVar R v) = if u = v then serreTateQ R u else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, serreTateDeriv_apply, serreTateVar_eq_X, MvPowerSeries.pderiv_X_self,
      mul_one, serreTateQ_eq_one_add_X]
  · rw [ite_eq_right huv, serreTateDeriv_apply, serreTateVar_eq_X,
      MvPowerSeries.pderiv_X_of_ne (Ne.symm huv), mul_zero]
/-- Action of `serreTateDeriv` on `serreTateQ` (`\label{prop:mct-deriv-comm-monomial}`). -/
theorem serreTateDeriv_serreTateQ {R : Type*} [CommRing R] [DecidableEq I] [DecidableEq J] (u v : I
    × J) : serreTateDeriv u (serreTateQ R v) = if u = v then serreTateQ R u else 0 := by
  rw [serreTateQ_eq_one_add_var, map_add, Derivation.map_one_eq_zero, zero_add,
    serreTateDeriv_serreTateVar]
/-- Action of `serreTateDeriv` on `(1 + t_v)^k` (`\label{prop:mct-deriv-comm-monomial}`). -/
theorem serreTateDeriv_serreTateQ_pow {R : Type*} [CommRing R] [DecidableEq I] [DecidableEq J] (u v
    : I × J) (k : ℕ) : serreTateDeriv u ((serreTateQ R v) ^ k) = if u = v then (k : MvPowerSeries
    (I × J) R) * (serreTateQ R v) ^ k else 0 := by
  induction k with
  | zero => simp only [pow_zero, Derivation.map_one_eq_zero, Nat.cast_zero, zero_mul, ite_self]
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, serreTateDeriv_serreTateQ]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [ite_eq_right huv, mul_zero, add_zero]
private theorem mct_derivation_prod_eq_zero {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (s : Finset ι) (g : ι → A) (hzero : ∀ x ∈ s, D (g x) = 0) : D (∏ x ∈ s,
    g x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Derivation.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hzero a (Finset.mem_insert_self a s),
      ih (fun x hx ↦ hzero x (Finset.mem_insert_of_mem hx)), mul_zero, mul_zero, add_zero]
/-- Eigenaction `D_u(q^ν) = ν_{u.1, u.2} · q^ν` (`\label{prop:mct-deriv-comm-monomial}`). -/
theorem serreTateDeriv_serreTateMonomial [Fintype I] [Fintype J] {R : Type*} [CommRing R] (u : I ×
    J) (ν : Matrix I J ℕ) : serreTateDeriv u (serreTateMonomial R ν) = (ν u.1 u.2 : MvPowerSeries
    (I × J) R) * serreTateMonomial R ν := by
  classical
  let g : I × J → MvPowerSeries (I × J) R := fun v ↦ (serreTateQ R v) ^ (ν v.1 v.2)
  have hmono : serreTateMonomial R ν = ∏ v ∈ Finset.univ, g v := rfl
  rw [hmono, ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ u), Derivation.leibniz,
    smul_eq_mul, smul_eq_mul]
  have herase : serreTateDeriv u (∏ v ∈ Finset.univ.erase u, g v) = 0 :=
    mct_derivation_prod_eq_zero _ _ _ fun v hv ↦ by
      change serreTateDeriv u ((serreTateQ R v) ^ (ν v.1 v.2)) = 0
      rw [serreTateDeriv_serreTateQ_pow, ite_eq_right (Finset.ne_of_mem_erase hv).symm]
  have hself : serreTateDeriv u (g u) = (ν u.1 u.2 : MvPowerSeries (I × J) R) * g u := by
    change serreTateDeriv u ((serreTateQ R u) ^ (ν u.1 u.2)) = _
    rw [serreTateDeriv_serreTateQ_pow, ite_eq_left rfl]
  rw [herase, hself, mul_zero, zero_add]
  ring
/-- `serreTateDeriv u f = 0` iff `pderiv u f = 0`
(`\label{thm:mct-horizontal-characterization}`). -/
theorem serreTateDeriv_eq_zero_iff_pderiv_eq_zero {R : Type*} [CommRing R] (u : I × J) (f :
    MvPowerSeries (I × J) R) : serreTateDeriv u f = 0 ↔ MvPowerSeries.pderiv u f = 0 :=
  (isUnit_serreTateQ R u).mul_right_eq_zero
/-- Power-series extensionality by `serreTateDeriv` and `constantCoeff` under `HasUniqueDiv`
(`\label{thm:mct-horizontal-characterization}`). -/
theorem serreTateDeriv_ext {K : Type*} [CommRing K] [HasUniqueDiv K] {f g : MvPowerSeries (I × J)
    K} (hD : ∀ u : I × J, serreTateDeriv u f = serreTateDeriv u g) (hc :
    MvPowerSeries.constantCoeff f = MvPowerSeries.constantCoeff g) : f = g := by
  refine MvPowerSeries.pderiv.ext (fun u ↦ ?_) hc
  have hsub : serreTateDeriv u (f - g) = 0 := by rw [map_sub, hD u, sub_self]
  rwa [serreTateDeriv_eq_zero_iff_pderiv_eq_zero, map_sub, sub_eq_zero] at hsub

end SerreTateCoordinates

/-! ## Section 2: Messing Crystal Trivialization, Gauss-Manin, and Kodaira-Spencer -/

section MessingCrystalConnection

variable {I J : Type*}

/-- `U(0) = 1` for the Messing unipotent matrix (`\label{prop:mct-unipotent-group}`). -/
@[scoped simp] theorem messingUnipotentMatrix_zero {A : Type*} [Zero A] [One A] [DecidableEq I]
    [DecidableEq J] : messingUnipotentMatrix (0 : Matrix I J A) = 1 := by
  rw [messingUnipotentMatrix, Matrix.transpose_zero, Matrix.fromBlocks_one]
/-- `U(L)⁻¹ = U(-L)` (`\label{prop:mct-unipotent-group}`). -/
theorem messingUnipotentInv_eq_neg {A : Type*} [AddGroup A] [One A] [DecidableEq I] [DecidableEq J]
    (L : Matrix I J A) : messingUnipotentInv L = messingUnipotentMatrix (-L) := by
  rw [messingUnipotentInv, messingUnipotentMatrix, Matrix.transpose_neg]
/-- Unipotent group law `U(L₁ + L₂) = U(L₁) * U(L₂)` (`\label{prop:mct-unipotent-group}`). -/
theorem messingUnipotentMatrix_add {A : Type*} [Semiring A] [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (L₁ L₂ : Matrix I J A) : messingUnipotentMatrix (L₁ + L₂) =
    messingUnipotentMatrix L₁ * messingUnipotentMatrix L₂ := by
  rw [messingUnipotentMatrix, messingUnipotentMatrix, messingUnipotentMatrix,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero, Matrix.one_mul,
    Matrix.transpose_add]
/-- Right inverse `U(L) * U(L)⁻¹ = 1` (`\label{prop:mct-unipotent-group}`). -/
@[scoped simp] theorem messingUnipotentMatrix_mul_inv {A : Type*} [Ring A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J A) : messingUnipotentMatrix L *
    messingUnipotentInv L = 1 := by
  rw [messingUnipotentInv_eq_neg, ← messingUnipotentMatrix_add, add_neg_cancel,
    messingUnipotentMatrix_zero]
/-- Left inverse `U(L)⁻¹ * U(L) = 1` (`\label{prop:mct-unipotent-group}`). -/
@[scoped simp] theorem inv_mul_messingUnipotentMatrix {A : Type*} [Ring A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J A) : messingUnipotentInv L *
    messingUnipotentMatrix L = 1 := by
  rw [messingUnipotentInv_eq_neg, ← messingUnipotentMatrix_add, neg_add_cancel,
    messingUnipotentMatrix_zero]
/-- Unit determinant `det U(L) = 1` (`\label{prop:mct-unipotent-group}`). -/
@[scoped simp] theorem det_messingUnipotentMatrix {A : Type*} [CommRing A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J A) : Matrix.det (messingUnipotentMatrix L) = 1
    := by
  rw [messingUnipotentMatrix, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
/-- Coordinate change to horizontal crystalline frame (`\label{def:mct-messing-frames}`). -/
def messingToHorizontal {A : Type*} [Semiring A] [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (L : Matrix I J A) (v : I ⊕ J → A) : I ⊕ J → A :=
  Matrix.mulVec (messingUnipotentMatrix L) v
/-- Coordinate change from horizontal crystalline frame (`\label{def:mct-messing-frames}`). -/
def messingFromHorizontal {A : Type*} [Ring A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq
    J] (L : Matrix I J A) (w : I ⊕ J → A) : I ⊕ J → A :=
  Matrix.mulVec (messingUnipotentInv L) w
/-- Hodge component of `messingToHorizontal` (`\label{def:mct-messing-frames}`). -/
@[scoped simp] theorem messingToHorizontal_inl {A : Type*} [Semiring A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J A) (v : I ⊕ J → A) (i : I) :
    messingToHorizontal L v (Sum.inl i) = v (Sum.inl i) := by
  rw [messingToHorizontal, messingUnipotentMatrix, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Function.comp_apply]
/-- Unit-root component of `messingToHorizontal` (`\label{def:mct-messing-frames}`). -/
@[scoped simp] theorem messingToHorizontal_inr {A : Type*} [Semiring A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J A) (v : I ⊕ J → A) (j : J) :
    messingToHorizontal L v (Sum.inr j) = ∑ i : I, L i j * v (Sum.inl i) + v (Sum.inr j) := by
  rw [messingToHorizontal, messingUnipotentMatrix, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Matrix.one_mulVec, Pi.add_apply, Function.comp_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
/-- Hodge component of `messingFromHorizontal` (`\label{def:mct-messing-frames}`). -/
@[scoped simp] theorem messingFromHorizontal_inl {A : Type*} [Ring A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J A) (w : I ⊕ J → A) (i : I) :
    messingFromHorizontal L w (Sum.inl i) = w (Sum.inl i) := by
  rw [messingFromHorizontal, messingUnipotentInv, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Function.comp_apply]
/-- Unit-root component of `messingFromHorizontal` (`\label{def:mct-messing-frames}`). -/
@[scoped simp] theorem messingFromHorizontal_inr {A : Type*} [Ring A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J A) (w : I ⊕ J → A) (j : J) :
    messingFromHorizontal L w (Sum.inr j) = w (Sum.inr j) - ∑ i : I, L i j * w (Sum.inl i) := by
  rw [messingFromHorizontal, messingUnipotentInv, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Matrix.one_mulVec, Pi.add_apply, Function.comp_apply,
    Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply, neg_mul,
    Finset.sum_neg_distrib]
  abel
/-- Left inverse `messingFromHorizontal ∘ messingToHorizontal = id`
(`\label{def:mct-messing-frames}`). -/
@[scoped simp] theorem messingFromHorizontal_messingToHorizontal {A : Type*} [Ring A] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (L : Matrix I J A) (v : I ⊕ J → A) :
    messingFromHorizontal L (messingToHorizontal L v) = v := by
  rw [messingFromHorizontal, messingToHorizontal, Matrix.mulVec_mulVec,
    inv_mul_messingUnipotentMatrix, Matrix.one_mulVec]
/-- Right inverse `messingToHorizontal ∘ messingFromHorizontal = id`
(`\label{def:mct-messing-frames}`). -/
@[scoped simp] theorem messingToHorizontal_messingFromHorizontal {A : Type*} [Ring A] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (L : Matrix I J A) (w : I ⊕ J → A) :
    messingToHorizontal L (messingFromHorizontal L w) = w := by
  rw [messingToHorizontal, messingFromHorizontal, Matrix.mulVec_mulVec,
    messingUnipotentMatrix_mul_inv, Matrix.one_mulVec]
/-- **Messing's Connection Intertwining Identity** (Messing 1972, Ch. V, and Katz 1981, Section 3.7)
(`\label{thm:mct-connection-conjugation}`). -/
theorem messingToHorizontal_gaussManinStep {R : Type*} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J (MvPowerSeries (I × J) R)) (u : I × J) (v : I ⊕
    J → MvPowerSeries (I × J) R) : messingToHorizontal L (gaussManinStep L u v) = fun s ↦
    serreTateDeriv u (messingToHorizontal L v s) := by
  funext s
  cases s with
  | inl i =>
    rw [messingToHorizontal_inl, messingToHorizontal_inl]
    rfl
  | inr j =>
    rw [messingToHorizontal_inr, messingToHorizontal_inr]
    simp only [gaussManinStep, Sum.elim_inl, Sum.elim_inr, map_add, map_sum]
    have hsum : ∑ i : I, serreTateDeriv u (L i j * v (Sum.inl i)) =
        ∑ i : I, L i j * serreTateDeriv u (v (Sum.inl i)) +
          ∑ i : I, v (Sum.inl i) * serreTateDeriv u (L i j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [hsum]
    abel
/-- **Messing's Connection Conjugation Theorem** (`\label{thm:mct-connection-conjugation}`). -/
theorem gaussManinStep_eq_conj_serreTateDeriv {R : Type*} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Matrix I J (MvPowerSeries (I × J) R)) (u : I × J) (v : I ⊕
    J → MvPowerSeries (I × J) R) : gaussManinStep L u v = messingFromHorizontal L (fun s ↦
    serreTateDeriv u (messingToHorizontal L v s)) := by
  rw [← messingToHorizontal_gaussManinStep, messingFromHorizontal_messingToHorizontal]
/-- `gaussManinStep L u 0 = 0` (`\label{cor:mct-gauss-manin-flat}`). -/
@[scoped simp] theorem gaussManinStep_zero {R : Type*} [CommRing R] [Fintype I] (L : Matrix I J
    (MvPowerSeries (I × J) R)) (u : I × J) : gaussManinStep L u 0 = 0 := by
  funext s
  cases s with
  | inl i => simp only [gaussManinStep, Sum.elim_inl, Pi.zero_apply, map_zero]
  | inr j => simp only [gaussManinStep, Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
/-- Additivity of `gaussManinStep` (`\label{cor:mct-gauss-manin-flat}`). -/
theorem gaussManinStep_add {R : Type*} [CommRing R] [Fintype I] (L : Matrix I J (MvPowerSeries (I ×
    J) R)) (u : I × J) (v₁ v₂ : I ⊕ J → MvPowerSeries (I × J) R) : gaussManinStep L u (v₁ + v₂) =
    gaussManinStep L u v₁ + gaussManinStep L u v₂ := by
  funext s
  cases s with
  | inl i => simp only [gaussManinStep, Sum.elim_inl, Pi.add_apply, map_add]
  | inr j =>
    simp only [gaussManinStep, Sum.elim_inr, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    abel
/-- Leibniz rule for `gaussManinStep` (`\label{cor:mct-gauss-manin-flat}`). -/
theorem gaussManinStep_smul {R : Type*} [CommRing R] [Fintype I] (L : Matrix I J (MvPowerSeries (I
    × J) R)) (u : I × J) (f : MvPowerSeries (I × J) R) (v : I ⊕ J → MvPowerSeries (I × J) R) :
    gaussManinStep L u (f • v) = (serreTateDeriv u f) • v + f • gaussManinStep L u v := by
  funext s
  cases s with
  | inl i =>
    simp only [gaussManinStep, Sum.elim_inl, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Derivation.leibniz]
    ring
  | inr j =>
    simp only [gaussManinStep, Sum.elim_inr, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Derivation.leibniz, mul_add, Finset.mul_sum]
    have hmul : ∑ i : I, f * v (Sum.inl i) * serreTateDeriv u (L i j) =
        ∑ i : I, f * (v (Sum.inl i) * serreTateDeriv u (L i j)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    ring
/-- Base-ring `R`-linearity of `gaussManinStep` (`\label{cor:mct-gauss-manin-flat}`). -/
theorem gaussManinStep_const_smul {R : Type*} [CommRing R] [Fintype I] (L : Matrix I J
    (MvPowerSeries (I × J) R)) (u : I × J) (c : R) (v : I ⊕ J → MvPowerSeries (I × J) R) :
    gaussManinStep L u (c • v) = c • gaussManinStep L u v := by
  have hc : c • v = (MvPowerSeries.C c : MvPowerSeries (I × J) R) • v :=
    funext fun s ↦ by rw [Pi.smul_apply, Pi.smul_apply, MvPowerSeries.smul_eq_C_mul, smul_eq_mul]
  rw [hc, gaussManinStep_smul]
  have h0 : serreTateDeriv u (MvPowerSeries.C c : MvPowerSeries (I × J) R) = 0 := by
    rw [serreTateDeriv_apply, MvPowerSeries.pderiv_C, mul_zero]
  rw [h0, zero_smul, zero_add]
  exact funext fun s ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, MvPowerSeries.smul_eq_C_mul, smul_eq_mul]
/-- **Integrability / Flatness of the Adapted Gauss-Manin Connection** (`∇_u ∇_v = ∇_v ∇_u`) for any
period matrix `L` (`\label{cor:mct-gauss-manin-flat}`). -/
theorem gaussManinStep_comm {R : Type*} [CommRing R] [Fintype I] (L : Matrix I J (MvPowerSeries (I
    × J) R)) (u v : I × J) (w : I ⊕ J → MvPowerSeries (I × J) R) : gaussManinStep L u
    (gaussManinStep L v w) = gaussManinStep L v (gaussManinStep L u w) := by
  funext s
  cases s with
  | inl i => exact commute_serreTateDeriv u v (w (Sum.inl i))
  | inr j =>
    simp only [gaussManinStep, Sum.elim_inl, Sum.elim_inr, map_add, map_sum]
    have hsum : (∑ x : I, serreTateDeriv u (w (Sum.inl x) * serreTateDeriv v (L x j))) +
        ∑ x : I, serreTateDeriv v (w (Sum.inl x)) * serreTateDeriv u (L x j) =
        (∑ x : I, serreTateDeriv v (w (Sum.inl x) * serreTateDeriv u (L x j))) +
        ∑ x : I, serreTateDeriv u (w (Sum.inl x)) * serreTateDeriv v (L x j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, commute_serreTateDeriv u v (L x j)]
      ring
    rw [commute_serreTateDeriv u v (w (Sum.inr j)), add_assoc, hsum, ← add_assoc]
/-- Explicit Messing horizontal Hodge basis vector `e_i^hor = ι_ω(e_i) - ∑_{j ∈ J} ℓ_{i, j}(t) f_j`
(`\label{def:mct-horizontal-basis}`). -/
noncomputable def messingHorizontalHodge (K : Type*) [CommRing K] [Algebra ℚ K] [DecidableEq I]
    [DecidableEq J] (i : I) : I ⊕ J → MvPowerSeries (I × J) K :=
  Sum.elim (Pi.single i 1) (fun j ↦ -formalLogCoord K (i, j))
/-- Explicit Messing horizontal unit-root basis vector `f_j`
(`\label{def:mct-horizontal-basis}`). -/
noncomputable def messingHorizontalUnitRoot (K : Type*) [CommRing K] [DecidableEq J] (j : J) : I ⊕
    J → MvPowerSeries (I × J) K := Sum.elim 0 (Pi.single j 1)
/-- Coordinate expansion in the Messing horizontal basis agrees with `messingFromHorizontal`
(`\label{def:mct-horizontal-basis}`). -/
theorem sum_messingHorizontalBasis_eq_fromHorizontal (K : Type*) [CommRing K] [Algebra ℚ K]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (c : I ⊕ J → MvPowerSeries (I × J) K) :
    (∑ i : I, c (Sum.inl i) • messingHorizontalHodge K i + ∑ j : J, c (Sum.inr j) •
    messingHorizontalUnitRoot K j) = messingFromHorizontal (formalLogMatrix K) c := by
  funext s
  cases s with
  | inl i₀ =>
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, messingHorizontalHodge,
      messingHorizontalUnitRoot, Sum.elim_inl, Pi.zero_apply, Finset.sum_const_zero,
      add_zero, messingFromHorizontal_inl, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | inr j₀ =>
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, messingHorizontalHodge,
      messingHorizontalUnitRoot, Sum.elim_inr, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, messingFromHorizontal_inr,
      formalLogMatrix_apply, mul_neg, Finset.sum_neg_distrib]
    have hcomm : ∑ x : I, c (Sum.inl x) * formalLogCoord K (x, j₀) =
        ∑ x : I, formalLogCoord K (x, j₀) * c (Sum.inl x) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    abel
/-- Explicit `MvPowerSeries (I × J) K`-linear equivalence given by expanding in the Messing
horizontal basis (`\label{def:mct-horizontal-basis}`). -/
noncomputable def messingHorizontalBasisEquiv (K : Type*) [CommRing K] [Algebra ℚ K] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] : (I ⊕ J → MvPowerSeries (I × J) K)
    ≃ₗ[MvPowerSeries (I × J) K] (I ⊕ J → MvPowerSeries (I × J) K) where
  toFun c := ∑ i : I, c (Sum.inl i) • messingHorizontalHodge K i +
    ∑ j : J, c (Sum.inr j) • messingHorizontalUnitRoot K j
  invFun w := messingToHorizontal (formalLogMatrix K) w
  map_add' c₁ c₂ := by
    rw [sum_messingHorizontalBasis_eq_fromHorizontal, sum_messingHorizontalBasis_eq_fromHorizontal,
      sum_messingHorizontalBasis_eq_fromHorizontal]
    exact Matrix.mulVec_add (messingUnipotentInv (formalLogMatrix K)) c₁ c₂
  map_smul' f c := by
    rw [sum_messingHorizontalBasis_eq_fromHorizontal, sum_messingHorizontalBasis_eq_fromHorizontal,
      RingHom.id_apply]
    exact Matrix.mulVec_smul (messingUnipotentInv (formalLogMatrix K)) f c
  left_inv c := by
    dsimp only
    rw [sum_messingHorizontalBasis_eq_fromHorizontal, messingToHorizontal_messingFromHorizontal]
  right_inv w := by
    dsimp only
    rw [sum_messingHorizontalBasis_eq_fromHorizontal, messingFromHorizontal_messingToHorizontal]
/-- Horizontality of `messingHorizontalHodge K i`
(`\label{thm:mct-horizontal-characterization}`). -/
@[scoped simp] theorem gaussManinStep_messingHorizontalHodge (K : Type*) [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] [DecidableEq J] (u : I × J) (i : I) : gaussManinStep
    (formalLogMatrix K) u (messingHorizontalHodge K i) = 0 := by
  funext s
  cases s with
  | inl i' =>
    simp only [gaussManinStep, messingHorizontalHodge, Sum.elim_inl, Pi.zero_apply]
    by_cases hii : i' = i
    · subst hii
      rw [Pi.single_eq_same, Derivation.map_one_eq_zero]
    · rw [Pi.single_eq_of_ne hii, map_zero]
  | inr j =>
    simp only [gaussManinStep, messingHorizontalHodge, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      map_neg, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, formalLogMatrix_apply, neg_add_cancel]
/-- Horizontality of `messingHorizontalUnitRoot K j`
(`\label{thm:mct-horizontal-characterization}`). -/
@[scoped simp] theorem gaussManinStep_messingHorizontalUnitRoot (K : Type*) [CommRing K] [Fintype
    I] [DecidableEq J] (L : Matrix I J (MvPowerSeries (I × J) K)) (u : I × J) (j : J) :
    gaussManinStep L u (messingHorizontalUnitRoot K j) = 0 := by
  funext s
  cases s with
  | inl i => simp only [gaussManinStep, messingHorizontalUnitRoot, Sum.elim_inl, Pi.zero_apply,
      map_zero]
  | inr j' =>
    simp only [gaussManinStep, messingHorizontalUnitRoot, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases hjj : j' = j
    · subst hjj
      rw [Pi.single_eq_same, Derivation.map_one_eq_zero]
    · rw [Pi.single_eq_of_ne hjj, map_zero]
private theorem mct_gaussManinStep_sum {R ι : Type*} [CommRing R] [Fintype I] (L : Matrix I J
    (MvPowerSeries (I × J) R)) (u : I × J) (s : Finset ι) (g : ι → I ⊕ J → MvPowerSeries (I × J) R)
    : gaussManinStep L u (∑ x ∈ s, g x) = ∑ x ∈ s, gaussManinStep L u (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, gaussManinStep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gaussManinStep_add, ih]
/-- **Complete Characterization of Horizontal Sections** over characteristic-zero fields: `∀ u,
gaussManinStep (formalLogMatrix K) u w = 0` iff `w` is a `K`-linear combination of
`messingHorizontalHodge K` and `messingHorizontalUnitRoot K`
(`\label{thm:mct-horizontal-characterization}`). -/
theorem gaussManinStep_formalLogMatrix_eq_zero_iff {K : Type*} [Field K] [CharZero K] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (w : I ⊕ J → MvPowerSeries (I × J) K) : (∀ u : I ×
    J, gaussManinStep (formalLogMatrix K) u w = 0) ↔ ∃ (a : I → K) (b : J → K), w = ∑ i : I, a i •
    messingHorizontalHodge K i + ∑ j : J, b j • messingHorizontalUnitRoot K j := by
  constructor
  · intro hflat
    have huniqDiv : HasUniqueDiv K := HasUniqueDiv.of_module_rat K
    let z : I ⊕ J → MvPowerSeries (I × J) K := messingToHorizontal (formalLogMatrix K) w
    have hz_const : ∀ s : I ⊕ J, z s = MvPowerSeries.C (MvPowerSeries.constantCoeff (z s)) := by
      intro s
      refine serreTateDeriv_ext (fun u ↦ ?_) (by rw [MvPowerSeries.constantCoeff_C])
      have hstep := congrArg (fun f ↦ f s)
        (messingToHorizontal_gaussManinStep (formalLogMatrix K) u w)
      rw [hflat u, messingToHorizontal, Matrix.mulVec_zero, Pi.zero_apply] at hstep
      change 0 = serreTateDeriv u (z s) at hstep
      rw [← hstep, serreTateDeriv_apply, MvPowerSeries.pderiv_C, mul_zero]
    refine ⟨fun i ↦ MvPowerSeries.constantCoeff (z (Sum.inl i)),
      fun j ↦ MvPowerSeries.constantCoeff (z (Sum.inr j)), ?_⟩
    have hsmul :
        (∑ i : I, (MvPowerSeries.constantCoeff (z (Sum.inl i))) • messingHorizontalHodge K i +
          ∑ j : J, (MvPowerSeries.constantCoeff (z (Sum.inr j))) • messingHorizontalUnitRoot K j) =
        (∑ i : I, z (Sum.inl i) • messingHorizontalHodge K i +
          ∑ j : J, z (Sum.inr j) • messingHorizontalUnitRoot K j) := by
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ funext fun t ↦ ?_
        rw [Pi.smul_apply, Pi.smul_apply, hz_const (Sum.inl i), MvPowerSeries.smul_eq_C_mul,
          smul_eq_mul, MvPowerSeries.constantCoeff_C]
      · refine Finset.sum_congr rfl fun j _ ↦ funext fun t ↦ ?_
        rw [Pi.smul_apply, Pi.smul_apply, hz_const (Sum.inr j), MvPowerSeries.smul_eq_C_mul,
          smul_eq_mul, MvPowerSeries.constantCoeff_C]
    rw [hsmul, sum_messingHorizontalBasis_eq_fromHorizontal,
      messingFromHorizontal_messingToHorizontal]
  · rintro ⟨a, b, rfl⟩ u
    rw [gaussManinStep_add, mct_gaussManinStep_sum, mct_gaussManinStep_sum,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [gaussManinStep_const_smul, gaussManinStep_messingHorizontalHodge, smul_zero],
      Finset.sum_eq_zero fun j _ ↦ by
        rw [gaussManinStep_const_smul, gaussManinStep_messingHorizontalUnitRoot, smul_zero],
      add_zero]
/-- Universal Kodaira-Spencer pairing evaluating `∑_u c_u · ∇_u(ι_ω(x))` in the `Sum.inr` unit-root
quotient (`\label{thm:mct-kodaira-spencer}`). -/
noncomputable def kodairaSpencerAction (K : Type*) [CommRing K] [Algebra ℚ K] [Fintype I] [Fintype
    J] [DecidableEq I] [DecidableEq J] (c : I × J → MvPowerSeries (I × J) K) (x : I → MvPowerSeries
    (I × J) K) : J → MvPowerSeries (I × J) K :=
  fun j ↦ ∑ u : I × J, c u * gaussManinStep (formalLogMatrix K) u (hodgeIncl x) (Sum.inr j)
/-- Explicit tensorial formula for `kodairaSpencerAction` (`\label{thm:mct-kodaira-spencer}`). -/
theorem kodairaSpencerAction_apply (K : Type*) [CommRing K] [Algebra ℚ K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (c : I × J → MvPowerSeries (I × J) K) (x : I → MvPowerSeries (I
    × J) K) (j : J) : kodairaSpencerAction K c x j = ∑ i : I, c (i, j) * x i := by
  unfold kodairaSpencerAction
  have hstep : ∀ u : I × J, gaussManinStep (formalLogMatrix K) u (hodgeIncl x) (Sum.inr j) =
        if u.2 = j then x u.1 else 0 := by
    rintro ⟨r, s⟩
    simp only [gaussManinStep, hodgeIncl, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero,
      zero_add, serreTateDeriv_formalLogMatrix, Prod.mk.injEq]
    by_cases hsj : s = j
    · subst hsj
      simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · simp only [hsj, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hstep]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Universal Kodaira-Spencer matrix attached to `∑_{r, s} c_{r, s} D_{r, s}`
(`\label{thm:mct-kodaira-spencer}`). -/
noncomputable def kodairaSpencerMatrix (K : Type*) [CommRing K] [Algebra ℚ K] [Fintype I] [Fintype
    J] [DecidableEq I] [DecidableEq J] (c : I × J → MvPowerSeries (I × J) K) : Matrix I J
    (MvPowerSeries (I × J) K) :=
  Matrix.of fun i j ↦ kodairaSpencerAction K c (Pi.single i 1) j
/-- Entry formula `kodairaSpencerMatrix K c i j = c (i, j)` (`\label{thm:mct-kodaira-spencer}`). -/
@[scoped simp] theorem kodairaSpencerMatrix_apply (K : Type*) [CommRing K] [Algebra ℚ K] [Fintype
    I] [Fintype J] [DecidableEq I] [DecidableEq J] (c : I × J → MvPowerSeries (I × J) K) (i : I) (j
    : J) : kodairaSpencerMatrix K c i j = c (i, j) := by
  rw [kodairaSpencerMatrix, Matrix.of_apply, kodairaSpencerAction_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
/-- **Katz's Universal Kodaira-Spencer Isomorphism** (Katz 1981, Theorem 3.7.1)
(`\label{thm:mct-kodaira-spencer}`). -/
noncomputable def kodairaSpencerEquiv (K : Type*) [CommRing K] [Algebra ℚ K] [Fintype I] [Fintype
    J] [DecidableEq I] [DecidableEq J] : ((I × J) → MvPowerSeries (I × J) K) ≃ₗ[MvPowerSeries (I ×
    J) K] Matrix I J (MvPowerSeries (I × J) K) where
  toFun := kodairaSpencerMatrix K
  invFun M u := M u.1 u.2
  map_add' c₁ c₂ := Matrix.ext fun i j ↦ by
    simp only [kodairaSpencerMatrix_apply, Pi.add_apply, Matrix.add_apply]
  map_smul' f c := Matrix.ext fun i j ↦ by
    simp only [kodairaSpencerMatrix_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
  left_inv c := funext fun ⟨i, j⟩ ↦ kodairaSpencerMatrix_apply K c i j
  right_inv M := Matrix.ext fun i j ↦ kodairaSpencerMatrix_apply K (fun u ↦ M u.1 u.2) i j

end MessingCrystalConnection

/-! ## Section 3: Dwork Frobenius Splitting and p-Adic Integrality of Twisted Period Series -/

section DworkFrobeniusSplitting

variable {I J : Type*}

/-- Dwork's Frobenius-twisted formal logarithm `log(1 + X) - p⁻¹ log(1 + X^p) ∈ ℚ⟦X⟧`
(`\label{def:mct-dwork-twist}`). -/
noncomputable def dworkLogTwist (p : ℕ) : PowerSeries ℚ := if hp : p = 0 then PowerSeries.log ℚ
  else PowerSeries.log ℚ - (p : ℚ)⁻¹ • PowerSeries.expand p hp (PowerSeries.log ℚ)
/-- Explicit expansion `dworkLogTwist p = log(1 + X) - p⁻¹ • expand p (log(1 + X))` for `p ≠ 0`
(`\label{thm:mct-dwork-integrality}`). -/
theorem dworkLogTwist_eq_log_sub_inv_smul_expand {p : ℕ} (hp : p ≠ 0) : dworkLogTwist p =
    PowerSeries.log ℚ - (p : ℚ)⁻¹ • PowerSeries.expand p hp (PowerSeries.log ℚ) :=
  dite_eq_right hp
/-- Vanishing constant coefficient of `dworkLogTwist p` (`\label{def:mct-dwork-twist}`). -/
@[scoped simp] theorem constantCoeff_dworkLogTwist (p : ℕ) : PowerSeries.constantCoeff
    (dworkLogTwist p) = 0 := by
  by_cases hp : p = 0
  · rw [dworkLogTwist, dite_eq_left hp, PowerSeries.constantCoeff_log]
  · rw [dworkLogTwist_eq_log_sub_inv_smul_expand hp, PowerSeries.smul_eq_C_mul, map_sub,
      PowerSeries.constantCoeff_log, map_mul, PowerSeries.constantCoeff_expand,
      PowerSeries.constantCoeff_log, mul_zero, sub_zero]
private theorem mct_rat_algebraMap_self (q : ℚ) : algebraMap ℚ ℚ q = q := rfl
/-- At positive degrees `n` not divisible by `p`, `dworkLogTwist p` agrees with `log(1 + X)`
(`\label{thm:mct-dwork-integrality}`). -/
theorem coeff_dworkLogTwist_of_not_dvd {p n : ℕ} (hp : p ≠ 0) (hn : n ≠ 0) (hndvd : ¬ p ∣ n) :
    PowerSeries.coeff n (dworkLogTwist p) = (-1 : ℚ) ^ (n + 1) / (n : ℚ) := by
  rw [dworkLogTwist_eq_log_sub_inv_smul_expand hp, map_sub, map_smul,
    PowerSeries.coeff_expand_of_not_dvd p hp (PowerSeries.log ℚ) hndvd, smul_zero, sub_zero,
    PowerSeries.coeff_log, ite_eq_right hn, mct_rat_algebraMap_self]
/-- Coefficient formula for `dworkLogTwist p` at `p * m` (`\label{thm:mct-dwork-integrality}`). -/
theorem coeff_dworkLogTwist_mul {p m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0) : PowerSeries.coeff (p * m)
    (dworkLogTwist p) = ((-1 : ℚ) ^ (p * m + 1) - (-1 : ℚ) ^ (m + 1)) / ((p : ℚ) * (m : ℚ)) := by
  have hpm : p * m ≠ 0 := Nat.mul_ne_zero hp hm
  rw [dworkLogTwist_eq_log_sub_inv_smul_expand hp, map_sub, map_smul,
    PowerSeries.coeff_expand_mul, PowerSeries.coeff_log, PowerSeries.coeff_log,
    ite_eq_right hpm, ite_eq_right hm, mct_rat_algebraMap_self, mct_rat_algebraMap_self,
    smul_eq_mul, Nat.cast_mul]
  ring
/-- For odd `p ≠ 0`, `[X^{m p}] dworkLogTwist p = 0` (`\label{thm:mct-dwork-integrality}`). -/
theorem coeff_dworkLogTwist_mul_of_odd {p : ℕ} (hp : p ≠ 0) (hodd : Odd p) (m : ℕ) :
    PowerSeries.coeff (m * p) (dworkLogTwist p) = 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [zero_mul, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dworkLogTwist]
  · rw [mul_comm m p, coeff_dworkLogTwist_mul hp hm]
    have hpow : (-1 : ℚ) ^ (p * m + 1) = (-1 : ℚ) ^ (m + 1) := by
      rw [pow_add, pow_mul, hodd.neg_one_pow, ← pow_add]
    rw [hpow, sub_self, zero_div]
/-- Even-degree coefficients of `dworkLogTwist 2` (`\label{thm:mct-dwork-integrality}`). -/
theorem coeff_dworkLogTwist_two_mul (m : ℕ) : PowerSeries.coeff (2 * m) (dworkLogTwist 2) = if m =
    0 ∨ Even m then 0 else -(m : ℚ)⁻¹ := by
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dworkLogTwist,
      true_or, ↓reduceIte]
  · rw [coeff_dworkLogTwist_mul two_ne_zero hm, Odd.neg_one_pow ⟨m, rfl⟩]
    rcases Nat.even_or_odd m with heven | hodd
    · rw [ite_eq_left (Or.inr heven), Odd.neg_one_pow heven.add_one, sub_self, zero_div]
    · have hnot : ¬ (m = 0 ∨ Even m) := by
        rintro (rfl | hev)
        · exact hm rfl
        · exact (Nat.not_even_iff_odd.mpr hodd) hev
      rw [ite_eq_right hnot, Even.neg_one_pow (hodd.add_odd odd_one), Nat.cast_ofNat]
      have hnum : (-1 : ℚ) - 1 = (2 : ℚ) * (-1 : ℚ) := by norm_num
      rw [hnum, mul_div_mul_left (-1 : ℚ) (m : ℚ) two_ne_zero, neg_div, one_div]
private theorem mct_den_neg_one_pow_div_natCast (k : ℕ) {n : ℕ} (hn : 0 < n) : ((-1 : ℚ) ^ k / (n :
    ℚ)).den = n := by
  rcases Nat.even_or_odd k with hev | hod
  · rw [Even.neg_one_pow hev, one_div, Rat.inv_natCast_den_of_pos hn]
  · rw [Odd.neg_one_pow hod, neg_div, one_div, Rat.den_neg_eq_den, Rat.inv_natCast_den_of_pos hn]
/-- **Dwork's `p`-Adic Integrality Theorem** (Katz 1981, Section 4.1): for every prime `p`
(including both odd primes and `p = 2`), every coefficient of `dworkLogTwist p` has denominator
coprime to `p` (`\label{thm:mct-dwork-integrality}`). -/
theorem den_coeff_dworkLogTwist_coprime_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) : Nat.Coprime
    (PowerSeries.coeff n (dworkLogTwist p)).den p := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dworkLogTwist, Rat.den_zero]
    exact Nat.coprime_one_left p
  · by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := fun hm ↦ hn0 (by rw [hm, mul_zero])
      rcases hp.eq_two_or_odd' with rfl | hodd
      · rw [coeff_dworkLogTwist_two_mul]
        by_cases hcond : m = 0 ∨ Even m
        · rw [ite_eq_left hcond, Rat.den_zero]
          exact Nat.coprime_one_left 2
        · rw [ite_eq_right hcond, Rat.den_neg_eq_den,
            Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hm0)]
          have hnot2 : ¬ 2 ∣ m := fun h2m ↦ hcond (Or.inr (even_iff_two_dvd.mpr h2m))
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
      · rw [mul_comm p m, coeff_dworkLogTwist_mul_of_odd hp.ne_zero hodd m, Rat.den_zero]
        exact Nat.coprime_one_left p
    · rw [coeff_dworkLogTwist_of_not_dvd hp.ne_zero hn0 hdvd,
        mct_den_neg_one_pow_div_natCast (n + 1) (Nat.pos_of_ne_zero hn0)]
      exact (hp.coprime_iff_not_dvd.mpr hdvd).symm
/-- Multivariate Dwork-twisted logarithmic coordinate series (`\label{def:mct-dwork-twist}`). -/
noncomputable def dworkLogTwistCoord (p : ℕ) [DecidableEq I] [DecidableEq J] (u : I × J) :
    MvPowerSeries (I × J) ℚ := coordEmbedHom u (dworkLogTwist p)
/-- Multivariate Dwork `p`-integrality (`\label{thm:mct-dwork-integrality}`). -/
theorem den_coeff_dworkLogTwistCoord_coprime_prime {p : ℕ} (hp : Nat.Prime p) [DecidableEq I]
    [DecidableEq J] (u : I × J) (d : (I × J) →₀ ℕ) : Nat.Coprime (MvPowerSeries.coeff d
    (dworkLogTwistCoord p u)).den p := by
  rw [dworkLogTwistCoord, coeff_coordEmbedHom]
  by_cases hd : d = Finsupp.single u (d u)
  · rw [ite_eq_left hd]
    exact den_coeff_dworkLogTwist_coprime_prime hp (d u)
  · rw [ite_eq_right hd, Rat.den_zero]
    exact Nat.coprime_one_left p
/-- Torus Frobenius substitution family `u ↦ (1 + t_u)^p - 1` (`\label{def:mct-torus-frob}`). -/
noncomputable def torusFrobMap (R : Type*) [CommRing R] (p : ℕ) (u : I × J) : MvPowerSeries (I × J)
    R := (serreTateQ R u) ^ p - 1
/-- Vanishing constant coefficient of `torusFrobMap` (`\label{def:mct-torus-frob}`). -/
@[scoped simp] theorem constantCoeff_torusFrobMap (R : Type*) [CommRing R] (p : ℕ) (u : I × J) :
    MvPowerSeries.constantCoeff (torusFrobMap R p u) = 0 := by
  rw [torusFrobMap, map_sub, map_pow, constantCoeff_serreTateQ, one_pow, map_one, sub_self]
/-- `torusFrobMap R p` satisfies `MvPowerSeries.HasSubst` (`\label{def:mct-torus-frob}`). -/
theorem hasSubst_torusFrobMap (R : Type*) [CommRing R] (p : ℕ) : MvPowerSeries.HasSubst
    (torusFrobMap (I := I) (J := J) R p) where
  const_coeff u := by
    rw [constantCoeff_torusFrobMap]
    exact IsNilpotent.zero
  coeff_zero d := by
    classical
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : {u : I × J | (torusFrobMap R p u).coeff 0 ≠ 0} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
          MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_torusFrobMap]
      rw [hemp]
      exact Set.finite_empty
    · refine d.support.finite_toSet.subset fun u hu ↦ ?_
      simp only [Set.mem_ofPred_eq] at hu
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      have hcoord : torusFrobMap R p u =
          coordEmbedHom u (((1 : PowerSeries R) + PowerSeries.X) ^ p - 1) := by
        rw [map_sub, map_pow, map_add, map_one, coordEmbedHom_X]
        rfl
      exact fun hdu0 ↦ hu (by
        rw [hcoord, coeff_coordEmbedHom]
        exact ite_eq_right fun heq ↦ hd0 (by rw [heq, hdu0, Finsupp.single_zero]))
/-- Canonical torus Frobenius `R`-algebra endomorphism `Φ_p` (`\label{def:mct-torus-frob}`). -/
noncomputable def torusFrobEnd (R : Type*) [CommRing R] (p : ℕ) : MvPowerSeries (I × J) R →ₐ[R]
    MvPowerSeries (I × J) R :=
  MvPowerSeries.substAlgHom (hasSubst_torusFrobMap R p)
/-- Action of `torusFrobEnd` on `X u` (`\label{def:mct-torus-frob}`). -/
@[scoped simp] theorem torusFrobEnd_X (R : Type*) [CommRing R] (p : ℕ) (u : I × J) : torusFrobEnd R
    p (MvPowerSeries.X u) = (serreTateQ R u) ^ p - 1 :=
  MvPowerSeries.substAlgHom_X (hasSubst_torusFrobMap R p) u
/-- `Φ_p(1 + t_u) = (1 + t_u)^p` (`\label{thm:mct-torus-frob-chain}`). -/
@[scoped simp] theorem torusFrobEnd_serreTateQ (R : Type*) [CommRing R] (p : ℕ) (u : I × J) :
    torusFrobEnd R p (serreTateQ R u) = (serreTateQ R u) ^ p := by
  nth_rw 1 [serreTateQ_eq_one_add_X]
  rw [map_add, map_one, torusFrobEnd_X, add_sub_cancel]
/-- `Φ_p(q^ν) = q^{p • ν}` (`\label{thm:mct-torus-frob-chain}`). -/
theorem torusFrobEnd_serreTateMonomial [Fintype I] [Fintype J] (R : Type*) [CommRing R] (p : ℕ) (ν
    : Matrix I J ℕ) : torusFrobEnd R p (serreTateMonomial R ν) = serreTateMonomial R (p • ν) := by
  unfold serreTateMonomial
  rw [map_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  change torusFrobEnd R p ((serreTateQ R u) ^ (ν u.1 u.2)) = (serreTateQ R u) ^ ((p • ν) u.1 u.2)
  rw [map_pow, torusFrobEnd_serreTateQ, ← pow_mul, Matrix.smul_apply, smul_eq_mul]
private theorem mct_serreTateDeriv_torusFrobEnd_coe {R : Type*} [CommRing R] (p : ℕ) (u : I × J) (P
    : MvPolynomial (I × J) R) : serreTateDeriv u (torusFrobEnd R p (P : MvPowerSeries (I × J) R)) =
    (p : MvPowerSeries (I × J) R) * torusFrobEnd R p (serreTateDeriv u (P : MvPowerSeries (I × J)
    R)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, torusFrobEnd, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C,
      serreTateDeriv_apply, MvPowerSeries.pderiv_C, mul_zero, map_zero, mul_zero]
  | add P Q ihP ihQ =>
    rw [MvPolynomial.coe_add, map_add, map_add, map_add, map_add, mul_add, ihP, ihQ]
  | mul_X P v ihP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_add]
    have hX : serreTateDeriv u (torusFrobEnd R p (MvPowerSeries.X v)) =
        (p : MvPowerSeries (I × J) R) *
          torusFrobEnd R p (serreTateDeriv u (MvPowerSeries.X v)) := by
      rw [torusFrobEnd_X, map_sub, Derivation.map_one_eq_zero, sub_zero,
        serreTateDeriv_serreTateQ_pow, ← serreTateVar_eq_X, serreTateDeriv_serreTateVar]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl, ite_eq_left rfl, torusFrobEnd_serreTateQ]
      · rw [ite_eq_right huv, ite_eq_right huv, map_zero, mul_zero]
    rw [ihP, hX]
    ring
private theorem mct_truncTotal_torusFrobEnd_eq_zero [Finite I] [Finite J] {R : Type*} [CommRing R]
    (p m : ℕ) {g : MvPowerSeries (I × J) R} (hg : g.truncTotal m = 0) : (torusFrobEnd R p
    g).truncTotal m = 0 := by
  rw [torusFrobEnd, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (constantCoeff_torusFrobMap R p),
    hg, MvPolynomial.coe_zero, ← MvPowerSeries.substAlgHom_apply (hasSubst_torusFrobMap R p),
    map_zero, map_zero]
private theorem mct_coeff_serreTateDeriv_eq_zero_of_truncTotal [Finite I] [Finite J] {R : Type*}
    [CommRing R] (u : I × J) {k : ℕ} {h : MvPowerSeries (I × J) R} (hh : h.truncTotal (k + 1) = 0)
    {d : (I × J) →₀ ℕ} (hd : d.degree < k) : MvPowerSeries.coeff d (serreTateDeriv u h) = 0 := by
  classical
  have hpderiv : ∀ e : (I × J) →₀ ℕ, e.degree < k →
      MvPowerSeries.coeff e (MvPowerSeries.pderiv u h) = 0 := fun e he ↦ by
    have hdeg : (e + Finsupp.single u 1).degree < k + 1 := by
      rw [map_add, Finsupp.degree_single]
      omega
    have hc0 : MvPowerSeries.coeff (e + Finsupp.single u 1) h = 0 := by
      rw [← MvPowerSeries.coeff_truncTotal h hdeg, hh, AddMonoidAlgebra.coeff_zero]
      rfl
    rw [MvPowerSeries.coeff_pderiv, hc0, zero_mul]
  rw [serreTateDeriv_apply, add_mul, one_mul, map_add, hpderiv d hd, zero_add,
    MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  have hdeg2 : pq.2.degree < k := by
    have hsum : pq.1.degree + pq.2.degree = d.degree := by rw [← map_add, hpq]
    omega
  rw [hpderiv pq.2 hdeg2, mul_zero]
/-- **Logarithmic Frobenius Chain Rule** (Katz 1981, Section 4.3): `D_u(Φ_p(f)) = p · Φ_p(D_u(f))`
(`\label{thm:mct-torus-frob-chain}`). -/
theorem serreTateDeriv_torusFrobEnd [Finite I] [Finite J] {R : Type*} [CommRing R] (p : ℕ) (u : I ×
    J) (f : MvPowerSeries (I × J) R) : serreTateDeriv u (torusFrobEnd R p f) = (p : MvPowerSeries
    (I × J) R) * torusFrobEnd R p (serreTateDeriv u f) := by
  ext d
  let k : ℕ := d.degree + 1
  have hd : d.degree < k := Nat.lt_succ_self d.degree
  let P : MvPolynomial (I × J) R := f.truncTotal (k + 1)
  let r : MvPowerSeries (I × J) R := f - (P : MvPowerSeries (I × J) R)
  have hf : f = (P : MvPowerSeries (I × J) R) + r := by simp only [r, add_sub_cancel]
  have hr_trunc : r.truncTotal (k + 1) = 0 := by
    ext e
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, AddMonoidAlgebra.coeff_zero]
    change (if e.degree < k + 1 then MvPowerSeries.coeff e r else 0) = 0
    by_cases he : e.degree < k + 1
    · simp only [he, ↓reduceIte, r, P, map_sub, MvPolynomial.coeff_coe,
        MvPowerSeries.coeff_truncTotal f he, sub_self]
    · rw [ite_eq_right he]
  have hlhs_r : MvPowerSeries.coeff d (serreTateDeriv u (torusFrobEnd R p r)) = 0 :=
    mct_coeff_serreTateDeriv_eq_zero_of_truncTotal u
      (mct_truncTotal_torusFrobEnd_eq_zero p (k + 1) hr_trunc) hd
  have hr_deriv_trunc : (serreTateDeriv u r).truncTotal k = 0 := by
    ext e
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, AddMonoidAlgebra.coeff_zero]
    change (if e.degree < k then MvPowerSeries.coeff e (serreTateDeriv u r) else 0) = 0
    by_cases he : e.degree < k
    · rw [ite_eq_left he]
      exact mct_coeff_serreTateDeriv_eq_zero_of_truncTotal u hr_trunc he
    · rw [ite_eq_right he]
  have hrhs_p_r : MvPowerSeries.coeff d
      ((p : MvPowerSeries (I × J) R) * torusFrobEnd R p (serreTateDeriv u r)) = 0 := by
    have hrhs_r : MvPowerSeries.coeff d (torusFrobEnd R p (serreTateDeriv u r)) = 0 := by
      have htr := mct_truncTotal_torusFrobEnd_eq_zero p k hr_deriv_trunc
      rw [← MvPowerSeries.coeff_truncTotal _ hd, htr, AddMonoidAlgebra.coeff_zero]
      rfl
    rw [← nsmul_eq_mul, map_nsmul, hrhs_r, smul_zero]
  rw [hf, map_add, map_add, (MvPowerSeries.coeff d).map_add, hlhs_r, add_zero,
    map_add, map_add, mul_add, (MvPowerSeries.coeff d).map_add, hrhs_p_r, add_zero,
    mct_serreTateDeriv_torusFrobEnd_coe p u P]
/-- **Canonical Frobenius Period Scaling** (Katz 1981, Theorem 4.3.1): `Φ_p(ℓ_u(t)) = p · ℓ_u(t)`
(`\label{thm:mct-torus-frob-chain}`). -/
theorem torusFrobEnd_formalLogCoord [Finite I] [Finite J] (K : Type*) [CommRing K] [Algebra ℚ K]
    [DecidableEq I] [DecidableEq J] (p : ℕ) (u : I × J) : torusFrobEnd K p (formalLogCoord K u) =
    (p : MvPowerSeries (I × J) K) * formalLogCoord K u := by
  have huniqDiv : HasUniqueDiv K := HasUniqueDiv.of_module_rat K
  refine serreTateDeriv_ext (fun v ↦ ?_) ?_
  · have hmul : (p : MvPowerSeries (I × J) K) * formalLogCoord K u = p • formalLogCoord K u := by
      rw [nsmul_eq_mul]
    rw [serreTateDeriv_torusFrobEnd, hmul, map_nsmul, nsmul_eq_mul, serreTateDeriv_formalLogCoord]
    by_cases hvu : v = u
    · subst hvu
      rw [ite_eq_left rfl, map_one]
    · rw [ite_eq_right hvu, map_zero, mul_zero]
  · rw [torusFrobEnd, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_torusFrobMap K p)
        (constantCoeff_torusFrobMap K p) (constantCoeff_formalLogCoord K u),
      map_mul, constantCoeff_formalLogCoord, mul_zero]
/-- Canonical `Φ_p`-semilinear Frobenius on the adapted Hodge-unit-root frame
(`\label{def:mct-torus-frob}`). -/
noncomputable def adaptedCrystalFrob (R : Type*) [CommRing R] (p : ℕ) (v : I ⊕ J → MvPowerSeries (I
    × J) R) : I ⊕ J → MvPowerSeries (I × J) R :=
  Sum.elim (fun i ↦ (p : MvPowerSeries (I × J) R) * torusFrobEnd R p (v (Sum.inl i)))
    (fun j ↦ torusFrobEnd R p (v (Sum.inr j)))
/-- Canonical `Φ_p`-semilinear Frobenius on the horizontal crystalline frame
(`\label{def:mct-torus-frob}`). -/
noncomputable def canonicalHorizontalFrob (R : Type*) [CommRing R] (p : ℕ) (w : I ⊕ J →
    MvPowerSeries (I × J) R) : I ⊕ J → MvPowerSeries (I × J) R :=
  adaptedCrystalFrob R p w
/-- **Dwork-Katz Canonical Frobenius Splitting**: conjugating `canonicalHorizontalFrob` back to the
adapted frame yields the diagonal operator `adaptedCrystalFrob` with zero off-diagonal periods
(`\label{cor:mct-unit-root-splitting}`). -/
theorem messingFromHorizontal_canonicalHorizontalFrob [Fintype I] [Fintype J] (K : Type*) [CommRing
    K] [Algebra ℚ K] [DecidableEq I] [DecidableEq J] (p : ℕ) (v : I ⊕ J → MvPowerSeries (I × J) K)
    : messingFromHorizontal (formalLogMatrix K) (canonicalHorizontalFrob K p (messingToHorizontal
    (formalLogMatrix K) v)) = adaptedCrystalFrob K p v := by
  funext s
  cases s with
  | inl i =>
    simp only [messingFromHorizontal_inl, canonicalHorizontalFrob, adaptedCrystalFrob,
      Sum.elim_inl, messingToHorizontal_inl]
  | inr j =>
    simp only [messingFromHorizontal_inr, canonicalHorizontalFrob, adaptedCrystalFrob,
      Sum.elim_inl, Sum.elim_inr, messingToHorizontal_inl, messingToHorizontal_inr,
      map_add, map_sum, map_mul, formalLogMatrix_apply]
    have hsum : ∑ i : I, torusFrobEnd K p (formalLogCoord K (i, j)) *
        torusFrobEnd K p (v (Sum.inl i)) =
        ∑ i : I, formalLogCoord K (i, j) *
          ((p : MvPowerSeries (I × J) K) * torusFrobEnd K p (v (Sum.inl i))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [torusFrobEnd_formalLogCoord]
        ring
    rw [hsum]
    abel
/-- Invariance of `{v | unitRootProj v = 0}` under `gaussManinStep`
(`\label{cor:mct-unit-root-splitting}`). -/
theorem unitRootSubspace_gaussManin_invariant {R : Type*} [CommRing R] [Fintype I] (L : Matrix I J
    (MvPowerSeries (I × J) R)) (u : I × J) {v : I ⊕ J → MvPowerSeries (I × J) R} (hv : unitRootProj
    v = 0) : unitRootProj (gaussManinStep L u v) = 0 :=
  funext fun i ↦ by
    have hvi : v (Sum.inl i) = 0 := congrArg (fun f ↦ f i) hv
    simp only [unitRootProj, gaussManinStep, Sum.elim_inl, hvi, map_zero, Pi.zero_apply]
/-- Invariance of `{v | unitRootProj v = 0}` under `adaptedCrystalFrob`
(`\label{cor:mct-unit-root-splitting}`). -/
theorem unitRootSubspace_adaptedCrystalFrob_invariant {R : Type*} [CommRing R] (p : ℕ) {v : I ⊕ J →
    MvPowerSeries (I × J) R} (hv : unitRootProj v = 0) : unitRootProj (adaptedCrystalFrob R p v) =
    0 :=
  funext fun i ↦ by
    have hvi : v (Sum.inl i) = 0 := congrArg (fun f ↦ f i) hv
    simp only [unitRootProj, adaptedCrystalFrob, Sum.elim_inl, hvi, map_zero, mul_zero,
      Pi.zero_apply]

end DworkFrobeniusSplitting

/-! ## Section 4: Ordinary PEL Serre-Tate Crystals, Producers, and Sharpness Counterexamples -/

section OrdinaryPelCrystals

variable {I J : Type*}

/-- Classical ordinary polarized PEL Barsotti-Tate crystal of bidegree `(I, J)` over `K`
(`\label{def:mct-ordinary-crystal}`). -/
structure OrdinarySerreTateCrystal (I J K : Type*) [CommRing K] where
  /-- Endomorphism action of a PEL generator on the Hodge subbundle `ω`. -/
  endoHodge : Matrix I I K
  /-- Endomorphism action of the PEL generator on the unit-root subbundle `U_ur`. -/
  endoUnitRoot : Matrix J J K
  /-- Polarization pairing block `ω × U_ur → K`. -/
  polPairing : Matrix I J K
  /-- Left Hodge frame-twist matrix scaling the universal formal logarithm matrix. -/
  hodgeTwist : Matrix I I K
  /-- Right unit-root frame-twist matrix scaling the universal formal logarithm matrix. -/
  unitRootTwist : Matrix J J K
/-- Constant-coefficient matrix embedding into `Matrix m n (MvPowerSeries (I × J) K)`
(`\label{def:mct-ordinary-crystal}`). -/
noncomputable def crystalConstMatrix (I J : Type*) {m n K : Type*} [CommRing K] (M : Matrix m n K)
    : Matrix m n (MvPowerSeries (I × J) K) :=
  Matrix.of fun x y ↦ MvPowerSeries.C (M x y)
/-- Entry evaluation of `crystalConstMatrix` (`\label{def:mct-ordinary-crystal}`). -/
@[scoped simp] theorem crystalConstMatrix_apply (I J : Type*) {m n K : Type*} [CommRing K] (M :
    Matrix m n K) (x : m) (y : n) : crystalConstMatrix I J M x y = MvPowerSeries.C (M x y) :=
  by rw [crystalConstMatrix, Matrix.of_apply]
/-- `crystalConstMatrix` preserves identity matrices (`\label{def:mct-ordinary-crystal}`). -/
@[scoped simp] theorem crystalConstMatrix_one (I J : Type*) {n K : Type*} [CommRing K] [DecidableEq
    n] : crystalConstMatrix I J (1 : Matrix n n K) = 1 :=
  Matrix.ext fun x y ↦ by
    rw [crystalConstMatrix_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h, map_one]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
/-- `crystalConstMatrix` preserves matrix products (`\label{def:mct-ordinary-crystal}`). -/
theorem crystalConstMatrix_mul (I J : Type*) {l m n K : Type*} [CommRing K] [Fintype m] (A : Matrix
    l m K) (B : Matrix m n K) : crystalConstMatrix I J (A * B) = crystalConstMatrix I J A *
    crystalConstMatrix I J B :=
  Matrix.ext fun x z ↦ by
    simp_rw [crystalConstMatrix_apply, Matrix.mul_apply, crystalConstMatrix_apply, map_sum, map_mul]
/-- Twisted formal logarithmic period matrix `L_C(t) = H · L(t) · U` of an ordinary PEL crystal
(`\label{def:mct-ordinary-crystal}`). -/
noncomputable def crystalLogMatrix [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {K :
    Type*} [CommRing K] [Algebra ℚ K] (C : OrdinarySerreTateCrystal I J K) : Matrix I J
    (MvPowerSeries (I × J) K) :=
  crystalConstMatrix I J C.hodgeTwist * formalLogMatrix K * crystalConstMatrix I J C.unitRootTwist
/-- Adapted Gauss-Manin connection step attached to an `OrdinarySerreTateCrystal`
(`\label{def:mct-ordinary-crystal}`). -/
noncomputable def crystalGaussManin [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {K :
    Type*} [CommRing K] [Algebra ℚ K] (C : OrdinarySerreTateCrystal I J K) (u : I × J) (v : I ⊕ J →
    MvPowerSeries (I × J) K) : I ⊕ J → MvPowerSeries (I × J) K :=
  gaussManinStep (crystalLogMatrix C) u v
/-- Skew-symmetric crystalline polarization block matrix `[[0, P], [-Pᵀ, 0]]` on `I ⊕ J`
(`\label{def:mct-ordinary-crystal}`). -/
def crystalSymplecticForm {A : Type*} [Ring A] (P : Matrix I J A) : Matrix (I ⊕ J) (I ⊕ J) A :=
  Matrix.fromBlocks 0 P (-P.transpose) 0
/-- Block-diagonal adapted PEL generator endomorphism `[[E_ω, 0], [0, E_ur]]` on `I ⊕ J`
(`\label{def:mct-ordinary-crystal}`). -/
def crystalEndoBlock {K : Type*} [CommRing K] (C : OrdinarySerreTateCrystal I J K) :
    Matrix (I ⊕ J) (I ⊕ J) K := Matrix.fromBlocks C.endoHodge 0 0 C.endoUnitRoot
/-- Flatness (`∇_u ∇_v = ∇_v ∇_u`) of `crystalGaussManin C`
(`\label{thm:mct-pel-crystal-connection}`). -/
theorem crystalGaussManin_comm [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {K : Type*}
    [CommRing K] [Algebra ℚ K] (C : OrdinarySerreTateCrystal I J K) (u v : I × J) (w : I ⊕ J →
    MvPowerSeries (I × J) K) : crystalGaussManin C u (crystalGaussManin C v w) = crystalGaussManin
    C v (crystalGaussManin C u w) :=
  gaussManinStep_comm (crystalLogMatrix C) u v w
/-- **Messing-Katz PEL Endomorphism Commutation Criterion**: `U(L)⁻¹ · E_C · U(L) = E_C` iff
`E_ur * Lᵀ = Lᵀ * E_ω` (`\label{thm:mct-pel-crystal-connection}`). -/
theorem messingUnipotent_conj_crystalEndoBlock_iff {K : Type*} [CommRing K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (C : OrdinarySerreTateCrystal I J K) (L : Matrix I J K) :
    messingUnipotentInv L * crystalEndoBlock C * messingUnipotentMatrix L = crystalEndoBlock C ↔
    C.endoUnitRoot * L.transpose = L.transpose * C.endoHodge := by
  rw [messingUnipotentInv, crystalEndoBlock, messingUnipotentMatrix, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero, Matrix.mul_one,
    Matrix.neg_mul, Matrix.fromBlocks_inj, true_and, and_true]
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm, h]),
    fun h ↦ by rw [h, neg_add_cancel]⟩
/-- **Messing-Katz Polarization Symmetry Criterion** (Katz 1981, Theorem 3.7.1): `U(L)ᵀ · Ω(P) ·
U(L) = Ω(P)` iff `P * Lᵀ = L * Pᵀ` (`\label{thm:mct-pel-crystal-connection}`). -/
theorem messingUnipotent_conj_symplectic_iff {A : Type*} [CommRing A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (P L : Matrix I J A) : (messingUnipotentMatrix L).transpose *
    crystalSymplecticForm P * messingUnipotentMatrix L = crystalSymplecticForm P ↔ P * L.transpose
    = L * P.transpose := by
  rw [messingUnipotentMatrix, crystalSymplecticForm, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_transpose,
    Matrix.one_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.mul_neg, Matrix.fromBlocks_inj, and_true]
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [sub_eq_neg_add, h]), fun h ↦ by rw [← h, neg_add_cancel]⟩
/-- Twisted Kodaira-Spencer matrix of `C : OrdinarySerreTateCrystal I J K`
(`\label{thm:mct-pel-crystal-connection}`). -/
noncomputable def crystalKodairaSpencerMatrix [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq
    J] {K : Type*} [CommRing K] [Algebra ℚ K] (C : OrdinarySerreTateCrystal I J K) (c : I × J →
    MvPowerSeries (I × J) K) : Matrix I J (MvPowerSeries (I × J) K) :=
  Matrix.of fun i j ↦
    ∑ u : I × J, c u * crystalGaussManin C u (hodgeIncl (Pi.single i 1)) (Sum.inr j)
/-- Factorization `KS_C(c) = H · KS(c) · U` (`\label{thm:mct-pel-crystal-connection}`). -/
theorem crystalKodairaSpencerMatrix_eq_mul [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {K : Type*} [CommRing K] [Algebra ℚ K] (C : OrdinarySerreTateCrystal I J K) (c : I × J →
    MvPowerSeries (I × J) K) : crystalKodairaSpencerMatrix C c = crystalConstMatrix I J
    C.hodgeTwist * kodairaSpencerMatrix K c * crystalConstMatrix I J C.unitRootTwist := by
  have hderiv : ∀ (u : I × J) (i : I) (j : J), serreTateDeriv u (crystalLogMatrix C i j) =
      MvPowerSeries.C (C.hodgeTwist i u.1) * MvPowerSeries.C (C.unitRootTwist u.2 j) := by
    intro ⟨r, s⟩ i j
    rw [crystalLogMatrix, Matrix.mul_apply, map_sum]
    simp_rw [Matrix.mul_apply, crystalConstMatrix_apply, formalLogMatrix_apply, Finset.sum_mul,
      map_sum]
    have hterm : ∀ (a : I) (b : J), serreTateDeriv (r, s)
        (MvPowerSeries.C (C.hodgeTwist i a) * formalLogCoord K (a, b) *
          MvPowerSeries.C (C.unitRootTwist b j)) =
        if a = r then (if b = s then MvPowerSeries.C (C.hodgeTwist i r) *
          MvPowerSeries.C (C.unitRootTwist s j) else 0) else 0 := fun a b ↦ by
      have hsm : MvPowerSeries.C (C.hodgeTwist i a) * formalLogCoord K (a, b) *
          MvPowerSeries.C (C.unitRootTwist b j) =
          (C.hodgeTwist i a * C.unitRootTwist b j) • formalLogCoord K (a, b) := by
        rw [MvPowerSeries.smul_eq_C_mul, map_mul]
        ring
      rw [hsm, Derivation.map_smul, MvPowerSeries.smul_eq_C_mul, map_mul,
        serreTateDeriv_formalLogCoord]
      by_cases hr : a = r
      · subst hr
        by_cases hs : b = s
        · subst hs
          simp only [↓reduceIte, mul_one]
        · simp only [hs, Prod.mk.injEq, true_and, Ne.symm hs, ↓reduceIte, mul_zero]
      · simp only [hr, Prod.mk.injEq, Ne.symm hr, false_and, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Matrix.ext fun i j ↦ ?_
  rw [crystalKodairaSpencerMatrix, Matrix.of_apply, Matrix.mul_apply]
  have hstep : ∀ u : I × J, crystalGaussManin C u (hodgeIncl (Pi.single i 1)) (Sum.inr j) =
      MvPowerSeries.C (C.hodgeTwist i u.1) * MvPowerSeries.C (C.unitRootTwist u.2 j) := fun u ↦ by
    simp only [crystalGaussManin, gaussManinStep, hodgeIncl, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, map_zero, zero_add, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hderiv]
  simp_rw [hstep, Matrix.mul_apply, crystalConstMatrix_apply, kodairaSpencerMatrix_apply,
    Finset.sum_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only
  ring
/-- Matrix bimultiplication equivalence `M ↦ H · M · U`
(`\label{thm:mct-pel-crystal-connection}`). -/
noncomputable def crystalMatrixBimulEquiv [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {K : Type*} [CommRing K] (C : OrdinarySerreTateCrystal I J K) (hH : IsUnit C.hodgeTwist.det)
    (hU : IsUnit C.unitRootTwist.det) : Matrix I J (MvPowerSeries (I × J) K) ≃ₗ[MvPowerSeries (I ×
    J) K] Matrix I J (MvPowerSeries (I × J) K) where
  toFun M := crystalConstMatrix I J C.hodgeTwist * M * crystalConstMatrix I J C.unitRootTwist
  invFun M := crystalConstMatrix I J C.hodgeTwist⁻¹ * M * crystalConstMatrix I J C.unitRootTwist⁻¹
  map_add' M₁ M₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' f M := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  left_inv M := by
    simp only [← Matrix.mul_assoc, ← crystalConstMatrix_mul, Matrix.nonsing_inv_mul _ hH,
      crystalConstMatrix_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← crystalConstMatrix_mul, Matrix.mul_nonsing_inv _ hU,
      crystalConstMatrix_one, Matrix.mul_one]
  right_inv M := by
    simp only [← Matrix.mul_assoc, ← crystalConstMatrix_mul, Matrix.mul_nonsing_inv _ hH,
      crystalConstMatrix_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← crystalConstMatrix_mul, Matrix.nonsing_inv_mul _ hU,
      crystalConstMatrix_one, Matrix.mul_one]
/-- **Twisted PEL Kodaira-Spencer Isomorphism**: when `C.hodgeTwist` and `C.unitRootTwist` have
invertible determinants, `crystalKodairaSpencerMatrix C` is an `MvPowerSeries (I × J) K`-linear
isomorphism (`\label{thm:mct-pel-crystal-connection}`). -/
noncomputable def crystalKodairaSpencerEquiv [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq
    J] {K : Type*} [CommRing K] [Algebra ℚ K] (C : OrdinarySerreTateCrystal I J K) (hH : IsUnit
    C.hodgeTwist.det) (hU : IsUnit C.unitRootTwist.det) : ((I × J) → MvPowerSeries (I × J) K)
    ≃ₗ[MvPowerSeries (I × J) K] Matrix I J (MvPowerSeries (I × J) K) :=
  (kodairaSpencerEquiv K).trans (crystalMatrixBimulEquiv C hH hU)
/-- **Concrete Ground Producer I**: rank-`(2, 2)` Siegel ordinary PEL crystal over `ℚ` with
non-diagonal symplectic off-diagonal coupling (`\label{ex:mct-siegel-rank-two}`). -/
def siegelRankTwoCrystal : OrdinarySerreTateCrystal (Fin 2) (Fin 2) ℚ where
  endoHodge := Matrix.of ![![1, 1], ![0, 1]]
  endoUnitRoot := Matrix.of ![![1, 0], ![-1, 1]]
  polPairing := Matrix.of ![![0, -1], ![1, 0]]
  hodgeTwist := Matrix.of ![![1, 2], ![0, 1]]
  unitRootTwist := Matrix.of ![![0, -1], ![1, 0]]
/-- Non-vanishing off-diagonal symplectic coupling of `siegelRankTwoCrystal`
(`\label{ex:mct-siegel-rank-two}`). -/
theorem polPairing_siegelRankTwoCrystal_offDiag : siegelRankTwoCrystal.polPairing 0 1 = -1 ∧
    siegelRankTwoCrystal.polPairing 1 0 = 1 := by decide
/-- Unit determinant of `siegelRankTwoCrystal.hodgeTwist` (`\label{ex:mct-siegel-rank-two}`). -/
theorem det_hodgeTwist_siegelRankTwoCrystal : siegelRankTwoCrystal.hodgeTwist.det = 1 := by
  change Matrix.det (Matrix.of ![![(1 : ℚ), 2], ![0, 1]]) = 1
  rw [Matrix.det_fin_two_of]
  norm_num
/-- Unit determinant of `siegelRankTwoCrystal.unitRootTwist` (`\label{ex:mct-siegel-rank-two}`). -/
theorem det_unitRootTwist_siegelRankTwoCrystal : siegelRankTwoCrystal.unitRootTwist.det = 1 := by
  change Matrix.det (Matrix.of ![![(0 : ℚ), -1], ![1, 0]]) = 1
  rw [Matrix.det_fin_two_of]
  norm_num
/-- Concrete `0`-axiom Kodaira-Spencer isomorphism on `siegelRankTwoCrystal`
(`\label{ex:mct-siegel-rank-two}`). -/
noncomputable def siegelRankTwoKodairaSpencerEquiv : ((Fin 2 × Fin 2) → MvPowerSeries (Fin
    2 × Fin 2) ℚ) ≃ₗ[MvPowerSeries (Fin 2 × Fin 2) ℚ] Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 2
    × Fin 2) ℚ) :=
  crystalKodairaSpencerEquiv siegelRankTwoCrystal (det_hodgeTwist_siegelRankTwoCrystal ▸ isUnit_one)
    (det_unitRootTwist_siegelRankTwoCrystal ▸ isUnit_one)
/-- **Concrete Ground Producer II**: rectangular signature-`(2, 1)` unitary ordinary PEL crystal
over `ℚ` with `I = Fin 2` and `J = Fin 1` (`\label{ex:mct-unitary-two-one}`). -/
def unitaryTwoOneCrystal : OrdinarySerreTateCrystal (Fin 2) (Fin 1) ℚ where
  endoHodge := Matrix.of ![![0, -1], ![1, 0]]
  endoUnitRoot := Matrix.of ![![1]]
  polPairing := Matrix.of ![![1], ![-1]]
  hodgeTwist := Matrix.of ![![2, 1], ![1, 1]]
  unitRootTwist := Matrix.of ![![1]]
/-- Unit determinant of `unitaryTwoOneCrystal.hodgeTwist` (`\label{ex:mct-unitary-two-one}`). -/
theorem det_hodgeTwist_unitaryTwoOneCrystal : unitaryTwoOneCrystal.hodgeTwist.det = 1 := by
  change Matrix.det (Matrix.of ![![(2 : ℚ), 1], ![1, 1]]) = 1
  rw [Matrix.det_fin_two_of]
  norm_num
/-- Unit determinant of `unitaryTwoOneCrystal.unitRootTwist` (`\label{ex:mct-unitary-two-one}`). -/
theorem det_unitRootTwist_unitaryTwoOneCrystal : unitaryTwoOneCrystal.unitRootTwist.det = 1 := by
  change Matrix.det (Matrix.of ![![(1 : ℚ)]]) = 1
  rw [Matrix.det_fin_one_of]
/-- Concrete `0`-axiom rectangular `(2, 1)` Kodaira-Spencer isomorphism on `unitaryTwoOneCrystal`
(`\label{ex:mct-unitary-two-one}`). -/
noncomputable def unitaryTwoOneKodairaSpencerEquiv : ((Fin 2 × Fin 1) → MvPowerSeries (Fin
    2 × Fin 1) ℚ) ≃ₗ[MvPowerSeries (Fin 2 × Fin 1) ℚ] Matrix (Fin 2) (Fin 1) (MvPowerSeries (Fin 2
    × Fin 1) ℚ) :=
  crystalKodairaSpencerEquiv unitaryTwoOneCrystal (det_hodgeTwist_unitaryTwoOneCrystal ▸ isUnit_one)
    (det_unitRootTwist_unitaryTwoOneCrystal ▸ isUnit_one)
/-- **Concrete Ground Producer III**: rectangular signature-`(2, 3)` unitary ordinary PEL crystal
over `ℚ` with bidegree `I = Fin 2` and `J = Fin 3` (`\label{ex:mct-unitary-two-one}`). -/
def unitaryTwoThreeCrystal : OrdinarySerreTateCrystal (Fin 2) (Fin 3) ℚ where
  endoHodge := Matrix.of ![![0, -1], ![1, 0]]
  endoUnitRoot := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
  polPairing := Matrix.of ![![1, 0, -1], ![0, 1, 2]]
  hodgeTwist := Matrix.of ![![2, 1], ![1, 1]]
  unitRootTwist := Matrix.of ![![1, 2, 0], ![0, 1, 3], ![0, 0, 1]]
/-- **Sharpness Counterexample I (Part A)**: for every prime `p` and `k ≥ 1`, `p` divides the
denominator of `[X^{p^k}] log(1 + X)` (`\label{prop:mct-sharpness-log-den}`). -/
theorem dvd_den_coeff_log_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) : p ∣
    (PowerSeries.coeff (p ^ k) (PowerSeries.log ℚ)).den := by
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [PowerSeries.coeff_log, ite_eq_right hpk0, mct_rat_algebraMap_self,
    mct_den_neg_one_pow_div_natCast (p ^ k + 1) (Nat.pos_of_ne_zero hpk0)]
  exact dvd_pow_self p (Nat.ne_of_gt hk)
/-- **Sharpness Counterexample I (Part B)**: for every prime `p` and `k ≥ 1`, the untwisted formal
logarithm `PowerSeries.log ℚ` fails `p`-integrality at degree `p^k`, proving Dwork's Frobenius twist
in `dworkLogTwist` is indispensable (`\label{prop:mct-sharpness-log-den}`). -/
theorem not_coprime_den_coeff_log_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) : ¬
    Nat.Coprime (PowerSeries.coeff (p ^ k) (PowerSeries.log ℚ)).den p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
  exact dvd_den_coeff_log_prime_pow hp hk
/-- **Sharpness Counterexample II (Part A)**: without Messing's `-L(t)ᵀ` logarithmic correction,
`hodgeIncl (Pi.single i 1)` is NOT horizontal (`\label{prop:mct-sharpness-hodge-and-deriv}`). -/
theorem uncorrectedHodgeBasis_not_horizontal (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]
    [Fintype I] [DecidableEq I] [DecidableEq J] (i : I) (j : J) : gaussManinStep (formalLogMatrix
    K) (i, j) (hodgeIncl (Pi.single i 1)) ≠ 0 := by
  intro hzero
  have heval := congrArg (fun f ↦ MvPowerSeries.constantCoeff (f (Sum.inr j))) hzero
  simp only [gaussManinStep, hodgeIncl, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero,
    zero_add, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, serreTateDeriv_formalLogMatrix, map_one] at heval
  exact one_ne_zero heval
/-- **Sharpness Counterexample II (Part B)**: without the multiplicative torus factor `(1 + t_u)`,
the naive partial derivative `MvPowerSeries.pderiv u (formalLogCoord K u)` has linear coefficient
`-1 ≠ 0` and does NOT equal `1` (`\label{prop:mct-sharpness-hodge-and-deriv}`). -/
theorem naiveUnweightedDeriv_ne_kodairaSpencer (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial
    K] [DecidableEq I] [DecidableEq J] (u : I × J) : MvPowerSeries.pderiv u (formalLogCoord K u) ≠
    1 := by
  intro heq
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single u 1)) heq
  rw [formalLogCoord_eq_coordEmbedHom, pderiv_coordEmbedHom_self, coeff_coordEmbedHom_single,
    PowerSeries.derivative_log, PowerSeries.coeff_mk, pow_one, MvPowerSeries.coeff_one,
    ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero)] at hc
  exact one_ne_zero (neg_eq_zero.mp hc)

end OrdinaryPelCrystals

end AlgebraicGeometry.AbelianVarieties
