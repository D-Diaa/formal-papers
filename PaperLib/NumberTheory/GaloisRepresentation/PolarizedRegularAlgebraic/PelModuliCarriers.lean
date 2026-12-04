/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Star.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PEL Unitary Moduli Algebraic Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this self-contained
Layer-0 carrier module packages the pure-Mathlib algebraic foundations of simple unitary PEL
(polarization, endomorphism, and level) Shimura data following Kottwitz (1992, §§1–2, 5), Harris
and Taylor (2001, §§I.1, III.1, III.4), Minkowski (1887), and Serre (1960):

1. **Involutive division algebras and rank-`1` cusp vanishing**: left-regular traces, star-adjoint
   `B`-sesquilinear pairings `BSesquilinearForm`, skew-Hermitian symmetry `IsSkewHermitian`,
   isotropic submodules `IsIsotropicSubmodule`, proper isotropic carriers
   `ProperIsotropicBSubspace`, rank-`1` division-ring cusp vanishing
   `isEmpty_properIsotropicBSubspace_of_finrank_one` and
   `isotropic_eq_bot_of_divisionRing_finrank_one`, and the Gaussian rational skew pairing
   `gaussSkewPairing` on `GaussRat = ℚ[i]`.
2. **Unitary signatures and Kottwitz determinant condition**: fixed-point-free conjugation
   involutions `IsConjInvolution`, CM half-systems `IsCMHalfSystem`, unitary signatures
   `UnitarySignature`, simple Kottwitz–Harris–Taylor signatures `simpleKhtSignature`, Kottwitz
   characteristic polynomials `kottwitzCharPoly`, reflex stabilizers `reflexStabilizer`, the
   quadratic `n ≠ 2` trivial-stabilizer theorem `reflexStabilizer_quadSimpleSignature_eq_bot`,
   the module-level condition `HasKottwitzCharPoly`, and universal realization
   `hasKottwitzCharPoly_modelAction`.
3. **Minkowski–Serre principal congruence torsion-freeness**: level-`N` reduction homomorphisms
   `modLevelHom`, principal congruence subgroups `principalCongruenceSubgroup`, torsion-freeness
   `IsTorsionFreeSubgroup`, binomial valuation descent, and the unconditional theorem
   `isTorsionFreeSubgroup_principalCongruenceSubgroup` for `N ≥ 3`.

## Source correspondence (`PelModuliCarriers.tex`, `\label{sec:pra-pmc-overview}`)

* `\label{def:pra-pmc-carriers}`: algebraic PEL carriers (`BSesquilinearForm`, `UnitarySignature`,
  `simpleKhtSignature`, `kottwitzCharPoly`, `reflexStabilizer`, `HasKottwitzCharPoly`,
  `modLevelHom`, `principalCongruenceSubgroup`, `IsTorsionFreeSubgroup`).
* `\label{thm:pra-pmc-main}`: rank-`1` cusp vanishing
  (`isotropic_eq_bot_of_divisionRing_finrank_one`), Kottwitz determinant realization
  (`hasKottwitzCharPoly_modelAction`), trivial quadratic stabilizer
  (`reflexStabilizer_quadSimpleSignature_eq_bot`), and unconditional Minkowski–Serre
  torsion-freeness (`isTorsionFreeSubgroup_principalCongruenceSubgroup`).
-/

public noncomputable section

open Matrix Module Polynomial
open scoped Matrix QuadraticAlgebra

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace PelModuli

/-! ### 1. Involutive Division Algebras, `B`-Sesquilinear Pairings, and Rank-`1` Cusp Vanishing -/

section InvolutiveDivisionAlgebraSection

/-- Left-regular `F`-linear trace `Tr_{B/F}(x) = tr_F(y ↦ x * y)` on an `F`-algebra `B`. -/
@[expose] def leftRegularTrace (F B : Type*) [CommRing F] [Ring B] [Algebra F B] :
    B →ₗ[F] F :=
  (LinearMap.trace F B).comp (Algebra.lmul F B).toLinearMap

/-- Unfolding formula for `leftRegularTrace`. -/
@[simp] theorem leftRegularTrace_apply (F B : Type*) [CommRing F] [Ring B] [Algebra F B]
    (x : B) : leftRegularTrace F B x = LinearMap.trace F B (Algebra.lmul F B x) := rfl

/-- Cyclicity `Tr_{B/F}(x * y) = Tr_{B/F}(y * x)` of the left-regular trace. -/
theorem leftRegularTrace_mul_comm {F B : Type*} [CommRing F] [Ring B] [Algebra F B] (x y : B) :
    leftRegularTrace F B (x * y) = leftRegularTrace F B (y * x) := by
  simp only [leftRegularTrace_apply]
  have hxy : (Algebra.lmul F B (x * y) : B →ₗ[F] B) =
      (Algebra.lmul F B x : B →ₗ[F] B) * (Algebra.lmul F B y : B →ₗ[F] B) := by
    ext z
    simp [mul_assoc]
  have hyx : (Algebra.lmul F B (y * x) : B →ₗ[F] B) =
      (Algebra.lmul F B y : B →ₗ[F] B) * (Algebra.lmul F B x : B →ₗ[F] B) := by
    ext z
    simp [mul_assoc]
  rw [hxy, hyx, LinearMap.trace_mul_comm]

/-- A star-compatible `B`-sesquilinear pairing `ψ : V → V → F` on a left `B`-module `V` over `F`
is an `F`-bilinear form satisfying Rosati adjointness `ψ (b • v) w = ψ v (star b • w)`. -/
@[ext]
structure BSesquilinearForm (F B V : Type*) [CommRing F] [Ring B] [Algebra F B] [StarRing B]
    [AddCommGroup V] [Module F V] [Module B V] [IsScalarTower F B V] where
  /-- Underlying `F`-bilinear form on `V`. -/
  toBilin : LinearMap.BilinForm F V
  /-- Rosati `B`-star adjointness `ψ (b • v) w = ψ v (star b • w)`. -/
  smul_left_star' : ∀ (b : B) (v w : V), toBilin (b • v) w = toBilin v (star b • w)

namespace BSesquilinearForm

variable {F B V : Type*} [CommRing F] [Ring B] [Algebra F B] [StarRing B]
variable [AddCommGroup V] [Module F V] [Module B V] [IsScalarTower F B V]

/-- Function-like coercion viewing a `BSesquilinearForm` as a map `V → V → F`. -/
instance instFunLike : FunLike (BSesquilinearForm F B V) V (V → F) where
  coe ψ v w := ψ.toBilin v w
  coe_injective ψ₁ ψ₂ h := by
    ext v w
    exact congr_fun (congr_fun h v) w

/-- Evaluation of `ψ.toBilin` agrees with coercion application `ψ v w`. -/
@[simp] theorem toBilin_apply (ψ : BSesquilinearForm F B V) (v w : V) :
    ψ.toBilin v w = ψ v w := rfl

/-- Evaluation of `BSesquilinearForm.mk L h` agrees with `L v w`. -/
@[simp] theorem mk_apply (L : LinearMap.BilinForm F V)
    (h : ∀ (b : B) (v w : V), L (b • v) w = L v (star b • w)) (v w : V) :
    (⟨L, h⟩ : BSesquilinearForm F B V) v w = L v w := rfl

/-- Rosati `B`-star adjointness `ψ (b • v) w = ψ v (star b • w)`. -/
theorem smul_left_star (ψ : BSesquilinearForm F B V) (b : B) (v w : V) :
    ψ (b • v) w = ψ v (star b • w) := ψ.smul_left_star' b v w

/-- Left zero vanishing `ψ 0 w = 0`. -/
@[simp] theorem map_zero_left (ψ : BSesquilinearForm F B V) (w : V) : ψ 0 w = 0 :=
  LinearMap.BilinForm.zero_left w

/-- Zero `B`-sesquilinear pairing. -/
instance instZero : Zero (BSesquilinearForm F B V) where zero := ⟨0, fun _ _ _ ↦ rfl⟩

/-- Evaluation of the zero `B`-sesquilinear pairing. -/
@[simp] theorem zero_apply (v w : V) : (0 : BSesquilinearForm F B V) v w = 0 := rfl

/-- Non-vanishing characterization: `ψ ≠ 0` iff there exist `v, w : V` with `ψ v w ≠ 0`. -/
theorem ne_zero_iff {ψ : BSesquilinearForm F B V} :
    ψ ≠ 0 ↔ ∃ v w : V, ψ v w ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨v, w, hvw⟩ h0 ↦ ?_⟩
  · by_contra hall
    apply h
    ext v w
    by_contra hvw
    exact hall ⟨v, w, hvw⟩
  · rw [h0, zero_apply] at hvw
    exact hvw rfl

/-- `ψ` is *skew-Hermitian* (antisymmetric as an `F`-valued PEL pairing) if `ψ v w = -ψ w v`. -/
@[expose] def IsSkewHermitian (ψ : BSesquilinearForm F B V) : Prop :=
  ∀ v w : V, ψ v w = -ψ w v

end BSesquilinearForm

section IsotropicCarriers

variable {F B V : Type*} [CommRing F] [Ring B] [Algebra F B] [StarRing B]
variable [AddCommGroup V] [Module F V] [Module B V] [IsScalarTower F B V]

/-- A `B`-submodule `W ≤ V` is *totally isotropic* with respect to `ψ` if `ψ` vanishes identically
on `W × W`. -/
@[expose] def IsIsotropicSubmodule (ψ : BSesquilinearForm F B V) (W : Submodule B V) : Prop :=
  ∀ v ∈ W, ∀ w ∈ W, ψ v w = 0

/-- The trivial submodule `⊥` is always totally isotropic. -/
@[simp] theorem isIsotropicSubmodule_bot (ψ : BSesquilinearForm F B V) :
    IsIsotropicSubmodule ψ ⊥ := by
  intro v hv _ _
  rw [(Submodule.mem_bot (R := B)).mp hv, ψ.map_zero_left]

/-- Carrier of *proper nonzero totally isotropic `B`-subspaces* of `(V, ψ)`, indexing nontrivial
parabolic boundary strata of the associated PEL linear datum. -/
structure ProperIsotropicBSubspace (ψ : BSesquilinearForm F B V) where
  /-- Underlying `B`-submodule `W ≤ V`. -/
  submodule : Submodule B V
  /-- Nonzero condition `W ≠ ⊥`. -/
  ne_bot : submodule ≠ ⊥
  /-- Properness condition `W ≠ ⊤`. -/
  ne_top : submodule ≠ ⊤
  /-- Total isotropy `ψ|_{W × W} = 0`. -/
  isotropic : IsIsotropicSubmodule ψ submodule

end IsotropicCarriers

/-- Canonical Kottwitz rank-`1` trace pairing `ψ_a(v, w) = Tr_{B/F}(v * a * star w)` on the left
regular `B`-module `V = B`. -/
@[expose] def rankOneTracePairing (F B : Type*) [CommRing F] [Ring B] [Algebra F B] [StarRing B]
    (hstar : ∀ (r : F) (x : B), star (r • x) = r • star x) (a : B) :
    BSesquilinearForm F B B where
  toBilin :=
    { toFun v :=
        { toFun w := leftRegularTrace F B (v * a * star w)
          map_add' w₁ w₂ := by rw [star_add, mul_add, map_add]
          map_smul' r w := by rw [hstar, mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' v₁ v₂ := by
        ext w
        simp [add_mul]
      map_smul' r v := by
        ext w
        simp }
  smul_left_star' b v w := by
    change leftRegularTrace F B ((b * v) * a * star w) =
      leftRegularTrace F B (v * a * star (star b * w))
    have hmul1 : (b * v) * a * star w = b * (v * a * star w) := by simp [mul_assoc]
    have hmul2 : v * a * star (star b * w) = (v * a * star w) * b := by
      rw [star_mul, star_star]
      simp [mul_assoc]
    rw [hmul1, hmul2, leftRegularTrace_mul_comm]

/-- Evaluation formula for `rankOneTracePairing`. -/
@[simp] theorem rankOneTracePairing_apply {F B : Type*} [CommRing F] [Ring B] [Algebra F B]
    [StarRing B] (hstar : ∀ (r : F) (x : B), star (r • x) = r • star x) (a v w : B) :
    rankOneTracePairing F B hstar a v w = leftRegularTrace F B (v * a * star w) := rfl

/-- When `a` is skew-adjoint (`star a = -a`) and `Tr_{B/F}` is `star`-invariant,
`rankOneTracePairing F B hstar a` is skew-Hermitian. -/
theorem rankOneTracePairing_isSkewHermitian_of_skewAdjoint {F B : Type*} [CommRing F] [Ring B]
    [Algebra F B] [StarRing B] (hstar : ∀ (r : F) (x : B), star (r • x) = r • star x)
    (htr : ∀ z : B, leftRegularTrace F B (star z) = leftRegularTrace F B z)
    {a : B} (ha : star a = -a) :
    (rankOneTracePairing F B hstar a).IsSkewHermitian := by
  intro v w
  simp only [rankOneTracePairing_apply]
  rw [← htr (w * a * star v)]
  have hst : star (w * a * star v) = -(v * a * star w) := by
    rw [star_mul, star_mul, star_star, ha]
    simp [mul_assoc]
  rw [hst, map_neg, neg_neg]

/-- Over a division ring `B`, every `B`-submodule of a `B`-module `V` of `B`-dimension `1`
is either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_finrank_one {B V : Type*} [DivisionRing B] [AddCommGroup V]
    [Module B V] (hfin : Module.finrank B V = 1) (W : Submodule B V) :
    W = ⊥ ∨ W = ⊤ :=
  (is_simple_module_of_finrank_eq_one (K := B) (A := B) hfin).eq_bot_or_eq_top W

/-- **Kottwitz–Harris–Taylor boundary cusp vanishing**: when `B` is a division ring and `V` has
`B`-dimension `1`, the carrier `ProperIsotropicBSubspace ψ` of proper nonzero isotropic
`B`-subspaces is empty for every `B`-sesquilinear pairing `ψ`. -/
theorem isEmpty_properIsotropicBSubspace_of_finrank_one {F B V : Type*} [CommRing F]
    [DivisionRing B] [Algebra F B] [StarRing B] [AddCommGroup V] [Module F V] [Module B V]
    [IsScalarTower F B V] (hfin : Module.finrank B V = 1) (ψ : BSesquilinearForm F B V) :
    IsEmpty (ProperIsotropicBSubspace ψ) := by
  refine ⟨fun P ↦ ?_⟩
  rcases eq_bot_or_eq_top_of_finrank_one hfin P.submodule with hbot | htop
  · exact P.ne_bot hbot
  · exact P.ne_top htop

/-- On the regular rank-`1` module `V = B` over a division ring `B`, `ProperIsotropicBSubspace ψ`
is empty for every `B`-sesquilinear pairing `ψ`. -/
theorem isEmpty_properIsotropicBSubspace_self {F B : Type*} [CommRing F] [DivisionRing B]
    [Algebra F B] [StarRing B] (ψ : BSesquilinearForm F B B) :
    IsEmpty (ProperIsotropicBSubspace ψ) :=
  isEmpty_properIsotropicBSubspace_of_finrank_one (Module.finrank_self B) ψ

/-- When `B` is a division ring, `dim_B V = 1`, and `ψ ≠ 0`, the only totally isotropic
`B`-submodule of `V` is `⊥`. -/
theorem isotropic_eq_bot_of_divisionRing_finrank_one {F B V : Type*} [CommRing F] [DivisionRing B]
    [Algebra F B] [StarRing B] [AddCommGroup V] [Module F V] [Module B V] [IsScalarTower F B V]
    (hfin : Module.finrank B V = 1) {ψ : BSesquilinearForm F B V} (hψ : ψ ≠ 0)
    (W : Submodule B V) : IsIsotropicSubmodule ψ W ↔ W = ⊥ := by
  refine ⟨fun hiso ↦ ?_, fun hbot ↦ ?_⟩
  · rcases eq_bot_or_eq_top_of_finrank_one hfin W with hbot | htop
    · exact hbot
    · exfalso
      obtain ⟨v, w, hvw⟩ := BSesquilinearForm.ne_zero_iff.mp hψ
      have hv : v ∈ W := by rw [htop]; trivial
      have hw : w ∈ W := by rw [htop]; trivial
      exact hvw (hiso v hv w hw)
  · rw [hbot]
    exact isIsotropicSubmodule_bot ψ

/-- Left-regular `R`-trace formula `Tr(z) = 2 * z.re` on `QuadraticAlgebra R a 0`. -/
theorem leftRegularTrace_quadraticAlgebra_zero {R : Type*} [CommRing R] (a : R)
    (z : QuadraticAlgebra R a 0) :
    leftRegularTrace R (QuadraticAlgebra R a 0) z = 2 * z.re := by
  rw [leftRegularTrace_apply, LinearMap.trace_eq_matrix_trace R (QuadraticAlgebra.basis a 0),
    Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.diag, LinearMap.toMatrix_apply, QuadraticAlgebra.basis_apply_zero,
    QuadraticAlgebra.basis_apply_one]
  ring

/-- The imaginary quadratic CM field `ℚ[i]` realized as `QuadraticAlgebra ℚ (-1) 0`. -/
abbrev GaussRat : Type := QuadraticAlgebra ℚ (-1) 0

/-- `-1` is not a square in `ℚ`. -/
theorem not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  have hsq : 0 ≤ r * r := mul_self_nonneg r
  linarith

/-- Scoped `Fact` certifying `¬ IsSquare (-1 : ℚ)` so `GaussRat` inherits its `Field` structure. -/
scoped instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨not_isSquare_neg_one_rat⟩

/-- Explicit trace formula `Tr_{ℚ[i]/ℚ}(z) = 2 * z.re` on `GaussRat`. -/
theorem leftRegularTrace_gaussRat (z : GaussRat) :
    leftRegularTrace ℚ GaussRat z = 2 * z.re :=
  leftRegularTrace_quadraticAlgebra_zero (-1 : ℚ) z

/-- `ℚ`-linearity of complex conjugation `star` on `GaussRat`. -/
theorem star_smul_gaussRat (r : ℚ) (z : GaussRat) : star (r • z) = r • star z := by
  ext <;> simp

/-- Standard Kottwitz skew-Hermitian PEL pairing `ψ_i(z, w) = Tr_{ℚ[i]/ℚ}(z * i * w^*)` on
`GaussRat`. -/
@[expose] def gaussSkewPairing : BSesquilinearForm ℚ GaussRat GaussRat :=
  rankOneTracePairing ℚ GaussRat star_smul_gaussRat QuadraticAlgebra.omega

/-- `gaussSkewPairing` is skew-Hermitian. -/
theorem gaussSkewPairing_isSkewHermitian : gaussSkewPairing.IsSkewHermitian := by
  refine rankOneTracePairing_isSkewHermitian_of_skewAdjoint star_smul_gaussRat (fun z ↦ ?_) ?_
  · rw [leftRegularTrace_gaussRat, leftRegularTrace_gaussRat]
    simp
  · ext <;> simp

/-- `gaussSkewPairing` is nonzero. -/
theorem gaussSkewPairing_ne_zero : gaussSkewPairing ≠ 0 := by
  rw [BSesquilinearForm.ne_zero_iff]
  refine ⟨1, QuadraticAlgebra.omega, ?_⟩
  change leftRegularTrace ℚ GaussRat (1 * QuadraticAlgebra.omega * star QuadraticAlgebra.omega) ≠ 0
  rw [leftRegularTrace_gaussRat]
  simp [QuadraticAlgebra.re_mul]

end InvolutiveDivisionAlgebraSection

/-! ### 2. Unitary Signatures, Kottwitz Characteristic Polynomials, and Reflex Stabilizers -/

section KottwitzDeterminantSection

/-- A permutation `conjEmb` on `Emb` is a fixed-point-free conjugation involution if
`conjEmb (conjEmb τ) = τ` and `conjEmb τ ≠ τ` for every `τ : Emb`. -/
@[expose] def IsConjInvolution {Emb : Type*} (conjEmb : Equiv.Perm Emb) : Prop :=
  (∀ τ : Emb, conjEmb (conjEmb τ) = τ) ∧ (∀ τ : Emb, conjEmb τ ≠ τ)

/-- Defining equivalence for `IsConjInvolution`. -/
theorem isConjInvolution_iff {Emb : Type*} (conjEmb : Equiv.Perm Emb) :
    IsConjInvolution conjEmb ↔
      (∀ τ : Emb, conjEmb (conjEmb τ) = τ) ∧ (∀ τ : Emb, conjEmb τ ≠ τ) :=
  Iff.rfl

/-- Applying a conjugation involution twice returns the original embedding. -/
theorem IsConjInvolution.apply_apply {Emb : Type*} {conjEmb : Equiv.Perm Emb}
    (hconj : IsConjInvolution conjEmb) (τ : Emb) :
    conjEmb (conjEmb τ) = τ :=
  hconj.1 τ

/-- A conjugation involution has no fixed points. -/
theorem IsConjInvolution.ne_self {Emb : Type*} {conjEmb : Equiv.Perm Emb}
    (hconj : IsConjInvolution conjEmb) (τ : Emb) :
    conjEmb τ ≠ τ :=
  hconj.2 τ

/-- A finite subset `Φ` of `Emb` is a CM half-system for `conjEmb` if every `τ : Emb` belongs to
`Φ` if and only if `conjEmb τ ∉ Φ`. -/
@[expose] def IsCMHalfSystem {Emb : Type*} (conjEmb : Equiv.Perm Emb) (Φ : Finset Emb) : Prop :=
  ∀ τ : Emb, τ ∈ Φ ↔ conjEmb τ ∉ Φ

/-- Defining equivalence for `IsCMHalfSystem`. -/
theorem isCMHalfSystem_iff {Emb : Type*} (conjEmb : Equiv.Perm Emb) (Φ : Finset Emb) :
    IsCMHalfSystem conjEmb Φ ↔ ∀ τ : Emb, τ ∈ Φ ↔ conjEmb τ ∉ Φ :=
  Iff.rfl

/-- A unitary PEL signature of rank `n` on `(Emb, conjEmb)` assigns a holomorphic multiplicity
`pMult τ : ℕ` to each `τ : Emb` satisfying `pMult τ + pMult (conjEmb τ) = n`. -/
@[ext]
structure UnitarySignature (Emb : Type*) (conjEmb : Equiv.Perm Emb) (n : ℕ) where
  /-- Holomorphic Lie-algebra multiplicity `p_τ` at the embedding `τ`. -/
  pMult : Emb → ℕ
  /-- Conjugate-pair rank identity `p_τ + p_{conj(τ)} = n`. -/
  add_conj_eq : ∀ τ : Emb, pMult τ + pMult (conjEmb τ) = n

/-- The Kottwitz–Harris–Taylor simple unitary signature of rank `n ≥ 1` at a distinguished
embedding `τ₀ : Emb` relative to a CM half-system `Φ` (Harris–Taylor 2001, §I.1). -/
@[expose] def simpleKhtSignature {Emb : Type*} [DecidableEq Emb]
    {conjEmb : Equiv.Perm Emb} (hconj : IsConjInvolution conjEmb)
    {Φ : Finset Emb} (hΦ : IsCMHalfSystem conjEmb Φ) (τ₀ : Emb) {n : ℕ} (hn : 1 ≤ n) :
    UnitarySignature Emb conjEmb n where
  pMult τ :=
    if τ = τ₀ then 1
    else if τ = conjEmb τ₀ then n - 1
    else if τ ∈ Φ then 0
    else n
  add_conj_eq τ := by
    have hne₀ : conjEmb τ₀ ≠ τ₀ := hconj.ne_self τ₀
    by_cases h1 : τ = τ₀
    · subst h1
      simp only [↓reduceIte, hne₀]
      omega
    · by_cases h2 : τ = conjEmb τ₀
      · subst h2
        rw [hconj.apply_apply]
        simp only [hne₀, ↓reduceIte]
        omega
      · have hconj_ne_conj₀ : conjEmb τ ≠ conjEmb τ₀ := fun hc ↦ h1 (conjEmb.injective hc)
        have hconj_ne_₀ : conjEmb τ ≠ τ₀ := fun hc ↦ h2 (by rw [← hc, hconj.apply_apply])
        simp only [h1, h2, hconj_ne_₀, hconj_ne_conj₀, ↓reduceIte]
        by_cases hmem : τ ∈ Φ
        · simp [hmem, (hΦ τ).mp hmem]
        · have hmem' : conjEmb τ ∈ Φ := by
            by_contra hnot
            exact hmem ((hΦ τ).mpr hnot)
          simp [hmem, hmem']

/-- At the distinguished embedding `τ₀`, `simpleKhtSignature` has multiplicity `1`. -/
@[simp] theorem simpleKhtSignature_pMult_distinguished {Emb : Type*} [DecidableEq Emb]
    {conjEmb : Equiv.Perm Emb} (hconj : IsConjInvolution conjEmb)
    {Φ : Finset Emb} (hΦ : IsCMHalfSystem conjEmb Φ) (τ₀ : Emb) {n : ℕ} (hn : 1 ≤ n) :
    (simpleKhtSignature hconj hΦ τ₀ hn).pMult τ₀ = 1 := by
  simp [simpleKhtSignature]

/-- At `conjEmb τ₀`, `simpleKhtSignature` has multiplicity `n - 1`. -/
@[simp] theorem simpleKhtSignature_pMult_conj_distinguished {Emb : Type*} [DecidableEq Emb]
    {conjEmb : Equiv.Perm Emb} (hconj : IsConjInvolution conjEmb)
    {Φ : Finset Emb} (hΦ : IsCMHalfSystem conjEmb Φ) (τ₀ : Emb) {n : ℕ} (hn : 1 ≤ n) :
    (simpleKhtSignature hconj hΦ τ₀ hn).pMult (conjEmb τ₀) = n - 1 := by
  simp [simpleKhtSignature, hconj.ne_self τ₀]

/-- Away from `{τ₀, conjEmb τ₀}`, `simpleKhtSignature` assigns `(0, n)` to each conjugate pair
`(τ, conjEmb τ)` with `τ ∈ Φ`. -/
theorem simpleKhtSignature_pMult_of_mem_cmType {Emb : Type*} [DecidableEq Emb]
    {conjEmb : Equiv.Perm Emb} (hconj : IsConjInvolution conjEmb)
    {Φ : Finset Emb} (hΦ : IsCMHalfSystem conjEmb Φ) (τ₀ : Emb) {n : ℕ} (hn : 1 ≤ n)
    {τ : Emb} (h1 : τ ≠ τ₀) (h2 : τ ≠ conjEmb τ₀) (hmem : τ ∈ Φ) :
    (simpleKhtSignature hconj hΦ τ₀ hn).pMult τ = 0 ∧
      (simpleKhtSignature hconj hΦ τ₀ hn).pMult (conjEmb τ) = n := by
  have hconj_ne_₀ : conjEmb τ ≠ τ₀ := fun hc ↦ h2 (by rw [← hc, hconj.apply_apply])
  have hconj_ne_conj₀ : conjEmb τ ≠ conjEmb τ₀ := fun hc ↦ h1 (conjEmb.injective hc)
  exact ⟨by simp [simpleKhtSignature, h1, h2, hmem],
    by simp [simpleKhtSignature, hconj_ne_₀, hconj_ne_conj₀, (hΦ τ).mp hmem]⟩

/-- The Kottwitz characteristic polynomial `∏ τ : Emb, (X - C (φ τ a)) ^ S.pMult τ` in `L[X]`
governing the `E`-action on `Lie(A)` (Kottwitz 1992, §5). -/
@[expose] def kottwitzCharPoly {Emb E L : Type*} [Fintype Emb] [CommRing E] [CommRing L]
    {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) (a : E) : Polynomial L :=
  ∏ τ : Emb, (X - C (φ τ a)) ^ S.pMult τ

/-- Unfolding formula for `kottwitzCharPoly`. -/
theorem kottwitzCharPoly_def {Emb E L : Type*} [Fintype Emb] [CommRing E] [CommRing L]
    {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) (a : E) :
    kottwitzCharPoly S φ a = ∏ τ : Emb, (X - C (φ τ a)) ^ S.pMult τ :=
  rfl

/-- Mapping coefficients of `kottwitzCharPoly` along any ring homomorphism `f : L →+* L'`
composes the embedding family `φ` with `f`. -/
theorem map_kottwitzCharPoly {Emb E L L' : Type*} [Fintype Emb] [CommRing E]
    [CommRing L] [CommRing L'] {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) (f : L →+* L') (a : E) :
    (kottwitzCharPoly S φ a).map f =
      kottwitzCharPoly S (fun τ ↦ f.comp (φ τ)) a := by
  simp [kottwitzCharPoly_def, Polynomial.map_prod]

/-- The reflex stabilizer subgroup `{g : G | ∀ τ : Emb, S.pMult (g⁻¹ • τ) = S.pMult τ}` of a
unitary signature `S` under a left group action of `G` on `Emb` (Kottwitz 1992, §5). -/
@[expose] def reflexStabilizer (G : Type*) [Group G] {Emb : Type*} [MulAction G Emb]
    {conjEmb : Equiv.Perm Emb} {n : ℕ} (S : UnitarySignature Emb conjEmb n) : Subgroup G where
  carrier := {g : G | ∀ τ : Emb, S.pMult (g⁻¹ • τ) = S.pMult τ}
  one_mem' _ := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ τ := by rw [_root_.mul_inv_rev, mul_smul, hg₂, hg₁]
  inv_mem' {g} hg τ := by simpa [smul_inv_smul] using (hg (g • τ)).symm

/-- Membership in `reflexStabilizer G S` unfolds to `∀ τ, S.pMult (g⁻¹ • τ) = S.pMult τ`. -/
theorem mem_reflexStabilizer_iff {G Emb : Type*} [Group G] [MulAction G Emb]
    {conjEmb : Equiv.Perm Emb} {n : ℕ} {S : UnitarySignature Emb conjEmb n} {g : G} :
    g ∈ reflexStabilizer G S ↔ ∀ τ : Emb, S.pMult (g⁻¹ • τ) = S.pMult τ :=
  Iff.rfl

/-- Forward-orbit characterization of `reflexStabilizer G S`. -/
theorem mem_reflexStabilizer_iff_smul {G Emb : Type*} [Group G] [MulAction G Emb]
    {conjEmb : Equiv.Perm Emb} {n : ℕ} {S : UnitarySignature Emb conjEmb n} {g : G} :
    g ∈ reflexStabilizer G S ↔ ∀ τ : Emb, S.pMult (g • τ) = S.pMult τ := by
  rw [mem_reflexStabilizer_iff]
  exact ⟨fun hg τ ↦ by simpa [inv_smul_smul] using (hg (g • τ)).symm,
    fun hg τ ↦ by simpa [smul_inv_smul] using (hg (g⁻¹ • τ)).symm⟩

/-- Complex-conjugation permutation `Bool.not` on the two-element embedding set `Bool`. -/
@[expose] def quadConj : Equiv.Perm Bool := Equiv.boolNot

/-- Evaluating `quadConj` negates the Boolean embedding index. -/
@[simp] theorem quadConj_apply (b : Bool) : quadConj b = !b := rfl

/-- `quadConj` is a fixed-point-free conjugation involution on `Bool`. -/
theorem isConjInvolution_quadConj : IsConjInvolution quadConj := by
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · cases b <;> rfl
  · cases b <;> decide

/-- Canonical CM half-system `{true}` on `(Bool, quadConj)`. -/
@[expose] def quadCMHalfSystem : Finset Bool := {true}

/-- `{true}` is a valid CM half-system for `quadConj`. -/
theorem isCMHalfSystem_quadCMHalfSystem : IsCMHalfSystem quadConj quadCMHalfSystem := by
  intro b
  cases b <;> decide

/-- Simple signature `(1, n - 1)` of rank `n ≥ 1` on `(Bool, quadConj)` distinguished at `true`. -/
@[expose] def quadSimpleSignature (n : ℕ) (hn : 1 ≤ n) : UnitarySignature Bool quadConj n :=
  simpleKhtSignature isConjInvolution_quadConj isCMHalfSystem_quadCMHalfSystem true hn

/-- At `true`, `quadSimpleSignature n hn` has multiplicity `1`. -/
@[simp] theorem quadSimpleSignature_pMult_true (n : ℕ) (hn : 1 ≤ n) :
    (quadSimpleSignature n hn).pMult true = 1 :=
  simpleKhtSignature_pMult_distinguished
    isConjInvolution_quadConj isCMHalfSystem_quadCMHalfSystem true hn

/-- At `false`, `quadSimpleSignature n hn` has multiplicity `n - 1`. -/
@[simp] theorem quadSimpleSignature_pMult_false (n : ℕ) (hn : 1 ≤ n) :
    (quadSimpleSignature n hn).pMult false = n - 1 :=
  simpleKhtSignature_pMult_conj_distinguished
    isConjInvolution_quadConj isCMHalfSystem_quadCMHalfSystem true hn

private lemma perm_bool_eq_one_or_quadConj (g : Equiv.Perm Bool) :
    g = 1 ∨ g = quadConj := by
  by_cases hg : g true = true
  · left
    ext b
    cases b
    · have hne : g false ≠ g true := g.injective.ne (by decide)
      rw [hg] at hne
      cases hgf : g false
      · rfl
      · exact False.elim (hne hgf)
    · exact hg
  · right
    have hg_false : g true = false := by
      cases hgt : g true
      · rfl
      · exact False.elim (hg hgt)
    ext b
    cases b
    · have hne : g false ≠ g true := g.injective.ne (by decide)
      rw [hg_false] at hne
      cases hgf : g false
      · exact False.elim (hne hgf)
      · rfl
    · exact hg_false

/-- When `n ≥ 1` and `n ≠ 2`, complex conjugation `quadConj` does not stabilize
`quadSimpleSignature n hn`. -/
theorem quadConj_notMem_reflexStabilizer_of_ne_two {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 2) :
    quadConj ∉ reflexStabilizer (Equiv.Perm Bool) (quadSimpleSignature n hn) := by
  rw [mem_reflexStabilizer_iff_smul]
  intro hstab
  have htrue := hstab true
  change (quadSimpleSignature n hn).pMult false = (quadSimpleSignature n hn).pMult true at htrue
  rw [quadSimpleSignature_pMult_false, quadSimpleSignature_pMult_true] at htrue
  omega

/-- **Kottwitz–Harris–Taylor reflex dichotomy (`n ≠ 2` branch)**: for `1 ≤ n` with `n ≠ 2`, the
reflex stabilizer of signature `(1, n - 1)` in `Perm Bool` is trivial (`= ⊥`). -/
theorem reflexStabilizer_quadSimpleSignature_eq_bot {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 2) :
    reflexStabilizer (Equiv.Perm Bool) (quadSimpleSignature n hn) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases perm_bool_eq_one_or_quadConj g with rfl | rfl
  · exact Subgroup.one_mem ⊥
  · exact False.elim (quadConj_notMem_reflexStabilizer_of_ne_two hn hne hg)

/-- Module-level Kottwitz characteristic-polynomial condition on a finite free `R`-module `M`
equipped with an `E`-action `ι : E →+* Module.End R M` (Kottwitz 1992, §5). -/
@[expose] def HasKottwitzCharPoly {Emb E L R M : Type*} [Fintype Emb] [CommRing E] [CommRing L]
    [CommRing R] [Algebra L R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) (ι : E →+* Module.End R M) : Prop :=
  ∀ a : E, LinearMap.charpoly (ι a) = (kottwitzCharPoly S φ a).map (algebraMap L R)

/-- Unfolding equivalence for `HasKottwitzCharPoly`. -/
theorem hasKottwitzCharPoly_iff {Emb E L R M : Type*} [Fintype Emb] [CommRing E] [CommRing L]
    [CommRing R] [Algebra L R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) (ι : E →+* Module.End R M) :
    HasKottwitzCharPoly S φ ι ↔
      ∀ a : E, LinearMap.charpoly (ι a) = (kottwitzCharPoly S φ a).map (algebraMap L R) :=
  Iff.rfl

/-- Disjoint-union basis index `Σ τ : Emb, Fin (S.pMult τ)` of the canonical model Lie module
attached to a unitary signature `S`. -/
abbrev ModelIndex {Emb : Type*} {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) : Type _ :=
  Σ τ : Emb, Fin (S.pMult τ)

/-- Canonical finite free `R`-module `ModelIndex S → R` realizing the Kottwitz determinant
condition of signature `S`. -/
abbrev ModelLieModule (R : Type*) {Emb : Type*} {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) : Type _ :=
  ModelIndex S → R

/-- Diagonal `E`-action on `ModelLieModule R S` scaling the `(τ, j)`-th coordinate by
`algebraMap L R (φ τ a)`. -/
@[expose] def modelAction (R : Type*) [CommRing R] {Emb E L : Type*} [CommRing E] [CommRing L]
    [Algebra L R] {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) :
    E →+* Module.End R (ModelLieModule R S) where
  toFun a :=
    { toFun := fun v idx ↦ algebraMap L R (φ idx.1 a) * v idx
      map_add' := fun _ _ ↦ by
        ext idx
        exact mul_add _ _ _
      map_smul' := fun _ _ ↦ by
        ext idx
        simp [mul_left_comm] }
  map_one' := by ext v idx; simp
  map_mul' _ _ := by ext v idx; simp [mul_assoc]
  map_zero' := by ext v idx; simp
  map_add' _ _ := by ext v idx; simp [add_mul]

/-- Coordinatewise action formula for `modelAction`. -/
@[simp] theorem modelAction_apply (R : Type*) [CommRing R] {Emb E L : Type*} [CommRing E]
    [CommRing L] [Algebra L R] {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L))
    (a : E) (v : ModelLieModule R S) (idx : ModelIndex S) :
    modelAction R S φ a v idx = algebraMap L R (φ idx.1 a) * v idx :=
  rfl

/-- Relative to `Pi.basisFun R (ModelIndex S)`, the matrix of `modelAction R S φ a` is diagonal
with entry `algebraMap L R (φ idx.1 a)` at `idx`. -/
theorem toMatrix_modelAction (R : Type*) [CommRing R] {Emb E L : Type*} [Fintype Emb]
    [DecidableEq Emb] [CommRing E] [CommRing L] [Algebra L R] {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) (a : E) :
    LinearMap.toMatrix (Pi.basisFun R (ModelIndex S)) (Pi.basisFun R (ModelIndex S))
        (modelAction R S φ a) =
      Matrix.diagonal (fun idx : ModelIndex S ↦ algebraMap L R (φ idx.1 a)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, modelAction_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- **Universal free-module realization**: for every unitary signature `S`, embedding family `φ`,
and commutative `L`-algebra `R`, `ModelLieModule R S` satisfies
`HasKottwitzCharPoly S φ (modelAction R S φ)`. -/
theorem hasKottwitzCharPoly_modelAction (R : Type*) [CommRing R] {Emb E L : Type*} [Fintype Emb]
    [CommRing E] [CommRing L] [Algebra L R] {conjEmb : Equiv.Perm Emb} {n : ℕ}
    (S : UnitarySignature Emb conjEmb n) (φ : Emb → (E →+* L)) :
    HasKottwitzCharPoly S φ (modelAction R S φ) := by
  classical
  intro a
  rw [← LinearMap.charpoly_toMatrix (modelAction R S φ a) (Pi.basisFun R (ModelIndex S)),
    toMatrix_modelAction, Matrix.charpoly_diagonal, map_kottwitzCharPoly, kottwitzCharPoly_def,
    Fintype.prod_sigma]
  exact Finset.prod_congr rfl (fun _ _ ↦ by simp [Finset.prod_const, Finset.card_univ])

/-- Alias for the Gaussian rational CM field `ℚ(i) = QuadraticAlgebra ℚ (-1) 0`. -/
abbrev GaussianRat : Type := GaussRat

/-- The two ring embeddings `Bool → (GaussianRat →+* GaussianRat)`: identity at `true` and
Gaussian conjugation `starAlgEquiv` at `false`. -/
@[expose] def gaussianEmb : Bool → (GaussianRat →+* GaussianRat)
  | true => RingHom.id GaussianRat
  | false => (QuadraticAlgebra.starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat).toRingHom

/-- At `true`, `gaussianEmb` is the identity on `GaussianRat`. -/
@[simp] theorem gaussianEmb_true (z : GaussianRat) : gaussianEmb true z = z := rfl

/-- At `false`, `gaussianEmb` acts by Gaussian conjugation `star`. -/
@[simp] theorem gaussianEmb_false (z : GaussianRat) : gaussianEmb false z = star z := rfl

end KottwitzDeterminantSection

/-! ### 3. Principal Congruence Subgroups and Minkowski–Serre Torsion-Freeness -/

section NeatLevelTorsionSection

/-- Level-`N` reduction homomorphism `GL_d(ℤ) →* GL_d(ℤ/Nℤ)` induced entrywise by `ℤ →+* ZMod N`. -/
@[expose] def modLevelHom (d N : ℕ) :
    Matrix.GeneralLinearGroup (Fin d) ℤ →* Matrix.GeneralLinearGroup (Fin d) (ZMod N) :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N))

/-- The principal congruence subgroup `K_d(N) = ker(GL_d(ℤ) → GL_d(ℤ/Nℤ))`. -/
@[expose] def principalCongruenceSubgroup (d N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin d) ℤ) :=
  (modLevelHom d N).ker

/-- Entrywise evaluation of `modLevelHom d N` casts each integer entry to `ZMod N`. -/
@[simp] theorem modLevelHom_apply_val (d N : ℕ) (g : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (i j : Fin d) : (modLevelHom d N g).val i j = (g.val i j : ZMod N) := rfl

/-- Membership in `principalCongruenceSubgroup d N` is equivalent to trivial mod-`N` reduction. -/
@[simp] theorem mem_principalCongruenceSubgroup_iff_modLevelHom {d N : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin d) ℤ} :
    g ∈ principalCongruenceSubgroup d N ↔ modLevelHom d N g = 1 := Iff.rfl

private lemma cast_one_matrix_apply (d N : ℕ) (i j : Fin d) :
    (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ZMod N) =
      (1 : Matrix (Fin d) (Fin d) (ZMod N)) i j := by
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]

/-- Entrywise characterization of `principalCongruenceSubgroup d N`: `g ∈ K_d(N)` iff `N` divides
every entry of `g - I_d`. -/
theorem mem_principalCongruenceSubgroup_iff_entry_dvd {d N : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin d) ℤ} :
    g ∈ principalCongruenceSubgroup d N ↔
      ∀ i j : Fin d, (N : ℤ) ∣ (g.val i j - (1 : Matrix (Fin d) (Fin d) ℤ) i j) := by
  rw [mem_principalCongruenceSubgroup_iff_modLevelHom, Matrix.GeneralLinearGroup.ext_iff]
  constructor
  · intro h i j
    have hij : (modLevelHom d N g).val i j = (1 : Matrix (Fin d) (Fin d) (ZMod N)) i j := h i j
    rw [modLevelHom_apply_val, ← cast_one_matrix_apply d N i j] at hij
    have hzero : (((g.val i j - (1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ZMod N)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      exact hij
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero
  · intro h i j
    change (modLevelHom d N g).val i j = (1 : Matrix (Fin d) (Fin d) (ZMod N)) i j
    rw [modLevelHom_apply_val, ← cast_one_matrix_apply d N i j]
    have hzero : (((g.val i j - (1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ZMod N)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h i j)
    rw [Int.cast_sub, sub_eq_zero] at hzero
    exact hzero

/-- Divisibility `M ∣ N` reverses inclusion of principal congruence subgroups: `K_d(N) ≤ K_d(M)`. -/
theorem principalCongruenceSubgroup_antitone_dvd {d M N : ℕ} (h : M ∣ N) :
    principalCongruenceSubgroup d N ≤ principalCongruenceSubgroup d M := by
  intro g hg
  rw [mem_principalCongruenceSubgroup_iff_entry_dvd] at hg ⊢
  intro i j
  exact dvd_trans (Int.ofNat_dvd.mpr h) (hg i j)

/-- Every integer `N ≥ 3` is divisible either by `4` or by an odd prime `q ≥ 3`. -/
theorem exists_odd_prime_dvd_or_four_dvd {N : ℕ} (hN : 3 ≤ N) :
    4 ∣ N ∨ ∃ q : ℕ, Nat.Prime q ∧ 3 ≤ q ∧ q ∣ N := by
  by_cases h4 : 4 ∣ N
  · exact Or.inl h4
  · right
    by_cases h2 : 2 ∣ N
    · rcases h2 with ⟨m, rfl⟩
      have hq_prime : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
      have hq_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
      have hq_ne_two : m.minFac ≠ 2 := by
        intro hq2
        rw [hq2] at hq_dvd_m
        rcases hq_dvd_m with ⟨r, rfl⟩
        exact h4 ⟨r, by ring⟩
      have hq_two : 2 ≤ m.minFac := hq_prime.two_le
      exact ⟨m.minFac, hq_prime, by omega, dvd_trans hq_dvd_m (dvd_mul_left m 2)⟩
    · have hq_prime : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
      have hq_dvd : N.minFac ∣ N := Nat.minFac_dvd N
      have hq_ne_two : N.minFac ≠ 2 := fun hq2 ↦ h2 (hq2 ▸ hq_dvd)
      have hq_two : 2 ≤ N.minFac := hq_prime.two_le
      exact ⟨N.minFac, hq_prime, by omega, hq_dvd⟩

private lemma zsmul_matrix_pow {d : ℕ} (c : ℤ) (A : Matrix (Fin d) (Fin d) ℤ) (m : ℕ) :
    (c • A) ^ m = (c ^ m) • (A ^ m) := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_smul_comm]

private lemma sum_range_peel_two {α : Type*} [AddCommMonoid α] (f : ℕ → α) {p : ℕ} (hp : 2 ≤ p) :
    ∑ m ∈ Finset.range (p + 1), f m = f 0 + f 1 + ∑ m ∈ Finset.Ico 2 (p + 1), f m := by
  rw [← Finset.sum_range_add_sum_Ico f (by omega : 2 ≤ p + 1)]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private lemma binomial_linear_term_eq_neg_tail {d p : ℕ} (hp : 2 ≤ p) (c : ℤ)
    (A : Matrix (Fin d) (Fin d) ℤ) (hpow : (1 + c • A) ^ p = 1) (i j : Fin d) :
    -(p : ℤ) * c * A i j =
      ∑ m ∈ Finset.Ico 2 (p + 1), (p.choose m : ℤ) * c ^ m * (A ^ m) i j := by
  have hexp : (c • A + 1) ^ p = 1 := by rw [add_comm]; exact hpow
  rw [(Commute.one_right (c • A)).add_pow p] at hexp
  have hsum : ∑ m ∈ Finset.range (p + 1), ((p.choose m : ℤ) * c ^ m) • (A ^ m) = 1 := by
    rw [← hexp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    symm
    rw [one_pow, mul_one, ← nsmul_one (p.choose m), mul_smul_comm, mul_one, zsmul_matrix_pow,
      ← natCast_zsmul, smul_smul]
  rw [sum_range_peel_two _ hp] at hsum
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_smul,
    Nat.choose_one_right, pow_one] at hsum
  have hij := congr_arg (fun M : Matrix (Fin d) (Fin d) ℤ ↦ M i j) hsum
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hij
  linarith

/-- Coprime-prime binomial valuation step (`p ≠ q`): if `q^k ∣ (M - 1)_{ij}` with `k ≥ 1` and
`M^p = 1`, then `q^{k+1} ∣ (M - 1)_{ij}`. -/
theorem matrix_pow_prime_entry_dvd_coprime {d p q k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hk : 1 ≤ k) {M : Matrix (Fin d) (Fin d) ℤ} (hpow : M ^ p = 1)
    (hdvd : ∀ i j : Fin d, (q : ℤ) ^ k ∣ (M - 1) i j) :
    ∀ i j : Fin d, (q : ℤ) ^ (k + 1) ∣ (M - 1) i j := by
  let A : Matrix (Fin d) (Fin d) ℤ := fun r s ↦ (M - 1) r s / (q : ℤ) ^ k
  have hM : M = 1 + ((q : ℤ) ^ k) • A := by
    ext r s
    change M r s = (1 : Matrix (Fin d) (Fin d) ℤ) r s + (q : ℤ) ^ k * ((M - 1) r s / (q : ℤ) ^ k)
    have hrs := Int.mul_ediv_cancel' (hdvd r s)
    have hsub : (M - 1) r s = M r s - (1 : Matrix (Fin d) (Fin d) ℤ) r s := rfl
    linarith
  have hpow' : (1 + ((q : ℤ) ^ k) • A) ^ p = 1 := hM ▸ hpow
  intro i j
  have hlin := binomial_linear_term_eq_neg_tail hp.two_le ((q : ℤ) ^ k) A hpow' i j
  have hsum_dvd : (q : ℤ) ^ (k + 1) ∣
      ∑ m ∈ Finset.Ico 2 (p + 1), (p.choose m : ℤ) * ((q : ℤ) ^ k) ^ m * (A ^ m) i j := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hkm : k + 1 ≤ k * m :=
      le_trans (by omega : k + 1 ≤ k * 2) (Nat.mul_le_mul_left k (Finset.mem_Ico.mp hm).1)
    rw [← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) hkm) _) _
  rw [← hlin] at hsum_dvd
  have hprod_dvd : (q : ℤ) ^ k * (q : ℤ) ∣ (q : ℤ) ^ k * ((p : ℤ) * A i j) := by
    rw [← pow_succ]
    exact dvd_trans hsum_dvd ⟨-1, by ring⟩
  have hqk_ne : (q : ℤ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hq_dvd_pA : (q : ℤ) ∣ (p : ℤ) * A i j := (mul_dvd_mul_iff_left hqk_ne).mp hprod_dvd
  have hnat_dvd : q ∣ p * (A i j).natAbs := by
    have h1 := Int.ofNat_dvd_left.mp hq_dvd_pA
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hq_not_dvd_p : ¬ (q ∣ p) := fun hqp ↦
    (hp.eq_one_or_self_of_dvd q hqp).elim hq.ne_one (fun h ↦ hpq h.symm)
  have hq_dvd_A : (q : ℤ) ∣ A i j :=
    Int.ofNat_dvd_left.mpr ((hq.dvd_mul.mp hnat_dvd).resolve_left hq_not_dvd_p)
  rcases hq_dvd_A with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have hij : M i j = (1 : Matrix (Fin d) (Fin d) ℤ) i j + (q : ℤ) ^ k * A i j :=
    congr_arg (fun X : Matrix (Fin d) (Fin d) ℤ ↦ X i j) hM
  change M i j - (1 : Matrix (Fin d) (Fin d) ℤ) i j = (q : ℤ) ^ (k + 1) * u
  rw [hij, hu, pow_succ]
  ring

/-- Same-prime binomial valuation step (`p = q`): assuming `(q ≥ 3 ∧ k ≥ 1)` or `(q = 2 ∧ k ≥ 2)`,
if `q^k ∣ (M - 1)_{ij}` and `M^q = 1`, then `q^{k+1} ∣ (M - 1)_{ij}`. -/
theorem matrix_pow_prime_entry_dvd_same_prime {d q k : ℕ} (hq : Nat.Prime q)
    (hk : (3 ≤ q ∧ 1 ≤ k) ∨ (q = 2 ∧ 2 ≤ k)) {M : Matrix (Fin d) (Fin d) ℤ}
    (hpow : M ^ q = 1) (hdvd : ∀ i j : Fin d, (q : ℤ) ^ k ∣ (M - 1) i j) :
    ∀ i j : Fin d, (q : ℤ) ^ (k + 1) ∣ (M - 1) i j := by
  let A : Matrix (Fin d) (Fin d) ℤ := fun r s ↦ (M - 1) r s / (q : ℤ) ^ k
  have hM : M = 1 + ((q : ℤ) ^ k) • A := by
    ext r s
    change M r s = (1 : Matrix (Fin d) (Fin d) ℤ) r s + (q : ℤ) ^ k * ((M - 1) r s / (q : ℤ) ^ k)
    have hrs := Int.mul_ediv_cancel' (hdvd r s)
    have hsub : (M - 1) r s = M r s - (1 : Matrix (Fin d) (Fin d) ℤ) r s := rfl
    linarith
  have hpow' : (1 + ((q : ℤ) ^ k) • A) ^ q = 1 := hM ▸ hpow
  intro i j
  have hlin := binomial_linear_term_eq_neg_tail hq.two_le ((q : ℤ) ^ k) A hpow' i j
  have hsum_dvd : (q : ℤ) ^ (k + 2) ∣
      ∑ m ∈ Finset.Ico 2 (q + 1), (q.choose m : ℤ) * ((q : ℤ) ^ k) ^ m * (A ^ m) i j := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hm_bounds := Finset.mem_Ico.mp hm
    have hm2 : 2 ≤ m := hm_bounds.1
    rw [← pow_mul]
    rcases hk with ⟨hq3, hk1⟩ | ⟨hq2, hk2⟩
    · by_cases hmq : m < q
      · have hchoose : (q : ℤ) ∣ (q.choose m : ℤ) :=
          Int.ofNat_dvd.mpr (hq.dvd_choose_self (by omega) hmq)
        have hkm : k + 1 ≤ k * m :=
          le_trans (by omega : k + 1 ≤ k * 2) (Nat.mul_le_mul_left k hm2)
        have hmul : (q : ℤ) * (q : ℤ) ^ (k + 1) ∣ (q.choose m : ℤ) * (q : ℤ) ^ (k * m) :=
          mul_dvd_mul hchoose (pow_dvd_pow (q : ℤ) hkm)
        have hpow_eq : (q : ℤ) * (q : ℤ) ^ (k + 1) = (q : ℤ) ^ (k + 2) := by ring
        rw [hpow_eq] at hmul
        exact dvd_mul_of_dvd_left hmul _
      · have hmeq : m = q := by omega
        rw [hmeq]
        have hkq : k + 2 ≤ k * q :=
          le_trans (by omega : k + 2 ≤ k * 3) (Nat.mul_le_mul_left k hq3)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) hkq) _) _
    · have hmeq : m = 2 := by omega
      rw [hmeq, hq2]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) (by omega)) _) _
  rw [← hlin] at hsum_dvd
  have hprod_dvd : (q : ℤ) ^ (k + 1) * (q : ℤ) ∣ (q : ℤ) ^ (k + 1) * A i j := by
    have hpow_eq : (q : ℤ) ^ (k + 1) * (q : ℤ) = (q : ℤ) ^ (k + 2) := by ring
    rw [hpow_eq]
    exact dvd_trans hsum_dvd ⟨-1, by ring⟩
  have hqk1_ne : (q : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (Nat.cast_ne_zero.mpr hq.ne_zero)
  rcases (mul_dvd_mul_iff_left hqk1_ne).mp hprod_dvd with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have hij : M i j = (1 : Matrix (Fin d) (Fin d) ℤ) i j + (q : ℤ) ^ k * A i j :=
    congr_arg (fun X : Matrix (Fin d) (Fin d) ℤ ↦ X i j) hM
  change M i j - (1 : Matrix (Fin d) (Fin d) ℤ) i j = (q : ℤ) ^ (k + 1) * u
  rw [hij, hu, pow_succ]
  ring

/-- Unified `q`-adic congruence step for any prime exponent `p` when `(q ≥ 3 ∧ k ≥ 1)` or
`(q = 2 ∧ k ≥ 2)`. -/
theorem matrix_pow_prime_entry_dvd_step {d p q k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hk : (3 ≤ q ∧ 1 ≤ k) ∨ (q = 2 ∧ 2 ≤ k)) {M : Matrix (Fin d) (Fin d) ℤ}
    (hpow : M ^ p = 1) (hdvd : ∀ i j : Fin d, (q : ℤ) ^ k ∣ (M - 1) i j) :
    ∀ i j : Fin d, (q : ℤ) ^ (k + 1) ∣ (M - 1) i j := by
  by_cases hpq : p = q
  · subst hpq
    exact matrix_pow_prime_entry_dvd_same_prime hq hk hpow hdvd
  · have hk1 : 1 ≤ k := hk.elim (fun h ↦ h.2) (fun h ↦ by omega)
    exact matrix_pow_prime_entry_dvd_coprime hp hq hpq hk1 hpow hdvd

private lemma int_eq_zero_of_forall_pow_dvd {q k : ℕ} (hq : 2 ≤ q) {z : ℤ}
    (hdvd : ∀ n : ℕ, (q : ℤ) ^ (k + n) ∣ z) : z = 0 := by
  by_contra hz
  have hn := hdvd z.natAbs
  rw [← Nat.cast_pow, Int.ofNat_dvd_left] at hn
  have hle : q ^ (k + z.natAbs) ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hn
  have hpow2 : 2 ^ (k + z.natAbs) ≤ q ^ (k + z.natAbs) := Nat.pow_le_pow_left hq _
  have hlt : k + z.natAbs < 2 ^ (k + z.natAbs) := Nat.lt_two_pow_self
  omega

/-- If `M ∈ M_d(ℤ)` satisfies `M^p = 1` (`p` prime) and `q^k ∣ (M - 1)_{ij}` with either
`(q ≥ 3 ∧ k ≥ 1)` or `(q = 2 ∧ k ≥ 2)`, then `M = 1`. -/
theorem matrix_eq_one_of_pow_prime_of_congruence {d p q k : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hk : (3 ≤ q ∧ 1 ≤ k) ∨ (q = 2 ∧ 2 ≤ k))
    {M : Matrix (Fin d) (Fin d) ℤ} (hpow : M ^ p = 1)
    (hdvd : ∀ i j : Fin d, (q : ℤ) ^ k ∣ (M - 1) i j) : M = 1 := by
  have hall : ∀ n : ℕ, ∀ i j : Fin d, (q : ℤ) ^ (k + n) ∣ (M - 1) i j := by
    intro n
    induction n with
    | zero => simpa using hdvd
    | succ n ih =>
      have hk_n : (3 ≤ q ∧ 1 ≤ k + n) ∨ (q = 2 ∧ 2 ≤ k + n) :=
        hk.imp (fun h ↦ ⟨h.1, by omega⟩) (fun h ↦ ⟨h.1, by omega⟩)
      simpa [Nat.add_assoc] using matrix_pow_prime_entry_dvd_step hp hq hk_n hpow ih
  ext i j
  have hsub : (M - 1) i j = 0 := int_eq_zero_of_forall_pow_dvd hq.two_le (fun n ↦ hall n i j)
  simp only [Matrix.sub_apply, sub_eq_zero] at hsub
  exact hsub

/-- A subgroup `Γ ≤ G` is *torsion-free* if `g ∈ Γ`, `0 < m`, and `g^m = 1` imply `g = 1`. -/
@[expose] def IsTorsionFreeSubgroup {G : Type*} [Group G] (Γ : Subgroup G) : Prop :=
  ∀ g ∈ Γ, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1

/-- Unfolding `IsTorsionFreeSubgroup`. -/
theorem isTorsionFreeSubgroup_iff {G : Type*} [Group G] {Γ : Subgroup G} :
    IsTorsionFreeSubgroup Γ ↔ ∀ g ∈ Γ, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1 := Iff.rfl

private lemma eq_one_of_forall_prime_pow_eq_one {G : Type*} [Group G] {Γ : Subgroup G}
    (hprime : ∀ g ∈ Γ, ∀ p : ℕ, Nat.Prime p → g ^ p = 1 → g = 1) :
    IsTorsionFreeSubgroup Γ := by
  intro g hg m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hpow
    by_cases hm1 : m = 1
    · subst hm1
      simpa using hpow
    · have hp : Nat.Prime m.minFac := Nat.minFac_prime hm1
      rcases Nat.minFac_dvd m with ⟨k, hmk⟩
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        simp only [mul_zero] at hmk
        omega
      have hk_lt : k < m := by
        have hp2 : 2 ≤ m.minFac := hp.two_le
        nlinarith
      have hgk_pow : (g ^ k) ^ m.minFac = 1 := by
        rw [← pow_mul, mul_comm, ← hmk]
        exact hpow
      exact ih k hk_lt hk_pos (hprime (g ^ k) (Γ.pow_mem hg k) m.minFac hp hgk_pow)

/-- Prime-exponent Minkowski–Serre theorem: if `N ≥ 3`, `p` is prime, `g ∈ K_d(N)`, and `g^p = 1`,
then `g = 1`. -/
theorem eq_one_of_mem_principalCongruenceSubgroup_of_pow_prime {d N p : ℕ} (hN : 3 ≤ N)
    (hp : Nat.Prime p) {g : Matrix.GeneralLinearGroup (Fin d) ℤ}
    (hg : g ∈ principalCongruenceSubgroup d N) (hpow : g ^ p = 1) : g = 1 := by
  have hmat_pow : g.val ^ p = 1 := by simpa using congr_arg Units.val hpow
  rcases exists_odd_prime_dvd_or_four_dvd hN with h4 | ⟨q, hq_prime, hq3, hqN⟩
  · have hg4 := (mem_principalCongruenceSubgroup_iff_entry_dvd.mp
      (principalCongruenceSubgroup_antitone_dvd h4 hg))
    exact Units.ext (matrix_eq_one_of_pow_prime_of_congruence hp Nat.prime_two
      (Or.inr ⟨rfl, le_rfl⟩) hmat_pow (fun i j ↦ by simpa [Matrix.sub_apply] using hg4 i j))
  · have hgq := (mem_principalCongruenceSubgroup_iff_entry_dvd.mp
      (principalCongruenceSubgroup_antitone_dvd hqN hg))
    exact Units.ext (matrix_eq_one_of_pow_prime_of_congruence hp hq_prime
      (Or.inl ⟨hq3, le_rfl⟩) hmat_pow (fun i j ↦ by simpa [Matrix.sub_apply] using hgq i j))

/-- Unconditional Minkowski–Serre congruence torsion-freeness theorem (elementwise form). -/
theorem eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one {d N : ℕ} (hN : 3 ≤ N)
    {g : Matrix.GeneralLinearGroup (Fin d) ℤ} (hg : g ∈ principalCongruenceSubgroup d N)
    {m : ℕ} (hm : 0 < m) (hpow : g ^ m = 1) : g = 1 :=
  eq_one_of_forall_prime_pow_eq_one
    (fun _ hx _ hp hxp ↦ eq_one_of_mem_principalCongruenceSubgroup_of_pow_prime hN hp hx hxp)
    g hg m hm hpow

/-- Unconditional Minkowski–Serre theorem: `principalCongruenceSubgroup d N` is torsion-free for
all `d : ℕ` and `N ≥ 3`. -/
theorem isTorsionFreeSubgroup_principalCongruenceSubgroup (d : ℕ) {N : ℕ} (hN : 3 ≤ N) :
    IsTorsionFreeSubgroup (principalCongruenceSubgroup d N) :=
  fun _ hg _ hm hpow ↦ eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one hN hg hm hpow

end NeatLevelTorsionSection

end PelModuli

/-! ### 6. Compatibility Namespace Exports -/

namespace InvolutiveDivisionAlgebra
export PelModuli (leftRegularTrace leftRegularTrace_apply leftRegularTrace_mul_comm
  BSesquilinearForm IsIsotropicSubmodule isIsotropicSubmodule_bot ProperIsotropicBSubspace
  rankOneTracePairing rankOneTracePairing_apply rankOneTracePairing_isSkewHermitian_of_skewAdjoint
  eq_bot_or_eq_top_of_finrank_one isEmpty_properIsotropicBSubspace_of_finrank_one
  isEmpty_properIsotropicBSubspace_self isotropic_eq_bot_of_divisionRing_finrank_one
  leftRegularTrace_quadraticAlgebra_zero GaussRat not_isSquare_neg_one_rat leftRegularTrace_gaussRat
  star_smul_gaussRat gaussSkewPairing gaussSkewPairing_isSkewHermitian gaussSkewPairing_ne_zero)
namespace BSesquilinearForm
export PelModuli.BSesquilinearForm (toBilin_apply mk_apply smul_left_star map_zero_left zero_apply
  ne_zero_iff IsSkewHermitian)
end BSesquilinearForm
end InvolutiveDivisionAlgebra

namespace KottwitzDeterminant
export PelModuli (IsConjInvolution isConjInvolution_iff IsCMHalfSystem isCMHalfSystem_iff
  UnitarySignature simpleKhtSignature simpleKhtSignature_pMult_distinguished
  simpleKhtSignature_pMult_conj_distinguished simpleKhtSignature_pMult_of_mem_cmType
  kottwitzCharPoly kottwitzCharPoly_def map_kottwitzCharPoly reflexStabilizer
  mem_reflexStabilizer_iff mem_reflexStabilizer_iff_smul quadConj quadConj_apply
  isConjInvolution_quadConj quadCMHalfSystem isCMHalfSystem_quadCMHalfSystem quadSimpleSignature
  quadSimpleSignature_pMult_true quadSimpleSignature_pMult_false
  quadConj_notMem_reflexStabilizer_of_ne_two reflexStabilizer_quadSimpleSignature_eq_bot
  HasKottwitzCharPoly hasKottwitzCharPoly_iff ModelIndex ModelLieModule modelAction
  modelAction_apply toMatrix_modelAction hasKottwitzCharPoly_modelAction GaussianRat gaussianEmb
  gaussianEmb_true gaussianEmb_false)
namespace IsConjInvolution
export PelModuli.IsConjInvolution (apply_apply ne_self)
end IsConjInvolution
end KottwitzDeterminant

namespace NeatLevelTorsion
export PelModuli (modLevelHom principalCongruenceSubgroup modLevelHom_apply_val
  mem_principalCongruenceSubgroup_iff_modLevelHom mem_principalCongruenceSubgroup_iff_entry_dvd
  principalCongruenceSubgroup_antitone_dvd exists_odd_prime_dvd_or_four_dvd
  matrix_pow_prime_entry_dvd_coprime matrix_pow_prime_entry_dvd_same_prime
  matrix_pow_prime_entry_dvd_step matrix_eq_one_of_pow_prime_of_congruence IsTorsionFreeSubgroup
  isTorsionFreeSubgroup_iff eq_one_of_mem_principalCongruenceSubgroup_of_pow_prime
  eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one
  isTorsionFreeSubgroup_principalCongruenceSubgroup)
end NeatLevelTorsion

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
