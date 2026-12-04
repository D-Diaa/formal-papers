module

public import PaperLib.RingTheory.Almost.Projective.Basic
public import PaperLib.RingTheory.Etale.Separable

import PaperLib.RingTheory.Almost.Projective.Finite
import TauCeti.RingTheory.Flat.FractionRing

/-!
# Almost Unramified, Almost Étale, and Almost Finite Étale Algebras

Relative to a basic setup `S = (V, m)` (`TauCeti.Almost.BasicSetup V`), a commutative `V`-algebra
`R`, and a commutative `R`-algebra `B` (`V → R → B`), this module introduces
$\varepsilon$-separability (approximate diagonal) elements and the Faltings–Gabber–Ramero
hierarchy of almost unramified, almost étale, and almost finite étale algebras, and proves their
diagonal calculus, enveloping projectivity characterization, and Kähler differential vanishing:

1. **Definitions (`\label{def:almost-unramified-etale-hierarchy}`)**:
   `IsAlmostSeparabilityElem R ε e` (at `CommSemiring` generality, recovering
   `Algebra.IsSeparabilityIdempotent R e` at `ε = 1`), `S.IsAlmostUnramified R B`,
   `S.IsAlmostEtale R B`, and `S.IsAlmostFiniteEtale R B`.
2. **Diagonal calculus (`\label{thm:almost-unramified-diagonal-calculus}`)**: left/right
   absorption, kernel annihilation, cross-uniqueness `δ • e = e * f = ε • f`, `e ^ 2 = ε • e`,
   swap preservation, approximate swap symmetry, and closure under `0`, `+`, `-`, `•`, `*`, and
   `algebraMap V R`.
3. **Setup invariance & enveloping projectivity
   (`\label{thm:almost-unramified-enveloping-projective}`)**: invariance under `S.baseChange R` and
   the 4-way equivalence (`tfae_isAlmostUnramified`) with almost (finite) projectivity of `B` as a
   `(B ⊗[R] B)`-module over `S.baseChange (B ⊗[R] B)`.
4. **Differential vanishing & specializations (`\label{thm:almost-unramified-kaehler-classical}`)**:
   annihilation of `Derivation R B M` and `Ω[B⁄R]`, classical/zero setup equivalences, and
   nontrivial separation witnesses on `ℤ`, `ℚ`, and `ℤ[X]`
   (`\label{prop:almost-unramified-witnesses}`).

## Main declarations

* `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem`,
  `TauCeti.Almost.BasicSetup.isAlmostSeparabilityElem_one_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostSeparabilityElem_iff_sub_mul_eq_zero`,
  `TauCeti.Almost.BasicSetup.not_isAlmostSeparabilityElem_one_zero`
* `TauCeti.Almost.BasicSetup.IsAlmostUnramified`,
  `TauCeti.Almost.BasicSetup.IsAlmostEtale`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteEtale`,
  `isAlmostFiniteEtale_iff_isAlmostUnramified_and_isAlmostFiniteProjective`
* `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem.mul_eq_lmul'_tmul_one_mul`,
  `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem.mul_eq_one_tmul_lmul'_mul`,
  `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem.mul_eq_zero_of_lmul'_eq_zero`,
  `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem.smul_eq_smul`,
  `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem.sq_eq_smul`,
  `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem.comm`,
  `TauCeti.Almost.BasicSetup.IsAlmostSeparabilityElem.smul_comm_eq_smul`
* `TauCeti.Almost.BasicSetup.isAlmostUnramified_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostEtale_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostFiniteEtale_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostUnramified_iff_isAlmostFiniteProjective_enveloping`,
  `TauCeti.Almost.BasicSetup.isAlmostUnramified_iff_isAlmostProjective_enveloping`,
  `TauCeti.Almost.BasicSetup.tfae_isAlmostUnramified`
* `TauCeti.Almost.BasicSetup.IsAlmostUnramified.smul_derivation_eq_zero`,
  `TauCeti.Almost.BasicSetup.IsAlmostUnramified.isAlmostZero_derivation`,
  `TauCeti.Almost.BasicSetup.IsAlmostUnramified.isAlmostZero_kaehlerDifferential`,
  `TauCeti.Almost.BasicSetup.isAlmostUnramified_classical_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostEtale_classical_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostFiniteEtale_classical_iff`
* `TauCeti.Almost.BasicSetup.isAlmostFiniteEtale_classical_int_self`,
  `TauCeti.Almost.BasicSetup.isAlmostEtale_classical_int_rat_and_not_isAlmostFiniteEtale`,
  `TauCeti.Almost.BasicSetup.flat_int_polynomial_and_not_isAlmostUnramified`
-/

public section

open TensorProduct LinearMap Submodule Polynomial
open scoped Pointwise

namespace TauCeti.Almost.BasicSetup

universe u v w

/-! ### 1. Approximate Diagonal Elements and Calculus (`CommSemiring` and `CommRing`) -/

section SeparabilityElemSemiring

variable (R : Type u) [CommSemiring R] {V : Type v} {B : Type w}
  [CommSemiring V] [CommSemiring B] [_root_.Algebra V B] [_root_.Algebra R B]

/-- An element `e : B ⊗[R] B` is an *`ε`-separability element* (or *`ε`-diagonal element*) for a
commutative `R`-algebra `B` with scalar `ε : V` if `Algebra.TensorProduct.lmul' R e = ε • 1` and
`(b ⊗ₜ[R] 1) * e = (1 ⊗ₜ[R] b) * e` for all `b : B`. -/
@[expose]
def IsAlmostSeparabilityElem (ε : V) (e : B ⊗[R] B) : Prop :=
  _root_.Algebra.TensorProduct.lmul' R e = ε • 1 ∧
    ∀ b : B, (b ⊗ₜ[R] (1 : B)) * e = ((1 : B) ⊗ₜ[R] b) * e

/-- Definitional equality for `IsAlmostSeparabilityElem`. -/
theorem isAlmostSeparabilityElem_def (ε : V) (e : B ⊗[R] B) :
    IsAlmostSeparabilityElem R ε e =
      (_root_.Algebra.TensorProduct.lmul' R e = ε • 1 ∧
        ∀ b : B, (b ⊗ₜ[R] (1 : B)) * e = ((1 : B) ⊗ₜ[R] b) * e) :=
  rfl

/-- Unfolding equivalence for `IsAlmostSeparabilityElem`. -/
@[grind =]
theorem isAlmostSeparabilityElem_iff (ε : V) (e : B ⊗[R] B) :
    IsAlmostSeparabilityElem R ε e ↔
      _root_.Algebra.TensorProduct.lmul' R e = ε • 1 ∧
        ∀ b : B, (b ⊗ₜ[R] (1 : B)) * e = ((1 : B) ⊗ₜ[R] b) * e :=
  Iff.rfl

/-- At `ε = 1`, an `ε`-separability element is precisely an Auslander–Goldman separability
idempotent (`Algebra.IsSeparabilityIdempotent`). -/
@[simp, grind =]
theorem isAlmostSeparabilityElem_one_iff (e : B ⊗[R] B) :
    IsAlmostSeparabilityElem R (1 : V) e ↔ _root_.Algebra.IsSeparabilityIdempotent R e := by
  simp [isAlmostSeparabilityElem_iff]

variable {R}

/-- Multiplication projection of an `ε`-separability element: `lmul' R e = ε • 1`. -/
theorem IsAlmostSeparabilityElem.lmul'_eq {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) :
    _root_.Algebra.TensorProduct.lmul' R e = ε • 1 :=
  he.1

/-- Bimodule intertwining of an `ε`-separability element: `(b ⊗ₜ 1) * e = (1 ⊗ₜ b) * e`. -/
theorem IsAlmostSeparabilityElem.tmul_one_mul {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (b : B) :
    (b ⊗ₜ[R] (1 : B)) * e = ((1 : B) ⊗ₜ[R] b) * e :=
  he.2 b

/-- **Left absorption**: `z * e = (lmul' R z ⊗ₜ 1) * e` for all `z : B ⊗[R] B`. -/
theorem IsAlmostSeparabilityElem.mul_eq_lmul'_tmul_one_mul {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (z : B ⊗[R] B) :
    z * e = (_root_.Algebra.TensorProduct.lmul' R z ⊗ₜ[R] (1 : B)) * e := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    calc (a ⊗ₜ[R] b) * e
        = (a ⊗ₜ[R] (1 : B)) * (((1 : B) ⊗ₜ[R] b) * e) := by
            rw [← mul_assoc, _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = (_root_.Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] b) ⊗ₜ[R] (1 : B)) * e := by
            rw [← he.tmul_one_mul b, ← mul_assoc, _root_.Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, _root_.Algebra.TensorProduct.lmul'_apply_tmul]
  | add _ _ hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]

/-- **Right absorption**: `z * e = (1 ⊗ₜ lmul' R z) * e` for all `z : B ⊗[R] B`. -/
theorem IsAlmostSeparabilityElem.mul_eq_one_tmul_lmul'_mul {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (z : B ⊗[R] B) :
    z * e = ((1 : B) ⊗ₜ[R] _root_.Algebra.TensorProduct.lmul' R z) * e := by
  rw [he.mul_eq_lmul'_tmul_one_mul, he.tmul_one_mul]

/-- **Diagonal kernel annihilation**: if `lmul' R z = 0`, then `z * e = 0`. -/
theorem IsAlmostSeparabilityElem.mul_eq_zero_of_lmul'_eq_zero {ε : V} {e z : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (hz : _root_.Algebra.TensorProduct.lmul' R z = 0) :
    z * e = 0 := by
  rw [he.mul_eq_lmul'_tmul_one_mul, hz, TensorProduct.zero_tmul, zero_mul]

private theorem smul_one_tmul_one_mul (δ : V) (e : B ⊗[R] B) :
    ((δ • (1 : B)) ⊗ₜ[R] (1 : B)) * e = δ • e := by
  induction e using TensorProduct.inductionOn with
  | tmul x y =>
    rw [_root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc, one_mul,
      TensorProduct.smul_tmul']
  | add _ _ hx hy => rw [mul_add, smul_add, hx, hy]

/-- Left product formula for approximate diagonal elements: `e * f = δ • e`. -/
theorem IsAlmostSeparabilityElem.mul_eq_smul_left {ε δ : V} {e f : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (hf : IsAlmostSeparabilityElem R δ f) :
    e * f = δ • e := by
  rw [mul_comm, he.mul_eq_lmul'_tmul_one_mul f, hf.lmul'_eq, smul_one_tmul_one_mul]

/-- Right product formula for approximate diagonal elements: `e * f = ε • f`. -/
theorem IsAlmostSeparabilityElem.mul_eq_smul_right {ε δ : V} {e f : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (hf : IsAlmostSeparabilityElem R δ f) :
    e * f = ε • f := by
  rw [hf.mul_eq_lmul'_tmul_one_mul e, he.lmul'_eq, smul_one_tmul_one_mul]

/-- **Cross-uniqueness**: an `ε`-separability element `e` and a `δ`-separability element `f`
satisfy `δ • e = ε • f`. -/
theorem IsAlmostSeparabilityElem.smul_eq_smul {ε δ : V} {e f : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (hf : IsAlmostSeparabilityElem R δ f) :
    δ • e = ε • f :=
  (he.mul_eq_smul_left hf).symm.trans (he.mul_eq_smul_right hf)

/-- **Quasi-idempotence**: every `ε`-separability element `e` satisfies `e ^ 2 = ε • e`. -/
theorem IsAlmostSeparabilityElem.sq_eq_smul {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) :
    e ^ 2 = ε • e := by
  rw [sq, he.mul_eq_smul_left he]

/-- **Swap preservation**: the tensor-factor swap `Algebra.TensorProduct.comm R B B` preserves
`ε`-separability elements. -/
theorem IsAlmostSeparabilityElem.comm {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) :
    IsAlmostSeparabilityElem R ε (_root_.Algebra.TensorProduct.comm R B B e) := by
  refine ⟨?_, fun b ↦ ?_⟩
  · have hcomm : (_root_.Algebra.TensorProduct.lmul' R).comp
        (_root_.Algebra.TensorProduct.comm R B B).toAlgHom =
          _root_.Algebra.TensorProduct.lmul' R :=
      _root_.Algebra.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
    exact (DFunLike.congr_fun hcomm e).trans he.lmul'_eq
  · simpa [map_mul] using
      congrArg (_root_.Algebra.TensorProduct.comm R B B) (he.tmul_one_mul b).symm

/-- **Approximate swap symmetry**: for any `ε`-separability element `e`,
`ε • Algebra.TensorProduct.comm R B B e = ε • e`. -/
theorem IsAlmostSeparabilityElem.smul_comm_eq_smul {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) :
    ε • _root_.Algebra.TensorProduct.comm R B B e = ε • e :=
  he.comm.smul_eq_smul he

variable (R V B) in
/-- Zero is a `0`-separability element in `B ⊗[R] B`. -/
theorem IsAlmostSeparabilityElem.zero :
    IsAlmostSeparabilityElem R (0 : V) (0 : B ⊗[R] B) :=
  ⟨by rw [map_zero, zero_smul], fun _ ↦ by rw [mul_zero, mul_zero]⟩

variable (R V B) in
/-- Over any nontrivial commutative algebra `B`, `0 : B ⊗[R] B` is not a `1`-separability
element. -/
theorem not_isAlmostSeparabilityElem_one_zero [Nontrivial B] :
    ¬ IsAlmostSeparabilityElem R (1 : V) (0 : B ⊗[R] B) := fun h ↦ by
  have h01 : (0 : B) = 1 := by
    simpa only [map_zero, one_smul] using h.lmul'_eq
  exact zero_ne_one h01

/-- Addition of approximate diagonal elements adds their scalars. -/
theorem IsAlmostSeparabilityElem.add {ε δ : V} {e f : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (hf : IsAlmostSeparabilityElem R δ f) :
    IsAlmostSeparabilityElem R (ε + δ) (e + f) :=
  ⟨by rw [map_add, he.lmul'_eq, hf.lmul'_eq, add_smul],
    fun b ↦ by rw [mul_add, mul_add, he.tmul_one_mul b, hf.tmul_one_mul b]⟩

/-- Scaling an `ε`-separability element by `c : V` yields a `(c * ε)`-separability element. -/
theorem IsAlmostSeparabilityElem.smul {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (c : V) :
    IsAlmostSeparabilityElem R (c * ε) (c • e) := by
  refine ⟨?_, fun b ↦ by rw [mul_smul_comm, mul_smul_comm, he.tmul_one_mul b]⟩
  calc _root_.Algebra.TensorProduct.lmul' R (c • e)
      = _root_.Algebra.TensorProduct.lmul' R (((c • (1 : B)) ⊗ₜ[R] (1 : B)) * e) := by
          rw [smul_one_tmul_one_mul]
    _ = (c • (1 : B)) * (ε • (1 : B)) := by
          rw [map_mul, _root_.Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he.lmul'_eq]
    _ = (c * ε) • (1 : B) := by
          rw [smul_mul_smul_comm, mul_one, mul_smul]

/-- Multiplication of an `ε`-separability element and a `δ`-separability element yields an
`(ε * δ)`-separability element. -/
theorem IsAlmostSeparabilityElem.mul {ε δ : V} {e f : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (hf : IsAlmostSeparabilityElem R δ f) :
    IsAlmostSeparabilityElem R (ε * δ) (e * f) :=
  ⟨by rw [map_mul, he.lmul'_eq, hf.lmul'_eq, smul_mul_smul_comm, mul_one, mul_smul],
    fun b ↦ by
      calc (b ⊗ₜ[R] (1 : B)) * (e * f)
          = ((1 : B) ⊗ₜ[R] b) * e * f := by rw [← mul_assoc, he.tmul_one_mul b]
        _ = ((1 : B) ⊗ₜ[R] b) * (e * f) := mul_assoc _ _ _⟩

end SeparabilityElemSemiring

section SeparabilityElemTower

variable {R : Type u} {V : Type v} {B : Type w}
  [CommSemiring R] [CommSemiring V] [CommSemiring B]
  [_root_.Algebra V R] [_root_.Algebra V B] [_root_.Algebra R B] [IsScalarTower V R B]

/-- Scalar-tower compatibility: an `ε`-separability element (`ε : V`) is also an
`(algebraMap V R ε)`-separability element over `R`. -/
theorem IsAlmostSeparabilityElem.algebraMap {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) :
    IsAlmostSeparabilityElem R (algebraMap V R ε) e :=
  ⟨by rw [he.lmul'_eq, algebraMap_smul], he.tmul_one_mul⟩

/-- Scalar-tower equivalence: `e` is an `(algebraMap V R ε)`-separability element iff `e` is an
`ε`-separability element. -/
@[simp, grind =]
theorem isAlmostSeparabilityElem_algebraMap_iff (ε : V) (e : B ⊗[R] B) :
    IsAlmostSeparabilityElem R (algebraMap V R ε) e ↔ IsAlmostSeparabilityElem R ε e := by
  simp only [isAlmostSeparabilityElem_iff, algebraMap_smul]

end SeparabilityElemTower

section SeparabilityElemCommRing

variable (R : Type u) [CommRing R] {V : Type v} {B : Type w}
  [CommRing V] [CommRing B] [_root_.Algebra V B] [_root_.Algebra R B]

/-- Subtraction form of `IsAlmostSeparabilityElem` over commutative rings:
`lmul' R e = ε • 1` and `(b ⊗ₜ 1 - 1 ⊗ₜ b) * e = 0` for all `b : B`. -/
theorem isAlmostSeparabilityElem_iff_sub_mul_eq_zero (ε : V) (e : B ⊗[R] B) :
    IsAlmostSeparabilityElem R ε e ↔
      _root_.Algebra.TensorProduct.lmul' R e = ε • 1 ∧
        ∀ b : B, (b ⊗ₜ[R] (1 : B) - (1 : B) ⊗ₜ[R] b) * e = 0 := by
  simp_rw [isAlmostSeparabilityElem_iff, sub_mul, sub_eq_zero]

variable {R}

/-- Negating an `ε`-separability element yields a `(-ε)`-separability element. -/
theorem IsAlmostSeparabilityElem.neg {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) :
    IsAlmostSeparabilityElem R (-ε) (-e) :=
  ⟨by rw [map_neg, he.lmul'_eq, neg_smul],
    fun b ↦ by rw [mul_neg, mul_neg, he.tmul_one_mul b]⟩

/-- Subtracting approximate diagonal elements subtracts their scalars. -/
theorem IsAlmostSeparabilityElem.sub {ε δ : V} {e f : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) (hf : IsAlmostSeparabilityElem R δ f) :
    IsAlmostSeparabilityElem R (ε - δ) (e - f) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact he.add hf.neg

end SeparabilityElemCommRing

/-! ### 2. Almost Unramified, Almost Étale, and Almost Finite Étale Algebras -/

section Definitions

section UnramifiedDef

variable {V : Type u} [CommRing V] (S : BasicSetup V)
  (R : Type v) (B : Type w) [CommRing R] [CommRing B]
  [_root_.Algebra V B] [_root_.Algebra R B]

/-- A commutative `R`-algebra `B` (with `V`-algebra action) is *almost unramified* over
`S = (V, m)` if for every `ε ∈ S.ideal`, there exists an `ε`-separability element
`e : B ⊗[R] B`. -/
@[expose]
def IsAlmostUnramified : Prop :=
  ∀ ε ∈ S.ideal, ∃ e : B ⊗[R] B, IsAlmostSeparabilityElem R ε e

/-- Unfolding equivalence for `BasicSetup.IsAlmostUnramified`. -/
@[grind =]
theorem isAlmostUnramified_iff :
    S.IsAlmostUnramified R B ↔
      ∀ ε ∈ S.ideal, ∃ e : B ⊗[R] B, IsAlmostSeparabilityElem R ε e :=
  Iff.rfl

variable (V)

/-- Over `classical V = (V, V)`, `B` is almost unramified over `R` if and only if `B` is a
commutative separable `R`-algebra (`Algebra.IsSeparableAlgebra R B`). -/
@[simp, grind =]
theorem isAlmostUnramified_classical_iff :
    (classical V).IsAlmostUnramified R B ↔ _root_.Algebra.IsSeparableAlgebra R B := by
  rw [isAlmostUnramified_iff, _root_.Algebra.isSeparableAlgebra_iff]
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ε _ ↦ ?_⟩
  · obtain ⟨e, he⟩ := h 1 (by simp)
    exact ⟨e, (isAlmostSeparabilityElem_one_iff R e).mp he⟩
  · refine ⟨ε • e, ?_⟩
    have hεe := ((isAlmostSeparabilityElem_one_iff R (V := V) e).mpr he).smul ε
    rwa [mul_one] at hεe

/-- Over `zero V = (V, 0)`, every commutative `R`-algebra `B` is almost unramified. -/
@[simp]
theorem isAlmostUnramified_zero :
    (zero V).IsAlmostUnramified R B := by
  rw [isAlmostUnramified_iff]
  intro ε hε
  rw [zero_ideal, Ideal.mem_bot] at hε
  subst hε
  exact ⟨0, IsAlmostSeparabilityElem.zero R V B⟩

end UnramifiedDef

section EtaleDef

variable {V : Type u} [CommRing V] (S : BasicSetup V)
  (R : Type v) (B : Type w) [CommRing R] [CommRing B]
  [_root_.Algebra V R] [_root_.Algebra V B] [_root_.Algebra R B]

/-- A commutative `R`-algebra `B` is *almost étale* over `S = (V, m)` if `B` is almost flat as an
`R`-module over `S.baseChange R` and `B` is almost unramified over `S`. -/
@[expose]
def IsAlmostEtale : Prop :=
  (S.baseChange R).IsAlmostFlat B ∧ S.IsAlmostUnramified R B

/-- A commutative `R`-algebra `B` is *almost finite étale* over `S = (V, m)` if `B` is almost
étale over `S` and almost finite projective as an `R`-module over `S.baseChange R`. -/
@[expose]
def IsAlmostFiniteEtale : Prop :=
  S.IsAlmostEtale R B ∧ (S.baseChange R).IsAlmostFiniteProjective B

/-- Unfolding equivalence for `BasicSetup.IsAlmostEtale`. -/
@[grind =]
theorem isAlmostEtale_iff :
    S.IsAlmostEtale R B ↔ (S.baseChange R).IsAlmostFlat B ∧ S.IsAlmostUnramified R B :=
  Iff.rfl

/-- Unfolding equivalence for `BasicSetup.IsAlmostFiniteEtale`. -/
@[grind =]
theorem isAlmostFiniteEtale_iff :
    S.IsAlmostFiniteEtale R B ↔
      S.IsAlmostEtale R B ∧ (S.baseChange R).IsAlmostFiniteProjective B :=
  Iff.rfl

variable {S R B}

/-- An almost étale `R`-algebra `B` over `S` is almost flat over `S.baseChange R`. -/
theorem IsAlmostEtale.isAlmostFlat (h : S.IsAlmostEtale R B) :
    (S.baseChange R).IsAlmostFlat B :=
  h.1

/-- An almost étale `R`-algebra `B` over `S` is almost unramified over `S`. -/
theorem IsAlmostEtale.isAlmostUnramified (h : S.IsAlmostEtale R B) :
    S.IsAlmostUnramified R B :=
  h.2

/-- An almost finite étale `R`-algebra `B` over `S` is almost étale over `S`. -/
theorem IsAlmostFiniteEtale.isAlmostEtale (h : S.IsAlmostFiniteEtale R B) :
    S.IsAlmostEtale R B :=
  h.1

/-- An almost finite étale `R`-algebra `B` over `S` is almost flat over `S.baseChange R`. -/
theorem IsAlmostFiniteEtale.isAlmostFlat (h : S.IsAlmostFiniteEtale R B) :
    (S.baseChange R).IsAlmostFlat B :=
  h.1.1

/-- An almost finite étale `R`-algebra `B` over `S` is almost unramified over `S`. -/
theorem IsAlmostFiniteEtale.isAlmostUnramified (h : S.IsAlmostFiniteEtale R B) :
    S.IsAlmostUnramified R B :=
  h.1.2

/-- An almost finite étale `R`-algebra `B` over `S` is almost finite projective over
`S.baseChange R`. -/
theorem IsAlmostFiniteEtale.isAlmostFiniteProjective (h : S.IsAlmostFiniteEtale R B) :
    (S.baseChange R).IsAlmostFiniteProjective B :=
  h.2

variable (S R B) in
/-- Because every almost finite projective module is almost flat
(`IsAlmostFiniteProjective.isAlmostFlat`), `B` is almost finite étale over `S` if and only if `B`
is almost unramified over `S` and almost finite projective over `S.baseChange R`. -/
theorem isAlmostFiniteEtale_iff_isAlmostUnramified_and_isAlmostFiniteProjective :
    S.IsAlmostFiniteEtale R B ↔
      S.IsAlmostUnramified R B ∧ (S.baseChange R).IsAlmostFiniteProjective B :=
  ⟨fun h ↦ ⟨h.isAlmostUnramified, h.isAlmostFiniteProjective⟩,
    fun ⟨hunr, hfp⟩ ↦ ⟨⟨hfp.isAlmostFlat, hunr⟩, hfp⟩⟩

variable (V R B)

/-- Over `classical V = (V, V)`, `B` is almost étale over `R` if and only if `B` is flat and
separable over `R`. -/
@[simp, grind =]
theorem isAlmostEtale_classical_iff :
    (classical V).IsAlmostEtale R B ↔
      _root_.Module.Flat R B ∧ _root_.Algebra.IsSeparableAlgebra R B := by
  rw [isAlmostEtale_iff, baseChange_classical, isAlmostFlat_classical_iff,
    isAlmostUnramified_classical_iff]

/-- Over `classical V = (V, V)`, `B` is almost finite étale over `R` if and only if `B` is a
finitely generated projective étale `R`-algebra. -/
theorem isAlmostFiniteEtale_classical_iff_projective :
    (classical V).IsAlmostFiniteEtale R B ↔
      _root_.Module.Projective R B ∧ _root_.Module.Finite R B ∧ _root_.Algebra.Etale R B := by
  rw [isAlmostFiniteEtale_iff_isAlmostUnramified_and_isAlmostFiniteProjective,
    isAlmostUnramified_classical_iff, baseChange_classical, isAlmostFiniteProjective_classical_iff]
  let equiv := _root_.Algebra.projective_and_isSeparableAlgebra_iff_finite_and_etale R B
  exact ⟨fun ⟨hsep, hproj, hfin⟩ ↦ ⟨hproj, hfin, (equiv.mp ⟨hproj, hsep⟩).2⟩,
    fun ⟨hproj, hfin, het⟩ ↦ ⟨(equiv.mpr ⟨hfin, het⟩).2, hproj, hfin⟩⟩

/-- Over `classical V = (V, V)`, `B` is almost finite étale over `R` if and only if `B` is
module-finite and étale over `R`. -/
@[simp, grind =]
theorem isAlmostFiniteEtale_classical_iff :
    (classical V).IsAlmostFiniteEtale R B ↔
      _root_.Module.Finite R B ∧ _root_.Algebra.Etale R B :=
  (isAlmostFiniteEtale_classical_iff_projective V R B).trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
      ⟨((_root_.Algebra.projective_and_isSeparableAlgebra_iff_finite_and_etale R B).mpr h).1, h⟩⟩

/-- Over `zero V = (V, 0)`, every commutative `R`-algebra `B` is almost étale. -/
@[simp]
theorem isAlmostEtale_zero :
    (zero V).IsAlmostEtale R B := by
  rw [isAlmostEtale_iff, baseChange_zero]
  exact ⟨isAlmostFlat_zero, isAlmostUnramified_zero V R B⟩

/-- Over `zero V = (V, 0)`, every commutative `R`-algebra `B` is almost finite étale. -/
@[simp]
theorem isAlmostFiniteEtale_zero :
    (zero V).IsAlmostFiniteEtale R B := by
  rw [isAlmostFiniteEtale_iff, baseChange_zero]
  exact ⟨isAlmostEtale_zero V R B, isAlmostFiniteProjective_zero⟩

end EtaleDef

end Definitions

/-! ### 3. Base-Setup Invariance and Four-Way Enveloping Projectivity Characterization -/

section EnvelopingProjectivity

variable {V : Type u} [CommRing V] (S : BasicSetup V)
  (R : Type v) (B : Type w) [CommRing R] [CommRing B]
  [_root_.Algebra V R] [_root_.Algebra V B] [_root_.Algebra R B] [IsScalarTower V R B]

/-- **Base-setup invariance of almost unramifiedness**: `B` is almost unramified as an `R`-algebra
over `S.baseChange R` if and only if `B` is almost unramified over `S`. -/
@[simp, grind =]
theorem isAlmostUnramified_baseChange_iff :
    (S.baseChange R).IsAlmostUnramified R B ↔ S.IsAlmostUnramified R B := by
  rw [isAlmostUnramified_iff, isAlmostUnramified_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨e, he⟩ := h (algebraMap V R ε)
      (by rw [baseChange_ideal]; exact Ideal.mem_map_of_mem _ hε)
    exact ⟨e, (isAlmostSeparabilityElem_algebraMap_iff ε e).mp he⟩
  · rw [baseChange_ideal, Ideal.map] at hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨ε, hε, rfl⟩
      obtain ⟨e, he⟩ := h ε hε
      exact ⟨e, he.algebraMap⟩
    · exact ⟨0, IsAlmostSeparabilityElem.zero R R B⟩
    · rintro x y _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
      exact ⟨e₁ + e₂, he₁.add he₂⟩
    · rintro s x _ ⟨e, he⟩
      exact ⟨s • e, he.smul s⟩

/-- **Base-setup invariance of almost étaleness**: `B` is almost étale as an `R`-algebra over
`S.baseChange R` if and only if `B` is almost étale over `S`. -/
@[simp, grind =]
theorem isAlmostEtale_baseChange_iff :
    (S.baseChange R).IsAlmostEtale R B ↔ S.IsAlmostEtale R B := by
  rw [isAlmostEtale_iff, isAlmostEtale_iff, baseChange_baseChange,
    isAlmostUnramified_baseChange_iff]

/-- **Base-setup invariance of almost finite étaleness**: `B` is almost finite étale as an
`R`-algebra over `S.baseChange R` if and only if `B` is almost finite étale over `S`. -/
@[simp, grind =]
theorem isAlmostFiniteEtale_baseChange_iff :
    (S.baseChange R).IsAlmostFiniteEtale R B ↔ S.IsAlmostFiniteEtale R B := by
  rw [isAlmostFiniteEtale_iff, isAlmostFiniteEtale_iff, isAlmostEtale_baseChange_iff,
    baseChange_baseChange]

section EnvelopingModule

attribute [local instance] TensorProduct.Algebra.module

private theorem smul_enveloping_eq_lmul'_mul {R' B' : Type*} [CommSemiring R'] [CommSemiring B']
    [_root_.Algebra R' B'] (z : B' ⊗[R'] B') (b : B') :
    z • b = _root_.Algebra.TensorProduct.lmul' R' z * b := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    change TensorProduct.Algebra.moduleAux (x ⊗ₜ[R'] y) b = _
    simp [TensorProduct.Algebra.moduleAux_apply, mul_assoc]
  | add _ _ hx hy => rw [add_smul, map_add, add_mul, hx, hy]

private theorem lmul'_algebraMap_enveloping (ε : V) :
    _root_.Algebra.TensorProduct.lmul' R (algebraMap V (B ⊗[R] B) ε) = ε • (1 : B) := by
  rw [_root_.Algebra.algebraMap_eq_smul_one, _root_.Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul', _root_.Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

/-- `(B ⊗[R] B)`-linear section `b ↦ (b ⊗ₜ 1) * e` giving `ε • id` on composition with
`Algebra.lmulLinear R B`. -/
private noncomputable def IsAlmostSeparabilityElem.envelopingSection {ε : V} {e : B ⊗[R] B}
    (he : IsAlmostSeparabilityElem R ε e) : B →ₗ[B ⊗[R] B] B ⊗[R] B where
  toFun b := (b ⊗ₜ[R] (1 : B)) * e
  map_add' _ _ := by rw [TensorProduct.add_tmul, add_mul]
  map_smul' z b := by
    simp only [RingHom.id_apply, smul_eq_mul, smul_enveloping_eq_lmul'_mul]
    let zb := _root_.Algebra.TensorProduct.lmul' R z
    calc ((zb * b) ⊗ₜ[R] (1 : B)) * e
        = (b ⊗ₜ[R] (1 : B)) * ((zb ⊗ₜ[R] (1 : B)) * e) := by
            rw [← mul_assoc, _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm b]
      _ = z * ((b ⊗ₜ[R] (1 : B)) * e) := by
            rw [← he.mul_eq_lmul'_tmul_one_mul, ← mul_assoc, mul_comm (b ⊗ₜ[R] 1) z,
              mul_assoc]

/-- **Enveloping almost finite projectivity characterization**: viewing `B` as a
`(B ⊗[R] B)`-module via multiplication, `B` is almost unramified over `S` if and only if `B` is
almost finite projective over `S.baseChange (B ⊗[R] B)`. -/
theorem isAlmostUnramified_iff_isAlmostFiniteProjective_enveloping :
    S.IsAlmostUnramified R B ↔
      (let : _root_.Module (B ⊗[R] B) B := TensorProduct.Algebra.module
       (S.baseChange (B ⊗[R] B)).IsAlmostFiniteProjective B) := by
  change S.IsAlmostUnramified R B ↔ (S.baseChange (B ⊗[R] B)).IsAlmostFiniteProjective B
  constructor
  · intro hB
    rw [isAlmostFiniteProjective_iff_smul_id_mem_range]
    intro δ hδ
    rw [baseChange_ideal, Ideal.map] at hδ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hδ
    · rintro _ ⟨ε, hε, rfl⟩
      obtain ⟨e, he⟩ := (isAlmostUnramified_iff S R B).mp hB ε hε
      refine mem_range_dualTensorHom_iff.mpr
        ⟨1, LinearMap.pi (fun _ : Fin 1 ↦ he.envelopingSection),
          (_root_.Algebra.lmulLinear R B).comp (LinearMap.proj (0 : Fin 1)), ?_⟩
      ext b
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply,
        IsAlmostSeparabilityElem.envelopingSection, LinearMap.coe_mk, AddHom.coe_mk,
        _root_.Algebra.lmulLinear_apply, map_mul, _root_.Algebra.TensorProduct.lmul'_apply_tmul,
        mul_one, he.lmul'_eq, LinearMap.smul_apply, LinearMap.id_apply,
        smul_enveloping_eq_lmul'_mul, lmul'_algebraMap_enveloping R B]
      rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    · rw [zero_smul]; exact zero_mem _
    · rintro x y _ _ hx hy; rw [add_smul]; exact add_mem hx hy
    · rintro c x _ hx; rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c hx
  · intro hfp
    have hproj : (S.baseChange (B ⊗[R] B)).IsAlmostProjective B := hfp.isAlmostProjective
    refine (isAlmostUnramified_iff S R B).mpr fun ε hε ↦ ?_
    have hεE : algebraMap V (B ⊗[R] B) ε ∈ (S.baseChange (B ⊗[R] B)).ideal := by
      rw [baseChange_ideal]
      exact Ideal.mem_map_of_mem _ hε
    obtain ⟨σ, hσ⟩ := hproj.exists_comp_eq_smul (_root_.Algebra.lmulLinear R B)
      (_root_.Algebra.lmulLinear_surjective R B) LinearMap.id hεE
    refine ⟨σ 1, ?_, fun b ↦ ?_⟩
    · have h1 := LinearMap.congr_fun hσ 1
      simp only [LinearMap.comp_apply, _root_.Algebra.lmulLinear_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_enveloping_eq_lmul'_mul, lmul'_algebraMap_enveloping R B,
        mul_one] at h1
      exact h1
    · have hb1 : (b ⊗ₜ[R] (1 : B)) * σ 1 = σ b := by
        simpa [smul_enveloping_eq_lmul'_mul] using (σ.map_smul (b ⊗ₜ[R] (1 : B)) (1 : B)).symm
      have h1b : ((1 : B) ⊗ₜ[R] b) * σ 1 = σ b := by
        simpa [smul_enveloping_eq_lmul'_mul] using (σ.map_smul ((1 : B) ⊗ₜ[R] b) (1 : B)).symm
      rw [hb1, h1b]

/-- **Enveloping almost projectivity characterization**: viewing `B` as a `(B ⊗[R] B)`-module via
multiplication, `B` is almost unramified over `S` if and only if `B` is almost projective over
`S.baseChange (B ⊗[R] B)`. -/
theorem isAlmostUnramified_iff_isAlmostProjective_enveloping :
    S.IsAlmostUnramified R B ↔
      (let : _root_.Module (B ⊗[R] B) B := TensorProduct.Algebra.module
       (S.baseChange (B ⊗[R] B)).IsAlmostProjective B) := by
  change S.IsAlmostUnramified R B ↔ (S.baseChange (B ⊗[R] B)).IsAlmostProjective B
  refine ⟨fun hB ↦ ((S.isAlmostUnramified_iff_isAlmostFiniteProjective_enveloping R B).mp
      hB).isAlmostProjective, fun hproj ↦ ?_⟩
  have _ : _root_.Module.Finite (B ⊗[R] B) B :=
    _root_.Module.Finite.of_surjective (_root_.Algebra.lmulLinear R B)
      (_root_.Algebra.lmulLinear_surjective R B)
  have halmostFG : (S.baseChange (B ⊗[R] B)).AlmostFG B :=
    almostFG_of_finite (S.baseChange (B ⊗[R] B))
  exact (S.isAlmostUnramified_iff_isAlmostFiniteProjective_enveloping R B).mpr
    (isAlmostFiniteProjective_iff_isAlmostProjective_and_almostFG.mpr ⟨hproj, halmostFG⟩)

/-- **Four-way characterization of almost unramified algebras**: almost unramifiedness over `S`,
almost unramifiedness over `S.baseChange R`, almost finite projectivity of `B` over
`S.baseChange (B ⊗[R] B)`, and almost projectivity of `B` over `S.baseChange (B ⊗[R] B)` are
equivalent. -/
theorem tfae_isAlmostUnramified :
    let : _root_.Module (B ⊗[R] B) B := TensorProduct.Algebra.module
    List.TFAE
      [ S.IsAlmostUnramified R B,
        (S.baseChange R).IsAlmostUnramified R B,
        (S.baseChange (B ⊗[R] B)).IsAlmostFiniteProjective B,
        (S.baseChange (B ⊗[R] B)).IsAlmostProjective B ] := by
  change List.TFAE _
  tfae_have 1 ↔ 2 := (S.isAlmostUnramified_baseChange_iff R B).symm
  tfae_have 1 ↔ 3 := S.isAlmostUnramified_iff_isAlmostFiniteProjective_enveloping R B
  tfae_have 1 ↔ 4 := S.isAlmostUnramified_iff_isAlmostProjective_enveloping R B
  tfae_finish

end EnvelopingModule

end EnvelopingProjectivity

/-! ### 4. Differential Vanishing -/

section DerivationsAndKaehler

section DerivationAction

variable {V : Type u} {R : Type v} {B : Type w}
  [CommRing V] [CommRing R] [CommRing B] [_root_.Algebra V B] [_root_.Algebra R B]

/-- Scalar action of `V` on `R`-derivations `Derivation R B M` induced by compatible scalar
actions `[IsScalarTower R B M]` and `[IsScalarTower V B M]`. -/
scoped instance instModuleDerivationOfTower {M : Type*} [AddCommGroup M]
    [_root_.Module V M] [_root_.Module R M] [_root_.Module B M]
    [IsScalarTower R B M] [IsScalarTower V B M] :
    _root_.Module V (Derivation R B M) :=
  let _ : SMulCommClass R V M :=
    { smul_comm r v m := by
        rw [← algebraMap_smul B r, ← algebraMap_smul B v, ← mul_smul, mul_comm, mul_smul,
          algebraMap_smul, algebraMap_smul] }
  inferInstance

/-- Any `ε`-separability element `e : B ⊗[R] B` annihilates `ε • D b` for every `R`-derivation
`D : Derivation R B M` and `b : B`. -/
theorem IsAlmostSeparabilityElem.smul_derivation_apply_eq_zero {M : Type*} [AddCommGroup M]
    [_root_.Module V M] [_root_.Module R M] [_root_.Module B M]
    [IsScalarTower R B M] [IsScalarTower V B M]
    {ε : V} {e : B ⊗[R] B} (he : IsAlmostSeparabilityElem R ε e)
    (D : Derivation R B M) (b : B) :
    ε • D b = 0 := by
  let φ : B →ₗ[R] B →ₗ[R] M :=
    { toFun x := (LinearMap.lsmul B M x).restrictScalars R ∘ₗ D.toLinearMap
      map_add' x₁ x₂ := by ext y; simp
      map_smul' r x := by ext y; simp }
  let Φ : B ⊗[R] B →ₗ[R] M := TensorProduct.lift φ
  have hleibniz (z : B ⊗[R] B) :
      Φ (((1 : B) ⊗ₜ[R] b) * z) =
        Φ ((b ⊗ₜ[R] (1 : B)) * z) + _root_.Algebra.TensorProduct.lmul' R z • D b := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [_root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        _root_.Algebra.TensorProduct.lmul'_apply_tmul, Φ, TensorProduct.lift.tmul, φ,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        LinearMap.lsmul_apply, Derivation.coeFn_coe]
      rw [D.leibniz b y, smul_add, smul_smul, smul_smul, mul_comm x b, add_comm]
    | add u w hu hw =>
      rw [mul_add, map_add, mul_add, map_add, map_add, add_smul, hu, hw, add_add_add_comm]
  have heq := hleibniz e
  rw [← he.tmul_one_mul b, he.lmul'_eq, smul_assoc, one_smul] at heq
  simpa using congrArg (fun m ↦ -Φ ((b ⊗ₜ[R] (1 : B)) * e) + m) heq.symm

/-- Any `ε`-separability element `e : B ⊗[R] B` annihilates `ε • D` for every `R`-derivation
`D : Derivation R B M`. -/
theorem IsAlmostSeparabilityElem.smul_derivation_eq_zero {M : Type*} [AddCommGroup M]
    [_root_.Module V M] [_root_.Module R M] [_root_.Module B M]
    [IsScalarTower R B M] [IsScalarTower V B M]
    {ε : V} {e : B ⊗[R] B} (he : IsAlmostSeparabilityElem R ε e) (D : Derivation R B M) :
    ε • D = 0 :=
  Derivation.ext fun b ↦ he.smul_derivation_apply_eq_zero D b

section AlmostUnramifiedBase

variable {S : BasicSetup V} (hB : S.IsAlmostUnramified R B)

include hB

/-- If `B` is almost unramified over `S`, then `ε • D b = 0` for every `ε ∈ S.ideal`, every
`B`-module `M`, every `D : Derivation R B M`, and every `b : B`. -/
theorem IsAlmostUnramified.smul_derivation_apply_eq_zero {M : Type*} [AddCommGroup M]
    [_root_.Module V M] [_root_.Module R M] [_root_.Module B M]
    [IsScalarTower R B M] [IsScalarTower V B M]
    (D : Derivation R B M) {ε : V} (hε : ε ∈ S.ideal) (b : B) :
    ε • D b = 0 := by
  obtain ⟨e, he⟩ := (isAlmostUnramified_iff S R B).mp hB ε hε
  exact he.smul_derivation_apply_eq_zero D b

/-- If `B` is almost unramified over `S`, then `ε • D = 0` for every `ε ∈ S.ideal` and every
`R`-derivation `D : Derivation R B M`. -/
theorem IsAlmostUnramified.smul_derivation_eq_zero {M : Type*} [AddCommGroup M]
    [_root_.Module V M] [_root_.Module R M] [_root_.Module B M]
    [IsScalarTower R B M] [IsScalarTower V B M]
    (D : Derivation R B M) {ε : V} (hε : ε ∈ S.ideal) :
    ε • D = 0 :=
  Derivation.ext fun b ↦ hB.smul_derivation_apply_eq_zero D hε b

/-- If `B` is almost unramified over `S`, then `Derivation R B M` is almost zero over `S`. -/
theorem IsAlmostUnramified.isAlmostZero_derivation (M : Type*) [AddCommGroup M]
    [_root_.Module V M] [_root_.Module R M] [_root_.Module B M]
    [IsScalarTower R B M] [IsScalarTower V B M] :
    S.IsAlmostZero (Derivation R B M) :=
  isAlmostZero_iff.mpr fun _ hε D ↦ hB.smul_derivation_eq_zero D hε

/-- If `B` is almost unramified over `S`, then `Derivation R B M` is almost zero over
`S.baseChange B`. -/
theorem IsAlmostUnramified.isAlmostZero_baseChange_derivation (M : Type*) [AddCommGroup M]
    [_root_.Module V M] [_root_.Module R M] [_root_.Module B M]
    [IsScalarTower R B M] [IsScalarTower V B M] :
    (S.baseChange B).IsAlmostZero (Derivation R B M) :=
  (S.isAlmostZero_baseChange_iff B (Derivation R B M)).mpr (hB.isAlmostZero_derivation M)

/-- **Kähler vanishing over `S`**: if `B` is almost unramified over `S`, then the module of Kähler
differentials `Ω[B⁄R]` is almost zero over `S`. -/
theorem IsAlmostUnramified.isAlmostZero_kaehlerDifferential_of_setup :
    S.IsAlmostZero Ω[B⁄R] := by
  refine isAlmostZero_iff.mpr fun ε hε ω ↦ ?_
  have hmem : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ (by rw [smul_zero])
    (fun x y _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
    (fun b x _ hx ↦ by rw [smul_comm ε b, hx, smul_zero]) hmem
  rintro _ ⟨b, rfl⟩
  exact hB.smul_derivation_apply_eq_zero (KaehlerDifferential.D R B) hε b

/-- **Kähler vanishing over `S.baseChange B`**: if `B` is almost unramified over `S`, then
`Ω[B⁄R]` is almost zero over `(B, mB)`. -/
theorem IsAlmostUnramified.isAlmostZero_kaehlerDifferential :
    (S.baseChange B).IsAlmostZero Ω[B⁄R] :=
  (S.isAlmostZero_baseChange_iff B Ω[B⁄R]).mpr hB.isAlmostZero_kaehlerDifferential_of_setup

end AlmostUnramifiedBase

end DerivationAction

section KaehlerRingTower

variable {V : Type u} {R : Type v} {B : Type w}
  [CommRing V] [CommRing R] [CommRing B]
  [_root_.Algebra V R] [_root_.Algebra V B] [_root_.Algebra R B] [IsScalarTower V R B]
  {S : BasicSetup V}

/-- **Kähler vanishing over `S.baseChange R`**: if `B` is almost unramified over `S`, then
`Ω[B⁄R]` is almost zero over `(R, mR)`. -/
theorem IsAlmostUnramified.isAlmostZero_baseChange_ring_kaehlerDifferential
    (hB : S.IsAlmostUnramified R B) :
    (S.baseChange R).IsAlmostZero Ω[B⁄R] :=
  (S.isAlmostZero_baseChange_iff R Ω[B⁄R]).mpr hB.isAlmostZero_kaehlerDifferential_of_setup

end KaehlerRingTower

end DerivationsAndKaehler

/-! ### 5. Domain-Authentic Non-Vacuity and Separation Witnesses -/

section SeparationWitnesses

/-- Positive witness on `[Nontrivial ℤ]`: `ℤ` is almost finite étale over itself relative to
`classical ℤ`. -/
theorem isAlmostFiniteEtale_classical_int_self :
    (classical ℤ).IsAlmostFiniteEtale ℤ ℤ :=
  (isAlmostFiniteEtale_classical_iff ℤ ℤ ℤ).mpr ⟨inferInstance, inferInstance⟩

/-- Separation witness on `[Nontrivial ℚ]`: over `classical ℤ`, `ℚ` is almost étale (hence
unramified) over `ℤ`, yet is NOT almost finite étale over `ℤ`. -/
theorem isAlmostEtale_classical_int_rat_and_not_isAlmostFiniteEtale :
    (classical ℤ).IsAlmostEtale ℤ ℚ ∧ ¬ (classical ℤ).IsAlmostFiniteEtale ℤ ℚ := by
  refine ⟨(isAlmostEtale_classical_iff ℤ ℤ ℚ).mpr
      ⟨inferInstance, _root_.Algebra.isSeparableAlgebra_int_rat_and_not_finiteType.1⟩,
    fun hfe ↦ _root_.Algebra.isSeparableAlgebra_int_rat_and_not_finiteType.2 ?_⟩
  have hfe' := (isAlmostFiniteEtale_classical_iff ℤ ℤ ℚ).mp hfe
  have _ : _root_.Algebra.Etale ℤ ℚ := hfe'.2
  infer_instance

/-- Separation witness on `[Nontrivial ℤ[X]]`: `ℤ[X]` is flat over `ℤ`, yet is
NOT almost unramified over `classical ℤ`. -/
theorem flat_int_polynomial_and_not_isAlmostUnramified :
    _root_.Module.Flat ℤ ℤ[X] ∧ ¬ (classical ℤ).IsAlmostUnramified ℤ ℤ[X] :=
  ⟨inferInstance,
    mt (isAlmostUnramified_classical_iff ℤ ℤ ℤ[X]).mp
      (_root_.Algebra.not_isSeparableAlgebra_polynomial ℤ)⟩

end SeparationWitnesses

end TauCeti.Almost.BasicSetup
