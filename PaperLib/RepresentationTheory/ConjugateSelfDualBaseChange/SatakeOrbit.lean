module

public import PaperLib.RepresentationTheory.Reductive.Satake
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.NormNum

/-!
# Satake Parameter Weyl-Orbit Quotients, Character Rigidity, and Inverse $L$-Polynomials

This module builds the Weyl-orbit Satake parameter quotient, Satake character map, orbit
rigidity over integral domains, and Weyl-invariant Satake inverse $L$-polynomials directly on top
of the spherical Hecke algebra invariants `HeckeCosetModule.wInvariantSubalgebra`,
`HeckeCosetModule.wOrbitChar`, and `HeckeCosetModule.wOrbitAlgHom` from
`PaperLib.RepresentationTheory.Reductive.Satake`.

## Main declarations

* `ConjugateSelfDualBaseChange.satakeOrbitSetoid`, `ConjugateSelfDualBaseChange.SatakeOrbit`,
  `ConjugateSelfDualBaseChange.SatakeOrbit.mk`: the quotient `(Λ →* Sˣ) / W` of dual-torus
  characters modulo the contragredient `W`-action `HeckeCosetModule.wOrbitChar`.
* `ConjugateSelfDualBaseChange.satakeCharHom`: the Satake algebra-character map sending a
  `W`-orbit `SatakeOrbit W Λ S` to `wInvariantSubalgebra W R Λ →ₐ[R] S`.
* `ConjugateSelfDualBaseChange.wOrbitAlgHom_eq_iff`,
  `ConjugateSelfDualBaseChange.satakeCharHom_injective`: Weyl-orbit rigidity over any integral
  domain `k` proved via prime avoidance on `W`-norms in `MonoidAlgebra k Λ`.
* `ConjugateSelfDualBaseChange.satakeInvLPoly`,
  `ConjugateSelfDualBaseChange.satakeOrbitInvLPoly`: automorphic inverse $L$-polynomials
  $\prod_{i \in I} (1 - \chi(\mu_i) X) \in k[X]$ and their descent to `SatakeOrbit W Λ k`.
* `ConjugateSelfDualBaseChange.exists_nontrivial_satakeOrbit_and_separation`: concrete
  non-vacuity witness showing nontrivial `W`-orbit identification and character separation.

All results in this module are proved unconditionally from standard Lean axioms.
-/

public section

open Polynomial
open scoped BigOperators HeckeCosetModule

namespace ConjugateSelfDualBaseChange

/-! ### Section 1: Satake parameter Weyl-orbit quotient and character map -/

section QuotientAndCharHom

variable (W Λ S : Type*) [Group W] [Monoid Λ] [MulDistribMulAction W Λ]

/-- The `W`-orbit equivalence relation on dual-torus characters `Λ →* Sˣ` defined by
`∃ w : W, HeckeCosetModule.wOrbitChar w χ₁ = χ₂`. -/
def satakeOrbitSetoid [Monoid S] : Setoid (Λ →* Sˣ) where
  r χ₁ χ₂ := ∃ w : W, HeckeCosetModule.wOrbitChar w χ₁ = χ₂
  iseqv :=
    { refl χ := ⟨1, HeckeCosetModule.wOrbitChar_one χ⟩
      symm := fun ⟨w, hw⟩ ↦ ⟨w⁻¹, by
        rw [← hw, ← HeckeCosetModule.wOrbitChar_mul, inv_mul_cancel,
          HeckeCosetModule.wOrbitChar_one]⟩
      trans := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₂ * w₁, by
        rw [HeckeCosetModule.wOrbitChar_mul, hw₁, hw₂]⟩ }

/-- The Satake parameter quotient `(Λ →* Sˣ) / W` of dual-torus points modulo
`HeckeCosetModule.wOrbitChar`. -/
def SatakeOrbit [Monoid S] : Type _ := Quotient (satakeOrbitSetoid W Λ S)

namespace SatakeOrbit

variable {W Λ S}

/-- Quotient projection `(Λ →* Sˣ) → SatakeOrbit W Λ S`. -/
def mk [Monoid S] (χ : Λ →* Sˣ) : SatakeOrbit W Λ S :=
  Quotient.mk (satakeOrbitSetoid W Λ S) χ

/-- The trivial character `1 : Λ →* Sˣ` furnishes a canonical basepoint in
`SatakeOrbit W Λ S`. -/
instance instInhabited [Monoid S] : Inhabited (SatakeOrbit W Λ S) := ⟨mk 1⟩

@[simp, grind =]
theorem mk_eq_mk_iff [Monoid S] {χ₁ χ₂ : Λ →* Sˣ} :
    mk (W := W) χ₁ = mk (W := W) χ₂ ↔ ∃ w : W, HeckeCosetModule.wOrbitChar w χ₁ = χ₂ :=
  Quotient.eq

@[simp, grind =]
theorem mk_wOrbitChar [Monoid S] (w : W) (χ : Λ →* Sˣ) :
    mk (W := W) (HeckeCosetModule.wOrbitChar w χ) = mk (W := W) χ :=
  mk_eq_mk_iff.mpr ⟨w⁻¹, by
    rw [← HeckeCosetModule.wOrbitChar_mul, inv_mul_cancel, HeckeCosetModule.wOrbitChar_one]⟩

/-- Quotient induction principle for `SatakeOrbit W Λ S`. -/
theorem ind [Monoid S] {motive : SatakeOrbit W Λ S → Prop}
    (h : ∀ χ : Λ →* Sˣ, motive (mk χ)) (s : SatakeOrbit W Λ S) : motive s :=
  Quotient.ind h s

/-- The quotient projection `SatakeOrbit.mk` is surjective. -/
theorem surjective_mk [Monoid S] :
    Function.Surjective (mk : (Λ →* Sˣ) → SatakeOrbit W Λ S) :=
  Quotient.mk_surjective

end SatakeOrbit

variable {W Λ S}

/-- The Satake character map descending `HeckeCosetModule.wOrbitAlgHom R` from `Λ →* Sˣ` to
`SatakeOrbit W Λ S → (HeckeCosetModule.wInvariantSubalgebra W R Λ →ₐ[R] S)`. -/
noncomputable def satakeCharHom (R : Type*) [CommSemiring R] [Semiring S] [Algebra R S] :
    SatakeOrbit W Λ S → (HeckeCosetModule.wInvariantSubalgebra W R Λ →ₐ[R] S) :=
  Quotient.lift (s := satakeOrbitSetoid W Λ S) (fun χ ↦ HeckeCosetModule.wOrbitAlgHom R (W := W) χ)
    fun _ _ ⟨w, hw⟩ ↦ by
      rw [← hw, HeckeCosetModule.wOrbitAlgHom_wOrbitChar]

@[simp, grind =]
theorem satakeCharHom_mk (R : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
    (χ : Λ →* Sˣ) :
    satakeCharHom R (SatakeOrbit.mk (W := W) χ) =
      HeckeCosetModule.wOrbitAlgHom R (W := W) χ := (rfl)

end QuotientAndCharHom

/-! ### Section 2: Weyl-orbit rigidity over integral domains -/

section OrbitRigidity

private noncomputable def wNormMonoidAlgebra {W Λ k : Type*} [Group W] [Fintype W]
    [CommMonoid Λ] [MulDistribMulAction W Λ] [CommRing k] (x : MonoidAlgebra k Λ) :
    HeckeCosetModule.wInvariantSubalgebra W k Λ :=
  ⟨∏ w : W, MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) x, by
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_domCongr]
    intro u
    rw [map_prod]
    have hstep : ∀ w : W,
        MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ u)
          (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) x) =
        MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ (w * u⁻¹)⁻¹) x := fun w ↦ by
      have hhom :
          (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ u)).toAlgHom.comp
            (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹)).toAlgHom =
          (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ (w * u⁻¹)⁻¹)).toAlgHom := by
        refine MonoidAlgebra.algHom_ext (fun ν ↦ ?_) (AlgHom.ext fun _ ↦ by simp)
        simp [mul_inv_rev, mul_smul]
      exact AlgHom.congr_fun hhom x
    simp_rw [hstep]
    exact Equiv.prod_comp (Equiv.mulRight u⁻¹)
      (fun g : W ↦ MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ g⁻¹) x)⟩

variable {W Λ k : Type*} [Group W] [Finite W] [CommMonoid Λ] [MulDistribMulAction W Λ]
  [CommRing k] [IsDomain k]

/-- **Satake parameter Weyl-orbit rigidity**: over an integral domain `k`, for a finite group `W`
acting on a commutative monoid `Λ` by monoid automorphisms, two dual-torus characters
`χ₁, χ₂ : Λ →* kˣ` induce the same `k`-algebra homomorphism on
`HeckeCosetModule.wInvariantSubalgebra W k Λ` if and only if they lie in the same `W`-orbit. -/
theorem wOrbitAlgHom_eq_iff (χ₁ χ₂ : Λ →* kˣ) :
    HeckeCosetModule.wOrbitAlgHom k (W := W) χ₁ = HeckeCosetModule.wOrbitAlgHom k (W := W) χ₂ ↔
      ∃ w : W, HeckeCosetModule.wOrbitChar w χ₁ = χ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ by rw [← hw, HeckeCosetModule.wOrbitAlgHom_wOrbitChar]⟩
  cases nonempty_fintype W
  let liftChar : (Λ →* kˣ) → (MonoidAlgebra k Λ →ₐ[k] k) :=
    fun χ ↦ MonoidAlgebra.lift k k Λ ((Units.coeHom k).comp χ)
  let φ₁ : MonoidAlgebra k Λ →ₐ[k] k := liftChar χ₁
  let φ₂ : MonoidAlgebra k Λ →ₐ[k] k := liftChar χ₂
  let θ : W → (MonoidAlgebra k Λ →ₐ[k] k) :=
    fun w ↦ liftChar (HeckeCosetModule.wOrbitChar w χ₁)
  have hθ_eq : ∀ (w : W) (a : MonoidAlgebra k Λ),
      θ w a = φ₁ (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) a) := by
    intro w
    have hhom : θ w = φ₁.comp
        (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹)).toAlgHom := by
      refine MonoidAlgebra.algHom_ext (fun ν ↦ ?_) (AlgHom.ext fun _ ↦ by simp [θ, φ₁, liftChar])
      simp [θ, φ₁, liftChar]
    exact fun a ↦ AlgHom.congr_fun hhom a
  have hsub : (RingHom.ker φ₂.toRingHom : Set (MonoidAlgebra k Λ)) ⊆
      ⋃ w ∈ (Finset.univ : Finset W), (RingHom.ker (θ w).toRingHom : Set (MonoidAlgebra k Λ)) := by
    intro x hx
    rw [SetLike.mem_coe, RingHom.mem_ker] at hx
    let N := wNormMonoidAlgebra (W := W) x
    have hφ₂N : φ₂ N.1 = 0 := by
      change φ₂ (∏ w : W, MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) x) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : W)) ?_
      have h1 : MulDistribMulAction.toMulEquiv Λ (1 : W) = MulEquiv.refl Λ := by
        ext ν; simp
      simpa [h1, MonoidAlgebra.domCongr_refl] using hx
    have hφ₁N : φ₁ N.1 = 0 := by
      have hev : HeckeCosetModule.wOrbitAlgHom k (W := W) χ₁ N =
          HeckeCosetModule.wOrbitAlgHom k (W := W) χ₂ N :=
        AlgHom.congr_fun h N
      rw [HeckeCosetModule.wOrbitAlgHom_apply, HeckeCosetModule.wOrbitAlgHom_apply] at hev
      exact hev.trans hφ₂N
    have hprod : ∏ w : W, θ w x = 0 := by
      simp_rw [hθ_eq]
      rw [← map_prod]
      exact hφ₁N
    obtain ⟨w, -, hw0⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact Set.mem_biUnion (Finset.mem_univ w) (RingHom.mem_ker.mpr hw0)
  have hprime : ∀ w ∈ (Finset.univ : Finset W), w ≠ 1 → w ≠ 1 →
      (RingHom.ker (θ w).toRingHom).IsPrime :=
    fun w _ _ _ ↦ RingHom.ker_isPrime (θ w).toRingHom
  obtain ⟨w₀, -, hw₀⟩ := (Ideal.subset_union_prime (1 : W) (1 : W) hprime).mp hsub
  refine ⟨w₀, MonoidHom.ext fun ν ↦ Units.ext ?_⟩
  let y : MonoidAlgebra k Λ :=
    MonoidAlgebra.single ν 1 - algebraMap k (MonoidAlgebra k Λ) (χ₂ ν : k)
  have hy₂ : y ∈ RingHom.ker φ₂.toRingHom := by
    rw [RingHom.mem_ker]
    change φ₂ (MonoidAlgebra.single ν 1 - algebraMap k (MonoidAlgebra k Λ) (χ₂ ν : k)) = 0
    simp [φ₂, liftChar]
  have hy₁ : θ w₀ y = 0 := RingHom.mem_ker.mp (hw₀ hy₂)
  change (HeckeCosetModule.wOrbitChar w₀ χ₁ ν : k) = (χ₂ ν : k)
  have hcalc : θ w₀ y = (HeckeCosetModule.wOrbitChar w₀ χ₁ ν : k) - (χ₂ ν : k) := by
    simp [y, θ, liftChar]
  exact sub_eq_zero.mp (hcalc ▸ hy₁)

/-- **Injectivity of `satakeCharHom`** on `SatakeOrbit W Λ k` over any integral domain `k`. -/
theorem satakeCharHom_injective :
    Function.Injective
      (satakeCharHom k :
        SatakeOrbit W Λ k → (HeckeCosetModule.wInvariantSubalgebra W k Λ →ₐ[k] k)) := by
  refine SatakeOrbit.ind fun χ₁ ↦ SatakeOrbit.ind fun χ₂ h ↦ ?_
  exact SatakeOrbit.mk_eq_mk_iff.mpr ((wOrbitAlgHom_eq_iff (W := W) χ₁ χ₂).mp h)

end OrbitRigidity

/-! ### Section 3: Automorphic Satake inverse $L$-polynomials -/

section SatakeLPoly

/-- Automorphic Satake inverse $L$-polynomial
$P_{\mathrm{Sat}}(\chi, \mu; X) = \prod_{i \in I} (1 - \chi(\mu_i) X) \in k[X]$ attached to a
dual-torus character `χ : Λ →* kˣ` and a finite weight family `μ : I → Λ`. -/
noncomputable def satakeInvLPoly {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) : k[X] :=
  ∏ i : I, (1 - C (χ (μ i) : k) * X)

theorem satakeInvLPoly_def {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) :
    satakeInvLPoly χ μ = ∏ i : I, (1 - C (χ (μ i) : k) * X) := (rfl)

@[simp]
theorem satakeInvLPoly_empty {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I] [IsEmpty I]
    (χ : Λ →* kˣ) (μ : I → Λ) : satakeInvLPoly χ μ = 1 := by
  simp [satakeInvLPoly_def]

@[simp]
theorem eval_zero_satakeInvLPoly {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) : (satakeInvLPoly χ μ).eval 0 = 1 := by
  simp [satakeInvLPoly_def, eval_prod]

@[simp]
theorem coeff_satakeInvLPoly_zero {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) : (satakeInvLPoly χ μ).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_satakeInvLPoly]

/-- Weyl invariance of `satakeInvLPoly`: if `W` acts on `I` so that `μ (w • i) = w • μ i`,
then `satakeInvLPoly (wOrbitChar w χ) μ = satakeInvLPoly χ μ`. -/
theorem satakeInvLPoly_wOrbitChar {W Λ k I : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [CommRing k] [Fintype I] [MulAction W I] {μ : I → Λ}
    (hμ : ∀ (w : W) (i : I), μ (w • i) = w • μ i) (w : W) (χ : Λ →* kˣ) :
    satakeInvLPoly (HeckeCosetModule.wOrbitChar w χ) μ = satakeInvLPoly χ μ := by
  rw [satakeInvLPoly_def, satakeInvLPoly_def]
  have hterm : ∀ i : I,
      1 - C (HeckeCosetModule.wOrbitChar w χ (μ i) : k) * X =
        1 - C (χ (μ ((MulAction.toPerm w⁻¹) i)) : k) * X := fun i ↦ by
    rw [HeckeCosetModule.wOrbitChar_apply, MulAction.toPerm_apply, hμ w⁻¹ i]
  simp_rw [hterm]
  exact Equiv.prod_comp (MulAction.toPerm w⁻¹) fun j : I ↦ 1 - C (χ (μ j) : k) * X

/-- Descent of `satakeInvLPoly` along `SatakeOrbit.mk` for a `W`-equivariant weight family
`μ : I → Λ`. -/
noncomputable def satakeOrbitInvLPoly {W Λ k I : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [CommRing k] [Fintype I] [MulAction W I] {μ : I → Λ}
    (hμ : ∀ (w : W) (i : I), μ (w • i) = w • μ i) :
    SatakeOrbit W Λ k → k[X] :=
  Quotient.lift (s := satakeOrbitSetoid W Λ k) (fun χ ↦ satakeInvLPoly χ μ)
    fun _ _ ⟨w, hw⟩ ↦ by
      rw [← hw, satakeInvLPoly_wOrbitChar hμ]

@[simp, grind =]
theorem satakeOrbitInvLPoly_mk {W Λ k I : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [CommRing k] [Fintype I] [MulAction W I] {μ : I → Λ}
    (hμ : ∀ (w : W) (i : I), μ (w • i) = w • μ i) (χ : Λ →* kˣ) :
    satakeOrbitInvLPoly (W := W) hμ (SatakeOrbit.mk (W := W) χ) =
      satakeInvLPoly χ μ := (rfl)

end SatakeLPoly

/-! ### Section 4: Concrete non-vacuity witness -/

section ConcreteWitness

/-- **Concrete non-vacuity witness**: under the inversion action of `ℤˣ` on `Multiplicative ℤ`,
the characters `n ↦ 2^n` and `n ↦ 2^(-n)` are distinct yet represent the same `SatakeOrbit`,
whereas `n ↦ 3^n` represents a distinct `SatakeOrbit` separated by `satakeCharHom ℚ`. -/
theorem exists_nontrivial_satakeOrbit_and_separation :
    ∃ (_ : MulDistribMulAction ℤˣ (Multiplicative ℤ))
      (χ₁ χ₂ χ₃ : Multiplicative ℤ →* ℚˣ),
      χ₁ ≠ χ₂ ∧
      SatakeOrbit.mk (W := ℤˣ) χ₁ = SatakeOrbit.mk (W := ℤˣ) χ₂ ∧
      SatakeOrbit.mk (W := ℤˣ) χ₁ ≠ SatakeOrbit.mk (W := ℤˣ) χ₃ ∧
      satakeCharHom ℚ (SatakeOrbit.mk (W := ℤˣ) χ₁) ≠
        satakeCharHom ℚ (SatakeOrbit.mk (W := ℤˣ) χ₃) := by
  let instAct : MulDistribMulAction ℤˣ (Multiplicative ℤ) :=
    { smul u x := Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x)
      one_smul x := by change Multiplicative.ofAdd (1 * Multiplicative.toAdd x) = x; simp
      mul_smul u v x := by
        change Multiplicative.ofAdd (((u * v : ℤˣ) : ℤ) * Multiplicative.toAdd x) =
          Multiplicative.ofAdd ((u : ℤ) * ((v : ℤ) * Multiplicative.toAdd x))
        simp [mul_assoc]
      smul_one u := by change Multiplicative.ofAdd ((u : ℤ) * 0) = 1; simp
      smul_mul u x y := by
        change Multiplicative.ofAdd ((u : ℤ) * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x +
            (u : ℤ) * Multiplicative.toAdd y)
        rw [mul_add] }
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by decide)
  let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by decide)
  let χ₁ : Multiplicative ℤ →* ℚˣ :=
    { toFun x := u2 ^ Multiplicative.toAdd x
      map_one' := by simp
      map_mul' x y := by simp [zpow_add] }
  let χ₂ : Multiplicative ℤ →* ℚˣ :=
    { toFun x := u2 ^ (-Multiplicative.toAdd x)
      map_one' := by simp
      map_mul' x y := by
        simp only [toAdd_mul, neg_add, zpow_add] }
  let χ₃ : Multiplicative ℤ →* ℚˣ :=
    { toFun x := u3 ^ Multiplicative.toAdd x
      map_one' := by simp
      map_mul' x y := by simp [zpow_add] }
  have h12_ne : χ₁ ≠ χ₂ := by
    intro hEq
    have hval := congrArg (fun f : Multiplicative ℤ →* ℚˣ ↦ (f (Multiplicative.ofAdd 1) : ℚ)) hEq
    have hnum : (2 : ℚ) = (2 : ℚ)⁻¹ := by
      simpa [χ₁, χ₂, u2] using hval
    norm_num at hnum
  have h12_orb : SatakeOrbit.mk (W := ℤˣ) χ₁ = SatakeOrbit.mk (W := ℤˣ) χ₂ := by
    rw [SatakeOrbit.mk_eq_mk_iff]
    refine ⟨-1, MonoidHom.ext fun x ↦ ?_⟩
    rw [HeckeCosetModule.wOrbitChar_apply]
    change u2 ^ ((-1 : ℤ) * Multiplicative.toAdd x) = u2 ^ (-Multiplicative.toAdd x)
    simp
  have h13_ne : SatakeOrbit.mk (W := ℤˣ) χ₁ ≠ SatakeOrbit.mk (W := ℤˣ) χ₃ := by
    rw [ne_eq, SatakeOrbit.mk_eq_mk_iff]
    rintro ⟨w, hw⟩
    have hval := congrArg (fun f : Multiplicative ℤ →* ℚˣ ↦ (f (Multiplicative.ofAdd 1) : ℚ)) hw
    rw [HeckeCosetModule.wOrbitChar_apply] at hval
    rcases Int.units_eq_one_or w with rfl | rfl
    · simp [χ₁, χ₃, u2, u3] at hval
    · have hact : ((-1 : ℤˣ)⁻¹ • Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (-1 : ℤ) := by
        change Multiplicative.ofAdd (((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)) * (1 : ℤ)) =
          Multiplicative.ofAdd (-1 : ℤ)
        simp
      rw [hact] at hval
      have hnum : (2 : ℚ)⁻¹ = 3 := by simpa [χ₁, χ₃, u2, u3] using hval
      norm_num at hnum
  have : Finite ℤˣ := Finite.of_surjective (fun b : Bool ↦ if b then (1 : ℤˣ) else -1) fun w ↦ by
    rcases Int.units_eq_one_or w with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have h13_char : satakeCharHom ℚ (SatakeOrbit.mk (W := ℤˣ) χ₁) ≠
      satakeCharHom ℚ (SatakeOrbit.mk (W := ℤˣ) χ₃) :=
    fun hEq ↦ h13_ne (satakeCharHom_injective hEq)
  exact ⟨instAct, χ₁, χ₂, χ₃, h12_ne, h12_orb, h13_ne, h13_char⟩

end ConcreteWitness

end ConjugateSelfDualBaseChange
