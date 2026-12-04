module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic

import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Integer-Power Cyclotomic Characters, Tate Twists, and Elliptic and Rational Bridges

This module develops integer-power $A$-valued $p$-adic cyclotomic characters and $n$-th Tate twists
($n \in \mathbb{Z}$) of linear and jointly continuous representations of the absolute Galois group
$G_K = \mathrm{Gal}(\overline{K} / K)$ over an arbitrary commutative $\mathbb{Z}_p$-algebra $A$,
building directly on Layer 2's `TauCeti.localCyclotomicCharacter`, `Representation.charTwist`,
`TauCeti.ContinuousRep`, `TauCeti.GaloisLattice.IntegralModel`, and
`TauCeti.det_tateModuleGaloisRepresentation`.

## Main declarations

- `TauCeti.cyclotomicCharacterPow`, `TauCeti.continuousCyclotomicCharacterPow`: $n$-th $A$-valued
  $p$-adic cyclotomic characters $\chi_{p, K, A}^{(n)} : G_K \to A^\times$ ($n \in \mathbb{Z}$).
- `Representation.tateTwist`, `Representation.tateLine`, `TauCeti.ContinuousRep.tateTwist`:
  algebraic and jointly continuous $n$-th Tate twists $\rho(n)$ and Tate lines $A(n)$.
- `Representation.IntertwiningMap.tateTwistEquiv`, `Representation.Equiv.tateTwist`,
  `TauCeti.ContinuousRep.Iso.tateTwist`, `Representation.baseChange_tateTwist`,
  `Representation.tateTwist_comp_map`: additive twist laws, intertwining invariance, scalar
  extension, and field-embedding naturality.
- `Representation.trace_tateTwist_apply`, `Representation.det_tateTwist_apply`,
  `Representation.tateTwistTprodEquiv`, `Representation.tateTwistLinHomEquiv`,
  `Representation.tateTwistDualEquiv`, `Representation.subrepresentationTateTwistOrderIso`,
  `Representation.isIrreducible_tateTwist_iff`,
  `TauCeti.GaloisLattice.IntegralModel.tateTwistOrderIso`: trace, determinant, monoidal,
  contragredient, subrepresentation, irreducibility, and integral-model laws.
- `TauCeti.det_tateTwist_tateModuleGaloisRepresentation`,
  `TauCeti.det_dual_tateModuleGaloisRepresentation`,
  `TauCeti.localCyclotomicCharacter_eq_one_of_isAlgClosed`,
  `Representation.nonempty_equiv_tateLine_rat_padicInt_iff`,
  `Representation.nonempty_equiv_tateLine_rat_padic_iff`: elliptic Tate-module determinants,
  algebraically closed collapse, and exact separation over $\mathbb{Q}$.
-/

public section

open scoped TensorProduct WeierstrassCurve

/-! ### 1. Integer-Power Cyclotomic Characters -/

namespace TauCeti

section CyclotomicPow

variable (p : ℕ) [Fact p.Prime] (K A : Type*) [Field K] [CommRing A] [Algebra ℤ_[p] A]

/-- The $n$-th $A$-valued $p$-adic cyclotomic character $\chi_{p, K, A}^{(n)} : G_K \to A^\times$
for $n \in \mathbb{Z}$, sending $\sigma \in G_K$ to $\iota_A^\times(\chi_{p, K}(\sigma)^n)$. -/
noncomputable def cyclotomicCharacterPow (n : ℤ) : Field.absoluteGaloisGroup K →* Aˣ :=
  (Units.map (algebraMap ℤ_[p] A).toMonoidHom).comp (localCyclotomicCharacter p K ^ n)

/-- Definitional expansion of `TauCeti.cyclotomicCharacterPow`. -/
theorem cyclotomicCharacterPow_def (n : ℤ) :
    cyclotomicCharacterPow p K A n =
      (Units.map (algebraMap ℤ_[p] A).toMonoidHom).comp (localCyclotomicCharacter p K ^ n) := (rfl)

/-- Evaluation of `TauCeti.cyclotomicCharacterPow p K A n` at `σ : G_K` in `Aˣ`. -/
@[simp, grind =] theorem cyclotomicCharacterPow_apply (n : ℤ) (σ : Field.absoluteGaloisGroup K) :
    cyclotomicCharacterPow p K A n σ =
      Units.map (algebraMap ℤ_[p] A).toMonoidHom (localCyclotomicCharacter p K σ ^ n) := (rfl)

/-- Underlying scalar value of `TauCeti.cyclotomicCharacterPow p K A n σ` in `A`.
Not `@[simp]` because `TauCeti.cyclotomicCharacterPow_apply` simplifies the inner call. -/
@[grind =] theorem coe_cyclotomicCharacterPow_apply (n : ℤ) (σ : Field.absoluteGaloisGroup K) :
    (cyclotomicCharacterPow p K A n σ : A) =
      algebraMap ℤ_[p] A ((localCyclotomicCharacter p K σ ^ n : ℤ_[p]ˣ) : ℤ_[p]) := (rfl)

/-- The $0$-th $A$-valued cyclotomic character is trivial: $\chi_{p, K, A}^{(0)} = 1$. -/
@[simp, grind =] theorem cyclotomicCharacterPow_zero : cyclotomicCharacterPow p K A 0 = 1 := by
  ext σ; simp

/-- The $1$-st $A$-valued cyclotomic character is $\iota_A^\times \circ \chi_{p, K}$. -/
theorem cyclotomicCharacterPow_one :
    cyclotomicCharacterPow p K A 1 =
      (Units.map (algebraMap ℤ_[p] A).toMonoidHom).comp (localCyclotomicCharacter p K) := by
  ext σ; simp

/-- Exponent addition law $\chi_{p, K, A}^{(m + n)} = \chi_{p, K, A}^{(m)} \cdot
\chi_{p, K, A}^{(n)}$. -/
theorem cyclotomicCharacterPow_add (m n : ℤ) :
    cyclotomicCharacterPow p K A (m + n) =
      cyclotomicCharacterPow p K A m * cyclotomicCharacterPow p K A n := by
  ext σ; simp [zpow_add]

/-- Exponent negation law $\chi_{p, K, A}^{(-n)} = (\chi_{p, K, A}^{(n)})^{-1}$. -/
theorem cyclotomicCharacterPow_neg (n : ℤ) :
    cyclotomicCharacterPow p K A (-n) = (cyclotomicCharacterPow p K A n)⁻¹ := by
  ext σ; simp

/-- Exponent subtraction law $\chi_{p, K, A}^{(m - n)} = \chi_{p, K, A}^{(m)} /
\chi_{p, K, A}^{(n)}$. -/
theorem cyclotomicCharacterPow_sub (m n : ℤ) :
    cyclotomicCharacterPow p K A (m - n) =
      cyclotomicCharacterPow p K A m / cyclotomicCharacterPow p K A n := by
  ext σ; simp [zpow_sub, div_eq_mul_inv]

/-- Exponent multiplication law $\chi_{p, K, A}^{(m \cdot n)} = (\chi_{p, K, A}^{(m)})^n$. -/
theorem cyclotomicCharacterPow_mul (m n : ℤ) :
    cyclotomicCharacterPow p K A (m * n) = cyclotomicCharacterPow p K A m ^ n := by
  ext σ; simp [zpow_mul]

/-- Scalar-level compatibility of `TauCeti.cyclotomicCharacterPow` along a $\mathbb{Z}_p$-algebra
tower $\mathbb{Z}_p \to A \to B$. -/
theorem algebraMap_coe_cyclotomicCharacterPow_apply (B : Type*) [CommRing B] [Algebra ℤ_[p] B]
    [Algebra A B] [IsScalarTower ℤ_[p] A B] (n : ℤ) (σ : Field.absoluteGaloisGroup K) :
    algebraMap A B (cyclotomicCharacterPow p K A n σ : A) =
      (cyclotomicCharacterPow p K B n σ : B) := by
  rw [coe_cyclotomicCharacterPow_apply, coe_cyclotomicCharacterPow_apply,
    ← IsScalarTower.algebraMap_apply ℤ_[p] A B]

end CyclotomicPow

section CyclotomicPowMap

variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L]
  (A : Type*) [CommRing A] [Algebra ℤ_[p] A]

/-- Pointwise naturality of `TauCeti.cyclotomicCharacterPow` along $\psi : K \to L$. -/
theorem cyclotomicCharacterPow_map (ψ : K →+* L) (n : ℤ) (τ : Field.absoluteGaloisGroup L) :
    cyclotomicCharacterPow p K A n (Field.absoluteGaloisGroup.map ψ τ) =
      cyclotomicCharacterPow p L A n τ := by
  rw [cyclotomicCharacterPow_apply, cyclotomicCharacterPow_apply,
    localCyclotomicCharacter_map p ψ τ]

/-- Homomorphism-level naturality of `TauCeti.cyclotomicCharacterPow` along $\psi : K \to L$. -/
@[simp, grind =] theorem cyclotomicCharacterPow_comp_map (ψ : K →+* L) (n : ℤ) :
    (cyclotomicCharacterPow p K A n).comp (Field.absoluteGaloisGroup.map ψ) =
      cyclotomicCharacterPow p L A n :=
  MonoidHom.ext (cyclotomicCharacterPow_map p A ψ n)

end CyclotomicPowMap

section CyclotomicPowContinuous

variable (p : ℕ) [Fact p.Prime] (K A : Type*) [Field K] [CommRing A] [Algebra ℤ_[p] A]
  [TopologicalSpace A]

/-- Continuity of $\chi_{p, K, A}^{(n)} : G_K \to A^\times$ when $\iota_A : \mathbb{Z}_p \to A$ is
continuous. -/
theorem continuous_cyclotomicCharacterPow (hc : Continuous (algebraMap ℤ_[p] A)) (n : ℤ) :
    Continuous (cyclotomicCharacterPow p K A n) :=
  (Continuous.units_map (algebraMap ℤ_[p] A).toMonoidHom hc).comp
    ((continuous_zpow n).comp (localCyclotomicCharacter_continuous p K))

/-- Bundled continuous $n$-th $A$-valued $p$-adic cyclotomic character $G_K \to_{\mathrm{t}*}
A^\times$. -/
noncomputable def continuousCyclotomicCharacterPow (hc : Continuous (algebraMap ℤ_[p] A))
    (n : ℤ) : Field.absoluteGaloisGroup K →ₜ* Aˣ :=
  ⟨cyclotomicCharacterPow p K A n, continuous_cyclotomicCharacterPow p K A hc n⟩

/-- Definitional expansion of `TauCeti.continuousCyclotomicCharacterPow`. -/
theorem continuousCyclotomicCharacterPow_def (hc : Continuous (algebraMap ℤ_[p] A)) (n : ℤ) :
    continuousCyclotomicCharacterPow p K A hc n =
      ⟨cyclotomicCharacterPow p K A n, continuous_cyclotomicCharacterPow p K A hc n⟩ := (rfl)

/-- Evaluation of `TauCeti.continuousCyclotomicCharacterPow` coincides with
`TauCeti.cyclotomicCharacterPow`. -/
@[simp, grind =] theorem continuousCyclotomicCharacterPow_apply
    (hc : Continuous (algebraMap ℤ_[p] A)) (n : ℤ) (σ : Field.absoluteGaloisGroup K) :
    continuousCyclotomicCharacterPow p K A hc n σ = cyclotomicCharacterPow p K A n σ := (rfl)

end CyclotomicPowContinuous

end TauCeti

/-! ### 2. Algebraic and Jointly Continuous Tate Twists and Functorial Laws -/

namespace Representation

section AlgebraicTateTwist

variable (p : ℕ) [Fact p.Prime] {K A V : Type*} [Field K] [CommRing A] [Algebra ℤ_[p] A]
  [AddCommMonoid V] [Module A V]

/-- The $n$-th Tate twist $\rho(n)$ ($n \in \mathbb{Z}$) of an $A$-linear representation $\rho$ of
$G_K$ on $V$, rescaling $\rho(\sigma)$ by $\chi_{p, K, A}^{(n)}(\sigma)$. -/
noncomputable def tateTwist (n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    Representation A (Field.absoluteGaloisGroup K) V :=
  Representation.charTwist (TauCeti.cyclotomicCharacterPow p K A n) ρ

/-- Definitional identification of `Representation.tateTwist` with `Representation.charTwist`. -/
theorem tateTwist_def (n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    ρ.tateTwist p n = Representation.charTwist (TauCeti.cyclotomicCharacterPow p K A n) ρ := (rfl)

/-- Operator action of `ρ.tateTwist p n` at `σ : G_K` as scalar rescaling of `ρ σ`. -/
@[simp, grind =] theorem tateTwist_apply (n : ℤ)
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) (σ : Field.absoluteGaloisGroup K) :
    ρ.tateTwist p n σ = (TauCeti.cyclotomicCharacterPow p K A n σ : A) • ρ σ := by
  rw [tateTwist_def, Representation.charTwist_apply]

/-- Pointwise evaluation of `Representation.tateTwist` on $v \in V$. -/
theorem tateTwist_apply_apply (n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V)
    (σ : Field.absoluteGaloisGroup K) (v : V) :
    ρ.tateTwist p n σ v = (TauCeti.cyclotomicCharacterPow p K A n σ : A) • ρ σ v := by
  rw [tateTwist_def, Representation.charTwist_apply_apply]

/-- Zero-twist identity $\rho(0) = \rho$. -/
@[simp, grind =] theorem tateTwist_zero (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    ρ.tateTwist p 0 = ρ := by
  rw [tateTwist_def, TauCeti.cyclotomicCharacterPow_zero, Representation.charTwist_one]

/-- Iterated Tate twists add their exponents: $(\rho(m))(n) = \rho(m + n)$. -/
theorem tateTwist_tateTwist (m n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    (ρ.tateTwist p m).tateTwist p n = ρ.tateTwist p (m + n) := by
  rw [tateTwist_def, tateTwist_def, tateTwist_def, Representation.charTwist_charTwist,
    ← TauCeti.cyclotomicCharacterPow_add, add_comm]

/-- Inverse-twist cancellation $(\rho(n))(-n) = \rho$. -/
@[simp, grind =] theorem tateTwist_neg_cancel (n : ℤ)
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    (ρ.tateTwist p n).tateTwist p (-n) = ρ := by
  rw [tateTwist_tateTwist, add_neg_cancel, tateTwist_zero]

end AlgebraicTateTwist

section TateLine

variable (p : ℕ) [Fact p.Prime] (K A : Type*) [Field K] [CommRing A] [Algebra ℤ_[p] A]

/-- The rank-one $n$-th Tate line $A(n) := \mathbf{1}_A(n)$ on $A$. -/
noncomputable def tateLine (n : ℤ) : Representation A (Field.absoluteGaloisGroup K) A :=
  (Representation.trivial A (Field.absoluteGaloisGroup K) A).tateTwist p n

/-- Definitional expansion of `Representation.tateLine` as the $n$-th twist of the trivial line. -/
theorem tateLine_def (n : ℤ) :
    tateLine p K A n = (Representation.trivial A (Field.absoluteGaloisGroup K) A).tateTwist p n :=
  (rfl)

/-- Identification of `Representation.tateLine` with `Representation.ofLinearCharacter`. -/
theorem tateLine_eq_ofLinearCharacter (n : ℤ) :
    tateLine p K A n =
      Representation.ofLinearCharacter (TauCeti.cyclotomicCharacterPow p K A n) := by
  rw [tateLine_def, tateTwist_def, Representation.charTwist_trivial]

/-- Evaluation of `tateLine p K A n` on `σ : G_K` and `a : A`. -/
@[simp, grind =] theorem tateLine_apply (n : ℤ) (σ : Field.absoluteGaloisGroup K) (a : A) :
    tateLine p K A n σ a = (TauCeti.cyclotomicCharacterPow p K A n σ : A) * a := by
  rw [tateLine_eq_ofLinearCharacter, Representation.ofLinearCharacter_apply]

end TateLine

section IntertwiningAndEquiv

variable (p : ℕ) [Fact p.Prime] {K A V₁ V₂ : Type*} [Field K] [CommRing A] [Algebra ℤ_[p] A]
  [AddCommMonoid V₁] [Module A V₁] [AddCommMonoid V₂] [Module A V₂]

private theorem isIntertwiningMap_tateTwist_of_isIntertwiningMap (n : ℤ)
    {ρ₁ : Representation A (Field.absoluteGaloisGroup K) V₁}
    {ρ₂ : Representation A (Field.absoluteGaloisGroup K) V₂} {f : V₁ →ₗ[A] V₂}
    (hf : ρ₁.IsIntertwiningMap ρ₂ f) :
    (ρ₁.tateTwist p n).IsIntertwiningMap (ρ₂.tateTwist p n) f :=
  ⟨fun σ v ↦ by rw [tateTwist_apply_apply, tateTwist_apply_apply, map_smul, hf.isIntertwining σ v]⟩

/-- An $A$-linear map $f : V_1 \to V_2$ intertwines $\rho_1(n)$ and $\rho_2(n)$ if and only if $f$
intertwines $\rho_1$ and $\rho_2$. -/
@[simp, grind =] theorem isIntertwiningMap_tateTwist_iff (n : ℤ)
    (ρ₁ : Representation A (Field.absoluteGaloisGroup K) V₁)
    (ρ₂ : Representation A (Field.absoluteGaloisGroup K) V₂) (f : V₁ →ₗ[A] V₂) :
    (ρ₁.tateTwist p n).IsIntertwiningMap (ρ₂.tateTwist p n) f ↔ ρ₁.IsIntertwiningMap ρ₂ f := by
  refine ⟨fun h ↦ ?_, isIntertwiningMap_tateTwist_of_isIntertwiningMap p n⟩
  have h' := isIntertwiningMap_tateTwist_of_isIntertwiningMap p (-n) h
  rwa [tateTwist_neg_cancel, tateTwist_neg_cancel] at h'

section ImplicitReps

variable (n : ℤ) {ρ₁ : Representation A (Field.absoluteGaloisGroup K) V₁}
  {ρ₂ : Representation A (Field.absoluteGaloisGroup K) V₂}

/-- Transport an intertwining map $f : \rho_1 \to \rho_2$ to $\rho_1(n) \to \rho_2(n)$ with the
same underlying linear map. -/
noncomputable def IntertwiningMap.tateTwist (f : IntertwiningMap ρ₁ ρ₂) :
    IntertwiningMap (ρ₁.tateTwist p n) (ρ₂.tateTwist p n) :=
  f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (isIntertwiningMap_tateTwist_of_isIntertwiningMap p n ⟨f.isIntertwining⟩).isIntertwining

/-- The underlying linear map of `f.tateTwist p n` is `f.toLinearMap`. -/
@[simp, grind =] theorem IntertwiningMap.toLinearMap_tateTwist (f : IntertwiningMap ρ₁ ρ₂) :
    (f.tateTwist p n).toLinearMap = f.toLinearMap := (rfl)

/-- Pointwise evaluation of `f.tateTwist p n` agrees with `f`. -/
@[simp, grind =] theorem IntertwiningMap.tateTwist_apply (f : IntertwiningMap ρ₁ ρ₂) (v : V₁) :
    f.tateTwist p n v = f v := (rfl)

/-- Transport an equivariant linear equivalence $e : \rho_1 \simeq \rho_2$ to
$\rho_1(n) \simeq \rho_2(n)$ via the same underlying `LinearEquiv`. -/
noncomputable def Equiv.tateTwist (e : ρ₁.Equiv ρ₂) :
    (ρ₁.tateTwist p n).Equiv (ρ₂.tateTwist p n) :=
  Equiv.mk e.toLinearEquiv fun σ ↦ LinearMap.ext fun v ↦
    (isIntertwiningMap_tateTwist_of_isIntertwiningMap p n
      ⟨e.toIntertwiningMap.isIntertwining⟩).isIntertwining σ v

/-- Underlying `LinearEquiv` characterization of `Representation.Equiv.tateTwist`. -/
theorem Equiv.toLinearEquiv_tateTwist (e : ρ₁.Equiv ρ₂) :
    (e.tateTwist p n).toLinearEquiv = e.toLinearEquiv := (rfl)

/-- Forward evaluation of `e.tateTwist p n` agrees with `e`. -/
@[simp, grind =] theorem Equiv.tateTwist_apply (e : ρ₁.Equiv ρ₂) (v : V₁) :
    e.tateTwist p n v = e v := (rfl)

/-- Inverse evaluation of `(e.tateTwist p n).symm` agrees with `e.symm`. -/
@[simp, grind =] theorem Equiv.tateTwist_symm_apply (e : ρ₁.Equiv ρ₂) (v : V₂) :
    (e.tateTwist p n).symm v = e.symm v := (rfl)

end ImplicitReps

variable (n : ℤ) (ρ₁ : Representation A (Field.absoluteGaloisGroup K) V₁)
  (ρ₂ : Representation A (Field.absoluteGaloisGroup K) V₂)

/-- Canonical $A$-linear isomorphism
$\mathrm{Hom}_{A[G_K]}(\rho_1(n), \rho_2(n)) \simeq_A \mathrm{Hom}_{A[G_K]}(\rho_1, \rho_2)$
acting as the identity on underlying linear maps. -/
noncomputable def IntertwiningMap.tateTwistEquiv :
    IntertwiningMap (ρ₁.tateTwist p n) (ρ₂.tateTwist p n) ≃ₗ[A] IntertwiningMap ρ₁ ρ₂ where
  toFun f := f.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂
    ((isIntertwiningMap_tateTwist_iff p n ρ₁ ρ₂ f.toLinearMap).mp ⟨f.isIntertwining⟩).isIntertwining
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := f.tateTwist p n
  left_inv _ := IntertwiningMap.ext rfl
  right_inv _ := IntertwiningMap.ext rfl

/-- Pointwise evaluation of `IntertwiningMap.tateTwistEquiv` acts as the identity on vectors. -/
@[simp, grind =] theorem IntertwiningMap.tateTwistEquiv_apply
    (f : IntertwiningMap (ρ₁.tateTwist p n) (ρ₂.tateTwist p n)) (v : V₁) :
    IntertwiningMap.tateTwistEquiv p n ρ₁ ρ₂ f v = f v := (rfl)

/-- The inverse of `IntertwiningMap.tateTwistEquiv` sends `f` to `f.tateTwist p n`. -/
@[simp, grind =] theorem IntertwiningMap.tateTwistEquiv_symm_apply (f : IntertwiningMap ρ₁ ρ₂) :
    (IntertwiningMap.tateTwistEquiv p n ρ₁ ρ₂).symm f = f.tateTwist p n := (rfl)

/-- Two $A$-representations of $G_K$ have isomorphic $n$-th Tate twists iff they are isomorphic. -/
@[simp, grind =] theorem nonempty_equiv_tateTwist_iff :
    Nonempty ((ρ₁.tateTwist p n).Equiv (ρ₂.tateTwist p n)) ↔ Nonempty (ρ₁.Equiv ρ₂) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨e.tateTwist p n⟩⟩
  have he := e.tateTwist p (-n)
  rw [tateTwist_neg_cancel, tateTwist_neg_cancel] at he
  exact ⟨he⟩

/-- Symmetric orientation $\rho_1 \simeq \rho_2 \iff \rho_1(n) \simeq \rho_2(n)$. -/
theorem nonempty_equiv_iff_tateTwist :
    Nonempty (ρ₁.Equiv ρ₂) ↔ Nonempty ((ρ₁.tateTwist p n).Equiv (ρ₂.tateTwist p n)) :=
  (nonempty_equiv_tateTwist_iff p n ρ₁ ρ₂).symm

end IntertwiningAndEquiv

section BaseChangeAndNaturality

variable (p : ℕ) [Fact p.Prime] {K L A : Type*} [Field K] [Field L]
  [CommRing A] [Algebra ℤ_[p] A]

/-- Extension of scalars along a commutative $\mathbb{Z}_p$-algebra tower
$\mathbb{Z}_p \to A \to B$ commutes strictly with Tate twisting:
$B \otimes_A (\rho(n)) = (B \otimes_A \rho)(n)$. -/
theorem baseChange_tateTwist (B : Type*) [CommRing B] [Algebra ℤ_[p] B] [Algebra A B]
    [IsScalarTower ℤ_[p] A B] {V : Type*} [AddCommMonoid V] [Module A V]
    (n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    (ρ.tateTwist p n).baseChange B = (ρ.baseChange B).tateTwist p n := by
  ext σ x
  rw [Representation.baseChange_apply, tateTwist_apply, LinearMap.baseChange_smul,
    tateTwist_apply, Representation.baseChange_apply,
    ← TauCeti.algebraMap_coe_cyclotomicCharacterPow_apply p K A B n σ,
    IsScalarTower.algebraMap_smul]

/-- Restriction along the Galois group homomorphism induced by a field embedding $\psi : K \to L$
commutes strictly with Tate twisting: $\psi^*(\rho(n)) = (\psi^* \rho)(n)$. -/
theorem tateTwist_comp_map {V : Type*} [AddCommMonoid V] [Module A V] (ψ : K →+* L) (n : ℤ)
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    (ρ.tateTwist p n).comp (Field.absoluteGaloisGroup.map ψ).toMonoidHom =
      Representation.tateTwist p n (ρ.comp (Field.absoluteGaloisGroup.map ψ).toMonoidHom) := by
  ext τ v
  simp only [MonoidHom.comp_apply, tateTwist_apply_apply]
  exact congrArg (· • _) (congrArg Units.val (TauCeti.cyclotomicCharacterPow_map p A ψ n τ))

end BaseChangeAndNaturality

end Representation

namespace TauCeti.ContinuousRep

section ContinuousTateTwist

variable (p : ℕ) [Fact p.Prime] {K A V : Type*} [Field K] [CommRing A] [Algebra ℤ_[p] A]
  [TopologicalSpace A] [AddCommMonoid V] [Module A V] [TopologicalSpace V] [ContinuousSMul A V]
  (hc : Continuous (algebraMap ℤ_[p] A))

/-- Jointly continuous $n$-th Tate twist $\rho(n)$ of a jointly continuous representation
$\rho : G_K \to \mathrm{Aut}_A(V)$ when $\iota_A : \mathbb{Z}_p \to A$ and $A \times V \to V$ are
continuous. -/
noncomputable def tateTwist (n : ℤ) (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V) :
    ContinuousRep (Field.absoluteGaloisGroup K) A V where
  toRepresentation := ρ.toRepresentation.tateTwist p n
  continuous_action := by
    have hχ : Continuous fun q : Field.absoluteGaloisGroup K × V ↦
        (TauCeti.cyclotomicCharacterPow p K A n q.1 : A) :=
      (Units.continuous_val.comp (TauCeti.continuous_cyclotomicCharacterPow p K A hc n)).comp
        continuous_fst
    exact (hχ.smul ρ.continuous_action).congr fun q ↦
      (Representation.tateTwist_apply_apply p n ρ.toRepresentation q.1 q.2).symm

/-- The underlying algebraic representation of `ρ.tateTwist p hc n` is
`ρ.toRepresentation.tateTwist p n`. -/
@[simp, grind =] theorem toRepresentation_tateTwist (n : ℤ)
    (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V) :
    (ρ.tateTwist p hc n).toRepresentation = ρ.toRepresentation.tateTwist p n := (rfl)

/-- Definitional characterization of `TauCeti.ContinuousRep.tateTwist` on operators. -/
theorem tateTwist_def (n : ℤ) (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V) :
    (ρ.tateTwist p hc n : Field.absoluteGaloisGroup K → (V →ₗ[A] V)) =
      ρ.toRepresentation.tateTwist p n := (rfl)

/-- Operator action of `ρ.tateTwist p hc n` at `σ : G_K` as scalar rescaling of `ρ σ`. -/
@[simp, grind =] theorem tateTwist_apply (n : ℤ)
    (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V) (σ : Field.absoluteGaloisGroup K) :
    ρ.tateTwist p hc n σ = (TauCeti.cyclotomicCharacterPow p K A n σ : A) • ρ σ := by
  change (ρ.tateTwist p hc n).toRepresentation σ = _
  rw [toRepresentation_tateTwist, Representation.tateTwist_apply, coe_toRepresentation]

/-- Pointwise evaluation of `TauCeti.ContinuousRep.tateTwist` on $v \in V$. -/
theorem tateTwist_apply_apply (n : ℤ) (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V)
    (σ : Field.absoluteGaloisGroup K) (v : V) :
    ρ.tateTwist p hc n σ v = (TauCeti.cyclotomicCharacterPow p K A n σ : A) • ρ σ v := by
  rw [tateTwist_apply, LinearMap.smul_apply]

/-- Zero-twist identity $\rho(0) = \rho$ on jointly continuous representations. -/
@[simp, grind =] theorem tateTwist_zero (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V) :
    ρ.tateTwist p hc 0 = ρ := by
  apply DFunLike.coe_injective
  change ⇑(ρ.tateTwist p hc 0).toRepresentation = ⇑ρ.toRepresentation
  rw [toRepresentation_tateTwist, Representation.tateTwist_zero]

/-- Iterated jointly continuous Tate twists add their exponents: $(\rho(m))(n) = \rho(m + n)$. -/
theorem tateTwist_tateTwist (m n : ℤ) (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V) :
    (ρ.tateTwist p hc m).tateTwist p hc n = ρ.tateTwist p hc (m + n) := by
  apply DFunLike.coe_injective
  change ⇑((ρ.tateTwist p hc m).tateTwist p hc n).toRepresentation =
    ⇑(ρ.tateTwist p hc (m + n)).toRepresentation
  rw [toRepresentation_tateTwist, toRepresentation_tateTwist, toRepresentation_tateTwist,
    Representation.tateTwist_tateTwist]

/-- Inverse-twist cancellation $(\rho(n))(-n) = \rho$ on jointly continuous representations. -/
@[simp, grind =] theorem tateTwist_neg_cancel (n : ℤ)
    (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A V) :
    (ρ.tateTwist p hc n).tateTwist p hc (-n) = ρ := by
  rw [tateTwist_tateTwist, add_neg_cancel, tateTwist_zero]

end ContinuousTateTwist

section ContinuousIso

variable (p : ℕ) [Fact p.Prime] {K A V W : Type*} [Field K] [CommRing A] [Algebra ℤ_[p] A]
  [TopologicalSpace A] [AddCommMonoid V] [Module A V] [TopologicalSpace V] [ContinuousSMul A V]
  [AddCommMonoid W] [Module A W] [TopologicalSpace W] [ContinuousSMul A W]
  (hc : Continuous (algebraMap ℤ_[p] A)) (n : ℤ)

/-- Transport an isomorphism of jointly continuous representations $e : \rho_1 \simeq \rho_2$ to
$\rho_1(n) \simeq \rho_2(n)$ with the same underlying continuous linear equivalence. -/
noncomputable def Iso.tateTwist {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup K) A V}
    {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup K) A W} (e : ρ₁.Iso ρ₂) :
    (ρ₁.tateTwist p hc n).Iso (ρ₂.tateTwist p hc n) where
  toRepresentationEquiv := e.toRepresentationEquiv.tateTwist p n
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun

/-- The underlying continuous linear equivalence of `e.tateTwist p hc n` is
`e.toContinuousLinearEquiv`. -/
@[simp, grind =] theorem Iso.toContinuousLinearEquiv_tateTwist
    {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup K) A V}
    {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup K) A W} (e : ρ₁.Iso ρ₂) :
    (e.tateTwist p hc n).toContinuousLinearEquiv = e.toContinuousLinearEquiv := (rfl)

/-- Forward evaluation of `e.tateTwist p hc n` agrees with `e`. -/
@[simp, grind =] theorem Iso.tateTwist_apply
    {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup K) A V}
    {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup K) A W} (e : ρ₁.Iso ρ₂) (v : V) :
    e.tateTwist p hc n v = e v := (rfl)

/-- Inverse evaluation of `(e.tateTwist p hc n).symm` agrees with `e.symm`. -/
@[simp, grind =] theorem Iso.tateTwist_symm_apply
    {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup K) A V}
    {ρ₂ : ContinuousRep (Field.absoluteGaloisGroup K) A W} (e : ρ₁.Iso ρ₂) (w : W) :
    (e.tateTwist p hc n).symm w = e.symm w :=
  EquivLike.injective (e.tateTwist p hc n) <| by
    rw [Iso.apply_symm_apply, Iso.tateTwist_apply, Iso.apply_symm_apply]

/-- Two jointly continuous representations of $G_K$ have isomorphic $n$-th Tate twists if and only
if they are isomorphic. -/
@[simp, grind =] theorem nonempty_iso_tateTwist_iff
    (ρ₁ : ContinuousRep (Field.absoluteGaloisGroup K) A V)
    (ρ₂ : ContinuousRep (Field.absoluteGaloisGroup K) A W) :
    Nonempty ((ρ₁.tateTwist p hc n).Iso (ρ₂.tateTwist p hc n)) ↔ Nonempty (ρ₁.Iso ρ₂) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨e.tateTwist p hc n⟩⟩
  have he := e.tateTwist p hc (-n)
  rw [tateTwist_neg_cancel, tateTwist_neg_cancel] at he
  exact ⟨he⟩

/-- Symmetric orientation $\rho_1 \simeq \rho_2 \iff \rho_1(n) \simeq \rho_2(n)$ on jointly
continuous representations. -/
theorem nonempty_iso_iff_tateTwist (ρ₁ : ContinuousRep (Field.absoluteGaloisGroup K) A V)
    (ρ₂ : ContinuousRep (Field.absoluteGaloisGroup K) A W) :
    Nonempty (ρ₁.Iso ρ₂) ↔ Nonempty ((ρ₁.tateTwist p hc n).Iso (ρ₂.tateTwist p hc n)) :=
  (nonempty_iso_tateTwist_iff p hc n ρ₁ ρ₂).symm

end ContinuousIso

end TauCeti.ContinuousRep

/-! ### 3. Trace, Determinant, Monoidal-Contragredient, Subrepresentation, and Integral Models -/

namespace Representation

section TraceAndDet

variable (p : ℕ) [Fact p.Prime] {K A : Type*} [Field K] [CommRing A] [Algebra ℤ_[p] A]

/-- Unconditional trace scaling law for Tate twists: for every $A$-module $V$, every
$A$-representation $\rho$ of $G_K$ on $V$, every $n \in \mathbb{Z}$, and every $\sigma \in G_K$,
$\mathrm{tr}_A(\rho(n)(\sigma)) = \chi_{p, K, A}^{(n)}(\sigma) \cdot \mathrm{tr}_A(\rho(\sigma))$.
-/
theorem trace_tateTwist_apply {V : Type*} [AddCommMonoid V] [Module A V] (n : ℤ)
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) (σ : Field.absoluteGaloisGroup K) :
    LinearMap.trace A V (ρ.tateTwist p n σ) =
      (TauCeti.cyclotomicCharacterPow p K A n σ : A) * LinearMap.trace A V (ρ σ) := by
  rw [tateTwist_apply, map_smul, smul_eq_mul]

/-- Character scaling formula for `Representation.tateTwist` over a field $F$. -/
@[simp, grind =] theorem character_tateTwist_apply {F V : Type*} [Field F] [Algebra ℤ_[p] F]
    [AddCommGroup V] [Module F V] (n : ℤ) (ρ : Representation F (Field.absoluteGaloisGroup K) V)
    (σ : Field.absoluteGaloisGroup K) :
    (ρ.tateTwist p n).character σ =
      (TauCeti.cyclotomicCharacterPow p K F n σ : F) * ρ.character σ := by
  rw [tateTwist_def, Representation.char_charTwist]

/-- Determinant scaling law for Tate twists on finite free $A$-modules of rank
$d = \mathrm{rk}_A(V)$:
$\det_A(\rho(n)(\sigma)) = \chi_{p, K, A}^{(n \cdot d)}(\sigma) \cdot \det_A(\rho(\sigma))$. -/
theorem det_tateTwist_apply {V : Type*} [AddCommGroup V] [Module A V] [Module.Free A V]
    [Module.Finite A V] (n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V)
    (σ : Field.absoluteGaloisGroup K) :
    LinearMap.det (ρ.tateTwist p n σ) =
      (TauCeti.cyclotomicCharacterPow p K A (n * (Module.finrank A V : ℤ)) σ : A) *
        LinearMap.det (ρ σ) := by
  nontriviality A
  set b := Module.Free.chooseBasis A V
  let : Fintype (Module.Free.ChooseBasisIndex A V) := Module.Free.ChooseBasisIndex.fintype A V
  rw [tateTwist_apply, ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, map_smul,
    Matrix.det_smul, Module.finrank_eq_card_chooseBasisIndex A V,
    TauCeti.cyclotomicCharacterPow_mul, MonoidHom.zpow_apply, zpow_natCast,
    Units.val_pow_eq_pow_val]

end TraceAndDet

section Monoidal

variable (p : ℕ) [Fact p.Prime] {K A V₁ V₂ : Type*} [Field K] [CommRing A] [Algebra ℤ_[p] A]
  [AddCommMonoid V₁] [Module A V₁] [AddCommMonoid V₂] [Module A V₂] (m n : ℤ)
  (ρ₁ : Representation A (Field.absoluteGaloisGroup K) V₁)
  (ρ₂ : Representation A (Field.absoluteGaloisGroup K) V₂)

/-- On $V_1 \otimes_A V_2$, $\rho_1(m) \otimes_A \rho_2(n) = (\rho_1 \otimes_A \rho_2)(m + n)$. -/
theorem tprod_tateTwist :
    (ρ₁.tateTwist p m).tprod (ρ₂.tateTwist p n) = (ρ₁.tprod ρ₂).tateTwist p (m + n) := by
  refine MonoidHom.ext fun σ ↦ TensorProduct.ext' fun v₁ v₂ ↦ ?_
  simp only [tprod_apply, tateTwist_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  have h := congrArg (Units.val : Aˣ → A)
    (DFunLike.congr_fun (TauCeti.cyclotomicCharacterPow_add p K A m n) σ)
  rw [MonoidHom.mul_apply, Units.val_mul, mul_comm] at h
  rw [h]

/-- Canonical $G_K$-equivariant $A$-linear isomorphism
$\rho_1(m) \otimes_A \rho_2(n) \xrightarrow{\sim} (\rho_1 \otimes_A \rho_2)(m + n)$
backed by `LinearEquiv.refl`. -/
noncomputable def tateTwistTprodEquiv :
    ((ρ₁.tateTwist p m).tprod (ρ₂.tateTwist p n)).Equiv
      ((ρ₁.tprod ρ₂).tateTwist p (m + n)) :=
  Equiv.mk (LinearEquiv.refl A (V₁ ⊗[A] V₂)) fun σ ↦ by rw [tprod_tateTwist]; rfl

/-- Underlying `LinearEquiv` of `Representation.tateTwistTprodEquiv` is `LinearEquiv.refl`. -/
theorem toLinearEquiv_tateTwistTprodEquiv :
    (tateTwistTprodEquiv p m n ρ₁ ρ₂).toLinearEquiv = LinearEquiv.refl A (V₁ ⊗[A] V₂) := (rfl)

/-- Forward evaluation of `tateTwistTprodEquiv` acts as the identity on `V₁ ⊗[A] V₂`. -/
@[simp, grind =] theorem tateTwistTprodEquiv_apply (x : V₁ ⊗[A] V₂) :
    tateTwistTprodEquiv p m n ρ₁ ρ₂ x = x := (rfl)

/-- Inverse evaluation of `(tateTwistTprodEquiv).symm` acts as the identity on `V₁ ⊗[A] V₂`. -/
@[simp, grind =] theorem tateTwistTprodEquiv_symm_apply (x : V₁ ⊗[A] V₂) :
    (tateTwistTprodEquiv p m n ρ₁ ρ₂).symm x = x := (rfl)

/-- On $\mathrm{Hom}_A(V_1, V_2)$,
$\mathrm{Hom}_A(\rho_1(m), \rho_2(n)) = \mathrm{Hom}_A(\rho_1, \rho_2)(n - m)$. -/
theorem linHom_tateTwist :
    (ρ₁.tateTwist p m).linHom (ρ₂.tateTwist p n) = (ρ₁.linHom ρ₂).tateTwist p (n - m) := by
  ext σ f v₁
  have hinv : (TauCeti.cyclotomicCharacterPow p K A m σ⁻¹ : A) =
      (TauCeti.cyclotomicCharacterPow p K A (-m) σ : A) := by
    rw [map_inv, TauCeti.cyclotomicCharacterPow_neg, MonoidHom.inv_apply]
  have hsub : (TauCeti.cyclotomicCharacterPow p K A (-m) σ : A) *
      (TauCeti.cyclotomicCharacterPow p K A n σ : A) =
        (TauCeti.cyclotomicCharacterPow p K A (n - m) σ : A) := by
    rw [sub_eq_add_neg, add_comm, TauCeti.cyclotomicCharacterPow_add, MonoidHom.mul_apply,
      Units.val_mul]
  simp only [linHom_apply, tateTwist_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    map_smul, smul_smul, hinv, hsub]

/-- Canonical $G_K$-equivariant $A$-linear isomorphism
$\mathrm{Hom}_A(\rho_1(m), \rho_2(n)) \xrightarrow{\sim} \mathrm{Hom}_A(\rho_1, \rho_2)(n - m)$
backed by `LinearEquiv.refl`. -/
noncomputable def tateTwistLinHomEquiv :
    ((ρ₁.tateTwist p m).linHom (ρ₂.tateTwist p n)).Equiv
      ((ρ₁.linHom ρ₂).tateTwist p (n - m)) :=
  Equiv.mk (LinearEquiv.refl A (V₁ →ₗ[A] V₂)) fun σ ↦ by rw [linHom_tateTwist]; rfl

/-- Underlying `LinearEquiv` of `Representation.tateTwistLinHomEquiv` is `LinearEquiv.refl`. -/
theorem toLinearEquiv_tateTwistLinHomEquiv :
    (tateTwistLinHomEquiv p m n ρ₁ ρ₂).toLinearEquiv = LinearEquiv.refl A (V₁ →ₗ[A] V₂) := (rfl)

/-- Forward evaluation of `tateTwistLinHomEquiv` acts as the identity on `V₁ →ₗ[A] V₂`. -/
@[simp, grind =] theorem tateTwistLinHomEquiv_apply (f : V₁ →ₗ[A] V₂) :
    tateTwistLinHomEquiv p m n ρ₁ ρ₂ f = f := (rfl)

/-- Inverse evaluation of `(tateTwistLinHomEquiv).symm` acts as the identity on `V₁ →ₗ[A] V₂`. -/
@[simp, grind =] theorem tateTwistLinHomEquiv_symm_apply (f : V₁ →ₗ[A] V₂) :
    (tateTwistLinHomEquiv p m n ρ₁ ρ₂).symm f = f := (rfl)

end Monoidal

section ContragredientAndSubrep

variable (p : ℕ) [Fact p.Prime] {K A V : Type*} [Field K] [CommRing A] [Algebra ℤ_[p] A]
  [AddCommMonoid V] [Module A V] (n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V)

/-- On the linear dual $\mathrm{Hom}_A(V, A)$, $(\rho(n))^\vee = \rho^\vee(-n)$. -/
theorem dual_tateTwist : (ρ.tateTwist p n).dual = ρ.dual.tateTwist p (-n) := by
  ext σ φ v
  have hinv : (TauCeti.cyclotomicCharacterPow p K A n σ⁻¹ : A) =
      (TauCeti.cyclotomicCharacterPow p K A (-n) σ : A) := by
    rw [map_inv, TauCeti.cyclotomicCharacterPow_neg, MonoidHom.inv_apply]
  simp only [dual_apply, tateTwist_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, map_smul, hinv]

/-- Canonical $G_K$-equivariant $A$-linear isomorphism
$(\rho(n))^\vee \xrightarrow{\sim} \rho^\vee(-n)$ backed by `LinearEquiv.refl`. -/
noncomputable def tateTwistDualEquiv : (ρ.tateTwist p n).dual.Equiv (ρ.dual.tateTwist p (-n)) :=
  Equiv.mk (LinearEquiv.refl A (Module.Dual A V)) fun σ ↦ by rw [dual_tateTwist]; rfl

/-- Underlying `LinearEquiv` of `Representation.tateTwistDualEquiv` is `LinearEquiv.refl`. -/
theorem toLinearEquiv_tateTwistDualEquiv :
    (tateTwistDualEquiv p n ρ).toLinearEquiv = LinearEquiv.refl A (Module.Dual A V) := (rfl)

/-- Forward evaluation of `tateTwistDualEquiv` acts as the identity on `Module.Dual A V`. -/
@[simp, grind =] theorem tateTwistDualEquiv_apply (φ : Module.Dual A V) :
    tateTwistDualEquiv p n ρ φ = φ := (rfl)

/-- Inverse evaluation of `(tateTwistDualEquiv).symm` acts as the identity on `Module.Dual A V`. -/
@[simp, grind =] theorem tateTwistDualEquiv_symm_apply (φ : Module.Dual A V) :
    (tateTwistDualEquiv p n ρ).symm φ = φ := (rfl)

/-- Order isomorphism `Subrepresentation (ρ.tateTwist p n) ≃o Subrepresentation ρ` acting as the
identity on underlying $A$-submodules. -/
noncomputable def subrepresentationTateTwistOrderIso :
    Subrepresentation (ρ.tateTwist p n) ≃o Subrepresentation ρ :=
  Representation.subrepresentationCharTwistOrderIso (TauCeti.cyclotomicCharacterPow p K A n) ρ

/-- `subrepresentationTateTwistOrderIso` preserves the underlying `A`-submodule. -/
@[simp, grind =] theorem toSubmodule_subrepresentationTateTwistOrderIso
    (W : Subrepresentation (ρ.tateTwist p n)) :
    (subrepresentationTateTwistOrderIso p n ρ W).toSubmodule = W.toSubmodule :=
  Representation.toSubmodule_subrepresentationCharTwistOrderIso
    (TauCeti.cyclotomicCharacterPow p K A n) ρ W

/-- `(subrepresentationTateTwistOrderIso).symm` preserves the underlying `A`-submodule. -/
@[simp, grind =] theorem toSubmodule_subrepresentationTateTwistOrderIso_symm
    (W : Subrepresentation ρ) :
    ((subrepresentationTateTwistOrderIso p n ρ).symm W).toSubmodule = W.toSubmodule :=
  Representation.toSubmodule_subrepresentationCharTwistOrderIso_symm
    (TauCeti.cyclotomicCharacterPow p K A n) ρ W

end ContragredientAndSubrep

section Irreducible

variable (p : ℕ) [Fact p.Prime] {K F V : Type*} [Field K] [Field F] [Algebra ℤ_[p] F]
  [AddCommGroup V] [Module F V] (n : ℤ) (ρ : Representation F (Field.absoluteGaloisGroup K) V)

/-- Over a field $F$ equipped with a $\mathbb{Z}_p$-algebra structure, $\rho(n)$ is irreducible if
and only if $\rho$ is irreducible. -/
@[simp] theorem isIrreducible_tateTwist_iff : (ρ.tateTwist p n).IsIrreducible ↔ ρ.IsIrreducible :=
  OrderIso.isSimpleOrder_iff (subrepresentationTateTwistOrderIso p n ρ)

/-- Instance propagating irreducibility across `Representation.tateTwist`. -/
instance isIrreducible_tateTwist [ρ.IsIrreducible] : (ρ.tateTwist p n).IsIrreducible :=
  (isIrreducible_tateTwist_iff p n ρ).mpr ‹_›

end Irreducible

end Representation

namespace TauCeti.GaloisLattice.IntegralModel

section IntegralModelTwist

variable (p : ℕ) [Fact p.Prime] {K O E V : Type*} [Field K] [CommRing O] [Algebra ℤ_[p] O]
  [CommRing E] [Algebra ℤ_[p] E] [Algebra O E] [IsScalarTower ℤ_[p] O E] [TopologicalSpace E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V] [TopologicalSpace V]
  [ContinuousSMul E V] (hc : Continuous (algebraMap ℤ_[p] E)) (n : ℤ)
  (ρ : ContinuousRep (Field.absoluteGaloisGroup K) E V)

private theorem stable_tateTwist_iff (L : Submodule O V) :
    (∀ σ, ∀ x ∈ L, ρ.tateTwist p hc n σ x ∈ L) ↔ ∀ σ, ∀ x ∈ L, ρ σ x ∈ L := by
  refine ⟨fun h σ x hx ↦ ?_, fun h σ x hx ↦ ?_⟩
  · let u : Oˣ := TauCeti.cyclotomicCharacterPow p K O n σ
    have hmem := L.smul_mem (↑u⁻¹ : O) (h σ x hx)
    rw [ContinuousRep.tateTwist_apply_apply,
      ← TauCeti.algebraMap_coe_cyclotomicCharacterPow_apply p K O E n σ,
      IsScalarTower.algebraMap_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul] at hmem
    exact hmem
  · rw [ContinuousRep.tateTwist_apply_apply,
      ← TauCeti.algebraMap_coe_cyclotomicCharacterPow_apply p K O E n σ,
      IsScalarTower.algebraMap_smul]
    exact L.smul_mem _ (h σ x hx)

/-- Order isomorphism $\mathrm{IntegralModel}_{\mathcal{O}}(\rho(n)) \simeq_{\mathrm{ord}}
\mathrm{IntegralModel}_{\mathcal{O}}(\rho)$ acting as the identity on underlying
$\mathcal{O}$-lattices along a scalar tower $\mathbb{Z}_p \to \mathcal{O} \to E$. -/
noncomputable def tateTwistOrderIso : IntegralModel O (ρ.tateTwist p hc n) ≃o IntegralModel O ρ
    where
  toFun Λ := ⟨Λ.lattice, Λ.isFullLattice, (stable_tateTwist_iff p hc n ρ Λ.lattice).mp Λ.stable⟩
  invFun Λ := ⟨Λ.lattice, Λ.isFullLattice, (stable_tateTwist_iff p hc n ρ Λ.lattice).mpr Λ.stable⟩
  left_inv _ := IntegralModel.ext rfl
  right_inv _ := IntegralModel.ext rfl
  map_rel_iff' := Iff.rfl

/-- `tateTwistOrderIso` preserves the underlying `O`-lattice. -/
@[simp, grind =] theorem lattice_tateTwistOrderIso (Λ : IntegralModel O (ρ.tateTwist p hc n)) :
    (tateTwistOrderIso p hc n ρ Λ).lattice = Λ.lattice := (rfl)

/-- `(tateTwistOrderIso).symm` preserves the underlying `O`-lattice. -/
@[simp, grind =] theorem lattice_tateTwistOrderIso_symm (Λ : IntegralModel O ρ) :
    ((tateTwistOrderIso p hc n ρ).symm Λ).lattice = Λ.lattice := (rfl)

end IntegralModelTwist

end TauCeti.GaloisLattice.IntegralModel

/-! ### 4. Elliptic Tate-Module Determinants, Algebraically Closed Collapse, and Rational Separation
-/

namespace TauCeti

section EllipticWitness

/-- Classical decidable equality on `AlgebraicClosure F` used to instantiate
`WeierstrassCurve.tateModuleGaloisRepresentation` without global classical scope. -/
noncomputable local instance instDecidableEqAlgebraicClosure {F : Type*} [Field F] :
    DecidableEq (AlgebraicClosure F) :=
  Classical.decEq (AlgebraicClosure F)

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]

/-- For an elliptic curve $W$ over $K$ with $(p : K) \neq 0$, the determinant of the $n$-th Tate
twist of its $p$-adic Tate-module representation $\rho_{W, p}$ equals
$\chi_{p, K}(\sigma)^{2n + 1}$ at every $\sigma \in G_K$. -/
theorem det_tateTwist_tateModuleGaloisRepresentation (W : WeierstrassCurve K) [W.IsElliptic]
    (hp : (p : K) ≠ 0) (n : ℤ) (σ : Field.absoluteGaloisGroup K) :
    LinearMap.det (((W.tateModuleGaloisRepresentation p).tateTwist p n) σ) =
      ((localCyclotomicCharacter p K σ ^ (2 * n + 1) : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hpbar : (p : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (algebraMap K (AlgebraicClosure K)).injective.ne_iff' (map_zero _) |>.mpr hp
  have : Module.Free ℤ_[p] (TateModule p (W⁄(AlgebraicClosure K)).toAffine.Point) :=
    (W⁄(AlgebraicClosure K)).free_tateModule hpbar
  have : Module.Finite ℤ_[p] (TateModule p (W⁄(AlgebraicClosure K)).toAffine.Point) :=
    (W⁄(AlgebraicClosure K)).finite_tateModule hpbar
  have hrank : Module.finrank ℤ_[p] (TateModule p (W⁄(AlgebraicClosure K)).toAffine.Point) = 2 :=
    (W⁄(AlgebraicClosure K)).finrank_tateModule hpbar
  refine (Representation.det_tateTwist_apply p n
    (W.tateModuleGaloisRepresentation p) σ).trans ?_
  refine (congrArg₂ (· * ·) (by rw [hrank])
    (det_tateModuleGaloisRepresentation hpbar (σ : Gal(AlgebraicClosure K/K)))).trans ?_
  rw [coe_cyclotomicCharacterPow_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ← localCyclotomicCharacter_apply p K σ, ← Units.val_mul]
  congr 1
  rw [show n * ((2 : ℕ) : ℤ) = 2 * n by ring, zpow_add, zpow_one]

/-- Specialization at $n = -1$: $\det_{\mathbb{Z}_p}(\rho_{W, p}(-1)(\sigma)) =
\chi_{p, K}(\sigma)^{-1}$. -/
theorem det_tateTwist_neg_one_tateModuleGaloisRepresentation (W : WeierstrassCurve K)
    [W.IsElliptic] (hp : (p : K) ≠ 0) (σ : Field.absoluteGaloisGroup K) :
    LinearMap.det (((W.tateModuleGaloisRepresentation p).tateTwist p (-1)) σ) =
      (((localCyclotomicCharacter p K σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [det_tateTwist_tateModuleGaloisRepresentation p W hp (-1) σ]
  norm_num

/-- Contragredient determinant $\det_{\mathbb{Z}_p}(\rho_{W, p}^\vee(\sigma)) =
\chi_{p, K}(\sigma)^{-1}$ for an elliptic curve $W / K$ with $(p : K) \neq 0$. -/
theorem det_dual_tateModuleGaloisRepresentation (W : WeierstrassCurve K) [W.IsElliptic]
    (hp : (p : K) ≠ 0) (σ : Field.absoluteGaloisGroup K) :
    LinearMap.det ((W.tateModuleGaloisRepresentation p).dual σ) =
      (((localCyclotomicCharacter p K σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hpbar : (p : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (algebraMap K (AlgebraicClosure K)).injective.ne_iff' (map_zero _) |>.mpr hp
  have : Module.Free ℤ_[p] (TateModule p (W⁄(AlgebraicClosure K)).toAffine.Point) :=
    (W⁄(AlgebraicClosure K)).free_tateModule hpbar
  have : Module.Finite ℤ_[p] (TateModule p (W⁄(AlgebraicClosure K)).toAffine.Point) :=
    (W⁄(AlgebraicClosure K)).finite_tateModule hpbar
  let τ : Gal(AlgebraicClosure K/K) := σ⁻¹
  exact (LinearMap.det_dualMap (W.tateModuleGaloisRepresentation p τ)).trans
    ((det_tateModuleGaloisRepresentation hpbar τ).trans (congrArg Units.val
      ((localCyclotomicCharacter_apply p K σ⁻¹).symm.trans
        (map_inv (localCyclotomicCharacter p K) σ))))

/-- Identification $\det_{\mathbb{Z}_p}(\rho_{W, p}(-1)(\sigma)) =
\det_{\mathbb{Z}_p}(\rho_{W, p}^\vee(\sigma))$ for an elliptic curve $W / K$ with
$(p : K) \neq 0$. -/
theorem det_tateTwist_neg_one_eq_det_dual_tateModuleGaloisRepresentation (W : WeierstrassCurve K)
    [W.IsElliptic] (hp : (p : K) ≠ 0) (σ : Field.absoluteGaloisGroup K) :
    LinearMap.det (((W.tateModuleGaloisRepresentation p).tateTwist p (-1)) σ) =
      LinearMap.det ((W.tateModuleGaloisRepresentation p).dual σ) := by
  rw [det_tateTwist_neg_one_tateModuleGaloisRepresentation p W hp σ,
    det_dual_tateModuleGaloisRepresentation p W hp σ]

end EllipticWitness

section AlgClosedCollapse

variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [IsAlgClosed L]

/-- Over an algebraically closed field $L$, the absolute Galois group $G_L$ is trivial. -/
theorem subsingleton_absoluteGaloisGroup_of_isAlgClosed :
    Subsingleton (Field.absoluteGaloisGroup L) :=
  (absoluteGaloisGroupRestrictEquiv L).toEquiv.subsingleton

/-- Over an algebraically closed field $L$, $\chi_{p, L} = 1$. -/
@[simp, grind =] theorem localCyclotomicCharacter_eq_one_of_isAlgClosed :
    localCyclotomicCharacter p L = 1 := by
  have := subsingleton_absoluteGaloisGroup_of_isAlgClosed L
  ext σ; rw [Subsingleton.elim σ 1, map_one, MonoidHom.one_apply]

/-- Over an algebraically closed field $L$, $\chi_{p, L, A}^{(n)} = 1$ for every $n \in \mathbb{Z}$.
-/
@[simp, grind =] theorem cyclotomicCharacterPow_eq_one_of_isAlgClosed (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] (n : ℤ) : cyclotomicCharacterPow p L A n = 1 := by
  have := subsingleton_absoluteGaloisGroup_of_isAlgClosed L
  ext σ; rw [Subsingleton.elim σ 1, map_one, MonoidHom.one_apply]

end AlgClosedCollapse

end TauCeti

namespace Representation

/-- Over an algebraically closed field $L$, every Tate twist $\rho(n)$ equals $\rho$ itself. -/
@[simp, grind =] theorem tateTwist_eq_self_of_isAlgClosed (p : ℕ) [Fact p.Prime] {L A V : Type*}
    [Field L] [IsAlgClosed L] [CommRing A] [Algebra ℤ_[p] A] [AddCommMonoid V] [Module A V]
    (n : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup L) V) :
    ρ.tateTwist p n = ρ := by
  rw [tateTwist_def, TauCeti.cyclotomicCharacterPow_eq_one_of_isAlgClosed,
    Representation.charTwist_one]

end Representation

namespace TauCeti.ContinuousRep

/-- Over an algebraically closed field $L$, every jointly continuous Tate twist $\rho(n)$ equals
$\rho$ itself. -/
@[simp, grind =] theorem tateTwist_eq_self_of_isAlgClosed (p : ℕ) [Fact p.Prime] {L A V : Type*}
    [Field L] [IsAlgClosed L] [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace A]
    [AddCommMonoid V] [Module A V] [TopologicalSpace V] [ContinuousSMul A V]
    (hc : Continuous (algebraMap ℤ_[p] A)) (n : ℤ)
    (ρ : ContinuousRep (Field.absoluteGaloisGroup L) A V) :
    ρ.tateTwist p hc n = ρ := by
  apply DFunLike.coe_injective
  change ⇑(ρ.tateTwist p hc n).toRepresentation = ⇑ρ.toRepresentation
  rw [toRepresentation_tateTwist, Representation.tateTwist_eq_self_of_isAlgClosed]

end TauCeti.ContinuousRep

namespace Representation

section RationalSeparation

variable (p : ℕ) [Fact p.Prime]

/-- Two Tate lines $A(m)$ and $A(n)$ over any field $K$ and commutative $\mathbb{Z}_p$-algebra $A$
are $G_K$-equivariantly isomorphic iff $\chi_{p, K, A}^{(m)} = \chi_{p, K, A}^{(n)}$. -/
theorem nonempty_equiv_tateLine_iff (K A : Type*) [Field K] [CommRing A] [Algebra ℤ_[p] A]
    (m n : ℤ) :
    Nonempty ((tateLine p K A m).Equiv (tateLine p K A n)) ↔
      TauCeti.cyclotomicCharacterPow p K A m = TauCeti.cyclotomicCharacterPow p K A n := by
  refine ⟨fun ⟨e⟩ ↦ MonoidHom.ext fun σ ↦ Units.ext ?_, fun h ↦ ?_⟩
  · apply EquivLike.injective e
    have hlin (c : A) : e c = c * e 1 := by
      calc e c = e (c • (1 : A)) := by rw [smul_eq_mul, mul_one]
        _ = c * e 1 := by rw [map_smul, smul_eq_mul]
    have hint := IntertwiningMap.isIntertwining (tateLine p K A m) (tateLine p K A n)
      e.toIntertwiningMap σ (1 : A)
    rw [Equiv.coe_toIntertwiningMap, tateLine_apply, tateLine_apply, mul_one] at hint
    exact hint.trans (hlin _).symm
  · rw [tateLine_eq_ofLinearCharacter, tateLine_eq_ofLinearCharacter, h]
    exact ⟨Equiv.refl _⟩

/-- Over $\mathbb{Q}$ and any commutative $\mathbb{Z}_p$-algebra $A$ of characteristic zero,
$\chi_{p, \mathbb{Q}, A}^{(m)} = \chi_{p, \mathbb{Q}, A}^{(n)} \iff m = n$. -/
theorem cyclotomicCharacterPow_rat_eq_iff_of_charZero (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    [CharZero A] (m n : ℤ) :
    TauCeti.cyclotomicCharacterPow p ℚ A m = TauCeti.cyclotomicCharacterPow p ℚ A n ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpos_ne : ∀ k : ℕ, 0 < k → TauCeti.cyclotomicCharacterPow p ℚ A (k : ℤ) ≠ 1 := by
    intro k hk htriv
    let u : ℤ_[p]ˣ := (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit
    obtain ⟨σ₀, hσ₀⟩ := TauCeti.surjective_localCyclotomicCharacter_rat p u
    have hval : (TauCeti.cyclotomicCharacterPow p ℚ A (k : ℤ) σ₀ : A) = 1 := by
      rw [htriv, MonoidHom.one_apply, Units.val_one]
    rw [TauCeti.coe_cyclotomicCharacterPow_apply, hσ₀, zpow_natCast, Units.val_pow_eq_pow_val,
      IsUnit.unit_spec, show (1 + (p : ℤ_[p])) = ((1 + p : ℕ) : ℤ_[p]) by push_cast; rfl,
      ← Nat.cast_pow, map_natCast] at hval
    have hnat : (1 + p) ^ k = 1 := Nat.cast_injective (R := A) (by simpa using hval)
    have hgt : 1 < (1 + p) ^ k :=
      one_lt_pow₀ (by have := (Fact.out : p.Prime).two_le; omega) hk.ne'
    omega
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (sub_nonpos.mpr hlt.le)
    have hsub : n - m = (k : ℤ) := by omega
    have hdiff : TauCeti.cyclotomicCharacterPow p ℚ A (n - m) = 1 := by
      ext σ; simp [TauCeti.cyclotomicCharacterPow_sub, DFunLike.congr_fun h σ]
    rw [hsub] at hdiff
    exact (hpos_ne k (by omega) hdiff).elim
  · rfl
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (sub_nonpos.mpr hgt.le)
    have hsub : m - n = (k : ℤ) := by omega
    have hdiff : TauCeti.cyclotomicCharacterPow p ℚ A (m - n) = 1 := by
      ext σ; simp [TauCeti.cyclotomicCharacterPow_sub, DFunLike.congr_fun h σ]
    rw [hsub] at hdiff
    exact (hpos_ne k (by omega) hdiff).elim

/-- Over $\mathbb{Q}$ and any commutative $\mathbb{Z}_p$-algebra $A$ of characteristic zero,
$A(m) \simeq_{A[G_{\mathbb{Q}}]} A(n) \iff m = n$. -/
theorem nonempty_equiv_tateLine_rat_iff_of_charZero (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    [CharZero A] (m n : ℤ) :
    Nonempty ((tateLine p ℚ A m).Equiv (tateLine p ℚ A n)) ↔ m = n := by
  rw [nonempty_equiv_tateLine_iff, cyclotomicCharacterPow_rat_eq_iff_of_charZero]

/-- Exact separation of integral $p$-adic Tate lines over $\mathbb{Q}$ for every prime $p$ and all
$m, n \in \mathbb{Z}$: $\mathbb{Z}_p(m) \simeq_{\mathbb{Z}_p[G_{\mathbb{Q}}]} \mathbb{Z}_p(n) \iff
m = n$. -/
@[simp, grind =] theorem nonempty_equiv_tateLine_rat_padicInt_iff (m n : ℤ) :
    Nonempty ((tateLine p ℚ ℤ_[p] m).Equiv (tateLine p ℚ ℤ_[p] n)) ↔ m = n :=
  nonempty_equiv_tateLine_rat_iff_of_charZero p ℤ_[p] m n

/-- Exact separation of rational $p$-adic Tate lines over $\mathbb{Q}$ for every prime $p$ and all
$m, n \in \mathbb{Z}$: $\mathbb{Q}_p(m) \simeq_{\mathbb{Q}_p[G_{\mathbb{Q}}]} \mathbb{Q}_p(n) \iff
m = n$. -/
@[simp, grind =] theorem nonempty_equiv_tateLine_rat_padic_iff (m n : ℤ) :
    Nonempty ((tateLine p ℚ ℚ_[p] m).Equiv (tateLine p ℚ ℚ_[p] n)) ↔ m = n :=
  nonempty_equiv_tateLine_rat_iff_of_charZero p ℚ_[p] m n

end RationalSeparation

end Representation

end
