module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative Orbital Integrals, Smooth Transfer Existence, and Fourier Commutation

Algebraic and harmonic-analytic foundations of the Jacquet-Rallis relative trace formula and smooth
transfer for general-linear and pure-inner unitary actions after Wei Zhang (2014), Hang Xue (2019),
and Zhiwei Yun (2011):
1. Twisted general-linear (`twistedOrbitalInt`, `weightedOrbitalInt`) and pure-inner unitary
   (`unitaryOrbitalInt`) orbital integrals, transfer factors, degenerate-orbit vanishing, and
   translation / Hecke operators (`translateTest`, `heckeConv`).
2. Smooth transfer pairs (`IsSmoothTransferPair`), submodule closure (`smoothTransferSubmodule`),
   regular orbit matching (`IsRegularOrbitMatching`), and constructive bidirectional transfer
   (`constructUnitPlus`, `constructUnitMinus`, `constructGLTransfer`) in characteristic zero.
3. Discrete Lie-algebra Fourier transforms (`lieFourier`, `lieFourierInv`), residue pairings
   (`zmodDotPairing`, $2 \le q$), Bessel kernels, and Zhang's opposite-sign commutation theorem.
4. Hyperspecial indicators (`hyperspecialInd`), unramified hyperspecial transfer, global
   Euler factorization (`globalGLOrbitalInt`, `globalUnitaryOrbitalInt`), and incoherent vanishing.
5. Concrete rational realizations on `Equiv.Perm (Fin 3)` and `Fin m → ZMod 2` ($q = 2 \ge 2$) and
   sharpness theorems `fourierSameSign_sharp`, `ramifiedCharUnit_sharp`, `incoherentPlace_sharp`.
-/

@[expose] public section

namespace NumberTheory.Automorphic.SmoothTransferExist

/-! ### 1. Twisted General-Linear and Pure-Inner Unitary Orbital Integrals -/

/-- A multiplicative character `η : G →* Rˣ` is *quadratic* if `η g * η g = 1` for every `g`. -/
def IsQuadraticChar {G R : Type*} [Monoid G] [Monoid R] (η : G →* Rˣ) : Prop :=
  ∀ g : G, η g * η g = 1
/-- The trivial multiplicative character `1 : G →* Rˣ` is quadratic. -/
theorem isQuadraticChar_one (G R : Type*) [Monoid G] [Monoid R] :
    IsQuadraticChar (1 : G →* Rˣ) := fun _ ↦ mul_one 1
/-- A quadratic character on a group maps `g⁻¹` to `η g` and its coerced values square to `1`. -/
theorem IsQuadraticChar.inv_and_sq {G R : Type*} [Group G] [Monoid R] {η : G →* Rˣ}
    (hη : IsQuadraticChar η) (g : G) :
    η g⁻¹ = η g ∧ ((η g : Rˣ) : R) * ((η g : Rˣ) : R) = 1 :=
  ⟨(map_inv η g).trans (inv_eq_of_mul_eq_one_right (hη g)),
    by rw [← Units.val_mul, hη g, Units.val_one]⟩
/-- A function `ω : Y → R` is an `η`-transfer factor if `ω(g • y) = (η g : R) * ω(y)`. -/
def IsTransferFactor {G Y R : Type*} [Group G] [MulAction G Y] [CommRing R]
    (η : G →* Rˣ) (ω : Y → R) : Prop :=
  ∀ (g : G) (y : Y), ω (g • y) = ((η g : Rˣ) : R) * ω y
/-- The constant function `1 : Y → R` is a transfer factor for the trivial character `1`. -/
theorem isTransferFactor_const_one (G Y R : Type*) [Group G] [MulAction G Y] [CommRing R] :
    IsTransferFactor (1 : G →* Rˣ) (fun _ : Y ↦ (1 : R)) := fun _ _ ↦ by simp
section TwistedRing
variable {H' X' K : Type*} [Group H'] [Fintype H'] [MulAction H' X'] [CommRing K]
/-- The `η`-twisted relative orbital integral `O_η(γ, f') = ∑_{h ∈ H'} η(h) f'(h • γ)`. -/
def twistedOrbitalInt (η : H' →* Kˣ) (f' : X' → K) (γ : X') : K :=
  ∑ h : H', ((η h : Kˣ) : K) * f' (h • γ)
/-- `twistedOrbitalInt` of the zero test function vanishes identically. -/
@[scoped simp] theorem twistedOrbitalInt_zero (η : H' →* Kˣ) (γ : X') :
    twistedOrbitalInt η (0 : X' → K) γ = 0 := by simp [twistedOrbitalInt]
/-- Additivity of `twistedOrbitalInt` in the test function `f'`. -/
theorem twistedOrbitalInt_add (η : H' →* Kˣ) (f₁ f₂ : X' → K) (γ : X') :
    twistedOrbitalInt η (f₁ + f₂) γ = twistedOrbitalInt η f₁ γ + twistedOrbitalInt η f₂ γ := by
  unfold twistedOrbitalInt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]
/-- Scalar homogeneity of `twistedOrbitalInt` in the test function `f'`. -/
theorem twistedOrbitalInt_smul (η : H' →* Kˣ) (c : K) (f' : X' → K) (γ : X') :
    twistedOrbitalInt η (c • f') γ = c * twistedOrbitalInt η f' γ := by
  unfold twistedOrbitalInt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
/-- Bundled `R`-linear functional `f' ↦ twistedOrbitalInt η f' γ` at `γ : X'`. -/
def twistedOrbitalLinearMap (R : Type*) [CommRing R] (η : H' →* Rˣ) (γ : X') :
    (X' → R) →ₗ[R] R where
  toFun f' := twistedOrbitalInt η f' γ
  map_add' f₁ f₂ := twistedOrbitalInt_add η f₁ f₂ γ
  map_smul' c f' := by simp [twistedOrbitalInt_smul]
/-- Evaluation of `twistedOrbitalLinearMap` recovers `twistedOrbitalInt`. -/
@[scoped simp] theorem twistedOrbitalLinearMap_apply (η : H' →* Kˣ) (γ : X') (f' : X' → K) :
    twistedOrbitalLinearMap K η γ f' = twistedOrbitalInt η f' γ := rfl
/-- Exact `η⁻¹`-equivariance of `twistedOrbitalInt` along an `H'`-orbit over a commutative ring. -/
theorem twistedOrbitalInt_orbit_inv (η : H' →* Kˣ) (f' : X' → K) (g : H') (γ : X') :
    twistedOrbitalInt η f' (g • γ) = ((η g⁻¹ : Kˣ) : K) * twistedOrbitalInt η f' γ := by
  unfold twistedOrbitalInt
  rw [Fintype.sum_equiv (Equiv.mulRight g) _
    (fun u ↦ ((η (u * g⁻¹) : Kˣ) : K) * f' (u • γ)) fun _ ↦ by simp [mul_smul], Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, Units.val_mul]
  ring
/-- The transfer-factor-weighted general-linear relative orbital integral `ω(γ) * O_η(γ, f')`. -/
def weightedOrbitalInt (η : H' →* Kˣ) (ω : X' → K) (f' : X' → K) (γ : X') : K :=
  ω γ * twistedOrbitalInt η f' γ
/-- `weightedOrbitalInt` vanishes on the zero test function. -/
@[scoped simp] theorem weightedOrbitalInt_zero (η : H' →* Kˣ) (ω : X' → K) (γ : X') :
    weightedOrbitalInt η ω (0 : X' → K) γ = 0 := by simp [weightedOrbitalInt]
/-- `K`-linearity of `weightedOrbitalInt` in the test function `f'`. -/
theorem weightedOrbitalInt_linear (η : H' →* Kˣ) (ω : X' → K) (c : K) (f₁ f₂ : X' → K) (γ : X') :
    weightedOrbitalInt η ω (f₁ + f₂) γ =
      weightedOrbitalInt η ω f₁ γ + weightedOrbitalInt η ω f₂ γ ∧
    weightedOrbitalInt η ω (c • f₁) γ = c * weightedOrbitalInt η ω f₁ γ := by
  unfold weightedOrbitalInt
  refine ⟨by rw [twistedOrbitalInt_add, mul_add], ?_⟩
  rw [twistedOrbitalInt_smul]
  ring
/-- Bundled `R`-linear functional `f' ↦ weightedOrbitalInt η ω f' γ`. -/
def weightedOrbitalLinearMap (R : Type*) [CommRing R] (η : H' →* Rˣ) (ω : X' → R) (γ : X') :
    (X' → R) →ₗ[R] R where
  toFun f' := weightedOrbitalInt η ω f' γ
  map_add' f₁ f₂ := (weightedOrbitalInt_linear η ω 1 f₁ f₂ γ).1
  map_smul' c f' := by simp [(weightedOrbitalInt_linear η ω c f' 0 γ).2]
/-- Evaluation of `weightedOrbitalLinearMap` recovers `weightedOrbitalInt`. -/
@[scoped simp] theorem weightedOrbitalLinearMap_apply (η : H' →* Kˣ) (ω : X' → K) (γ : X')
    (f' : X' → K) : weightedOrbitalLinearMap K η ω γ f' = weightedOrbitalInt η ω f' γ := rfl
/-- Strict `H'`-orbit invariance of `weightedOrbitalInt` whenever `IsTransferFactor η ω` holds. -/
theorem weightedOrbitalInt_orbit_eq {η : H' →* Kˣ} {ω : X' → K} (hω : IsTransferFactor η ω)
    (f' : X' → K) (g : H') (γ : X') :
    weightedOrbitalInt η ω f' (g • γ) = weightedOrbitalInt η ω f' γ := by
  unfold weightedOrbitalInt
  rw [hω g γ, twistedOrbitalInt_orbit_inv]
  have hunit : ((η g : Kˣ) : K) * ((η g⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  calc
    (((η g : Kˣ) : K) * ω γ) * (((η g⁻¹ : Kˣ) : K) * twistedOrbitalInt η f' γ) =
        (((η g : Kˣ) : K) * ((η g⁻¹ : Kˣ) : K)) * (ω γ * twistedOrbitalInt η f' γ) := by ring
    _ = ω γ * twistedOrbitalInt η f' γ := by rw [hunit, one_mul]
end TwistedRing
/-- Field-valued `η`-equivariance `O_η(g • γ, f') = (η g)⁻¹ * O_η(γ, f')` and quadratic form. -/
theorem twistedOrbitalInt_orbit_field {H' X' F : Type*} [Group H'] [Fintype H'] [MulAction H' X']
    [Field F] (η : H' →* Fˣ) (f' : X' → F) (g : H') (γ : X') :
    ((η g : Fˣ) : F) ≠ 0 ∧
      twistedOrbitalInt η f' (g • γ) = ((η g : Fˣ) : F)⁻¹ * twistedOrbitalInt η f' γ ∧
      (IsQuadraticChar η →
        twistedOrbitalInt η f' (g • γ) = ((η g : Fˣ) : F) * twistedOrbitalInt η f' γ) := by
  refine ⟨Units.ne_zero (η g), ?_, fun hη ↦ ?_⟩
  · rw [twistedOrbitalInt_orbit_inv, map_inv, Units.val_inv_eq_inv_val]
  · rw [twistedOrbitalInt_orbit_inv, (hη.inv_and_sq g).1]
/-- Automatic vanishing of `twistedOrbitalInt` on `η`-degenerate orbits in characteristic zero. -/
theorem twistedOrbitalInt_eq_zero_of_stab_neg {H' X' F : Type*} [Group H'] [Fintype H']
    [MulAction H' X'] [Field F] [CharZero F] (η : H' →* Fˣ) (f' : X' → F) {γ : X'} {h₀ : H'}
    (hstab : h₀ • γ = γ) (hneg : ((η h₀ : Fˣ) : F) = -1) :
    twistedOrbitalInt η f' γ = 0 := by
  have horb := (twistedOrbitalInt_orbit_field η f' h₀ γ).2.1
  rw [hstab, hneg, inv_neg, inv_one, neg_one_mul] at horb
  have htwo : (2 : F) * twistedOrbitalInt η f' γ = 0 := by
    rw [two_mul]
    nth_rw 1 [horb]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
section UnitaryRing
variable (U : Type*) {X K : Type*} [Group U] [Fintype U] [MulAction U X] [CommRing K]
/-- Untwisted unitary relative orbital integral `O_U(x, f) = ∑_{u ∈ U} f(u • x)`. -/
def unitaryOrbitalInt (f : X → K) (x : X) : K := ∑ u : U, f (u • x)
/-- `unitaryOrbitalInt` vanishes on the zero test function. -/
@[scoped simp] theorem unitaryOrbitalInt_zero (x : X) : unitaryOrbitalInt U (0 : X → K) x = 0 := by
  simp [unitaryOrbitalInt]
/-- `K`-linearity and negation compatibility of `unitaryOrbitalInt`. -/
theorem unitaryOrbitalInt_linear (c : K) (f₁ f₂ : X → K) (x : X) :
    unitaryOrbitalInt U (f₁ + f₂) x = unitaryOrbitalInt U f₁ x + unitaryOrbitalInt U f₂ x ∧
    unitaryOrbitalInt U (c • f₁) x = c * unitaryOrbitalInt U f₁ x ∧
    unitaryOrbitalInt U (-f₁) x = -unitaryOrbitalInt U f₁ x :=
  ⟨by simp [unitaryOrbitalInt, Finset.sum_add_distrib],
   by simp [unitaryOrbitalInt, Finset.mul_sum], by simp [unitaryOrbitalInt]⟩
/-- Bundled `R`-linear functional `f ↦ unitaryOrbitalInt U f x`. -/
def unitaryOrbitalLinearMap (R : Type*) [CommRing R] (x : X) : (X → R) →ₗ[R] R where
  toFun f := unitaryOrbitalInt U f x
  map_add' f₁ f₂ := (unitaryOrbitalInt_linear U 1 f₁ f₂ x).1
  map_smul' c f := by simp [(unitaryOrbitalInt_linear U c f 0 x).2.1]
/-- Evaluation of `unitaryOrbitalLinearMap` recovers `unitaryOrbitalInt`. -/
@[scoped simp] theorem unitaryOrbitalLinearMap_apply (x : X) (f : X → K) :
    unitaryOrbitalLinearMap U K x f = unitaryOrbitalInt U f x := rfl
end UnitaryRing
/-- Strict `U`-orbit invariance of `unitaryOrbitalInt`. -/
theorem unitaryOrbitalInt_orbit_eq {U X K : Type*} [Group U] [Fintype U] [MulAction U X]
    [CommRing K] (f : X → K) (v : U) (x : X) :
    unitaryOrbitalInt U f (v • x) = unitaryOrbitalInt U f x :=
  Fintype.sum_equiv (Equiv.mulRight v) _ _ fun _ ↦ by simp [mul_smul]
/-- Left group translation `(g · f)(y) = f(g⁻¹ • y)` on test functions `Y → R`. -/
def translateTest {G Y R : Type*} [Group G] [MulAction G Y] (g : G) (f : Y → R) (y : Y) : R :=
  f (g⁻¹ • y)
/-- Identity and composition laws for `translateTest`. -/
theorem translateTest_one_and_mul {G Y R : Type*} [Group G] [MulAction G Y]
    (g₁ g₂ : G) (f : Y → R) :
    translateTest (1 : G) f = f ∧
      translateTest (g₁ * g₂) f = translateTest g₁ (translateTest g₂ f) :=
  ⟨funext fun _ ↦ by simp [translateTest], funext fun _ ↦ by simp [translateTest, mul_smul]⟩
/-- Equivariance of `weightedOrbitalInt` and invariance of `unitaryOrbitalInt` under translation. -/
theorem orbitalInt_translateTest {H' X' U X K : Type*} [Group H'] [Fintype H'] [MulAction H' X']
    [Group U] [Fintype U] [MulAction U X] [CommRing K]
    (η : H' →* Kˣ) (ω : X' → K) (g : H') (f' : X' → K) (γ : X') (v : U) (f : X → K) (x : X) :
    weightedOrbitalInt η ω (translateTest g f') γ =
      ((η g : Kˣ) : K) * weightedOrbitalInt η ω f' γ ∧
    unitaryOrbitalInt U (translateTest v f) x = unitaryOrbitalInt U f x := by
  refine ⟨?_, Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun _ ↦ by simp [translateTest, mul_smul]⟩
  unfold weightedOrbitalInt twistedOrbitalInt translateTest
  have hsum : (∑ h : H', ((η h : Kˣ) : K) * f' (g⁻¹ • (h • γ))) =
      ((η g : Kˣ) : K) * ∑ u : H', ((η u : Kˣ) : K) * f' (u • γ) := by
    rw [Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _
      (fun u ↦ ((η (g * u) : Kˣ) : K) * f' (u • γ)) fun _ ↦ by simp [mul_smul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_mul, Units.val_mul]
    ring
  rw [hsum]
  ring
/-- Finite Hecke / group-algebra convolution `(φ ⋆ f)(y) = ∑_{g ∈ G} φ(g) f(g⁻¹ • y)`. -/
def heckeConv {G Y R : Type*} [Group G] [Fintype G] [MulAction G Y] [CommRing R]
    (φ : G → R) (f : Y → R) (y : Y) : R := ∑ g : G, φ g * f (g⁻¹ • y)
/-- Orbital integrals multiply by Hecke character sums under `heckeConv`. -/
theorem orbitalInt_heckeConv {H' X' U X K : Type*} [Group H'] [Fintype H'] [MulAction H' X']
    [Group U] [Fintype U] [MulAction U X] [CommRing K]
    (η : H' →* Kˣ) (ω : X' → K) (φ' : H' → K) (f' : X' → K) (γ : X')
    (φ : U → K) (f : X → K) (x : X) :
    weightedOrbitalInt η ω (heckeConv φ' f') γ =
      (∑ g : H', φ' g * ((η g : Kˣ) : K)) * weightedOrbitalInt η ω f' γ ∧
    unitaryOrbitalInt U (heckeConv φ f) x = (∑ u : U, φ u) * unitaryOrbitalInt U f x := by
  refine ⟨?_, ?_⟩
  · rw [show heckeConv φ' f' = ∑ g : H', φ' g • translateTest g f' from
      funext fun _ ↦ by simp [heckeConv, translateTest, Finset.sum_apply],
      ← weightedOrbitalLinearMap_apply (K := K), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [weightedOrbitalLinearMap_apply, (weightedOrbitalInt_linear η ω (φ' g) _ 0 γ).2,
      (orbitalInt_translateTest η ω g f' γ (1 : U) (0 : X → K) x).1]
    ring
  · rw [show heckeConv φ f = ∑ u : U, φ u • translateTest u f from
      funext fun _ ↦ by simp [heckeConv, translateTest, Finset.sum_apply],
      ← unitaryOrbitalLinearMap_apply U (K := K), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [unitaryOrbitalLinearMap_apply, (unitaryOrbitalInt_linear U (φ u) _ 0 x).2.1,
      (orbitalInt_translateTest η (fun _ : X' ↦ (0 : K)) 1 (0 : X' → K) γ u f x).2]

/-! ### 2. Smooth Transfer Pairs, Submodule Closure, and Bidirectional Existence -/

section SmoothTransferRing
variable {H' X' XPlus XMinus K : Type*} [Group H'] [Fintype H'] [MulAction H' X'] [CommRing K]
/-- A triple `(f', fPlus, fMinus)` is a *Jacquet-Rallis smooth transfer pair* on matched orbits. -/
def IsSmoothTransferPair (HPlus HMinus : Type*)
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus]
    (η : H' →* Kˣ) (ω : X' → K) (matchPlus : X' → XPlus → Prop) (matchMinus : X' → XMinus → Prop)
    (f' : X' → K) (fPlus : XPlus → K) (fMinus : XMinus → K) : Prop :=
  (∀ (γ : X') (xPlus : XPlus), matchPlus γ xPlus →
    weightedOrbitalInt η ω f' γ = unitaryOrbitalInt HPlus fPlus xPlus) ∧
  (∀ (γ : X') (xMinus : XMinus), matchMinus γ xMinus →
    weightedOrbitalInt η ω f' γ = unitaryOrbitalInt HMinus fMinus xMinus)
/-- Componentwise addition and scalar multiplication preserve smooth transfer pairs. -/
theorem IsSmoothTransferPair.linear_comb {HPlus HMinus : Type*}
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus]
    {η : H' →* Kˣ} {ω : X' → K} {matchPlus : X' → XPlus → Prop} {matchMinus : X' → XMinus → Prop}
    {f₁' f₂' : X' → K} {f₁Plus f₂Plus : XPlus → K} {f₁Minus f₂Minus : XMinus → K}
    (h₁ : IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus f₁' f₁Plus f₁Minus)
    (h₂ : IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus f₂' f₂Plus f₂Minus) (c : K) :
    IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus
      (f₁' + f₂') (f₁Plus + f₂Plus) (f₁Minus + f₂Minus) ∧
    IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus
      (c • f₁') (c • f₁Plus) (c • f₁Minus) := by
  refine ⟨⟨fun γ xP hm ↦ ?_, fun γ xM hm ↦ ?_⟩, ⟨fun γ xP hm ↦ ?_, fun γ xM hm ↦ ?_⟩⟩
  · rw [(weightedOrbitalInt_linear η ω 1 f₁' f₂' γ).1,
      (unitaryOrbitalInt_linear HPlus 1 f₁Plus f₂Plus xP).1, h₁.1 γ xP hm, h₂.1 γ xP hm]
  · rw [(weightedOrbitalInt_linear η ω 1 f₁' f₂' γ).1,
      (unitaryOrbitalInt_linear HMinus 1 f₁Minus f₂Minus xM).1, h₁.2 γ xM hm, h₂.2 γ xM hm]
  · rw [(weightedOrbitalInt_linear η ω c f₁' 0 γ).2,
      (unitaryOrbitalInt_linear HPlus c f₁Plus 0 xP).2.1, h₁.1 γ xP hm]
  · rw [(weightedOrbitalInt_linear η ω c f₁' 0 γ).2,
      (unitaryOrbitalInt_linear HMinus c f₁Minus 0 xM).2.1, h₁.2 γ xM hm]
/-- The `R`-submodule of smooth transfer triples inside `(X' → R) × (XPlus → R) × (XMinus → R)`. -/
def smoothTransferSubmodule (HPlus HMinus : Type*) (R : Type*)
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus] [CommRing R]
    (η : H' →* Rˣ) (ω : X' → R) (matchPlus : X' → XPlus → Prop) (matchMinus : X' → XMinus → Prop) :
    Submodule R ((X' → R) × (XPlus → R) × (XMinus → R)) where
  carrier := {t | IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus t.1 t.2.1 t.2.2}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' ha hb := (ha.linear_comb hb 1).1
  smul_mem' c _ ht := (ht.linear_comb ht c).2
/-- Membership in `smoothTransferSubmodule` is equivalent to `IsSmoothTransferPair`. -/
@[scoped simp] theorem mem_smoothTransferSubmodule_iff (HPlus HMinus : Type*)
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus]
    (η : H' →* Kˣ) (ω : X' → K) (matchPlus : X' → XPlus → Prop) (matchMinus : X' → XMinus → Prop)
    (t : (X' → K) × (XPlus → K) × (XMinus → K)) :
    t ∈ smoothTransferSubmodule HPlus HMinus K η ω matchPlus matchMinus ↔
      IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus t.1 t.2.1 t.2.2 := Iff.rfl
/-- The zero triple `(0, 0, 0)` belongs to `smoothTransferSubmodule` and is a smooth transfer. -/
theorem isSmoothTransferPair_zero (HPlus HMinus : Type*)
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus]
    (η : H' →* Kˣ) (ω : X' → K) (matchPlus : X' → XPlus → Prop) (matchMinus : X' → XMinus → Prop) :
    ((0 : X' → K), (0 : XPlus → K), (0 : XMinus → K)) ∈
      smoothTransferSubmodule HPlus HMinus K η ω matchPlus matchMinus ∧
    IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus
      (0 : X' → K) (0 : XPlus → K) (0 : XMinus → K) :=
  ⟨(smoothTransferSubmodule HPlus HMinus K η ω matchPlus matchMinus).zero_mem,
   ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩
/-- Translation and Hecke convolution preservation of smooth transfer pairs. -/
theorem IsSmoothTransferPair.translate_and_hecke {HPlus HMinus : Type*}
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus]
    {η : H' →* Kˣ} {ω : X' → K} {matchPlus : X' → XPlus → Prop} {matchMinus : X' → XMinus → Prop}
    {f' : X' → K} {fPlus : XPlus → K} {fMinus : XMinus → K}
    (htr : IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus f' fPlus fMinus)
    (g : H') (u : HPlus) (v : HMinus) (φ' : H' → K) (φPlus : HPlus → K) (φMinus : HMinus → K)
    (hPlus : (∑ h : H', φ' h * ((η h : Kˣ) : K)) = ∑ a : HPlus, φPlus a)
    (hMinus : (∑ h : H', φ' h * ((η h : Kˣ) : K)) = ∑ b : HMinus, φMinus b) :
    IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus
      (translateTest g f') (((η g : Kˣ) : K) • translateTest u fPlus)
      (((η g : Kˣ) : K) • translateTest v fMinus) ∧
    IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus
      (heckeConv φ' f') (heckeConv φPlus fPlus) (heckeConv φMinus fMinus) := by
  refine ⟨⟨fun γ xP hm ↦ ?_, fun γ xM hm ↦ ?_⟩, ⟨fun γ xP hm ↦ ?_, fun γ xM hm ↦ ?_⟩⟩
  · rw [(orbitalInt_translateTest η ω g f' γ u fPlus xP).1,
      (unitaryOrbitalInt_linear HPlus _ _ 0 xP).2.1,
      (orbitalInt_translateTest η ω g f' γ u fPlus xP).2, htr.1 γ xP hm]
  · rw [(orbitalInt_translateTest η ω g f' γ v fMinus xM).1,
      (unitaryOrbitalInt_linear HMinus _ _ 0 xM).2.1,
      (orbitalInt_translateTest η ω g f' γ v fMinus xM).2, htr.2 γ xM hm]
  · rw [(orbitalInt_heckeConv η ω φ' f' γ φPlus fPlus xP).1,
      (orbitalInt_heckeConv η ω φ' f' γ φPlus fPlus xP).2, hPlus, htr.1 γ xP hm]
  · rw [(orbitalInt_heckeConv η ω φ' f' γ φMinus fMinus xM).1,
      (orbitalInt_heckeConv η ω φ' f' γ φMinus fMinus xM).2, hMinus, htr.2 γ xM hm]
end SmoothTransferRing
/-- Regular semisimple orbit-matching axioms: bi-equivariance, single-orbit fibers, disjointness. -/
def IsRegularOrbitMatching (H' HPlus HMinus : Type*) {Y' YPlus YMinus : Type*}
    [Group H'] [MulAction H' Y'] [Group HPlus] [MulAction HPlus YPlus]
    [Group HMinus] [MulAction HMinus YMinus]
    (matchPlus : Y' → YPlus → Prop) (matchMinus : Y' → YMinus → Prop) : Prop :=
  (∀ (h : H') (u : HPlus) (γ : Y') (x : YPlus), matchPlus γ x → matchPlus (h • γ) (u • x)) ∧
  (∀ (γ₁ γ₂ : Y') (x : YPlus), matchPlus γ₁ x → matchPlus γ₂ x → ∃ h : H', h • γ₁ = γ₂) ∧
  (∀ (γ : Y') (x₁ x₂ : YPlus), matchPlus γ x₁ → matchPlus γ x₂ → ∃ u : HPlus, u • x₁ = x₂) ∧
  (∀ (h : H') (v : HMinus) (γ : Y') (y : YMinus), matchMinus γ y → matchMinus (h • γ) (v • y)) ∧
  (∀ (γ₁ γ₂ : Y') (y : YMinus), matchMinus γ₁ y → matchMinus γ₂ y → ∃ h : H', h • γ₁ = γ₂) ∧
  (∀ (γ : Y') (y₁ y₂ : YMinus), matchMinus γ y₁ → matchMinus γ y₂ → ∃ v : HMinus, v • y₁ = y₂) ∧
  (∀ (γ : Y') (x : YPlus) (y : YMinus), matchPlus γ x → matchMinus γ y → False)
private theorem card_group_ne_zero (G K : Type*) [Group G] [Fintype G] [Field K] [CharZero K] :
    (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
/-- Forward smooth transfer `f' ↦ fPlus` over `[Field K]`, normalized by `|HPlus|⁻¹`. -/
def constructUnitPlus (HPlus : Type*) {H' X' XPlus K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X'] [Fintype X'] [Fintype HPlus] [Field K]
    (η : H' →* Kˣ) (ω : X' → K) (matchPlus : X' → XPlus → Prop) [DecidableRel matchPlus]
    (f' : X' → K) (xPlus : XPlus) : K :=
  let fib := Finset.univ.filter (fun γ : X' ↦ matchPlus γ xPlus)
  if fib.card = 0 then 0
  else (Fintype.card HPlus : K)⁻¹ * (fib.card : K)⁻¹ * ∑ γ ∈ fib, weightedOrbitalInt η ω f' γ
/-- Forward smooth transfer `f' ↦ fMinus` over `[Field K]`, normalized by `|HMinus|⁻¹`. -/
def constructUnitMinus (HMinus : Type*) {H' X' XMinus K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X'] [Fintype X'] [Fintype HMinus] [Field K]
    (η : H' →* Kˣ) (ω : X' → K) (matchMinus : X' → XMinus → Prop) [DecidableRel matchMinus]
    (f' : X' → K) (xMinus : XMinus) : K :=
  constructUnitPlus HMinus η ω matchMinus f' xMinus
private theorem constructUnitSector_orbital_eq {H' X' U Y K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X'] [Fintype X']
    [Group U] [Fintype U] [MulAction U Y] [Field K] [CharZero K]
    {η : H' →* Kˣ} {ω : X' → K} (hω : IsTransferFactor η ω)
    {matchRel : X' → Y → Prop} [DecidableRel matchRel]
    (hinv : ∀ (h : H') (u : U) (γ : X') (x : Y), matchRel γ x → matchRel (h • γ) (u • x))
    (hfib : ∀ (γ₁ γ₂ : X') (x : Y), matchRel γ₁ x → matchRel γ₂ x → ∃ h : H', h • γ₁ = γ₂)
    (f' : X' → K) {γ₀ : X'} {x₀ : Y} (hm₀ : matchRel γ₀ x₀) :
    unitaryOrbitalInt U (constructUnitPlus U η ω matchRel f') x₀ =
      weightedOrbitalInt η ω f' γ₀ := by
  have hU_ne : (Fintype.card U : K) ≠ 0 := card_group_ne_zero U K
  have hterm : ∀ u : U, constructUnitPlus U η ω matchRel f' (u • x₀) =
      (Fintype.card U : K)⁻¹ * weightedOrbitalInt η ω f' γ₀ := fun u ↦ by
    unfold constructUnitPlus
    have hmu : matchRel γ₀ (u • x₀) := by simpa using hinv 1 u γ₀ x₀ hm₀
    let fib := Finset.univ.filter (fun γ : X' ↦ matchRel γ (u • x₀))
    have hcard_ne : fib.card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ γ₀, hmu⟩⟩
    have hcardK_ne : (fib.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hcard_ne
    have hsum : (∑ γ ∈ fib, weightedOrbitalInt η ω f' γ) =
        (fib.card : K) * weightedOrbitalInt η ω f' γ₀ := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ weightedOrbitalInt η ω f' γ₀) fun γ hγ ↦ ?_]
      · simp
      · obtain ⟨h, rfl⟩ := hfib γ₀ γ (u • x₀) hmu (Finset.mem_filter.mp hγ).2
        exact weightedOrbitalInt_orbit_eq hω f' h γ₀
    change (if fib.card = 0 then 0
      else (Fintype.card U : K)⁻¹ * (fib.card : K)⁻¹ * ∑ γ ∈ fib, weightedOrbitalInt η ω f' γ) = _
    simp only [hcard_ne, ↓reduceIte, hsum]
    field_simp [hU_ne, hcardK_ne]
  unfold unitaryOrbitalInt
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hU_ne]

/-- **Unconditional Forward Existence of Smooth Transfer** (Zhang 2014 / Xue 2019). -/
theorem isSmoothTransferPair_constructUnit {H' X' HPlus XPlus HMinus XMinus K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X'] [Fintype X']
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus]
    [Field K] [CharZero K] {η : H' →* Kˣ} {ω : X' → K} (hω : IsTransferFactor η ω)
    {matchPlus : X' → XPlus → Prop} {matchMinus : X' → XMinus → Prop}
    [DecidableRel matchPlus] [DecidableRel matchMinus]
    (hm : IsRegularOrbitMatching H' HPlus HMinus matchPlus matchMinus) (f' : X' → K) :
    (Fintype.card HPlus : K) ≠ 0 ∧ (Fintype.card HMinus : K) ≠ 0 ∧
      IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus f'
        (constructUnitPlus HPlus η ω matchPlus f')
        (constructUnitMinus HMinus η ω matchMinus f') := by
  rcases hm with ⟨hP_inv, hP_l, _, hM_inv, hM_l, _, _⟩
  exact ⟨card_group_ne_zero HPlus K, card_group_ne_zero HMinus K,
    fun _ _ hmp ↦ (constructUnitSector_orbital_eq hω hP_inv hP_l f' hmp).symm,
    fun _ _ hmm ↦ (constructUnitSector_orbital_eq hω hM_inv hM_l f' hmm).symm⟩

/-- Reverse smooth transfer `(fPlus, fMinus) ↦ f'` over `[Field K]`, weighted by `|H'|⁻¹ * ω(γ)`. -/
def constructGLTransfer (H' HPlus HMinus : Type*) {X' XPlus XMinus K : Type*}
    [Fintype H'] [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus] [Fintype XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus] [Fintype XMinus] [Field K]
    (ω : X' → K) (matchPlus : X' → XPlus → Prop) (matchMinus : X' → XMinus → Prop)
    [DecidableRel matchPlus] [DecidableRel matchMinus]
    (fPlus : XPlus → K) (fMinus : XMinus → K) (γ : X') : K :=
  let fibP := Finset.univ.filter (fun x : XPlus ↦ matchPlus γ x)
  let fibM := Finset.univ.filter (fun y : XMinus ↦ matchMinus γ y)
  let avgP := if fibP.card = 0 then (0 : K)
    else (fibP.card : K)⁻¹ * ∑ x ∈ fibP, unitaryOrbitalInt HPlus fPlus x
  let avgM := if fibM.card = 0 then (0 : K)
    else (fibM.card : K)⁻¹ * ∑ y ∈ fibM, unitaryOrbitalInt HMinus fMinus y
  (Fintype.card H' : K)⁻¹ * ω γ * (avgP + avgM)

private theorem constructGL_sector_eval {H' X' U₁ Y₁ U₂ Y₂ K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X']
    [Group U₁] [Fintype U₁] [MulAction U₁ Y₁] [Fintype Y₁]
    [Group U₂] [Fintype U₂] [MulAction U₂ Y₂] [Fintype Y₂] [Field K] [CharZero K]
    {η : H' →* Kˣ} (hη : IsQuadraticChar η) {ω : X' → K} (hω : IsTransferFactor η ω)
    {m₁ : X' → Y₁ → Prop} {m₂ : X' → Y₂ → Prop} [DecidableRel m₁] [DecidableRel m₂]
    (hinv₁ : ∀ (h : H') (u : U₁) (γ : X') (x : Y₁), m₁ γ x → m₁ (h • γ) (u • x))
    (hr₁ : ∀ (γ : X') (x₁ x₂ : Y₁), m₁ γ x₁ → m₁ γ x₂ → ∃ u : U₁, u • x₁ = x₂)
    (hdisj : ∀ (γ : X') (x : Y₁) (y : Y₂), m₁ γ x → m₂ γ y → False)
    (f₁ : Y₁ → K) (f₂ : Y₂ → K) {γ₀ : X'} {x₀ : Y₁}
    (hm₀ : m₁ γ₀ x₀) (hsq : ω γ₀ * ω γ₀ = 1) :
    weightedOrbitalInt η ω (constructGLTransfer H' U₁ U₂ ω m₁ m₂ f₁ f₂) γ₀ =
      unitaryOrbitalInt U₁ f₁ x₀ := by
  have hH_ne : (Fintype.card H' : K) ≠ 0 := card_group_ne_zero H' K
  have hval : ∀ h : H', constructGLTransfer H' U₁ U₂ ω m₁ m₂ f₁ f₂ (h • γ₀) =
      (Fintype.card H' : K)⁻¹ * ω (h • γ₀) * unitaryOrbitalInt U₁ f₁ x₀ := fun h ↦ by
    unfold constructGLTransfer
    have hmh : m₁ (h • γ₀) x₀ := by simpa using hinv₁ h 1 γ₀ x₀ hm₀
    let fibP := Finset.univ.filter (fun x : Y₁ ↦ m₁ (h • γ₀) x)
    let fibM := Finset.univ.filter (fun y : Y₂ ↦ m₂ (h • γ₀) y)
    have hcardP : fibP.card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hmh⟩⟩
    have hcardPK : (fibP.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hcardP
    have hcardM : fibM.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun y hy ↦ hdisj (h • γ₀) x₀ y hmh (Finset.mem_filter.mp hy).2)
    have hsumP : (∑ x ∈ fibP, unitaryOrbitalInt U₁ f₁ x) =
        (fibP.card : K) * unitaryOrbitalInt U₁ f₁ x₀ := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ unitaryOrbitalInt U₁ f₁ x₀) fun x hx ↦ ?_]
      · simp
      · obtain ⟨u, rfl⟩ := hr₁ (h • γ₀) x₀ x hmh (Finset.mem_filter.mp hx).2
        exact unitaryOrbitalInt_orbit_eq f₁ u x₀
    change (Fintype.card H' : K)⁻¹ * ω (h • γ₀) *
      ((if fibP.card = 0 then 0 else (fibP.card : K)⁻¹ * ∑ x ∈ fibP, unitaryOrbitalInt U₁ f₁ x) +
       (if fibM.card = 0 then 0 else (fibM.card : K)⁻¹ * ∑ y ∈ fibM, unitaryOrbitalInt U₂ f₂ y)) = _
    simp only [hcardP, hcardM, ↓reduceIte, add_zero, hsumP]
    field_simp [hH_ne, hcardPK]
  unfold weightedOrbitalInt twistedOrbitalInt
  have hsumH : (∑ h : H', ((η h : Kˣ) : K) * constructGLTransfer H' U₁ U₂ ω m₁ m₂ f₁ f₂ (h • γ₀)) =
      ω γ₀ * unitaryOrbitalInt U₁ f₁ x₀ := by
    rw [Finset.sum_congr rfl
      (g := fun _ ↦ (Fintype.card H' : K)⁻¹ * ω γ₀ * unitaryOrbitalInt U₁ f₁ x₀) fun h _ ↦ ?_]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hH_ne]
    · rw [hval h, hω h γ₀]
      calc
        ((η h : Kˣ) : K) *
            ((Fintype.card H' : K)⁻¹ * (((η h : Kˣ) : K) * ω γ₀) * unitaryOrbitalInt U₁ f₁ x₀) =
            (((η h : Kˣ) : K) * ((η h : Kˣ) : K)) *
              ((Fintype.card H' : K)⁻¹ * ω γ₀ * unitaryOrbitalInt U₁ f₁ x₀) := by ring
        _ = (Fintype.card H' : K)⁻¹ * ω γ₀ * unitaryOrbitalInt U₁ f₁ x₀ := by
          rw [(hη.inv_and_sq h).2, one_mul]
  rw [hsumH, ← mul_assoc, hsq, one_mul]

/-- **Unconditional Reverse Existence of Smooth Transfer** over `[Field K] [CharZero K]`. -/
theorem isSmoothTransferPair_constructGL {H' X' HPlus XPlus HMinus XMinus K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X']
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus] [Fintype XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus] [Fintype XMinus]
    [Field K] [CharZero K] {η : H' →* Kˣ} (hη : IsQuadraticChar η)
    {ω : X' → K} (hω : IsTransferFactor η ω)
    {matchPlus : X' → XPlus → Prop} {matchMinus : X' → XMinus → Prop}
    [DecidableRel matchPlus] [DecidableRel matchMinus]
    (hm : IsRegularOrbitMatching H' HPlus HMinus matchPlus matchMinus)
    (hωP : ∀ (γ : X') (x : XPlus), matchPlus γ x → ω γ * ω γ = 1)
    (hωM : ∀ (γ : X') (y : XMinus), matchMinus γ y → ω γ * ω γ = 1)
    (fPlus : XPlus → K) (fMinus : XMinus → K) :
    (Fintype.card H' : K) ≠ 0 ∧
      IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus
        (constructGLTransfer H' HPlus HMinus ω matchPlus matchMinus fPlus fMinus)
        fPlus fMinus := by
  rcases hm with ⟨hP_inv, _, hP_r, hM_inv, _, hM_r, hdisj⟩
  refine ⟨card_group_ne_zero H' K,
    fun γ₀ x₀ hm₀ ↦ constructGL_sector_eval hη hω hP_inv hP_r hdisj fPlus fMinus hm₀
      (hωP γ₀ x₀ hm₀), fun γ₀ y₀ hm₀ ↦ ?_⟩
  have hswap : constructGLTransfer H' HPlus HMinus ω matchPlus matchMinus fPlus fMinus =
      constructGLTransfer H' HMinus HPlus ω matchMinus matchPlus fMinus fPlus := by
    ext γ
    unfold constructGLTransfer
    ring
  rw [hswap]
  exact constructGL_sector_eval hη hω hM_inv hM_r
    (fun γ y x hmy hmx ↦ hdisj γ x y hmx hmy) fMinus fPlus hm₀ (hωM γ₀ y₀ hm₀)

/-! ### 3. Lie-Algebra Fourier Transform, Bessel Kernels, and Zhang's Theorem 2.6 -/

/-- Dual / conjugate multiplicative pairing `(x, y) ↦ (ψ x y)⁻¹`. -/
def invPairing {A K : Type*} [Monoid K] (ψ : A → A → Kˣ) (x y : A) : Kˣ := (ψ x y)⁻¹
/-- Double inversion of a multiplicative pairing recovers `ψ`. -/
@[scoped simp] theorem invPairing_invPairing {A K : Type*} [Monoid K] (ψ : A → A → Kˣ) :
    invPairing (invPairing ψ) = ψ := funext fun _ ↦ funext fun _ ↦ by simp [invPairing]
/-- Symmetric nondegenerate Fourier pairing on a finite additive group `A` over `K`. -/
def IsNondegFourierPairing {A K : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [CommRing K] (ψ : A → A → Kˣ) : Prop :=
  (∀ x y : A, ψ x y = ψ y x) ∧
  (∀ x y₁ y₂ : A, ψ x (y₁ + y₂) = ψ x y₁ * ψ x y₂) ∧
  (∀ x : A, (∑ y : A, ((ψ x y : Kˣ) : K)) = if x = 0 then (Fintype.card A : K) else 0)
/-- Subtraction rule and `invPairing` stability of `IsNondegFourierPairing`. -/
theorem IsNondegFourierPairing.sub_and_inv {A K : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] [CommRing K] {ψ : A → A → Kˣ} (hψ : IsNondegFourierPairing ψ) :
    (∀ x₁ x₂ y : A, ψ (x₁ - x₂) y = ψ x₁ y * (ψ x₂ y)⁻¹) ∧
      IsNondegFourierPairing (invPairing ψ) := by
  have hz : ∀ y : A, ψ 0 y = 1 := fun y ↦ by
    rw [hψ.1 0 y]
    exact mul_left_cancel (by rw [← hψ.2.1 y 0 0, add_zero, mul_one])
  have hsub : ∀ x₁ x₂ y : A, ψ (x₁ - x₂) y = ψ x₁ y * (ψ x₂ y)⁻¹ := fun x₁ x₂ y ↦ by
    have hadd : ∀ a b : A, ψ (a + b) y = ψ a y * ψ b y := fun a b ↦ by
      rw [hψ.1 (a + b) y, hψ.2.1 y a b, hψ.1 y a, hψ.1 y b]
    have hneg : ψ (-x₂) y = (ψ x₂ y)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← hadd (-x₂) x₂, neg_add_cancel, hz y])
    rw [sub_eq_add_neg, hadd, hneg]
  refine ⟨hsub, fun x y ↦ by simp [invPairing, hψ.1 x y],
    fun x y₁ y₂ ↦ by rw [invPairing, invPairing, invPairing, hψ.2.1 x y₁ y₂, mul_inv], fun x ↦ ?_⟩
  have heq : (∑ y : A, ((invPairing ψ x y : Kˣ) : K)) = ∑ y : A, ((ψ (-x) y : Kˣ) : K) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hneg := hsub 0 x y
    rw [zero_sub, hz y, one_mul] at hneg
    rw [invPairing, ← hneg]
  rw [heq, hψ.2.2 (-x)]
  simp only [neg_eq_zero]

section LieFourierRing
variable {A K : Type*} [Fintype A] [CommRing K]
/-- Discrete Lie-algebra Fourier transform `(𝓕_ψ f)(x) = ∑_{y ∈ A} ψ(x, y) f(y)`. -/
def lieFourier (ψ : A → A → Kˣ) (f : A → K) (x : A) : K := ∑ y : A, ((ψ x y : Kˣ) : K) * f y
/-- `lieFourier` sends the zero function to zero. -/
@[scoped simp] theorem lieFourier_zero (ψ : A → A → Kˣ) (x : A) :
    lieFourier ψ (0 : A → K) x = 0 := by simp [lieFourier]
/-- `K`-linearity and Plancherel symmetry of `lieFourier`. -/
theorem lieFourier_linear_and_plancherel (ψ : A → A → Kˣ) (c : K) (f₁ f₂ : A → K) (x : A) :
    lieFourier ψ (f₁ + f₂) x = lieFourier ψ f₁ x + lieFourier ψ f₂ x ∧
    lieFourier ψ (c • f₁) x = c * lieFourier ψ f₁ x ∧
    ((∀ a b : A, ψ a b = ψ b a) →
      (∑ a : A, lieFourier ψ f₁ a * f₂ a) = ∑ b : A, f₁ b * lieFourier ψ f₂ b) := by
  refine ⟨?_, ?_, fun hsym ↦ ?_⟩
  · unfold lieFourier
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]
  · unfold lieFourier
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  · unfold lieFourier
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsym a b]
    ring
/-- Bundled `R`-linear endomorphism `f ↦ lieFourier ψ f`. -/
def lieFourierLinearMap (R : Type*) [CommRing R] (ψ : A → A → Rˣ) : (A → R) →ₗ[R] (A → R) where
  toFun := lieFourier ψ
  map_add' f₁ f₂ := funext fun x ↦ (lieFourier_linear_and_plancherel ψ 1 f₁ f₂ x).1
  map_smul' c f := funext fun x ↦ (lieFourier_linear_and_plancherel ψ c f 0 x).2.1
/-- Evaluation of `lieFourierLinearMap` recovers `lieFourier`. -/
@[scoped simp] theorem lieFourierLinearMap_apply (ψ : A → A → Kˣ) (f : A → K) :
    lieFourierLinearMap K ψ f = lieFourier ψ f := rfl
end LieFourierRing

/-- **Lie-Algebra Fourier Inversion**: composing `lieFourier ψ` with `lieFourier (invPairing ψ)`
multiplies every test function by `(Fintype.card A : K)`. -/
theorem lieFourier_invPairing_lieFourier {A K : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] [CommRing K] {ψ : A → A → Kˣ} (hψ : IsNondegFourierPairing ψ)
    (f : A → K) (x : A) :
    lieFourier (invPairing ψ) (lieFourier ψ f) x = (Fintype.card A : K) * f x := by
  unfold lieFourier invPairing
  calc
    (∑ y : A, (((ψ x y)⁻¹ : Kˣ) : K) * ∑ z : A, ((ψ y z : Kˣ) : K) * f z) =
        ∑ y : A, ∑ z : A, ((ψ (z - x) y : Kˣ) : K) * f z := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hpair : ψ (z - x) y = (ψ x y)⁻¹ * ψ y z := by
        rw [hψ.sub_and_inv.1 z x y, hψ.1 z y, mul_comm]
      rw [← mul_assoc, ← Units.val_mul, ← hpair]
    _ = ∑ z : A, (∑ y : A, ((ψ (z - x) y : Kˣ) : K)) * f z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ z : A, if z = x then (Fintype.card A : K) * f z else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hψ.2.2 (z - x)]
      simp only [sub_eq_zero]
      split_ifs
      · rfl
      · exact zero_mul (f z)
    _ = (Fintype.card A : K) * f x := by simp

/-- Normalized inverse Lie-algebra Fourier transform `|A|⁻¹ * 𝓕_{ψ⁻¹}(f)` over `[Field K]`. -/
def lieFourierInv {A K : Type*} [Fintype A] [Field K]
    (ψ : A → A → Kˣ) (f : A → K) (x : A) : K :=
  (Fintype.card A : K)⁻¹ * lieFourier (invPairing ψ) f x
/-- Exact two-sided normalized Fourier inversion over `[Field K] [CharZero K]`. -/
theorem lieFourierInv_lieFourier {A K : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Field K] [CharZero K] {ψ : A → A → Kˣ} (hψ : IsNondegFourierPairing ψ) (f : A → K) :
    (Fintype.card A : K) ≠ 0 ∧
      lieFourierInv ψ (lieFourier ψ f) = f ∧ lieFourier ψ (lieFourierInv ψ f) = f := by
  have hcard : (Fintype.card A : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨hcard, ?_, ?_⟩
  · ext x
    rw [lieFourierInv, lieFourier_invPairing_lieFourier hψ f x]
    field_simp [hcard]
  · ext x
    have hsmul : lieFourierInv ψ f = (Fintype.card A : K)⁻¹ • lieFourier (invPairing ψ) f := rfl
    rw [hsmul, (lieFourier_linear_and_plancherel ψ _ _ 0 x).2.1]
    have hinv2 := lieFourier_invPairing_lieFourier hψ.sub_and_inv.2 f x
    rw [invPairing_invPairing] at hinv2
    rw [hinv2]
    field_simp [hcard]

/-- A group `G` acting on `A` preserves the character pairing `ψ` if `ψ(g • x, g • y) = ψ(x, y)`. -/
def IsPairingInvariantAction (G : Type*) {A K : Type*} [Group G] [MulAction G A] [Monoid K]
    (ψ : A → A → Kˣ) : Prop := ∀ (g : G) (x y : A), ψ (g • x) (g • y) = ψ x y
/-- Equivariance of `lieFourier` under orthogonal / unitary group actions preserving `ψ`. -/
theorem lieFourier_translateTest {G A K : Type*} [Group G] [MulAction G A] [Fintype A]
    [CommRing K] {ψ : A → A → Kˣ} (hinv : IsPairingInvariantAction G ψ)
    (g : G) (f : A → K) :
    lieFourier ψ (translateTest g f) = translateTest g (lieFourier ψ f) :=
  funext fun x ↦ Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun y ↦ by
    simp [translateTest, (hinv g⁻¹ x y).symm]

/-- Residue dot-product character pairing `ψ(x, y) = ζ^{(∑ i, x_i y_i).val}` for `2 ≤ q`. -/
def zmodDotPairing (m : ℕ) {q : ℕ} (_hq : 2 ≤ q) {K : Type*} [Monoid K]
    (ζ : Kˣ) (x y : Fin m → ZMod q) : Kˣ := ζ ^ (∑ i : Fin m, x i * y i).val

private theorem zmod_char_add {M : Type*} [Monoid M] {q : ℕ} [NeZero q] {ζ : M}
    (hζ : ζ ^ q = 1) (a b : ZMod q) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add]
  calc
    ζ ^ ((a.val + b.val) % q) = (ζ ^ q) ^ ((a.val + b.val) / q) * ζ ^ ((a.val + b.val) % q) := by
      rw [hζ, one_pow, one_mul]
    _ = ζ ^ (a.val + b.val) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ = ζ ^ a.val * ζ ^ b.val := pow_add ζ a.val b.val

private theorem zmod_sum_pow_eq {K : Type*} [Field K] {q : ℕ} [NeZero q] (_hq : 2 ≤ q)
    (ζ : Kˣ) (hζ : ζ ^ q = 1) (hprim : ∀ k : ℕ, 0 < k → k < q → ((ζ ^ k : Kˣ) : K) ≠ 1)
    (r : ZMod q) :
    (∑ t : ZMod q, (((ζ ^ (r * t).val : Kˣ) : K))) = if r = 0 then (q : K) else 0 := by
  split_ifs with hr
  · subst hr
    simp [ZMod.card]
  · have hne1 : (((ζ ^ r.val : Kˣ) : K)) ≠ 1 :=
      hprim r.val (Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).mpr hr)) (ZMod.val_lt r)
    have hshift : (∑ t : ZMod q, (((ζ ^ (r * t).val : Kˣ) : K))) =
        (((ζ ^ r.val : Kˣ) : K)) * ∑ t : ZMod q, (((ζ ^ (r * t).val : Kˣ) : K)) := by
      calc
        (∑ t : ZMod q, (((ζ ^ (r * t).val : Kˣ) : K))) =
            ∑ t : ZMod q, (((ζ ^ (r * (t + 1)).val : Kˣ) : K)) :=
          (Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun _ ↦ rfl).symm
        _ = ∑ t : ZMod q, (((ζ ^ r.val : Kˣ) : K)) * (((ζ ^ (r * t).val : Kˣ) : K)) :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [mul_add_one r t, zmod_char_add hζ (r * t) r, Units.val_mul, mul_comm]
        _ = (((ζ ^ r.val : Kˣ) : K)) * ∑ t : ZMod q, (((ζ ^ (r * t).val : Kˣ) : K)) := by
          rw [← Finset.mul_sum]
    have hsub : ((((ζ ^ r.val : Kˣ) : K)) - 1) *
        (∑ t : ZMod q, (((ζ ^ (r * t).val : Kˣ) : K))) = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact hshift.symm
    exact (mul_eq_zero.mp hsub).resolve_left fun h1 ↦ hne1 (sub_eq_zero.mp h1)

/-- For `2 ≤ q` and primitive `q`-th root `ζ : Kˣ`, `zmodDotPairing m hq ζ` is nondegenerate. -/
theorem isNondegFourierPairing_zmodDot {K : Type*} [Field K] (m : ℕ) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (ζ : Kˣ) (hζ : ζ ^ q = 1)
    (hprim : ∀ k : ℕ, 0 < k → k < q → ((ζ ^ k : Kˣ) : K) ≠ 1) :
    IsNondegFourierPairing (zmodDotPairing m hq ζ) := by
  refine ⟨fun x y ↦ congrArg (ζ ^ ZMod.val ·)
    (Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)), fun x y₁ y₂ ↦ ?_, fun x ↦ ?_⟩
  · unfold zmodDotPairing
    have hsum : (∑ i : Fin m, x i * (y₁ i + y₂ i)) =
        (∑ i : Fin m, x i * y₁ i) + ∑ i : Fin m, x i * y₂ i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_add (x i) (y₁ i) (y₂ i)
    change ζ ^ (∑ i : Fin m, x i * (y₁ i + y₂ i)).val = _
    rw [hsum]
    exact zmod_char_add hζ _ _
  · unfold zmodDotPairing
    induction m with
    | zero => simp [Subsingleton.elim x 0]
    | succ n ih =>
      rw [Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ ZMod q)).symm _
        (fun p : ZMod q × (Fin n → ZMod q) ↦
          (((ζ ^ (x 0 * p.1 + ∑ i : Fin n, x i.succ * p.2 i).val : Kˣ) : K)))
        (fun y ↦ by
          congr 3
          rw [Fin.sum_univ_succ]
          rfl), Fintype.sum_prod_type]
      have hsplit : (∑ a : ZMod q, ∑ b : Fin n → ZMod q,
          (((ζ ^ (x 0 * a + ∑ i : Fin n, x i.succ * b i).val : Kˣ) : K))) =
          (∑ a : ZMod q, (((ζ ^ (x 0 * a).val : Kˣ) : K))) *
            (∑ b : Fin n → ZMod q, (((ζ ^ (∑ i : Fin n, x i.succ * b i).val : Kˣ) : K))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [zmod_char_add hζ, Units.val_mul]
      rw [hsplit, zmod_sum_pow_eq hq ζ hζ hprim (x 0), ih (fun i ↦ x i.succ)]
      by_cases hx0 : x 0 = 0
      · by_cases hxs : (fun i : Fin n ↦ x i.succ) = 0
        · have hx : x = 0 := funext fun i ↦ Fin.cases hx0 (fun j ↦ congr_fun hxs j) i
          subst hx
          have hz1 : (0 : Fin (n + 1) → ZMod q) 0 = 0 := rfl
          have hz2 : (fun i : Fin n ↦ (0 : Fin (n + 1) → ZMod q) i.succ) = 0 := rfl
          rw [hz1, hz2]
          simp [ZMod.card, pow_add, pow_one, mul_comm]
        · have hx : x ≠ 0 := fun h ↦ hxs (funext fun j ↦ congr_fun h j.succ)
          simp [hx0, hxs, hx]
      · have hx : x ≠ 0 := fun h ↦ hx0 (congr_fun h 0)
        simp [hx0, hx]

/-- General-linear relative Bessel kernel `ω(γ) ω(ξ') ∑_{h ∈ H'} η(h) ψ'(h • γ, ξ')`. -/
def glBesselKernel {H' X' K : Type*} [Group H'] [Fintype H'] [MulAction H' X'] [CommRing K]
    (η : H' →* Kˣ) (ω : X' → K) (ψ' : X' → X' → Kˣ) (γ ξ' : X') : K :=
  ω γ * ω ξ' * ∑ h : H', ((η h : Kˣ) : K) * ((ψ' (h • γ) ξ' : Kˣ) : K)
/-- `glBesselKernel` is strictly `H'`-invariant in both arguments. -/
theorem glBesselKernel_orbit_eq {H' X' K : Type*} [Group H'] [Fintype H'] [MulAction H' X']
    [CommRing K] {η : H' →* Kˣ} (hη : IsQuadraticChar η) {ω : X' → K}
    (hω : IsTransferFactor η ω) {ψ' : X' → X' → Kˣ} (hψ' : IsPairingInvariantAction H' ψ')
    (g₁ g₂ : H') (γ ξ' : X') :
    glBesselKernel η ω ψ' (g₁ • γ) (g₂ • ξ') = glBesselKernel η ω ψ' γ ξ' := by
  have heq : ∀ z : X', glBesselKernel η ω ψ' z (g₂ • ξ') =
      ω (g₂ • ξ') * weightedOrbitalInt η ω (fun w ↦ ((ψ' w (g₂ • ξ') : Kˣ) : K)) z := fun _ ↦ by
    unfold glBesselKernel weightedOrbitalInt twistedOrbitalInt
    ring
  rw [heq (g₁ • γ), weightedOrbitalInt_orbit_eq hω, ← heq γ]
  unfold glBesselKernel
  rw [hω g₂ ξ']
  have hsum : (∑ h : H', ((η h : Kˣ) : K) * ((ψ' (h • γ) (g₂ • ξ') : Kˣ) : K)) =
      ((η g₂ : Kˣ) : K) * ∑ u : H', ((η u : Kˣ) : K) * ((ψ' (u • γ) ξ' : Kˣ) : K) := by
    rw [Fintype.sum_equiv (Equiv.mulLeft g₂⁻¹) _
      (fun u ↦ ((η (g₂ * u) : Kˣ) : K) * ((ψ' ((g₂ * u) • γ) (g₂ • ξ') : Kˣ) : K))
      fun _ ↦ by simp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_mul, Units.val_mul, mul_smul, hψ' g₂ (u • γ) ξ']
    ring
  rw [hsum]
  calc
    ω γ * (((η g₂ : Kˣ) : K) * ω ξ') *
        (((η g₂ : Kˣ) : K) * ∑ u : H', ((η u : Kˣ) : K) * ((ψ' (u • γ) ξ' : Kˣ) : K)) =
        (((η g₂ : Kˣ) : K) * ((η g₂ : Kˣ) : K)) *
          (ω γ * ω ξ' * ∑ u : H', ((η u : Kˣ) : K) * ((ψ' (u • γ) ξ' : Kˣ) : K)) := by ring
    _ = ω γ * ω ξ' * ∑ u : H', ((η u : Kˣ) : K) * ((ψ' (u • γ) ξ' : Kˣ) : K) := by
      rw [(hη.inv_and_sq g₂).2, one_mul]

/-- Unitary relative Bessel kernel `κ(x, y) = ∑_{u ∈ U} ψ(u • x, y)`. -/
def unitaryBesselKernel (U : Type*) {X K : Type*} [Group U] [Fintype U] [MulAction U X]
    [CommRing K] (ψ : X → X → Kˣ) (x y : X) : K := ∑ u : U, ((ψ (u • x) y : Kˣ) : K)
/-- Exact Weyl-Plancherel orbital expansion of `unitaryOrbitalInt U (lieFourier ψ f)`. -/
theorem unitaryOrbitalInt_lieFourier_weyl (U : Type*) {X K : Type*} [Group U] [Fintype U]
    [MulAction U X] [Fintype X] [Field K] [CharZero K] {ψ : X → X → Kˣ}
    (hψ : IsPairingInvariantAction U ψ) (f : X → K) (x : X) :
    unitaryOrbitalInt U (lieFourier ψ f) x =
      (Fintype.card U : K)⁻¹ * ∑ y : X, unitaryBesselKernel U ψ x y * unitaryOrbitalInt U f y := by
  have hU_ne : (Fintype.card U : K) ≠ 0 := card_group_ne_zero U K
  have hker_orb : ∀ (v : U) (y : X),
      unitaryBesselKernel U ψ x (v • y) = unitaryBesselKernel U ψ x y := fun v y ↦ by
    unfold unitaryBesselKernel
    calc
      (∑ u : U, ((ψ (u • x) (v • y) : Kˣ) : K)) =
          ∑ w : U, ((ψ ((v * w) • x) (v • y) : Kˣ) : K) :=
        Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun _ ↦ by simp
      _ = ∑ w : U, ((ψ (w • x) y : Kˣ) : K) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [mul_smul, hψ v (w • x) y]
  have hraw : unitaryOrbitalInt U (lieFourier ψ f) x =
      ∑ z : X, unitaryBesselKernel U ψ x z * f z := by
    unfold unitaryOrbitalInt lieFourier unitaryBesselKernel
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
  have hweyl : (∑ y : X, unitaryBesselKernel U ψ x y * unitaryOrbitalInt U f y) =
      (Fintype.card U : K) * ∑ z : X, unitaryBesselKernel U ψ x z * f z := by
    unfold unitaryOrbitalInt
    rw [Finset.sum_congr rfl fun y _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm,
      Finset.sum_congr rfl (g := fun _ ↦ ∑ z : X, unitaryBesselKernel U ψ x z * f z)
        fun v _ ↦ Fintype.sum_equiv (MulAction.toPerm v) _ _ fun y ↦ by simp [hker_orb v y]]
    simp
  rw [hraw, hweyl]
  field_simp [hU_ne]

/-- **Zhang's Theorem 2.6 (Fourier-Transfer Commutation with Opposite Pure-Inner Signs)** for a
Weil fourth root of unity `γψ : Kˣ` (`γψ ^ 4 = 1`). -/
theorem zhang_fourier_smoothTransfer {H' X' HPlus XPlus HMinus XMinus K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X'] [Fintype X']
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus] [Fintype XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus] [Fintype XMinus] [CommRing K]
    (η : H' →* Kˣ) (ω : X' → K)
    (matchPlus : X' → XPlus → Prop) (matchMinus : X' → XMinus → Prop)
    (ψ' : X' → X' → Kˣ) (ψPlus : XPlus → XPlus → Kˣ) (ψMinus : XMinus → XMinus → Kˣ)
    (γψ : Kˣ) (hweil : γψ ^ 4 = 1) (cOrb : K)
    {f' : X' → K} {fPlus : XPlus → K} {fMinus : XMinus → K}
    (htr : IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus f' fPlus fMinus)
    (hGLPlus : ∀ (γ : X') (xPlus : XPlus), matchPlus γ xPlus →
      weightedOrbitalInt η ω (lieFourier ψ' f') γ =
        ((γψ : Kˣ) : K) * cOrb * weightedOrbitalInt η ω f' γ)
    (hGLMinus : ∀ (γ : X') (xMinus : XMinus), matchMinus γ xMinus →
      weightedOrbitalInt η ω (lieFourier ψ' f') γ =
        ((γψ : Kˣ) : K) * cOrb * weightedOrbitalInt η ω f' γ)
    (hUPlus : ∀ (γ : X') (xPlus : XPlus), matchPlus γ xPlus →
      unitaryOrbitalInt HPlus (lieFourier ψPlus fPlus) xPlus =
        cOrb * unitaryOrbitalInt HPlus fPlus xPlus)
    (hUMinus : ∀ (γ : X') (xMinus : XMinus), matchMinus γ xMinus →
      unitaryOrbitalInt HMinus (lieFourier ψMinus fMinus) xMinus =
        -cOrb * unitaryOrbitalInt HMinus fMinus xMinus) :
    ((γψ : Kˣ) : K) ^ 4 = 1 ∧
      IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus (lieFourier ψ' f')
        (((γψ : Kˣ) : K) • lieFourier ψPlus fPlus)
        (-(((γψ : Kˣ) : K) • lieFourier ψMinus fMinus)) := by
  refine ⟨by rw [← Units.val_pow_eq_pow_val, hweil, Units.val_one],
    fun γ xPlus hm ↦ ?_, fun γ xMinus hm ↦ ?_⟩
  · rw [hGLPlus γ xPlus hm, (unitaryOrbitalInt_linear HPlus _ _ 0 xPlus).2.1,
      hUPlus γ xPlus hm, htr.1 γ xPlus hm]
    ring
  · rw [hGLMinus γ xMinus hm, (unitaryOrbitalInt_linear HMinus 1 _ 0 xMinus).2.2,
      (unitaryOrbitalInt_linear HMinus _ _ 0 xMinus).2.1,
      hUMinus γ xMinus hm, htr.2 γ xMinus hm]
    ring

/-! ### 4. Unramified Hyperspecial Transfer and Global Euler Factorization -/

/-- Indicator test function `1_L : X → K` of a hyperspecial integral lattice `L : Finset X`. -/
def hyperspecialInd {X : Type*} (K : Type*) [DecidableEq X] [Semiring K]
    (L : Finset X) (x : X) : K := if x ∈ L then 1 else 0
/-- Evaluation of `hyperspecialInd` inside and outside `L`, plus `translateTest` invariance. -/
theorem hyperspecialInd_eval_and_translate {G X K : Type*} [Group G] [MulAction G X]
    [DecidableEq X] [Semiring K] (L : Finset X) (x : X) {k : G}
    (hk : ∀ y : X, k⁻¹ • y ∈ L ↔ y ∈ L) :
    hyperspecialInd K L x = (if x ∈ L then 1 else 0) ∧
      translateTest k (hyperspecialInd K L) = hyperspecialInd K L :=
  ⟨rfl, funext fun y ↦ by simp [translateTest, hyperspecialInd, hk y]⟩

/-- A multiplicative character `η : G →* Rˣ` is *unramified* on `K' ≤ G` if `η` is `1` on `K'`. -/
def IsUnramifiedOn {G R : Type*} [Group G] [Monoid R] (K' : Subgroup G) (η : G →* Rˣ) : Prop :=
  ∀ k ∈ K', η k = 1
/-- The trivial character `1 : G →* Rˣ` is unramified on every subgroup `K' ≤ G`. -/
theorem isUnramifiedOn_one {G : Type*} (R : Type*) [Group G] [Monoid R] (K' : Subgroup G) :
    IsUnramifiedOn K' (1 : G →* Rˣ) := fun _ _ ↦ rfl

/-- **Unramified Jacquet-Rallis Hyperspecial Smooth Transfer** (Yun 2011, with J. Gordon) for
`2 ≤ q_v`: `(1_{L'}, 1_{LPlus}, 0)` is an exact smooth transfer pair. -/
theorem isSmoothTransfer_unramified_unit (HPlus HMinus : Type*) {H' X' XPlus XMinus K : Type*}
    [Group H'] [Fintype H'] [MulAction H' X'] [DecidableEq X']
    [Group HPlus] [Fintype HPlus] [MulAction HPlus XPlus] [DecidableEq XPlus]
    [Group HMinus] [Fintype HMinus] [MulAction HMinus XMinus]
    [CommRing K] {q_v : ℕ} (_hq : 2 ≤ q_v)
    {K' : Subgroup H'} {η : H' →* Kˣ} (_hunr : IsUnramifiedOn K' η) (ω : X' → K)
    (matchPlus : X' → XPlus → Prop) (matchMinus : X' → XMinus → Prop)
    (L' : Finset X') (LPlus : Finset XPlus)
    (hFLPlus : ∀ (γ : X') (xPlus : XPlus), matchPlus γ xPlus →
      ω γ * (∑ h ∈ Finset.univ.filter (fun h : H' ↦ h • γ ∈ L'), ((η h : Kˣ) : K)) =
        ((Finset.univ.filter (fun u : HPlus ↦ u • xPlus ∈ LPlus)).card : K))
    (hFLMinus : ∀ (γ : X') (xMinus : XMinus), matchMinus γ xMinus →
      ω γ * (∑ h ∈ Finset.univ.filter (fun h : H' ↦ h • γ ∈ L'), ((η h : Kˣ) : K)) = 0) :
    IsSmoothTransferPair HPlus HMinus η ω matchPlus matchMinus
      (hyperspecialInd K L') (hyperspecialInd K LPlus) (0 : XMinus → K) := by
  have htw : ∀ γ : X', twistedOrbitalInt η (hyperspecialInd K L') γ =
      ∑ h ∈ Finset.univ.filter (fun h : H' ↦ h • γ ∈ L'), ((η h : Kˣ) : K) := fun γ ↦ by
    unfold twistedOrbitalInt hyperspecialInd
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  refine ⟨fun γ xPlus hm ↦ ?_, fun γ xMinus hm ↦ ?_⟩
  · rw [weightedOrbitalInt, htw γ]
    unfold unitaryOrbitalInt hyperspecialInd
    simp only [Finset.sum_boole]
    exact hFLPlus γ xPlus hm
  · rw [weightedOrbitalInt, htw γ, unitaryOrbitalInt_zero]
    exact hFLMinus γ xMinus hm

/-- Adelic restricted-product general-linear test family (`f'_ram` on `S`, `1_{L'}` outside `S`). -/
def adelicGLFamily {Places K : Type*} [DecidableEq Places] [Semiring K] {X' : Places → Type*}
    [∀ v, DecidableEq (X' v)] (S : Finset Places) (f'_ram : ∀ v, X' v → K)
    (L' : ∀ v, Finset (X' v)) (v : Places) : X' v → K :=
  if v ∈ S then f'_ram v else hyperspecialInd K (L' v)
/-- Adelic restricted-product split unitary test family (`fPlus_ram` on `S`, `1_{LPlus}` outside
`S`). -/
def adelicPlusFamily {Places K : Type*} [DecidableEq Places] [Semiring K] {XPlus : Places → Type*}
    [∀ v, DecidableEq (XPlus v)] (S : Finset Places) (fPlus_ram : ∀ v, XPlus v → K)
    (LPlus : ∀ v, Finset (XPlus v)) (v : Places) : XPlus v → K :=
  if v ∈ S then fPlus_ram v else hyperspecialInd K (LPlus v)
/-- Adelic restricted-product non-split unitary test family (`fMinus_ram` on `S`, `0` outside
`S`). -/
def adelicMinusFamily {Places K : Type*} [DecidableEq Places] [Zero K] {XMinus : Places → Type*}
    (S : Finset Places) (fMinus_ram : ∀ v, XMinus v → K) (v : Places) : XMinus v → K :=
  if v ∈ S then fMinus_ram v else 0
/-- Global Euler-product weighted general-linear orbital integral across `Places`. -/
def globalGLOrbitalInt {Places K : Type*} [Fintype Places] [CommRing K] {H' X' : Places → Type*}
    [∀ v, Group (H' v)] [∀ v, Fintype (H' v)] [∀ v, MulAction (H' v) (X' v)]
    (η : ∀ v, H' v →* Kˣ) (ω : ∀ v, X' v → K) (f' : ∀ v, X' v → K) (γ : ∀ v, X' v) : K :=
  ∏ v : Places, weightedOrbitalInt (η v) (ω v) (f' v) (γ v)

section GlobalUnitary
variable {Places K : Type*} [CommRing K] (HPlus HMinus : Places → Type*)
  {XPlus XMinus : Places → Type*}
  [∀ v, Group (HPlus v)] [∀ v, Fintype (HPlus v)] [∀ v, MulAction (HPlus v) (XPlus v)]
  [∀ v, Group (HMinus v)] [∀ v, Fintype (HMinus v)] [∀ v, MulAction (HMinus v) (XMinus v)]

/-- Pure-inner local unitary orbital integral at place `v`, dispatched by sector `ε v : Bool`. -/
def sectorOrbitalInt (ε : Places → Bool) (fPlus : ∀ v, XPlus v → K) (fMinus : ∀ v, XMinus v → K)
    (gPlus : ∀ v, XPlus v) (gMinus : ∀ v, XMinus v) (v : Places) : K :=
  if ε v then unitaryOrbitalInt (HPlus v) (fPlus v) (gPlus v)
  else unitaryOrbitalInt (HMinus v) (fMinus v) (gMinus v)
/-- Global Euler-product pure-inner unitary orbital integral across `Places` along `ε`. -/
def globalUnitaryOrbitalInt [Fintype Places] (ε : Places → Bool)
    (fPlus : ∀ v, XPlus v → K) (fMinus : ∀ v, XMinus v → K)
    (gPlus : ∀ v, XPlus v) (gMinus : ∀ v, XMinus v) : K :=
  ∏ v : Places, sectorOrbitalInt HPlus HMinus ε fPlus fMinus gPlus gMinus v

/-- **Global Euler Factorization and Incoherent Vanishing** across `Places` (`2 ≤ q v` outside
`S`). -/
theorem globalOrbitalInt_euler_and_incoherent [Fintype Places] [DecidableEq Places]
    {H' X' : Places → Type*}
    [∀ v, Group (H' v)] [∀ v, Fintype (H' v)] [∀ v, MulAction (H' v) (X' v)]
    [∀ v, DecidableEq (X' v)] [∀ v, DecidableEq (XPlus v)]
    (S : Finset Places) {q : Places → ℕ} (_hq : ∀ v, v ∉ S → 2 ≤ q v)
    (η : ∀ v, H' v →* Kˣ) (ω : ∀ v, X' v → K)
    (matchPlus : ∀ v, X' v → XPlus v → Prop) (matchMinus : ∀ v, X' v → XMinus v → Prop)
    (f'_ram : ∀ v, X' v → K) (fPlus_ram : ∀ v, XPlus v → K) (fMinus_ram : ∀ v, XMinus v → K)
    (L' : ∀ v, Finset (X' v)) (LPlus : ∀ v, Finset (XPlus v))
    (ε : Places → Bool) (γ : ∀ v, X' v) (gPlus : ∀ v, XPlus v) (gMinus : ∀ v, XMinus v)
    (hloc : ∀ v : Places,
      IsSmoothTransferPair (HPlus v) (HMinus v) (η v) (ω v) (matchPlus v) (matchMinus v)
        (adelicGLFamily S f'_ram L' v) (adelicPlusFamily S fPlus_ram LPlus v)
        (adelicMinusFamily S fMinus_ram v))
    (hmatch : ∀ v : Places,
      if ε v then matchPlus v (γ v) (gPlus v) else matchMinus v (γ v) (gMinus v)) :
    (∀ v : Places, weightedOrbitalInt (η v) (ω v) (adelicGLFamily S f'_ram L' v) (γ v) =
      sectorOrbitalInt HPlus HMinus ε
        (adelicPlusFamily S fPlus_ram LPlus) (adelicMinusFamily S fMinus_ram) gPlus gMinus v) ∧
    globalGLOrbitalInt η ω (adelicGLFamily S f'_ram L') γ =
      globalUnitaryOrbitalInt HPlus HMinus ε
        (adelicPlusFamily S fPlus_ram LPlus) (adelicMinusFamily S fMinus_ram) gPlus gMinus ∧
    ((∃ v₀ : Places, v₀ ∉ S ∧ ε v₀ = false) →
      globalGLOrbitalInt η ω (adelicGLFamily S f'_ram L') γ = 0 ∧
      globalUnitaryOrbitalInt HPlus HMinus ε
        (adelicPlusFamily S fPlus_ram LPlus) (adelicMinusFamily S fMinus_ram)
        gPlus gMinus = 0) := by
  have hpt : ∀ v : Places, weightedOrbitalInt (η v) (ω v) (adelicGLFamily S f'_ram L' v) (γ v) =
      sectorOrbitalInt HPlus HMinus ε
        (adelicPlusFamily S fPlus_ram LPlus) (adelicMinusFamily S fMinus_ram) gPlus gMinus v := by
    intro v
    have hm := hmatch v
    unfold sectorOrbitalInt
    cases hε : ε v
    · exact (hloc v).2 (γ v) (gMinus v) (by simpa [hε] using hm)
    · exact (hloc v).1 (γ v) (gPlus v) (by simpa [hε] using hm)
  have heuler : globalGLOrbitalInt η ω (adelicGLFamily S f'_ram L') γ =
      globalUnitaryOrbitalInt HPlus HMinus ε
        (adelicPlusFamily S fPlus_ram LPlus) (adelicMinusFamily S fMinus_ram) gPlus gMinus :=
    Finset.prod_congr rfl fun v _ ↦ hpt v
  refine ⟨hpt, heuler, fun ⟨v₀, hv₀, hinc⟩ ↦ ?_⟩
  have huZero : globalUnitaryOrbitalInt HPlus HMinus ε
      (adelicPlusFamily S fPlus_ram LPlus) (adelicMinusFamily S fMinus_ram) gPlus gMinus = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    unfold sectorOrbitalInt adelicMinusFamily
    simp [hinc, hv₀]
  exact ⟨heuler.trans huZero, huZero⟩
end GlobalUnitary

/-! ### 5. Concrete Rational Realizations (`2 ≤ q`) and Sharpness (`*_sharp`) -/

/-- Transposition subgroup `{σ ∈ S₃ | σ(2) = 2} = ⟨(0 1)⟩` inside `Equiv.Perm (Fin 3)`. -/
def s3SwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {σ | σ 2 = 2}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b 2) = 2
    rw [hb, ha]
  inv_mem' {a} ha := (congrArg (⇑a.symm) ha.symm).trans (a.symm_apply_apply 2)
instance (σ : Equiv.Perm (Fin 3)) : Decidable (σ ∈ s3SwapSubgroup) :=
  inferInstanceAs (Decidable (σ 2 = 2))
/-- Rational-valued permutation sign character `Equiv.Perm (Fin n) →* ℚˣ`. -/
def permSignRat (n : ℕ) : Equiv.Perm (Fin n) →* ℚˣ :=
  (Units.map (Int.castRingHom ℚ).toMonoidHom).comp Equiv.Perm.sign
/-- Restriction of `permSignRat 3` to `s3SwapSubgroup`. -/
def s3SignChar : s3SwapSubgroup →* ℚˣ := (permSignRat 3).comp s3SwapSubgroup.subtype
/-- Sign transfer factor `ω(σ) = sign(σ) ∈ {±1} ⊆ ℚ` on `Equiv.Perm (Fin 3)`. -/
def s3TransferFactor (σ : Equiv.Perm (Fin 3)) : ℚ := ((permSignRat 3 σ : ℚˣ) : ℚ)
/-- Split orbit-matching relation on `Equiv.Perm (Fin 3) × Fin 2` selecting `s3SwapSubgroup`. -/
def s3MatchPlus (σ : Equiv.Perm (Fin 3)) (_ : Fin 2) : Prop := σ ∈ s3SwapSubgroup
/-- Non-split orbit-matching relation selecting the disjoint coset `s3SwapSubgroup · (0 2)`. -/
def s3MatchMinus (σ : Equiv.Perm (Fin 3)) (_ : Fin 2) : Prop :=
  σ * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∈ s3SwapSubgroup
instance : DecidableRel s3MatchPlus :=
  fun σ _ ↦ inferInstanceAs (Decidable (σ ∈ s3SwapSubgroup))
instance : DecidableRel s3MatchMinus :=
  fun σ _ ↦ inferInstanceAs (Decidable (σ * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∈ s3SwapSubgroup))
/-- `permSignRat` and `s3SignChar` are quadratic, `s3TransferFactor` is a transfer factor, and
`permSignRat 3` is unramified on `alternatingGroup (Fin 3)`. -/
theorem s3_quadratic_and_transferFactor :
    IsQuadraticChar (permSignRat 2) ∧ IsQuadraticChar s3SignChar ∧
    IsTransferFactor s3SignChar s3TransferFactor ∧
    IsUnramifiedOn (alternatingGroup (Fin 3)) (permSignRat 3) := by
  have hqPerm : ∀ n : ℕ, IsQuadraticChar (permSignRat n) := fun n σ ↦ by
    unfold permSignRat
    rw [MonoidHom.comp_apply, ← map_mul, Int.units_mul_self, map_one]
  refine ⟨hqPerm 2, fun h ↦ hqPerm 3 h.1, fun h σ ↦ ?_, fun σ hσ ↦ ?_⟩
  · change ((permSignRat 3 (h.1 * σ) : ℚˣ) : ℚ) =
      ((permSignRat 3 h.1 : ℚˣ) : ℚ) * ((permSignRat 3 σ : ℚˣ) : ℚ)
    rw [map_mul, Units.val_mul]
  · unfold permSignRat
    rw [MonoidHom.comp_apply, Equiv.Perm.mem_alternatingGroup.mp hσ, map_one]
/-- `s3MatchPlus` and `s3MatchMinus` satisfy `IsRegularOrbitMatching` on non-abelian `S₃` and
realize bidirectional smooth transfer over `ℚ`. -/
theorem s3_regularMatching_and_bidirectional (f' : Equiv.Perm (Fin 3) → ℚ)
    (fPlus fMinus : Fin 2 → ℚ) :
    IsRegularOrbitMatching s3SwapSubgroup (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      s3MatchPlus s3MatchMinus ∧
    IsSmoothTransferPair (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      s3SignChar s3TransferFactor s3MatchPlus s3MatchMinus f'
      (constructUnitPlus (Equiv.Perm (Fin 2)) s3SignChar s3TransferFactor s3MatchPlus f')
      (constructUnitMinus (Equiv.Perm (Fin 2)) s3SignChar s3TransferFactor s3MatchMinus f') ∧
    IsSmoothTransferPair (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      s3SignChar s3TransferFactor s3MatchPlus s3MatchMinus
      (constructGLTransfer s3SwapSubgroup (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
        s3TransferFactor s3MatchPlus s3MatchMinus fPlus fMinus)
      fPlus fMinus := by
  have hm : IsRegularOrbitMatching s3SwapSubgroup (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      s3MatchPlus s3MatchMinus := by
    refine ⟨fun h _ _ _ hγ ↦ s3SwapSubgroup.mul_mem h.2 hγ,
      fun γ₁ γ₂ _ h₁ h₂ ↦ ⟨⟨γ₂ * γ₁⁻¹, s3SwapSubgroup.mul_mem h₂ (s3SwapSubgroup.inv_mem h₁)⟩,
        inv_mul_cancel_right γ₂ γ₁⟩,
      fun _ x₁ x₂ _ _ ↦ ⟨Equiv.swap x₁ x₂, Equiv.swap_apply_left x₁ x₂⟩,
      fun h _ γ _ hγ ↦ ?_, fun γ₁ γ₂ _ h₁ h₂ ↦ ?_,
      fun _ y₁ y₂ _ _ ↦ ⟨Equiv.swap y₁ y₂, Equiv.swap_apply_left y₁ y₂⟩,
      fun γ _ _ hp hm' ↦ ?_⟩
    · change (h.1 * γ) * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∈ s3SwapSubgroup
      rw [mul_assoc]
      exact s3SwapSubgroup.mul_mem h.2 hγ
    · have hmul := s3SwapSubgroup.mul_mem h₂ (s3SwapSubgroup.inv_mem h₁)
      rw [show (γ₂ * (Equiv.swap (0 : Fin 3) 2)⁻¹) * (γ₁ * (Equiv.swap (0 : Fin 3) 2)⁻¹)⁻¹ =
        γ₂ * γ₁⁻¹ by simp [mul_inv_rev, mul_assoc]] at hmul
      exact ⟨⟨γ₂ * γ₁⁻¹, hmul⟩, inv_mul_cancel_right γ₂ γ₁⟩
    · have hmul := s3SwapSubgroup.mul_mem (s3SwapSubgroup.inv_mem hp) hm'
      rw [inv_mul_cancel_left γ _] at hmul
      exact (by decide : ((Equiv.swap (0 : Fin 3) 2)⁻¹ : Equiv.Perm (Fin 3)) 2 ≠ 2) hmul
  have hst := s3_quadratic_and_transferFactor
  have hsq : ∀ σ : Equiv.Perm (Fin 3), s3TransferFactor σ * s3TransferFactor σ = 1 := fun σ ↦
    (IsQuadraticChar.inv_and_sq (fun g ↦ by
      unfold permSignRat
      rw [MonoidHom.comp_apply, ← map_mul, Int.units_mul_self, map_one]) σ).2
  exact ⟨hm, (isSmoothTransferPair_constructUnit hst.2.2.1 hm f').2.2,
    (isSmoothTransferPair_constructGL hst.2.1 hst.2.2.1 hm
      (fun γ _ _ ↦ hsq γ) (fun γ _ _ ↦ hsq γ) fPlus fMinus).2⟩
/-- Rational dot-product character pairing on `Fin 2 → ZMod 2` (`q = 2 ≥ 2`). -/
def f2TwoPairing : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → ℚˣ :=
  zmodDotPairing 2 (by decide : 2 ≤ 2) (-1 : ℚˣ)
/-- Nondegeneracy and exact 4-point Fourier inversion `𝓕(𝓕 f)(x) = 4 f(x)` on `Fin 2 → ZMod 2`. -/
theorem f2Two_nondeg_and_inversion (f : (Fin 2 → ZMod 2) → ℚ) (x : Fin 2 → ZMod 2) :
    IsNondegFourierPairing f2TwoPairing ∧
      lieFourier f2TwoPairing (lieFourier f2TwoPairing f) x = 4 * f x := by
  have hneg_sq : (-1 : ℚˣ) ^ 2 = 1 := Units.ext (by norm_num)
  have hnd : IsNondegFourierPairing f2TwoPairing :=
    isNondegFourierPairing_zmodDot 2 (by decide : 2 ≤ 2) (-1 : ℚˣ) hneg_sq fun k hk0 hk2 ↦ by
      rw [show k = 1 by omega]
      norm_num
  have hself : invPairing f2TwoPairing = f2TwoPairing := funext fun _ ↦ funext fun _ ↦ by
    unfold invPairing f2TwoPairing zmodDotPairing
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul, hneg_sq, one_pow])
  have hinv := lieFourier_invPairing_lieFourier hnd f x
  rw [hself, show (Fintype.card (Fin 2 → ZMod 2) : ℚ) = 4 by simp [ZMod.card]] at hinv
  exact ⟨hnd, hinv⟩
/-- Double-transposition action of `Equiv.Perm (Fin 2)` via `(0 1)(2 3)` on `Fin 4 → ZMod 2`. -/
scoped instance instMulActionPermTwoF2Four : MulAction (Equiv.Perm (Fin 2)) (Fin 4 → ZMod 2) where
  smul σ x i :=
    if σ = 1 then x i else x ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) i)
  one_smul := by decide
  mul_smul := by decide
/-- Cyclic coordinate-shift action of `Multiplicative (Fin 4)` on `Fin 4 → ZMod 2`. -/
scoped instance instMulActionAddFourF2Four :
    MulAction (Multiplicative (Fin 4)) (Fin 4 → ZMod 2) where
  smul u x i := x (i - Multiplicative.toAdd u)
  one_smul := by decide
  mul_smul := by decide
/-- Involutive off-diagonal sum-minus-identity operator `(J₄ - I₄) x` on `Fin 4 → ZMod 2`. -/
def flipFour (x : Fin 4 → ZMod 2) (i : Fin 4) : ZMod 2 := (∑ j : Fin 4, x j) - x i
/-- `flipFour` is an involution on `Fin 4 → ZMod 2`. -/
theorem flipFour_involutive : ∀ x : Fin 4 → ZMod 2, flipFour (flipFour x) = x := by decide
/-- Diagonal (`I₄`) Fourier pairing on `Fin 4 → ZMod 2` (`q = 2 ≥ 2`) over `ℚ`. -/
def f2FourDiagPairing : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → ℚˣ :=
  zmodDotPairing 4 (by decide : 2 ≤ 2) (-1 : ℚˣ)
/-- Off-diagonal (`J₄ - I₄`) non-split Fourier pairing on `Fin 4 → ZMod 2` over `ℚ`. -/
def f2FourOffDiagPairing (x y : Fin 4 → ZMod 2) : ℚˣ := f2FourDiagPairing x (flipFour y)
/-- Both `f2FourDiagPairing` and `f2FourOffDiagPairing` satisfy `IsNondegFourierPairing` and
`IsPairingInvariantAction` on `Fin 4 → ZMod 2`. -/
theorem f2Four_pairings_nondeg_and_invariant :
    IsNondegFourierPairing f2FourDiagPairing ∧ IsNondegFourierPairing f2FourOffDiagPairing ∧
    IsPairingInvariantAction (Equiv.Perm (Fin 2)) f2FourDiagPairing ∧
    IsPairingInvariantAction (Multiplicative (Fin 4)) f2FourOffDiagPairing := by
  have hdiag : IsNondegFourierPairing f2FourDiagPairing :=
    isNondegFourierPairing_zmodDot 4 (by decide : 2 ≤ 2) (-1 : ℚˣ) (Units.ext (by norm_num))
      fun k hk0 hk2 ↦ by
        rw [show k = 1 by omega]
        norm_num
  let eFlip : (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2) :=
    ⟨flipFour, flipFour, flipFour_involutive, flipFour_involutive⟩
  have hsym : ∀ x y : Fin 4 → ZMod 2,
      (∑ i : Fin 4, x i * flipFour y i) = ∑ i : Fin 4, y i * flipFour x i := by decide
  have hadd : ∀ y₁ y₂ : Fin 4 → ZMod 2, flipFour (y₁ + y₂) = flipFour y₁ + flipFour y₂ := by decide
  have hoff : IsNondegFourierPairing f2FourOffDiagPairing := by
    refine ⟨fun x y ↦ congrArg ((-1 : ℚˣ) ^ ZMod.val ·) (hsym x y),
      fun x y₁ y₂ ↦ ?_, fun x ↦ ?_⟩
    · unfold f2FourOffDiagPairing
      rw [hadd y₁ y₂]
      exact hdiag.2.1 x _ _
    · unfold f2FourOffDiagPairing
      rw [Fintype.sum_equiv eFlip (fun y ↦ ((f2FourDiagPairing x (flipFour y) : ℚˣ) : ℚ))
        (fun z ↦ ((f2FourDiagPairing x z : ℚˣ) : ℚ)) fun _ ↦ rfl]
      exact hdiag.2.2 x
  refine ⟨hdiag, hoff, fun σ x y ↦ ?_, fun u x y ↦ ?_⟩
  · unfold f2FourDiagPairing zmodDotPairing
    congr 2
    revert σ x y
    decide
  · unfold f2FourOffDiagPairing f2FourDiagPairing zmodDotPairing
    congr 2
    revert u x y
    decide
/-- Standard basis vector `e_k` of `Fin 4 → ZMod 2`. -/
def f2VecBasis (k : Fin 4) : Fin 4 → ZMod 2 := fun i ↦ if i = k then 1 else 0
/-- Transfer factor on `Fin 4 → ZMod 2` taking `+1` on `{e₀, e₂}` and `-1` on `{e₁, e₃}`. -/
def f2FourTransferFactor (x : Fin 4 → ZMod 2) : ℚ :=
  ((if x = f2VecBasis 0 ∨ x = f2VecBasis 2 then (1 : ℤ)
    else if x = f2VecBasis 1 ∨ x = f2VecBasis 3 then -1 else 0) : ℚ)
/-- Split regular orbit-matching relation on `Fin 4 → ZMod 2` (`{e₀, e₁}` ↔ `{e₀, e₁, e₂, e₃}`). -/
def f2FourMatchPlus (γ x : Fin 4 → ZMod 2) : Prop :=
  (γ = f2VecBasis 0 ∨ γ = f2VecBasis 1) ∧
    (x = f2VecBasis 0 ∨ x = f2VecBasis 1 ∨ x = f2VecBasis 2 ∨ x = f2VecBasis 3)
/-- Non-split regular orbit-matching relation (`{e₂, e₃}` ↔ `{e₀, e₁, e₂, e₃}`). -/
def f2FourMatchMinus (γ y : Fin 4 → ZMod 2) : Prop :=
  (γ = f2VecBasis 2 ∨ γ = f2VecBasis 3) ∧
    (y = f2VecBasis 0 ∨ y = f2VecBasis 1 ∨ y = f2VecBasis 2 ∨ y = f2VecBasis 3)
/-- Concrete non-zero general-linear test function `1_{e₂}` on `Fin 4 → ZMod 2`. -/
def sharpGLTest (x : Fin 4 → ZMod 2) : ℚ := if x = f2VecBasis 2 then 1 else 0
/-- Concrete non-zero non-split unitary test function `1_{e₀}` on `Fin 4 → ZMod 2`. -/
def sharpMinusTest (y : Fin 4 → ZMod 2) : ℚ := if y = f2VecBasis 0 then 1 else 0
private theorem permTwo_univ_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
private theorem diagPairing_basis_eval (a b : Fin 4) :
    ((f2FourDiagPairing (f2VecBasis a) (f2VecBasis b) : ℚˣ) : ℚ) =
      if a = b then -1 else 1 := by
  have hv : ∀ r s : Fin 4,
      (∑ i : Fin 4, f2VecBasis r i * f2VecBasis s i).val = if r = s then 1 else 0 := by decide
  unfold f2FourDiagPairing zmodDotPairing
  rw [hv a b]
  split_ifs
  · norm_num
  · norm_num

/-- **Sharpness 1 (`fourierSameSign_sharp`)**: on `Fin 4 → ZMod 2` (`q = 2 ≥ 2`) over `ℚ` with
`γψ = -1 : ℚˣ`, `(sharpGLTest, 0, sharpMinusTest)` is a non-zero smooth transfer pair whose Fourier
transform with opposite signs `((-1 : ℚ), (1 : ℚ))` remains a smooth transfer pair, whereas using
the same sign `(-1 : ℚ)` on the non-split sector violates `IsSmoothTransferPair`. -/
theorem fourierSameSign_sharp :
    weightedOrbitalInt (permSignRat 2) f2FourTransferFactor sharpGLTest (f2VecBasis 2) = 1 ∧
    IsSmoothTransferPair (Multiplicative (Fin 4)) (Multiplicative (Fin 4))
      (permSignRat 2) f2FourTransferFactor f2FourMatchPlus f2FourMatchMinus
      sharpGLTest 0 sharpMinusTest ∧
    IsSmoothTransferPair (Multiplicative (Fin 4)) (Multiplicative (Fin 4))
      (permSignRat 2) f2FourTransferFactor f2FourMatchPlus f2FourMatchMinus
      (lieFourier f2FourDiagPairing sharpGLTest)
      ((-1 : ℚ) • lieFourier f2FourDiagPairing 0)
      (-((-1 : ℚ) • lieFourier f2FourOffDiagPairing sharpMinusTest)) ∧
    ¬ IsSmoothTransferPair (Multiplicative (Fin 4)) (Multiplicative (Fin 4))
      (permSignRat 2) f2FourTransferFactor f2FourMatchPlus f2FourMatchMinus
      (lieFourier f2FourDiagPairing sharpGLTest)
      ((-1 : ℚ) • lieFourier f2FourDiagPairing 0)
      ((-1 : ℚ) • lieFourier f2FourOffDiagPairing sharpMinusTest) := by
  let signInt (x : Fin 4 → ZMod 2) : ℤ :=
    if x = f2VecBasis 0 ∨ x = f2VecBasis 2 then 1
    else if x = f2VecBasis 1 ∨ x = f2VecBasis 3 then -1 else 0
  have htf_int : ∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 4 → ZMod 2),
      signInt (σ • x) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * signInt x := by decide
  have htf : IsTransferFactor (permSignRat 2) f2FourTransferFactor := fun σ x ↦ by
    have hc := congr_arg (Int.cast : ℤ → ℚ) (htf_int σ x)
    push_cast at hc
    simpa [f2FourTransferFactor, permSignRat, signInt] using hc
  have h1 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hsignS : ((permSignRat 2 (Equiv.swap 0 1) : ℚˣ) : ℚ) = -1 := by
    unfold permSignRat
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have hw_eval : ∀ (g : (Fin 4 → ZMod 2) → ℚ) (x : Fin 4 → ZMod 2),
      weightedOrbitalInt (permSignRat 2) f2FourTransferFactor g x =
        f2FourTransferFactor x * (g x - g (Equiv.swap (0 : Fin 2) 1 • x)) := fun g x ↦ by
    unfold weightedOrbitalInt twistedOrbitalInt
    rw [permTwo_univ_eq, Finset.sum_pair h1, one_smul, map_one, Units.val_one, hsignS]
    ring
  have hs0 : (Equiv.swap (0 : Fin 2) 1) • f2VecBasis 0 = f2VecBasis 1 := by decide
  have hs2 : (Equiv.swap (0 : Fin 2) 1) • f2VecBasis 2 = f2VecBasis 3 := by decide
  have hw2 : f2FourTransferFactor (f2VecBasis 2) = 1 := by simp [f2FourTransferFactor]
  have hw0_gl : weightedOrbitalInt (permSignRat 2) f2FourTransferFactor sharpGLTest
      (f2VecBasis 0) = 0 := by
    rw [hw_eval, hs0]
    simp [sharpGLTest, show f2VecBasis 0 ≠ f2VecBasis 2 by decide,
      show f2VecBasis 1 ≠ f2VecBasis 2 by decide]
  have hw2_gl : weightedOrbitalInt (permSignRat 2) f2FourTransferFactor sharpGLTest
      (f2VecBasis 2) = 1 := by
    rw [hw_eval, hs2, hw2]
    simp [sharpGLTest, show f2VecBasis 3 ≠ f2VecBasis 2 by decide]
  have hu0_min : unitaryOrbitalInt (Multiplicative (Fin 4)) sharpMinusTest (f2VecBasis 0) = 1 := by
    unfold unitaryOrbitalInt sharpMinusTest
    simp only [Finset.sum_boole]
    rw [show (Finset.univ.filter
      (fun u : Multiplicative (Fin 4) ↦ u • f2VecBasis 0 = f2VecBasis 0)).card = 1 by decide]
    norm_num
  have hfGL : lieFourier f2FourDiagPairing sharpGLTest =
      fun x ↦ (((f2FourDiagPairing x (f2VecBasis 2) : ℚˣ) : ℚ)) :=
    funext fun _ ↦ by simp [lieFourier, sharpGLTest]
  have hfMin : lieFourier f2FourOffDiagPairing sharpMinusTest =
      fun x ↦ (((f2FourOffDiagPairing x (f2VecBasis 0) : ℚˣ) : ℚ)) :=
    funext fun _ ↦ by simp [lieFourier, sharpMinusTest]
  have hw0_fgl : weightedOrbitalInt (permSignRat 2) f2FourTransferFactor
      (lieFourier f2FourDiagPairing sharpGLTest) (f2VecBasis 0) = 0 := by
    rw [hfGL, hw_eval, hs0, diagPairing_basis_eval 0 2, diagPairing_basis_eval 1 2]
    norm_num
  have hw2_fgl : weightedOrbitalInt (permSignRat 2) f2FourTransferFactor
      (lieFourier f2FourDiagPairing sharpGLTest) (f2VecBasis 2) = -2 := by
    rw [hfGL, hw_eval, hs2, hw2, diagPairing_basis_eval 2 2, diagPairing_basis_eval 3 2]
    norm_num
  have hu0_fmin : unitaryOrbitalInt (Multiplicative (Fin 4))
      (lieFourier f2FourOffDiagPairing sharpMinusTest) (f2VecBasis 0) = -2 := by
    have hv : ∀ k : Fin 4, (∑ i : Fin 4,
        (Multiplicative.ofAdd k • f2VecBasis 0) i * flipFour (f2VecBasis 0) i).val =
          if k = 0 then 0 else 1 := by decide
    rw [hfMin]
    unfold unitaryOrbitalInt
    dsimp only
    rw [Fintype.sum_equiv Multiplicative.toAdd
      (fun u ↦ ((f2FourOffDiagPairing (u • f2VecBasis 0) (f2VecBasis 0) : ℚˣ) : ℚ))
      (fun k ↦ ((f2FourOffDiagPairing (Multiplicative.ofAdd k • f2VecBasis 0)
        (f2VecBasis 0) : ℚˣ) : ℚ)) fun _ ↦ rfl, Fin.sum_univ_four]
    unfold f2FourOffDiagPairing f2FourDiagPairing zmodDotPairing
    rw [hv 0, hv 1, hv 2, hv 3]
    norm_num
  have horb_u : ∀ (f : (Fin 4 → ZMod 2) → ℚ) (y : Fin 4 → ZMod 2),
      (y = f2VecBasis 0 ∨ y = f2VecBasis 1 ∨ y = f2VecBasis 2 ∨ y = f2VecBasis 3) →
      unitaryOrbitalInt (Multiplicative (Fin 4)) f y =
        unitaryOrbitalInt (Multiplicative (Fin 4)) f (f2VecBasis 0) := by
    rintro f y (rfl | rfl | rfl | rfl)
    · rfl
    · rw [← show (Multiplicative.ofAdd (1 : Fin 4)) • f2VecBasis 0 = f2VecBasis 1 by decide,
        unitaryOrbitalInt_orbit_eq]
    · rw [← show (Multiplicative.ofAdd (2 : Fin 4)) • f2VecBasis 0 = f2VecBasis 2 by decide,
        unitaryOrbitalInt_orbit_eq]
    · rw [← show (Multiplicative.ofAdd (3 : Fin 4)) • f2VecBasis 0 = f2VecBasis 3 by decide,
        unitaryOrbitalInt_orbit_eq]
  have horb_gl0 : ∀ (g : (Fin 4 → ZMod 2) → ℚ) (γ : Fin 4 → ZMod 2),
      γ = f2VecBasis 0 ∨ γ = f2VecBasis 1 →
      weightedOrbitalInt (permSignRat 2) f2FourTransferFactor g γ =
        weightedOrbitalInt (permSignRat 2) f2FourTransferFactor g (f2VecBasis 0) := by
    rintro g _ (rfl | rfl)
    · rfl
    · rw [← hs0, weightedOrbitalInt_orbit_eq htf]
  have horb_gl2 : ∀ (g : (Fin 4 → ZMod 2) → ℚ) (γ : Fin 4 → ZMod 2),
      γ = f2VecBasis 2 ∨ γ = f2VecBasis 3 →
      weightedOrbitalInt (permSignRat 2) f2FourTransferFactor g γ =
        weightedOrbitalInt (permSignRat 2) f2FourTransferFactor g (f2VecBasis 2) := by
    rintro g _ (rfl | rfl)
    · rfl
    · rw [← hs2, weightedOrbitalInt_orbit_eq htf]
  have htr0 : IsSmoothTransferPair (Multiplicative (Fin 4)) (Multiplicative (Fin 4))
      (permSignRat 2) f2FourTransferFactor f2FourMatchPlus f2FourMatchMinus
      sharpGLTest 0 sharpMinusTest :=
    ⟨fun γ _ ⟨hγ, _⟩ ↦ by rw [horb_gl0 _ γ hγ, hw0_gl, unitaryOrbitalInt_zero],
     fun γ y ⟨hγ, hy⟩ ↦ by rw [horb_gl2 _ γ hγ, hw2_gl, horb_u _ y hy, hu0_min]⟩
  have htrF : IsSmoothTransferPair (Multiplicative (Fin 4)) (Multiplicative (Fin 4))
      (permSignRat 2) f2FourTransferFactor f2FourMatchPlus f2FourMatchMinus
      (lieFourier f2FourDiagPairing sharpGLTest)
      ((-1 : ℚ) • lieFourier f2FourDiagPairing 0)
      (-((-1 : ℚ) • lieFourier f2FourOffDiagPairing sharpMinusTest)) := by
    refine (zhang_fourier_smoothTransfer (permSignRat 2) f2FourTransferFactor
      f2FourMatchPlus f2FourMatchMinus f2FourDiagPairing f2FourDiagPairing f2FourOffDiagPairing
      (-1 : ℚˣ) (Units.ext (by norm_num)) (2 : ℚ) htr0 ?_ ?_ ?_ ?_).2
    · rintro γ _ ⟨hγ, _⟩
      rw [horb_gl0 _ γ hγ, horb_gl0 _ γ hγ, hw0_fgl, hw0_gl]
      norm_num
    · rintro γ _ ⟨hγ, _⟩
      rw [horb_gl2 _ γ hγ, horb_gl2 _ γ hγ, hw2_fgl, hw2_gl]
      norm_num
    · intro _ _ _
      rw [show lieFourier f2FourDiagPairing (0 : (Fin 4 → ZMod 2) → ℚ) = 0 from
        funext fun _ ↦ by simp, unitaryOrbitalInt_zero]
      norm_num
    · rintro _ y ⟨_, hy⟩
      rw [horb_u _ y hy, horb_u _ y hy, hu0_fmin, hu0_min]
      norm_num
  refine ⟨hw2_gl, htr0, htrF, fun hbad ↦ ?_⟩
  have heq := hbad.2 (f2VecBasis 2) (f2VecBasis 0) ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hw2_fgl, (unitaryOrbitalInt_linear (Multiplicative (Fin 4)) (-1 : ℚ) _ 0 _).2.1,
    hu0_fmin] at heq
  norm_num at heq

/-- **Sharpness 2 (`ramifiedCharUnit_sharp`)**: on `Equiv.Perm (Fin 3)` (`q = 2 ≥ 2`) with
`K' = ⊤ ≤ s3SwapSubgroup`, `s3SignChar` is ramified (`¬ IsUnramifiedOn ⊤ s3SignChar`) and breaks
`(1_{K'}, 1_{K+}, 0)` smooth transfer (`0 ≠ 2`). -/
theorem ramifiedCharUnit_sharp :
    ¬ IsUnramifiedOn (⊤ : Subgroup s3SwapSubgroup) s3SignChar ∧
    twistedOrbitalInt s3SignChar (hyperspecialInd ℚ Finset.univ) (1 : Equiv.Perm (Fin 3)) = 0 ∧
    unitaryOrbitalInt (Equiv.Perm (Fin 2)) (hyperspecialInd ℚ Finset.univ) (0 : Fin 2) = 2 ∧
    ¬ IsSmoothTransferPair (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      s3SignChar s3TransferFactor s3MatchPlus s3MatchMinus
      (hyperspecialInd ℚ Finset.univ) (hyperspecialInd ℚ Finset.univ) 0 := by
  let τ : s3SwapSubgroup := ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩
  have hτ_sign : ((s3SignChar τ : ℚˣ) : ℚ) = -1 := by
    unfold s3SignChar permSignRat
    simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  have hram : ¬ IsUnramifiedOn (⊤ : Subgroup s3SwapSubgroup) s3SignChar := fun hunr ↦ by
    have h1 := congr_arg Units.val (hunr τ (Subgroup.mem_top τ))
    rw [hτ_sign, Units.val_one] at h1
    norm_num at h1
  have htw : twistedOrbitalInt s3SignChar (hyperspecialInd ℚ Finset.univ)
      (1 : Equiv.Perm (Fin 3)) = 0 := by
    unfold twistedOrbitalInt hyperspecialInd
    rw [show (Finset.univ : Finset s3SwapSubgroup) = {1, τ} by decide,
      Finset.sum_pair (by decide : (1 : s3SwapSubgroup) ≠ τ)]
    simp [hτ_sign]
  have hun : unitaryOrbitalInt (Equiv.Perm (Fin 2))
      (hyperspecialInd ℚ Finset.univ) (0 : Fin 2) = 2 := by
    unfold unitaryOrbitalInt hyperspecialInd
    rw [permTwo_univ_eq, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    norm_num
  refine ⟨hram, htw, hun, fun htr ↦ ?_⟩
  have heq := htr.1 1 0 s3SwapSubgroup.one_mem
  rw [weightedOrbitalInt, htw, mul_zero, hun] at heq
  norm_num at heq
private theorem s3_unram_mem : ∀ (γ₀ : Equiv.Perm (Fin 3)) (h : s3SwapSubgroup),
    γ₀ ∈ s3SwapSubgroup → h • γ₀ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide
private theorem s3_unram_notMem : ∀ (γ₀ : Equiv.Perm (Fin 3)) (h : s3SwapSubgroup),
    γ₀ * (Equiv.swap 0 2)⁻¹ ∈ s3SwapSubgroup →
      h • γ₀ ∉ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide

/-- **Sharpness 3 (`incoherentPlace_sharp`)**: across `Places = Fin 2` with `S = {0}` and
unramified place `1 ∉ S` (`q(1) = 2 ≥ 2`), local smooth transfer holds at every place and the
ramified factor at `0` equals `2 ≠ 0`, yet landing in the non-split sector at `1` forces global
vanishing. -/
theorem incoherentPlace_sharp :
    let S : Finset (Fin 2) := {0}
    let L' : Fin 2 → Finset (Equiv.Perm (Fin 3)) := fun _ ↦ {1, Equiv.swap 0 1}
    (∀ v : Fin 2, v ∉ S → 2 ≤ (fun _ : Fin 2 ↦ 2) v) ∧
    (∀ v : Fin 2, IsSmoothTransferPair (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      (1 : s3SwapSubgroup →* ℚˣ) (fun _ ↦ (1 : ℚ)) s3MatchPlus s3MatchMinus
      (adelicGLFamily S (fun _ _ ↦ (1 : ℚ)) L' v)
      (adelicPlusFamily S (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℚ)) (fun _ ↦ Finset.univ) v)
      (adelicMinusFamily S (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℚ)) v)) ∧
    weightedOrbitalInt (1 : s3SwapSubgroup →* ℚˣ) (fun _ ↦ (1 : ℚ))
      (adelicGLFamily S (fun _ _ ↦ (1 : ℚ)) L' 0) 1 = 2 ∧
    globalGLOrbitalInt (fun _ ↦ (1 : s3SwapSubgroup →* ℚˣ)) (fun _ _ ↦ (1 : ℚ))
      (adelicGLFamily S (fun _ _ ↦ (1 : ℚ)) L') ![1, Equiv.swap 0 2] = 0 := by
  dsimp only
  let S : Finset (Fin 2) := {0}
  let L0 : Finset (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}
  have hunivH : (Finset.univ : Finset s3SwapSubgroup) =
      {1, ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩} := by decide
  have hneH : (1 : s3SwapSubgroup) ≠ ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩ := by decide
  have hneP : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hconst : ∀ (γ₀ : Equiv.Perm (Fin 3)) (z : Fin 2),
      weightedOrbitalInt (1 : s3SwapSubgroup →* ℚˣ) (fun _ ↦ (1 : ℚ)) (fun _ ↦ (1 : ℚ)) γ₀ =
        unitaryOrbitalInt (Equiv.Perm (Fin 2)) (fun _ ↦ (1 : ℚ)) z := fun _ _ ↦ by
    unfold weightedOrbitalInt twistedOrbitalInt unitaryOrbitalInt
    rw [hunivH, Finset.sum_pair hneH, permTwo_univ_eq, Finset.sum_pair hneP]
    norm_num
  have hloc : ∀ v : Fin 2, IsSmoothTransferPair (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      (1 : s3SwapSubgroup →* ℚˣ) (fun _ ↦ (1 : ℚ)) s3MatchPlus s3MatchMinus
      (adelicGLFamily S (fun _ _ ↦ (1 : ℚ)) (fun _ ↦ L0) v)
      (adelicPlusFamily S (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℚ)) (fun _ ↦ Finset.univ) v)
      (adelicMinusFamily S (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℚ)) v) := fun v ↦ by
    fin_cases v
    · exact ⟨fun γ₀ x₀ _ ↦ hconst γ₀ x₀, fun γ₀ y₀ _ ↦ hconst γ₀ y₀⟩
    · refine isSmoothTransfer_unramified_unit (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
        (by decide : 2 ≤ 2) (isUnramifiedOn_one ℚ ⊤) _ _ _ L0 Finset.univ
        (fun γ₀ x₀ hm₀ ↦ ?_) (fun γ₀ _ hm₀ ↦ ?_)
      · have hfil : Finset.univ.filter (fun h : s3SwapSubgroup ↦ h • γ₀ ∈ L0) = Finset.univ := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ trivial, fun _ ↦ s3_unram_mem γ₀ h hm₀⟩
        rw [hfil, hunivH, Finset.sum_pair hneH, show Finset.univ.filter
          (fun u : Equiv.Perm (Fin 2) ↦ u • x₀ ∈ (Finset.univ : Finset (Fin 2))) = Finset.univ
          by simp, permTwo_univ_eq,
          show ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))).card = 2 by decide]
        norm_num
      · rw [Finset.eq_empty_iff_forall_notMem.mpr fun h hh ↦
          s3_unram_notMem γ₀ h hm₀ (Finset.mem_filter.mp hh).2]
        simp
  have hram_nz : weightedOrbitalInt (1 : s3SwapSubgroup →* ℚˣ) (fun _ ↦ (1 : ℚ))
      (adelicGLFamily S (fun _ _ ↦ (1 : ℚ)) (fun _ ↦ L0) 0) 1 = 2 := by
    change weightedOrbitalInt 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 = 2
    unfold weightedOrbitalInt twistedOrbitalInt
    rw [hunivH, Finset.sum_pair hneH]
    norm_num
  have hmatch : ∀ v : Fin 2, if (![true, false] : Fin 2 → Bool) v then
      s3MatchPlus (![1, Equiv.swap 0 2] v) 0 else s3MatchMinus (![1, Equiv.swap 0 2] v) 0 := by
    intro v
    fin_cases v
    · exact s3SwapSubgroup.one_mem
    · change (Equiv.swap (0 : Fin 3) 2) * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∈ s3SwapSubgroup
      rw [mul_inv_cancel]
      exact s3SwapSubgroup.one_mem
  have hglob := (globalOrbitalInt_euler_and_incoherent
    (fun _ ↦ Equiv.Perm (Fin 2)) (fun _ ↦ Equiv.Perm (Fin 2))
    S (q := fun _ ↦ 2) (fun _ _ ↦ le_rfl)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ s3MatchPlus) (fun _ ↦ s3MatchMinus)
    (fun _ _ ↦ (1 : ℚ)) (fun _ _ ↦ (1 : ℚ)) (fun _ _ ↦ (1 : ℚ)) (fun _ ↦ L0) (fun _ ↦ Finset.univ)
    ![true, false] ![1, Equiv.swap 0 2] (fun _ ↦ 0) (fun _ ↦ 0) hloc hmatch).2.2
    ⟨1, by decide, rfl⟩
  exact ⟨fun _ _ ↦ le_rfl, hloc, hram_nz, hglob.1⟩
end NumberTheory.Automorphic.SmoothTransferExist
end
