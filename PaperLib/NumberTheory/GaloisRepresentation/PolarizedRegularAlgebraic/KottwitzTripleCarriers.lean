/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.KottwitzModuli.KottwitzSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz Triple, Orbital Integral, and Fixed-Point Factorization Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), this module
provides discrete coset orbital integrals, `σ`-twisted orbital integrals, Kottwitz volume
factors, single-isogeny-class fixed-point factorization, iterated Frobenius twisted norms,
pre-Kottwitz and Kottwitz triples, and connected dual-center vanishing.
-/

public section

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.KottwitzTripleCore

/-! ### 1. Discrete Coset Orbital Integrals and `σ`-Twisted Orbital Integrals -/

section CosetDefs

variable (G : Type*) [Group G]

/-- The centralizer subgroup `I_γ = Z_G(γ) = {z : G | γ * z = z * γ}` of `γ ∈ G`. -/
@[expose] def centralizerSubgroup (γ : G) : Subgroup G := Subgroup.centralizer ({γ} : Set G)

variable {G} in
/-- Definitional unfolding of `centralizerSubgroup`. -/
theorem centralizerSubgroup_def (γ : G) :
    centralizerSubgroup G γ = Subgroup.centralizer ({γ} : Set G) := rfl

variable {G} in
/-- Membership in `centralizerSubgroup G γ` is equivalent to `γ * z = z * γ`. -/
@[simp, grind =] theorem mem_centralizerSubgroup_iff (γ z : G) :
    z ∈ centralizerSubgroup G γ ↔ γ * z = z * γ := by
  simp [centralizerSubgroup, Subgroup.mem_centralizer_iff]

variable {G} in
/-- Decidable membership in `centralizerSubgroup G γ`. -/
instance instDecidableMemCentralizer [DecidableEq G] (γ z : G) :
    Decidable (z ∈ centralizerSubgroup G γ) :=
  decidable_of_iff (γ * z = z * γ) (mem_centralizerSubgroup_iff γ z).symm

variable {G} in
/-- Decidability of membership in the `σ`-twisted centralizer `TauCeti.sigmaCentralizer G σ δ`. -/
scoped instance instDecidableMemSigmaCentralizer [DecidableEq G] (σ : G →* G) (δ z : G) :
    Decidable (z ∈ TauCeti.sigmaCentralizer G σ δ) :=
  decidable_of_iff (TauCeti.sigmaConj G σ z δ = δ) (TauCeti.mem_sigmaCentralizer_iff δ z).symm

variable {G} in
/-- Left multiplication by `z ∈ I_γ` leaves `g⁻¹ * γ * g` invariant. -/
theorem inv_mul_conj_of_mem_centralizer {γ z : G} (hz : z ∈ centralizerSubgroup G γ) (g : G) :
    (z * g)⁻¹ * γ * (z * g) = g⁻¹ * γ * g := by
  have hz' : z⁻¹ ∈ centralizerSubgroup G γ := (centralizerSubgroup G γ).inv_mem hz
  have hcomm : z⁻¹ * γ = γ * z⁻¹ := ((mem_centralizerSubgroup_iff γ z⁻¹).mp hz').symm
  calc
    (z * g)⁻¹ * γ * (z * g) = g⁻¹ * (z⁻¹ * γ) * z * g := by group
    _ = g⁻¹ * (γ * z⁻¹) * z * g := by rw [hcomm]
    _ = g⁻¹ * γ * g := by group

/-- The right-coset space `I_γ \ G` parameterizing discrete orbital integral cosets. -/
@[expose] def OrbitalCoset (γ : G) : Type _ :=
  Quotient (QuotientGroup.rightRel (centralizerSubgroup G γ))

/-- Fintype instance on `OrbitalCoset G γ` for a finite group `G`. -/
instance instFintypeOrbitalCoset [Fintype G] [DecidableEq G] (γ : G) :
    Fintype (OrbitalCoset G γ) := by
  unfold OrbitalCoset
  infer_instance

/-- Decidable equality on `OrbitalCoset G γ`. -/
instance instDecidableEqOrbitalCoset [DecidableEq G] (γ : G) :
    DecidableEq (OrbitalCoset G γ) := by
  unfold OrbitalCoset
  infer_instance

namespace OrbitalCoset

variable {G}

/-- Canonical quotient map `G → I_γ \ G` sending `g` to its right coset `I_γ g`. -/
@[expose] def mk (γ g : G) : OrbitalCoset G γ :=
  Quotient.mk (QuotientGroup.rightRel (centralizerSubgroup G γ)) g

/-- Definitional unfolding of `OrbitalCoset.mk`. -/
theorem mk_def (γ g : G) :
    mk γ g = Quotient.mk (QuotientGroup.rightRel (centralizerSubgroup G γ)) g := rfl

/-- Surjectivity of the quotient map `OrbitalCoset.mk γ`. -/
theorem mk_surjective (γ : G) : Function.Surjective (mk (G := G) γ) := Quotient.mk_surjective

/-- Characterization of equality in `OrbitalCoset G γ`. -/
@[simp, grind =] theorem mk_eq_mk_iff {γ g₁ g₂ : G} :
    mk γ g₁ = mk γ g₂ ↔ g₂ * g₁⁻¹ ∈ centralizerSubgroup G γ :=
  (Quotient.eq (r := QuotientGroup.rightRel (centralizerSubgroup G γ))).trans
    QuotientGroup.rightRel_apply

/-- Absorption of left multiplication by `z ∈ centralizerSubgroup G γ` in `OrbitalCoset.mk`. -/
@[simp] theorem mk_centralizer_mul {γ z : G} (hz : z ∈ centralizerSubgroup G γ) (g : G) :
    mk γ (z * g) = mk γ g := by
  rw [mk_eq_mk_iff]
  have hzg : g * (z * g)⁻¹ = z⁻¹ := by group
  rw [hzg]
  exact (centralizerSubgroup G γ).inv_mem hz

end OrbitalCoset

/-- The left-coset space `G / J_δ` modulo `J_δ = TauCeti.sigmaCentralizer G σ δ`. -/
abbrev TwistedCoset (σ : G →* G) (δ : G) : Type _ := G ⧸ TauCeti.sigmaCentralizer G σ δ

end CosetDefs

section Integrands

variable {G R : Type*} [Group G]

/-- The orbital integrand `g ↦ f(g⁻¹ * γ * g)` descended to `OrbitalCoset G γ = I_γ \ G`. -/
@[expose] def orbitalIntegrand (γ : G) (f : G → R) : OrbitalCoset G γ → R :=
  Quotient.lift (fun g : G ↦ f (g⁻¹ * γ * g)) fun g₁ g₂ hrel ↦ by
    have hz : g₂ * g₁⁻¹ ∈ centralizerSubgroup G γ := QuotientGroup.rightRel_apply.mp hrel
    have hg₂ : g₂ = g₂ * g₁⁻¹ * g₁ := by group
    calc
      f (g₁⁻¹ * γ * g₁) = f ((g₂ * g₁⁻¹ * g₁)⁻¹ * γ * (g₂ * g₁⁻¹ * g₁)) := by
        rw [inv_mul_conj_of_mem_centralizer hz g₁]
      _ = f (g₂⁻¹ * γ * g₂) := by rw [← hg₂]

/-- Evaluation of `orbitalIntegrand` on a right-coset class `OrbitalCoset.mk γ g`. -/
@[simp, grind =] theorem orbitalIntegrand_mk (γ : G) (f : G → R) (g : G) :
    orbitalIntegrand γ f (OrbitalCoset.mk γ g) = f (g⁻¹ * γ * g) := rfl

/-- Right multiplication by `z ∈ J_δ` leaves `TauCeti.sigmaConj G σ g δ` invariant. -/
theorem sigmaConj_mul_right_of_mem_sigmaCentralizer (σ : G →* G) {δ z : G}
    (hz : z ∈ TauCeti.sigmaCentralizer G σ δ) (g : G) :
    TauCeti.sigmaConj G σ (g * z) δ = TauCeti.sigmaConj G σ g δ := by
  rw [TauCeti.sigmaConj_mul, (TauCeti.mem_sigmaCentralizer_iff δ z).mp hz]

/-- The twisted integrand `g ↦ φ(g * δ * σ(g)⁻¹)` descended to `TwistedCoset G σ δ = G / J_δ`. -/
@[expose] def twistedIntegrand (σ : G →* G) (δ : G) (φ : G → R) : TwistedCoset G σ δ → R :=
  Quotient.lift (fun g : G ↦ φ (TauCeti.sigmaConj G σ g δ)) fun g₁ g₂ hrel ↦ by
    have hz : g₁⁻¹ * g₂ ∈ TauCeti.sigmaCentralizer G σ δ := QuotientGroup.leftRel_apply.mp hrel
    have hg₂ : g₁ * (g₁⁻¹ * g₂) = g₂ := by group
    calc
      φ (TauCeti.sigmaConj G σ g₁ δ) = φ (TauCeti.sigmaConj G σ (g₁ * (g₁⁻¹ * g₂)) δ) := by
        rw [sigmaConj_mul_right_of_mem_sigmaCentralizer σ hz g₁]
      _ = φ (TauCeti.sigmaConj G σ g₂ δ) := by rw [hg₂]

/-- Evaluation of `twistedIntegrand` on a left-coset class `(g : TwistedCoset G σ δ)`. -/
@[simp, grind =] theorem twistedIntegrand_mk (σ : G →* G) (δ : G) (φ : G → R) (g : G) :
    twistedIntegrand σ δ φ (g : TwistedCoset G σ δ) = φ (TauCeti.sigmaConj G σ g δ) := rfl

/-- At `σ = id`, the `σ`-centralizer agrees with `centralizerSubgroup G γ`. -/
@[simp] theorem sigmaCentralizer_id_eq_centralizer (γ : G) :
    TauCeti.sigmaCentralizer G (MonoidHom.id G) γ = centralizerSubgroup G γ := by
  ext z
  rw [TauCeti.mem_sigmaCentralizer_iff_mul_eq, MonoidHom.id_apply, mem_centralizerSubgroup_iff,
    eq_comm]

/-- Inversion `[g] ↦ [g⁻¹]` identifies `OrbitalCoset G γ` with
`TwistedCoset G (MonoidHom.id G) γ`. -/
@[expose] def orbitalToTwistedIdEquiv (γ : G) :
    OrbitalCoset G γ ≃ TwistedCoset G (MonoidHom.id G) γ where
  toFun := Quotient.lift (fun g : G ↦ ((g⁻¹ : G) : TwistedCoset G (MonoidHom.id G) γ))
    fun g₁ g₂ hr ↦ by
      have hz : g₂ * g₁⁻¹ ∈ centralizerSubgroup G γ := QuotientGroup.rightRel_apply.mp hr
      rw [QuotientGroup.eq, sigmaCentralizer_id_eq_centralizer]
      have hinv : (g₁⁻¹)⁻¹ * g₂⁻¹ = (g₂ * g₁⁻¹)⁻¹ := by group
      rw [hinv]
      exact (centralizerSubgroup G γ).inv_mem hz
  invFun := Quotient.lift (fun g : G ↦ OrbitalCoset.mk γ g⁻¹) fun g₁ g₂ hl ↦ by
    have hz : g₁⁻¹ * g₂ ∈ centralizerSubgroup G γ := by
      rw [← sigmaCentralizer_id_eq_centralizer]
      exact QuotientGroup.leftRel_apply.mp hl
    rw [OrbitalCoset.mk_eq_mk_iff]
    have hinv : g₂⁻¹ * (g₁⁻¹)⁻¹ = (g₁⁻¹ * g₂)⁻¹ := by group
    rw [hinv]
    exact (centralizerSubgroup G γ).inv_mem hz
  left_inv x := by
    rcases OrbitalCoset.mk_surjective γ x with ⟨g, rfl⟩
    change OrbitalCoset.mk γ (g⁻¹)⁻¹ = OrbitalCoset.mk γ g
    rw [inv_inv]
  right_inv y := by
    induction y using QuotientGroup.induction_on with | H g =>
    change (((g⁻¹)⁻¹ : G) : TwistedCoset G (MonoidHom.id G) γ) =
      (g : TwistedCoset G (MonoidHom.id G) γ)
    rw [inv_inv]

/-- Evaluation of `orbitalToTwistedIdEquiv` on a right coset `OrbitalCoset.mk γ g`. -/
@[simp, grind =] theorem orbitalToTwistedIdEquiv_mk (γ g : G) :
    orbitalToTwistedIdEquiv γ (OrbitalCoset.mk γ g) =
      ((g⁻¹ : G) : TwistedCoset G (MonoidHom.id G) γ) := rfl

end Integrands

section IntegralsAddMonoid

variable {G R : Type*} [Group G] [AddCommMonoid R]

/-- Discrete **orbital integral** `O_{γ, S}(f) = ∑_{[g] ∈ S} f(g⁻¹ * γ * g)` over `S ⊂ I_γ \ G`. -/
@[expose] def orbitalIntegral (γ : G) (S : Finset (OrbitalCoset G γ)) (f : G → R) : R :=
  ∑ x ∈ S, orbitalIntegrand γ f x

/-- Definitional unfolding of `orbitalIntegral`. -/
theorem orbitalIntegral_def (γ : G) (S : Finset (OrbitalCoset G γ)) (f : G → R) :
    orbitalIntegral γ S f = ∑ x ∈ S, orbitalIntegrand γ f x := rfl

/-- Global discrete **orbital integral** `O_γ(f)` when `I_γ \ G` is finite. -/
@[expose] def fullOrbitalIntegral (γ : G) [Fintype (OrbitalCoset G γ)] (f : G → R) : R :=
  orbitalIntegral γ Finset.univ f

/-- Definitional unfolding of `fullOrbitalIntegral`. -/
theorem fullOrbitalIntegral_def (γ : G) [Fintype (OrbitalCoset G γ)] (f : G → R) :
    fullOrbitalIntegral γ f = orbitalIntegral γ Finset.univ f := rfl

/-- Discrete **`σ`-twisted orbital integral** `TO_{δσ, S_tw}(φ) = ∑_{[g] ∈ S_tw} φ(g δ σ(g)⁻¹)`. -/
@[expose] def twistedOrbitalIntegral (σ : G →* G) (δ : G)
    (S_tw : Finset (TwistedCoset G σ δ)) (φ : G → R) : R :=
  ∑ x ∈ S_tw, twistedIntegrand σ δ φ x

/-- Definitional unfolding of `twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_def (σ : G →* G) (δ : G)
    (S_tw : Finset (TwistedCoset G σ δ)) (φ : G → R) :
    twistedOrbitalIntegral σ δ S_tw φ = ∑ x ∈ S_tw, twistedIntegrand σ δ φ x := rfl

/-- Global discrete **`σ`-twisted orbital integral** `TO_{δσ}(φ)` when `G / J_δ` is finite. -/
@[expose] def fullTwistedOrbitalIntegral (σ : G →* G) (δ : G)
    [Fintype (TwistedCoset G σ δ)] (φ : G → R) : R :=
  twistedOrbitalIntegral σ δ Finset.univ φ

/-- Definitional unfolding of `fullTwistedOrbitalIntegral`. -/
theorem fullTwistedOrbitalIntegral_def (σ : G →* G) (δ : G)
    [Fintype (TwistedCoset G σ δ)] (φ : G → R) :
    fullTwistedOrbitalIntegral σ δ φ = twistedOrbitalIntegral σ δ Finset.univ φ := rfl

/-- Vanishing of `orbitalIntegral` on the zero function. -/
@[simp] theorem orbitalIntegral_zero (γ : G) (S : Finset (OrbitalCoset G γ)) :
    orbitalIntegral γ S (0 : G → R) = 0 := by
  unfold orbitalIntegral
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases OrbitalCoset.mk_surjective γ x with ⟨_, rfl⟩
  rfl

/-- Additivity of `orbitalIntegral` in the test function. -/
@[simp] theorem orbitalIntegral_add (γ : G) (S : Finset (OrbitalCoset G γ)) (f₁ f₂ : G → R) :
    orbitalIntegral γ S (f₁ + f₂) = orbitalIntegral γ S f₁ + orbitalIntegral γ S f₂ := by
  unfold orbitalIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases OrbitalCoset.mk_surjective γ x with ⟨_, rfl⟩
  rfl

/-- Vanishing of `twistedOrbitalIntegral` on the zero function. -/
@[simp] theorem twistedOrbitalIntegral_zero (σ : G →* G) (δ : G)
    (S_tw : Finset (TwistedCoset G σ δ)) :
    twistedOrbitalIntegral σ δ S_tw (0 : G → R) = 0 := by
  unfold twistedOrbitalIntegral
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  induction x using QuotientGroup.induction_on with | H _ => rfl

/-- Additivity of `twistedOrbitalIntegral` in the test function. -/
@[simp] theorem twistedOrbitalIntegral_add (σ : G →* G) (δ : G)
    (S_tw : Finset (TwistedCoset G σ δ)) (φ₁ φ₂ : G → R) :
    twistedOrbitalIntegral σ δ S_tw (φ₁ + φ₂) =
      twistedOrbitalIntegral σ δ S_tw φ₁ + twistedOrbitalIntegral σ δ S_tw φ₂ := by
  unfold twistedOrbitalIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  induction x using QuotientGroup.induction_on with | H _ => rfl

/-- Commutation of `orbitalIntegral` with any additive monoid homomorphism. -/
theorem map_orbitalIntegral {S_cod M : Type*} [AddCommMonoid S_cod] [FunLike M R S_cod]
    [AddMonoidHomClass M R S_cod] (ψ : M) (γ : G) (S : Finset (OrbitalCoset G γ)) (f : G → R) :
    ψ (orbitalIntegral γ S f) = orbitalIntegral γ S (fun g ↦ ψ (f g)) := by
  unfold orbitalIntegral
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases OrbitalCoset.mk_surjective γ x with ⟨_, rfl⟩
  rfl

/-- Commutation of `twistedOrbitalIntegral` with any additive monoid homomorphism. -/
theorem map_twistedOrbitalIntegral {S_cod M : Type*} [AddCommMonoid S_cod] [FunLike M R S_cod]
    [AddMonoidHomClass M R S_cod] (ψ : M) (σ : G →* G) (δ : G)
    (S_tw : Finset (TwistedCoset G σ δ)) (φ : G → R) :
    ψ (twistedOrbitalIntegral σ δ S_tw φ) =
      twistedOrbitalIntegral σ δ S_tw (fun g ↦ ψ (φ g)) := by
  unfold twistedOrbitalIntegral
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  induction x using QuotientGroup.induction_on with | H _ => rfl

/-- At `σ = id`, the global twisted orbital integral equals the global ordinary orbital integral. -/
theorem fullTwistedOrbitalIntegral_id (γ : G) [Fintype (OrbitalCoset G γ)]
    [Fintype (TwistedCoset G (MonoidHom.id G) γ)] (f : G → R) :
    fullTwistedOrbitalIntegral (MonoidHom.id G) γ f = fullOrbitalIntegral γ f := by
  rw [fullTwistedOrbitalIntegral_def, fullOrbitalIntegral_def, orbitalIntegral_def,
    twistedOrbitalIntegral_def]
  refine (Finset.sum_equiv (orbitalToTwistedIdEquiv γ) (fun _ ↦ by simp) ?_).symm
  intro x _
  rcases OrbitalCoset.mk_surjective γ x with ⟨g, rfl⟩
  simp only [orbitalIntegrand_mk, orbitalToTwistedIdEquiv_mk, twistedIntegrand_mk,
    TauCeti.sigmaConj_def, MonoidHom.id_apply, inv_inv]

end IntegralsAddMonoid

section BiInvarianceAndConjugacy

variable {G R : Type*} [Group G]

/-- A function `f : G → R` is **`K`-bi-invariant** if `f(k₁ * g * k₂) = f(g)` for `k₁, k₂ ∈ K`. -/
@[expose] def IsBiInvariant (K : Subgroup G) (f : G → R) : Prop :=
  ∀ ⦃k₁ : G⦄, k₁ ∈ K → ∀ ⦃k₂ : G⦄, k₂ ∈ K → ∀ g : G, f (k₁ * g * k₂) = f g

/-- Characteristic indicator function `1_K : G → R` of `K ≤ G`. -/
@[expose] def indicatorFn [Semiring R] (K : Subgroup G) [DecidablePred (· ∈ K)] (g : G) : R :=
  if g ∈ K then 1 else 0

/-- Evaluation of `indicatorFn`. -/
@[simp, grind =] theorem indicatorFn_apply [Semiring R] (K : Subgroup G)
    [DecidablePred (· ∈ K)] (g : G) :
    indicatorFn (R := R) K g = if g ∈ K then 1 else 0 := rfl

/-- The indicator function `1_K` is `K`-bi-invariant. -/
theorem isBiInvariant_indicatorFn [Semiring R] (K : Subgroup G) [DecidablePred (· ∈ K)] :
    IsBiInvariant K (indicatorFn (R := R) K) := by
  intro k₁ hk₁ k₂ hk₂ g
  simp only [indicatorFn_apply]
  have hmem : k₁ * g * k₂ ∈ K ↔ g ∈ K := by
    refine ⟨fun h ↦ ?_, fun hg ↦ K.mul_mem (K.mul_mem hk₁ hg) hk₂⟩
    have h₁ : k₁⁻¹ * (k₁ * g * k₂) * k₂⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem (K.inv_mem hk₁) h) (K.inv_mem hk₂)
    have heq : k₁⁻¹ * (k₁ * g * k₂) * k₂⁻¹ = g := by group
    rwa [heq] at h₁
  by_cases hg : g ∈ K
  · simp [hg, hmem.mpr hg]
  · simp [hg, mt hmem.mp hg]

/-- Conjugation isomorphism `I_γ ≃* I_{h γ h⁻¹}`. -/
@[expose] def centralizerConjEquiv (h γ : G) :
    centralizerSubgroup G γ ≃* centralizerSubgroup G (h * γ * h⁻¹) where
  toFun z := ⟨h * z.1 * h⁻¹, by
    have hz : γ * z.1 = z.1 * γ := (mem_centralizerSubgroup_iff γ z.1).mp z.2
    rw [mem_centralizerSubgroup_iff]
    calc
      (h * γ * h⁻¹) * (h * z.1 * h⁻¹) = h * (γ * z.1) * h⁻¹ := by group
      _ = h * (z.1 * γ) * h⁻¹ := by rw [hz]
      _ = (h * z.1 * h⁻¹) * (h * γ * h⁻¹) := by group⟩
  invFun w := ⟨h⁻¹ * w.1 * h, by
    have hw := (mem_centralizerSubgroup_iff _ w.1).mp w.2
    rw [mem_centralizerSubgroup_iff]
    calc
      γ * (h⁻¹ * w.1 * h) = h⁻¹ * ((h * γ * h⁻¹) * w.1) * h := by group
      _ = h⁻¹ * (w.1 * (h * γ * h⁻¹)) * h := by rw [hw]
      _ = (h⁻¹ * w.1 * h) * γ := by group⟩
  left_inv _ := by ext; group
  right_inv _ := by ext; group
  map_mul' _ _ := by ext; simp only [Subgroup.coe_mul]; group

/-- Underlying element of `centralizerConjEquiv`. -/
@[simp, grind =] theorem coe_centralizerConjEquiv (h γ : G) (z : centralizerSubgroup G γ) :
    (centralizerConjEquiv h γ z : G) = h * z.1 * h⁻¹ := rfl

/-- Left translation `[g] ↦ [h * g]` identifies `OrbitalCoset G γ` with
`OrbitalCoset G (h * γ * h⁻¹)`. -/
@[expose] def orbitalCosetConjEquiv (h γ : G) :
    OrbitalCoset G γ ≃ OrbitalCoset G (h * γ * h⁻¹) where
  toFun := Quotient.lift (fun g : G ↦ OrbitalCoset.mk (h * γ * h⁻¹) (h * g)) fun g₁ g₂ hr ↦ by
    have hz : g₂ * g₁⁻¹ ∈ centralizerSubgroup G γ := QuotientGroup.rightRel_apply.mp hr
    rw [OrbitalCoset.mk_eq_mk_iff]
    have heq : (h * g₂) * (h * g₁)⁻¹ = h * (g₂ * g₁⁻¹) * h⁻¹ := by group
    rw [heq]
    exact (centralizerConjEquiv h γ ⟨g₂ * g₁⁻¹, hz⟩).2
  invFun := Quotient.lift (fun g : G ↦ OrbitalCoset.mk γ (h⁻¹ * g)) fun g₁ g₂ hr ↦ by
    have hw : g₂ * g₁⁻¹ ∈ centralizerSubgroup G (h * γ * h⁻¹) :=
      QuotientGroup.rightRel_apply.mp hr
    rw [OrbitalCoset.mk_eq_mk_iff]
    have heq : (h⁻¹ * g₂) * (h⁻¹ * g₁)⁻¹ = h⁻¹ * (g₂ * g₁⁻¹) * h := by group
    rw [heq]
    exact ((centralizerConjEquiv h γ).symm ⟨g₂ * g₁⁻¹, hw⟩).2
  left_inv x := by
    rcases OrbitalCoset.mk_surjective γ x with ⟨g, rfl⟩
    change OrbitalCoset.mk γ (h⁻¹ * (h * g)) = OrbitalCoset.mk γ g
    rw [inv_mul_cancel_left]
  right_inv y := by
    rcases OrbitalCoset.mk_surjective (h * γ * h⁻¹) y with ⟨g, rfl⟩
    change OrbitalCoset.mk (h * γ * h⁻¹) (h * (h⁻¹ * g)) = OrbitalCoset.mk (h * γ * h⁻¹) g
    rw [mul_inv_cancel_left]

/-- Evaluation of `orbitalCosetConjEquiv` on a right coset. -/
@[simp, grind =] theorem orbitalCosetConjEquiv_mk (h γ g : G) :
    orbitalCosetConjEquiv h γ (OrbitalCoset.mk γ g) = OrbitalCoset.mk (h * γ * h⁻¹) (h * g) := rfl

/-- Right translation `[g] ↦ [g * h⁻¹]` identifies `TwistedCoset G σ δ` with
`TwistedCoset G σ (TauCeti.sigmaConj G σ h δ)`. -/
@[expose] def twistedCosetSigmaConjEquiv (σ : G →* G) (h δ : G) :
    TwistedCoset G σ δ ≃ TwistedCoset G σ (TauCeti.sigmaConj G σ h δ) where
  toFun := Quotient.lift
    (fun g : G ↦ ((g * h⁻¹ : G) : TwistedCoset G σ (TauCeti.sigmaConj G σ h δ))) fun g₁ g₂ hl ↦ by
      have hz : g₁⁻¹ * g₂ ∈ TauCeti.sigmaCentralizer G σ δ := QuotientGroup.leftRel_apply.mp hl
      rw [QuotientGroup.eq]
      have heq : (g₁ * h⁻¹)⁻¹ * (g₂ * h⁻¹) = h * (g₁⁻¹ * g₂) * h⁻¹ := by group
      rw [heq]
      exact (TauCeti.sigmaCentralizerConjEquiv h δ ⟨g₁⁻¹ * g₂, hz⟩).2
  invFun := Quotient.lift (fun g : G ↦ ((g * h : G) : TwistedCoset G σ δ)) fun g₁ g₂ hl ↦ by
    have hw : g₁⁻¹ * g₂ ∈ TauCeti.sigmaCentralizer G σ (TauCeti.sigmaConj G σ h δ) :=
      QuotientGroup.leftRel_apply.mp hl
    rw [QuotientGroup.eq]
    have heq : (g₁ * h)⁻¹ * (g₂ * h) = h⁻¹ * (g₁⁻¹ * g₂) * h := by group
    rw [heq]
    exact ((TauCeti.sigmaCentralizerConjEquiv h δ).symm ⟨g₁⁻¹ * g₂, hw⟩).2
  left_inv x := by
    induction x using QuotientGroup.induction_on with | H g =>
    change ((g * h⁻¹ * h : G) : TwistedCoset G σ δ) = (g : TwistedCoset G σ δ)
    rw [inv_mul_cancel_right]
  right_inv y := by
    induction y using QuotientGroup.induction_on with | H g =>
    change ((g * h * h⁻¹ : G) : TwistedCoset G σ (TauCeti.sigmaConj G σ h δ)) =
      (g : TwistedCoset G σ (TauCeti.sigmaConj G σ h δ))
    rw [mul_inv_cancel_right]

/-- Evaluation of `twistedCosetSigmaConjEquiv` on a left coset. -/
@[simp, grind =] theorem twistedCosetSigmaConjEquiv_mk (σ : G →* G) (h δ g : G) :
    twistedCosetSigmaConjEquiv σ h δ (g : TwistedCoset G σ δ) =
      ((g * h⁻¹ : G) : TwistedCoset G σ (TauCeti.sigmaConj G σ h δ)) := rfl

/-- **Conjugacy invariance of discrete orbital integrals** (`γ ↦ h * γ * h⁻¹`). -/
theorem orbitalIntegral_conj [AddCommMonoid R] (h γ : G) (S : Finset (OrbitalCoset G γ))
    (f : G → R) :
    orbitalIntegral (h * γ * h⁻¹) (S.map (orbitalCosetConjEquiv h γ).toEmbedding) f =
      orbitalIntegral γ S f := by
  unfold orbitalIntegral
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases OrbitalCoset.mk_surjective γ x with ⟨g, rfl⟩
  change f ((h * g)⁻¹ * (h * γ * h⁻¹) * (h * g)) = f (g⁻¹ * γ * g)
  congr 1
  group

/-- Conjugacy invariance of `fullOrbitalIntegral`. -/
theorem fullOrbitalIntegral_conj [AddCommMonoid R] (h γ : G) [Fintype (OrbitalCoset G γ)]
    [Fintype (OrbitalCoset G (h * γ * h⁻¹))] (f : G → R) :
    fullOrbitalIntegral (h * γ * h⁻¹) f = fullOrbitalIntegral γ f := by
  rw [fullOrbitalIntegral_def, fullOrbitalIntegral_def, ← orbitalIntegral_conj h γ Finset.univ f]
  congr 1
  ext _
  simp

/-- **`σ`-conjugacy invariance of `twistedOrbitalIntegral`**. -/
theorem twistedOrbitalIntegral_sigmaConj [AddCommMonoid R] (σ : G →* G) (h δ : G)
    (S_tw : Finset (TwistedCoset G σ δ)) (φ : G → R) :
    twistedOrbitalIntegral σ (TauCeti.sigmaConj G σ h δ)
        (S_tw.map (twistedCosetSigmaConjEquiv σ h δ).toEmbedding) φ =
      twistedOrbitalIntegral σ δ S_tw φ := by
  unfold twistedOrbitalIntegral
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  induction x using QuotientGroup.induction_on with | H g =>
  change φ (TauCeti.sigmaConj G σ (g * h⁻¹) (TauCeti.sigmaConj G σ h δ)) =
    φ (TauCeti.sigmaConj G σ g δ)
  rw [TauCeti.sigmaConj_mul, TauCeti.sigmaConj_inv_sigmaConj]

/-- `σ`-conjugacy invariance of `fullTwistedOrbitalIntegral`. -/
theorem fullTwistedOrbitalIntegral_sigmaConj [AddCommMonoid R] (σ : G →* G) (h δ : G)
    [Fintype (TwistedCoset G σ δ)] [Fintype (TwistedCoset G σ (TauCeti.sigmaConj G σ h δ))]
    (φ : G → R) :
    fullTwistedOrbitalIntegral σ (TauCeti.sigmaConj G σ h δ) φ =
      fullTwistedOrbitalIntegral σ δ φ := by
  rw [fullTwistedOrbitalIntegral_def, fullTwistedOrbitalIntegral_def,
    ← twistedOrbitalIntegral_sigmaConj σ h δ Finset.univ φ]
  congr 1
  ext _
  simp

/-- Nontrivial Frobenius automorphism `σ = Ad((0 1)) : S_3 ≃* S_3`. -/
@[expose] def frobSwap01Aut : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
  MulAut.conj (Equiv.swap 0 1)

/-- Definitional unfolding of `frobSwap01Aut`. -/
theorem frobSwap01Aut_def : frobSwap01Aut = MulAut.conj (Equiv.swap 0 1) := rfl

/-- Characteristic test function `φ = 1_{(0 2)} : S_3 → ℚ` for Frobenius-twisted witnesses. -/
@[expose] def witnessTwistedFn (g : Equiv.Perm (Fin 3)) : ℚ :=
  ((if g = Equiv.swap 0 2 then 1 else 0 : ℤ) : ℚ)

/-- Naive un-quotiented twisted sum `∑_{g ∈ G} φ(g δ σ(g)⁻¹)` without dividing by `J_δ`. -/
@[expose] def unquotientedTwistedSum [Fintype G] [AddCommMonoid R]
    (σ : G →* G) (δ : G) (φ : G → R) : R :=
  ∑ g : G, φ (TauCeti.sigmaConj G σ g δ)

/-- Definitional unfolding of `unquotientedTwistedSum`. -/
theorem unquotientedTwistedSum_def [Fintype G] [AddCommMonoid R]
    (σ : G →* G) (δ : G) (φ : G → R) :
    unquotientedTwistedSum σ δ φ = ∑ g : G, φ (TauCeti.sigmaConj G σ g δ) := rfl

/-- **Exact `|J_δ|` overcounting formula**: naive summation over `G` multiplies
`fullTwistedOrbitalIntegral` by `|J_δ|`. -/
theorem unquotientedTwistedSum_eq_card_mul [Fintype G] [DecidableEq G]
    [AddCommMonoid R] (σ : G →* G) (δ : G) (φ : G → R) :
    unquotientedTwistedSum σ δ φ =
      Fintype.card (TauCeti.sigmaCentralizer G σ δ) • fullTwistedOrbitalIntegral σ δ φ := by
  change (∑ g ∈ (Finset.univ : Finset G), φ (TauCeti.sigmaConj G σ g δ)) = _
  have hdec : DecidableEq (TwistedCoset G σ δ) :=
    inferInstanceAs (DecidableEq (G ⧸ TauCeti.sigmaCentralizer G σ δ))
  rw [← @Finset.sum_fiberwise_of_maps_to _ _ _ _ Finset.univ Finset.univ hdec
    (fun g : G ↦ (g : TwistedCoset G σ δ)) (fun _ _ ↦ Finset.mem_univ _)]
  rw [fullTwistedOrbitalIntegral_def, twistedOrbitalIntegral_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  induction x using QuotientGroup.induction_on with | H g₀ =>
  have hconst : ∀ g ∈ @Finset.filter G
      (fun g ↦ (g : TwistedCoset G σ δ) = (g₀ : TwistedCoset G σ δ))
      (fun g ↦ hdec (g : TwistedCoset G σ δ) (g₀ : TwistedCoset G σ δ)) Finset.univ,
      φ (TauCeti.sigmaConj G σ g δ) = twistedIntegrand σ δ φ (g₀ : TwistedCoset G σ δ) := by
    intro g hg
    change twistedIntegrand σ δ φ (g : TwistedCoset G σ δ) = _
    rw [(@Finset.mem_filter _ _ _ _ _).mp hg |>.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const]
  congr 1
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (z : TauCeti.sigmaCentralizer G σ δ) _ ↦ g₀ * z.1) ?_ ?_ ?_
  · intro z _
    rw [@Finset.mem_filter]
    refine ⟨Finset.mem_univ _, QuotientGroup.eq.mpr ?_⟩
    have heq : (g₀ * z.1)⁻¹ * g₀ = z.1⁻¹ := by group
    rw [heq]
    exact (TauCeti.sigmaCentralizer G σ δ).inv_mem z.2
  · intro _ _ _ _ hab
    exact Subtype.ext (mul_left_cancel hab)
  · intro g hg
    have hg' : g⁻¹ * g₀ ∈ TauCeti.sigmaCentralizer G σ δ :=
      QuotientGroup.eq.mp ((@Finset.mem_filter _ _ _ _ _).mp hg).2
    refine ⟨⟨g₀⁻¹ * g, ?_⟩, Finset.mem_univ _, by group⟩
    have heq : g₀⁻¹ * g = (g⁻¹ * g₀)⁻¹ := by group
    rw [heq]
    exact (TauCeti.sigmaCentralizer G σ δ).inv_mem hg'

end BiInvarianceAndConjugacy

/-! ### 2. Kottwitz Volume Factors and Single-Isogeny-Class Fixed-Point Factorization -/

section KottwitzIsogenyFormula

private theorem card_rightRel_fiber {G : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] (g₀ : G) :
    (Finset.univ.filter fun g : G ↦
        Quotient.mk (QuotientGroup.rightRel H) g =
          Quotient.mk (QuotientGroup.rightRel H) g₀).card = Fintype.card H := by
  classical
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (h : H) _ ↦ h.1 * g₀) ?_ ?_ ?_
  · intro h _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
      QuotientGroup.rightRel_apply]
    have heq : g₀ * (h.1 * g₀)⁻¹ = h.1⁻¹ := by group
    rw [heq]
    exact H.inv_mem h.2
  · intro _ _ _ _ hab
    exact Subtype.ext (mul_right_cancel hab)
  · intro g hg
    have hg' : g₀ * g⁻¹ ∈ H :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (Finset.mem_filter.mp hg).2)
    refine ⟨⟨g * g₀⁻¹, ?_⟩, Finset.mem_univ _, by group⟩
    have heq : g * g₀⁻¹ = (g₀ * g⁻¹)⁻¹ := by group
    rw [heq]
    exact H.inv_mem hg'

/-- Summing `f(g⁻¹ * γ * g)` over all `g ∈ G` equals `|I_γ| • fullOrbitalIntegral γ f`. -/
theorem sum_univ_conj_eq_card_mul_fullOrbitalIntegral {G R : Type*} [Group G] [Fintype G]
    [DecidableEq G] [AddCommMonoid R] (γ : G) (f : G → R) :
    (∑ g : G, f (g⁻¹ * γ * g)) =
      Fintype.card (centralizerSubgroup G γ) • fullOrbitalIntegral γ f := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (fun g _ ↦ Finset.mem_univ (OrbitalCoset.mk γ g))]
  rw [fullOrbitalIntegral_def, orbitalIntegral_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases OrbitalCoset.mk_surjective γ x with ⟨g₀, rfl⟩
  have hconst : ∀ g ∈ Finset.univ.filter (fun g : G ↦ OrbitalCoset.mk γ g = OrbitalCoset.mk γ g₀),
      f (g⁻¹ * γ * g) = orbitalIntegrand γ f (OrbitalCoset.mk γ g₀) := by
    intro g hg
    rw [← (Finset.mem_filter.mp hg).2, orbitalIntegrand_mk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const]
  congr 1
  exact card_rightRel_fiber (H := centralizerSubgroup G γ) g₀

variable {R G₀ G_away G_p : Type*} [CommRing R] [Group G₀] [Group G_away] [Group G_p]

/-- **Kottwitz volume factor** `c(γ₀; γ, δ) = vol(I(ℚ) \ I(𝔸_f)) * |Ker₁|`. -/
@[expose] def kottwitzVolumeFactor {α : Type*} (volQuotient : R) (Ker1 : Finset α) : R :=
  volQuotient * (Ker1.card : R)

/-- Definitional unfolding of `kottwitzVolumeFactor`. -/
theorem kottwitzVolumeFactor_def {α : Type*} (volQuotient : R) (Ker1 : Finset α) :
    kottwitzVolumeFactor volQuotient Ker1 = volQuotient * (Ker1.card : R) := rfl

/-- Representation trace `tr(γ₀ | W_ξ)` of `ρ_ξ : G₀ →* GL_d(R)`. -/
@[expose] def localSystemTrace {d : Type*} [Fintype d] [DecidableEq d]
    (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R) (γ₀ : G₀) : R :=
  Matrix.trace (ρ_ξ γ₀ : Matrix d d R)

/-- Evaluation of `localSystemTrace`. -/
@[simp, grind =] theorem localSystemTrace_apply {d : Type*} [Fintype d] [DecidableEq d]
    (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R) (γ₀ : G₀) :
    localSystemTrace ρ_ξ γ₀ = Matrix.trace (ρ_ξ γ₀ : Matrix d d R) := rfl

/-- Standard permutation matrix representation `Perm(d) →* Matrix d d S`. -/
@[expose] def permMatrixHom (d S : Type*) [Fintype d] [DecidableEq d] [CommRing S] :
    Equiv.Perm d →* Matrix d d S where
  toFun σ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  map_one' := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.one_apply_ne hij]
      simp [hij]
  map_mul' σ τ := by
    ext i k
    by_cases hik : i = σ (τ k)
    · simp [Matrix.mul_apply, mul_ite, Equiv.Perm.mul_apply, hik]
    · simp [Matrix.mul_apply, mul_ite, Equiv.Perm.mul_apply, hik]

/-- Standard permutation `GL_d(S)` local system representation `Perm(d) →* GL_d(S)`. -/
@[expose] def permGLRep (d S : Type*) [Fintype d] [DecidableEq d] [CommRing S] :
    Equiv.Perm d →* Matrix.GeneralLinearGroup d S :=
  (Units.map (permMatrixHom d S)).comp toUnits.toMonoidHom

/-- Matrix entries of `permGLRep`. -/
@[simp, grind =] theorem coe_permGLRep {d S : Type*} [Fintype d] [DecidableEq d] [CommRing S]
    (σ : Equiv.Perm d) (i j : d) :
    (permGLRep d S σ : Matrix d d S) i j = if i = σ j then 1 else 0 := rfl

/-- **Conjugacy invariance of `localSystemTrace`**. -/
theorem localSystemTrace_conj {d : Type*} [Fintype d] [DecidableEq d]
    (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R) (h₀ γ₀ : G₀) :
    localSystemTrace ρ_ξ (h₀ * γ₀ * h₀⁻¹) = localSystemTrace ρ_ξ γ₀ := by
  rw [localSystemTrace_apply, localSystemTrace_apply, map_mul, map_mul, Units.val_mul,
    Units.val_mul, Matrix.trace_mul_comm ((ρ_ξ h₀ : Matrix d d R) * (ρ_ξ γ₀ : Matrix d d R)),
    ← Matrix.mul_assoc]
  have hinv : (ρ_ξ h₀⁻¹ : Matrix d d R) * (ρ_ξ h₀ : Matrix d d R) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [hinv, Matrix.one_mul]

/-- Unfactored point-level Lefschetz--Hecke trace sum over `Ker1 × S_away × S_tw`. -/
@[expose] def isogenyFixedPointSum {α d : Type*} [Fintype d] [DecidableEq d]
    (volQuotient : R) (Ker1 : Finset α) (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R)
    (σ : G_p →* G_p) (γ₀ : G₀) (γ : G_away) (δ : G_p)
    (S_away : Finset (OrbitalCoset G_away γ)) (S_tw : Finset (TwistedCoset G_p σ δ))
    (f_away : G_away → R) (φ_r : G_p → R) : R :=
  ∑ _k ∈ Ker1, ∑ x_away ∈ S_away, ∑ x_p ∈ S_tw,
    volQuotient * orbitalIntegrand γ f_away x_away *
      twistedIntegrand σ δ φ_r x_p * localSystemTrace ρ_ξ γ₀

/-- Factored Kottwitz contribution `c(γ₀; γ, δ) * O_γ(f^p) * TO_{δσ}(φ_r) * tr(γ₀ | W_ξ)`. -/
@[expose] def kottwitzTripleContribution {α d : Type*} [Fintype d] [DecidableEq d]
    (volQuotient : R) (Ker1 : Finset α) (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R)
    (σ : G_p →* G_p) (γ₀ : G₀) (γ : G_away) (δ : G_p)
    (S_away : Finset (OrbitalCoset G_away γ)) (S_tw : Finset (TwistedCoset G_p σ δ))
    (f_away : G_away → R) (φ_r : G_p → R) : R :=
  kottwitzVolumeFactor volQuotient Ker1 * orbitalIntegral γ S_away f_away *
    twistedOrbitalIntegral σ δ S_tw φ_r * localSystemTrace ρ_ξ γ₀

/-- **Kottwitz's single-isogeny-class fixed-point formula (Kottwitz 1992, §19)**. -/
theorem isogenyFixedPointSum_eq_kottwitzTripleContribution {α d : Type*} [Fintype d]
    [DecidableEq d] (volQuotient : R) (Ker1 : Finset α)
    (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R) (σ : G_p →* G_p)
    (γ₀ : G₀) (γ : G_away) (δ : G_p)
    (S_away : Finset (OrbitalCoset G_away γ)) (S_tw : Finset (TwistedCoset G_p σ δ))
    (f_away : G_away → R) (φ_r : G_p → R) :
    isogenyFixedPointSum volQuotient Ker1 ρ_ξ σ γ₀ γ δ S_away S_tw f_away φ_r =
      kottwitzTripleContribution volQuotient Ker1 ρ_ξ σ γ₀ γ δ S_away S_tw f_away φ_r := by
  unfold isogenyFixedPointSum kottwitzTripleContribution kottwitzVolumeFactor
  rw [orbitalIntegral_def, twistedOrbitalIntegral_def]
  have htw : ∀ x_away : OrbitalCoset G_away γ,
      (∑ x_p ∈ S_tw, volQuotient * orbitalIntegrand γ f_away x_away *
          twistedIntegrand σ δ φ_r x_p * localSystemTrace ρ_ξ γ₀) =
        (volQuotient * orbitalIntegrand γ f_away x_away) *
          ((∑ x_p ∈ S_tw, twistedIntegrand σ δ φ_r x_p) * localSystemTrace ρ_ξ γ₀) := by
    intro x_away
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  simp only [htw, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Simultaneous tri-equivariance of Kottwitz's triple contribution**. -/
theorem kottwitzTripleContribution_invariant {α d : Type*} [Fintype d] [DecidableEq d]
    (volQuotient : R) (Ker1 : Finset α) (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R)
    (σ : G_p →* G_p) (h₀ γ₀ : G₀) (h_away γ : G_away) (h_p δ : G_p)
    (S_away : Finset (OrbitalCoset G_away γ)) (S_tw : Finset (TwistedCoset G_p σ δ))
    (f_away : G_away → R) (φ_r : G_p → R) :
    kottwitzTripleContribution volQuotient Ker1 ρ_ξ σ
        (h₀ * γ₀ * h₀⁻¹) (h_away * γ * h_away⁻¹) (TauCeti.sigmaConj G_p σ h_p δ)
        (S_away.map (orbitalCosetConjEquiv h_away γ).toEmbedding)
        (S_tw.map (twistedCosetSigmaConjEquiv σ h_p δ).toEmbedding) f_away φ_r =
      kottwitzTripleContribution volQuotient Ker1 ρ_ξ σ γ₀ γ δ S_away S_tw f_away φ_r := by
  unfold kottwitzTripleContribution
  rw [localSystemTrace_conj, orbitalIntegral_conj, twistedOrbitalIntegral_sigmaConj]

/-- Total fixed-point trace summed over any finite index set `Idx` of Kottwitz triples. -/
theorem sum_isogenyClasses_fixedPointSum {ι α d : Type*} [Fintype d] [DecidableEq d]
    (Idx : Finset ι) (vol : ι → R) (Ker1 : ι → Finset α)
    (ρ_ξ : G₀ →* Matrix.GeneralLinearGroup d R) (σ : G_p →* G_p)
    (γ₀ : ι → G₀) (γ : ι → G_away) (δ : ι → G_p)
    (S_away : ∀ i, Finset (OrbitalCoset G_away (γ i)))
    (S_tw : ∀ i, Finset (TwistedCoset G_p σ (δ i)))
    (f_away : G_away → R) (φ_r : G_p → R) :
    (∑ i ∈ Idx, isogenyFixedPointSum (vol i) (Ker1 i) ρ_ξ σ (γ₀ i) (γ i) (δ i)
        (S_away i) (S_tw i) f_away φ_r) =
      ∑ i ∈ Idx, kottwitzVolumeFactor (vol i) (Ker1 i) *
        orbitalIntegral (γ i) (S_away i) f_away *
        twistedOrbitalIntegral σ (δ i) (S_tw i) φ_r *
        localSystemTrace ρ_ξ (γ₀ i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact isogenyFixedPointSum_eq_kottwitzTripleContribution
    (vol i) (Ker1 i) ρ_ξ σ (γ₀ i) (γ i) (δ i) (S_away i) (S_tw i) f_away φ_r

/-- Concrete non-class-invariant Hecke test function `f : S_3 → ℚ` taking values `10` at `1`,
`3` at `(0 1)`, `5` at `(0 1 2)`, and `0` elsewhere. -/
@[expose] def witnessSelbergFn (g : Equiv.Perm (Fin 3)) : ℚ :=
  ((if g = 1 then 10
    else if g = Equiv.swap 0 1 then 3
    else if g = Equiv.swap 0 1 * Equiv.swap 1 2 then 5
    else 0 : ℤ) : ℚ)

end KottwitzIsogenyFormula

/-! ### 3. Iterated Frobenius Twisted Norms, Kottwitz Triples, and Dual-Center Vanishing -/

private lemma mulEquiv_pow_succ_apply {G : Type*} [Group G] (σ : G ≃* G) (r : ℕ) (x : G) :
    (σ ^ (r + 1)) x = (σ ^ r) (σ x) := by
  rw [pow_succ]
  rfl

private lemma mulEquiv_pow_add_apply {G : Type*} [Group G] (σ : G ≃* G) (r s : ℕ) (x : G) :
    (σ ^ (r + s)) x = (σ ^ r) ((σ ^ s) x) := by
  rw [pow_add]
  rfl

private lemma map_eq_of_isConj {G A : Type*} [Group G] [CommGroup A]
    (f : G →* A) {x y : G} (hxy : IsConj x y) :
    f x = f y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

section TwistedNorm

variable {G_L : Type*} [Group G_L]

/-- The **`r`-th iterated Frobenius twisted norm**
`N_r(δ) = δ * σ(δ) * ⋯ * σ^(r - 1)(δ)` on a group `G_L` equipped with `σ : G_L ≃* G_L`. -/
@[expose] def twistedNorm (σ : G_L ≃* G_L) : ℕ → G_L → G_L
  | 0, _ => 1
  | r + 1, δ => twistedNorm σ r δ * (σ ^ r) δ

/-- Evaluation of `twistedNorm` at `r = 0`. -/
@[simp, grind =] theorem twistedNorm_zero (σ : G_L ≃* G_L) (δ : G_L) :
    twistedNorm σ 0 δ = 1 := rfl

/-- Recursive step of `twistedNorm`. -/
@[simp, grind =] theorem twistedNorm_succ (σ : G_L ≃* G_L) (r : ℕ) (δ : G_L) :
    twistedNorm σ (r + 1) δ = twistedNorm σ r δ * (σ ^ r) δ := rfl

/-- The first twisted norm is the identity map `N_1(δ) = δ`. -/
theorem twistedNorm_one (σ : G_L ≃* G_L) (δ : G_L) :
    twistedNorm σ 1 δ = δ := by
  rw [twistedNorm_succ, twistedNorm_zero, pow_zero, one_mul]
  rfl

/-- Explicit expansion `N_2(δ) = δ * σ(δ)`. -/
theorem twistedNorm_two (σ : G_L ≃* G_L) (δ : G_L) :
    twistedNorm σ 2 δ = δ * σ δ := by
  change twistedNorm σ (1 + 1) δ = δ * σ δ
  rw [twistedNorm_succ, twistedNorm_one, pow_one]

/-- The twisted norm of `1` is `1` for every `r : ℕ`. -/
@[simp, grind =] theorem twistedNorm_one_right (σ : G_L ≃* G_L) (r : ℕ) :
    twistedNorm σ r 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [twistedNorm_succ, ih, map_one, one_mul]

/-- Cocycle addition law `N_{r + s}(δ) = N_r(δ) * σ^r(N_s(δ))`. -/
theorem twistedNorm_add (σ : G_L ≃* G_L) (r s : ℕ) (δ : G_L) :
    twistedNorm σ (r + s) δ = twistedNorm σ r δ * (σ ^ r) (twistedNorm σ s δ) := by
  induction s with
  | zero => rw [Nat.add_zero, twistedNorm_zero, map_one, mul_one]
  | succ s ih =>
    rw [← Nat.add_assoc, twistedNorm_succ, ih, twistedNorm_succ, map_mul, mul_assoc]
    rw [mulEquiv_pow_add_apply σ r s δ]

/-- **Coboundary / `σ`-conjugacy telescoping formula** (Kottwitz 1982, §2). -/
theorem twistedNorm_sigmaConj (σ : G_L ≃* G_L) (r : ℕ) (g δ : G_L) :
    twistedNorm σ r (TauCeti.sigmaConj G_L σ.toMonoidHom g δ) =
      TauCeti.sigmaConj G_L (σ ^ r).toMonoidHom g (twistedNorm σ r δ) := by
  induction r with
  | zero =>
    rw [twistedNorm_zero, TauCeti.sigmaConj_def, pow_zero]
    change 1 = g * 1 * g⁻¹
    rw [mul_one, mul_inv_cancel]
  | succ r ih =>
    rw [twistedNorm_succ, ih]
    rw [TauCeti.sigmaConj_def, TauCeti.sigmaConj_def, TauCeti.sigmaConj_def]
    change (g * twistedNorm σ r δ * ((σ ^ r) g)⁻¹) * (σ ^ r) (g * δ * (σ g)⁻¹) =
      g * (twistedNorm σ r δ * (σ ^ r) δ) * ((σ ^ (r + 1)) g)⁻¹
    rw [map_mul, map_mul, map_inv, mulEquiv_pow_succ_apply σ r g]
    group

/-- **Ordinary conjugacy invariance when `σ ^ r = MulEquiv.refl G_L`**. -/
theorem isConj_twistedNorm_of_sigmaConj (σ : G_L ≃* G_L) {r : ℕ}
    (hσr : σ ^ r = MulEquiv.refl G_L) {δ δ' : G_L}
    (h : TauCeti.SigmaConjRel G_L σ.toMonoidHom δ δ') :
    IsConj (twistedNorm σ r δ) (twistedNorm σ r δ') := by
  obtain ⟨g, rfl⟩ := (TauCeti.sigmaConjRel_iff _ _).mp h
  refine isConj_iff.mpr ⟨g, ?_⟩
  rw [twistedNorm_sigmaConj, TauCeti.sigmaConj_def, hσr]
  rfl

end TwistedNorm

/-- **Local-global comparison embedding** for a reductive group across rational points `G_Q`,
away-from-`p` adelic points `G_afp`, degree-`r` unramified local points `G_Lr`, and ambient
geometric comparison groups `G_geom`, `G_afp_bar`, `G_p_bar`, and `G_infty`. -/
structure LocalGlobalEmbedding (G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty : Type*)
    [Group G_Q] [Group G_afp] [Group G_Lr] [Group G_geom]
    [Group G_afp_bar] [Group G_p_bar] [Group G_infty] where
  /-- Embedding `G(ℚ) → G(ℚ̄)` defining global stable conjugacy. -/
  toGeom : G_Q →* G_geom
  /-- Geometric base-change homomorphism `G(ℚ̄) → G(𝔸̄_f^p)` away from `p`. -/
  geomToAfpBar : G_geom →* G_afp_bar
  /-- Embedding `G(𝔸_f^p) → G(𝔸̄_f^p)` away from `p`. -/
  afpToBar : G_afp →* G_afp_bar
  /-- Geometric base-change homomorphism `G(ℚ̄) → G(ℚ̄_p)` at `p`. -/
  geomToPBar : G_geom →* G_p_bar
  /-- Local embedding `G(L_r) → G(ℚ̄_p)` at `p`. -/
  lrToPBar : G_Lr →* G_p_bar
  /-- Archimedean comparison homomorphism `G(ℚ̄) → G(ℝ)`. -/
  geomToInfty : G_geom →* G_infty
  /-- Fundamental compact-modulo-center Cartan subgroup `K_∞ ≤ G(ℝ)` for real ellipticity. -/
  compactCartan : Subgroup G_infty

/-- **Abelianized obstruction character homomorphisms** defining fixed-ambient-group (Borovoi
$G$-level) local invariants away from `p`, at `p` (via `TauCeti.KottwitzSet.kottwitzInvariant`),
and at `∞` in an additive abelian group `A_obs` (modeling the global abelianized quotient
`𝔎(G / ℚ)^D`, which coincides with the full centralizer invariant `𝔎(I₀ / ℚ)^D` for simple
division-algebra unitary PEL groups where `𝔎(I₀ / ℚ) = 1`; Harris–Taylor 2001, Lemma V.1.2). -/
structure ObstructionHom (G_geom G_afp G_Lr : Type*)
    [Group G_geom] [Group G_afp] [Group G_Lr]
    (σ : G_Lr ≃* G_Lr) (A_obs : Type*) [AddCommGroup A_obs] where
  /-- Away-from-`p` character `G(𝔸_f^p) →* Multiplicative A_obs`. -/
  charAfp : G_afp →* Multiplicative A_obs
  /-- Global away-from-`p` reference character `G(ℚ̄) →* Multiplicative A_obs`. -/
  refAfp : G_geom →* Multiplicative A_obs
  /-- At-`p` character `G(L_r) →* Multiplicative A_obs`. -/
  charAtP : G_Lr →* Multiplicative A_obs
  /-- `σ`-invariance of `charAtP`, ensuring descent to `TauCeti.KottwitzSet`. -/
  charAtP_sigma : ∀ δ : G_Lr, charAtP (σ.toMonoidHom δ) = charAtP δ
  /-- Global at-`p` reference character `G(ℚ̄) →* Multiplicative A_obs`. -/
  refAtP : G_geom →* Multiplicative A_obs
  /-- Archimedean character `G(ℚ̄) →* Multiplicative A_obs`. -/
  charInfty : G_geom →* Multiplicative A_obs
  /-- Archimedean Hodge cocharacter shift `c_∞ ∈ A_obs`. -/
  shiftInfty : A_obs

section PreKottwitzTripleDefs

variable {G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty : Type*}
variable [Group G_Q] [Group G_afp] [Group G_Lr] [Group G_geom]
variable [Group G_afp_bar] [Group G_p_bar] [Group G_infty]
variable (emb : LocalGlobalEmbedding G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty)

/-- Global **stable conjugacy** `γ₀ ~_st γ₀'` defined as ordinary conjugacy in `G_geom`. -/
@[expose] def StablyConj (γ₀ γ₀' : G_Q) : Prop :=
  IsConj (emb.toGeom γ₀) (emb.toGeom γ₀')

/-- Definitional unfolding of `StablyConj`. -/
@[simp, grind =] theorem stablyConj_iff (γ₀ γ₀' : G_Q) :
    StablyConj emb γ₀ γ₀' ↔ IsConj (emb.toGeom γ₀) (emb.toGeom γ₀') := Iff.rfl

/-- `StablyConj emb` is an equivalence relation on `G_Q`. -/
theorem equivalence_stablyConj : Equivalence (StablyConj emb) where
  refl γ₀ := IsConj.refl (emb.toGeom γ₀)
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- **Stable conjugacy matching away from `p`** between `γ₀ ∈ G_Q` and `γ ∈ G_afp`. -/
@[expose] def StablyConjAwayFromP (γ₀ : G_Q) (γ : G_afp) : Prop :=
  IsConj (emb.geomToAfpBar (emb.toGeom γ₀)) (emb.afpToBar γ)

/-- Definitional unfolding of `StablyConjAwayFromP`. -/
@[simp, grind =] theorem stablyConjAwayFromP_iff (γ₀ : G_Q) (γ : G_afp) :
    StablyConjAwayFromP emb γ₀ γ ↔
      IsConj (emb.geomToAfpBar (emb.toGeom γ₀)) (emb.afpToBar γ) := Iff.rfl

/-- **Twisted-norm stable conjugacy matching at `p`** between `γ₀ ∈ G_Q` and `δ ∈ G_Lr`:
`γ₀` matches `N_r(δ) = twistedNorm σ r δ` stably in `G_p_bar`. -/
@[expose] def StablyConjNormAtP (σ : G_Lr ≃* G_Lr) (r : ℕ) (γ₀ : G_Q) (δ : G_Lr) : Prop :=
  IsConj (emb.geomToPBar (emb.toGeom γ₀)) (emb.lrToPBar (twistedNorm σ r δ))

/-- Definitional unfolding of `StablyConjNormAtP`. -/
@[simp, grind =] theorem stablyConjNormAtP_iff (σ : G_Lr ≃* G_Lr) (r : ℕ) (γ₀ : G_Q) (δ : G_Lr) :
    StablyConjNormAtP emb σ r γ₀ δ ↔
      IsConj (emb.geomToPBar (emb.toGeom γ₀)) (emb.lrToPBar (twistedNorm σ r δ)) := Iff.rfl

/-- **Real ellipticity at `∞`**: `γ₀ ∈ G_Q` conjugates in `G_infty` into `emb.compactCartan`. -/
@[expose] def EllipticAtInfty (γ₀ : G_Q) : Prop :=
  ∃ h : G_infty, h * emb.geomToInfty (emb.toGeom γ₀) * h⁻¹ ∈ emb.compactCartan

/-- Definitional unfolding of `EllipticAtInfty`. -/
theorem ellipticAtInfty_iff (γ₀ : G_Q) :
    EllipticAtInfty emb γ₀ ↔
      ∃ h : G_infty, h * emb.geomToInfty (emb.toGeom γ₀) * h⁻¹ ∈ emb.compactCartan := Iff.rfl

/-- A **pre-Kottwitz triple** `(γ₀, γ, δ)` satisfying stable conjugacy away from `p`,
twisted-norm stable conjugacy at `p`, and real ellipticity at `∞`. -/
@[ext] structure PreKottwitzTriple (σ : G_Lr ≃* G_Lr) (r : ℕ) where
  /-- Rational semisimple component `γ₀ ∈ G(ℚ)`. -/
  gamma0 : G_Q
  /-- Away-from-`p` adelic component `γ ∈ G(𝔸_f^p)`. -/
  gamma : G_afp
  /-- Unramified degree-`r` Frobenius-twisted component `δ ∈ G(L_r)`. -/
  delta : G_Lr
  /-- Away-from-`p` stable conjugacy matching `γ₀ ~_st γ`. -/
  stablyConj_afp : StablyConjAwayFromP emb gamma0 gamma
  /-- At-`p` twisted-norm stable conjugacy matching `γ₀ ~_st N_r(δ)`. -/
  stablyConj_p : StablyConjNormAtP emb σ r gamma0 delta
  /-- Archimedean ellipticity of `γ₀` in `G(ℝ)`. -/
  elliptic_infty : EllipticAtInfty emb gamma0

/-- **Equivalence of pre-Kottwitz triples** `(γ₀, γ, δ) ~ (γ₀', γ', δ')`. -/
@[expose] def PreKottwitzTripleEquiv
    {emb : LocalGlobalEmbedding G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty}
    {σ : G_Lr ≃* G_Lr} {r : ℕ} (t t' : PreKottwitzTriple emb σ r) : Prop :=
  StablyConj emb t.gamma0 t'.gamma0 ∧
    IsConj t.gamma t'.gamma ∧
    TauCeti.SigmaConjRel G_Lr σ.toMonoidHom t.delta t'.delta

/-- `PreKottwitzTripleEquiv` is an equivalence relation. -/
theorem equivalence_preKottwitzTripleEquiv (σ : G_Lr ≃* G_Lr) (r : ℕ) :
    Equivalence (PreKottwitzTripleEquiv (emb := emb) (σ := σ) (r := r)) where
  refl t := ⟨(equivalence_stablyConj emb).refl t.gamma0, IsConj.refl t.gamma,
    (TauCeti.equivalence_sigmaConjRel G_Lr σ.toMonoidHom).refl t.delta⟩
  symm h := ⟨(equivalence_stablyConj emb).symm h.1, h.2.1.symm,
    (TauCeti.equivalence_sigmaConjRel G_Lr σ.toMonoidHom).symm h.2.2⟩
  trans h₁ h₂ := ⟨(equivalence_stablyConj emb).trans h₁.1 h₂.1, h₁.2.1.trans h₂.2.1,
    (TauCeti.equivalence_sigmaConjRel G_Lr σ.toMonoidHom).trans h₁.2.2 h₂.2.2⟩

/-- Setoid of equivalence classes of pre-Kottwitz triples. -/
@[expose, instance_reducible] def preKottwitzTripleSetoid (σ : G_Lr ≃* G_Lr) (r : ℕ) :
    Setoid (PreKottwitzTriple emb σ r) :=
  ⟨PreKottwitzTripleEquiv, equivalence_preKottwitzTripleEquiv emb σ r⟩

/-- Local Kottwitz invariant `κ^p(γ₀, γ)` away from `p`. -/
@[expose] def obsAwayFromP {σ : G_Lr ≃* G_Lr} {r : ℕ} {A_obs : Type*} [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) (t : PreKottwitzTriple emb σ r) : A_obs :=
  Multiplicative.toAdd (obs.charAfp t.gamma) -
    Multiplicative.toAdd (obs.refAfp (emb.toGeom t.gamma0))

/-- Local Kottwitz invariant `κ_p(γ₀, δ)` at `p`, defined via
`TauCeti.KottwitzSet.kottwitzInvariant`. -/
@[expose] def obsAtP {σ : G_Lr ≃* G_Lr} {r : ℕ} {A_obs : Type*} [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) (t : PreKottwitzTriple emb σ r) : A_obs :=
  Multiplicative.toAdd
      (TauCeti.KottwitzSet.kottwitzInvariant obs.charAtP obs.charAtP_sigma
        (TauCeti.KottwitzSet.mk t.delta)) -
    Multiplicative.toAdd (obs.refAtP (emb.toGeom t.gamma0))

/-- Archimedean Kottwitz invariant `κ_∞(γ₀)` at `∞`. -/
@[expose] def obsAtInfty {σ : G_Lr ≃* G_Lr} {r : ℕ} {A_obs : Type*} [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) (t : PreKottwitzTriple emb σ r) : A_obs :=
  Multiplicative.toAdd (obs.charInfty (emb.toGeom t.gamma0)) + obs.shiftInfty

/-- The total **Kottwitz obstruction**
`κ_G(γ₀, γ, δ) = κ^p(γ₀, γ) + κ_p(γ₀, δ) + κ_∞(γ₀) ∈ A_obs` (Kottwitz 1992, §14). -/
@[expose] def kottwitzObs {σ : G_Lr ≃* G_Lr} {r : ℕ} {A_obs : Type*} [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) (t : PreKottwitzTriple emb σ r) : A_obs :=
  obsAwayFromP emb obs t + obsAtP emb obs t + obsAtInfty emb obs t

/-- Definitional unfolding of `kottwitzObs`. -/
theorem kottwitzObs_def {σ : G_Lr ≃* G_Lr} {r : ℕ} {A_obs : Type*}
    [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) (t : PreKottwitzTriple emb σ r) :
    kottwitzObs emb obs t =
      obsAwayFromP emb obs t + obsAtP emb obs t + obsAtInfty emb obs t := rfl

end PreKottwitzTripleDefs

/-- A **Kottwitz triple** `(γ₀, γ, δ)` (Kottwitz 1992, §14): a `PreKottwitzTriple` whose global
Kottwitz obstruction `κ_G(γ₀, γ, δ) = 0` vanishes in `A_obs`. -/
@[ext] structure KottwitzTriple
    {G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty : Type*}
    [Group G_Q] [Group G_afp] [Group G_Lr] [Group G_geom]
    [Group G_afp_bar] [Group G_p_bar] [Group G_infty]
    (emb : LocalGlobalEmbedding G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty)
    (σ : G_Lr ≃* G_Lr) (r : ℕ) {A_obs : Type*} [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs)
    extends PreKottwitzTriple emb σ r where
  /-- Vanishing of the global Kottwitz obstruction `κ_G(γ₀, γ, δ) = 0`. -/
  obs_eq_zero : kottwitzObs emb obs toPreKottwitzTriple = 0

section KottwitzTripleDescent

variable {G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty : Type*}
variable [Group G_Q] [Group G_afp] [Group G_Lr] [Group G_geom]
variable [Group G_afp_bar] [Group G_p_bar] [Group G_infty]
variable (emb : LocalGlobalEmbedding G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty)

/-- **Equivalence of Kottwitz triples**: `γ₀ ~_st γ₀'`, `γ` conjugate to `γ'` in `G_afp`, and
`δ ~_σ δ'` in `G_Lr`. -/
@[expose] def KottwitzTripleEquiv
    {emb : LocalGlobalEmbedding G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty}
    {σ : G_Lr ≃* G_Lr} {r : ℕ} {A_obs : Type*} [AddCommGroup A_obs]
    {obs : ObstructionHom G_geom G_afp G_Lr σ A_obs}
    (t t' : KottwitzTriple emb σ r obs) : Prop :=
  PreKottwitzTripleEquiv t.toPreKottwitzTriple t'.toPreKottwitzTriple

/-- `KottwitzTripleEquiv` is an equivalence relation. -/
theorem equivalence_kottwitzTripleEquiv (σ : G_Lr ≃* G_Lr) (r : ℕ)
    {A_obs : Type*} [AddCommGroup A_obs] (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) :
    Equivalence (KottwitzTripleEquiv (emb := emb) (σ := σ) (r := r) (obs := obs)) where
  refl t := (equivalence_preKottwitzTripleEquiv emb σ r).refl t.toPreKottwitzTriple
  symm h := (equivalence_preKottwitzTripleEquiv emb σ r).symm h
  trans h₁ h₂ := (equivalence_preKottwitzTripleEquiv emb σ r).trans h₁ h₂

/-- Setoid of equivalence classes of Kottwitz triples. -/
@[expose, instance_reducible] def kottwitzTripleSetoid (σ : G_Lr ≃* G_Lr) (r : ℕ)
    {A_obs : Type*} [AddCommGroup A_obs] (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) :
    Setoid (KottwitzTriple emb σ r obs) :=
  ⟨KottwitzTripleEquiv, equivalence_kottwitzTripleEquiv emb σ r obs⟩

/-- **Equivalence invariance of the Kottwitz obstruction**: `kottwitzObs` depends only on the
equivalence class of `(γ₀, γ, δ)`. -/
theorem kottwitzObs_congr {σ : G_Lr ≃* G_Lr} {r : ℕ} {A_obs : Type*} [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs)
    {t t' : PreKottwitzTriple emb σ r} (heq : PreKottwitzTripleEquiv t t') :
    kottwitzObs emb obs t = kottwitzObs emb obs t' := by
  have hmk :
      TauCeti.KottwitzSet.mk (G := G_Lr) (σ := σ.toMonoidHom) t.delta =
        TauCeti.KottwitzSet.mk (G := G_Lr) (σ := σ.toMonoidHom) t'.delta :=
    TauCeti.KottwitzSet.mk_eq_mk_iff.mpr heq.2.2
  rw [kottwitzObs_def, kottwitzObs_def]
  unfold obsAwayFromP obsAtP obsAtInfty
  rw [map_eq_of_isConj obs.charAfp heq.2.1, map_eq_of_isConj obs.refAfp heq.1,
    hmk, map_eq_of_isConj obs.refAtP heq.1, map_eq_of_isConj obs.charInfty heq.1]

/-- Quotient descent of `kottwitzObs` to equivalence classes of pre-Kottwitz triples. -/
@[expose] def quotientKottwitzObs (σ : G_Lr ≃* G_Lr) (r : ℕ) {A_obs : Type*} [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) :
    Quotient (preKottwitzTripleSetoid emb σ r) → A_obs :=
  Quotient.lift (kottwitzObs emb obs) fun _ _ heq ↦ kottwitzObs_congr emb obs heq

/-- Evaluation of `quotientKottwitzObs` on a quotient class. -/
@[simp, grind =] theorem quotientKottwitzObs_mk (σ : G_Lr ≃* G_Lr) (r : ℕ) {A_obs : Type*}
    [AddCommGroup A_obs]
    (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) (t : PreKottwitzTriple emb σ r) :
    quotientKottwitzObs emb σ r obs (Quotient.mk (preKottwitzTripleSetoid emb σ r) t) =
      kottwitzObs emb obs t := rfl

/-- Canonical bijection between equivalence classes of `KottwitzTriple`s and the zero fiber of
`quotientKottwitzObs` inside `Quotient (preKottwitzTripleSetoid emb σ r)`. -/
@[expose] noncomputable def kottwitzTripleQuotientEquivZeroFiber (σ : G_Lr ≃* G_Lr) (r : ℕ)
    {A_obs : Type*} [AddCommGroup A_obs] (obs : ObstructionHom G_geom G_afp G_Lr σ A_obs) :
    Quotient (kottwitzTripleSetoid emb σ r obs) ≃
      {q : Quotient (preKottwitzTripleSetoid emb σ r) // quotientKottwitzObs emb σ r obs q = 0} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun t : KottwitzTriple emb σ r obs ↦
        ⟨Quotient.mk (preKottwitzTripleSetoid emb σ r) t.toPreKottwitzTriple, t.obs_eq_zero⟩)
      fun _ _ heq ↦ Subtype.ext (Quotient.sound heq))
    ⟨fun x₁ x₂ h ↦ by
      induction x₁ using Quotient.inductionOn with | h _ =>
      induction x₂ using Quotient.inductionOn with | h _ =>
      exact Quotient.sound (Quotient.exact (s := preKottwitzTripleSetoid emb σ r)
        (congrArg Subtype.val h)),
     fun ⟨q, hq⟩ ↦ by
      induction q using Quotient.inductionOn with | h t =>
      exact ⟨Quotient.mk (kottwitzTripleSetoid emb σ r obs) ⟨t, hq⟩, rfl⟩⟩

end KottwitzTripleDescent

section UnitaryDivisionAlgebraVanishing

/-- **Kottwitz's subgroup** `𝔎(I₀ / ℚ) = ker(locRes : Π₀ →+ L) ≤ Π₀` inside an additive
component group `Π₀` (modeling `π₀(Z(Î₀)^Γ)`). -/
@[expose] def KottwitzSubgroup (Pi0 : Type*) [AddCommGroup Pi0] {L : Type*} [AddCommGroup L]
    (locRes : Pi0 →+ L) : AddSubgroup Pi0 :=
  locRes.ker

/-- **Pontryagin character obstruction group** `Hom(𝔎(I₀ / ℚ), R)` into an additive coefficient
group `R` (e.g., `ℚ ⧸ ℤ` or `ZMod m`). -/
abbrev DualObstructionGroup (Pi0 : Type*) [AddCommGroup Pi0] {L : Type*} [AddCommGroup L]
    (locRes : Pi0 →+ L) (R : Type*) [AddCommGroup R] : Type _ :=
  KottwitzSubgroup Pi0 locRes →+ R

/-- **Connected dual center vanishing** (Harris and Taylor 2001, Lemma V.1.2): when `Π₀` is a
subsingleton, `DualObstructionGroup` is a subsingleton. -/
theorem subsingleton_dualObstructionGroup_of_connected
    (Pi0 : Type*) [AddCommGroup Pi0] [Subsingleton Pi0]
    {L : Type*} [AddCommGroup L] (locRes : Pi0 →+ L) (R : Type*) [AddCommGroup R] :
    Subsingleton (DualObstructionGroup Pi0 locRes R) := by
  refine ⟨fun _ _ ↦ ?_⟩
  ext x
  have hx : x = 0 := Subtype.ext (Subsingleton.elim x.1 0)
  rw [hx, map_zero, map_zero]

/-- **Injective local restriction vanishing**: if `locRes` is injective, then
`DualObstructionGroup` is a subsingleton. -/
theorem subsingleton_dualObstructionGroup_of_injective (Pi0 : Type*) [AddCommGroup Pi0]
    {L : Type*} [AddCommGroup L] (locRes : Pi0 →+ L) (hinj : Function.Injective locRes)
    (R : Type*) [AddCommGroup R] :
    Subsingleton (DualObstructionGroup Pi0 locRes R) := by
  refine ⟨fun _ _ ↦ ?_⟩
  ext x
  have hx : x = 0 := Subtype.ext (hinj (x.2.trans (map_zero locRes).symm))
  rw [hx, map_zero, map_zero]

/-- For simple division-algebra unitary PEL groups with connected `Z(Î₀)^Γ` (`Subsingleton Pi0`),
every `PreKottwitzTriple` automatically satisfies `kottwitzObs = 0`. -/
theorem kottwitzObs_eq_zero_of_connected
    {G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty : Type*}
    [Group G_Q] [Group G_afp] [Group G_Lr] [Group G_geom]
    [Group G_afp_bar] [Group G_p_bar] [Group G_infty]
    (emb : LocalGlobalEmbedding G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty)
    {σ : G_Lr ≃* G_Lr} {r : ℕ}
    {Pi0 L R : Type*} [AddCommGroup Pi0] [Subsingleton Pi0] [AddCommGroup L] [AddCommGroup R]
    {locRes : Pi0 →+ L}
    (obs : ObstructionHom G_geom G_afp G_Lr σ (DualObstructionGroup Pi0 locRes R))
    (t : PreKottwitzTriple emb σ r) :
    kottwitzObs emb obs t = 0 :=
  (subsingleton_dualObstructionGroup_of_connected Pi0 locRes R).elim _ _

/-- Canonical bijection between equivalence classes of `KottwitzTriple`s and equivalence classes
of `PreKottwitzTriple`s when `Z(Î₀)^Γ` is connected (`Subsingleton Pi0`). -/
@[expose] def preEquivKottwitzTripleQuotientOfConnected
    {G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty : Type*}
    [Group G_Q] [Group G_afp] [Group G_Lr] [Group G_geom]
    [Group G_afp_bar] [Group G_p_bar] [Group G_infty]
    (emb : LocalGlobalEmbedding G_Q G_afp G_Lr G_geom G_afp_bar G_p_bar G_infty)
    (σ : G_Lr ≃* G_Lr) (r : ℕ)
    {Pi0 L R : Type*} [AddCommGroup Pi0] [Subsingleton Pi0] [AddCommGroup L] [AddCommGroup R]
    {locRes : Pi0 →+ L}
    (obs : ObstructionHom G_geom G_afp G_Lr σ (DualObstructionGroup Pi0 locRes R)) :
    Quotient (kottwitzTripleSetoid emb σ r obs) ≃
      Quotient (preKottwitzTripleSetoid emb σ r) where
  toFun :=
    Quotient.lift
      (fun t ↦ Quotient.mk (preKottwitzTripleSetoid emb σ r) t.toPreKottwitzTriple)
      fun _ _ heq ↦ Quotient.sound heq
  invFun :=
    Quotient.lift
      (fun t ↦ Quotient.mk (kottwitzTripleSetoid emb σ r obs)
        ⟨t, kottwitzObs_eq_zero_of_connected emb obs t⟩)
      fun _ _ heq ↦ Quotient.sound heq
  left_inv q := by
    induction q using Quotient.inductionOn with | h _ =>
    apply congrArg (Quotient.mk (kottwitzTripleSetoid emb σ r obs))
    ext
    · rfl
    · rfl
    · rfl
  right_inv q := by
    induction q using Quotient.inductionOn with | h _ => rfl

end UnitaryDivisionAlgebraVanishing

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.KottwitzTripleCore

/-! ### 5. Compatibility Exports Into Sub-Namespaces -/

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace OrbitalEulerFactor
export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.KottwitzTripleCore (
  centralizerSubgroup centralizerSubgroup_def mem_centralizerSubgroup_iff
  inv_mul_conj_of_mem_centralizer OrbitalCoset TwistedCoset
  orbitalIntegrand orbitalIntegrand_mk
  sigmaConj_mul_right_of_mem_sigmaCentralizer twistedIntegrand twistedIntegrand_mk
  sigmaCentralizer_id_eq_centralizer orbitalToTwistedIdEquiv orbitalToTwistedIdEquiv_mk
  orbitalIntegral orbitalIntegral_def fullOrbitalIntegral fullOrbitalIntegral_def
  twistedOrbitalIntegral twistedOrbitalIntegral_def
  fullTwistedOrbitalIntegral fullTwistedOrbitalIntegral_def
  orbitalIntegral_zero orbitalIntegral_add twistedOrbitalIntegral_zero twistedOrbitalIntegral_add
  map_orbitalIntegral map_twistedOrbitalIntegral fullTwistedOrbitalIntegral_id
  IsBiInvariant indicatorFn indicatorFn_apply isBiInvariant_indicatorFn
  centralizerConjEquiv coe_centralizerConjEquiv
  orbitalCosetConjEquiv orbitalCosetConjEquiv_mk
  twistedCosetSigmaConjEquiv twistedCosetSigmaConjEquiv_mk
  orbitalIntegral_conj fullOrbitalIntegral_conj
  twistedOrbitalIntegral_sigmaConj fullTwistedOrbitalIntegral_sigmaConj
  frobSwap01Aut frobSwap01Aut_def witnessTwistedFn
  unquotientedTwistedSum unquotientedTwistedSum_def unquotientedTwistedSum_eq_card_mul
)
namespace OrbitalCoset
export KottwitzTripleCore.OrbitalCoset (
  mk mk_def mk_surjective mk_eq_mk_iff mk_centralizer_mul
)
end OrbitalCoset
end OrbitalEulerFactor

namespace KottwitzTriple
export KottwitzTripleCore (
  twistedNorm twistedNorm_zero twistedNorm_succ twistedNorm_one twistedNorm_two
  twistedNorm_one_right twistedNorm_add twistedNorm_sigmaConj isConj_twistedNorm_of_sigmaConj
  LocalGlobalEmbedding ObstructionHom StablyConj stablyConj_iff equivalence_stablyConj
  StablyConjAwayFromP stablyConjAwayFromP_iff StablyConjNormAtP stablyConjNormAtP_iff
  EllipticAtInfty ellipticAtInfty_iff PreKottwitzTriple PreKottwitzTripleEquiv
  equivalence_preKottwitzTripleEquiv preKottwitzTripleSetoid obsAwayFromP obsAtP obsAtInfty
  kottwitzObs kottwitzObs_def KottwitzTripleEquiv equivalence_kottwitzTripleEquiv
  kottwitzTripleSetoid kottwitzObs_congr quotientKottwitzObs quotientKottwitzObs_mk
  kottwitzTripleQuotientEquivZeroFiber KottwitzSubgroup DualObstructionGroup
  subsingleton_dualObstructionGroup_of_connected subsingleton_dualObstructionGroup_of_injective
  kottwitzObs_eq_zero_of_connected preEquivKottwitzTripleQuotientOfConnected
)
end KottwitzTriple

namespace TwistedOrbitalIntegral
export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.KottwitzTripleCore (
  sum_univ_conj_eq_card_mul_fullOrbitalIntegral
  kottwitzVolumeFactor kottwitzVolumeFactor_def
  localSystemTrace localSystemTrace_apply permMatrixHom permGLRep coe_permGLRep
  localSystemTrace_conj isogenyFixedPointSum kottwitzTripleContribution
  isogenyFixedPointSum_eq_kottwitzTripleContribution
  kottwitzTripleContribution_invariant sum_isogenyClasses_fixedPointSum
  witnessSelbergFn
)
end TwistedOrbitalIntegral

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
