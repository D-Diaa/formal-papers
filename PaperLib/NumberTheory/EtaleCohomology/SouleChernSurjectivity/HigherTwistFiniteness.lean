/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Filtration
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.NumberTheory.Cyclotomic.Surjectivity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Algebra.NatCast

/-!
# Higher Cyclotomic Tate Twists, Bockstein Dévissage, and Soulé's Finiteness Criterion

This module develops discrete cyclotomic Tate twists $\mu_m^{\otimes i}$, $\ell$-adic Tate twists
$\mathbb{Z}_\ell(i)$, cohomological Bockstein dévissage from prime level $\ell$ to prime-power
levels $\ell^n$, and Soulé's projective-limit and $\mathbb{Z}_\ell$-module finiteness criteria for
$H^2(G, \mathbb{Z}_\ell(i))$ ($i \ge 2$), following C. Soulé, *Invent. Math.* **55** (1979),
251--295, §II.1--II.3 and Theorem 5.

## Main definitions and results

* `cyclotomicCharMod`, `MuTwistPower`: continuous mod-$m$ cyclotomic character, choice-free
  discrete twists, tensor multiplicativity, and cohomology trivialization over $\ker(\chi_m)$.
* `natCard_le_mul_of_exact_addMonoidHom`, `finite_continuousCohomology_bocksteinTower`,
  `muTwistPowerBocksteinShortExact`: quantitative Bockstein cohomology dévissage from $\ell$ to
  $\ell^n$.
* `InverseLimitTower`, `soule_finite_padicModule_of_bockstein_exact`, `PadicTwistPower`:
  uniform-bound projective-limit finiteness, Soulé's Bockstein criterion, number-field invariant
  vanishing, concrete mod-$3$ witnesses, and the weight $i = 1$ infinite-tower counterexample.
-/

public section

noncomputable section

open CategoryTheory

namespace PaperLib.EtaleCohomology.SouleChernSurjectivity

universe u

/-! ### Choice-Free Iterated Tensor-Power Infrastructure -/

section IteratedTensorInfrastructure

/-- Carrier-and-module bundle for choice-free iterated tensor powers in universe `u`. -/
structure HigherTwistModPkg (R : Type) [CommRing R] : Type (u + 1) where
  /-- Carrier type in universe `u`. -/
  carrier : Type u
  /-- Additive group instance on `carrier`. -/
  instAdd : AddCommGroup carrier
  /-- `R`-module instance on `carrier`. -/
  instMod : Module R carrier

/-- Recursive construction of $M_1^{\otimes i}$ over $R$ with base `ULift.{u} R` at $i = 0$. -/
@[expose]
def higherTwistModPkg (R : Type) [CommRing R] (M₁ : Type u) [AddCommGroup M₁] [Module R M₁] :
    ℕ → HigherTwistModPkg R
  | 0 => ⟨ULift.{u} R, inferInstance, inferInstance⟩
  | i + 1 =>
    let P := higherTwistModPkg R M₁ i
    let _ := P.instAdd
    let _ := P.instMod
    ⟨TensorProduct R P.carrier M₁, inferInstance, inferInstance⟩

/-- Choice-free $i$-th tensor power over $R$ of an $R$-module $M_1 : \mathrm{Type}\ u$. -/
abbrev HigherTwistIterTensor (R : Type) [CommRing R] (M₁ : Type u) [AddCommGroup M₁]
    [Module R M₁] (i : ℕ) : Type u := (higherTwistModPkg R M₁ i).carrier

/-- Additive commutative group structure on `HigherTwistIterTensor R M₁ i`. -/
scoped instance instAddCommGroupHigherTwistIterTensor (R : Type) [CommRing R] (M₁ : Type u)
    [AddCommGroup M₁] [Module R M₁] (i : ℕ) : AddCommGroup (HigherTwistIterTensor R M₁ i) :=
  (higherTwistModPkg R M₁ i).instAdd

/-- `R`-module structure on `HigherTwistIterTensor R M₁ i`. -/
scoped instance instModuleHigherTwistIterTensor (R : Type) [CommRing R] (M₁ : Type u)
    [AddCommGroup M₁] [Module R M₁] (i : ℕ) : Module R (HigherTwistIterTensor R M₁ i) :=
  (higherTwistModPkg R M₁ i).instMod

/-- Canonical unfolding linear isomorphism for `HigherTwistIterTensor R M₁ (i + 1)`. -/
@[expose] def higherTwistIterSuccEquiv (R : Type) [CommRing R] (M₁ : Type u) [AddCommGroup M₁]
    [Module R M₁] (i : ℕ) :
    HigherTwistIterTensor R M₁ (i + 1) ≃ₗ[R] TensorProduct R (HigherTwistIterTensor R M₁ i) M₁ :=
  LinearEquiv.refl R _

private lemma higherTwist_linearMap_eq_of_tmul {R : Type} [CommRing R] {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f₁ f₂ : TensorProduct R A B →ₗ[R] C}
    (h : ∀ (a : A) (b : B), f₁ (a ⊗ₜ[R] b) = f₂ (a ⊗ₜ[R] b)) (z : TensorProduct R A B) :
    f₁ z = f₂ z :=
  TensorProduct.inductionOn z h fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]

/-- Underlying endomorphism family of the iterated tensor-power representation. -/
@[expose] def higherTwistIterRepAux {R : Type} [CommRing R] {G : Type u} [Group G] {M₁ : Type u}
    [AddCommGroup M₁] [Module R M₁] (ρ₁ : G →* (M₁ →ₗ[R] M₁)) :
    ∀ i : ℕ, G → (HigherTwistIterTensor R M₁ i →ₗ[R] HigherTwistIterTensor R M₁ i)
  | 0, _ => LinearMap.id
  | i + 1, g => ((higherTwistIterSuccEquiv R M₁ i).symm.toLinearMap.comp
      (TensorProduct.map (higherTwistIterRepAux ρ₁ i g) (ρ₁ g))).comp
      (higherTwistIterSuccEquiv R M₁ i).toLinearMap

/-- Identity preservation for `higherTwistIterRepAux`. -/
lemma higherTwist_iterRepAux_one {R : Type} [CommRing R] {G : Type u} [Group G] {M₁ : Type u}
    [AddCommGroup M₁] [Module R M₁] (ρ₁ : G →* (M₁ →ₗ[R] M₁)) :
    ∀ i : ℕ, higherTwistIterRepAux ρ₁ i 1 = 1
  | 0 => rfl
  | i + 1 => LinearMap.ext fun z ↦ by
    let e := higherTwistIterSuccEquiv R M₁ i
    rw [← e.symm_apply_apply z]
    exact higherTwist_linearMap_eq_of_tmul
      (f₁ := (higherTwistIterRepAux ρ₁ (i + 1) 1).comp e.symm.toLinearMap)
      (f₂ := e.symm.toLinearMap) (fun a x ↦ by
        change e.symm ((higherTwistIterRepAux ρ₁ i 1 a) ⊗ₜ[R] (ρ₁ 1 x)) = e.symm (a ⊗ₜ[R] x)
        rw [higherTwist_iterRepAux_one ρ₁ i, map_one]
        rfl) (e z)

/-- Multiplicativity for `higherTwistIterRepAux`. -/
lemma higherTwist_iterRepAux_mul {R : Type} [CommRing R] {G : Type u} [Group G] {M₁ : Type u}
    [AddCommGroup M₁] [Module R M₁] (ρ₁ : G →* (M₁ →ₗ[R] M₁)) (g h : G) :
    ∀ i : ℕ, higherTwistIterRepAux ρ₁ i (g * h) =
      higherTwistIterRepAux ρ₁ i g * higherTwistIterRepAux ρ₁ i h
  | 0 => rfl
  | i + 1 => LinearMap.ext fun z ↦ by
    let e := higherTwistIterSuccEquiv R M₁ i
    rw [← e.symm_apply_apply z]
    exact higherTwist_linearMap_eq_of_tmul
      (f₁ := (higherTwistIterRepAux ρ₁ (i + 1) (g * h)).comp e.symm.toLinearMap)
      (f₂ := (higherTwistIterRepAux ρ₁ (i + 1) g *
        higherTwistIterRepAux ρ₁ (i + 1) h).comp e.symm.toLinearMap) (fun a x ↦ by
        change e.symm ((higherTwistIterRepAux ρ₁ i (g * h) a) ⊗ₜ[R] (ρ₁ (g * h) x)) =
          e.symm ((higherTwistIterRepAux ρ₁ i g (higherTwistIterRepAux ρ₁ i h a)) ⊗ₜ[R]
            (ρ₁ g (ρ₁ h x)))
        rw [higherTwist_iterRepAux_mul ρ₁ g h i, map_mul]
        rfl) (e z)

/-- Iterated tensor-power representation $G \to^* \mathrm{End}_R(M_1^{\otimes i})$. -/
@[expose] def higherTwistIterRep {R : Type} [CommRing R] {G : Type u} [Group G] {M₁ : Type u}
    [AddCommGroup M₁] [Module R M₁] (ρ₁ : G →* (M₁ →ₗ[R] M₁)) (i : ℕ) :
    G →* (HigherTwistIterTensor R M₁ i →ₗ[R] HigherTwistIterTensor R M₁ i) where
  toFun g := higherTwistIterRepAux ρ₁ i g
  map_one' := higherTwist_iterRepAux_one ρ₁ i
  map_mul' g h := higherTwist_iterRepAux_mul ρ₁ g h i

/-- Canonical `DistribMulAction` attached to a linear representation $G \to^* \mathrm{End}_R(V)$. -/
@[expose, instance_reducible]
def higherTwistDistribMulActionOfRep {R : Type} [CommRing R] {G : Type u} [Group G]
    {V : Type u} [AddCommGroup V] [Module R V] (ρ : G →* (V →ₗ[R] V)) : DistribMulAction G V where
  smul g v := ρ g v
  one_smul v := DFunLike.congr_fun (map_one ρ) v
  mul_smul g h v := DFunLike.congr_fun (map_mul ρ g h) v
  smul_zero g := map_zero (ρ g)
  smul_add g x y := map_add (ρ g) x y

private lemma higherTwist_iterRep_scalar_pow {R : Type} [CommRing R] {G : Type u} [Group G]
    {M₁ : Type u} [AddCommGroup M₁] [Module R M₁] (ρ₁ : G →* (M₁ →ₗ[R] M₁)) (χ : G → R)
    (hχ : ∀ (g : G) (x : M₁), ρ₁ g x = χ g • x) (i : ℕ) (g : G)
    (z : HigherTwistIterTensor R M₁ i) : higherTwistIterRep ρ₁ i g z = (χ g ^ i) • z := by
  induction i with
  | zero =>
    change z = (χ g ^ 0) • z
    rw [pow_zero, one_smul]
  | succ i ih =>
    let e := higherTwistIterSuccEquiv R M₁ i
    rw [← e.symm_apply_apply z]
    exact higherTwist_linearMap_eq_of_tmul
      (f₁ := (higherTwistIterRep ρ₁ (i + 1) g).comp e.symm.toLinearMap)
      (f₂ := (LinearMap.lsmul R (HigherTwistIterTensor R M₁ (i + 1)) (χ g ^ (i + 1))).comp
        e.symm.toLinearMap) (fun a x ↦ by
        change e.symm ((higherTwistIterRep ρ₁ i g a) ⊗ₜ[R] (ρ₁ g x)) =
          e.symm ((χ g ^ (i + 1)) • (a ⊗ₜ[R] x))
        rw [ih a, hχ g x, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
          pow_succ']) (e z)

end IteratedTensorInfrastructure

/-! ### Section 1: Mod-`m` Cyclotomic Character and Discrete Cyclotomic Twists -/

section CyclotomicCharMod

/-- Auxiliary cardinality equality `Nat.card (rootsOfUnity m (SeparableClosure F)) = m`. -/
lemma higherTwist_natCard_rootsOfUnity (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Nat.card (rootsOfUnity m (SeparableClosure F)) = m :=
  (Nat.card_congr Additive.ofMul).trans (TauCeti.natCard_kummerCoeff hm)

/-- Underlying ring-automorphism monoid homomorphism on `TauCeti.AbsoluteGaloisGroup F`. -/
@[expose] def higherTwistToRingEquivHom (F : Type u) [Field F] :
    TauCeti.AbsoluteGaloisGroup F →* (SeparableClosure F ≃+* SeparableClosure F) :=
  MonoidHom.mk' (fun g ↦ g.toRingEquiv) fun _ _ ↦ rfl

/-- Auxiliary `NeZero (ℓ ^ n)` constructor. -/
lemma higherTwist_neZero_pow (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ℓ ^ n) :=
  ⟨pow_ne_zero n (NeZero.ne ℓ)⟩

/-- The mod-$m$ cyclotomic character $\chi_m : G_F \to (\mathbb{Z}/m\mathbb{Z})^\times$. -/
@[expose] def cyclotomicCharMod (F : Type u) [Field F] (m : ℕ) [NeZero m] (hm : IsUnit (m : F)) :
    TauCeti.AbsoluteGaloisGroup F →* (ZMod m)ˣ :=
  (modularCyclotomicCharacter (SeparableClosure F)
    (higherTwist_natCard_rootsOfUnity F m hm)).comp (higherTwistToRingEquivHom F)

/-- Defining evaluation of `cyclotomicCharMod` through `modularCyclotomicCharacter`. -/
theorem cyclotomicCharMod_apply (F : Type u) [Field F] (m : ℕ) [NeZero m] (hm : IsUnit (m : F))
    (g : TauCeti.AbsoluteGaloisGroup F) : cyclotomicCharMod F m hm g =
      modularCyclotomicCharacter (SeparableClosure F)
        (higherTwist_natCard_rootsOfUnity F m hm) g.toRingEquiv := rfl

/-- Every $g \in G_F$ acts on `TauCeti.KummerCoeff F m` via `cyclotomicCharMod F m hm g`. -/
theorem cyclotomicCharMod_smul_kummerCoeff (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) (g : TauCeti.AbsoluteGaloisGroup F) (x : TauCeti.KummerCoeff F m) :
    g • x = ((cyclotomicCharMod F m hm g : (ZMod m)ˣ) : ZMod m) • x := by
  let c : ZMod m := (cyclotomicCharMod F m hm g : (ZMod m)ˣ)
  have hc : ((c.val : ZMod m) • x) = c • x := by rw [ZMod.natCast_zmod_val]
  rw [← hc, Nat.cast_smul_eq_nsmul]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  have hspec := modularCyclotomicCharacter.spec (SeparableClosure F)
    (higherTwist_natCard_rootsOfUnity F m hm) g.toRingEquiv x.toMul.2
  simp only [Additive.toMul_smul, TauCeti.rootsOfUnity.coe_smul, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_ofClass, toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  exact hspec

/-- Uniqueness of the mod-$m$ cyclotomic scalar on `TauCeti.KummerCoeff F m`. -/
theorem eq_cyclotomicCharMod_of_forall_smul (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) (g : TauCeti.AbsoluteGaloisGroup F) (c : ZMod m)
    (hc : ∀ x : TauCeti.KummerCoeff F m, g • x = c • x) :
    c = (cyclotomicCharMod F m hm g : ZMod m) := by
  refine modularCyclotomicCharacter.unique (SeparableClosure F)
    (higherTwist_natCard_rootsOfUnity F m hm) g.toRingEquiv fun t ht ↦ ?_
  have h1 := hc (Additive.ofMul ⟨t, ht⟩)
  have h2 : c • Additive.ofMul (⟨t, ht⟩ : rootsOfUnity m (SeparableClosure F)) =
      c.val • Additive.ofMul ⟨t, ht⟩ := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  rw [h2] at h1
  have h3 := congrArg
    (fun v : TauCeti.KummerCoeff F m ↦ ((v.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)) h1
  simp only [Additive.toMul_smul, TauCeti.rootsOfUnity.coe_smul, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_ofClass, toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
    toMul_ofMul] at h3
  exact h3

/-- Compatibility of `cyclotomicCharMod` under reduction modulo any divisor $d \mid m$. -/
theorem castHom_cyclotomicCharMod (F : Type u) [Field F] {d m : ℕ} [NeZero d] [NeZero m]
    (hd : d ∣ m) (hd_unit : IsUnit (d : F)) (hm : IsUnit (m : F))
    (g : TauCeti.AbsoluteGaloisGroup F) :
    ZMod.castHom hd (ZMod d) (cyclotomicCharMod F m hm g : ZMod m) =
      (cyclotomicCharMod F d hd_unit g : ZMod d) := by
  refine eq_cyclotomicCharMod_of_forall_smul F d hd_unit g _ fun x ↦ ?_
  let y : TauCeti.KummerCoeff F m :=
    Additive.ofMul ⟨x.toMul.1, rootsOfUnity_le_of_dvd hd x.toMul.2⟩
  have hy := cyclotomicCharMod_smul_kummerCoeff F m hm g y
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((cyclotomicCharMod F m hm g : (ZMod m)ˣ) : ZMod m)
  rw [← hk, map_intCast, Int.cast_smul_eq_zsmul]
  rw [← hk, Int.cast_smul_eq_zsmul] at hy
  apply Additive.toMul.injective
  apply Subtype.ext
  have hy_val := congrArg (fun v : TauCeti.KummerCoeff F m ↦ (v.toMul : (SeparableClosure F)ˣ)) hy
  simp only [Additive.toMul_smul, TauCeti.rootsOfUnity.coe_smul, toMul_zsmul, Subgroup.coe_zpow,
    y, toMul_ofMul] at hy_val
  exact hy_val

/-- An element $g \in G_F$ lies in $\ker(\chi_m)$ iff it fixes every $m$-th root of unity. -/
theorem mem_ker_cyclotomicCharMod_iff (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) (g : TauCeti.AbsoluteGaloisGroup F) :
    g ∈ (cyclotomicCharMod F m hm).ker ↔ ∀ x : TauCeti.KummerCoeff F m, g • x = x := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hg x ↦ ?_, fun hg ↦ Units.ext ?_⟩
  · rw [cyclotomicCharMod_smul_kummerCoeff F m hm g x, hg, Units.val_one, one_smul]
  · exact (eq_cyclotomicCharMod_of_forall_smul F m hm g 1 fun x ↦ by
      rw [one_smul]
      exact hg x).symm

/-- The kernel $G_{F(\mu_m)} = \ker(\chi_m)$ is an open normal subgroup of $G_F$. -/
theorem isOpen_ker_cyclotomicCharMod (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) :
    IsOpen ((cyclotomicCharMod F m hm).ker : Set (TauCeti.AbsoluteGaloisGroup F)) := by
  have _ : Finite (TauCeti.KummerCoeff F m) :=
    Nat.finite_of_card_ne_zero ((TauCeti.natCard_kummerCoeff hm).trans_ne (NeZero.ne m))
  have hset : ((cyclotomicCharMod F m hm).ker : Set (TauCeti.AbsoluteGaloisGroup F)) =
      ⋂ x : TauCeti.KummerCoeff F m,
        (MulAction.stabilizer (TauCeti.AbsoluteGaloisGroup F) x : Set _) := by
    ext g
    simp only [SetLike.mem_coe, mem_ker_cyclotomicCharMod_iff, Set.mem_iInter,
      MulAction.mem_stabilizer_iff]
  rw [hset]
  exact isOpen_iInter_of_finite fun x ↦ (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) x

/-- Equipping `(ZMod m)ˣ` with the discrete topology, `cyclotomicCharMod F m hm` is continuous. -/
theorem continuous_cyclotomicCharMod (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) [TopologicalSpace (ZMod m)ˣ] [DiscreteTopology (ZMod m)ˣ] :
    Continuous (cyclotomicCharMod F m hm) := by
  refine continuous_of_continuousAt_one (cyclotomicCharMod F m hm)
    (continuousAt_def.mpr fun U hU ↦ ?_)
  rw [map_one] at hU
  refine Filter.mem_of_superset
    ((isOpen_ker_cyclotomicCharMod F m hm).mem_nhds (cyclotomicCharMod F m hm).ker.one_mem)
    fun g hg ↦ ?_
  rw [Set.mem_preimage, MonoidHom.mem_ker.mp hg]
  exact mem_of_mem_nhds hU

/-- At prime level $\ell$, the image of `cyclotomicCharMod F ℓ hℓ` has order dividing $\ell - 1$. -/
theorem card_range_cyclotomicCharMod_dvd_pred_prime (F : Type u) [Field F] (ℓ : ℕ)
    [hprime : Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) :
    Nat.card (cyclotomicCharMod F ℓ hℓ).range ∣ ℓ - 1 := by
  have hdvd : Nat.card (cyclotomicCharMod F ℓ hℓ).range ∣ Nat.card (ZMod ℓ)ˣ :=
    Subgroup.card_subgroup_dvd_card (cyclotomicCharMod F ℓ hℓ).range
  have hcard : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hprime.out]
  rwa [hcard] at hdvd

/-- At prime level $\ell$, $|\mathrm{im}(\chi_\ell)|$ is coprime to $\ell$. -/
theorem coprime_card_range_cyclotomicCharMod_prime (F : Type u) [Field F] (ℓ : ℕ)
    [hprime : Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) :
    Nat.Coprime (Nat.card (cyclotomicCharMod F ℓ hℓ).range) ℓ := by
  have hdvd := card_range_cyclotomicCharMod_dvd_pred_prime F ℓ hℓ
  have hlt : Nat.card (cyclotomicCharMod F ℓ hℓ).range < ℓ :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hprime.out.one_lt) hdvd)
      (Nat.sub_lt hprime.out.pos Nat.one_pos)
  exact (hprime.out.coprime_iff_not_dvd.mpr fun hℓ_dvd ↦
    not_lt_of_ge (Nat.le_of_dvd Nat.card_pos hℓ_dvd) hlt).symm

/-- Over $\mathbb{Q}$, `cyclotomicCharMod ℚ m hm` is surjective onto `(ZMod m)ˣ`. -/
theorem surjective_cyclotomicCharMod_rat (m : ℕ) [NeZero m] (hm : IsUnit (m : ℚ)) :
    Function.Surjective (cyclotomicCharMod ℚ m hm) :=
  TauCeti.modularCyclotomicCharacter_surjective_of_irreducible
    (higherTwist_natCard_rootsOfUnity ℚ m hm)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))

end CyclotomicCharMod

section MuTwistPower

variable (F : Type u) [Field F]

/-- `ZMod m`-linear representation of $G_F$ on `TauCeti.KummerCoeff F m`. -/
@[expose] def higherTwistKummerRep (m : ℕ) :
    TauCeti.AbsoluteGaloisGroup F →*
      (TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m) where
  toFun g :=
    (DistribMulAction.toAddEquiv (TauCeti.KummerCoeff F m) g).toAddMonoidHom.toZModLinearMap m
  map_one' := LinearMap.ext fun x ↦ one_smul _ x
  map_mul' g h := LinearMap.ext fun x ↦ mul_smul g h x

/-- The choice-free $i$-th discrete cyclotomic Tate twist $\mu_m^{\otimes i}$ over $F$. -/
@[expose]
def MuTwistPower (m i : ℕ) : Type u := HigherTwistIterTensor (ZMod m) (TauCeti.KummerCoeff F m) i

/-- Additive commutative group structure on `MuTwistPower F m i`. -/
scoped instance instAddCommGroupMuTwistPower (m i : ℕ) : AddCommGroup (MuTwistPower F m i) :=
  (higherTwistModPkg (ZMod m) (TauCeti.KummerCoeff F m) i).instAdd

/-- `ZMod m`-module structure on `MuTwistPower F m i`. -/
scoped instance instModuleZModMuTwistPower (m i : ℕ) : Module (ZMod m) (MuTwistPower F m i) :=
  (higherTwistModPkg (ZMod m) (TauCeti.KummerCoeff F m) i).instMod

/-- `ZMod m`-linear representation of $G_F$ on `MuTwistPower F m i`. -/
@[expose] def muTwistPowerLinearRep (m i : ℕ) :
    TauCeti.AbsoluteGaloisGroup F →* (MuTwistPower F m i →ₗ[ZMod m] MuTwistPower F m i) :=
  higherTwistIterRep (higherTwistKummerRep F m) i

/-- Distributive Galois action on `MuTwistPower F m i`. -/
scoped instance instDistribMulActionMuTwistPower (m i : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup F) (MuTwistPower F m i) :=
  higherTwistDistribMulActionOfRep (muTwistPowerLinearRep F m i)

scoped instance instSMulCommClassMuTwistPower (m i : ℕ) :
    SMulCommClass (TauCeti.AbsoluteGaloisGroup F) (ZMod m) (MuTwistPower F m i) :=
  ⟨fun g c z ↦ map_smul (muTwistPowerLinearRep F m i g) c z⟩

/-- Discrete topology on `MuTwistPower F m i`. -/
scoped instance instTopologicalSpaceMuTwistPower (m i : ℕ) :
    TopologicalSpace (MuTwistPower F m i) := ⊥

scoped instance instDiscreteTopologyMuTwistPower (m i : ℕ) :
    DiscreteTopology (MuTwistPower F m i) := ⟨rfl⟩

/-- Canonical `ZMod m`-linear isomorphism `MuTwistPower F m 0 ≃ₗ[ZMod m] ULift.{u} (ZMod m)`. -/
@[expose]
def muTwistPowerZeroLinearEquiv (m : ℕ) : MuTwistPower F m 0 ≃ₗ[ZMod m] ULift.{u} (ZMod m) :=
  LinearEquiv.refl (ZMod m) (ULift.{u} (ZMod m))

/-- Canonical additive isomorphism `MuTwistPower F m 0 ≃+ ZMod m` at weight $i = 0$. -/
@[expose] def muTwistPowerZeroAddEquiv (m : ℕ) : MuTwistPower F m 0 ≃+ ZMod m :=
  (muTwistPowerZeroLinearEquiv F m).toAddEquiv.trans
    (ULift.moduleEquiv : ULift.{u} (ZMod m) ≃ₗ[ZMod m] ZMod m).toAddEquiv

/-- In weight $i = 0$, the Galois action on `MuTwistPower F m 0` is trivial. -/
@[simp]
theorem muTwistPower_zero_smul (m : ℕ) (g : TauCeti.AbsoluteGaloisGroup F)
    (z : MuTwistPower F m 0) : g • z = z := rfl

/-- Canonical `ZMod m`-linear unfolding equivalence for `MuTwistPower F m (i + 1)`. -/
@[expose] def muTwistPowerSuccEquiv (m i : ℕ) : MuTwistPower F m (i + 1) ≃ₗ[ZMod m]
    TensorProduct (ZMod m) (MuTwistPower F m i) (TauCeti.KummerCoeff F m) :=
  LinearEquiv.refl (ZMod m) _

/-- Diagonal Galois action on pure tensors inside `MuTwistPower F m (i + 1)`. -/
@[simp]
theorem muTwistPowerSuccEquiv_symm_tmul_smul (m i : ℕ) (g : TauCeti.AbsoluteGaloisGroup F)
    (z : MuTwistPower F m i) (x : TauCeti.KummerCoeff F m) :
    g • (muTwistPowerSuccEquiv F m i).symm (z ⊗ₜ[ZMod m] x) =
      (muTwistPowerSuccEquiv F m i).symm ((g • z) ⊗ₜ[ZMod m] (g • x)) := rfl

/-- Canonical choice-free `ZMod m`-linear isomorphism `MuTwistPower F m 1 ≃ₗ[ZMod m] μ_m`. -/
@[expose]
def muTwistPowerOneEquiv (m : ℕ) : MuTwistPower F m 1 ≃ₗ[ZMod m] TauCeti.KummerCoeff F m :=
  ((muTwistPowerSuccEquiv F m 0).trans
    (TensorProduct.congr ((muTwistPowerZeroLinearEquiv F m).trans
        (ULift.moduleEquiv : ULift.{u} (ZMod m) ≃ₗ[ZMod m] ZMod m))
      (LinearEquiv.refl (ZMod m) (TauCeti.KummerCoeff F m)))).trans
    (TensorProduct.lid (ZMod m) (TauCeti.KummerCoeff F m))

/-- Choice-free $G_F$-equivariance of `muTwistPowerOneEquiv`. -/
@[simp]
theorem muTwistPowerOneEquiv_smul (m : ℕ) (g : TauCeti.AbsoluteGaloisGroup F)
    (z : MuTwistPower F m 1) :
    muTwistPowerOneEquiv F m (g • z) = g • muTwistPowerOneEquiv F m z := by
  let e := muTwistPowerSuccEquiv F m 0
  rw [← e.symm_apply_apply z]
  exact higherTwist_linearMap_eq_of_tmul
    (f₁ := ((muTwistPowerOneEquiv F m).toLinearMap.comp (muTwistPowerLinearRep F m 1 g)).comp
      e.symm.toLinearMap)
    (f₂ := ((higherTwistKummerRep F m g).comp (muTwistPowerOneEquiv F m).toLinearMap).comp
      e.symm.toLinearMap) (fun a x ↦ by
      change muTwistPowerOneEquiv F m (g • e.symm (a ⊗ₜ[ZMod m] x)) =
        higherTwistKummerRep F m g (muTwistPowerOneEquiv F m (e.symm (a ⊗ₜ[ZMod m] x)))
      rw [muTwistPowerSuccEquiv_symm_tmul_smul, muTwistPower_zero_smul]
      exact (map_smul (higherTwistKummerRep F m g) (ULift.down a) x).symm) (e z)

/-- Continuity of the $G_F$-action on `MuTwistPower F m i`. -/
theorem higherTwist_continuousSMul_muTwistPower (m i : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) (MuTwistPower F m i) := by
  induction i with
  | zero =>
    refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
    suffices h : (MulAction.stabilizer (TauCeti.AbsoluteGaloisGroup F) x :
        Set (TauCeti.AbsoluteGaloisGroup F)) = Set.univ by
      rw [h]
      exact isOpen_univ
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, muTwistPower_zero_smul, Set.mem_univ]
  | succ i ih =>
    refine continuousSMul_iff_stabilizer_isOpen.mpr fun w ↦ ?_
    let w' : TensorProduct (ZMod m) (MuTwistPower F m i) (TauCeti.KummerCoeff F m) :=
      muTwistPowerSuccEquiv F m i w
    change IsOpen (MulAction.stabilizer (TauCeti.AbsoluteGaloisGroup F)
      ((muTwistPowerSuccEquiv F m i).symm w') : Set (TauCeti.AbsoluteGaloisGroup F))
    refine TensorProduct.inductionOn w' (fun z x ↦ ?_) (fun w₁ w₂ ih₁ ih₂ ↦ ?_)
    · have hz := (continuousSMul_iff_stabilizer_isOpen.mp ih) z
      have hx := (continuousSMul_iff_stabilizer_isOpen.mp
        (inferInstance : ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) _)) x
      refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ z ⊓ MulAction.stabilizer _ x)
        (fun g hg ↦ ?_) (hz.inter hx)
      rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hg
      rw [MulAction.mem_stabilizer_iff, muTwistPowerSuccEquiv_symm_tmul_smul, hg.1, hg.2]
    · refine Subgroup.isOpen_mono (H₁ :=
          MulAction.stabilizer _ ((muTwistPowerSuccEquiv F m i).symm w₁) ⊓
          MulAction.stabilizer _ ((muTwistPowerSuccEquiv F m i).symm w₂))
        (fun g hg ↦ ?_) (ih₁.inter ih₂)
      rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hg
      rw [MulAction.mem_stabilizer_iff, map_add, smul_add, hg.1, hg.2]

scoped instance instContinuousSMulMuTwistPower (m i : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) (MuTwistPower F m i) :=
  higherTwist_continuousSMul_muTwistPower F m i

/-- **Choice-free $G_F$-action law**: $g \in G_F$ acts on `MuTwistPower F m i` by $\chi_m(g)^i$. -/
theorem muTwistPower_smul_eq_cyclotomicCharMod_pow (m : ℕ) [NeZero m] (hm : IsUnit (m : F))
    (i : ℕ) (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTwistPower F m i) :
    g • z = (((cyclotomicCharMod F m hm g : (ZMod m)ˣ) : ZMod m) ^ i) • z :=
  higherTwist_iterRep_scalar_pow (higherTwistKummerRep F m)
    (fun h ↦ ((cyclotomicCharMod F m hm h : (ZMod m)ˣ) : ZMod m))
    (cyclotomicCharMod_smul_kummerCoeff F m hm) i g z

/-- Every element of `MuTwistPower F m i` is $m$-torsion (`m • z = 0`). -/
@[simp]
theorem nsmul_muTwistPower_eq_zero (m i : ℕ) (z : MuTwistPower F m i) : m • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m) m z, ZMod.natCast_self, zero_smul]

/-- Noncanonical `ZMod m`-linear equivalence `MuTwistPower F m i ≃ₗ[ZMod m] ZMod m`. -/
@[expose] def muTwistPowerLinearEquivZMod {m : ℕ} (hm : IsUnit (m : F)) :
    ∀ i : ℕ, MuTwistPower F m i ≃ₗ[ZMod m] ZMod m
  | 0 => (muTwistPowerZeroLinearEquiv F m).trans ULift.moduleEquiv
  | i + 1 =>
    let eK := (TauCeti.kummerCoeffAddEquivZMod hm).toLinearEquiv
      (ZMod.map_smul (TauCeti.kummerCoeffAddEquivZMod hm))
    ((muTwistPowerSuccEquiv F m i).trans (TensorProduct.congr (muTwistPowerLinearEquivZMod hm i)
      eK)).trans (TensorProduct.lid (ZMod m) (ZMod m))

/-- When $m$ is invertible in $F$, `MuTwistPower F m i` has cardinality $m$. -/
theorem natCard_muTwistPower {m : ℕ} (hm : IsUnit (m : F)) (i : ℕ) :
    Nat.card (MuTwistPower F m i) = m := by
  have _ : NeZero (m : F) := ⟨hm.ne_zero⟩
  have _ : NeZero m := NeZero.of_neZero_natCast F
  exact (Nat.card_congr (muTwistPowerLinearEquivZMod F hm i).toEquiv).trans (Nat.card_zmod m)

/-- When $m$ is invertible in $F$, `MuTwistPower F m i` is finite. -/
theorem finite_muTwistPower {m : ℕ} (hm : IsUnit (m : F)) (i : ℕ) :
    Finite (MuTwistPower F m i) := by
  have _ : NeZero (m : F) := ⟨hm.ne_zero⟩
  have _ : NeZero m := NeZero.of_neZero_natCast F
  exact Nat.finite_of_card_ne_zero ((natCard_muTwistPower F hm i).trans_ne (NeZero.ne m))

/-- At modulus $m = 1$, `MuTwistPower F 1 i` is a subsingleton for every $i$. -/
theorem subsingleton_muTwistPower_one (i : ℕ) : Subsingleton (MuTwistPower F 1 i) :=
  (muTwistPowerLinearEquivZMod F (by simpa only [Nat.cast_one] using isUnit_one) i).injective
    |>.subsingleton

/-- Canonical `ZMod m`-linear tensor-multiplicativity isomorphism. -/
@[expose] def muTwistPowerLinearEquivTensor (m i : ℕ) : ∀ j : ℕ, MuTwistPower F m (i + j) ≃ₗ[ZMod m]
    TensorProduct (ZMod m) (MuTwistPower F m i) (MuTwistPower F m j)
  | 0 => (TensorProduct.rid (ZMod m) (MuTwistPower F m i)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl (ZMod m) (MuTwistPower F m i))
        ((muTwistPowerZeroLinearEquiv F m).trans
          (ULift.moduleEquiv : ULift.{u} (ZMod m) ≃ₗ[ZMod m] ZMod m)).symm)
  | j + 1 => (((muTwistPowerSuccEquiv F m (i + j)).trans
      (TensorProduct.congr (muTwistPowerLinearEquivTensor m i j)
        (LinearEquiv.refl (ZMod m) (TauCeti.KummerCoeff F m)))).trans
      (TensorProduct.assoc (ZMod m) (MuTwistPower F m i) (MuTwistPower F m j)
        (TauCeti.KummerCoeff F m))).trans
      (TensorProduct.congr (LinearEquiv.refl (ZMod m) (MuTwistPower F m i))
        (muTwistPowerSuccEquiv F m j).symm)

/-- Underlying additive equivalence of `muTwistPowerLinearEquivTensor`. -/
@[expose] def muTwistPowerAddEquivTensor (m i j : ℕ) : MuTwistPower F m (i + j) ≃+
    TensorProduct (ZMod m) (MuTwistPower F m i) (MuTwistPower F m j) :=
  (muTwistPowerLinearEquivTensor F m i j).toAddEquiv

/-- $G_F$-equivariance of `muTwistPowerLinearEquivTensor` under the diagonal tensor action. -/
theorem muTwistPowerLinearEquivTensor_smul (m i j : ℕ) (g : TauCeti.AbsoluteGaloisGroup F)
    (w : MuTwistPower F m (i + j)) :
    muTwistPowerLinearEquivTensor F m i j (g • w) =
      TensorProduct.map (muTwistPowerLinearRep F m i g) (muTwistPowerLinearRep F m j g)
        (muTwistPowerLinearEquivTensor F m i j w) := by
  induction j with
  | zero =>
    let e₀ := ((muTwistPowerZeroLinearEquiv F m).trans
      (ULift.moduleEquiv : ULift.{u} (ZMod m) ≃ₗ[ZMod m] ZMod m)).symm
    let w₀ : MuTwistPower F m i := w
    change (g • w₀) ⊗ₜ[ZMod m] (e₀ 1) = TensorProduct.map (muTwistPowerLinearRep F m i g)
      (muTwistPowerLinearRep F m 0 g) (w₀ ⊗ₜ[ZMod m] (e₀ 1))
    rw [TensorProduct.map_tmul]
    rfl
  | succ j ih =>
    let eS := muTwistPowerSuccEquiv F m (i + j)
    rw [← eS.symm_apply_apply w]
    exact higherTwist_linearMap_eq_of_tmul
      (f₁ := ((muTwistPowerLinearEquivTensor F m i (j + 1)).toLinearMap.comp
        (muTwistPowerLinearRep F m (i + (j + 1)) g)).comp eS.symm.toLinearMap)
      (f₂ := ((TensorProduct.map (muTwistPowerLinearRep F m i g)
        (muTwistPowerLinearRep F m (j + 1) g)).comp
        (muTwistPowerLinearEquivTensor F m i (j + 1)).toLinearMap).comp eS.symm.toLinearMap)
      (fun u x ↦ by
        change TensorProduct.congr (LinearEquiv.refl (ZMod m) _) (muTwistPowerSuccEquiv F m j).symm
            (TensorProduct.assoc (ZMod m) (MuTwistPower F m i) (MuTwistPower F m j)
              (TauCeti.KummerCoeff F m)
              ((muTwistPowerLinearEquivTensor F m i j (g • u)) ⊗ₜ[ZMod m] (g • x))) =
          TensorProduct.map (muTwistPowerLinearRep F m i g) (muTwistPowerLinearRep F m (j + 1) g)
            (TensorProduct.congr (LinearEquiv.refl (ZMod m) _) (muTwistPowerSuccEquiv F m j).symm
              (TensorProduct.assoc (ZMod m) (MuTwistPower F m i) (MuTwistPower F m j)
                (TauCeti.KummerCoeff F m)
                ((muTwistPowerLinearEquivTensor F m i j u) ⊗ₜ[ZMod m] x)))
        rw [ih u]
        generalize muTwistPowerLinearEquivTensor F m i j u = v
        refine TensorProduct.inductionOn v (fun a b ↦ ?_) (fun v₁ v₂ hv₁ hv₂ ↦ ?_)
        · simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
            LinearEquiv.refl_apply]
          rfl
        · rw [map_add, TensorProduct.add_tmul, map_add, map_add, hv₁, hv₂,
            TensorProduct.add_tmul, map_add, map_add, map_add]) (eS w)

/-- **Cyclotomic trivialization**: every $u \in U = \ker(\chi_m)$ acts trivially on every twist. -/
theorem smul_muTwistPower_eq_self_of_mem_ker (m : ℕ) [NeZero m] (hm : IsUnit (m : F)) (i : ℕ)
    {u : TauCeti.AbsoluteGaloisGroup F} (hu : u ∈ (cyclotomicCharMod F m hm).ker)
    (z : MuTwistPower F m i) : u • z = z := by
  rw [muTwistPower_smul_eq_cyclotomicCharMod_pow F m hm i u z, MonoidHom.mem_ker.mp hu,
    Units.val_one, one_pow, one_smul]

/-- Restricted to $U = \ker(\chi_m)$, `MuTwistPower F m i` is isomorphic to `KummerCoeff F m`. -/
@[expose] def muTwistPowerRestrEquivKummer (m : ℕ) (hm : IsUnit (m : F)) (i : ℕ) :
    MuTwistPower F m i ≃+ TauCeti.KummerCoeff F m :=
  (muTwistPowerLinearEquivZMod F hm i).toAddEquiv.trans (TauCeti.kummerCoeffAddEquivZMod hm).symm

/-- $U$-equivariance of `muTwistPowerRestrEquivKummer` over $U = \ker(\chi_m)$. -/
@[simp]
theorem muTwistPowerRestrEquivKummer_smul (m : ℕ) [NeZero m] (hm : IsUnit (m : F)) (i : ℕ)
    (u : (cyclotomicCharMod F m hm).ker) (z : MuTwistPower F m i) :
    muTwistPowerRestrEquivKummer F m hm i (u • z) =
      u • muTwistPowerRestrEquivKummer F m hm i z := by
  have hz := smul_muTwistPower_eq_self_of_mem_ker F m hm i u.2 z
  have hk := (mem_ker_cyclotomicCharMod_iff F m hm u.1).mp u.2
    (muTwistPowerRestrEquivKummer F m hm i z)
  change muTwistPowerRestrEquivKummer F m hm i ((u : TauCeti.AbsoluteGaloisGroup F) • z) =
    (u : TauCeti.AbsoluteGaloisGroup F) • muTwistPowerRestrEquivKummer F m hm i z
  rw [hz, hk]

/-- **Cyclotomic trivialization in continuous cohomology**:
$H^q(U, \mu_m^{\otimes i}) \simeq+ H^q(U, \mu_m)$ over $U = \ker(\chi_m)$ for all $q, i \ge 0$. -/
@[expose]
def muTwistPowerCohomologyRestrEquivKummer (m : ℕ) [NeZero m] (hm : IsUnit (m : F)) (q i : ℕ) :
    continuousCohomology q
        (TauCeti.ofDiscreteModule ℤ (cyclotomicCharMod F m hm).ker (MuTwistPower F m i)) ≃+
      continuousCohomology q
        (TauCeti.ofDiscreteModule ℤ (cyclotomicCharMod F m hm).ker (TauCeti.KummerCoeff F m)) :=
  ((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (R := ℤ)
    (cyclotomicCharMod F m hm).ker q).mapIso
    (TauCeti.ofDiscreteModuleIso (muTwistPowerRestrEquivKummer F m hm i).toIntLinearEquiv
      (muTwistPowerRestrEquivKummer_smul F m hm i))).toContinuousLinearEquiv.toAddEquiv

/-- Cardinality invariance of continuous cohomology over $U = \ker(\chi_m)$ across all twists. -/
theorem natCard_continuousCohomology_muTwistPower_ker_eq (m : ℕ) [NeZero m] (hm : IsUnit (m : F))
    (q i : ℕ) : Nat.card (continuousCohomology q
      (TauCeti.ofDiscreteModule ℤ (cyclotomicCharMod F m hm).ker (MuTwistPower F m i))) =
    Nat.card (continuousCohomology q
      (TauCeti.ofDiscreteModule ℤ (cyclotomicCharMod F m hm).ker (TauCeti.KummerCoeff F m))) :=
  Nat.card_congr (muTwistPowerCohomologyRestrEquivKummer F m hm q i).toEquiv

end MuTwistPower

/-! ### Section 2: Cohomological Bockstein Dévissage (`ℓ` to `ℓ ^ n`) -/

section BocksteinDevissage

/-- Exactness $X \xrightarrow{f} Y \xrightarrow{g} Z$ with $X, Z$ finite implies $Y$ finite. -/
theorem finite_of_exact_addMonoidHom {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] {f : X →+ Y} {g : Y →+ Z} (hfg : Function.Exact f g)
    [Finite X] [Finite Z] : Finite Y := hfg.finite

/-- Quantitative exact-sequence cardinality bound: $|Y| \le |X| \cdot |Z|$. -/
theorem natCard_le_mul_of_exact_addMonoidHom {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] {f : X →+ Y} {g : Y →+ Z} (hfg : Function.Exact f g) [Finite X] [Finite Z] :
    Nat.card Y ≤ Nat.card X * Nat.card Z := Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos)
  (AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range f g fun y hy ↦ (hfg y).mp hy)

section GeneralGroup

open TauCeti.ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- **Short-exact sequence finiteness in continuous cohomology** in any degree $q$. -/
theorem finite_continuousCohomology_of_discreteShortExact {A B C : Type u} [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [AddCommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : TauCeti.ContCohomology.DiscreteShortExact G A B C) (q : ℕ)
    [Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G A))]
    [Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G C))] :
    Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G B)) :=
  (S.longExact_exact₂ q).finite

/-- **Quantitative short-exact sequence bound**: $|H^q(G, B)| \le |H^q(G, A)| \cdot |H^q(G, C)|$. -/
theorem natCard_continuousCohomology_le_mul_of_discreteShortExact {A B C : Type u} [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [AddCommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : TauCeti.ContCohomology.DiscreteShortExact G A B C) (q : ℕ)
    [Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G A))]
    [Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G C))] :
    Nat.card (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G B)) ≤
      Nat.card (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G A)) *
        Nat.card (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G C)) :=
  natCard_le_mul_of_exact_addMonoidHom
    (f := (coeffMap
      (TauCeti.ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) q).hom.toAddMonoidHom)
    (g := (coeffMap
      (TauCeti.ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) q).hom.toAddMonoidHom)
    (S.longExact_exact₂ q)

/-- **Abstract Bockstein tower dévissage (finiteness)** across prime-power levels. -/
theorem finite_continuousCohomology_bocksteinTower (M : ℕ → Type u) [∀ n, AddCommGroup (M n)]
    [∀ n, TopologicalSpace (M n)] [∀ n, DiscreteTopology (M n)] [∀ n, DistribMulAction G (M n)]
    [∀ n, ContinuousSMul G (M n)] [Subsingleton (M 0)]
    (S : ∀ n, 1 ≤ n → TauCeti.ContCohomology.DiscreteShortExact G (M 1) (M (n + 1)) (M n))
    (q : ℕ) [h1 : Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G (M 1)))] :
    ∀ n : ℕ, Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G (M n)))
  | 0 =>
    let _ := subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
      (R := ℤ) (G := G) (M 0) q
    Finite.of_subsingleton
  | 1 => h1
  | n + 2 =>
    let _ := finite_continuousCohomology_bocksteinTower M S q (n + 1)
    finite_continuousCohomology_of_discreteShortExact (S (n + 1) (Nat.succ_pos n)) q

/-- **Abstract Bockstein tower dévissage (bound)**: $|H^q(G, M_n)| \le |H^q(G, M_1)|^n$. -/
theorem natCard_continuousCohomology_bocksteinTower_le (M : ℕ → Type u) [∀ n, AddCommGroup (M n)]
    [∀ n, TopologicalSpace (M n)] [∀ n, DiscreteTopology (M n)] [∀ n, DistribMulAction G (M n)]
    [∀ n, ContinuousSMul G (M n)] [Subsingleton (M 0)]
    (S : ∀ n, 1 ≤ n → TauCeti.ContCohomology.DiscreteShortExact G (M 1) (M (n + 1)) (M n))
    (q : ℕ) [Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G (M 1)))] :
    ∀ n : ℕ, Nat.card (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G (M n))) ≤
      (Nat.card (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G (M 1)))) ^ n
  | 0 => by
    let _ := subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
      (R := ℤ) (G := G) (M 0) q
    rw [pow_zero, Nat.card_unique]
  | 1 => by rw [pow_one]
  | n + 2 => by
    let _ := finite_continuousCohomology_bocksteinTower M S q (n + 1)
    have hstep :=
      natCard_continuousCohomology_le_mul_of_discreteShortExact (S (n + 1) (Nat.succ_pos n)) q
    have ih := natCard_continuousCohomology_bocksteinTower_le M S q (n + 1)
    exact hstep.trans ((Nat.mul_le_mul_left _ ih).trans_eq (pow_succ' _ (n + 1)).symm)

end GeneralGroup

/-- **Galois-equivariant Bockstein short exact sequence for higher cyclotomic twists**:
$0 \to \mu_\ell^{\otimes i} \to \mu_{\ell^{n+1}}^{\otimes i} \to \mu_{\ell^n}^{\otimes i} \to 0$. -/
@[expose] def muTwistPowerBocksteinShortExact (F : Type u) [Field F] (ℓ : ℕ) [NeZero ℓ]
    (hℓ : IsUnit (ℓ : F)) (i n : ℕ) :
    TauCeti.ContCohomology.DiscreteShortExact (TauCeti.AbsoluteGaloisGroup F)
      (MuTwistPower F ℓ i) (MuTwistPower F (ℓ ^ (n + 1)) i) (MuTwistPower F (ℓ ^ n) i) :=
  let hℓn : IsUnit ((ℓ ^ n : ℕ) : F) := by simpa only [Nat.cast_pow] using hℓ.pow n
  let hℓn1 : IsUnit ((ℓ ^ (n + 1) : ℕ) : F) := by simpa only [Nat.cast_pow] using hℓ.pow (n + 1)
  let _ : NeZero (ℓ ^ n) := higherTwist_neZero_pow ℓ n
  let _ : NeZero (ℓ ^ (n + 1)) := higherTwist_neZero_pow ℓ (n + 1)
  let eA := muTwistPowerLinearEquivZMod F hℓ i
  let eB := muTwistPowerLinearEquivZMod F hℓn1 i
  let eC := muTwistPowerLinearEquivZMod F hℓn i
  let hm : ℓ * ℓ ^ n = ℓ ^ (n + 1) := (pow_succ' ℓ n).symm
  { incl := (eB.symm.toAddEquiv.toAddMonoidHom.comp (ZMod.mulCastHom (ℓ ^ n) hm)).comp
      eA.toAddEquiv.toAddMonoidHom
    proj := (eC.symm.toAddEquiv.toAddMonoidHom.comp
      (ZMod.castHom (Dvd.intro_left ℓ hm) (ZMod (ℓ ^ n))).toAddMonoidHom).comp
      eB.toAddEquiv.toAddMonoidHom
    incl_equivariant := fun g a ↦ by
      apply eB.injective
      change eB (eB.symm (ZMod.mulCastHom (ℓ ^ n) hm (eA (g • a)))) =
        eB (g • eB.symm (ZMod.mulCastHom (ℓ ^ n) hm (eA a)))
      rw [eB.apply_symm_apply, muTwistPower_smul_eq_cyclotomicCharMod_pow F ℓ hℓ i g a,
        muTwistPower_smul_eq_cyclotomicCharMod_pow F (ℓ ^ (n + 1)) hℓn1 i g _,
        eA.map_smul, eB.map_smul, eB.apply_symm_apply]
      have hpow : ZMod.castHom (Dvd.intro (ℓ ^ n) hm) (ZMod ℓ)
          (((cyclotomicCharMod F (ℓ ^ (n + 1)) hℓn1 g : (ZMod (ℓ ^ (n + 1)))ˣ) :
            ZMod (ℓ ^ (n + 1))) ^ i) =
          ((cyclotomicCharMod F ℓ hℓ g : (ZMod ℓ)ˣ) : ZMod ℓ) ^ i := by
        rw [map_pow, castHom_cyclotomicCharMod F (Dvd.intro (ℓ ^ n) hm) hℓ hℓn1 g]
      rw [smul_eq_mul, smul_eq_mul, ← hpow, ZMod.mulCastHom_castHom_mul]
    proj_equivariant := fun g b ↦ by
      apply eC.injective
      change eC (eC.symm (ZMod.castHom (Dvd.intro_left ℓ hm) (ZMod (ℓ ^ n)) (eB (g • b)))) =
        eC (g • eC.symm (ZMod.castHom (Dvd.intro_left ℓ hm) (ZMod (ℓ ^ n)) (eB b)))
      rw [eC.apply_symm_apply,
        muTwistPower_smul_eq_cyclotomicCharMod_pow F (ℓ ^ (n + 1)) hℓn1 i g b,
        muTwistPower_smul_eq_cyclotomicCharMod_pow F (ℓ ^ n) hℓn i g _,
        eB.map_smul, eC.map_smul, eC.apply_symm_apply, smul_eq_mul, smul_eq_mul, map_mul, map_pow,
        castHom_cyclotomicCharMod F (Dvd.intro_left ℓ hm) hℓn hℓn1 g]
    incl_injective := eB.symm.injective.comp
      ((ZMod.mulCastHom_injective (ℓ ^ n) hm (pow_ne_zero n (NeZero.ne ℓ))).comp eA.injective)
    proj_surjective := eC.symm.surjective.comp
      ((ZMod.castHom_surjective (Dvd.intro_left ℓ hm)).comp eB.surjective)
    exact := fun b ↦ by
      change eC.symm (ZMod.castHom (Dvd.intro_left ℓ hm) (ZMod (ℓ ^ n)) (eB b)) = 0 ↔
        ∃ a : MuTwistPower F ℓ i, eB.symm (ZMod.mulCastHom (ℓ ^ n) hm (eA a)) = b
      refine ⟨fun hb ↦ ?_, ?_⟩
      · have hb0 := eC.symm.injective (hb.trans (map_zero eC.symm).symm)
        obtain ⟨x, hx⟩ := (ZMod.exact_mulCastHom_castHom (ℓ ^ n) hm (eB b)).mp hb0
        exact ⟨eA.symm x, by rw [eA.apply_symm_apply, hx, eB.symm_apply_apply]⟩
      · rintro ⟨a, rfl⟩
        rw [eB.apply_symm_apply,
          (ZMod.exact_mulCastHom_castHom (ℓ ^ n) hm _).mpr ⟨eA a, rfl⟩, map_zero] }

open TauCeti.ContinuousCohomology in
private lemma higherTwist_subsingleton_cohom_pow_zero (F : Type u) [Field F] (ℓ : ℕ)
    (H : Subgroup (TauCeti.AbsoluteGaloisGroup F)) (q i : ℕ) :
    Subsingleton (continuousCohomology q
      (TauCeti.ofDiscreteModule ℤ H (MuTwistPower F (ℓ ^ 0) i))) := by
  have _ : Subsingleton (MuTwistPower F (ℓ ^ 0) i) :=
    (pow_zero ℓ).symm ▸ subsingleton_muTwistPower_one F i
  exact subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
    (R := ℤ) (G := H) (MuTwistPower F (ℓ ^ 0) i) q

/-- **Concrete Bockstein dévissage for `MuTwistPower` over any closed subgroup $H \le G_F$**. -/
theorem finite_continuousCohomology_muTwistPower_prime_pow
    (F : Type u) [Field F] (ℓ : ℕ) [NeZero ℓ] (hℓ : IsUnit (ℓ : F))
    (H : Subgroup (TauCeti.AbsoluteGaloisGroup F)) [LocallyCompactSpace H] (q i : ℕ)
    [Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ H (MuTwistPower F ℓ i)))] :
    ∀ n : ℕ,
      Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ H (MuTwistPower F (ℓ ^ n) i)))
  | 0 =>
    let _ := higherTwist_subsingleton_cohom_pow_zero F ℓ H q i
    Finite.of_subsingleton
  | n + 1 =>
    let _ := finite_continuousCohomology_muTwistPower_prime_pow F ℓ hℓ H q i n
    finite_continuousCohomology_of_discreteShortExact
      ((muTwistPowerBocksteinShortExact F ℓ hℓ i n).restrict H) q

/-- **Concrete Bockstein cardinality bound for `MuTwistPower` over $H \le G_F$**:
$|H^q(H, \mu_{\ell^n}^{\otimes i})| \le |H^q(H, \mu_\ell^{\otimes i})|^n$. -/
theorem natCard_continuousCohomology_muTwistPower_prime_pow_le
    (F : Type u) [Field F] (ℓ : ℕ) [NeZero ℓ] (hℓ : IsUnit (ℓ : F))
    (H : Subgroup (TauCeti.AbsoluteGaloisGroup F)) [LocallyCompactSpace H] (q i : ℕ)
    [Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ H (MuTwistPower F ℓ i)))] :
    ∀ n : ℕ, Nat.card (continuousCohomology q
        (TauCeti.ofDiscreteModule ℤ H (MuTwistPower F (ℓ ^ n) i))) ≤
      (Nat.card (continuousCohomology q (TauCeti.ofDiscreteModule ℤ H (MuTwistPower F ℓ i)))) ^ n
  | 0 => by
    let _ := higherTwist_subsingleton_cohom_pow_zero F ℓ H q i
    rw [Nat.card_unique, Nat.pow_zero]
  | n + 1 => by
    let _ := finite_continuousCohomology_muTwistPower_prime_pow F ℓ hℓ H q i n
    have hstep := natCard_continuousCohomology_le_mul_of_discreteShortExact
      ((muTwistPowerBocksteinShortExact F ℓ hℓ i n).restrict H) q
    have ih := natCard_continuousCohomology_muTwistPower_prime_pow_le F ℓ hℓ H q i n
    exact hstep.trans ((Nat.mul_le_mul_left _ ih).trans_eq (pow_succ' _ n).symm)

end BocksteinDevissage

/-! ### Section 3: Soulé's Projective-Limit and `ℤ_ℓ`-Module Finiteness Criteria -/

section SouleProjectiveLimit

/-- Additive subgroup of compatible threads inside $\prod_n A_n$. -/
@[expose] def higherTwistInverseLimitSubgroup (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (π : ∀ n, A (n + 1) →+ A n) : AddSubgroup (∀ n, A n) where
  carrier := { s | ∀ n, π n (s (n + 1)) = s n }
  zero_mem' n := map_zero (π n)
  add_mem' hs ht n := by rw [Pi.add_apply, Pi.add_apply, map_add, hs n, ht n]
  neg_mem' hs n := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hs n]

/-- Projective limit $\varprojlim_n A_n$ of an inverse tower $(A_n, \pi_n)_{n \in \mathbb{N}}$. -/
@[expose] def InverseLimitTower (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (π : ∀ n, A (n + 1) →+ A n) : Type u := { s : ∀ n, A n // ∀ n, π n (s (n + 1)) = s n }

/-- Extensionality for threads in `InverseLimitTower A π`. -/
@[ext]
theorem InverseLimitTower.ext {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
    {π : ∀ n, A (n + 1) →+ A n} {s t : InverseLimitTower A π} (h : ∀ n, s.1 n = t.1 n) : s = t :=
  Subtype.ext (funext h)

/-- Additive commutative group structure on `InverseLimitTower A π`. -/
scoped instance instAddCommGroupInverseLimitTower {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
    {π : ∀ n, A (n + 1) →+ A n} : AddCommGroup (InverseLimitTower A π) :=
  (higherTwistInverseLimitSubgroup A π).toAddCommGroup

namespace InverseLimitTower

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] {π : ∀ n, A (n + 1) →+ A n}

/-- Projection homomorphism from `InverseLimitTower A π` to the $n$-th level $A_n$. -/
@[expose] def evalHom (n : ℕ) : InverseLimitTower A π →+ A n :=
  { toFun := fun s ↦ s.1 n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Evaluation of `InverseLimitTower.evalHom` at level $n$. -/
@[simp]
theorem evalHom_apply (n : ℕ) (s : InverseLimitTower A π) : evalHom n s = s.1 n := rfl

/-- Compatibility of `InverseLimitTower.evalHom` with the transition maps $\pi_n$. -/
theorem pi_evalHom_succ (n : ℕ) (s : InverseLimitTower A π) :
    π n (evalHom (n + 1) s) = evalHom n s := s.2 n

/-- Downward agreement along the tower: agreement at level $N$ forces agreement at all $n \le N$. -/
theorem eq_of_le_of_eval_eq {s t : InverseLimitTower A π} {n N : ℕ} (hnN : n ≤ N)
    (hN : s.1 N = t.1 N) : s.1 n = t.1 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
  induction d with
  | zero => exact hN
  | succ d ih =>
    refine ih (Nat.le_add_right n d) ?_
    rw [← s.2 (n + d), ← t.2 (n + d)]
    exact congrArg (π (n + d)) hN

end InverseLimitTower

private lemma higherTwist_card_fin_le_of_separating_maps
    {X : Type*} {A : ℕ → Type*} [∀ n, Finite (A n)] (ev : ∀ n, X → A n)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ n : ℕ, ev n x ≠ ev n y)
    (hdown : ∀ {x y : X} {n N : ℕ}, n ≤ N → ev N x = ev N y → ev n x = ev n y)
    {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) {k : ℕ} (f : Fin k ↪ X) : k ≤ B := by
  classical
  let sepPair : { p : Fin k × Fin k // p.1 ≠ p.2 } → ℕ := fun p ↦
    Classical.choose (hsep (f.injective.ne p.2))
  let N : ℕ := Finset.univ.sup sepPair
  have hinj : Function.Injective (fun i : Fin k ↦ ev N (f i)) := fun i j hij ↦ by
    by_contra hne
    let pq : { p : Fin k × Fin k // p.1 ≠ p.2 } := ⟨(i, j), hne⟩
    have hle : sepPair pq ≤ N := Finset.le_sup (f := sepPair) (Finset.mem_univ pq)
    exact Classical.choose_spec (hsep (f.injective.ne hne)) (hdown hle hij)
  exact (Nat.card_fin k).symm.le.trans ((Nat.card_le_card_of_injective _ hinj).trans (hB N))

private lemma higherTwist_finite_and_le_of_separating_maps
    {X : Type*} {A : ℕ → Type*} [∀ n, Finite (A n)] (ev : ∀ n, X → A n)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ n : ℕ, ev n x ≠ ev n y)
    (hdown : ∀ {x y : X} {n N : ℕ}, n ≤ N → ev N x = ev N y → ev n x = ev n y)
    {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) : Finite X ∧ Nat.card X ≤ B := by
  have hfin : Finite X := by
    by_contra hinf
    have _ : Infinite X := not_finite_iff_infinite.mp hinf
    let emb : Fin (B + 1) ↪ X := ⟨fun i ↦ Infinite.natEmbedding X i.1,
      fun _ _ h ↦ Fin.ext ((Infinite.natEmbedding X).injective h)⟩
    exact Nat.not_succ_le_self B
      (higherTwist_card_fin_le_of_separating_maps ev hsep hdown hB emb)
  exact ⟨hfin, higherTwist_card_fin_le_of_separating_maps ev hsep hdown hB
    (Finite.equivFin X).symm.toEmbedding⟩

/-- **Uniform-bound projective-limit finiteness** when $|A_n| \le B$ for all $n$. -/
theorem finite_inverseLimitTower_of_natCard_le
    {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)]
    (π : ∀ n, A (n + 1) →+ A n) {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) :
    Finite (InverseLimitTower A π) :=
  (higherTwist_finite_and_le_of_separating_maps (fun n (s : InverseLimitTower A π) ↦ s.1 n)
    (fun hne ↦ not_forall.mp fun hall ↦ hne (InverseLimitTower.ext hall))
    (fun hle hN ↦ InverseLimitTower.eq_of_le_of_eval_eq hle hN) hB).1

/-- **Uniform-bound projective-limit cardinality bound**: $|\varprojlim_n A_n| \le B$. -/
theorem natCard_inverseLimitTower_le
    {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)]
    (π : ∀ n, A (n + 1) →+ A n) {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) :
    Nat.card (InverseLimitTower A π) ≤ B :=
  (higherTwist_finite_and_le_of_separating_maps (fun n (s : InverseLimitTower A π) ↦ s.1 n)
    (fun hne ↦ not_forall.mp fun hall ↦ hne (InverseLimitTower.ext hall))
    (fun hle hN ↦ InverseLimitTower.eq_of_le_of_eval_eq hle hN) hB).2

/-- Projective-limit finiteness from positive bounded `Nat.card`. -/
theorem finite_inverseLimitTower_of_pos_of_le
    {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] (π : ∀ n, A (n + 1) →+ A n) {B : ℕ}
    (hpos : ∀ n, 0 < Nat.card (A n)) (hB : ∀ n, Nat.card (A n) ≤ B) :
    Finite (InverseLimitTower A π) := by
  have _ : ∀ n, Finite (A n) := fun n ↦ Nat.finite_of_card_ne_zero (hpos n).ne'
  exact finite_inverseLimitTower_of_natCard_le π hB

/-- If every level $A_n$ is a subsingleton, then `InverseLimitTower A π` is a subsingleton. -/
theorem subsingleton_inverseLimitTower_of_forall_subsingleton
    {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, Subsingleton (A n)]
    (π : ∀ n, A (n + 1) →+ A n) : Subsingleton (InverseLimitTower A π) :=
  ⟨fun _ _ ↦ InverseLimitTower.ext fun _ ↦ Subsingleton.elim _ _⟩

private lemma higherTwist_padic_bockstein_finite_and_le
    {ℓ : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)] (ρ : ∀ n, M →+ A n)
    (hex : ∀ n, Function.Exact (nsmulAddMonoidHom (ℓ ^ n) : M →+ M) (ρ n))
    {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) : Finite M ∧ Nat.card M ≤ B := by
  let I : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ])}
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ_[ℓ]) ∈ I)
    exact PadicInt.p_nonunit (isUnit_of_dvd_one ⟨u, hu⟩)
  have hiInf : (⨅ n : ℕ, I ^ n • (⊤ : Submodule ℤ_[ℓ] M)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hI_ne_top
  refine higherTwist_finite_and_le_of_separating_maps (fun n x ↦ ρ n x)
    (fun {x y} hxy ↦ ?_) (fun {x y n N} hnN hN ↦ ?_) hB
  · by_contra hall
    have hall' : ∀ n : ℕ, ρ n x = ρ n y := fun n ↦ Classical.not_not.mp (not_exists.mp hall n)
    have hmem : x - y ∈ (⨅ n : ℕ, I ^ n • (⊤ : Submodule ℤ_[ℓ] M)) := by
      rw [Submodule.mem_iInf]
      intro n
      obtain ⟨w, hw⟩ := (hex n (x - y)).mp (by rw [map_sub, hall' n, sub_self])
      have hw' : ((ℓ : ℤ_[ℓ]) ^ n) • w = x - y := by
        rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
        exact hw
      rw [← hw']
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span rfl) n) Submodule.mem_top
    rw [hiInf, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hxy hmem
  · obtain ⟨w, hw⟩ := (hex N (x - y)).mp (by
      rw [map_sub]
      exact sub_eq_zero.mpr hN)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
    have hlow : ρ n (x - y) = 0 := (hex n (x - y)).mpr ⟨(ℓ ^ d) • w, by
      change (ℓ ^ n) • ((ℓ ^ d) • w) = x - y
      rw [← mul_nsmul, ← pow_add, Nat.add_comm]
      exact hw⟩
    exact sub_eq_zero.mp (by rwa [← map_sub])

/-- **Soulé's Bockstein / Universal-Coefficient Finiteness Criterion (`Soulé 1979, Thm 5`)**. -/
theorem soule_finite_padicModule_of_bockstein_exact
    {ℓ : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)] (ρ : ∀ n, M →+ A n)
    (hex : ∀ n, Function.Exact (nsmulAddMonoidHom (ℓ ^ n) : M →+ M) (ρ n))
    {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) : Finite M :=
  (higherTwist_padic_bockstein_finite_and_le ρ hex hB).1

/-- **Soulé's Quantitative `ℤ_ℓ`-Module Order Bound**: $\mathrm{Nat.card}(M) \le B$. -/
theorem soule_natCard_padicModule_le_of_bockstein_exact
    {ℓ : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)] (ρ : ∀ n, M →+ A n)
    (hex : ∀ n, Function.Exact (nsmulAddMonoidHom (ℓ ^ n) : M →+ M) (ρ n))
    {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) : Nat.card M ≤ B :=
  (higherTwist_padic_bockstein_finite_and_le ρ hex hB).2

/-- Vanishing specialization of Soulé's criterion when every $A_n$ is a subsingleton. -/
theorem soule_subsingleton_padicModule_of_bockstein_subsingleton
    {ℓ : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Subsingleton (A n)] (ρ : ∀ n, M →+ A n)
    (hex : ∀ n, Function.Exact (nsmulAddMonoidHom (ℓ ^ n) : M →+ M) (ρ n)) : Subsingleton M := by
  have h := higherTwist_padic_bockstein_finite_and_le ρ hex (B := 1) fun _ ↦ by rw [Nat.card_unique]
  have _ : Finite M := h.1
  exact Finite.card_le_one_iff_subsingleton.mp h.2

end SouleProjectiveLimit

/-! ### Section 3b: `ℓ`-adic Tate Twists, Invariant Vanishing, and Eigenvalue Separation -/

section PadicTwistsAndEigenvalues

private lemma higherTwist_hasEnoughRootsOfUnity_sepClosure (F : Type u) [Field F] (ℓ : ℕ)
    (hℓ : IsUnit (ℓ : F)) (k : ℕ) : HasEnoughRootsOfUnity (SeparableClosure F) (ℓ ^ k) := by
  have hk : IsUnit ((ℓ ^ k : ℕ) : F) := by simpa only [Nat.cast_pow] using hℓ.pow k
  have _ : NeZero ((ℓ ^ k : ℕ) : SeparableClosure F) := ⟨hk.natCast_ne_zero_of_algebra⟩
  infer_instance

section GeneralField

variable (F : Type u) [Field F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The $\ell$-adic cyclotomic character $\chi_\ell : G_F \to \mathbb{Z}_\ell^\times$. -/
@[expose] def padicCyclotomicChar : TauCeti.AbsoluteGaloisGroup F →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (SeparableClosure F) ℓ).comp (higherTwistToRingEquivHom F)

/-- Defining evaluation of `padicCyclotomicChar`. -/
theorem padicCyclotomicChar_apply (g : TauCeti.AbsoluteGaloisGroup F) :
    padicCyclotomicChar F ℓ g = cyclotomicCharacter (SeparableClosure F) ℓ g.toRingEquiv := rfl

/-- Reduction of `padicCyclotomicChar F ℓ g` modulo $\ell^n$ recovers `cyclotomicCharMod`. -/
theorem toZModPow_padicCyclotomicChar (hℓ : IsUnit (ℓ : F)) (n : ℕ)
    (g : TauCeti.AbsoluteGaloisGroup F) :
    let _ : NeZero (ℓ ^ n) := higherTwist_neZero_pow ℓ n
    PadicInt.toZModPow n ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      ((cyclotomicCharMod F (ℓ ^ n) (by simpa only [Nat.cast_pow] using hℓ.pow n) g :
        (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) := by
  let _ : NeZero (ℓ ^ n) := higherTwist_neZero_pow ℓ n
  have _ := higherTwist_hasEnoughRootsOfUnity_sepClosure F ℓ hℓ
  exact cyclotomicCharacter.toZModPow ℓ g.toRingEquiv

/-- The choice-free $i$-th $\ell$-adic Tate twist $\mathbb{Z}_\ell(i)$ over $F$. -/
@[expose] def PadicTwistPower (i : ℕ) : Type u :=
  HigherTwistIterTensor ℤ_[ℓ] (TauCeti.PadicTateTwist ℓ (SeparableClosure F)) i

/-- Additive commutative group structure on `PadicTwistPower F ℓ i`. -/
scoped instance instAddCommGroupPadicTwistPower (i : ℕ) : AddCommGroup (PadicTwistPower F ℓ i) :=
  (higherTwistModPkg ℤ_[ℓ] (TauCeti.PadicTateTwist ℓ (SeparableClosure F)) i).instAdd

/-- `ℤ_[ℓ]`-module structure on `PadicTwistPower F ℓ i`. -/
scoped instance instModulePadicTwistPower (i : ℕ) : Module ℤ_[ℓ] (PadicTwistPower F ℓ i) :=
  (higherTwistModPkg ℤ_[ℓ] (TauCeti.PadicTateTwist ℓ (SeparableClosure F)) i).instMod

/-- Distributive Galois action on `PadicTwistPower F ℓ i`. -/
scoped instance instDistribMulActionPadicTwistPower (i : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup F) (PadicTwistPower F ℓ i) :=
  higherTwistDistribMulActionOfRep
    (higherTwistIterRep (TauCeti.PadicTateTwist.galoisRepresentation (p := ℓ) (F := F)) i)

scoped instance instSMulCommClassPadicTwistPower (i : ℕ) :
    SMulCommClass (TauCeti.AbsoluteGaloisGroup F) ℤ_[ℓ] (PadicTwistPower F ℓ i) :=
  ⟨fun g c z ↦ map_smul
    (higherTwistIterRep (TauCeti.PadicTateTwist.galoisRepresentation (p := ℓ) (F := F)) i g) c z⟩

/-- Scalar Galois action law on `PadicTwistPower F ℓ i`: $g \cdot z = \chi_\ell(g)^i \cdot z$. -/
theorem padicTwistPower_smul_eq_cyclotomicChar_pow (hℓ : IsUnit (ℓ : F)) (i : ℕ)
    (g : TauCeti.AbsoluteGaloisGroup F) (z : PadicTwistPower F ℓ i) :
    g • z = (((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i) • z := by
  have _ := higherTwist_hasEnoughRootsOfUnity_sepClosure F ℓ hℓ
  exact higherTwist_iterRep_scalar_pow
    (TauCeti.PadicTateTwist.galoisRepresentation (p := ℓ) (F := F))
    (fun h ↦ ((padicCyclotomicChar F ℓ h : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
    (fun h x ↦ TauCeti.PadicTateTwist.galoisRepresentation_apply_eq_smul h x) i g z

/-- When $\ell$ is invertible in $F$, `PadicTwistPower F ℓ i` is free of rank $1$. -/
theorem nonempty_padicTwistPowerLinearEquiv (hℓ : IsUnit (ℓ : F)) (i : ℕ) :
    Nonempty (PadicTwistPower F ℓ i ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) := by
  have _ := higherTwist_hasEnoughRootsOfUnity_sepClosure F ℓ hℓ
  obtain ⟨e₁⟩ := TauCeti.PadicTateTwist.nonempty_linearEquiv ℓ (SeparableClosure F)
  induction i with
  | zero => exact ⟨(LinearEquiv.refl ℤ_[ℓ] (ULift.{u} ℤ_[ℓ])).trans ULift.moduleEquiv⟩
  | succ i ih =>
    obtain ⟨ei⟩ := ih
    exact ⟨((LinearEquiv.refl ℤ_[ℓ] _).trans (TensorProduct.congr ei e₁)).trans
      (TensorProduct.lid ℤ_[ℓ] ℤ_[ℓ])⟩

/-- **Soulé's Invariant Vanishing Lemma (general character form)**. -/
theorem padicCyclotomic_invariants_eq_singleton_zero (i : ℕ)
    (hg_exists : ∃ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i ≠ 1) :
    { x : ℤ_[ℓ] | ∀ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i * x = x } = {0} := by
  obtain ⟨g₀, hg₀⟩ := hg_exists
  ext x
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hsub : (((padicCyclotomicChar F ℓ g₀ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i - 1) * x = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact hx g₀
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg₀)
  · rintro rfl _
    exact mul_zero _

/-- Vanishing of $G_F$-invariants on `PadicTwistPower F ℓ i` from $\chi_\ell(g)^i \neq 1$. -/
theorem padicTwistPower_invariants_eq_zero (hℓ : IsUnit (ℓ : F)) (i : ℕ)
    (hg_exists : ∃ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i ≠ 1)
    {z : PadicTwistPower F ℓ i}
    (hz : ∀ g : TauCeti.AbsoluteGaloisGroup F, g • z = z) : z = 0 := by
  obtain ⟨e⟩ := nonempty_padicTwistPowerLinearEquiv F ℓ hℓ i
  apply e.injective
  rw [map_zero]
  have hmem : e z ∈ { x : ℤ_[ℓ] | ∀ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i * x = x } := fun g ↦ by
    rw [← smul_eq_mul, ← map_smul, ← padicTwistPower_smul_eq_cyclotomicChar_pow F ℓ hℓ i g z,
      hz g]
  rwa [padicCyclotomic_invariants_eq_singleton_zero F ℓ i hg_exists, Set.mem_singleton_iff]
    at hmem

end GeneralField

/-- **Cyclotomic non-torsion over any number field**: for any number field $F$, prime $\ell$, and
$i \ge 1$, there exists $g \in G_F$ with $\chi_\ell(g)^i \neq 1$ in $\mathbb{Z}_\ell$. -/
theorem exists_padicCyclotomicChar_pow_ne_one_of_numberField (F : Type*) [Field F] [NumberField F]
    (ℓ : ℕ) [hprime : Fact ℓ.Prime] {i : ℕ} (hi : 1 ≤ i) :
    ∃ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i ≠ 1 := by
  classical
  by_contra hall
  have hall' : ∀ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i = 1 :=
    fun g ↦ Classical.not_not.mp (not_exists.mp hall g)
  have hℓ : IsUnit (ℓ : F) := Ne.isUnit (Nat.cast_ne_zero.mpr hprime.out.ne_zero)
  let d : ℕ := Module.finrank ℚ F
  let n : ℕ := d * i + 2
  have hn_pos : 0 < ℓ ^ n := pow_pos hprime.out.pos n
  let _ : NeZero (ℓ ^ n) := ⟨hn_pos.ne'⟩
  have hℓn : IsUnit ((ℓ ^ n : ℕ) : F) := by simpa only [Nat.cast_pow] using hℓ.pow n
  have _ := higherTwist_hasEnoughRootsOfUnity_sepClosure F ℓ hℓ n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := SeparableClosure F) (n := ℓ ^ n)
  let pPoly : Polynomial ℤ_[ℓ] := Polynomial.X ^ i - Polynomial.C 1
  let Rfin : Finset ℤ_[ℓ] := pPoly.roots.toFinset
  have hR_card : Rfin.card ≤ i := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' pPoly).trans_eq
      (Polynomial.natDegree_X_pow_sub_C (n := i) (a := (1 : ℤ_[ℓ]))))
  have hmem_R : ∀ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ∈ Rfin := fun g ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) 1),
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hall' g, sub_self]
  let K := (cyclotomicCharMod F (ℓ ^ n) hℓn).ker
  let L : IntermediateField F (SeparableClosure F) := IntermediateField.adjoin F {ζ}
  have hker_le : K ≤ L.fixingSubgroup := by
    have hle : L ≤ IntermediateField.fixedField K := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      change ζ ∈ (IntermediateField.fixedField K : Set _)
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro g hg
      let xζ : TauCeti.KummerCoeff F (ℓ ^ n) := Additive.ofMul
        ⟨Units.mk0 ζ (hζ.ne_zero hn_pos.ne'), (mem_rootsOfUnity _ _).mpr (Units.ext hζ.pow_eq_one)⟩
      have hx := congrArg (fun v : TauCeti.KummerCoeff F (ℓ ^ n) ↦
        ((v.toMul : (SeparableClosure F)ˣ) : SeparableClosure F))
        ((mem_ker_cyclotomicCharMod_iff F (ℓ ^ n) hℓn g).mp hg xζ)
      simp only [Additive.toMul_smul, TauCeti.rootsOfUnity.coe_smul, AlgEquiv.smul_units_def,
        Units.coe_map, MonoidHom.coe_ofClass, xζ, toMul_ofMul, Units.val_mk0] at hx
      exact hx
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact fun y hy ↦ (IntermediateField.mem_fixedField_iff K y).mp (hle hy) g hg
  have hrange_le : Nat.card (cyclotomicCharMod F (ℓ ^ n) hℓn).range ≤ i := by
    let Sfin : Finset (ZMod (ℓ ^ n)) := Rfin.image (PadicInt.toZModPow n)
    let ψ : (cyclotomicCharMod F (ℓ ^ n) hℓn).range → Sfin := fun u ↦ ⟨(u.1 : ZMod (ℓ ^ n)), by
      obtain ⟨g, hg⟩ := u.2
      rw [← hg, ← toZModPow_padicCyclotomicChar F ℓ hℓ n g]
      exact Finset.mem_image_of_mem _ (hmem_R g)⟩
    exact (Nat.card_le_card_of_injective ψ fun _ _ h ↦
        Subtype.ext (Units.ext (Subtype.mk.inj h))).trans
      ((Nat.card_eq_fintype_card.trans (Fintype.card_coe Sfin)).le.trans
        (Finset.card_image_le.trans hR_card))
  have hindex_ker : K.index = Nat.card (cyclotomicCharMod F (ℓ ^ n) hℓn).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have hL_finrank : Module.finrank F L ≤ i := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index]
    have hdvd : L.fixingSubgroup.index ∣ K.index :=
      ⟨_, ((mul_comm _ _).trans (Subgroup.relIndex_mul_index hker_le)).symm⟩
    exact (Nat.le_of_dvd (hindex_ker.symm ▸ Nat.card_pos) hdvd).trans
      (hindex_ker.le.trans hrange_le)
  have hQ_L_le : Module.finrank ℚ L ≤ d * i :=
    (Module.finrank_mul_finrank ℚ F L).symm.le.trans (Nat.mul_le_mul_left d hL_finrank)
  let LQ : IntermediateField ℚ (SeparableClosure F) := IntermediateField.adjoin ℚ {ζ}
  have hadj : LQ ≤ L.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self F ζ
  let inclLQ : LQ →ₗ[ℚ] L :=
    { toFun := fun x ↦ ⟨x.1, hadj x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have _ : FiniteDimensional ℚ L := by
    have _ : FiniteDimensional ℚ F := NumberField.to_finiteDimensional
    have _ : FiniteDimensional F L :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
    exact Module.Finite.trans F L
  have hLQ_le_QL : Module.finrank ℚ LQ ≤ Module.finrank ℚ L :=
    LinearMap.finrank_le_finrank_of_injective (f := inclLQ)
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : L ↦ (z : SeparableClosure F)) h)
  have hζ_intQ : IsIntegral ℚ ζ := ⟨Polynomial.X ^ (ℓ ^ n) - 1,
    Polynomial.monic_X_pow_sub_C 1 hn_pos.ne', by simp [hζ.pow_eq_one]⟩
  have hLQ_eq : Module.finrank ℚ LQ = (ℓ ^ n).totient := by
    rw [IntermediateField.adjoin.finrank hζ_intQ,
      (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hn_pos)).symm,
      Polynomial.natDegree_cyclotomic]
  have hgrow : d * i < (ℓ ^ n).totient := by
    rw [Nat.totient_prime_pow hprime.out (by omega : 0 < n)]
    have h1 : 1 ≤ ℓ - 1 := Nat.sub_pos_of_lt hprime.out.one_lt
    have h2 : d * i + 1 < 2 ^ (d * i + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (d * i + 1) ≤ ℓ ^ (n - 1) :=
      (by omega : n - 1 = d * i + 1) ▸ Nat.pow_le_pow_left hprime.out.two_le _
    exact lt_of_lt_of_le (by omega : d * i < 2 ^ (d * i + 1))
      (h3.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (ℓ ^ (n - 1)) h1))
  omega

/-- **Soulé's Invariant Vanishing over Number Fields** ($i \ge 1$). -/
theorem padicCyclotomic_invariants_eq_singleton_zero_of_numberField
    (F : Type*) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] {i : ℕ} (hi : 1 ≤ i) :
    { x : ℤ_[ℓ] | ∀ g : TauCeti.AbsoluteGaloisGroup F,
      ((padicCyclotomicChar F ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ i * x = x } = {0} :=
  padicCyclotomic_invariants_eq_singleton_zero F ℓ i
    (exists_padicCyclotomicChar_pow_ne_one_of_numberField F ℓ hi)

/-- **Weight-$i$ Eigenvalue Nonvanishing**: $(1 + \ell)^i - 1 \neq 0$ in $\mathbb{Z}_\ell$. -/
theorem one_add_prime_pow_ne_one_padicInt (ℓ : ℕ) [hprime : Fact ℓ.Prime] {i : ℕ} (hi : 1 ≤ i) :
    (1 + (ℓ : ℤ_[ℓ])) ^ i - 1 ≠ 0 := by
  refine sub_ne_zero.mpr fun heq ↦ ?_
  have hpos : 0 < ℓ := hprime.out.pos
  have hlt : 1 < (1 + ℓ) ^ i := one_lt_pow₀ (by omega) (by omega)
  have hcast : (((1 + ℓ) ^ i : ℕ) : ℤ_[ℓ]) = (1 : ℤ_[ℓ]) := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using heq
  exact hlt.ne' (Nat.cast_injective hcast)

/-- **First-order binomial expansion modulo $\ell^2$**: $\ell^2 \mid ((1 + \ell)^i - 1 - i\ell)$. -/
theorem one_add_prime_pow_sub_one_sub_mul_dvd_sq (ℓ : ℤ) (i : ℕ) :
    ℓ ^ 2 ∣ ((1 + ℓ) ^ i - 1 - (i : ℤ) * ℓ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + (i : ℤ) + q * ℓ, ?_⟩
    push_cast
    have hid : (1 + ℓ) ^ (i + 1) - 1 - ((i : ℤ) + 1) * ℓ =
        ((1 + ℓ) ^ i - 1 - (i : ℤ) * ℓ) * (1 + ℓ) + (i : ℤ) * ℓ ^ 2 := by ring
    rw [hid, hq]
    ring

/-- **Weight $i \ge 2$ vs Weight $i = 1$ Eigenvalue Separation**: $(1 + \ell)^i \neq 1 + \ell$. -/
theorem one_add_prime_pow_ne_one_add_prime_padicInt (ℓ : ℕ) [hprime : Fact ℓ.Prime]
    {i : ℕ} (hi : 2 ≤ i) : (1 + (ℓ : ℤ_[ℓ])) ^ i ≠ 1 + (ℓ : ℤ_[ℓ]) := by
  intro heq
  have hpos : 0 < ℓ := hprime.out.pos
  have hlt : 1 + ℓ < (1 + ℓ) ^ i := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < 1 + ℓ) (by omega : 1 < i)
  have hcast : (((1 + ℓ) ^ i : ℕ) : ℤ_[ℓ]) = ((1 + ℓ : ℕ) : ℤ_[ℓ]) := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using heq
  exact hlt.ne' (Nat.cast_injective hcast)

end PadicTwistsAndEigenvalues

/-! ### Section 4: Concrete Unconditional Witnesses & Weight `i = 1` Sharpness -/

section WitnessesAndSharpness

private lemma higherTwist_isUnit_three_rat : IsUnit ((3 : ℕ) : ℚ) := Ne.isUnit (by norm_num)

/-- **Concrete Witness 1a**: `MuTwistPower ℚ 3 2` has cardinality $3$. -/
theorem natCard_muTwistPower_rat_three_two : Nat.card (MuTwistPower ℚ 3 2) = 3 :=
  natCard_muTwistPower ℚ higherTwist_isUnit_three_rat 2

/-- `MuTwistPower ℚ 3 2` is finite. -/
theorem finite_muTwistPower_rat_three_two : Finite (MuTwistPower ℚ 3 2) :=
  finite_muTwistPower ℚ higherTwist_isUnit_three_rat 2

private lemma higherTwist_zmod_three_units_sq (u : (ZMod 3)ˣ) :
    ((u : (ZMod 3)ˣ) : ZMod 3) ^ 2 = 1 := by
  revert u
  decide

/-- **Concrete Witness 1b**: Every $g \in G_{\mathbb{Q}}$ acts trivially on `MuTwistPower ℚ 3 2`. -/
theorem smul_muTwistPower_rat_three_two_eq_self
    (g : TauCeti.AbsoluteGaloisGroup ℚ) (z : MuTwistPower ℚ 3 2) : g • z = z := by
  rw [muTwistPower_smul_eq_cyclotomicCharMod_pow ℚ 3 higherTwist_isUnit_three_rat 2 g z,
    higherTwist_zmod_three_units_sq (cyclotomicCharMod ℚ 3 higherTwist_isUnit_three_rat g),
    one_smul]

/-- By contrast, at weight $i = 1$ the Galois action on `MuTwistPower ℚ 3 1` is nontrivial. -/
theorem exists_nontrivial_smul_muTwistPower_rat_three_one :
    ∃ g : TauCeti.AbsoluteGaloisGroup ℚ, ¬ ∀ z : MuTwistPower ℚ 3 1, g • z = z := by
  obtain ⟨g, hg⟩ := surjective_cyclotomicCharMod_rat 3 higherTwist_isUnit_three_rat (-1 : (ZMod 3)ˣ)
  refine ⟨g, fun hall ↦ ?_⟩
  let e := muTwistPowerLinearEquivZMod ℚ higherTwist_isUnit_three_rat 1
  have hz₀ := hall (e.symm 1)
  rw [muTwistPower_smul_eq_cyclotomicCharMod_pow ℚ 3 higherTwist_isUnit_three_rat 1 g (e.symm 1),
    pow_one, hg] at hz₀
  have h1 : ((-1 : (ZMod 3)ˣ) : ZMod 3) = (1 : ZMod 3) := by
    simpa only [e.map_smul, e.apply_symm_apply, smul_eq_mul, mul_one] using congrArg e hz₀
  exact (by decide : ((-1 : (ZMod 3)ˣ) : ZMod 3) ≠ 1) h1

/-- **Concrete Witness 2a**: The zero tower $A_n = \mathrm{ZMod}\ 1$ has limit cardinality $1$. -/
theorem natCard_zeroInverseLimitTower :
    Nat.card (InverseLimitTower (fun _ ↦ ZMod 1) (fun _ ↦ AddMonoidHom.id (ZMod 1))) = 1 := by
  let _ := subsingleton_inverseLimitTower_of_forall_subsingleton
    (A := fun _ ↦ ZMod 1) (fun _ ↦ AddMonoidHom.id (ZMod 1))
  exact Nat.card_unique

/-- **Concrete Witness 2b**: Constant bounded $3$-torsion tower $A_n = \mathbb{Z}/3\mathbb{Z}$. -/
@[expose] def constantThreeTorsionTowerAddEquiv :
    InverseLimitTower (fun _ ↦ ZMod 3) (fun _ ↦ AddMonoidHom.id (ZMod 3)) ≃+ ZMod 3 where
  toFun s := s.1 0
  invFun c := ⟨fun _ ↦ c, fun _ ↦ rfl⟩
  left_inv s := InverseLimitTower.ext fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (s.2 n).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Exact cardinality $3$ of the bounded $3$-torsion inverse limit witness. -/
theorem natCard_constantThreeTorsionTower :
    Nat.card (InverseLimitTower (fun _ ↦ ZMod 3) (fun _ ↦ AddMonoidHom.id (ZMod 3))) = 3 :=
  (Nat.card_congr constantThreeTorsionTowerAddEquiv.toEquiv).trans (Nat.card_zmod 3)

/-- Transition maps $(\mathbb{Z}/\ell^{n+1}\mathbb{Z})^r \to+ (\mathbb{Z}/\ell^n\mathbb{Z})^r$ of
the weight-$1$ $S$-ramified Brauer-invariant tower ($r = |S| - 1$). -/
@[expose] def brauerInvariantTransition (ℓ r n : ℕ) :
    (Fin r → ZMod (ℓ ^ (n + 1))) →+ (Fin r → ZMod (ℓ ^ n)) where
  toFun v j := ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) (v j)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' u v := funext fun j ↦ map_add _ (u j) (v j)

/-- Pointwise evaluation of `brauerInvariantTransition`. -/
@[simp]
theorem brauerInvariantTransition_apply (ℓ r n : ℕ) (v : Fin r → ZMod (ℓ ^ (n + 1))) (j : Fin r) :
    brauerInvariantTransition ℓ r n v j =
      ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) (v j) := rfl

/-- Every finite level $(\mathbb{Z}/\ell^n\mathbb{Z})^r$ has cardinality $(\ell^r)^n$. -/
theorem natCard_brauerInvariantLevel (ℓ : ℕ) [NeZero ℓ] (r n : ℕ) :
    Nat.card (Fin r → ZMod (ℓ ^ n)) = (ℓ ^ r) ^ n := by
  let _ : NeZero (ℓ ^ n) := higherTwist_neZero_pow ℓ n
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul,
    mul_comm, pow_mul]

/-- Divisibility step for lifting compatible mod-$\ell^n$ residues to $\mathbb{Z}_\ell$. -/
lemma higherTwist_pow_dvd_val_sub_of_castHom {ℓ n : ℕ} [NeZero ℓ] {x : ZMod (ℓ ^ (n + 1))}
    {y : ZMod (ℓ ^ n)} (hxy : ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) x = y) :
    (ℓ : ℤ) ^ n ∣ (x.val : ℤ) - (y.val : ℤ) := by
  let _ : NeZero (ℓ ^ n) := higherTwist_neZero_pow ℓ n
  let _ : NeZero (ℓ ^ (n + 1)) := higherTwist_neZero_pow ℓ (n + 1)
  have hcast : ((y.val : ℤ) : ZMod (ℓ ^ n)) = ((x.val : ℤ) : ZMod (ℓ ^ n)) := by
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val y, ← hxy,
      ← map_natCast (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))),
      ZMod.natCast_zmod_val x]
  simpa only [Nat.cast_pow] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub (y.val : ℤ) (x.val : ℤ) (ℓ ^ n)).mp hcast

/-- Lift of a compatible $\mathbb{Z}/\ell^n\mathbb{Z}$-thread to $\mathbb{Z}_\ell$. -/
@[expose] def higherTwistLiftThread {ℓ : ℕ} [Fact ℓ.Prime] (x : ∀ n, ZMod (ℓ ^ n))
    (hx : ∀ n, ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) (x (n + 1)) = x n) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq (fun n ↦ ((x n).val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ ℓ fun n ↦
      higherTwist_pow_dvd_val_sub_of_castHom (hx n))

/-- Reduction of `higherTwistLiftThread` modulo $\ell^n$ recovers the $n$-th residue. -/
lemma higherTwist_toZModPow_liftThread {ℓ : ℕ} [Fact ℓ.Prime] (x : ∀ n, ZMod (ℓ ^ n))
    (hx : ∀ n, ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) (x (n + 1)) = x n) (n : ℕ) :
    PadicInt.toZModPow n (higherTwistLiftThread x hx) = x n := by
  let _ : NeZero (ℓ ^ n) := higherTwist_neZero_pow ℓ n
  rw [higherTwistLiftThread, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ
    (fun k ↦ higherTwist_pow_dvd_val_sub_of_castHom (hx k)) n,
    Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Explicit projective-limit isomorphism for the weight-$1$ Brauer-invariant tower**:
$\varprojlim_n (\mathbb{Z}/\ell^n\mathbb{Z})^r \simeq+ \mathbb{Z}_\ell^r$. -/
@[expose] def brauerInvariantTowerAddEquiv (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) :
    InverseLimitTower (fun n ↦ Fin r → ZMod (ℓ ^ n)) (brauerInvariantTransition ℓ r) ≃+
      (Fin r → ℤ_[ℓ]) where
  toFun s j := higherTwistLiftThread (fun n ↦ s.1 n j) (fun n ↦ congrFun (s.2 n) j)
  invFun v := ⟨fun n j ↦ PadicInt.toZModPow n (v j), fun n ↦ by
    ext j
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := ℓ) n (n + 1) n.le_succ) (v j)⟩
  left_inv s := InverseLimitTower.ext fun n ↦ funext fun j ↦
    higherTwist_toZModPow_liftThread _ _ n
  right_inv v := funext fun j ↦ PadicInt.ext_of_toZModPow.mp fun n ↦
    higherTwist_toZModPow_liftThread _ _ n
  map_add' s t := funext fun j ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
    rw [Pi.add_apply, map_add]
    exact (higherTwist_toZModPow_liftThread (fun k ↦ (s + t).1 k j)
      (fun k ↦ congrFun ((s + t).2 k) j) n).trans
      ((congrArg₂ (· + ·)
        (higherTwist_toZModPow_liftThread (fun k ↦ s.1 k j) (fun k ↦ congrFun (s.2 k) j) n)
        (higherTwist_toZModPow_liftThread (fun k ↦ t.1 k j)
          (fun k ↦ congrFun (t.2 k) j) n)).symm)

/-- **Weight $i = 1$ Sharpness Counterexample (`Infinite`)** for prime $\ell$ and $r \ge 1$. -/
theorem infinite_brauerInvariantTower (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ} (hr : 1 ≤ r) :
    Infinite
      (InverseLimitTower (fun n ↦ Fin r → ZMod (ℓ ^ n)) (brauerInvariantTransition ℓ r)) := by
  have _ : Infinite ℤ_[ℓ] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[ℓ]) Nat.cast_injective
  have _ : Infinite (Fin r → ℤ_[ℓ]) :=
    Infinite.of_injective (fun a : ℤ_[ℓ] ↦ fun _ : Fin r ↦ a) (fun _ _ h ↦ congrFun h ⟨0, hr⟩)
  exact Infinite.of_injective (brauerInvariantTowerAddEquiv ℓ r).symm
    (brauerInvariantTowerAddEquiv ℓ r).symm.injective

/-- Explicit non-finiteness formulation of `infinite_brauerInvariantTower`. -/
theorem not_finite_brauerInvariantTower (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ} (hr : 1 ≤ r) :
    ¬ Finite (InverseLimitTower (fun n ↦ Fin r → ZMod (ℓ ^ n)) (brauerInvariantTransition ℓ r)) :=
  not_finite_iff_infinite.mpr (infinite_brauerInvariantTower ℓ hr)

/-- Concrete specialization of the weight-$1$ sharpness counterexample at $\ell = 3, r = 1$. -/
theorem not_finite_brauerInvariantTower_three_one :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ¬ Finite
      (InverseLimitTower (fun n ↦ Fin 1 → ZMod (3 ^ n)) (brauerInvariantTransition 3 1)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact not_finite_brauerInvariantTower 3 le_rfl

end WitnessesAndSharpness

end PaperLib.EtaleCohomology.SouleChernSurjectivity

end
