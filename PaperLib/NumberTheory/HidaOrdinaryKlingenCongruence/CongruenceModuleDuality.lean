/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HidaOrdinaryKlingenCongruence.HidaOrdinaryIdempotent
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Hecke-Equivariant Ordinary Sequences, Congruence Module Pushouts, and Hida Duality

This module builds the algebraic congruence and duality toolkit bridging Hida's ordinary projector
(`PaperLib.NumberTheory.HidaOrdinaryKlingenCongruence.HidaOrdinaryIdempotent`) with Eisenstein
congruence ideals and Hida duality:

1. **Hecke-equivariant ordinary submodules**: for any commutative $R$-algebra $T$ commuting with a
   distinguished operator $u$, `HidaOrdinary.adicOrdinaryHeckeSubmodule` promotes
   `adicOrdinarySubmodule I u` to a `Submodule T M` without introducing orphan instances,
   preserving `Module.Finite R` and `Module.IsTorsionFree R`; `adicOrdinaryHeckeMap_exact`
   lifts $T$-equivariant short exact sequences $0 \to S \to M \to C \to 0$ to
   $0 \to S^{\mathrm{ord}} \to M^{\mathrm{ord}} \to C^{\mathrm{ord}} \to 0$, and
   `isAdicComplete_prod` preserves $I$-adic completeness on products.
2. **Cuspidal Hecke quotient and Eisenstein ideal pushout**: defines the representation
   `heckeActionHom : T →ₐ[R] Module.End R S`, its image `cuspHeckeSubalgebra`, the surjective
   cuspidal projection `cuspHeckeHom : T →ₐ[R] cuspHeckeSubalgebra`, the Eisenstein ideal
   `eisensteinIdeal χ := ker χ`, the cuspidal Eisenstein ideal
   `cuspidalEisensteinIdeal π_S χ := π_S(ker χ)`, the Hecke congruence ideal
   `heckeCongruenceIdeal π_S χ := χ(ker π_S) ⊆ R`, and the pushout isomorphism
   `eisensteinQuotientAlgEquiv : (T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≃ₐ[R]
   (R ⧸ heckeCongruenceIdeal π_S χ)`.
3. **Hida duality pairing and module-level congruence isomorphism**: defines
   `heckePairing (a₀ : M →ₗ[R] R) : M →ₗ[R] Module.Dual R T`, proves eigenform pairing
   identities, constructs the module-level congruence pushout equivalences
   `congruenceModuleEquiv`, `congruenceModuleProdEquivLeft`, `congruenceModuleProdEquivRight`,
   and kernel-to-congruence equivalences, exhibits a `[Nontrivial]` concrete witness over `ℤ`,
   and provides the split congruence algebra `CongruenceSplitRing R ϖ` with projections
   `congruenceSplitFstAlgHom` and `congruenceSplitSndAlgHom`.
-/

public section

namespace HidaOrdinary

/-! ### 1. Hecke-equivariant ordinary submodules and exact sequences -/

section OrdinaryHecke

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [Finite (R ⧸ I)]
  {T M : Type*} [CommRing T] [Algebra R T] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [IsAdicComplete I M] [Module T M] [IsScalarTower R T M] (u : M →ₗ[R] M)
  (hu : ∀ (t : T) (x : M), t • u x = u (t • x))

/-- Promotion of `adicOrdinarySubmodule I u` to a `Submodule T M` whenever the `T`-action
commutes with `u`. -/
noncomputable def adicOrdinaryHeckeSubmodule : Submodule T M where
  carrier := (adicOrdinarySubmodule I u : Set M)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' t _ hx := by
    let φ : M →ₗ[R] M := Algebra.lsmul R R M t
    have hφ : φ.comp u = u.comp φ :=
      LinearMap.ext fun y ↦ by simp only [LinearMap.comp_apply, φ, Algebra.lsmul_apply, hu t y]
    exact map_mem_adicOrdinarySubmodule I u hφ hx

/-- Restricting scalars of `adicOrdinaryHeckeSubmodule I u hu` to `R` recovers
`adicOrdinarySubmodule I u`. -/
theorem adicOrdinaryHeckeSubmodule_restrictScalars :
    (adicOrdinaryHeckeSubmodule I u hu).restrictScalars R = adicOrdinarySubmodule I u := by
  ext x
  change x ∈ (adicOrdinaryHeckeSubmodule I u hu : Set M) ↔ _
  rw [adicOrdinaryHeckeSubmodule]
  rfl

@[simp]
theorem mem_adicOrdinaryHeckeSubmodule_iff {x : M} :
    x ∈ adicOrdinaryHeckeSubmodule I u hu ↔ adicOrdinaryProjector I u x = x := by
  change x ∈ (adicOrdinaryHeckeSubmodule I u hu : Set M) ↔ _
  rw [adicOrdinaryHeckeSubmodule]
  exact mem_adicOrdinarySubmodule_iff I u

/-- Canonical `R`-linear equivalence `adicOrdinaryHeckeSubmodule I u hu ≃ₗ[R]
adicOrdinarySubmodule I u`. -/
noncomputable def adicOrdinaryHeckeSubmoduleLinearEquiv :
    adicOrdinaryHeckeSubmodule I u hu ≃ₗ[R] adicOrdinarySubmodule I u :=
  LinearEquiv.ofEq _ _ (adicOrdinaryHeckeSubmodule_restrictScalars I u hu)

@[simp]
theorem adicOrdinaryHeckeSubmoduleLinearEquiv_apply (x : adicOrdinaryHeckeSubmodule I u hu) :
    ((adicOrdinaryHeckeSubmoduleLinearEquiv I u hu x : adicOrdinarySubmodule I u) : M) = x.1 := by
  rw [adicOrdinaryHeckeSubmoduleLinearEquiv]
  rfl

/-- Over a Noetherian ring `R`, `adicOrdinaryHeckeSubmodule I u hu` is finitely generated over
`R`. -/
theorem moduleFinite_adicOrdinaryHeckeSubmodule :
    Module.Finite R (adicOrdinaryHeckeSubmodule I u hu) :=
  Module.Finite.equiv (adicOrdinaryHeckeSubmoduleLinearEquiv I u hu).symm

/-- If `M` is `R`-torsion-free, so is `adicOrdinaryHeckeSubmodule I u hu`. -/
theorem isTorsionFree_adicOrdinaryHeckeSubmodule [Module.IsTorsionFree R M] :
    Module.IsTorsionFree R (adicOrdinaryHeckeSubmodule I u hu) :=
  Function.Injective.moduleIsTorsionFree
    (adicOrdinaryHeckeSubmoduleLinearEquiv I u hu)
    (adicOrdinaryHeckeSubmoduleLinearEquiv I u hu).injective
    (map_smul (adicOrdinaryHeckeSubmoduleLinearEquiv I u hu))

/-- Functorial `T`-linear map induced on `adicOrdinaryHeckeSubmodule` by any `T`-linear map
intertwining `u₁` and `u₂`. -/
noncomputable def adicOrdinaryHeckeMap {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [IsAdicComplete I N] [Module T N] [IsScalarTower R T N]
    (u₂ : N →ₗ[R] N) (hu₂ : ∀ (t : T) (y : N), t • u₂ y = u₂ (t • y))
    (f : M →ₗ[T] N) (hf : (f.restrictScalars R).comp u = u₂.comp (f.restrictScalars R)) :
    adicOrdinaryHeckeSubmodule I u hu →ₗ[T] adicOrdinaryHeckeSubmodule I u₂ hu₂ :=
  (f.comp (adicOrdinaryHeckeSubmodule I u hu).subtype).codRestrict
    (adicOrdinaryHeckeSubmodule I u₂ hu₂) fun x ↦ by
      rw [mem_adicOrdinaryHeckeSubmodule_iff]
      have hcomm : f (adicOrdinaryProjector I u x.1) = adicOrdinaryProjector I u₂ (f x.1) :=
        congrArg (fun g : M →ₗ[R] N ↦ g x.1)
          (comp_adicOrdinaryProjector_of_semiconj I u u₂ (f.restrictScalars R) hf)
      change adicOrdinaryProjector I u₂ (f x.1) = f x.1
      rw [← hcomm, (mem_adicOrdinaryHeckeSubmodule_iff I u hu).mp x.2]

@[simp]
theorem adicOrdinaryHeckeMap_apply {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [IsAdicComplete I N] [Module T N] [IsScalarTower R T N]
    (u₂ : N →ₗ[R] N) (hu₂ : ∀ (t : T) (y : N), t • u₂ y = u₂ (t • y))
    (f : M →ₗ[T] N) (hf : (f.restrictScalars R).comp u = u₂.comp (f.restrictScalars R))
    (x : adicOrdinaryHeckeSubmodule I u hu) :
    ((adicOrdinaryHeckeMap I u hu u₂ hu₂ f hf x : adicOrdinaryHeckeSubmodule I u₂ hu₂) : N) =
      f x.1 := by
  rw [adicOrdinaryHeckeMap]
  rfl

/-- **Hecke-equivariant exactness of Hida's ordinary functor**: any short exact sequence
`0 → S →ι→ M →res→ C → 0` of `T`-modules intertwining commuting endomorphisms induces a `T`-linear
short exact sequence `0 → S^ord → M^ord → C^ord → 0`. -/
theorem adicOrdinaryHeckeMap_exact {N P : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [IsAdicComplete I N] [Module T N] [IsScalarTower R T N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [IsAdicComplete I P] [Module T P]
    [IsScalarTower R T P]
    (u₂ : N →ₗ[R] N) (hu₂ : ∀ (t : T) (y : N), t • u₂ y = u₂ (t • y))
    (u₃ : P →ₗ[R] P) (hu₃ : ∀ (t : T) (z : P), t • u₃ z = u₃ (t • z))
    (f : M →ₗ[T] N) (hf : (f.restrictScalars R).comp u = u₂.comp (f.restrictScalars R))
    (g : N →ₗ[T] P) (hg : (g.restrictScalars R).comp u₂ = u₃.comp (g.restrictScalars R))
    (hex : Function.Exact f g) (hinj : Function.Injective f) (hsurj : Function.Surjective g) :
    Function.Injective (adicOrdinaryHeckeMap I u hu u₂ hu₂ f hf) ∧
      Function.Surjective (adicOrdinaryHeckeMap I u₂ hu₂ u₃ hu₃ g hg) ∧
      Function.Exact (adicOrdinaryHeckeMap I u hu u₂ hu₂ f hf)
        (adicOrdinaryHeckeMap I u₂ hu₂ u₃ hu₃ g hg) := by
  refine ⟨fun _ _ hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)), ?_, ?_⟩
  · intro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨⟨adicOrdinaryProjector I u₂ x, (mem_adicOrdinaryHeckeSubmodule_iff I u₂ hu₂).mpr
      (adicOrdinaryProjector_apply_adicOrdinaryProjector I u₂ x)⟩, Subtype.ext ?_⟩
    have hcomm := congrArg (fun h : N →ₗ[R] P ↦ h x)
      (comp_adicOrdinaryProjector_of_semiconj I u₂ u₃ (g.restrictScalars R) hg)
    exact hcomm.trans ((mem_adicOrdinaryHeckeSubmodule_iff I u₃ hu₃).mp hy)
  · intro ⟨z, hz⟩
    simp only [Set.mem_range, Subtype.ext_iff, adicOrdinaryHeckeMap_apply]
    constructor
    · intro hgz
      obtain ⟨w, hw⟩ := (hex z).mp hgz
      have hord_w : adicOrdinaryProjector I u w = w := by
        apply hinj
        have hcomm : f (adicOrdinaryProjector I u w) = adicOrdinaryProjector I u₂ (f w) :=
          congrArg (fun h : M →ₗ[R] N ↦ h w)
            (comp_adicOrdinaryProjector_of_semiconj I u u₂ (f.restrictScalars R) hf)
        rw [hcomm, hw, (mem_adicOrdinaryHeckeSubmodule_iff I u₂ hu₂).mp hz]
      exact ⟨⟨w, (mem_adicOrdinaryHeckeSubmodule_iff I u hu).mpr hord_w⟩, hw⟩
    · rintro ⟨⟨x, _⟩, rfl⟩
      exact hex.apply_apply_eq_zero x

end OrdinaryHecke

/-- The product of two `I`-adically complete `R`-modules is `I`-adically complete. -/
theorem isAdicComplete_prod {R : Type*} [CommRing R] (I : Ideal R)
    {M N : Type*} [AddCommGroup M] [Module R M] [IsAdicComplete I M]
    [AddCommGroup N] [Module R N] [IsAdicComplete I N] :
    IsAdicComplete I (M × N) := by
  have hpow : ∀ n : ℕ, (I ^ n • (⊤ : Submodule R (M × N))) =
      (I ^ n • (⊤ : Submodule R M)).prod (I ^ n • (⊤ : Submodule R N)) := by
    intro n
    apply le_antisymm
    · rw [Submodule.smul_le]
      intro r hr ⟨x, y⟩ _
      exact ⟨Submodule.smul_mem_smul hr Submodule.mem_top,
        Submodule.smul_mem_smul hr Submodule.mem_top⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hfst : (I ^ n • (⊤ : Submodule R M)) ≤
          (I ^ n • (⊤ : Submodule R (M × N))).comap (LinearMap.inl R M N) := by
        rw [Submodule.smul_le]
        intro r hr m _
        change (r • m, (0 : N)) ∈ I ^ n • (⊤ : Submodule R (M × N))
        simpa only [Prod.smul_mk, smul_zero] using
          (Submodule.smul_mem_smul hr (Submodule.mem_top : (m, (0 : N)) ∈ ⊤))
      have hsnd : (I ^ n • (⊤ : Submodule R N)) ≤
          (I ^ n • (⊤ : Submodule R (M × N))).comap (LinearMap.inr R M N) := by
        rw [Submodule.smul_le]
        intro r hr k _
        change ((0 : M), r • k) ∈ I ^ n • (⊤ : Submodule R (M × N))
        simpa only [Prod.smul_mk, smul_zero] using
          (Submodule.smul_mem_smul hr (Submodule.mem_top : ((0 : M), k) ∈ ⊤))
      have hxy : (x, y) = (x, (0 : N)) + ((0 : M), y) := by ext <;> simp
      rw [hxy]
      exact Submodule.add_mem _ (hfst hx) (hsnd hy)
  refine @IsAdicComplete.mk R _ I (M × N) _ _ ⟨fun ⟨x, y⟩ h ↦ ?_⟩ ⟨fun f hf ↦ ?_⟩
  · have hx : ∀ n : ℕ, x ≡ 0 [SMOD (I ^ n • (⊤ : Submodule R M))] := fun n ↦ by
      have hn := h n; rw [SModEq.sub_mem, sub_zero, hpow n] at hn
      rw [SModEq.sub_mem, sub_zero]; exact hn.1
    have hy : ∀ n : ℕ, y ≡ 0 [SMOD (I ^ n • (⊤ : Submodule R N))] := fun n ↦ by
      have hn := h n; rw [SModEq.sub_mem, sub_zero, hpow n] at hn
      rw [SModEq.sub_mem, sub_zero]; exact hn.2
    exact Prod.ext (IsHausdorff.haus (inferInstance : IsHausdorff I M) x hx)
      (IsHausdorff.haus (inferInstance : IsHausdorff I N) y hy)
  · have hf1 : ∀ {m n : ℕ}, m ≤ n →
        (f m).1 ≡ (f n).1 [SMOD (I ^ m • (⊤ : Submodule R M))] := fun hmn ↦ by
      have hmn' := hf hmn; rw [SModEq.sub_mem, hpow] at hmn'; rw [SModEq.sub_mem]; exact hmn'.1
    have hf2 : ∀ {m n : ℕ}, m ≤ n →
        (f m).2 ≡ (f n).2 [SMOD (I ^ m • (⊤ : Submodule R N))] := fun hmn ↦ by
      have hmn' := hf hmn; rw [SModEq.sub_mem, hpow] at hmn'; rw [SModEq.sub_mem]; exact hmn'.2
    obtain ⟨L₁, hL₁⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I M) hf1
    obtain ⟨L₂, hL₂⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I N) hf2
    refine ⟨(L₁, L₂), fun n ↦ ?_⟩
    rw [SModEq.sub_mem, hpow]
    exact ⟨SModEq.sub_mem.1 (hL₁ n), SModEq.sub_mem.1 (hL₂ n)⟩

/-! ### 2. Cuspidal Hecke quotient and Eisenstein ideal pushout -/

section CuspidalEisenstein

section HeckeAction

variable (R T S : Type*) [CommRing R] [Ring T] [Algebra R T] [AddCommGroup S] [Module R S]
  [Module T S] [IsScalarTower R T S]

/-- `R`-algebra representation `T →ₐ[R] Module.End R S` of a Hecke algebra `T` on `S`. -/
def heckeActionHom : T →ₐ[R] Module.End R S :=
  Algebra.lsmul R R S

@[simp]
theorem heckeActionHom_apply (t : T) (x : S) : heckeActionHom R T S t x = t • x := by
  rw [heckeActionHom, Algebra.lsmul_apply]

/-- The kernel of `heckeActionHom R T S` is `Module.annihilator T S`. -/
theorem ker_heckeActionHom :
    RingHom.ker (heckeActionHom R T S).toRingHom = Module.annihilator T S := by
  ext t
  simp [RingHom.mem_ker, Module.mem_annihilator, LinearMap.ext_iff]

/-- The cuspidal Hecke subalgebra `T_S ⊆ End_R(S)` as the image of `heckeActionHom R T S`. -/
def cuspHeckeSubalgebra : Subalgebra R (Module.End R S) :=
  (heckeActionHom R T S).range

/-- Definitional expansion of `cuspHeckeSubalgebra`. -/
theorem cuspHeckeSubalgebra_def :
    cuspHeckeSubalgebra R T S = (heckeActionHom R T S).range := by
  rw [cuspHeckeSubalgebra]

@[simp]
theorem mem_cuspHeckeSubalgebra_iff {φ : Module.End R S} :
    φ ∈ cuspHeckeSubalgebra R T S ↔ ∃ t : T, heckeActionHom R T S t = φ := by
  rw [cuspHeckeSubalgebra_def]
  rfl

/-- Canonical surjective algebra homomorphism `T →ₐ[R] cuspHeckeSubalgebra R T S`. -/
def cuspHeckeHom : T →ₐ[R] cuspHeckeSubalgebra R T S :=
  (heckeActionHom R T S).rangeRestrict

@[simp]
theorem cuspHeckeHom_apply (t : T) (x : S) :
    (cuspHeckeHom R T S t : Module.End R S) x = t • x := by
  rw [cuspHeckeHom]
  exact heckeActionHom_apply R T S t x

/-- `cuspHeckeHom R T S` is surjective onto `cuspHeckeSubalgebra R T S`. -/
theorem cuspHeckeHom_surjective : Function.Surjective (cuspHeckeHom R T S) :=
  AlgHom.rangeRestrict_surjective _

/-- The kernel of `cuspHeckeHom R T S` equals `Module.annihilator T S`. -/
theorem ker_cuspHeckeHom :
    RingHom.ker (cuspHeckeHom R T S).toRingHom = Module.annihilator T S := by
  ext t
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Module.mem_annihilator]
  constructor
  · intro ht m
    have ht' : (cuspHeckeHom R T S t : Module.End R S) m = 0 :=
      congrArg (fun x : cuspHeckeSubalgebra R T S ↦ (x : Module.End R S) m) ht
    change t • m = 0 at ht'
    exact ht'
  · intro ht
    ext m
    change t • m = 0
    exact ht m

/-- Canonical `R`-algebra isomorphism identifying the quotient by the annihilator with the
image subalgebra `cuspHeckeSubalgebra R T S`. -/
noncomputable def cuspHeckeQuotientEquivRange :
    (T ⧸ Module.annihilator T S) ≃ₐ[R] cuspHeckeSubalgebra R T S :=
  AlgEquiv.ofRingEquiv
    (f := (Ideal.quotEquivOfEq (ker_cuspHeckeHom R T S).symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := (cuspHeckeHom R T S).toRingHom)
        (cuspHeckeHom_surjective R T S)))
    fun r ↦ by
      have hr : Ideal.Quotient.mk (Module.annihilator T S) (algebraMap R T r) =
          algebraMap R (T ⧸ Module.annihilator T S) r := rfl
      rw [← hr]
      change RingHom.quotientKerEquivOfSurjective (cuspHeckeHom_surjective R T S)
        (Ideal.Quotient.mk _ (algebraMap R T r)) = algebraMap R _ r
      rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
      exact (cuspHeckeHom R T S).commutes r

@[simp]
theorem cuspHeckeQuotientEquivRange_mk (t : T) :
    cuspHeckeQuotientEquivRange R T S (Ideal.Quotient.mk (Module.annihilator T S) t) =
      cuspHeckeHom R T S t := by
  apply Subtype.ext
  rw [cuspHeckeQuotientEquivRange]
  change ((RingHom.quotientKerEquivOfSurjective (f := (cuspHeckeHom R T S).toRingHom)
    (cuspHeckeHom_surjective R T S) (Ideal.Quotient.mk _ t) : cuspHeckeSubalgebra R T S) :
      Module.End R S) = _
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

end HeckeAction

section EisensteinPushout

variable {R T T_S : Type*} [CommRing R] [CommRing T] [Algebra R T] [CommRing T_S] [Algebra R T_S]

/-- The Eisenstein ideal `ker(χ : T →ₐ[R] R)` associated with a character `χ : T →ₐ[R] R`. -/
def eisensteinIdeal (χ : T →ₐ[R] R) : Ideal T :=
  RingHom.ker (χ : T →+* R)

/-- Definitional expansion of `eisensteinIdeal`. -/
theorem eisensteinIdeal_def (χ : T →ₐ[R] R) :
    eisensteinIdeal χ = RingHom.ker (χ : T →+* R) := by
  rw [eisensteinIdeal]

@[simp, grind =]
theorem mem_eisensteinIdeal_iff (χ : T →ₐ[R] R) {t : T} :
    t ∈ eisensteinIdeal χ ↔ χ t = 0 :=
  RingHom.mem_ker

/-- Every `R`-algebra homomorphism `χ : T →ₐ[R] R` is automatically surjective. -/
theorem algHom_surjective_of_algebra (χ : T →ₐ[R] R) : Function.Surjective (χ : T →+* R) :=
  fun r ↦ ⟨algebraMap R T r, χ.commutes r⟩

/-- The cuspidal Eisenstein ideal `I_S := π_S(ker χ) ⊆ T_S`. -/
def cuspidalEisensteinIdeal (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R) : Ideal T_S :=
  (eisensteinIdeal χ).map (π_S : T →+* T_S)

/-- Definitional expansion of `cuspidalEisensteinIdeal`. -/
theorem cuspidalEisensteinIdeal_def (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R) :
    cuspidalEisensteinIdeal π_S χ = (eisensteinIdeal χ).map (π_S : T →+* T_S) := by
  rw [cuspidalEisensteinIdeal]

/-- The Hecke congruence ideal `C := χ(ker π_S) ⊆ R`. -/
def heckeCongruenceIdeal (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R) : Ideal R :=
  (RingHom.ker (π_S : T →+* T_S)).map (χ : T →+* R)

/-- Definitional expansion of `heckeCongruenceIdeal`. -/
theorem heckeCongruenceIdeal_def (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R) :
    heckeCongruenceIdeal π_S χ = (RingHom.ker (π_S : T →+* T_S)).map (χ : T →+* R) := by
  rw [heckeCongruenceIdeal]

@[simp, grind =]
theorem mem_cuspidalEisensteinIdeal_iff (π_S : T →ₐ[R] T_S) (hπ : Function.Surjective π_S)
    (χ : T →ₐ[R] R) {y : T_S} :
    y ∈ cuspidalEisensteinIdeal π_S χ ↔ ∃ t : T, χ t = 0 ∧ π_S t = y := by
  rw [cuspidalEisensteinIdeal_def, eisensteinIdeal_def,
    Ideal.mem_map_iff_of_surjective (π_S : T →+* T_S) hπ]
  simp only [RingHom.mem_ker]
  rfl

@[simp, grind =]
theorem mem_heckeCongruenceIdeal_iff (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R) {r : R} :
    r ∈ heckeCongruenceIdeal π_S χ ↔ ∃ t : T, π_S t = 0 ∧ χ t = r := by
  rw [heckeCongruenceIdeal_def,
    Ideal.mem_map_iff_of_surjective (χ : T →+* R) (algHom_surjective_of_algebra χ)]
  simp only [RingHom.mem_ker]
  rfl

private noncomputable def ringPushoutLeft (π_S : T →ₐ[R] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[R] R) :
    (T ⧸ (RingHom.ker (π_S : T →+* T_S) ⊔ RingHom.ker (χ : T →+* R))) ≃+*
      (T_S ⧸ cuspidalEisensteinIdeal π_S χ) :=
  let q : T →+* (T_S ⧸ cuspidalEisensteinIdeal π_S χ) :=
    (Ideal.Quotient.mk (cuspidalEisensteinIdeal π_S χ)).comp (π_S : T →+* T_S)
  have hker : RingHom.ker q = RingHom.ker (π_S : T →+* T_S) ⊔ RingHom.ker (χ : T →+* R) := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      cuspidalEisensteinIdeal_def, eisensteinIdeal_def,
      Ideal.comap_map_of_surjective (π_S : T →+* T_S) hπ, ← RingHom.ker_eq_comap_bot, sup_comm]
  (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hπ))

private noncomputable def ringPushoutRight (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R) :
    (T ⧸ (RingHom.ker (π_S : T →+* T_S) ⊔ RingHom.ker (χ : T →+* R))) ≃+*
      (R ⧸ heckeCongruenceIdeal π_S χ) :=
  let q : T →+* (R ⧸ heckeCongruenceIdeal π_S χ) :=
    (Ideal.Quotient.mk (heckeCongruenceIdeal π_S χ)).comp (χ : T →+* R)
  have hker : RingHom.ker q = RingHom.ker (π_S : T →+* T_S) ⊔ RingHom.ker (χ : T →+* R) := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      heckeCongruenceIdeal_def,
      Ideal.comap_map_of_surjective (χ : T →+* R) (algHom_surjective_of_algebra χ),
      ← RingHom.ker_eq_comap_bot, sup_comm]
  (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (algHom_surjective_of_algebra χ)))

/-- **Eisenstein–cuspidal pushout isomorphism**: for any surjective `π_S : T →ₐ[R] T_S` and any
`χ : T →ₐ[R] R`,
`(T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≃ₐ[R] (R ⧸ heckeCongruenceIdeal π_S χ)`. -/
noncomputable def eisensteinQuotientAlgEquiv (π_S : T →ₐ[R] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[R] R) :
    (T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≃ₐ[R] (R ⧸ heckeCongruenceIdeal π_S χ) :=
  AlgEquiv.ofRingEquiv
    (f := (ringPushoutLeft π_S hπ χ).symm.trans (ringPushoutRight π_S χ))
    fun r ↦ by
      have hr : Ideal.Quotient.mk (cuspidalEisensteinIdeal π_S χ) (algebraMap R T_S r) =
          algebraMap R (T_S ⧸ cuspidalEisensteinIdeal π_S χ) r := rfl
      rw [← hr, ← π_S.commutes r]
      have h1 : (ringPushoutLeft π_S hπ χ).symm
          (Ideal.Quotient.mk (cuspidalEisensteinIdeal π_S χ) (π_S (algebraMap R T r))) =
          Ideal.Quotient.mk _ (algebraMap R T r) := by
        rw [← show ringPushoutLeft π_S hπ χ (Ideal.Quotient.mk _ (algebraMap R T r)) =
            Ideal.Quotient.mk _ (π_S (algebraMap R T r)) from rfl]
        exact (ringPushoutLeft π_S hπ χ).symm_apply_apply _
      change ringPushoutRight π_S χ ((ringPushoutLeft π_S hπ χ).symm _) = _
      rw [h1]
      change Ideal.Quotient.mk (heckeCongruenceIdeal π_S χ) (χ (algebraMap R T r)) = _
      rw [χ.commutes r]
      rfl

@[simp]
theorem eisensteinQuotientAlgEquiv_mk (π_S : T →ₐ[R] T_S) (hπ : Function.Surjective π_S)
    (χ : T →ₐ[R] R) (t : T) :
    eisensteinQuotientAlgEquiv π_S hπ χ (Ideal.Quotient.mk _ (π_S t)) =
      Ideal.Quotient.mk _ (χ t) := by
  rw [eisensteinQuotientAlgEquiv]
  have h1 : (ringPushoutLeft π_S hπ χ).symm
      (Ideal.Quotient.mk (cuspidalEisensteinIdeal π_S χ) (π_S t)) =
      Ideal.Quotient.mk _ t := by
    rw [← show ringPushoutLeft π_S hπ χ (Ideal.Quotient.mk _ t) =
        Ideal.Quotient.mk _ (π_S t) from rfl]
    exact (ringPushoutLeft π_S hπ χ).symm_apply_apply _
  change ringPushoutRight π_S χ ((ringPushoutLeft π_S hπ χ).symm _) = _
  rw [h1]
  rfl

@[simp]
theorem eisensteinQuotientAlgEquiv_symm_mk (π_S : T →ₐ[R] T_S) (hπ : Function.Surjective π_S)
    (χ : T →ₐ[R] R) (t : T) :
    (eisensteinQuotientAlgEquiv π_S hπ χ).symm (Ideal.Quotient.mk _ (χ t)) =
      Ideal.Quotient.mk (cuspidalEisensteinIdeal π_S χ) (π_S t) := by
  rw [← eisensteinQuotientAlgEquiv_mk π_S hπ χ t]
  exact (eisensteinQuotientAlgEquiv π_S hπ χ).symm_apply_apply _

/-- Kernel-to-congruence linear equivalence `ker π_S ≃ₗ[R] heckeCongruenceIdeal π_S χ` when
`(π_S, χ)` is injective. -/
noncomputable def kerHeckeCongruenceLinearEquiv (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R)
    (hinj : Function.Injective (RingHom.prod (π_S : T →+* T_S) (χ : T →+* R))) :
    RingHom.ker (π_S : T →+* T_S) ≃ₗ[R] heckeCongruenceIdeal π_S χ :=
  LinearEquiv.ofBijective
    ({ toFun := fun t ↦ ⟨χ t.1, Ideal.mem_map_of_mem (χ : T →+* R) t.2⟩
       map_add' := fun a b ↦ Subtype.ext (map_add χ a.1 b.1)
       map_smul' := fun r a ↦ Subtype.ext (map_smul χ r a.1) } :
      RingHom.ker (π_S : T →+* T_S) →ₗ[R] heckeCongruenceIdeal π_S χ)
    ⟨fun a b hab ↦ Subtype.ext (hinj (Prod.ext
      (by simp [RingHom.mem_ker.mp a.2, RingHom.mem_ker.mp b.2]) (congrArg Subtype.val hab))),
      fun ⟨_, hr⟩ ↦ by
        obtain ⟨t, ht1, ht2⟩ := (mem_heckeCongruenceIdeal_iff π_S χ).mp hr
        exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩⟩

@[simp]
theorem kerHeckeCongruenceLinearEquiv_apply (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R)
    (hinj : Function.Injective (RingHom.prod (π_S : T →+* T_S) (χ : T →+* R)))
    (t : RingHom.ker (π_S : T →+* T_S)) :
    (kerHeckeCongruenceLinearEquiv π_S χ hinj t : R) = χ t.1 := by
  rw [kerHeckeCongruenceLinearEquiv]
  rfl

end EisensteinPushout

end CuspidalEisenstein

/-! ### 3. Hida duality pairing and module-level congruence isomorphism -/

section HidaDuality

variable {R T M : Type*} [CommRing R] [CommRing T] [Algebra R T] [AddCommGroup M] [Module R M]
  [Module T M] [IsScalarTower R T M]

/-- **Hida duality pairing**: given a linear functional `a₀ : M →ₗ[R] R` (such as the
first Fourier–Jacobi coefficient on ordinary forms), `heckePairing a₀` maps `f : M` to
`t ↦ a₀ (t • f)` in `Module.Dual R T`. -/
def heckePairing (a₀ : M →ₗ[R] R) : M →ₗ[R] Module.Dual R T where
  toFun f :=
    { toFun := fun t ↦ a₀ (t • f)
      map_add' := fun t₁ t₂ ↦ by rw [add_smul, map_add]
      map_smul' := fun r t ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul T r t, smul_assoc, algebraMap_smul, map_smul] }
  map_add' f g := by
    ext t
    simp [smul_add, map_add]
  map_smul' r f := by
    ext t
    change a₀ (t • (r • f)) = r • a₀ (t • f)
    rw [← algebraMap_smul T r f, smul_comm t (algebraMap R T r) f, algebraMap_smul, map_smul]

@[simp]
theorem heckePairing_apply (a₀ : M →ₗ[R] R) (f : M) (t : T) :
    heckePairing a₀ f t = a₀ (t • f) := by
  rw [heckePairing]
  rfl

/-- `T`-equivariance of `heckePairing` (for commutative `T`): pairing with `s • f` evaluates at
`t` as pairing with `f` at `s * t`. -/
theorem heckePairing_smul_left (a₀ : M →ₗ[R] R) (s : T) (f : M) (t : T) :
    heckePairing a₀ (s • f) t = heckePairing a₀ f (s * t) := by
  simp only [heckePairing_apply, mul_comm s t, mul_smul]

/-- For any `χ`-eigenform `E ∈ M`, `heckePairing a₀ E t = χ t * a₀ E`. -/
theorem heckePairing_eq_of_isEigenform (a₀ : M →ₗ[R] R) (χ : T →ₐ[R] R) {E : M}
    (hE : ∀ t : T, t • E = χ t • E) (t : T) :
    heckePairing a₀ E t = χ t * a₀ E := by
  simp only [heckePairing_apply, hE t, map_smul, smul_eq_mul]

/-- Normalized eigenforms with `a₀ E = 1` pair under `heckePairing` directly with `χ`. -/
theorem heckePairing_eq_algHom_of_one (a₀ : M →ₗ[R] R) (χ : T →ₐ[R] R) {E : M}
    (hE : ∀ t : T, t • E = χ t • E) (ha₀ : a₀ E = 1) (t : T) :
    heckePairing a₀ E t = χ t := by
  rw [heckePairing_eq_of_isEigenform a₀ χ hE t, ha₀, mul_one]

/-- Every element of `Module.annihilator T M` lies in the right kernel of `heckePairing`. -/
theorem heckePairing_eq_zero_of_mem_annihilator (a₀ : M →ₗ[R] R) (f : M) {t : T}
    (ht : t ∈ Module.annihilator T M) :
    heckePairing a₀ f t = 0 := by
  rw [heckePairing_apply, Module.mem_annihilator.mp ht f, map_zero]

end HidaDuality

section CongruenceModulePushout

variable {R M M₁ M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  (p₁ : M →ₗ[R] M₁) (p₂ : M →ₗ[R] M₂)

/-- The left congruence submodule `p₁(ker p₂) ⊆ M₁`. -/
def congruenceSubmoduleLeft : Submodule R M₁ :=
  (LinearMap.ker p₂).map p₁

/-- The right congruence submodule `p₂(ker p₁) ⊆ M₂`. -/
def congruenceSubmoduleRight : Submodule R M₂ :=
  (LinearMap.ker p₁).map p₂

/-- Definitional expansion of `congruenceSubmoduleLeft`. -/
theorem congruenceSubmoduleLeft_def :
    congruenceSubmoduleLeft p₁ p₂ = (LinearMap.ker p₂).map p₁ := by
  rw [congruenceSubmoduleLeft]

/-- Definitional expansion of `congruenceSubmoduleRight`. -/
theorem congruenceSubmoduleRight_def :
    congruenceSubmoduleRight p₁ p₂ = (LinearMap.ker p₁).map p₂ := by
  rw [congruenceSubmoduleRight]

/-- Swapping `p₁` and `p₂` exchanges `congruenceSubmoduleRight` and `congruenceSubmoduleLeft`. -/
theorem congruenceSubmoduleRight_eq_left_swap :
    congruenceSubmoduleRight p₁ p₂ = congruenceSubmoduleLeft p₂ p₁ := by
  rw [congruenceSubmoduleRight_def, congruenceSubmoduleLeft_def]

@[simp]
theorem mem_congruenceSubmoduleLeft_iff {x₁ : M₁} :
    x₁ ∈ congruenceSubmoduleLeft p₁ p₂ ↔ ∃ m : M, p₂ m = 0 ∧ p₁ m = x₁ := by
  simp [congruenceSubmoduleLeft]

@[simp]
theorem mem_congruenceSubmoduleRight_iff {x₂ : M₂} :
    x₂ ∈ congruenceSubmoduleRight p₁ p₂ ↔ ∃ m : M, p₁ m = 0 ∧ p₂ m = x₂ := by
  simp [congruenceSubmoduleRight]

private noncomputable def quotientLeftMap (hp₁ : Function.Surjective p₁) :
    (M ⧸ (LinearMap.ker p₁ ⊔ LinearMap.ker p₂)) ≃ₗ[R] (M₁ ⧸ congruenceSubmoduleLeft p₁ p₂) :=
  let q : M →ₗ[R] (M₁ ⧸ congruenceSubmoduleLeft p₁ p₂) :=
    (congruenceSubmoduleLeft p₁ p₂).mkQ.comp p₁
  have hker : LinearMap.ker q = LinearMap.ker p₁ ⊔ LinearMap.ker p₂ := by
    ext m
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_congruenceSubmoduleLeft_iff]
    constructor
    · rintro ⟨k, hk2, hk1⟩
      have hsub : m - k ∈ LinearMap.ker p₁ := by
        rw [LinearMap.mem_ker, map_sub, hk1, sub_self]
      rw [show m = (m - k) + k by abel]
      exact Submodule.add_mem_sup hsub hk2
    · intro hm
      rcases Submodule.mem_sup.mp hm with ⟨k₁, hk1, k₂, hk2, rfl⟩
      exact ⟨k₂, hk2, by rw [map_add, LinearMap.mem_ker.mp hk1, zero_add]⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (q.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp hp₁))

/-- **Module-level congruence pushout equivalence**: for surjective `p₁ : M →ₗ[R] M₁` and
`p₂ : M →ₗ[R] M₂`, `M₁ ⧸ p₁(ker p₂) ≃ₗ[R] M₂ ⧸ p₂(ker p₁)`. -/
noncomputable def congruenceModuleEquiv (hp₁ : Function.Surjective p₁)
    (hp₂ : Function.Surjective p₂) :
    (M₁ ⧸ congruenceSubmoduleLeft p₁ p₂) ≃ₗ[R] (M₂ ⧸ congruenceSubmoduleRight p₁ p₂) :=
  (quotientLeftMap p₁ p₂ hp₁).symm.trans
    ((Submodule.quotEquivOfEq _ _ (sup_comm (LinearMap.ker p₁) (LinearMap.ker p₂))).trans
      ((quotientLeftMap p₂ p₁ hp₂).trans
        (Submodule.quotEquivOfEq _ _ (congruenceSubmoduleRight_eq_left_swap p₁ p₂).symm)))

@[simp]
theorem congruenceModuleEquiv_mk (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂)
    (m : M) :
    congruenceModuleEquiv p₁ p₂ hp₁ hp₂ (Submodule.Quotient.mk (p₁ m)) =
      Submodule.Quotient.mk (p₂ m) := by
  rw [congruenceModuleEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply]
  have h1 : (quotientLeftMap p₁ p₂ hp₁).symm
      (Submodule.Quotient.mk (p₁ m)) =
      (LinearMap.ker p₁ ⊔ LinearMap.ker p₂).mkQ m := by
    rw [← show quotientLeftMap p₁ p₂ hp₁ ((LinearMap.ker p₁ ⊔ LinearMap.ker p₂).mkQ m) =
        Submodule.Quotient.mk (p₁ m) from rfl]
    exact (quotientLeftMap p₁ p₂ hp₁).symm_apply_apply _
  rw [h1]
  simp only [Submodule.mkQ_apply]
  rw [Submodule.quotEquivOfEq_mk]
  change (Submodule.quotEquivOfEq _ _ _ (quotientLeftMap p₂ p₁ hp₂
    (Submodule.Quotient.mk m))) = _
  have h2 : quotientLeftMap p₂ p₁ hp₂ (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (p₂ m) := by
    rw [quotientLeftMap, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
    exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ m
  rw [h2, Submodule.quotEquivOfEq_mk]

private noncomputable def prodLeftQuotientMap (hp₂ : Function.Surjective p₂) :
    (M₁ ⧸ congruenceSubmoduleLeft p₁ p₂) ≃ₗ[R] ((M₁ × M₂) ⧸ LinearMap.range (p₁.prod p₂)) :=
  let g : M₁ →ₗ[R] (M₁ × M₂) := LinearMap.inl R M₁ M₂
  let q : M₁ →ₗ[R] ((M₁ × M₂) ⧸ LinearMap.range (p₁.prod p₂)) :=
    (LinearMap.range (p₁.prod p₂)).mkQ.comp g
  have hker : LinearMap.ker q = congruenceSubmoduleLeft p₁ p₂ := by
    ext x₁
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, mem_congruenceSubmoduleLeft_iff]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, congrArg Prod.snd hm, congrArg Prod.fst hm⟩
    · rintro ⟨m, hm2, hm1⟩
      exact ⟨m, Prod.ext hm1 hm2⟩
  have hsurj : Function.Surjective q := by
    intro z
    induction z using Submodule.Quotient.induction_on with | _ p =>
    obtain ⟨m, hm⟩ := hp₂ p.2
    refine ⟨p.1 - p₁ m, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-m, ?_⟩
    ext <;> simp [g, map_neg, hm]
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hsurj)

private noncomputable def prodRightQuotientMap (hp₁ : Function.Surjective p₁) :
    (M₂ ⧸ congruenceSubmoduleRight p₁ p₂) ≃ₗ[R] ((M₁ × M₂) ⧸ LinearMap.range (p₁.prod p₂)) :=
  let g : M₂ →ₗ[R] (M₁ × M₂) := LinearMap.inr R M₁ M₂
  let q : M₂ →ₗ[R] ((M₁ × M₂) ⧸ LinearMap.range (p₁.prod p₂)) :=
    (LinearMap.range (p₁.prod p₂)).mkQ.comp g
  have hker : LinearMap.ker q = congruenceSubmoduleRight p₁ p₂ := by
    ext x₂
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, mem_congruenceSubmoduleRight_iff]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, congrArg Prod.fst hm, congrArg Prod.snd hm⟩
    · rintro ⟨m, hm1, hm2⟩
      exact ⟨m, Prod.ext hm1 hm2⟩
  have hsurj : Function.Surjective q := by
    intro z
    induction z using Submodule.Quotient.induction_on with | _ p =>
    obtain ⟨m, hm⟩ := hp₁ p.1
    refine ⟨p.2 - p₂ m, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-m, ?_⟩
    ext <;> simp [g, map_neg, hm]
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hsurj)

/-- **Congruence module quotient identification (left)**:
`((M₁ × M₂) ⧸ range(p₁, p₂)) ≃ₗ[R] (M₁ ⧸ p₁(ker p₂))` whenever `p₂` is surjective. -/
noncomputable def congruenceModuleProdEquivLeft (hp₂ : Function.Surjective p₂) :
    ((M₁ × M₂) ⧸ LinearMap.range (p₁.prod p₂)) ≃ₗ[R] (M₁ ⧸ congruenceSubmoduleLeft p₁ p₂) :=
  (prodLeftQuotientMap p₁ p₂ hp₂).symm

/-- **Congruence module quotient identification (right)**:
`((M₁ × M₂) ⧸ range(p₁, p₂)) ≃ₗ[R] (M₂ ⧸ p₂(ker p₁))` whenever `p₁` is surjective. -/
noncomputable def congruenceModuleProdEquivRight (hp₁ : Function.Surjective p₁) :
    ((M₁ × M₂) ⧸ LinearMap.range (p₁.prod p₂)) ≃ₗ[R] (M₂ ⧸ congruenceSubmoduleRight p₁ p₂) :=
  (prodRightQuotientMap p₁ p₂ hp₁).symm

@[simp]
theorem congruenceModuleProdEquivLeft_symm_mk (hp₂ : Function.Surjective p₂) (x₁ : M₁) :
    (congruenceModuleProdEquivLeft p₁ p₂ hp₂).symm (Submodule.Quotient.mk x₁) =
      Submodule.Quotient.mk (x₁, 0) := by
  rw [congruenceModuleProdEquivLeft, LinearEquiv.symm_symm, prodLeftQuotientMap,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x₁

@[simp]
theorem congruenceModuleProdEquivRight_symm_mk (hp₁ : Function.Surjective p₁) (x₂ : M₂) :
    (congruenceModuleProdEquivRight p₁ p₂ hp₁).symm (Submodule.Quotient.mk x₂) =
      Submodule.Quotient.mk (0, x₂) := by
  rw [congruenceModuleProdEquivRight, LinearEquiv.symm_symm, prodRightQuotientMap,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x₂

@[simp]
theorem congruenceModuleProdEquivLeft_mk (hp₂ : Function.Surjective p₂) (x₁ : M₁) :
    congruenceModuleProdEquivLeft p₁ p₂ hp₂ (Submodule.Quotient.mk (x₁, 0)) =
      Submodule.Quotient.mk x₁ := by
  rw [← congruenceModuleProdEquivLeft_symm_mk p₁ p₂ hp₂ x₁]
  exact (congruenceModuleProdEquivLeft p₁ p₂ hp₂).apply_symm_apply _

@[simp]
theorem congruenceModuleProdEquivRight_mk (hp₁ : Function.Surjective p₁) (x₂ : M₂) :
    congruenceModuleProdEquivRight p₁ p₂ hp₁ (Submodule.Quotient.mk (0, x₂)) =
      Submodule.Quotient.mk x₂ := by
  rw [← congruenceModuleProdEquivRight_symm_mk p₁ p₂ hp₁ x₂]
  exact (congruenceModuleProdEquivRight p₁ p₂ hp₁).apply_symm_apply _

/-- Kernel-to-congruence equivalence `ker p₂ ≃ₗ[R] p₁(ker p₂)` when `(p₁, p₂)` is injective. -/
noncomputable def kerCongruenceLinearEquivLeft (hinj : Function.Injective (p₁.prod p₂)) :
    LinearMap.ker p₂ ≃ₗ[R] congruenceSubmoduleLeft p₁ p₂ :=
  LinearEquiv.ofBijective
    ({ toFun := fun m ↦ ⟨p₁ m.1, Submodule.mem_map_of_mem m.2⟩
       map_add' := fun _a _b ↦ Subtype.ext (map_add p₁ _ _)
       map_smul' := fun r a ↦ Subtype.ext (map_smul p₁ r a.1) } :
      LinearMap.ker p₂ →ₗ[R] congruenceSubmoduleLeft p₁ p₂)
    ⟨fun a b hab ↦ Subtype.ext (hinj (Prod.ext
      (congrArg Subtype.val hab) (by simp [LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2]))),
      fun ⟨_, hx₁⟩ ↦ by
        obtain ⟨m, hm2, hm1⟩ := (mem_congruenceSubmoduleLeft_iff p₁ p₂).mp hx₁
        exact ⟨⟨m, hm2⟩, Subtype.ext hm1⟩⟩

@[simp]
theorem kerCongruenceLinearEquivLeft_apply (hinj : Function.Injective (p₁.prod p₂))
    (m : LinearMap.ker p₂) :
    (kerCongruenceLinearEquivLeft p₁ p₂ hinj m : M₁) = p₁ m.1 := by
  rw [kerCongruenceLinearEquivLeft]
  rfl

/-- Kernel-to-congruence equivalence `ker p₁ ≃ₗ[R] p₂(ker p₁)` when `(p₁, p₂)` is injective. -/
noncomputable def kerCongruenceLinearEquivRight (hinj : Function.Injective (p₁.prod p₂)) :
    LinearMap.ker p₁ ≃ₗ[R] congruenceSubmoduleRight p₁ p₂ :=
  kerCongruenceLinearEquivLeft p₂ p₁ fun _ _ h ↦ hinj (Prod.ext (congrArg Prod.snd h)
    (congrArg Prod.fst h))

@[simp]
theorem kerCongruenceLinearEquivRight_apply (hinj : Function.Injective (p₁.prod p₂))
    (m : LinearMap.ker p₁) :
    (kerCongruenceLinearEquivRight p₁ p₂ hinj m : M₂) = p₂ m.1 := by
  rw [kerCongruenceLinearEquivRight]
  exact kerCongruenceLinearEquivLeft_apply p₂ p₁ _ m

end CongruenceModulePushout

/-! ### 4. Concrete `[Nontrivial]` witness over `ℤ` -/

section Witness

/-- Concrete `ℤ`-module congruence submodule `{(x, y) ∈ ℤ × ℤ | m ∣ x - y}`. -/
def intCongruenceSubmodule (m : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {x : ℤ × ℤ | m ∣ x.1 - x.2}
  add_mem' {a b} ha hb := by
    rcases ha with ⟨u, hu⟩
    rcases hb with ⟨v, hv⟩
    exact ⟨u + v, by dsimp; linear_combination hu + hv⟩
  zero_mem' := by simp
  smul_mem' r {a} ha := by
    rcases ha with ⟨u, hu⟩
    exact ⟨r * u, by dsimp; linear_combination r * hu⟩

@[simp, grind =]
theorem mem_intCongruenceSubmodule_iff (m : ℤ) {x : ℤ × ℤ} :
    x ∈ intCongruenceSubmodule m ↔ m ∣ x.1 - x.2 := by
  change x ∈ (intCongruenceSubmodule m : Set (ℤ × ℤ)) ↔ _
  rw [intCongruenceSubmodule]
  rfl

/-- Concrete fiber-product congruence subring `{(x, y) ∈ ℤ × ℤ | m ∣ x - y}`. -/
def intCongruenceFiberSubring (m : ℤ) : Subring (ℤ × ℤ) where
  carrier := {x : ℤ × ℤ | m ∣ x.1 - x.2}
  mul_mem' {a b} := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
    ⟨u * b.1 + a.2 * v, by dsimp; linear_combination b.1 * hu + a.2 * hv⟩
  one_mem' := by simp
  add_mem' {a b} := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by dsimp; linear_combination hu + hv⟩
  zero_mem' := by simp
  neg_mem' {a} := fun ⟨u, hu⟩ ↦ ⟨-u, by dsimp; linear_combination -hu⟩

@[simp, grind =]
theorem mem_intCongruenceFiberSubring_iff (m : ℤ) {x : ℤ × ℤ} :
    x ∈ intCongruenceFiberSubring m ↔ m ∣ x.1 - x.2 := by
  change x ∈ (intCongruenceFiberSubring m : Set (ℤ × ℤ)) ↔ _
  rw [intCongruenceFiberSubring]
  rfl

/-- **Non-vacuity witness** for Eisenstein pushouts, Hida duality pairing, and module congruence
quotients: for every prime `p`, over `T = intCongruenceFiberSubring p` with projections
`π₁, π₂ : T →ₐ[ℤ] ℤ` and `M = intCongruenceSubmodule p ⊆ ℤ × ℤ`:
1. `ℤ ⧸ cuspidalEisensteinIdeal π₂ π₁` is nontrivial and isomorphic as a `ℤ`-algebra to
   `ℤ ⧸ heckeCongruenceIdeal π₂ π₁` via `eisensteinQuotientAlgEquiv`;
2. `((ℤ × ℤ) ⧸ LinearMap.range (p₁.prod p₂))` is nontrivial and isomorphic to
   `ℤ ⧸ congruenceSubmoduleLeft p₁ p₂` via `congruenceModuleProdEquivLeft`;
3. for the `T`-module `T` itself with functionals `π₁.toLinearMap` and `π₂.toLinearMap`,
   `heckePairing π₁.toLinearMap 1 = π₁` and `heckePairing π₂.toLinearMap 1 = π₂`. -/
theorem congruenceDuality_int_witness (p : ℕ) [Fact p.Prime] :
    let T := intCongruenceFiberSubring (p : ℤ)
    let π₁ : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.fst ℤ ℤ).comp T.subtype, commutes' :=
      fun _ ↦ rfl }
    let π₂ : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.snd ℤ ℤ).comp T.subtype, commutes' :=
      fun _ ↦ rfl }
    let M := intCongruenceSubmodule (p : ℤ)
    let p₁ : M →ₗ[ℤ] ℤ := (LinearMap.fst ℤ ℤ ℤ).comp M.subtype
    let p₂ : M →ₗ[ℤ] ℤ := (LinearMap.snd ℤ ℤ ℤ).comp M.subtype
    Nontrivial (ℤ ⧸ cuspidalEisensteinIdeal π₂ π₁) ∧
      Nonempty ((ℤ ⧸ cuspidalEisensteinIdeal π₂ π₁) ≃ₐ[ℤ]
        (ℤ ⧸ heckeCongruenceIdeal π₂ π₁)) ∧
      Nontrivial ((ℤ × ℤ) ⧸ LinearMap.range (p₁.prod p₂)) ∧
      Nonempty (((ℤ × ℤ) ⧸ LinearMap.range (p₁.prod p₂)) ≃ₗ[ℤ]
        (ℤ ⧸ congruenceSubmoduleLeft p₁ p₂)) ∧
      cuspidalEisensteinIdeal π₂ π₁ = Ideal.span {(p : ℤ)} ∧
      congruenceSubmoduleLeft p₁ p₂ = Ideal.span {(p : ℤ)} ∧
      (∀ t : T, heckePairing (M := T) π₁.toLinearMap (1 : T) t = π₁ t) ∧
      (∀ t : T, heckePairing (M := T) π₂.toLinearMap (1 : T) t = π₂ t) := by
  dsimp only
  let T := intCongruenceFiberSubring (p : ℤ)
  let π₁ : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.fst ℤ ℤ).comp T.subtype, commutes' := fun _ ↦ rfl }
  let π₂ : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.snd ℤ ℤ).comp T.subtype, commutes' := fun _ ↦ rfl }
  let M := intCongruenceSubmodule (p : ℤ)
  let p₁ : M →ₗ[ℤ] ℤ := (LinearMap.fst ℤ ℤ ℤ).comp M.subtype
  let p₂ : M →ₗ[ℤ] ℤ := (LinearMap.snd ℤ ℤ ℤ).comp M.subtype
  have hπ₂ : Function.Surjective π₂ :=
    fun a ↦ ⟨⟨(a, a), by simp [T, intCongruenceFiberSubring]⟩, rfl⟩
  have hp₂ : Function.Surjective p₂ := fun a ↦ ⟨⟨(a, a), by simp [M, intCongruenceSubmodule]⟩, rfl⟩
  have hI_eis : cuspidalEisensteinIdeal π₂ π₁ = Ideal.span {(p : ℤ)} := by
    ext a
    rw [mem_cuspidalEisensteinIdeal_iff π₂ hπ₂ π₁, Ideal.mem_span_singleton]
    refine ⟨fun ⟨⟨⟨x, y⟩, hxy⟩, hx, hy⟩ ↦ ?_,
      fun ha ↦ ⟨⟨(0, a), by simpa [T, intCongruenceFiberSubring, dvd_neg] using ha⟩, rfl, rfl⟩⟩
    change x = 0 at hx
    change y = a at hy
    subst hx hy
    simpa [T, intCongruenceFiberSubring, dvd_neg] using hxy
  have hI_mod : congruenceSubmoduleLeft p₁ p₂ = Ideal.span {(p : ℤ)} := by
    ext a
    rw [mem_congruenceSubmoduleLeft_iff, Ideal.mem_span_singleton]
    refine ⟨fun ⟨⟨⟨x, y⟩, hxy⟩, hy, hx⟩ ↦ ?_,
      fun ha ↦ ⟨⟨(a, 0), by simpa [M, intCongruenceSubmodule] using ha⟩, rfl, rfl⟩⟩
    change y = 0 at hy
    change x = a at hx
    subst hy hx
    simpa [M, intCongruenceSubmodule] using hxy
  have hnt_zmod : Nontrivial (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
        (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop)))
  let e_alg := eisensteinQuotientAlgEquiv π₂ hπ₂ π₁
  let e_mod := congruenceModuleProdEquivLeft p₁ p₂ hp₂
  let e_zmod : (ℤ ⧸ cuspidalEisensteinIdeal π₂ π₁) ≃+* (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Ideal.quotEquivOfEq hI_eis
  have hnt_eis : Nontrivial (ℤ ⧸ cuspidalEisensteinIdeal π₂ π₁) :=
    @Equiv.nontrivial _ _ e_zmod.toEquiv hnt_zmod
  let e_mod_zmod : (ℤ ⧸ congruenceSubmoduleLeft p₁ p₂) ≃ₗ[ℤ] (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Submodule.quotEquivOfEq _ _ hI_mod
  have hnt_prod : Nontrivial ((ℤ × ℤ) ⧸ LinearMap.range (p₁.prod p₂)) :=
    @Equiv.nontrivial _ _ (e_mod.trans e_mod_zmod).toEquiv hnt_zmod
  refine ⟨hnt_eis, ⟨e_alg⟩, hnt_prod, ⟨e_mod⟩, hI_eis, hI_mod, ?_, ?_⟩
  · intro t
    rw [heckePairing_apply, smul_eq_mul, mul_one]
    rfl
  · intro t
    rw [heckePairing_apply, smul_eq_mul, mul_one]
    rfl

end Witness

section CongruenceSplitAlgebra

/-- Split congruence ring `R[ε] / (ε² - ϖ ε)`, modeling pairs `(a, a + ϖ c)` in `R × R`. -/
@[ext]
structure CongruenceSplitRing (R : Type*) (ϖ : R) where
  /-- Eisenstein component `a`. -/
  fst : R
  /-- Difference quotient `c` representing `(a + ϖ c - a) / ϖ`. -/
  diff : R

instance {R : Type*} [Zero R] (ϖ : R) : Zero (CongruenceSplitRing R ϖ) := ⟨⟨0, 0⟩⟩

instance {R : Type*} [One R] [Zero R] (ϖ : R) : One (CongruenceSplitRing R ϖ) := ⟨⟨1, 0⟩⟩

instance {R : Type*} [Add R] (ϖ : R) : Add (CongruenceSplitRing R ϖ) :=
  ⟨fun a b ↦ ⟨a.fst + b.fst, a.diff + b.diff⟩⟩

instance {R : Type*} [Neg R] (ϖ : R) : Neg (CongruenceSplitRing R ϖ) :=
  ⟨fun a ↦ ⟨-a.fst, -a.diff⟩⟩

instance {R : Type*} [Sub R] (ϖ : R) : Sub (CongruenceSplitRing R ϖ) :=
  ⟨fun a b ↦ ⟨a.fst - b.fst, a.diff - b.diff⟩⟩

instance {R : Type*} [Mul R] [Add R] (ϖ : R) : Mul (CongruenceSplitRing R ϖ) :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, a.fst * b.diff + a.diff * b.fst + ϖ * a.diff * b.diff⟩⟩

instance {R : Type*} [SMul R R] (ϖ : R) : SMul R (CongruenceSplitRing R ϖ) :=
  ⟨fun r a ↦ ⟨r • a.fst, r • a.diff⟩⟩

@[simp] theorem congruenceSplit_zero_fst {R : Type*} [Zero R] (ϖ : R) :
    (0 : CongruenceSplitRing R ϖ).fst = 0 := rfl

@[simp] theorem congruenceSplit_zero_diff {R : Type*} [Zero R] (ϖ : R) :
    (0 : CongruenceSplitRing R ϖ).diff = 0 := rfl

@[simp] theorem congruenceSplit_one_fst {R : Type*} [One R] [Zero R] (ϖ : R) :
    (1 : CongruenceSplitRing R ϖ).fst = 1 := rfl

@[simp] theorem congruenceSplit_one_diff {R : Type*} [One R] [Zero R] (ϖ : R) :
    (1 : CongruenceSplitRing R ϖ).diff = 0 := rfl

@[simp] theorem congruenceSplit_add_fst {R : Type*} [Add R] (ϖ : R)
    (a b : CongruenceSplitRing R ϖ) : (a + b).fst = a.fst + b.fst := rfl

@[simp] theorem congruenceSplit_add_diff {R : Type*} [Add R] (ϖ : R)
    (a b : CongruenceSplitRing R ϖ) : (a + b).diff = a.diff + b.diff := rfl

@[simp] theorem congruenceSplit_neg_fst {R : Type*} [Neg R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) : (-a).fst = -a.fst := rfl

@[simp] theorem congruenceSplit_neg_diff {R : Type*} [Neg R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) : (-a).diff = -a.diff := rfl

@[simp] theorem congruenceSplit_sub_fst {R : Type*} [Sub R] (ϖ : R)
    (a b : CongruenceSplitRing R ϖ) : (a - b).fst = a.fst - b.fst := rfl

@[simp] theorem congruenceSplit_sub_diff {R : Type*} [Sub R] (ϖ : R)
    (a b : CongruenceSplitRing R ϖ) : (a - b).diff = a.diff - b.diff := rfl

@[simp] theorem congruenceSplit_mul_fst {R : Type*} [Mul R] [Add R] (ϖ : R)
    (a b : CongruenceSplitRing R ϖ) : (a * b).fst = a.fst * b.fst := rfl

@[simp] theorem congruenceSplit_mul_diff {R : Type*} [Mul R] [Add R] (ϖ : R)
    (a b : CongruenceSplitRing R ϖ) :
    (a * b).diff = a.fst * b.diff + a.diff * b.fst + ϖ * a.diff * b.diff := rfl

@[simp] theorem congruenceSplit_smul_fst {R : Type*} [SMul R R] (ϖ : R)
    (r : R) (a : CongruenceSplitRing R ϖ) : (r • a).fst = r • a.fst := rfl

@[simp] theorem congruenceSplit_smul_diff {R : Type*} [SMul R R] (ϖ : R)
    (r : R) (a : CongruenceSplitRing R ϖ) : (r • a).diff = r • a.diff := rfl

instance {R : Type*} [CommRing R] (ϖ : R) : CommRing (CongruenceSplitRing R ϖ) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n a := ⟨n • a.fst, n • a.diff⟩
  nsmul_zero a := CongruenceSplitRing.ext (zero_nsmul a.fst) (zero_nsmul a.diff)
  nsmul_succ n a :=
    CongruenceSplitRing.ext (AddMonoid.nsmul_succ n a.fst) (AddMonoid.nsmul_succ n a.diff)
  zsmul z a := ⟨z • a.fst, z • a.diff⟩
  zsmul_zero' a := CongruenceSplitRing.ext (zero_zsmul a.fst) (zero_zsmul a.diff)
  zsmul_succ' n a :=
    CongruenceSplitRing.ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.diff)
  zsmul_neg' n a :=
    CongruenceSplitRing.ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.diff)
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  natCast n := ⟨n, 0⟩
  natCast_zero := CongruenceSplitRing.ext Nat.cast_zero rfl
  natCast_succ n := CongruenceSplitRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := CongruenceSplitRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := CongruenceSplitRing.ext (Int.cast_negSucc n) neg_zero.symm
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

@[simp] theorem congruenceSplit_natCast_fst {R : Type*} [CommRing R] (ϖ : R) (n : ℕ) :
    (n : CongruenceSplitRing R ϖ).fst = n := rfl

@[simp] theorem congruenceSplit_natCast_diff {R : Type*} [CommRing R] (ϖ : R) (n : ℕ) :
    (n : CongruenceSplitRing R ϖ).diff = 0 := rfl

@[simp] theorem congruenceSplit_intCast_fst {R : Type*} [CommRing R] (ϖ : R) (z : ℤ) :
    (z : CongruenceSplitRing R ϖ).fst = z := rfl

@[simp] theorem congruenceSplit_intCast_diff {R : Type*} [CommRing R] (ϖ : R) (z : ℤ) :
    (z : CongruenceSplitRing R ϖ).diff = 0 := rfl

instance {R : Type*} [CommRing R] (ϖ : R) : Algebra R (CongruenceSplitRing R ϖ) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp }
  commutes' r a := by ext <;> simp <;> ring
  smul_def' r a := by ext <;> simp

@[simp] theorem congruenceSplit_algebraMap_fst {R : Type*} [CommRing R] (ϖ r : R) :
    (algebraMap R (CongruenceSplitRing R ϖ) r).fst = r := rfl

@[simp] theorem congruenceSplit_algebraMap_diff {R : Type*} [CommRing R] (ϖ r : R) :
    (algebraMap R (CongruenceSplitRing R ϖ) r).diff = 0 := rfl

/-- First projection `a ↦ a.fst` from `CongruenceSplitRing R ϖ` to `R`. -/
@[expose]
def congruenceSplitFstAlgHom {R : Type*} [CommRing R] (ϖ : R) :
    CongruenceSplitRing R ϖ →ₐ[R] R where
  toFun a := a.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem congruenceSplitFstAlgHom_apply {R : Type*} [CommRing R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) : congruenceSplitFstAlgHom ϖ a = a.fst :=
  rfl

/-- Second projection `a ↦ a.fst + ϖ * a.diff` from `CongruenceSplitRing R ϖ` to `R`. -/
@[expose]
def congruenceSplitSndAlgHom {R : Type*} [CommRing R] (ϖ : R) :
    CongruenceSplitRing R ϖ →ₐ[R] R where
  toFun a := a.fst + ϖ * a.diff
  map_one' := by simp
  map_mul' a b := by simp; ring
  map_zero' := by simp
  map_add' a b := by simp; ring
  commutes' r := by simp [algebraMap]

@[simp]
theorem congruenceSplitSndAlgHom_apply {R : Type*} [CommRing R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) :
    congruenceSplitSndAlgHom ϖ a = a.fst + ϖ * a.diff :=
  rfl

end CongruenceSplitAlgebra

end HidaOrdinary
