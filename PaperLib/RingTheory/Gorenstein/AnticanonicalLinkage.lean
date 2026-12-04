module

public import PaperLib.RingTheory.CohenMacaulay.PerfectModule
public import PaperLib.RingTheory.Gorenstein.CanonicalModule
public import PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence
public import PaperLib.RingTheory.Gorenstein.ColonDuality
public import PaperLib.RingTheory.Gorenstein.Linkage
public import PaperLib.RingTheory.Gorenstein.MappingConeLinkage
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Length

/-!
# Anticanonical Linkage, Canonical Modules of Quotients, and Bilinkage

This module develops the canonical-module characterization of Artinian Gorenstein quotients
(Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Theorem 21.23) together
with algebraic bilinkage of ideals modulo Gorenstein ideals:

1. **Colon-ideal canonical module and Gorenstein quotient theorem**:
   - `Ideal.quotientHomEquivBotColon`: the canonical `A`-linear isomorphism
     `((A ⧸ I) →ₗ[A] A) ≃ₗ[A] (⊥ : Ideal A).colon I` sending `φ ↦ ⟨φ (Ideal.Quotient.mk I 1), ...⟩`.
   - `Module.isCanonicalModule_torsionBySet_of_isGorensteinArtin` and
     `Module.isCanonicalModule_matlisDual_quotient_of_isGorensteinArtin`: for a local Artinian
     Gorenstein ring `A` and local quotient `A ⧸ I`, `Submodule.torsionBySet A A I` (which equals
     `(⊥ : Ideal A).colon I`) and `TauCeti.MatlisDual A A (A ⧸ I)` are canonical modules of
     `A ⧸ I`.
   - `IsLocalRing.isGorensteinArtin_quotient_iff_nonempty_linearEquiv_torsionBySet` and
     `IsLocalRing.isGorensteinArtin_quotient_iff_exists_bot_colon_span_singleton`:
     `A ⧸ I` is Artinian Gorenstein if and only if `(A ⧸ I) ≃ₗ[A ⧸ I] Submodule.torsionBySet A A I`,
     if and only if `I = (⊥ : Ideal A).colon (Ideal.span {u})` for some nonzero `u : A`.
2. **Algebraic bilinkage (`Ideal.IsBilinkedMod`)**:
   - `Ideal.IsBilinkedMod G₁ G₂ J₁ J₂`: two-step algebraic linkage `∃ K, G₁.IsLinkedMod J₁ K ∧
     G₂.IsLinkedMod K J₂`, with `_def`, `_iff`, `.refl_of_isLinkedMod`, `.symm`, `.trans`, `.map`,
     `RingEquiv.isBilinkedMod_map_iff`, and quotient-length conservation
     `Module.length R (R ⧸ J₁) + Module.length R (R ⧸ G₂) =
     Module.length R (R ⧸ J₂) + Module.length R (R ⧸ G₁)` when `R ⧸ G₁` and `R ⧸ G₂` are Artinian
     Gorenstein local rings.
3. **Concrete 0-axiom positive and negative witnesses**:
   - Positive witnesses on `ZMod 4` and `DualNumber ℚ`, and negative witnesses on `ZMod 4`,
     `DualNumber ℚ`, `TrivSqZeroExt ℚ (ℚ × ℚ)`, and general nontrivial rings.
-/

public section

/-! ### 1. Colon-Ideal Canonical Module and Gorenstein Quotient Theorem -/

section QuotientCanonicalModule

/-- Canonical `A`-linear isomorphism `((A ⧸ I) →ₗ[A] A) ≃ₗ[A] (⊥ : Ideal A).colon I` sending
`φ` to `φ (Ideal.Quotient.mk I 1)`. -/
@[expose] def Ideal.quotientHomEquivBotColon {A : Type*} [CommRing A] (I : Ideal A) :
    ((A ⧸ I) →ₗ[A] A) ≃ₗ[A] (⊥ : Ideal A).colon I where
  toFun φ := ⟨φ (Ideal.Quotient.mk I 1), Submodule.mem_colon.mpr fun a ha ↦ by
    rw [Submodule.mem_bot, smul_eq_mul, mul_comm, ← smul_eq_mul, ← φ.map_smul,
      Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right 1 ha), map_zero]⟩
  invFun x := Submodule.liftQ I (LinearMap.mulRight A x.1) fun a ha ↦ by
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply]
    exact mul_comm a x.1 ▸ (Submodule.mem_bot (R := A)).mp (Submodule.mem_colon.mp x.2 a ha)
  left_inv φ := LinearMap.ext fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
    rw [Submodule.liftQ_apply, LinearMap.mulRight_apply]
    change r * φ (Ideal.Quotient.mk I 1) = φ (Ideal.Quotient.mk I r)
    rw [← smul_eq_mul, ← φ.map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      ← map_mul, mul_one]
  right_inv x := Subtype.ext (by
    change Submodule.liftQ I (LinearMap.mulRight A x.1) _ (Submodule.Quotient.mk 1) = x.1
    rw [Submodule.liftQ_apply, LinearMap.mulRight_apply, one_mul])
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Definitional formula for `Ideal.quotientHomEquivBotColon`. -/
theorem Ideal.quotientHomEquivBotColon_def {A : Type*} [CommRing A] (I : Ideal A) :
    Ideal.quotientHomEquivBotColon I =
      { toFun := fun φ ↦ ⟨φ (Ideal.Quotient.mk I 1), Submodule.mem_colon.mpr fun a ha ↦ by
          rw [Submodule.mem_bot, smul_eq_mul, mul_comm, ← smul_eq_mul, ← φ.map_smul,
            Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
            Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right 1 ha), map_zero]⟩
        invFun := fun x ↦ Submodule.liftQ I (LinearMap.mulRight A x.1) fun a ha ↦ by
          rw [LinearMap.mem_ker, LinearMap.mulRight_apply]
          exact mul_comm a x.1 ▸ (Submodule.mem_bot (R := A)).mp (Submodule.mem_colon.mp x.2 a ha)
        left_inv := fun φ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
          rw [Submodule.liftQ_apply, LinearMap.mulRight_apply]
          change r * φ (Ideal.Quotient.mk I 1) = φ (Ideal.Quotient.mk I r)
          rw [← smul_eq_mul, ← φ.map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
            ← map_mul, mul_one]
        right_inv := fun x ↦ Subtype.ext (by
          change Submodule.liftQ I (LinearMap.mulRight A x.1) _ (Submodule.Quotient.mk 1) = x.1
          rw [Submodule.liftQ_apply, LinearMap.mulRight_apply, one_mul])
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl } := rfl

/-- Forward application of `Ideal.quotientHomEquivBotColon`. -/
@[simp, grind =]
theorem Ideal.quotientHomEquivBotColon_apply {A : Type*} [CommRing A] (I : Ideal A)
    (φ : (A ⧸ I) →ₗ[A] A) :
    (Ideal.quotientHomEquivBotColon I φ : A) = φ (Ideal.Quotient.mk I 1) := rfl

/-- Inverse application of `Ideal.quotientHomEquivBotColon` on a residue class
`Ideal.Quotient.mk I r`. -/
@[simp, grind =]
theorem Ideal.quotientHomEquivBotColon_symm_apply {A : Type*} [CommRing A] (I : Ideal A)
    (x : (⊥ : Ideal A).colon I) (r : A) :
    (Ideal.quotientHomEquivBotColon I).symm x (Ideal.Quotient.mk I r) = r * x.1 := by
  change Submodule.liftQ I (LinearMap.mulRight A x.1) _ (Submodule.Quotient.mk r) = r * x.1
  rw [Submodule.liftQ_apply, LinearMap.mulRight_apply]

/-- Over an Artinian Gorenstein local ring `A`, for any ideal `I` such that `A ⧸ I` is local,
`Submodule.torsionBySet A A I` (which equals `(⊥ : Ideal A).colon I`) is a canonical module of
`A ⧸ I`. -/
theorem Module.isCanonicalModule_torsionBySet_of_isGorensteinArtin {A : Type*} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A] (hGA : IsLocalRing.IsGorensteinArtin A)
    (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    Module.IsCanonicalModule (A ⧸ I) (Submodule.torsionBySet A A I) :=
  ((IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin A).mpr
    hGA).torsionBySet_of_quotient I

/-- Over an Artinian Gorenstein local ring `A`, for any ideal `I` such that `A ⧸ I` is local,
`TauCeti.MatlisDual A A (A ⧸ I)` is a canonical module of `A ⧸ I`. -/
theorem Module.isCanonicalModule_matlisDual_quotient_of_isGorensteinArtin {A : Type*} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A] (hGA : IsLocalRing.IsGorensteinArtin A)
    (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    Module.IsCanonicalModule (A ⧸ I) (TauCeti.MatlisDual A A (A ⧸ I)) :=
  ((IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin A).mpr
    hGA).matlisDual_of_surjective (S := A ⧸ I) Ideal.Quotient.mk_surjective

/-- Over an Artinian Gorenstein local ring `A`, a local quotient `A ⧸ I` is Artinian Gorenstein if
and only if `A ⧸ I` is `(A ⧸ I)`-linearly isomorphic to its canonical module
`Submodule.torsionBySet A A I`. -/
theorem IsLocalRing.isGorensteinArtin_quotient_iff_nonempty_linearEquiv_torsionBySet
    {A : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (hGA : IsLocalRing.IsGorensteinArtin A) (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    IsLocalRing.IsGorensteinArtin (A ⧸ I) ↔
      Nonempty ((A ⧸ I) ≃ₗ[A ⧸ I] Submodule.torsionBySet A A I) := by
  have hArt : IsArtinianRing (A ⧸ I) :=
    isArtinian_of_tower A (isArtinian_of_surjective A (Ideal.Quotient.mkₐ A I).toLinearMap
      Ideal.Quotient.mk_surjective)
  have hCan : Module.IsCanonicalModule (A ⧸ I) (Submodule.torsionBySet A A I) :=
    Module.isCanonicalModule_torsionBySet_of_isGorensteinArtin hGA I
  rw [← IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin (A ⧸ I)]
  exact ⟨fun hSelf ↦ hSelf.nonempty_linearEquiv hCan, fun ⟨e⟩ ↦ hCan.of_linearEquiv e.symm⟩

private lemma nonempty_linearEquiv_torsionBySet_iff_exists_bot_colon_span_singleton
    {A : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (hGA : IsLocalRing.IsGorensteinArtin A) (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    Nonempty ((A ⧸ I) ≃ₗ[A ⧸ I] Submodule.torsionBySet A A I) ↔
      ∃ u : A, u ≠ 0 ∧ I = (⊥ : Ideal A).colon (Ideal.span ({u} : Set A)) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨(e 1 : A), fun h0 ↦ ?_, ?_⟩
    · have h1 : (1 : A ⧸ I) = 0 := e.map_eq_zero_iff.mp (Subtype.ext h0)
      exact one_ne_zero h1
    · ext r
      rw [Submodule.mem_colon]
      simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Submodule.mem_bot, smul_eq_mul]
      have hre_iff : r * (e 1 : A) = 0 ↔ r ∈ I := by
        have h1 : (e (Ideal.Quotient.mk I r) : A) = r * (e 1 : A) := by
          have hsmul : Ideal.Quotient.mk I r • (1 : A ⧸ I) = Ideal.Quotient.mk I r := by
            rw [smul_eq_mul, mul_one]
          conv_lhs => rw [← hsmul, e.map_smul]
          simp [← Ideal.Quotient.algebraMap_eq, smul_eq_mul]
        rw [← h1, ← Ideal.Quotient.eq_zero_iff_mem, ← e.map_eq_zero_iff, Subtype.ext_iff]
        rfl
      constructor
      · rintro hr x ⟨a, rfl⟩
        rw [← mul_assoc, hre_iff.mpr hr, zero_mul]
      · intro hcol
        exact hre_iff.mp (hcol (e 1 : A) ⟨1, (mul_one _).symm⟩)
  · rintro ⟨u, hu, hI⟩
    have hu_tor : u ∈ Submodule.torsionBySet A A I := by
      rw [← Ideal.bot_colon_eq_torsionBySet, Submodule.mem_colon]
      intro a ha
      have ha' : a ∈ (⊥ : Ideal A).colon (Ideal.span ({u} : Set A)) := hI ▸ ha
      rw [Submodule.mem_colon] at ha'
      simpa [Ideal.mem_span_singleton, smul_eq_mul, mul_comm] using
        ha' u (Ideal.subset_span (Set.mem_singleton u))
    let uTor : Submodule.torsionBySet A A I := ⟨u, hu_tor⟩
    let f : (A ⧸ I) →ₗ[A ⧸ I] Submodule.torsionBySet A A I :=
      { toFun := fun q ↦ q • uTor
        map_add' := fun q₁ q₂ ↦ add_smul q₁ q₂ uTor
        map_smul' := fun q₁ q₂ ↦ mul_smul q₁ q₂ uTor }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.Quotient.eq_zero_iff_mem, hI, Submodule.mem_colon]
      intro x hx
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨a, rfl⟩
      have h0 : r * u = 0 := by
        have h1 := congrArg Subtype.val hq
        simpa [f, uTor, ← Ideal.Quotient.algebraMap_eq, smul_eq_mul] using h1
      rw [Submodule.mem_bot, smul_eq_mul, ← mul_assoc, h0, zero_mul]
    have hsurj : Function.Surjective f := by
      intro y
      have hy_col : (y : A) ∈ (⊥ : Ideal A).colon ((⊥ : Ideal A).colon (Ideal.span ({u} : Set A)))
        := by
        rw [← hI, Ideal.bot_colon_eq_torsionBySet]
        exact y.2
      rw [hGA.bot_colon_bot_colon_eq_self, Ideal.mem_span_singleton] at hy_col
      obtain ⟨r, hr⟩ := hy_col
      refine ⟨Ideal.Quotient.mk I r, Subtype.ext ?_⟩
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, ← Ideal.Quotient.algebraMap_eq,
        IsScalarTower.algebraMap_smul, SetLike.val_smul, smul_eq_mul, uTor, mul_comm r u, hr]
    exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

/-- **Eisenbud Theorem 21.23 (Gorenstein Quotients via Principal Annihilator Colons and Canonical
Modules)**: over an Artinian Gorenstein local ring `A`, a local quotient `A ⧸ I` is Artinian
Gorenstein if and only if `I = (⊥ : Ideal A).colon (Ideal.span {u})` for some nonzero `u : A`. -/
theorem IsLocalRing.isGorensteinArtin_quotient_iff_exists_bot_colon_span_singleton
    {A : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (hGA : IsLocalRing.IsGorensteinArtin A) (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    IsLocalRing.IsGorensteinArtin (A ⧸ I) ↔
      ∃ u : A, u ≠ 0 ∧ I = (⊥ : Ideal A).colon (Ideal.span ({u} : Set A)) :=
  (IsLocalRing.isGorensteinArtin_quotient_iff_nonempty_linearEquiv_torsionBySet hGA I).trans
    (nonempty_linearEquiv_torsionBySet_iff_exists_bot_colon_span_singleton hGA I)

end QuotientCanonicalModule

/-! ### 2. Algebraic Bilinkage (`Ideal.IsBilinkedMod`) -/

section AlgebraicBilinkage

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Two ideals `J₁, J₂` of a commutative semiring `R` are **algebraically bilinked** via `(G₁, G₂)`
if there exists an intermediate ideal `K` such that `G₁.IsLinkedMod J₁ K` and
`G₂.IsLinkedMod K J₂`. -/
@[expose] def Ideal.IsBilinkedMod (G₁ G₂ J₁ J₂ : Ideal R) : Prop :=
  ∃ K : Ideal R, G₁.IsLinkedMod J₁ K ∧ G₂.IsLinkedMod K J₂

/-- Definitional expansion of `Ideal.IsBilinkedMod`. -/
theorem Ideal.isBilinkedMod_def :
    (Ideal.IsBilinkedMod (R := R)) =
      fun G₁ G₂ J₁ J₂ ↦ ∃ K : Ideal R, G₁.IsLinkedMod J₁ K ∧ G₂.IsLinkedMod K J₂ := rfl

/-- Unfolding characterization of `Ideal.IsBilinkedMod`. -/
@[simp, grind =]
theorem Ideal.isBilinkedMod_iff (G₁ G₂ J₁ J₂ : Ideal R) :
    Ideal.IsBilinkedMod G₁ G₂ J₁ J₂ ↔
      ∃ K : Ideal R, G₁.IsLinkedMod J₁ K ∧ G₂.IsLinkedMod K J₂ := Iff.rfl

/-- Constructor for `Ideal.IsBilinkedMod` from a two-step linkage witness `K`. -/
theorem Ideal.IsBilinkedMod.of_isLinkedMod {G₁ G₂ J₁ J₂ K : Ideal R}
    (h₁ : G₁.IsLinkedMod J₁ K) (h₂ : G₂.IsLinkedMod K J₂) :
    Ideal.IsBilinkedMod G₁ G₂ J₁ J₂ :=
  ⟨K, h₁, h₂⟩

/-- Any ideal `J` participating in `G.IsLinkedMod J K` is bilinked to itself via `(G, G)`. -/
theorem Ideal.IsBilinkedMod.refl_of_isLinkedMod {G J K : Ideal R} (h : G.IsLinkedMod J K) :
    Ideal.IsBilinkedMod G G J J :=
  ⟨K, h, h.symm⟩

/-- Symmetry of algebraic bilinkage: `IsBilinkedMod G₁ G₂ J₁ J₂` implies
`IsBilinkedMod G₂ G₁ J₂ J₁`. -/
theorem Ideal.IsBilinkedMod.symm {G₁ G₂ J₁ J₂ : Ideal R}
    (h : Ideal.IsBilinkedMod G₁ G₂ J₁ J₂) :
    Ideal.IsBilinkedMod G₂ G₁ J₂ J₁ :=
  let ⟨K, h₁, h₂⟩ := h
  ⟨K, h₂.symm, h₁.symm⟩

/-- Transitivity of algebraic bilinkage: `IsBilinkedMod G₁ G₂ J₁ J₂` and
`IsBilinkedMod G₂ G₃ J₂ J₃` imply `IsBilinkedMod G₁ G₃ J₁ J₃`. -/
theorem Ideal.IsBilinkedMod.trans {G₁ G₂ G₃ J₁ J₂ J₃ : Ideal R}
    (h₁ : Ideal.IsBilinkedMod G₁ G₂ J₁ J₂) (h₂ : Ideal.IsBilinkedMod G₂ G₃ J₂ J₃) :
    Ideal.IsBilinkedMod G₁ G₃ J₁ J₃ := by
  obtain ⟨K₁, h1L, h1R⟩ := h₁
  obtain ⟨K₂, h2L, h2R⟩ := h₂
  have hK : K₁ = K₂ := h1R.eq_colon_right.trans h2L.eq_colon_left.symm
  exact ⟨K₁, h1L, hK ▸ h2R⟩

/-- Ring equivalences transport algebraic bilinkage of ideals. -/
theorem Ideal.IsBilinkedMod.map {G₁ G₂ J₁ J₂ : Ideal R}
    (h : Ideal.IsBilinkedMod G₁ G₂ J₁ J₂) (e : R ≃+* S) :
    Ideal.IsBilinkedMod (Ideal.map e G₁) (Ideal.map e G₂)
      (Ideal.map e J₁) (Ideal.map e J₂) :=
  let ⟨K, h₁, h₂⟩ := h
  ⟨Ideal.map e K, h₁.map e, h₂.map e⟩

/-- Algebraic bilinkage is invariant under mapping ideals along a ring equivalence. -/
theorem RingEquiv.isBilinkedMod_map_iff (e : R ≃+* S) {G₁ G₂ J₁ J₂ : Ideal R} :
    Ideal.IsBilinkedMod (Ideal.map e G₁) (Ideal.map e G₂)
        (Ideal.map e J₁) (Ideal.map e J₂) ↔
      Ideal.IsBilinkedMod G₁ G₂ J₁ J₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  have h' := h.map e.symm
  have hmap : ∀ I : Ideal R, Ideal.map e.symm (Ideal.map e I) = I := fun I ↦ by
    ext x
    rw [Ideal.mem_map_iff_of_surjective e.symm e.symm.surjective]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_,
      fun hx ↦ ⟨e x, Ideal.mem_map_of_mem e hx, e.symm_apply_apply x⟩⟩
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective e e.surjective).mp hy
    rwa [← hyx, e.symm_apply_apply]
  rwa [hmap G₁, hmap G₂, hmap J₁, hmap J₂] at h'

end AlgebraicBilinkage

section AlgebraicBilinkageLength

/-- **Quotient-Length Conservation Across Bilinkage**: in a commutative ring `R`, if `J₁` and `J₂`
are bilinked via `(G₁, G₂)` where `R ⧸ G₁` and `R ⧸ G₂` are Artinian Gorenstein local rings, then
`Module.length R (R ⧸ J₁) + Module.length R (R ⧸ G₂) =
Module.length R (R ⧸ J₂) + Module.length R (R ⧸ G₁)`. -/
theorem Ideal.IsBilinkedMod.length_quotient_add_eq {R : Type*} [CommRing R]
    {G₁ G₂ J₁ J₂ : Ideal R}
    [IsLocalRing (R ⧸ G₁)] [IsArtinianRing (R ⧸ G₁)]
    (hG₁ : IsLocalRing.IsGorensteinArtin (R ⧸ G₁))
    [IsLocalRing (R ⧸ G₂)] [IsArtinianRing (R ⧸ G₂)]
    (hG₂ : IsLocalRing.IsGorensteinArtin (R ⧸ G₂))
    (h : Ideal.IsBilinkedMod G₁ G₂ J₁ J₂) :
    Module.length R (R ⧸ J₁) + Module.length R (R ⧸ G₂) =
      Module.length R (R ⧸ J₂) + Module.length R (R ⧸ G₁) := by
  obtain ⟨K, h₁, h₂⟩ := h
  have hl₁ := h₁.length_quotient_add_length_quotient hG₁
  have hl₂ := h₂.length_quotient_add_length_quotient hG₂
  calc Module.length R (R ⧸ J₁) + Module.length R (R ⧸ G₂)
    _ = Module.length R (R ⧸ J₁) +
          (Module.length R (R ⧸ K) + Module.length R (R ⧸ J₂)) := by rw [hl₂]
    _ = (Module.length R (R ⧸ J₁) + Module.length R (R ⧸ K)) +
          Module.length R (R ⧸ J₂) := (add_assoc _ _ _).symm
    _ = Module.length R (R ⧸ G₁) + Module.length R (R ⧸ J₂) := by rw [hl₁]
    _ = Module.length R (R ⧸ J₂) + Module.length R (R ⧸ G₁) := add_comm _ _

/-- When `J₁` and `J₂` are bilinked via the same Artinian Gorenstein local quotient `R ⧸ G`,
their quotients have equal `R`-module length:
`Module.length R (R ⧸ J₁) = Module.length R (R ⧸ J₂)`. -/
theorem Ideal.IsBilinkedMod.length_quotient_eq_of_eq {R : Type*} [CommRing R]
    {G J₁ J₂ : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G))
    (h : Ideal.IsBilinkedMod G G J₁ J₂) :
    Module.length R (R ⧸ J₁) = Module.length R (R ⧸ J₂) := by
  have hadd := h.length_quotient_add_eq hG hG
  have htop : Module.length R (R ⧸ G) ≠ ⊤ :=
    Ideal.length_quotient_ne_top_of_le (le_refl G)
  exact WithTop.add_right_cancel htop hadd

/-- Natural-number form of quotient-length conservation across bilinkage. -/
theorem Ideal.IsBilinkedMod.toNat_length_quotient_add_eq {R : Type*} [CommRing R]
    {G₁ G₂ J₁ J₂ : Ideal R}
    [IsLocalRing (R ⧸ G₁)] [IsArtinianRing (R ⧸ G₁)]
    (hG₁ : IsLocalRing.IsGorensteinArtin (R ⧸ G₁))
    [IsLocalRing (R ⧸ G₂)] [IsArtinianRing (R ⧸ G₂)]
    (hG₂ : IsLocalRing.IsGorensteinArtin (R ⧸ G₂))
    (h : Ideal.IsBilinkedMod G₁ G₂ J₁ J₂) :
    (Module.length R (R ⧸ J₁)).toNat + (Module.length R (R ⧸ G₂)).toNat =
      (Module.length R (R ⧸ J₂)).toNat + (Module.length R (R ⧸ G₁)).toNat := by
  obtain ⟨K, h₁, h₂⟩ := h
  rw [← ENat.toNat_add (Ideal.length_quotient_ne_top_of_le h₁.le_left)
      (Ideal.length_quotient_ne_top_of_le (le_refl G₂)),
    ← ENat.toNat_add (Ideal.length_quotient_ne_top_of_le h₂.le_right)
      (Ideal.length_quotient_ne_top_of_le (le_refl G₁)),
    (Ideal.IsBilinkedMod.of_isLinkedMod h₁ h₂).length_quotient_add_eq hG₁ hG₂]

end AlgebraicBilinkageLength

/-! ### 3. Concrete Positive and Negative Witnesses on `ZMod 4` and `DualNumber ℚ` -/

section Witnesses

open scoped IsLocalRing

private lemma span_two_zmod4_ne_top :
    Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) ≠ ⊤ := by
  intro htop
  have h1 : (1 : ZMod 4) ∈ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) :=
    htop ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  fin_cases a <;> revert ha <;> decide

namespace AnticanonicalLinkageWitnesses

scoped instance instIsLocalRingQuotientSpanTwoZMod4 :
    IsLocalRing (ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) :=
  have : Nontrivial (ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) :=
    Ideal.Quotient.nontrivial_iff.mpr span_two_zmod4_ne_top
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

scoped instance instIsLocalRingQuotientMaximalIdealDualNumberRat :
    IsLocalRing (DualNumber ℚ ⧸ IsLocalRing.maximalIdeal (DualNumber ℚ)) :=
  have : Nontrivial (DualNumber ℚ ⧸ IsLocalRing.maximalIdeal (DualNumber ℚ)) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

end AnticanonicalLinkageWitnesses

open scoped AnticanonicalLinkageWitnesses

/-- Positive witness on `ZMod 4`: `Submodule.torsionBySet (ZMod 4) (ZMod 4) (Ideal.span {2})` is
a canonical module of `ZMod 4 ⧸ Ideal.span {2}`. -/
theorem ZMod.isCanonicalModule_torsionBySet_span_two_zmod4 :
    Module.IsCanonicalModule (ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))
      (Submodule.torsionBySet (ZMod 4) (ZMod 4)
        (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))) :=
  Module.isCanonicalModule_torsionBySet_of_isGorensteinArtin
    IsLocalRing.instIsGorensteinArtinZMod4 (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))

/-- Positive witness on `ZMod 4`: `ZMod 4 ⧸ Ideal.span {2}` is an Artinian Gorenstein local ring,
witnessed via Eisenbud's principal-colon criterion with `u = 2`. -/
theorem ZMod.isGorensteinArtin_quotient_span_two_zmod4 :
    IsLocalRing.IsGorensteinArtin (ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) := by
  rw [IsLocalRing.isGorensteinArtin_quotient_iff_exists_bot_colon_span_singleton
    IsLocalRing.instIsGorensteinArtinZMod4]
  refine ⟨2, by decide, ?_⟩
  exact ZMod.isLinkedMod_bot_span_two_zmod4.eq_colon_left

/-- Positive bilinkage witness on `ZMod 4`: `Ideal.span {2}` is bilinked to itself via
`(⊥, ⊥)`. -/
theorem ZMod.isBilinkedMod_bot_span_two_zmod4 :
    Ideal.IsBilinkedMod (⊥ : Ideal (ZMod 4)) ⊥
      (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))
      (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) :=
  Ideal.IsBilinkedMod.refl_of_isLinkedMod ZMod.isLinkedMod_bot_span_two_zmod4

/-- Negative bilinkage witness on `ZMod 4`: `⊥` and `Ideal.span {2}` are not bilinked via
`(⊥, ⊥)`, obstructed by quotient-length conservation (`length(ZMod 4 / ⊥) = 2 ≠ 1 =
length(ZMod 4 / span {2})`). -/
theorem ZMod.not_isBilinkedMod_bot_bot_span_two_zmod4 :
    ¬ Ideal.IsBilinkedMod (⊥ : Ideal (ZMod 4)) ⊥
        ⊥ (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) := by
  intro h
  obtain ⟨K, h₁, h₂⟩ := h
  have hK : K = ⊤ := h₁.right_unique Ideal.isLinkedMod_bot_top
  subst hK
  have h2_eq : Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) = ⊥ :=
    h₂.right_unique Ideal.isLinkedMod_top_bot
  have hmem : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) :=
    h2_eq ▸ Ideal.subset_span (Set.mem_singleton (2 : ZMod 4))
  rw [Submodule.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Positive witness on `DualNumber ℚ`: `Submodule.torsionBySet (DualNumber ℚ) (DualNumber ℚ)
(IsLocalRing.maximalIdeal (DualNumber ℚ))` is a canonical module of
`DualNumber ℚ ⧸ IsLocalRing.maximalIdeal (DualNumber ℚ)`. -/
theorem DualNumber.isCanonicalModule_torsionBySet_maximalIdeal :
    Module.IsCanonicalModule
      (DualNumber ℚ ⧸ IsLocalRing.maximalIdeal (DualNumber ℚ))
      (Submodule.torsionBySet (DualNumber ℚ) (DualNumber ℚ)
        (IsLocalRing.maximalIdeal (DualNumber ℚ))) :=
  Module.isCanonicalModule_torsionBySet_of_isGorensteinArtin
    (DualNumber.isGorensteinArtin ℚ) (IsLocalRing.maximalIdeal (DualNumber ℚ))

/-- Positive witness on `DualNumber ℚ`: `DualNumber ℚ ⧸ IsLocalRing.maximalIdeal (DualNumber ℚ)`
is Artinian Gorenstein, witnessed via Eisenbud's principal-colon criterion with `u =
DualNumber.eps`. -/
theorem DualNumber.isGorensteinArtin_quotient_maximalIdeal :
    IsLocalRing.IsGorensteinArtin
      (DualNumber ℚ ⧸ IsLocalRing.maximalIdeal (DualNumber ℚ)) := by
  rw [IsLocalRing.isGorensteinArtin_quotient_iff_exists_bot_colon_span_singleton
    (DualNumber.isGorensteinArtin ℚ)]
  refine ⟨DualNumber.eps, DualNumber.eps_ne_zero, ?_⟩
  ext x
  rw [TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero, Submodule.mem_colon]
  constructor
  · intro hx s hs
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hs
    rcases hs with ⟨a, rfl⟩
    rw [Submodule.mem_bot, smul_eq_mul]
    ext
    · simp [hx]
    · simp [hx]
  · intro hx
    have h0 : x • (DualNumber.eps : DualNumber ℚ) ∈ (⊥ : Ideal (DualNumber ℚ)) :=
      hx DualNumber.eps (Ideal.subset_span (Set.mem_singleton _))
    rw [Submodule.mem_bot, smul_eq_mul] at h0
    have hsnd := congrArg TrivSqZeroExt.snd h0
    simpa using hsnd

/-- Positive bilinkage witness on `DualNumber ℚ`: the maximal ideal of `DualNumber ℚ` is bilinked
to itself via `(⊥, ⊥)`. -/
theorem DualNumber.isBilinkedMod_bot_maximalIdeal :
    Ideal.IsBilinkedMod (⊥ : Ideal (DualNumber ℚ)) ⊥
      (IsLocalRing.maximalIdeal (DualNumber ℚ))
      (IsLocalRing.maximalIdeal (DualNumber ℚ)) :=
  Ideal.IsBilinkedMod.refl_of_isLinkedMod (DualNumber.isLinkedMod_bot_maximalIdeal ℚ)

/-- Negative bilinkage witness on `DualNumber ℚ`: `⊥` and `IsLocalRing.maximalIdeal (DualNumber ℚ)`
are not bilinked via `(⊥, ⊥)`. -/
theorem DualNumber.not_isBilinkedMod_bot_bot_maximalIdeal :
    ¬ Ideal.IsBilinkedMod (⊥ : Ideal (DualNumber ℚ)) ⊥
        ⊥ (IsLocalRing.maximalIdeal (DualNumber ℚ)) := by
  intro h
  obtain ⟨K, h₁, h₂⟩ := h
  have hK : K = ⊤ := h₁.right_unique Ideal.isLinkedMod_bot_top
  subst hK
  have hm : IsLocalRing.maximalIdeal (DualNumber ℚ) = ⊥ :=
    h₂.right_unique Ideal.isLinkedMod_top_bot
  have h1 : (DualNumber.eps : DualNumber ℚ) ∈ (⊥ : Ideal (DualNumber ℚ)) :=
    hm ▸ (TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero.mpr rfl)
  rw [Submodule.mem_bot] at h1
  exact DualNumber.eps_ne_zero h1

/-- General negative bilinkage witness: over any nontrivial commutative semiring `R`, `⊥` and `⊤`
are not bilinked via `(⊥, ⊥)`. -/
theorem Ideal.not_isBilinkedMod_bot_bot_top {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ Ideal.IsBilinkedMod (⊥ : Ideal R) ⊥ ⊥ ⊤ := by
  intro h
  obtain ⟨K, h₁, h₂⟩ := h
  have hK : K = ⊤ := h₁.right_unique Ideal.isLinkedMod_bot_top
  subst hK
  exact Ideal.not_isLinkedMod_bot_top_top h₂

end Witnesses
