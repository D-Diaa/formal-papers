module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Degree-`-1` Shift Maps on `Proj` Twisting Sheaves and Ideal-Sheaf Helpers

On any `ℕ`-graded commutative ring `A = ⨁ₙ 𝒜 n` carrying an additive degree-`-1` shift operator
`shift : A →+ A` compatible with multiplication and product cancellation on positive-degree
homogeneous elements (`IsShiftDown`), shifting numerators of degree-`1` local fractions defines a
canonical `𝒪_{Proj 𝒜}`-module monomorphism
`IsShiftDown.twistingOneToUnit : Proj.twistingSheaf 𝒜 1 ⟶ SheafOfModules.unit (Proj 𝒜).ringCatSheaf`
(i.e. `𝒪(1) ⟶ 𝒪`).

This module develops the general `IsShiftDown` API: section-level shift maps, injectivity,
evaluation of `imageIdeal` on standard opens `D₊(f)` for `f ∈ 𝒜 1`, compatibility with graded ring
homomorphisms, transport across graded ring equivalences, pullback of image ideal sheaves along
open immersions, and `eqToIso` composition helpers used to identify `𝒪(1)` with exceptional ideal
sheaves in both the affine and global blowup settings.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsShiftDown`,
  `TauCeti.AlgebraicGeometry.IsShiftDown.not_zero`: predicate packaging a multiplicative,
  cancellative degree-`-1` additive shift on an `ℕ`-graded commutative ring, and its non-tautology
  negative witness for the zero map.
* `TauCeti.AlgebraicGeometry.IsShiftDown.shiftFun`,
  `TauCeti.AlgebraicGeometry.IsShiftDown.twistingOneToUnit`,
  `TauCeti.AlgebraicGeometry.IsShiftDown.mono_twistingOneToUnit`,
  `TauCeti.AlgebraicGeometry.IsShiftDown.imageIdeal_twistingOneToUnit_basicOpen`:
  the induced `𝒪_{Proj 𝒜}`-module monomorphism `𝒪(1) ⟶ 𝒪` and its image ideal on `D₊(f)`.
* `TauCeti.AlgebraicGeometry.IsShiftDown.map_app_twistingOneToUnit`,
  `TauCeti.AlgebraicGeometry.IsShiftDown.equiv`,
  `TauCeti.AlgebraicGeometry.comap_twistingOneToUnit_imageIdealSheaf`,
  `TauCeti.AlgebraicGeometry.comap_imageIdealSheaf_of_isOpenImmersion`:
  compatibility with graded morphisms, graded equivalences, and open immersions.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf

universe u

namespace TauCeti.AlgebraicGeometry

section ShiftDown

variable {A : Type u} {σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- An additive degree-`-1` shift `shift : A →+ A` compatible with multiplication and product
cancellation on positive-degree homogeneous elements. -/
structure IsShiftDown (shift : A →+ A) : Prop where
  /-- Shifting a homogeneous element of degree `i + 1` lands in degree `i`. -/
  map_grade {i : ℕ} {r : A} (hr : r ∈ 𝒜 (i + 1)) : shift r ∈ 𝒜 i
  /-- Shifting commutes with left multiplication on positive-degree homogeneous elements. -/
  mul_shift (s : A) {j : ℕ} {r : A} (hr : r ∈ 𝒜 (j + 1)) : s * shift r = shift (s * r)
  /-- Equality of products is preserved and reflected by shifting positive-degree factors. -/
  mul_cancel_iff (a c : A) {i j : ℕ} {b d : A} (hb : b ∈ 𝒜 (i + 1)) (hd : d ∈ 𝒜 (j + 1)) :
    a * shift b = c * shift d ↔ a * b = c * d

namespace IsShiftDown

variable {𝒜} {shift : A →+ A}

private lemma mk_shift_eq_mk_iff (hS : IsShiftDown 𝒜 shift) {x : ProjectiveSpectrum 𝒜} {i j : ℕ}
    {r₁ r₂ s₁ s₂ : A} (hr₁ : r₁ ∈ 𝒜 (i + 1)) (hr₂ : r₂ ∈ 𝒜 (j + 1))
    (hs₁x : s₁ ∉ x.asHomogeneousIdeal.toIdeal) (hs₂x : s₂ ∉ x.asHomogeneousIdeal.toIdeal) :
    (Localization.mk (shift r₁) ⟨s₁, hs₁x⟩ : Localizations 𝒜 x) =
      Localization.mk (shift r₂) ⟨s₂, hs₂x⟩ ↔
    (Localization.mk r₁ ⟨s₁, hs₁x⟩ : Localizations 𝒜 x) =
      Localization.mk r₂ ⟨s₂, hs₂x⟩ := by
  let := x.isPrime
  rw [Localization.mk_eq_mk_iff, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists, Localization.r_iff_exists]
  exact exists_congr fun c ↦ by simp only [← mul_assoc]; exact hS.mul_cancel_iff _ _ hr₁ hr₂

private lemma exists_shift_val (hS : IsShiftDown 𝒜 shift) {U : (Proj 𝒜).Opens}
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) (x : U) :
    ∃ z : Localizations 𝒜 x.1, ∀ (i : ℕ) (r t : A), r ∈ 𝒜 (i + 1) → t ∈ 𝒜 i →
      ∀ (htx : t ∉ x.1.asHomogeneousIdeal.toIdeal),
        s.1 x = Localization.mk r ⟨t, htx⟩ → z = Localization.mk (shift r) ⟨t, htx⟩ := by
  obtain ⟨V, hxV, _, i, j, hij, r, t, ht, hw⟩ := s.2 x
  obtain rfl : j = i + 1 := by omega
  refine ⟨Localization.mk (shift r.1) ⟨t.1, ht ⟨x.1, hxV⟩⟩, fun _ _ _ hr' _ ht'x hEq ↦ ?_⟩
  exact (hS.mk_shift_eq_mk_iff r.2 hr' _ ht'x).mpr ((hw ⟨x.1, hxV⟩).symm.trans hEq)

private def shiftSection (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens)
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) : Γ(Proj.twistingSheaf 𝒜 0, U) :=
  ⟨fun x ↦ (hS.exists_shift_val s x).choose, fun x ↦ by
    obtain ⟨V, hxV, iVU, i, j, hij, r, t, ht, hw⟩ := s.2 x
    obtain rfl : j = i + 1 := by omega
    exact ⟨V, hxV, iVU, i, i, by simp, ⟨shift r.1, hS.map_grade r.2⟩, t, ht, fun y ↦
      (hS.exists_shift_val s (iVU y)).choose_spec i r.1 t.1 r.2 t.2 (ht y) (hw y)⟩⟩

private lemma shiftSection_apply_eq_mk (hS : IsShiftDown 𝒜 shift) {U : (Proj 𝒜).Opens}
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) (x : U) {i : ℕ} {r t : A}
    (hr : r ∈ 𝒜 (i + 1)) (ht : t ∈ 𝒜 i) (htx : t ∉ x.1.asHomogeneousIdeal.toIdeal)
    (hEq : s.1 x = Localization.mk r ⟨t, htx⟩) :
    (hS.shiftSection U s).1 x = Localization.mk (shift r) ⟨t, htx⟩ :=
  (hS.exists_shift_val s x).choose_spec i r t hr ht htx hEq

private lemma shiftSection_injective (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens) :
    Function.Injective (hS.shiftSection U) := by
  intro s₁ s₂ hEq
  refine Proj.twistingSheaf.ext fun (x : U) ↦ ?_
  obtain ⟨V₁, hxV₁, _, i₁, j₁, hij₁, r₁, t₁, ht₁, hw₁⟩ := s₁.2 x
  obtain ⟨V₂, hxV₂, _, i₂, j₂, hij₂, r₂, t₂, ht₂, hw₂⟩ := s₂.2 x
  obtain rfl : j₁ = i₁ + 1 := by omega
  obtain rfl : j₂ = i₂ + 1 := by omega
  have h1 : s₁.1 x = Localization.mk r₁.1 ⟨t₁.1, ht₁ ⟨x.1, hxV₁⟩⟩ := hw₁ ⟨x.1, hxV₁⟩
  have h2 : s₂.1 x = Localization.mk r₂.1 ⟨t₂.1, ht₂ ⟨x.1, hxV₂⟩⟩ := hw₂ ⟨x.1, hxV₂⟩
  have hsh : (Localization.mk (shift r₁.1) ⟨t₁.1, ht₁ ⟨x.1, hxV₁⟩⟩ : Localizations 𝒜 x.1) =
      Localization.mk (shift r₂.1) ⟨t₂.1, ht₂ ⟨x.1, hxV₂⟩⟩ := by
    rw [← hS.shiftSection_apply_eq_mk s₁ x r₁.2 t₁.2 _ h1,
      ← hS.shiftSection_apply_eq_mk s₂ x r₂.2 t₂.2 _ h2, hEq]
  exact h1.trans (((hS.mk_shift_eq_mk_iff r₁.2 r₂.2 _ _).mp hsh).trans h2.symm)

private lemma shiftSection_add (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens)
    (s₁ s₂ : Γ(Proj.twistingSheaf 𝒜 1, U)) :
    hS.shiftSection U (s₁ + s₂) = hS.shiftSection U s₁ + hS.shiftSection U s₂ := by
  refine Proj.twistingSheaf.ext fun (x : U) ↦ ?_
  let := x.1.isPrime
  obtain ⟨V₁, hxV₁, _, i₁, j₁, hij₁, r₁, t₁, ht₁, hw₁⟩ := s₁.2 x
  obtain ⟨V₂, hxV₂, _, i₂, j₂, hij₂, r₂, t₂, ht₂, hw₂⟩ := s₂.2 x
  obtain rfl : j₁ = i₁ + 1 := by omega
  obtain rfl : j₂ = i₂ + 1 := by omega
  have h1 : s₁.1 x = Localization.mk r₁.1 ⟨t₁.1, ht₁ ⟨x.1, hxV₁⟩⟩ := hw₁ ⟨x.1, hxV₁⟩
  have h2 : s₂.1 x = Localization.mk r₂.1 ⟨t₂.1, ht₂ ⟨x.1, hxV₂⟩⟩ := hw₂ ⟨x.1, hxV₂⟩
  have ht12 : t₁.1 * t₂.1 ∉ x.1.asHomogeneousIdeal.toIdeal :=
    fun h ↦ (x.1.isPrime.mem_or_mem h).elim (ht₁ ⟨x.1, hxV₁⟩) (ht₂ ⟨x.1, hxV₂⟩)
  have hnum : t₂.1 * r₁.1 + t₁.1 * r₂.1 ∈ 𝒜 (i₁ + i₂ + 1) :=
    add_mem (by have h := SetLike.mul_mem_graded t₂.2 r₁.2
                rwa [show i₂ + (i₁ + 1) = i₁ + i₂ + 1 by omega] at h)
      (by have h := SetLike.mul_mem_graded t₁.2 r₂.2
          rwa [show i₁ + (i₂ + 1) = i₁ + i₂ + 1 by omega] at h)
  have hsum : (s₁ + s₂).1 x = Localization.mk (t₂.1 * r₁.1 + t₁.1 * r₂.1) ⟨t₁.1 * t₂.1, ht12⟩ := by
    rw [Proj.twistingSheaf.add_apply, h1, h2, Localization.add_mk, add_comm]; congr 1
  rw [hS.shiftSection_apply_eq_mk (s₁ + s₂) x hnum (SetLike.mul_mem_graded t₁.2 t₂.2) ht12 hsum,
    Proj.twistingSheaf.add_apply, hS.shiftSection_apply_eq_mk s₁ x r₁.2 t₁.2 _ h1,
    hS.shiftSection_apply_eq_mk s₂ x r₂.2 t₂.2 _ h2, Localization.add_mk, map_add,
    ← hS.mul_shift t₂.1 r₁.2, ← hS.mul_shift t₁.1 r₂.2, add_comm]
  congr 1

private lemma shiftSection_smul (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens) (a : Γ(Proj 𝒜, U))
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
    hS.shiftSection U (a • s) = a • hS.shiftSection U s := by
  refine Proj.twistingSheaf.ext fun (x : U) ↦ ?_
  let := x.1.isPrime
  obtain ⟨Va, hxVa, _, k, ra, ta, hta, hwa⟩ := a.2 x
  obtain ⟨Vs, hxVs, _, i, j, hij, rs, ts, hts, hws⟩ := s.2 x
  obtain rfl : j = i + 1 := by omega
  have ha : (a.1 x).val = Localization.mk ra.1 ⟨ta.1, hta ⟨x.1, hxVa⟩⟩ :=
    (congrArg HomogeneousLocalization.val (hwa ⟨x.1, hxVa⟩)).trans
      (HomogeneousLocalization.val_mk _)
  have hs : s.1 x = Localization.mk rs.1 ⟨ts.1, hts ⟨x.1, hxVs⟩⟩ := hws ⟨x.1, hxVs⟩
  have ht : ta.1 * ts.1 ∉ x.1.asHomogeneousIdeal.toIdeal :=
    fun h ↦ (x.1.isPrime.mem_or_mem h).elim (hta ⟨x.1, hxVa⟩) (hts ⟨x.1, hxVs⟩)
  have hprod : (a • s).1 x = Localization.mk (ra.1 * rs.1) ⟨ta.1 * ts.1, ht⟩ := by
    rw [Proj.twistingSheaf.smul_apply, ha, hs, Localization.mk_mul]; rfl
  rw [hS.shiftSection_apply_eq_mk (a • s) x
      (by have h := SetLike.mul_mem_graded ra.2 rs.2
          rwa [show k + (i + 1) = k + i + 1 by omega] at h)
      (SetLike.mul_mem_graded ta.2 ts.2) ht hprod,
    Proj.twistingSheaf.smul_apply, ha, hS.shiftSection_apply_eq_mk s x rs.2 ts.2 _ hs,
    Localization.mk_mul, hS.mul_shift ra.1 rs.2]
  rfl

private def twistingOneToZero (hS : IsShiftDown 𝒜 shift) :
    Proj.twistingSheaf 𝒜 1 ⟶ Proj.twistingSheaf 𝒜 0 where
  val :=
    { app U := ModuleCat.ofHom (X := (Proj.twistingSheaf 𝒜 1).val.obj U)
        (Y := (Proj.twistingSheaf 𝒜 0).val.obj U)
        { toFun := hS.shiftSection U.unop
          map_add' := hS.shiftSection_add U.unop
          map_smul' := hS.shiftSection_smul U.unop }
      naturality {U V} i := by
        ext s
        refine Proj.twistingSheaf.ext fun (x : V.unop) ↦ ?_
        obtain ⟨W, hxW, _, d, j, hij, r, t, ht, hw⟩ := s.2 (i.unop x)
        obtain rfl : j = d + 1 := by omega
        have h1 : s.1 (i.unop x) = Localization.mk r.1 ⟨t.1, ht ⟨(i.unop x).1, hxW⟩⟩ :=
          hw ⟨(i.unop x).1, hxW⟩
        exact (hS.shiftSection_apply_eq_mk _ x r.2 t.2 _ h1).trans
          (hS.shiftSection_apply_eq_mk s (i.unop x) r.2 t.2 _ h1).symm }

/-- The `𝒪_{Proj 𝒜}`-module morphism `𝒪(1) ⟶ 𝒪` induced by a degree-`-1` shift operator. -/
def twistingOneToUnit (hS : IsShiftDown 𝒜 shift) :
    Proj.twistingSheaf 𝒜 1 ⟶ SheafOfModules.unit (Proj 𝒜).ringCatSheaf :=
  hS.twistingOneToZero ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv

/-- Section-level action of `hS.twistingOneToUnit` on an open `U ⊆ Proj 𝒜`. -/
def shiftFun (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens)
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) : Γ(Proj 𝒜, U) :=
  (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 U).symm (hS.shiftSection U s)

/-- On every open `U ⊆ Proj 𝒜`, `hS.twistingOneToUnit.app U` coincides with `hS.shiftFun U`. -/
@[simp, grind =]
theorem twistingOneToUnit_app (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens)
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
    hS.twistingOneToUnit.app U s = hS.shiftFun U s := by
  rfl

/-- `hS.shiftFun U` is injective on sections over every open `U ⊆ Proj 𝒜`. -/
theorem shiftFun_injective (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens) :
    Function.Injective (hS.shiftFun U) :=
  (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 U).symm.injective.comp
    (hS.shiftSection_injective U)

/-- `hS.twistingOneToUnit.app U` is injective on sections over every open `U ⊆ Proj 𝒜`. -/
theorem twistingOneToUnit_app_injective (hS : IsShiftDown 𝒜 shift) (U : (Proj 𝒜).Opens) :
    Function.Injective (hS.twistingOneToUnit.app U) :=
  hS.shiftFun_injective U

/-- `hS.twistingOneToUnit` is a monomorphism of `𝒪_{Proj 𝒜}`-modules. -/
theorem mono_twistingOneToUnit (hS : IsShiftDown 𝒜 shift) : Mono hS.twistingOneToUnit :=
  (SheafOfModules.forget (Proj 𝒜).ringCatSheaf).mono_of_mono_map <|
    PresheafOfModules.mono_of_injective fun U ↦
      (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 U.unop).symm.injective.comp
        (hS.shiftSection_injective U.unop)

/-- On a degree-`1` standard open `D₊(f)`, the image ideal of `hS.twistingOneToUnit` is generated by
the image of `shift f ∈ 𝒜 0`. -/
theorem imageIdeal_twistingOneToUnit_basicOpen (hS : IsShiftDown 𝒜 shift) {f : A}
    (hf : f ∈ 𝒜 1) :
    hS.twistingOneToUnit.imageIdeal (Proj.basicOpen 𝒜 f) =
      Ideal.span (Set.singleton (Proj.awayToSection 𝒜 f
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers f) ⟨shift f, hS.map_grade hf⟩))) := by
  let U := Proj.basicOpen 𝒜 f
  let gen : Γ(Proj 𝒜, U) := Proj.awayToSection 𝒜 f
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers f) ⟨shift f, hS.map_grade hf⟩)
  have hgen : hS.twistingOneToUnit.app U (Proj.twistingSheaf.chartGenerator 1 f hf U le_rfl) =
      gen := by
    refine Subtype.ext <| funext fun (x : U) ↦ HomogeneousLocalization.val_injective _ ?_
    have hval := Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val U
      (hS.shiftSection U (Proj.twistingSheaf.chartGenerator 1 f hf U le_rfl)) x
    have hcg : (Proj.twistingSheaf.chartGenerator 1 f hf U le_rfl).1 x =
        Localization.mk f ⟨1, x.1.isPrime.one_notMem⟩ := by
      simp [Proj.twistingSheaf.chartGenerator_apply]
    have hsh := hS.shiftSection_apply_eq_mk _ x hf SetLike.GradedOne.one_mem _ hcg
    have hfrom : HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers f)
          ⟨shift f, hS.map_grade hf⟩ =
        HomogeneousLocalization.Away.mk 𝒜 hf 0 (shift f) (by simpa using hS.map_grade hf) := by
      ext1; exact (Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])).symm
    have haway : (gen.1 x).val = Localization.mk (shift f) ⟨1, x.1.isPrime.one_notMem⟩ := by
      rw [show gen = Proj.awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf 0 (shift f)
        (by simpa using hS.map_grade hf)) from congrArg (Proj.awayToSection 𝒜 f) hfrom]
      simpa using Proj.val_awayToSection_mk_apply hf 0 (shift f)
        (by simpa using hS.map_grade hf) x
    exact hval.trans (hsh.trans haway.symm)
  ext s
  have hmem : s ∈ hS.twistingOneToUnit.imageIdeal U ↔ ∃ t, hS.twistingOneToUnit.app U t = s :=
    Scheme.Modules.Hom.mem_imageIdeal hS.twistingOneToUnit
  have hspan : s ∈ Ideal.span (Set.singleton gen) ↔ ∃ c, gen * c = s := by
    change s ∈ Ideal.span {gen} ↔ _
    rw [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
    exact exists_congr fun c ↦ eq_comm
  have hsmul (c : Γ(Proj 𝒜, U)) :
      hS.twistingOneToUnit.app U (c • Proj.twistingSheaf.chartGenerator 1 f hf U le_rfl) =
        gen * c := by
    let ψ : Γ(Proj.twistingSheaf 𝒜 1, U) →ₗ[Γ(Proj 𝒜, U)] Γ(Proj 𝒜, U) :=
      (hS.twistingOneToUnit.val.app (op U)).hom
    have hgen' : ψ (Proj.twistingSheaf.chartGenerator 1 f hf U le_rfl) = gen := hgen
    exact (ψ.map_smul c (Proj.twistingSheaf.chartGenerator 1 f hf U le_rfl)).trans <|
      (smul_eq_mul c _).trans ((mul_comm c _).trans (congrArg (· * c) hgen'))
  refine hmem.trans <| (Iff.intro (fun ⟨t, ht⟩ ↦ ?_) (fun ⟨c, hc⟩ ↦ ?_)).trans hspan.symm
  · obtain ⟨c, rfl⟩ := (Proj.twistingSheaf.chartSectionsLinearEquiv 1 f hf U le_rfl).surjective t
    exact ⟨c, (hsmul c).symm.trans <|
      (congrArg (hS.twistingOneToUnit.app U)
        (Proj.twistingSheaf.chartSectionsLinearEquiv_apply 1 f hf U le_rfl c).symm).trans ht⟩
  · exact ⟨c • Proj.twistingSheaf.chartGenerator 1 f hf U le_rfl, (hsmul c).trans hc⟩

private lemma comap_shiftSection (hS : IsShiftDown 𝒜 shift) {B : Type u} {τ : Type u}
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    {shiftB : B →+ B} (hSB : IsShiftDown ℬ shiftB)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hcomm : ∀ a, φ (shift a) = shiftB (φ a))
    {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap φ hφ ⁻¹' U.1)
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
    Proj.twistingSheaf.comap φ hφ hUV (hS.shiftSection U s) =
      hSB.shiftSection V (Proj.twistingSheaf.comap φ hφ hUV s) := by
  refine Proj.twistingSheaf.ext fun (y : V) ↦ ?_
  let x : U := ⟨ProjectiveSpectrum.comap φ hφ y.1, hUV y.2⟩
  obtain ⟨W, hxW, _, i, j, hij, r, t, ht, hw⟩ := s.2 x
  obtain rfl : j = i + 1 := by omega
  have hsx : s.1 x = Localization.mk r.1 ⟨t.1, ht ⟨x.1, hxW⟩⟩ := hw ⟨x.1, hxW⟩
  have hsy : (Proj.twistingSheaf.comap φ hφ hUV s).1 y =
      Localization.mk (φ r.1) ⟨φ t.1, ht ⟨x.1, hxW⟩⟩ :=
    (Proj.twistingSheaf.comap_apply φ hφ hUV s y).trans <|
      (congrArg (localizationsMap φ hφ y.1) hsx).trans (localizationsMap_mk φ hφ y.1 r.1 _)
  have hL : (Proj.twistingSheaf.comap φ hφ hUV (hS.shiftSection U s)).1 y =
      Localization.mk (shiftB (φ r.1)) ⟨φ t.1, ht ⟨x.1, hxW⟩⟩ :=
    (Proj.twistingSheaf.comap_apply φ hφ hUV _ y).trans <|
      (congrArg (localizationsMap φ hφ y.1)
        (hS.shiftSection_apply_eq_mk s x r.2 t.2 _ hsx)).trans <|
        (localizationsMap_mk φ hφ y.1 (shift r.1) _).trans (by rw [hcomm r.1])
  exact hL.trans
    (hSB.shiftSection_apply_eq_mk _ y (Graded.map_mem φ r.2) (Graded.map_mem φ t.2) _ hsy).symm

private lemma map_appLE_shiftFun (hS : IsShiftDown 𝒜 shift) {B : Type u} {τ : Type u}
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    {shiftB : B →+ B} (hSB : IsShiftDown ℬ shiftB)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hcomm : ∀ a, φ (shift a) = shiftB (φ a))
    {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap φ hφ ⁻¹' U.1)
    (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
    (Proj.map φ hφ).appLE U V hUV (hS.shiftFun U s) =
      hSB.shiftFun V (Proj.twistingSheaf.comap φ hφ hUV s) := by
  refine Subtype.ext <| funext fun (y : V) ↦ HomogeneousLocalization.val_injective _ ?_
  have hL := Proj.twistingSheaf.val_map_appLE_apply φ hφ hUV (hS.shiftFun U s) y
  have h1 := Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val U (hS.shiftSection U s)
    ⟨ProjectiveSpectrum.comap φ hφ y.1, hUV y.2⟩
  have h2 := Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val V
    (hSB.shiftSection V (Proj.twistingSheaf.comap φ hφ hUV s)) y
  have hcs := congrArg (fun t ↦ t.1 y) (hS.comap_shiftSection hSB φ hφ hcomm hUV s)
  exact hL.trans ((congrArg (localizationsMap φ hφ y.1) h1).trans
    ((Proj.twistingSheaf.comap_apply φ hφ hUV _ y).symm.trans (hcs.trans h2.symm)))

/-- Compatibility of `twistingOneToUnit` with `Proj.map φ hφ` for shift-commuting graded ring
homomorphisms `φ : 𝒜 →+*ᵍ ℬ`. -/
theorem map_app_twistingOneToUnit (hS : IsShiftDown 𝒜 shift) {B : Type u} {τ : Type u}
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    {shiftB : B →+ B} (hSB : IsShiftDown ℬ shiftB)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hcomm : ∀ a, φ (shift a) = shiftB (φ a))
    (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
    (Proj.map φ hφ).app U (hS.twistingOneToUnit.app U s) =
      hSB.twistingOneToUnit.app (Proj.map φ hφ ⁻¹ᵁ U) ((Proj.twistingSheafMap φ hφ 1).app U s) := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_eq_app (Proj.map φ hφ) (U := U)) (hS.shiftFun U s)
  have h2 : (Proj.twistingSheafMap φ hφ 1).app U s =
      Proj.twistingSheaf.comap φ hφ Set.Subset.rfl s :=
    ConcreteCategory.congr_hom (Proj.twistingSheafMap_app φ hφ U) s
  exact h1.symm.trans <| (hS.map_appLE_shiftFun hSB φ hφ hcomm Set.Subset.rfl s).trans <|
    congrArg (hSB.shiftFun (Proj.map φ hφ ⁻¹ᵁ U)) h2.symm

private lemma isIso_restrictTwistingSheafMap {B : Type u} {τ : Type u}
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    [IsOpenImmersion (Proj.map φ hφ)]
    (hcover : ⨆ f : 𝒜 1, Proj.basicOpen 𝒜 f = ⊤) :
    IsIso (((Scheme.Modules.restrictAdjunction (Proj.map φ hφ)).homEquiv _ _).symm
      (Proj.twistingSheafMap φ hφ 1)) := by
  let α := ((Scheme.Modules.restrictAdjunction (Proj.map φ hφ)).homEquiv _ _).symm
    (Proj.twistingSheafMap φ hφ 1)
  let pMap := Proj.pullbackTwistingSheafMap φ hφ 1
  have hpMap : IsIso pMap :=
    Proj.isIso_pullbackTwistingSheafMap φ hφ (fun x : 𝒜 1 ↦ (x : A)) (fun x ↦ x.2) hcover 1
  let cmp := (Scheme.Modules.restrictFunctorIsoPullback (Proj.map φ hφ)).app
    (Proj.twistingSheaf 𝒜 1)
  have hEq : α = cmp.hom ≫ pMap := by
    apply ((Scheme.Modules.restrictAdjunction (Proj.map φ hφ)).homEquiv _ _).injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    have hnat : ((Scheme.Modules.restrictAdjunction (Proj.map φ hφ)).homEquiv _ _)
          (cmp.hom ≫ pMap) =
        (Scheme.Modules.pullbackPushforwardAdjunction (Proj.map φ hφ)).homEquiv _ _ pMap := by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
      congr 1
      exact Adjunction.unit_leftAdjointUniq_hom_app
        (Scheme.Modules.restrictAdjunction (Proj.map φ hφ))
        (Scheme.Modules.pullbackPushforwardAdjunction (Proj.map φ hφ)) _
    exact (Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap φ hφ 1).symm.trans
      (((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map φ hφ)).homEquiv_unit _ _
        pMap).symm.trans hnat.symm)
  change IsIso α
  rw [hEq]
  exact IsIso.comp_isIso

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- Transport `IsShiftDown` along a grade-preserving ring equivalence `e : A ≃+* B`. -/
theorem equiv (hS : IsShiftDown 𝒜 shift) {B : Type u} {τ : Type u} [CommRing B]
    [SetLike τ B] {ℬ : ℕ → τ} (e : A ≃+* B) (he : ∀ {n} {a}, e a ∈ ℬ n ↔ a ∈ 𝒜 n) :
    IsShiftDown ℬ (e.toAddMonoidHom.comp (shift.comp e.symm.toAddMonoidHom)) where
  map_grade hr := he.mpr (hS.map_grade (he.mp (by simpa using hr)))
  mul_shift s {j r} hr := by
    have hr' : e.symm r ∈ 𝒜 (j + 1) := he.mp (by simpa using hr)
    change s * e (shift (e.symm r)) = e (shift (e.symm (s * r)))
    rw [map_mul e.symm, ← hS.mul_shift (e.symm s) hr', map_mul e, e.apply_symm_apply]
  mul_cancel_iff a c {i j b d} hb hd := by
    have hb' : e.symm b ∈ 𝒜 (i + 1) := he.mp (by simpa using hb)
    have hd' : e.symm d ∈ 𝒜 (j + 1) := he.mp (by simpa using hd)
    change a * e (shift (e.symm b)) = c * e (shift (e.symm d)) ↔ a * b = c * d
    conv_lhs => rw [← e.apply_symm_apply a, ← e.apply_symm_apply c, ← map_mul e, ← map_mul e]
    conv_rhs =>
      rw [← e.apply_symm_apply a, ← e.apply_symm_apply c, ← e.apply_symm_apply b,
        ← e.apply_symm_apply d, ← map_mul e, ← map_mul e]
    rw [e.injective.eq_iff, e.injective.eq_iff]
    exact hS.mul_cancel_iff (e.symm a) (e.symm c) hb' hd'

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The zero additive homomorphism fails `IsShiftDown 𝒜` whenever `𝒜 1` contains a nonzero
element, witnessing that `IsShiftDown` is non-vacuous and non-tautological. -/
theorem not_zero {r : A} (hr : r ∈ 𝒜 1) (hr0 : r ≠ 0) : ¬ IsShiftDown 𝒜 0 := by
  intro hS
  have h := (hS.mul_cancel_iff 1 0 hr hr).mp (by simp)
  simp [hr0] at h

end IsShiftDown

/-- Pulling back the image ideal sheaf of a morphism `φ : M ⟶ 𝒪_Y` along an open immersion `j`
equals the image ideal sheaf of the restricted morphism `j^* φ ≫ restrictUnitIso.hom`. -/
theorem comap_imageIdealSheaf_of_isOpenImmersion {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] {M : Y.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    have : (M.restrict j).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j M
    φ.imageIdealSheaf.comap j =
      ((Scheme.Modules.restrictFunctor j).map φ ≫
        (Scheme.Modules.restrictUnitIso j).hom).imageIdealSheaf := by
  have : (M.restrict j).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j M
  ext V s
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap,
    Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.imageIdealSheaf_ideal,
    Scheme.Modules.Hom.mem_imageIdeal, Scheme.Modules.Hom.mem_imageIdeal]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, (congrArg (j.appIso V.1).hom ht).trans
      (Iso.inv_hom_id_apply (j.appIso V.1) s)⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, ((congrArg (j.appIso V.1).inv ht).symm.trans
      (Iso.hom_inv_id_apply (j.appIso V.1) (φ.app (j ''ᵁ V.1) t))).symm⟩⟩

private lemma restrictAdjunction_twistingSheafMap_app {B : Type u} {τ : Type u}
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    [IsOpenImmersion (Proj.map φ hφ)] (W : (Proj ℬ).Opens)
    (s : Γ(Proj.twistingSheaf 𝒜 1, Proj.map φ hφ ''ᵁ W)) :
    (((Scheme.Modules.restrictAdjunction (Proj.map φ hφ)).homEquiv _ _).symm
        (Proj.twistingSheafMap φ hφ 1)).app W s =
      Proj.twistingSheaf.comap φ hφ ((Proj.map φ hφ).preimage_image_eq W).symm.le s := by
  have h1 : (((Scheme.Modules.restrictAdjunction (Proj.map φ hφ)).homEquiv _ _).symm
        (Proj.twistingSheafMap φ hφ 1)).app W s =
      (Proj.twistingSheaf ℬ 1).presheaf.map
        (eqToHom ((Proj.map φ hφ).preimage_image_eq W).symm).op
        ((Proj.twistingSheafMap φ hφ 1).app (Proj.map φ hφ ''ᵁ W) s) := by
    rw [Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.restrictAdjunction_counit_app_app]
    rfl
  refine h1.trans ?_
  rw [Proj.twistingSheafMap_app]
  exact Proj.twistingSheaf.res_comap φ hφ Set.Subset.rfl
    (eqToHom ((Proj.map φ hφ).preimage_image_eq W).symm) s

/-- Pulling back `hS.twistingOneToUnit.imageIdealSheaf` along an open immersion `Proj.map φ hφ`
induced by a shift-commuting graded homomorphism yields `hSB.twistingOneToUnit.imageIdealSheaf`. -/
theorem comap_twistingOneToUnit_imageIdealSheaf {B : Type u} {τ : Type u}
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    {shift : A →+ A} (hS : IsShiftDown 𝒜 shift)
    {shiftB : B →+ B} (hSB : IsShiftDown ℬ shiftB)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    [IsOpenImmersion (Proj.map φ hφ)]
    (hcomm : ∀ a, φ (shift a) = shiftB (φ a))
    (hcover : ⨆ f : 𝒜 1, Proj.basicOpen 𝒜 f = ⊤) :
    hS.twistingOneToUnit.imageIdealSheaf.comap (Proj.map φ hφ) =
      hSB.twistingOneToUnit.imageIdealSheaf := by
  have : ((Proj.twistingSheaf 𝒜 1).restrict (Proj.map φ hφ)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor (Proj.map φ hφ) _
  let α : (Proj.twistingSheaf 𝒜 1).restrict (Proj.map φ hφ) ⟶ Proj.twistingSheaf ℬ 1 :=
    ((Scheme.Modules.restrictAdjunction (Proj.map φ hφ)).homEquiv _ _).symm
      (Proj.twistingSheafMap φ hφ 1)
  have hα_iso : IsIso α := IsShiftDown.isIso_restrictTwistingSheafMap φ hφ hcover
  have hsq : (Scheme.Modules.restrictFunctor (Proj.map φ hφ)).map hS.twistingOneToUnit ≫
        (Scheme.Modules.restrictUnitIso (Proj.map φ hφ)).hom =
      α ≫ hSB.twistingOneToUnit := by
    refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have hpre : W = Proj.map φ hφ ⁻¹ᵁ (Proj.map φ hφ ''ᵁ W) :=
      ((Proj.map φ hφ).preimage_image_eq W).symm
    have hL0 : Scheme.Modules.Hom.app
          ((Scheme.Modules.restrictFunctor (Proj.map φ hφ)).map hS.twistingOneToUnit ≫
            (Scheme.Modules.restrictUnitIso (Proj.map φ hφ)).hom) W s =
        ((Proj.map φ hφ).appIso W).hom (hS.shiftFun (Proj.map φ hφ ''ᵁ W) s) := rfl
    have hL : Scheme.Modules.Hom.app
          ((Scheme.Modules.restrictFunctor (Proj.map φ hφ)).map hS.twistingOneToUnit ≫
            (Scheme.Modules.restrictUnitIso (Proj.map φ hφ)).hom) W s =
        (Proj.map φ hφ).appLE (Proj.map φ hφ ''ᵁ W) W hpre.le
          (hS.shiftFun (Proj.map φ hφ ''ᵁ W) s) :=
      hL0.trans (ConcreteCategory.congr_hom (Scheme.Hom.appIso_hom' (Proj.map φ hφ) W)
        (hS.shiftFun (Proj.map φ hφ ''ᵁ W) s))
    have hR0 : Scheme.Modules.Hom.app (α ≫ hSB.twistingOneToUnit) W s =
        hSB.shiftFun W (α.app W s) := rfl
    have hR : Scheme.Modules.Hom.app (α ≫ hSB.twistingOneToUnit) W s =
        hSB.shiftFun W (Proj.twistingSheaf.comap φ hφ hpre.le s) :=
      hR0.trans (congrArg (hSB.shiftFun W) (restrictAdjunction_twistingSheafMap_app 𝒜 φ hφ W s))
    exact hL.trans ((hS.map_appLE_shiftFun hSB φ hφ hcomm hpre.le s).trans hR.symm)
  exact (comap_imageIdealSheaf_of_isOpenImmersion (Proj.map φ hφ) hS.twistingOneToUnit).trans <|
    (congrArg (fun ψ ↦ ψ.imageIdealSheaf) hsq).trans
      (Scheme.Modules.Hom.imageIdealSheaf_comp_of_isIso _)

/-- Composing the inverse of the transported `imageIdealSheafIso` with `J.sheafι` recovers `φ`. -/
theorem eqToIso_inv_sheafι {Y : Scheme.{u}} {M : Y.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) [Mono φ]
    {J : Y.IdealSheafData} (h : φ.imageIdealSheaf = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.sheaf h.symm) ≪≫ φ.imageIdealSheafIso.symm).inv ≫
      J.sheafι = φ := by
  subst h; simp

/-- Composing the transported `imageIdealSheafIso` with `φ` recovers `J.sheafι`. -/
theorem eqToIso_hom_comp {Y : Scheme.{u}} {M : Y.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) [Mono φ]
    {J : Y.IdealSheafData} (h : φ.imageIdealSheaf = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.sheaf h.symm) ≪≫ φ.imageIdealSheafIso.symm).hom ≫
      φ = J.sheafι := by
  subst h
  have h2 : φ.imageIdealSheafIso.hom ≫ (φ.imageIdealSheafIso.inv ≫ φ) =
      φ.imageIdealSheafIso.hom ≫ φ.imageIdealSheaf.sheafι :=
    (Iso.hom_inv_id_assoc φ.imageIdealSheafIso φ).trans φ.imageIdealSheafIso_hom_ι.symm
  exact (cancel_epi φ.imageIdealSheafIso.hom).mp h2

end ShiftDown

end TauCeti.AlgebraicGeometry

end
