module

public import PaperLib.AlgebraicGeometry.Differential.JacobiZariski
public import PaperLib.AlgebraicGeometry.Foliation.Ekedahl.Subsheaf
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Unramified.Field
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Morphism Foliations, Differential Annihilators, and Height-One Pure Inseparability

For a morphism of schemes `f : X ⟶ Y` over a base scheme `S` (`[X.Over S] [Y.Over S] [f.IsOver S]`),
this module constructs the tangent subsheaf `morphismFoliation S f` (`ℱ_f ⊆ 𝒯_{X/S}`) of derivations
annihilating `f^{-1} 𝒪_Y`, connects it to relative differentials via the Jacobi–Zariski sequence,
proves the generic-fiber separability criterion `ℱ_f = ⊥ ↔ f.IsSeparableMorphism`, and formalizes
purely inseparable morphisms of height one together with `[Nontrivial]` witnesses on `𝔸¹` over
`𝔽_p`:

1. **Foliation associated to a morphism (`morphismFoliation`)**:
   - Local sections `(morphismFoliation S f).sections U` consist of derivations
     `ν : (U.ι ≫ (X ↘ S)).TangentDerivation` killing `f.appLE V W hWV s` on all `W ≤ U`.
   - `morphismFoliationSectionsEquiv` identifies `(morphismFoliation S f).sections U`
     `Γ(X, U)`-linearly with `(U.ι ≫ f).TangentDerivation`.
   - Involutivity, `p`-closedness, saturation (`[IsIntegral X]`), quasi-coherence and the
     foliation property (`[IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]`), plus
     `morphismFoliation_id` and `morphismFoliation_frobenius`.
2. **Annihilator of differentials via Jacobi–Zariski**:
   - `mem_morphismFoliation_iff_differentialsPullback_comp_eq_zero` identifies
     `ν ∈ (morphismFoliation S f).sections U` with vanishing of the composite with
     `differentialsPullback (U.ι ≫ f) (Y ↘ S)`.
   - `morphismFoliationSectionsEquivAnnihilator` and
     `morphismFoliationSectionsEquivDifferentialsHom` package the equivalences with annihilators
     of `f^* Ω_{Y/S} ⟶ Ω_{X/S}` and with `((U.ι ≫ f).differentials ⟶ 𝒪_U)`.
3. **Generic fiber and zero-iff-separable criterion**:
   - `genericFiber_morphismFoliation` identifies
     `genericFiber k (morphismFoliation (Spec (.of k)) f)` with
     `Derivation.annihilatorSubmodule k (Set.range f.functionFieldMap)` and linearly with
     `Derivation Y.functionField X.functionField X.functionField`.
   - `morphismFoliation_eq_bot_iff_isSeparableMorphism` proves
     `morphismFoliation (Spec (.of k)) f = ⊥ ↔ f.IsSeparableMorphism` for any dominant `k`-morphism
     of integral `k`-schemes with `X` locally of finite type over `k`.
4. **Height-one purely inseparable morphisms and `[Nontrivial]` witnesses**:
   - `IsPurelyInseparableMorphism` and `IsHeightOnePurelyInseparable`, closure lemmas, Frobenius
     cover bridge, and reverse-Frobenius factorization (`factor_comp_eq_frobenius`) via
     `epi_of_surjective_of_isReduced`.
   - `[Nontrivial]` positive and negative witnesses on `Spec (.of (ZMod p)[X])` (`𝔸¹_{𝔽_p}`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.morphismFoliation`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.morphismFoliationSectionsEquiv`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isInvolutive_morphismFoliation`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isPClosed_morphismFoliation`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isSaturated_morphismFoliation`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isQuasicoherent_morphismFoliation`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isFoliation_morphismFoliation`:
  the tangent subsheaf `ℱ_f` attached to a morphism `f : X ⟶ Y` over `S`.
* `TangentSubsheaf.mem_morphismFoliation_iff_differentialsPullback_comp_eq_zero`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.morphismFoliationSectionsEquivAnnihilator`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.morphismFoliationSectionsEquivDifferentialsHom`:
  identification of `ℱ_f` with annihilators of `differentialsPullback` and with `(Ω¹_{X/Y})^\vee`.
* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.genericFiber_morphismFoliation`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.genericFiberMorphismFoliationEquiv`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.morphismFoliation_eq_bot_iff_isSeparableMorphism`:
  generic fiber identification and separability criterion.
* `AlgebraicGeometry.Scheme.Hom.IsPurelyInseparableMorphism`,
  `AlgebraicGeometry.Scheme.Hom.IsHeightOnePurelyInseparable`,
  `AlgebraicGeometry.Scheme.Hom.IsHeightOnePurelyInseparable.factor_comp_eq_frobenius`:
  purely inseparable and height-one purely inseparable morphisms of integral schemes.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped nonZeroDivisors MonoidalCategory

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

/-! ### 1. Foliation associated to a morphism -/

namespace TangentSubsheaf

section MorphismFoliation

variable (S : Scheme.{u}) {X Y : Scheme.{u}} [Scheme.Over X S] (f : X ⟶ Y)

/-- The tangent subsheaf `ℱ_f ≤ 𝒯_{X/S}` associated to a morphism `f : X ⟶ Y` (with `X` over `S`),
whose sections on `U : X.Opens` are the local tangent derivations
`ν : (U.ι ≫ (X ↘ S)).TangentDerivation` annihilating `f.appLE V W hWV s` for all opens `W ≤ U`,
`V : Y.Opens`, `hWV : W ≤ f ⁻¹ᵁ V`, and `s : Γ(Y, V)`. -/
@[expose] noncomputable def morphismFoliation : (X ↘ S).TangentSubsheaf where
  sections U :=
    { carrier := {ν : (U.ι ≫ (X ↘ S)).TangentDerivation |
        ∀ (W : X.Opens) (hWU : W ≤ U) (V : Y.Opens) (hWV : W ≤ f ⁻¹ᵁ V) (s : Γ(Y, V)),
          ν.evalOpen hWU (f.appLE V W hWV s) = 0}
      zero_mem' := fun _ hWU _ _ s ↦ Derivation.zero_evalOpen hWU (f.appLE _ _ _ s)
      add_mem' := fun {ν₁ ν₂} h₁ h₂ W hWU V hWV s ↦ by
        rw [Derivation.add_evalOpen, h₁ W hWU V hWV s, h₂ W hWU V hWV s, add_zero]
      smul_mem' := fun r {ν} hν W hWU V hWV s ↦ by
        rw [Derivation.smul_evalOpen, hν W hWU V hWV s, mul_zero] }
  restrictLE_mem' {U V'} hV'U {ν} hν W hWV' V hWV s := by
    rw [Derivation.evalOpen_restrictLE]
    exact hν W (hWV'.trans hV'U) V hWV s
  mem_of_sSup_eq' {U T} hTU hcov {ν} h W hWU V hWV s := by
    refine X.IsSheaf.section_ext fun x hxW ↦ ?_
    obtain ⟨U', hU'T, hxU'⟩ := Opens.mem_sSup.mp (hcov.symm ▸ hWU hxW)
    refine ⟨W ⊓ U', inf_le_left, ⟨hxW, hxU'⟩, ?_⟩
    rw [map_zero, ν.evalOpen_map inf_le_left hWU]
    have hmap : X.presheaf.map (homOfLE (inf_le_left : W ⊓ U' ≤ W)).op (f.appLE V W hWV s) =
        f.appLE V (W ⊓ U') (inf_le_left.trans hWV) s := by
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    rw [hmap, ← Derivation.evalOpen_restrictLE (hTU U' hU'T) (inf_le_right : W ⊓ U' ≤ U') ν]
    exact h U' hU'T (hTU U' hU'T) (W ⊓ U') inf_le_right V (inf_le_left.trans hWV) s

/-- Membership characterization for `(morphismFoliation S f).sections U`. -/
@[simp, grind =]
theorem mem_morphismFoliation_iff {U : X.Opens} {ν : (U.ι ≫ (X ↘ S)).TangentDerivation} :
    ν ∈ (morphismFoliation S f).sections U ↔
      ∀ (W : X.Opens) (hWU : W ≤ U) (V : Y.Opens) (hWV : W ≤ f ⁻¹ᵁ V) (s : Γ(Y, V)),
        ν.evalOpen hWU (f.appLE V W hWV s) = 0 :=
  Iff.rfl

private theorem evalOpen_app_eq_zero_of_mem_morphismFoliation {U : X.Opens}
    {ν : (U.ι ≫ (X ↘ S)).TangentDerivation} (hν : ν ∈ (morphismFoliation S f).sections U)
    {V : Y.Opens} (s : Γ(Y, V)) :
    ν.d ((U.ι ≫ f).app V s) = 0 := by
  let W' : U.toScheme.Opens := (U.ι ≫ f) ⁻¹ᵁ V
  have hWU : U.ι ''ᵁ W' ≤ U := (U.ι.image_le_opensRange W').trans (by rw [U.opensRange_ι])
  have hWV : U.ι ''ᵁ W' ≤ f ⁻¹ᵁ V := U.ι.image_preimage_le (f ⁻¹ᵁ V)
  have hpre : U.ι ⁻¹ᵁ (U.ι ''ᵁ W') = W' := U.ι.preimage_image_eq W'
  have h0 : ν.evalOpen hWU (f.appLE V (U.ι ''ᵁ W') hWV s) = 0 := hν (U.ι ''ᵁ W') hWU V hWV s
  have hunit : ν.unitD ((U.sectionIso hWU).hom (f.appLE V (U.ι ''ᵁ W') hWV s)) = 0 := by
    apply (U.sectionIso hWU).commRingCatIsoToRingEquiv.symm.injective
    exact (Derivation.evalOpen_def ν hWU _).symm.trans (h0.trans (map_zero _).symm)
  have hsec : (U.sectionIso hWU).hom (f.appLE V (U.ι ''ᵁ W') hWV s) =
      U.toScheme.presheaf.map (eqToHom hpre).op ((U.ι ≫ f).app V s) := by
    rw [Scheme.Opens.sectionIso_hom, ← U.ι.appLE_eq_app (U := U.ι ''ᵁ W'),
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE U.ι f V (U.ι ''ᵁ W')
        (U.ι ⁻¹ᵁ (U.ι ''ᵁ W')) hWV le_rfl,
      (U.ι ≫ f).app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  rw [hsec, ν.unitD_map (eqToHom hpre)] at hunit
  exact (ConcreteCategory.bijective_of_isIso (U.toScheme.presheaf.map (eqToHom hpre).op)).1
    (hunit.trans (map_zero _).symm)

private theorem mem_morphismFoliation_of_d_app_eq_zero {U : X.Opens}
    {ν : (U.ι ≫ (X ↘ S)).TangentDerivation}
    (h : ∀ {V : Y.Opens} (s : Γ(Y, V)), ν.d ((U.ι ≫ f).app V s) = 0) :
    ν ∈ (morphismFoliation S f).sections U := by
  intro W hWU V hWV s
  rw [Derivation.evalOpen_def, Scheme.Opens.sectionIso_hom, ← U.ι.appLE_eq_app (U := W),
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE U.ι f V W (U.ι ⁻¹ᵁ W) hWV le_rfl]
  have hle : U.ι ⁻¹ᵁ W ≤ (U.ι ≫ f) ⁻¹ᵁ V := U.ι.preimage_mono hWV
  have hcomp : (U.ι ≫ f).appLE V (U.ι ⁻¹ᵁ W) hle s =
      U.toScheme.presheaf.map (homOfLE hle).op ((U.ι ≫ f).app V s) := by
    rw [(U.ι ≫ f).app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  rw [hcomp, ν.unitD_map (homOfLE hle)]
  have hd : ν.unitD ((U.ι ≫ f).app V s) = 0 := h s
  rw [hd, map_zero, map_zero]

private noncomputable def toMorphSection {U : X.Opens}
    (ν : (morphismFoliation S f).sections U) : (U.ι ≫ f).TangentDerivation where
  d {W'} := ν.1.d (U := W'.unop)
  d_mul a b := ν.1.d_mul a b
  d_map i a := ν.1.d_map i.unop a
  d_app s := evalOpen_app_eq_zero_of_mem_morphismFoliation S f ν.2 s

private lemma toMorphSection_d {U : X.Opens}
    (ν : (morphismFoliation S f).sections U) {W' : U.toScheme.Opensᵒᵖ} (a : Γ(U, W'.unop)) :
    (toMorphSection S f ν).d (U := W'.unop) a = ν.1.d (U := W'.unop) a := rfl

private noncomputable def ofMorphSection [Scheme.Over Y S] [f.IsOver S] {U : X.Opens}
    (η : (U.ι ≫ f).TangentDerivation) : (morphismFoliation S f).sections U :=
  let hcomp : U.ι ≫ (X ↘ S) = (U.ι ≫ f) ≫ (Y ↘ S) := by
    rw [Category.assoc, (Scheme.Hom.isOver_iff (S := S)).mp ‹f.IsOver S›]
  ⟨{ d := fun {W'} ↦ η.d (U := W'.unop)
     d_mul := fun {W'} a b ↦ η.d_mul a b
     d_map := fun {W₁ W₂} i a ↦ η.d_map i.unop a
     d_app := fun {V} s ↦ by
       have h := (Derivation.congr (M := 𝟙_ U.toScheme.Modules) hcomp
         (Derivation.ofComp (M := 𝟙_ U.toScheme.Modules) (U.ι ≫ f) (Y ↘ S) η)).d_app s
       exact ((Derivation.congr_d (M := 𝟙_ U.toScheme.Modules) hcomp _ _).trans
         (Derivation.ofComp_d (M := 𝟙_ U.toScheme.Modules) (U.ι ≫ f) (Y ↘ S) η _)).symm.trans h },
    mem_morphismFoliation_of_d_app_eq_zero S f fun {V} s ↦ η.d_app s⟩

private lemma ofMorphSection_d [Scheme.Over Y S] [f.IsOver S] {U : X.Opens}
    (η : (U.ι ≫ f).TangentDerivation) {W' : U.toScheme.Opensᵒᵖ} (a : Γ(U, W'.unop)) :
    (ofMorphSection S f η).1.d (U := W'.unop) a = η.d (U := W'.unop) a := rfl

/-- On every open `U : X.Opens`, `(morphismFoliation S f).sections U` is `Γ(X, U)`-linearly
equivalent to `(U.ι ≫ f).TangentDerivation` when `f : X ⟶ Y` is a morphism over `S`. -/
noncomputable def morphismFoliationSectionsEquiv [Scheme.Over Y S] [f.IsOver S] (U : X.Opens) :
    (morphismFoliation S f).sections U ≃ₗ[Γ(X, U)] (U.ι ≫ f).TangentDerivation where
  toFun := toMorphSection S f
  map_add' ν₁ ν₂ := Derivation.ext (M := 𝟙_ U.toScheme.Modules) fun {W'} a ↦ by
    have hl : (toMorphSection S f (ν₁ + ν₂)).d a = (ν₁.1 + ν₂.1).d a := rfl
    have hr : (toMorphSection S f ν₁ + toMorphSection S f ν₂).d a =
        (toMorphSection S f ν₁).d a + (toMorphSection S f ν₂).d a :=
      Derivation.add_d (M := 𝟙_ U.toScheme.Modules) _ _ a
    rw [hl, hr, Derivation.add_d (M := 𝟙_ U.toScheme.Modules)]
    rfl
  map_smul' r ν := Derivation.ext (M := 𝟙_ U.toScheme.Modules) fun {W'} a ↦ by
    rw [RingHom.id_apply]
    have hl : (toMorphSection S f (r • ν)).d a = (U.topSectionIso.hom r • ν.1).d a := rfl
    have hr : (r • toMorphSection S f ν).d a = (U.topSectionIso.hom r • toMorphSection S f ν).d a :=
      rfl
    rw [hl, hr, Derivation.globalSections_smul_d (M := 𝟙_ U.toScheme.Modules),
      Derivation.globalSections_smul_d (M := 𝟙_ U.toScheme.Modules)]
    rfl
  invFun := ofMorphSection S f
  left_inv ν := Subtype.ext <| Derivation.ext (M := 𝟙_ U.toScheme.Modules) fun _ ↦ rfl
  right_inv η := Derivation.ext (M := 𝟙_ U.toScheme.Modules) fun _ ↦ rfl

/-- Evaluating `morphismFoliationSectionsEquiv S f U ν` via `evalOpen` recovers `ν.1.evalOpen`. -/
@[simp, grind =]
theorem evalOpen_morphismFoliationSectionsEquiv [Scheme.Over Y S] [f.IsOver S] {U : X.Opens}
    (ν : (morphismFoliation S f).sections U) {W : X.Opens} (hWU : W ≤ U) (a : Γ(X, W)) :
    (morphismFoliationSectionsEquiv S f U ν).evalOpen hWU a = ν.1.evalOpen hWU a := by
  rw [Derivation.evalOpen_def, Derivation.evalOpen_def, Derivation.unitD_def, Derivation.unitD_def]
  change (U.sectionIso hWU).inv ((toMorphSection S f ν).d _) = _
  rw [toMorphSection_d]

/-- Evaluating `(morphismFoliationSectionsEquiv S f U).symm η` via `evalOpen` recovers
`η.evalOpen`. -/
@[simp, grind =]
theorem evalOpen_morphismFoliationSectionsEquiv_symm [Scheme.Over Y S] [f.IsOver S] {U : X.Opens}
    (η : (U.ι ≫ f).TangentDerivation) {W : X.Opens} (hWU : W ≤ U) (a : Γ(X, W)) :
    ((morphismFoliationSectionsEquiv S f U).symm η).1.evalOpen hWU a = η.evalOpen hWU a := by
  rw [Derivation.evalOpen_def, Derivation.evalOpen_def, Derivation.unitD_def, Derivation.unitD_def]
  change (U.sectionIso hWU).inv ((ofMorphSection S f η).1.d _) = _
  rw [ofMorphSection_d]

/-- For any morphism `f : X ⟶ Y` (with `X` over `S`), `morphismFoliation S f` is Lie-involutive. -/
theorem isInvolutive_morphismFoliation : (morphismFoliation S f).IsInvolutive := by
  intro U ν₁ ν₂ h₁ h₂ W hWU V hWV s
  rw [Derivation.lie_evalOpen, h₁ W hWU V hWV s, h₂ W hWU V hWV s, map_zero, map_zero, sub_self]

/-- For any morphism `f : X ⟶ Y` (with `X` over `S`) in prime characteristic `p`,
`morphismFoliation S f` is `p`-closed. -/
theorem isPClosed_morphismFoliation (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    (morphismFoliation S f).IsPClosed p hX := by
  intro U ν hν W hWU V hWV s
  rw [Derivation.powChar_evalOpen, ← Nat.sub_add_cancel hp.1.pos, Function.iterate_succ_apply,
    hν W hWU V hWV s]
  exact Function.iterate_fixed (map_zero (ν.evalOpen hWU)) (p - 1)

/-- For any morphism `f : X ⟶ Y` with integral source `X` over `S`, `morphismFoliation S f` is
saturated. -/
theorem isSaturated_morphismFoliation [IsIntegral X] : (morphismFoliation S f).IsSaturated := by
  rw [isSaturated_iff_of_isIntegral]
  intro U r hr ν hν W hWU V hWV s
  by_cases hW : Nonempty W
  · have hU : Nonempty U := ⟨⟨hW.some.1, hWU hW.some.2⟩⟩
    let _ := hW; let _ := hU
    have hrW : X.presheaf.map (homOfLE hWU).op r ≠ 0 := by
      intro h0
      have hg := congrArg (X.germToFunctionField W) h0
      rw [map_zero, X.presheaf.germ_res_apply (homOfLE hWU) (genericPoint X)] at hg
      exact hr (X.germToFunctionField_injective U (hg.trans (map_zero _).symm))
    have hmul := hν W hWU V hWV s
    rw [Derivation.smul_evalOpen] at hmul
    exact mul_left_cancel₀ hrW (hmul.trans (mul_zero _).symm)
  · obtain rfl : W = ⊥ :=
      Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hW ⟨⟨x, hx⟩⟩)
    exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx

/-- The morphism foliation of `𝟙 X` over `S` is `⊥`. -/
@[simp]
theorem morphismFoliation_id : morphismFoliation S (𝟙 X) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro U ν hν
  rw [mem_bot_iff]
  refine Derivation.ext_evalOpen fun {W} hWU a ↦ ?_
  have h := hν W hWU W (le_rfl : W ≤ (𝟙 X) ⁻¹ᵁ W) a
  have hid : (𝟙 X : X ⟶ X).appLE W W (le_rfl : W ≤ (𝟙 X) ⁻¹ᵁ W) = 𝟙 Γ(X, W) :=
    (𝟙 X : X ⟶ X).appLE_eq_app (U := W)
  rw [hid, CommRingCat.id_apply] at h
  exact h.trans (Derivation.zero_evalOpen hWU a).symm

private lemma evalOpen_pow {U : X.Opens} (ν : (U.ι ≫ (X ↘ S)).TangentDerivation)
    {W : X.Opens} (hWU : W ≤ U) (a : Γ(X, W)) (n : ℕ) :
    ν.evalOpen hWU (a ^ n) = n • (a ^ (n - 1) * ν.evalOpen hWU a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, Derivation.evalOpen_mul, ih, Nat.succ_sub_one]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

/-- The morphism foliation of the absolute Frobenius `X.frobenius p hX` is the full tangent sheaf
`⊤`. -/
@[simp]
theorem morphismFoliation_frobenius (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    morphismFoliation S (X.frobenius p hX) = ⊤ := by
  refine eq_top_iff.mpr fun U ν _ W hWU V hWV s ↦ ?_
  rw [Scheme.frobenius_appLE_apply hX V W hWV s, evalOpen_pow,
    ← Nat.cast_smul_eq_nsmul Γ(X, W), Scheme.natCast_app_eq_zero hX W, zero_smul]

end MorphismFoliation

/-! ### 2. Annihilator of differentials via the Jacobi–Zariski sequence -/

section DifferentialsConnection

variable (S : Scheme.{u}) {X Y : Scheme.{u}} [Scheme.Over X S] [Scheme.Over Y S]
  (f : X ⟶ Y) [f.IsOver S]

/-- Classify a local tangent derivation `ν : (U.ι ≫ (X ↘ S)).TangentDerivation` as an `𝒪_U`-module
morphism `((U.ι ≫ f) ≫ (Y ↘ S)).differentials ⟶ 𝟙_ U.toScheme.Modules`. -/
noncomputable def toDifferentialsHom (U : X.Opens) (ν : (U.ι ≫ (X ↘ S)).TangentDerivation) :
    ((U.ι ≫ f) ≫ (Y ↘ S)).differentials ⟶ 𝟙_ U.toScheme.Modules :=
  (((U.ι ≫ f) ≫ (Y ↘ S)).differentialsHomEquiv (𝟙_ U.toScheme.Modules)).symm
    (Derivation.congr
      (by rw [Category.assoc, (Scheme.Hom.isOver_iff (S := S)).mp ‹f.IsOver S›] :
        (U.ι ≫ f) ≫ (Y ↘ S) = U.ι ≫ (X ↘ S)) ν)

/-- Evaluating `toDifferentialsHom S f U ν` on `d a` gives `ν.d a`. -/
@[simp, grind =]
theorem toDifferentialsHom_app_d {U : X.Opens} (ν : (U.ι ≫ (X ↘ S)).TangentDerivation)
    {W' : U.toScheme.Opens} (a : Γ(U, W')) :
    (toDifferentialsHom S f U ν).app W' (((U.ι ≫ f) ≫ (Y ↘ S)).universalDerivation.d a) =
      ν.d a := by
  rw [toDifferentialsHom, differentialsHomEquiv_symm_app_d, Derivation.congr_d]

/-- A local tangent derivation `ν` lies in `(morphismFoliation S f).sections U` iff its classifying
morphism `Ω_{U/S} ⟶ 𝒪_U` annihilates the image of `differentialsPullback (U.ι ≫ f) (Y ↘ S)`. -/
theorem mem_morphismFoliation_iff_differentialsPullback_comp_eq_zero {U : X.Opens}
    {ν : (U.ι ≫ (X ↘ S)).TangentDerivation} :
    ν ∈ (morphismFoliation S f).sections U ↔
      differentialsPullback (U.ι ≫ f) (Y ↘ S) ≫ toDifferentialsHom S f U ν = 0 := by
  refine ⟨fun hν ↦ ?_, fun h0 ↦ ?_⟩
  · refine pullback_differentials_hom_ext fun V b ↦ ?_
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      differentialsPullback_app_pullbackSections_d, toDifferentialsHom_app_d]
    exact evalOpen_app_eq_zero_of_mem_morphismFoliation S f hν b
  · refine mem_morphismFoliation_of_d_app_eq_zero S f fun {V} b ↦ ?_
    have hV := congrArg (fun φ ↦ φ.app ((U.ι ≫ f) ⁻¹ᵁ V)
        ((U.ι ≫ f).pullbackSections (Y ↘ S).differentials V ((Y ↘ S).universalDerivation.d b))) h0
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      differentialsPullback_app_pullbackSections_d, toDifferentialsHom_app_d] at hV
    exact hV

/-- Equivalence between `𝒪_U`-module morphisms `Ω_{U/S} ⟶ 𝒪_U` annihilating the image of
`differentialsPullback (U.ι ≫ f) (Y ↘ S)` and sections of `morphismFoliation S f` on `U`. -/
noncomputable def morphismFoliationSectionsEquivAnnihilator (U : X.Opens) :
    {φ : ((U.ι ≫ f) ≫ (Y ↘ S)).differentials ⟶ 𝟙_ U.toScheme.Modules //
        differentialsPullback (U.ι ≫ f) (Y ↘ S) ≫ φ = 0} ≃
      (morphismFoliation S f).sections U where
  toFun φ :=
    let hcomp : U.ι ≫ (X ↘ S) = (U.ι ≫ f) ≫ (Y ↘ S) := by
      rw [Category.assoc, (Scheme.Hom.isOver_iff (S := S)).mp ‹f.IsOver S›]
    let ν : (U.ι ≫ (X ↘ S)).TangentDerivation :=
      Derivation.congr (M := 𝟙_ U.toScheme.Modules) hcomp
        (((U.ι ≫ f) ≫ (Y ↘ S)).differentialsHomEquiv (𝟙_ U.toScheme.Modules) φ.1)
    ⟨ν, (mem_morphismFoliation_iff_differentialsPullback_comp_eq_zero S f).mpr <| by
      have heq : toDifferentialsHom S f U ν = φ.1 := by
        apply (((U.ι ≫ f) ≫ (Y ↘ S)).differentialsHomEquiv (𝟙_ U.toScheme.Modules)).injective
        rw [toDifferentialsHom, Equiv.apply_symm_apply]
        exact Derivation.ext fun _ ↦ by rw [Derivation.congr_d, Derivation.congr_d]
      rw [heq]; exact φ.2⟩
  invFun ν :=
    ⟨toDifferentialsHom S f U ν.1,
      (mem_morphismFoliation_iff_differentialsPullback_comp_eq_zero S f).mp ν.2⟩
  left_inv φ := Subtype.ext <| by
    apply (((U.ι ≫ f) ≫ (Y ↘ S)).differentialsHomEquiv (𝟙_ U.toScheme.Modules)).injective
    change (((U.ι ≫ f) ≫ (Y ↘ S)).differentialsHomEquiv (𝟙_ U.toScheme.Modules))
        (toDifferentialsHom S f U _) = _
    rw [toDifferentialsHom, Equiv.apply_symm_apply]
    exact Derivation.ext fun _ ↦ by rw [Derivation.congr_d, Derivation.congr_d]
  right_inv ν := Subtype.ext <| Derivation.ext fun {W'} a ↦
    (Derivation.congr_d (M := 𝟙_ U.toScheme.Modules) _ _ a).trans <| by
      rw [differentialsHomEquiv_apply, Derivation.postcomp_d, toDifferentialsHom_app_d]

/-- Equivalence between `𝒪_U`-module morphisms `(U.ι ≫ f).differentials ⟶ 𝒪_U` and local sections
`(morphismFoliation S f).sections U`, factoring through the Jacobi–Zariski projection
`differentialsProj (U.ι ≫ f) (Y ↘ S)`. -/
noncomputable def morphismFoliationSectionsEquivDifferentialsHom (U : X.Opens) :
    ((U.ι ≫ f).differentials ⟶ 𝟙_ U.toScheme.Modules) ≃
      (morphismFoliation S f).sections U :=
  ((U.ι ≫ f).differentialsHomEquiv (𝟙_ U.toScheme.Modules)).trans
    (morphismFoliationSectionsEquiv S f U).symm.toEquiv

/-- Under `morphismFoliationSectionsEquivDifferentialsHom`, precomposing `ψ : Ω_{U/Y} ⟶ 𝒪_U` with
`differentialsProj (U.ι ≫ f) (Y ↘ S)` gives `toDifferentialsHom S f U` of the corresponding section
of `morphismFoliation S f`. -/
@[simp, grind =]
theorem toDifferentialsHom_morphismFoliationSectionsEquivDifferentialsHom {U : X.Opens}
    (ψ : (U.ι ≫ f).differentials ⟶ 𝟙_ U.toScheme.Modules) :
    toDifferentialsHom S f U (morphismFoliationSectionsEquivDifferentialsHom S f U ψ).1 =
      differentialsProj (U.ι ≫ f) (Y ↘ S) ≫ ψ := by
  apply ((U.ι ≫ f) ≫ (Y ↘ S)).differentials_hom_ext
  intro W' a
  rw [toDifferentialsHom_app_d, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    differentialsProj_app_d]
  change (ofMorphSection S f
      (((U.ι ≫ f).differentialsHomEquiv (𝟙_ U.toScheme.Modules)) ψ)).1.d a = _
  rw [ofMorphSection_d, differentialsHomEquiv_apply]
  exact Derivation.postcomp_d ((U.ι ≫ f).universalDerivation) ψ a

end DifferentialsConnection

/-! ### 3. Generic fiber and zero-iff-separable criterion -/

section GenericFiberAndSeparable

section IntegralSource

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [IsIntegral X] (f : X ⟶ Y)

private noncomputable def morphismGenericSubspace :
    Submodule X.functionField (_root_.Derivation k X.functionField X.functionField) where
  carrier := {D | ∀ (V : Y.Opens) (W : X.Opens) (hWV : W ≤ f ⁻¹ᵁ V) [Nonempty W] (s : Γ(Y, V)),
    D (X.germToFunctionField W (f.appLE V W hWV s)) = 0}
  zero_mem' := fun _ _ _ _ _ ↦ rfl
  add_mem' := fun {D₁ D₂} h₁ h₂ V W hWV _ s ↦ by
    change D₁ _ + D₂ _ = 0
    rw [h₁ V W hWV s, h₂ V W hWV s, add_zero]
  smul_mem' := fun c {D} hD V W hWV _ s ↦ by
    change c • D _ = 0
    rw [hD V W hWV s, smul_zero]

private theorem morphismFoliation_eq_ofGenericSubspace :
    morphismFoliation (Spec (.of k)) f = ofGenericSubspace k (morphismGenericSubspace k f) := by
  refine le_antisymm ?_ ?_
  · intro U ν hν hU
    let _ := hU
    intro V W hWV hW s
    have hηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨hU.some.1, trivial, hU.some.2⟩
    have hηW : genericPoint X ∈ W :=
      ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨hW.some.1, trivial, hW.some.2⟩
    have hWU_ne : Nonempty (W ⊓ U : X.Opens) := ⟨⟨genericPoint X, hηW, hηU⟩⟩
    let _ := hWU_ne
    have hgerm : X.germToFunctionField W (f.appLE V W hWV s) =
        X.germToFunctionField (W ⊓ U) (f.appLE V (W ⊓ U) (inf_le_left.trans hWV) s) := by
      have hmap : X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op (f.appLE V W hWV s) =
          f.appLE V (W ⊓ U) (inf_le_left.trans hWV) s := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      rw [← hmap]
      exact (X.presheaf.germ_res_apply (homOfLE (inf_le_left : W ⊓ U ≤ W)) (genericPoint X)
        ⟨hηW, hηU⟩ _).symm
    rw [hgerm, Derivation.toFunctionField_germToFunctionField k ν inf_le_right,
      hν (W ⊓ U) inf_le_right V (inf_le_left.trans hWV) s, map_zero]
  · intro U ν hν W hWU V hWV s
    by_cases hW : Nonempty W
    · have hU : Nonempty U := ⟨⟨hW.some.1, hWU hW.some.2⟩⟩
      let _ := hW; let _ := hU
      apply X.germToFunctionField_injective W
      rw [map_zero, ← Derivation.toFunctionField_germToFunctionField k ν hWU]
      exact (mem_ofGenericSubspace_iff k (morphismGenericSubspace k f)).mp hν hU V W hWV s
    · obtain rfl : W = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hW ⟨⟨x, hx⟩⟩)
      exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx

/-- For any morphism `f : X ⟶ Y` whose source `X` is an integral `k`-scheme locally of finite
type over `k`, `morphismFoliation (Spec (.of k)) f` is quasi-coherent. -/
theorem isQuasicoherent_morphismFoliation [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    (morphismFoliation (Spec (.of k)) f).IsQuasicoherent := by
  rw [morphismFoliation_eq_ofGenericSubspace k f]
  exact isQuasicoherent_ofGenericSubspace k (morphismGenericSubspace k f)

/-- For any morphism `f : X ⟶ Y` whose source `X` is an integral `k`-scheme locally of finite
type over `k`, `morphismFoliation (Spec (.of k)) f` is a foliation. -/
theorem isFoliation_morphismFoliation [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    (morphismFoliation (Spec (.of k)) f).IsFoliation :=
  ⟨isQuasicoherent_morphismFoliation k f, isSaturated_morphismFoliation (Spec (.of k)) f,
    isInvolutive_morphismFoliation (Spec (.of k)) f⟩

end IntegralSource

section DominantIntegral

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of k))]

private lemma isScalarTower_functionField_of_isOver :
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    IsScalarTower k Y.functionField X.functionField := by
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  change algebraMap k X.functionField c = f.functionFieldMap (algebraMap k Y.functionField c)
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_eq_comp_appLE k Y (⊤ : Y.Opens),
    Scheme.baseRingToFunctionField_eq_comp_appLE k X (⊤ : X.Opens),
    RingHom.comp_apply, RingHom.comp_apply]
  have hpull := ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap (⊤ : Y.Opens))
    (((Y ↘ Spec (.of k)).appLE ⊤ ⊤ le_top) ((Scheme.ΓSpecIso (.of k)).inv c))
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hpull
  refine Eq.trans ?_ hpull.symm
  have hcomp :=
    congrArg Scheme.Hom.appTop ((Scheme.Hom.isOver_iff (S := Spec (.of k))).mp ‹f.IsOver _›)
  have happ := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of k)).inv c)
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at happ
  have htopY : (Y ↘ Spec (.of k)).appLE ⊤ ⊤ le_top = (Y ↘ Spec (.of k)).appTop :=
    Scheme.Hom.appLE_eq_app _
  have htopX : (X ↘ Spec (.of k)).appLE ⊤ ⊤ le_top = (X ↘ Spec (.of k)).appTop :=
    Scheme.Hom.appLE_eq_app _
  change X.germToFunctionField ⊤
      (((X ↘ Spec (.of k)).appLE ⊤ ⊤ le_top) ((Scheme.ΓSpecIso (.of k)).inv c)) =
    X.germToFunctionField (f ⁻¹ᵁ ⊤)
      (f.app ⊤ (((Y ↘ Spec (.of k)).appLE ⊤ ⊤ le_top) ((Scheme.ΓSpecIso (.of k)).inv c)))
  rw [htopX, htopY]
  exact congrArg (X.germToFunctionField ⊤) happ.symm

omit [Scheme.Over Y (Spec (.of k))] [f.IsOver (Spec (.of k))] in
private lemma morphismGenericSubspace_eq_annihilator :
    morphismGenericSubspace k f =
      _root_.Derivation.annihilatorSubmodule k (Set.range f.functionFieldMap) := by
  ext D
  rw [_root_.Derivation.mem_annihilatorSubmodule_iff]
  constructor
  · rintro hD _ ⟨y, rfl⟩
    obtain ⟨V, hηV, s, rfl⟩ := Y.presheaf.exists_germ_eq y
    have hV : Nonempty V := ⟨⟨genericPoint Y, hηV⟩⟩
    have hηW : genericPoint X ∈ f ⁻¹ᵁ V := by
      change f (genericPoint X) ∈ V
      rwa [f.genericPoint_eq_of_isDominant]
    have hW : Nonempty (f ⁻¹ᵁ V) := ⟨⟨genericPoint X, hηW⟩⟩
    let _ := hV; let _ := hW
    have hpull := ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap V) s
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hpull
    change D (f.functionFieldMap (Y.germToFunctionField V s)) = 0
    rw [hpull, f.app_eq_appLE]
    exact hD V (f ⁻¹ᵁ V) le_rfl s
  · intro hD V W hWV hW s
    have hηW : genericPoint X ∈ W :=
      ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨hW.some.1, trivial, hW.some.2⟩
    have hηV : genericPoint Y ∈ V := by
      rw [← f.genericPoint_eq_of_isDominant]; exact hWV hηW
    have hV : Nonempty V := ⟨⟨genericPoint Y, hηV⟩⟩
    let _ := hV
    have hpull := ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap V) s
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hpull
    have hres : X.germToFunctionField W (f.appLE V W hWV s) =
        X.germToFunctionField (f ⁻¹ᵁ V) (f.app V s) := by
      have hmap : f.appLE V W hWV s = X.presheaf.map (homOfLE hWV).op (f.app V s) := by
        rw [f.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      rw [hmap]
      exact X.presheaf.germ_res_apply (homOfLE hWV) (genericPoint X) hηW (f.app V s)
    rw [hres, ← hpull]
    exact hD _ ⟨Y.germToFunctionField V s, rfl⟩

omit [Scheme.Over Y (Spec (.of k))] [f.IsOver (Spec (.of k))] in
/-- The generic fiber of `morphismFoliation (Spec (.of k)) f` equals the annihilator submodule of
`Set.range f.functionFieldMap` in `Derivation k X.functionField X.functionField`. -/
theorem genericFiber_morphismFoliation [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    genericFiber k (morphismFoliation (Spec (.of k)) f) =
      _root_.Derivation.annihilatorSubmodule k (Set.range f.functionFieldMap) := by
  rw [morphismFoliation_eq_ofGenericSubspace k f, genericFiber_ofGenericSubspace k,
    morphismGenericSubspace_eq_annihilator k f]

/-- `X.functionField`-linear equivalence between
`genericFiber k (morphismFoliation (Spec (.of k)) f)` and
`Derivation Y.functionField X.functionField X.functionField` (via `f.functionFieldAlgebra`). -/
noncomputable def genericFiberMorphismFoliationEquiv [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    genericFiber k (morphismFoliation (Spec (.of k)) f) ≃ₗ[X.functionField]
      _root_.Derivation Y.functionField X.functionField X.functionField :=
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  have _ : IsScalarTower k Y.functionField X.functionField :=
    isScalarTower_functionField_of_isOver k f
  { toFun := fun D ↦
      { toLinearMap :=
          { toFun := D.1
            map_add' := D.1.map_add
            map_smul' := fun y x ↦ by
              have hmem : D.1 ∈ _root_.Derivation.annihilatorSubmodule k
                  (Set.range f.functionFieldMap) :=
                genericFiber_morphismFoliation k f ▸ D.2
              have hy0 : D.1 (f.functionFieldMap y) = 0 :=
                (_root_.Derivation.mem_annihilatorSubmodule_iff.mp hmem) _ ⟨y, rfl⟩
              change D.1 (f.functionFieldMap y * x) = f.functionFieldMap y * D.1 x
              rw [D.1.leibniz, hy0, smul_zero, add_zero, smul_eq_mul] }
        map_one_eq_zero' := D.1.map_one_eq_zero
        leibniz' := D.1.leibniz }
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun D ↦
      ⟨{ toLinearMap :=
          { toFun := D
            map_add' := D.map_add
            map_smul' := fun c x ↦ by
              change D (algebraMap k X.functionField c * x) = algebraMap k X.functionField c * D x
              rw [IsScalarTower.algebraMap_apply k Y.functionField X.functionField c,
                ← Algebra.smul_def, D.map_smul, Algebra.smul_def] }
         map_one_eq_zero' := D.map_one_eq_zero
         leibniz' := D.leibniz },
        by
          rw [genericFiber_morphismFoliation k f, _root_.Derivation.mem_annihilatorSubmodule_iff]
          rintro _ ⟨y, rfl⟩
          exact D.map_algebraMap y⟩
    left_inv := fun _ ↦ Subtype.ext (by ext; rfl)
    right_inv := fun _ ↦ by ext; rfl }

/-- The rank of `morphismFoliation (Spec (.of k)) f` equals the `X.functionField`-dimension of
`Derivation Y.functionField X.functionField X.functionField`. -/
theorem rank_morphismFoliation [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    (morphismFoliation (Spec (.of k)) f).rank k =
      Module.finrank X.functionField
        (_root_.Derivation Y.functionField X.functionField X.functionField) := by
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  rw [rank_def]
  exact (genericFiberMorphismFoliationEquiv k f).finrank_eq

private lemma essFiniteType_functionField_of_locallyOfFiniteType
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    Algebra.EssFiniteType k X.functionField := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have _ : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra Γ(X, U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  have _ : IsScalarTower k Γ(X, U) X.functionField := .of_algebraMap_eq fun c ↦ by
    change _ = X.germToFunctionField U (((X.baseRingToStructurePresheaf k).app (op U)) c)
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_eq_comp_appLE k X U, RingHom.comp_apply,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
  have hft : ((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE (X ↘ Spec (.of k)) (isAffineOpen_top _) hU le_top
  have hiso : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective
  have _ : Algebra.FiniteType k Γ(X, U) := by
    change ((X.baseRingToStructurePresheaf k).app (op U)).hom.FiniteType
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact hft.comp hiso
  have _ : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have _ : Algebra.EssFiniteType Γ(X, U) X.functionField :=
    Algebra.EssFiniteType.of_isLocalization X.functionField Γ(X, U)⁰
  exact Algebra.EssFiniteType.comp k Γ(X, U) X.functionField

/-- For any dominant `k`-morphism `f : X ⟶ Y` between integral `k`-schemes with `X` locally of
finite type over `k`, the associated foliation `morphismFoliation (Spec (.of k)) f` vanishes iff
`f` is separable. -/
theorem morphismFoliation_eq_bot_iff_isSeparableMorphism
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    morphismFoliation (Spec (.of k)) f = ⊥ ↔ f.IsSeparableMorphism := by
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  have _ : IsScalarTower k Y.functionField X.functionField :=
    isScalarTower_functionField_of_isOver k f
  have _ : Algebra.EssFiniteType k X.functionField :=
    essFiniteType_functionField_of_locallyOfFiniteType k
  have _ : Algebra.EssFiniteType Y.functionField X.functionField :=
    Algebra.EssFiniteType.of_comp k Y.functionField X.functionField
  calc
    morphismFoliation (Spec (.of k)) f = ⊥
      ↔ genericFiber k (morphismFoliation (Spec (.of k)) f) = ⊥ := by
        refine ⟨fun h ↦ h ▸ genericFiber_bot k, fun h ↦ ?_⟩
        rw [← ofGenericSubspace_genericFiber k (isQuasicoherent_morphismFoliation k f)
          (isSaturated_morphismFoliation (Spec (.of k)) f), h, ← genericFiber_bot k]
        exact ofGenericSubspace_genericFiber k isQuasicoherent_bot isSaturated_bot
    _ ↔ Subsingleton (genericFiber k (morphismFoliation (Spec (.of k)) f)) :=
        (Submodule.subsingleton_iff_eq_bot).symm
    _ ↔ Subsingleton (_root_.Derivation Y.functionField X.functionField X.functionField) :=
        (genericFiberMorphismFoliationEquiv k f).toEquiv.subsingleton_congr
    _ ↔ Subsingleton (KaehlerDifferential Y.functionField X.functionField →ₗ[X.functionField]
          X.functionField) :=
        (KaehlerDifferential.linearMapEquivDerivation Y.functionField
          X.functionField).toEquiv.symm.subsingleton_congr
    _ ↔ Subsingleton (KaehlerDifferential Y.functionField X.functionField) :=
        Module.subsingleton_dual_iff X.functionField
    _ ↔ Algebra.FormallyUnramified Y.functionField X.functionField :=
        ⟨fun h ↦ ⟨h⟩, fun h ↦ h.subsingleton_kaehlerDifferential⟩
    _ ↔ Algebra.IsSeparable Y.functionField X.functionField :=
        Algebra.FormallyUnramified.iff_isSeparable Y.functionField X.functionField
    _ ↔ f.IsSeparableMorphism := (f.isSeparableMorphism_iff).symm

/-- Equivalent rank formulation: `(morphismFoliation (Spec (.of k)) f).rank k = 0` iff `f` is
separable. -/
theorem rank_morphismFoliation_eq_zero_iff_isSeparableMorphism
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    (morphismFoliation (Spec (.of k)) f).rank k = 0 ↔ f.IsSeparableMorphism := by
  rw [rank_eq_zero_iff k (isQuasicoherent_morphismFoliation k f)
    (isSaturated_morphismFoliation (Spec (.of k)) f)]
  exact morphismFoliation_eq_bot_iff_isSeparableMorphism k f

end DominantIntegral

end GenericFiberAndSeparable

end TangentSubsheaf

/-! ### 4. Purely inseparable morphisms of height one -/

section HeightOnePurelyInseparable

variable {X Y Z : Scheme.{u}}

/-- A morphism `g : X ⟶ Z` between integral schemes is **purely inseparable** if it is finite,
surjective, and induces a purely inseparable extension `X.functionField / Z.functionField`. -/
@[expose] def IsPurelyInseparableMorphism [IsIntegral X] [IsIntegral Z] (g : X ⟶ Z) : Prop :=
  IsFinite g ∧ Surjective g ∧
    ∀ [IsDominant g],
      @IsPurelyInseparable Z.functionField X.functionField _ _ g.functionFieldAlgebra

/-- Definitional equation for `IsPurelyInseparableMorphism`. -/
theorem isPurelyInseparableMorphism_def [IsIntegral X] [IsIntegral Z] (g : X ⟶ Z) :
    g.IsPurelyInseparableMorphism =
      (IsFinite g ∧ Surjective g ∧ ∀ [IsDominant g],
        @IsPurelyInseparable Z.functionField X.functionField _ _ g.functionFieldAlgebra) := rfl

/-- Characterization of `IsPurelyInseparableMorphism`. -/
@[grind =]
theorem isPurelyInseparableMorphism_iff [IsIntegral X] [IsIntegral Z] (g : X ⟶ Z) :
    g.IsPurelyInseparableMorphism ↔ IsFinite g ∧ Surjective g ∧ ∀ [IsDominant g],
      @IsPurelyInseparable Z.functionField X.functionField _ _ g.functionFieldAlgebra := Iff.rfl

/-- Characterization of `IsPurelyInseparableMorphism` when `[IsDominant g]` is already in scope. -/
theorem isPurelyInseparableMorphism_iff_of_isDominant [IsIntegral X] [IsIntegral Z] (g : X ⟶ Z)
    [IsDominant g] :
    g.IsPurelyInseparableMorphism ↔ IsFinite g ∧ Surjective g ∧
      @IsPurelyInseparable Z.functionField X.functionField _ _ g.functionFieldAlgebra :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun {_} ↦ h3⟩⟩

/-- Congruence lemma for `IsPurelyInseparableMorphism`. -/
theorem isPurelyInseparableMorphism_congr [IsIntegral X] [IsIntegral Z] {g₁ g₂ : X ⟶ Z}
    (h : g₁ = g₂) : g₁.IsPurelyInseparableMorphism ↔ g₂.IsPurelyInseparableMorphism := by
  subst h; rfl

namespace IsPurelyInseparableMorphism

theorem isFinite [IsIntegral X] [IsIntegral Z] {g : X ⟶ Z} (hg : g.IsPurelyInseparableMorphism) :
    IsFinite g := hg.1

theorem surjective [IsIntegral X] [IsIntegral Z] {g : X ⟶ Z} (hg : g.IsPurelyInseparableMorphism) :
    Surjective g := hg.2.1

theorem isDominant [IsIntegral X] [IsIntegral Z] {g : X ⟶ Z} (hg : g.IsPurelyInseparableMorphism) :
    IsDominant g :=
  have _ : Surjective g := hg.2.1
  ⟨g.surjective.denseRange⟩

theorem isPurelyInseparable_functionField [IsIntegral X] [IsIntegral Z] {g : X ⟶ Z} [IsDominant g]
    (hg : g.IsPurelyInseparableMorphism) :
    @IsPurelyInseparable Z.functionField X.functionField _ _ g.functionFieldAlgebra := hg.2.2

/-- Every Frobenius cover between integral schemes is a purely inseparable morphism. -/
theorem of_isFrobCover [IsIntegral X] [IsIntegral Z] (g : X ⟶ Z) [IsFrobCover g] :
    g.IsPurelyInseparableMorphism :=
  ⟨inferInstance, inferInstance, fun {_} ↦
    g.isPurelyInseparable_functionField_of_universallyInjective⟩

/-- Every isomorphism between integral schemes is a purely inseparable morphism. -/
theorem of_isIso [IsIntegral X] [IsIntegral Z] (g : X ⟶ Z) [IsIso g] :
    g.IsPurelyInseparableMorphism := .of_isFrobCover g

/-- Composition of purely inseparable morphisms between integral schemes is purely inseparable. -/
theorem comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f.IsPurelyInseparableMorphism) (hg : g.IsPurelyInseparableMorphism) :
    (f ≫ g).IsPurelyInseparableMorphism := by
  have _ : IsFinite f := hf.1; have _ : IsFinite g := hg.1
  have _ : Surjective f := hf.2.1; have _ : Surjective g := hg.2.1
  have _ : IsDominant f := hf.isDominant; have _ : IsDominant g := hg.isDominant
  refine ⟨inferInstance, inferInstance, fun {_} ↦ ?_⟩
  let _ : Algebra Z.functionField Y.functionField := g.functionFieldAlgebra
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let _ : Algebra Z.functionField X.functionField := (f ≫ g).functionFieldAlgebra
  have _ : IsScalarTower Z.functionField Y.functionField X.functionField :=
    .of_algebraMap_eq fun z ↦ by
      change (f ≫ g).functionFieldMap z = _; rw [functionFieldMap_comp]; rfl
  have _ : IsPurelyInseparable Z.functionField Y.functionField := hg.2.2
  have _ : IsPurelyInseparable Y.functionField X.functionField := hf.2.2
  exact IsPurelyInseparable.trans Z.functionField Y.functionField X.functionField

end IsPurelyInseparableMorphism

/-- On any integral scheme `X`, `𝟙 X` is a purely inseparable morphism. -/
theorem isPurelyInseparableMorphism_id [IsIntegral X] : IsPurelyInseparableMorphism (𝟙 X) :=
  .of_isIso (𝟙 X)

/-- A morphism `g : X ⟶ Z` between integral schemes in prime characteristic `p`
(`hX : (p : Γ(X, ⊤)) = 0`) is **purely inseparable of height one** if it is purely inseparable and
factors the absolute Frobenius `X.frobenius p hX` through some scheme morphism `h : Z ⟶ X` (not
necessarily a morphism over a base field): `g ≫ h = X.frobenius p hX`. -/
@[expose] def IsHeightOnePurelyInseparable [IsIntegral X] [IsIntegral Z] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (g : X ⟶ Z) : Prop :=
  g.IsPurelyInseparableMorphism ∧ ∃ h : Z ⟶ X, g ≫ h = X.frobenius p hX

/-- Definitional equation for `IsHeightOnePurelyInseparable`. -/
theorem isHeightOnePurelyInseparable_def [IsIntegral X] [IsIntegral Z] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (g : X ⟶ Z) :
    g.IsHeightOnePurelyInseparable p hX =
      (g.IsPurelyInseparableMorphism ∧ ∃ h : Z ⟶ X, g ≫ h = X.frobenius p hX) := rfl

/-- Characterization of `IsHeightOnePurelyInseparable`. -/
@[grind =]
theorem isHeightOnePurelyInseparable_iff [IsIntegral X] [IsIntegral Z] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (g : X ⟶ Z) :
    g.IsHeightOnePurelyInseparable p hX ↔
      g.IsPurelyInseparableMorphism ∧ ∃ h : Z ⟶ X, g ≫ h = X.frobenius p hX := Iff.rfl

/-- Congruence lemma for `IsHeightOnePurelyInseparable`. -/
theorem isHeightOnePurelyInseparable_congr [IsIntegral X] [IsIntegral Z] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {g₁ g₂ : X ⟶ Z} (h : g₁ = g₂) :
    g₁.IsHeightOnePurelyInseparable p hX ↔ g₂.IsHeightOnePurelyInseparable p hX := by
  subst h; rfl

namespace IsHeightOnePurelyInseparable

theorem isPurelyInseparableMorphism [IsIntegral X] [IsIntegral Z] {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} {g : X ⟶ Z} (hg : g.IsHeightOnePurelyInseparable p hX) :
    g.IsPurelyInseparableMorphism := hg.1

theorem exists_factor_frobenius [IsIntegral X] [IsIntegral Z] {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} {g : X ⟶ Z} (hg : g.IsHeightOnePurelyInseparable p hX) :
    ∃ h : Z ⟶ X, g ≫ h = X.frobenius p hX := hg.2

/-- Every isomorphism between integral schemes in characteristic `p` is purely inseparable of
height one. -/
theorem of_isIso [IsIntegral X] [IsIntegral Z] (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (g : X ⟶ Z) [IsIso g] : g.IsHeightOnePurelyInseparable p hX :=
  ⟨.of_isIso g, inv g ≫ X.frobenius p hX,
    by rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩

/-- If `g : X ⟶ Z` is a surjective morphism into a reduced scheme in characteristic `p` and
`h : Z ⟶ X` satisfies `g ≫ h = X.frobenius p hX`, then `h ≫ g = Z.frobenius p hZ`. -/
theorem factor_comp_eq_frobenius [IsReduced Z] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0) {g : X ⟶ Z} [Surjective g]
    {h : Z ⟶ X} (hgh : g ≫ h = X.frobenius p hX) :
    h ≫ g = Z.frobenius p hZ := by
  have _ : Epi g := epi_of_surjective_of_app_injective g fun U ↦ by
    rw [injective_iff_map_eq_zero]; intro s hs; apply eq_zero_of_basicOpen_eq_bot s
    have hpre : g ⁻¹ᵁ Z.basicOpen s = ⊥ := by
      rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero]
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ False.elim hy⟩
    obtain ⟨x, rfl⟩ := g.surjective y; have hx : x ∈ g ⁻¹ᵁ Z.basicOpen s := hy; rwa [hpre] at hx
  rw [← cancel_epi g, ← Category.assoc, hgh]
  exact Scheme.frobenius_naturality hX hZ g

end IsHeightOnePurelyInseparable

/-- On any integral scheme `X` in characteristic `p`, `𝟙 X` is purely inseparable of height one. -/
theorem isHeightOnePurelyInseparable_id [IsIntegral X] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) : IsHeightOnePurelyInseparable p hX (𝟙 X) := .of_isIso p hX (𝟙 X)

/-- Over a perfect ring `R` of characteristic `p`, the absolute Frobenius `X.frobenius p hX` of
an integral scheme `X` locally of finite type over `Spec (.of R)` is height-one purely
inseparable. -/
theorem isHeightOnePurelyInseparable_frobenius [IsIntegral X] (p : ℕ) [Fact p.Prime]
    {R : Type u} [CommRing R] [ExpChar R p] [PerfectRing R p]
    (π : X ⟶ Spec (.of R)) [LocallyOfFiniteType π] (hX : (p : Γ(X, ⊤)) = 0) :
    (X.frobenius p hX).IsHeightOnePurelyInseparable p hX :=
  have _ : IsFrobCover (X.frobenius p hX) := X.isFrobCover_frobenius π hX
  ⟨.of_isFrobCover (X.frobenius p hX), 𝟙 X, Category.comp_id _⟩

end HeightOnePurelyInseparable

/-! ### 5. `[Nontrivial]` witnesses on `𝔸¹` over `𝔽_p` -/

section Witnesses

open scoped Polynomial

private lemma natCast_spec_top_eq_zero {R : Type u} [CommRing R] (p : ℕ) [CharP R p] :
    (p : Γ(Spec (.of R), ⊤)) = 0 := by
  simpa only [map_natCast, map_zero] using
    congrArg (Scheme.ΓSpecIso (.of R)).inv.hom (CharP.cast_eq_zero R p)

/-- On the nontrivial integral affine line `X = Spec (.of (ZMod p)[X])` over `Spec (.of (ZMod p))`,
the identity morphism is separable with trivial foliation `⊥`, whereas the absolute Frobenius
`X.frobenius p hX` is a non-separable height-one purely inseparable `(ZMod p)`-morphism whose
morphism foliation is `⊤ ≠ ⊥`. -/
theorem affineLine_zmod_morphismFoliation_witness (p : ℕ) [Fact p.Prime] :
    let X : Scheme.{0} := Spec (.of (ZMod p)[X])
    let S : Scheme.{0} := Spec (.of (ZMod p))
    let _ : Scheme.Over X S :=
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))⟩
    Nontrivial X ∧
      TangentSubsheaf.morphismFoliation S (𝟙 X) = ⊥ ∧
      IsSeparableMorphism (𝟙 X) ∧
      (⊤ : (X ↘ S).TangentSubsheaf) ≠ ⊥ ∧
      ∃ (hX : (p : Γ(X, ⊤)) = 0),
        (X.frobenius p hX).IsOver S ∧
        TangentSubsheaf.morphismFoliation S (X.frobenius p hX) = ⊤ ∧
        (X.frobenius p hX).IsHeightOnePurelyInseparable p hX ∧
        ∃ (_ : IsDominant (X.frobenius p hX)), ¬ (X.frobenius p hX).IsSeparableMorphism := by
  let X : Scheme.{0} := Spec (.of (ZMod p)[X])
  let S : Scheme.{0} := Spec (.of (ZMod p))
  let _ : Scheme.Over X S :=
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))⟩
  have hX : (p : Γ(X, ⊤)) = 0 := natCast_spec_top_eq_zero p
  have hS : (p : Γ(S, ⊤)) = 0 := natCast_spec_top_eq_zero p
  have hfrob_over : (X.frobenius p hX).IsOver S := by
    refine ⟨?_⟩
    change X.frobenius p hX ≫ Spec.map (CommRingCat.ofHom Polynomial.C) =
      Spec.map (CommRingCat.ofHom Polynomial.C)
    rw [Scheme.frobenius_naturality hX hS (Spec.map (CommRingCat.ofHom Polynomial.C))]
    have hid : S.frobenius p hS = 𝟙 S := by
      rw [← Scheme.Spec_map_powRingHom (.of (ZMod p)) (CharP.cast_eq_zero (ZMod p) p)]
      have hpow : TauCeti.powRingHom (CommRingCat.of (ZMod p)) p
          (CharP.cast_eq_zero (ZMod p) p) = RingHom.id (ZMod p) := by
        ext x; rw [TauCeti.powRingHom_apply]; exact ZMod.pow_card x
      change Spec.map (CommRingCat.ofHom (TauCeti.powRingHom _ p _)) = 𝟙 S
      rw [hpow]; exact Spec.map_id _
    rw [hid, Category.comp_id]
  let _ := hfrob_over
  have hlft : LocallyOfFiniteType (X ↘ S) := by
    change LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X])))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let _ := hlft
  have htop_ne_bot : (⊤ : (X ↘ S).TangentSubsheaf) ≠ ⊥ := by
    intro hEq
    have htop_aff : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
    let _ : Algebra (ZMod p) Γ(X, ⊤) :=
      ((X.baseRingToStructurePresheaf (ZMod p)).app (op ⊤)).hom.toAlgebra
    let eΓ : Γ(X, ⊤) ≃ₐ[ZMod p] (ZMod p)[X] :=
      { (Scheme.ΓSpecIso (.of (ZMod p)[X])).commRingCatIsoToRingEquiv with
        commutes' := fun c ↦ by
          change (Scheme.ΓSpecIso (.of (ZMod p)[X])).hom
            (((X.baseRingToStructurePresheaf (ZMod p)).app (op ⊤)) c) = Polynomial.C c
          rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
          have hnat := ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_inv_naturality
              (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))) c
          rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
          change (Scheme.ΓSpecIso (.of (ZMod p)[X])).hom
            ((Spec.map (CommRingCat.ofHom Polynomial.C)).appTop
              ((Scheme.ΓSpecIso (.of (ZMod p))).inv c)) = Polynomial.C c
          rw [← hnat]
          exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of (ZMod p)[X])) (Polynomial.C c) }
    let dX : _root_.Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X] :=
      { toLinearMap := Polynomial.derivative
        map_one_eq_zero' := Polynomial.derivative_one
        leibniz' := fun a b ↦ by
          change Polynomial.derivative (a * b) =
            a * Polynomial.derivative b + b * Polynomial.derivative a
          rw [Polynomial.derivative_mul]; ring }
    let D : _root_.Derivation (ZMod p) Γ(X, ⊤) Γ(X, ⊤) :=
      { toLinearMap :=
          { toFun := fun a ↦ eΓ.symm (dX (eΓ a))
            map_add' := fun a b ↦ by simp
            map_smul' := fun c a ↦ by simp }
        map_one_eq_zero' := by simp
        leibniz' := fun a b ↦ by simp [dX.leibniz, smul_eq_mul] }
    let ν := (Derivation.affineEquiv (ZMod p) htop_aff).symm D
    have hν0 : ν = 0 := TangentSubsheaf.mem_bot_iff.mp (hEq ▸ TangentSubsheaf.mem_top ν)
    have hev : ν.evalOpen le_rfl (eΓ.symm Polynomial.X) = 0 := by
      rw [hν0, Derivation.zero_evalOpen]
    rw [Derivation.evalOpen_affineEquiv_symm] at hev
    have h1 : (1 : (ZMod p)[X]) = 0 := by
      simpa [D, dX] using congrArg eΓ hev
    exact one_ne_zero h1
  have hho : (X.frobenius p hX).IsHeightOnePurelyInseparable p hX :=
    isHeightOnePurelyInseparable_frobenius p (X ↘ S) hX
  have hdom : IsDominant (X.frobenius p hX) := hho.1.isDominant
  refine ⟨nontrivial_Spec_polynomial_zmod p, TangentSubsheaf.morphismFoliation_id S,
    isSeparableMorphism_id X, htop_ne_bot, hX, hfrob_over,
    TangentSubsheaf.morphismFoliation_frobenius S p hX, hho, hdom, fun hsep ↦ ?_⟩
  have hbot := (TangentSubsheaf.morphismFoliation_eq_bot_iff_isSeparableMorphism (ZMod p)
    (X.frobenius p hX)).mpr hsep
  rw [TangentSubsheaf.morphismFoliation_frobenius S p hX] at hbot
  exact htop_ne_bot hbot

/-- Negative witness for `IsPurelyInseparableMorphism` and `IsHeightOnePurelyInseparable` on the
nontrivial affine line `Spec (.of (ZMod p)[X])` over `Spec (.of (ZMod p))`: the structure morphism
`Spec (.of (ZMod p)[X]) ⟶ Spec (.of (ZMod p))` is not finite, hence neither purely inseparable nor
height-one purely inseparable. -/
theorem not_isPurelyInseparableMorphism_spec_polynomial (p : ℕ) [Fact p.Prime] :
    let X : Scheme.{0} := Spec (.of (ZMod p)[X])
    let S : Scheme.{0} := Spec (.of (ZMod p))
    let π : X ⟶ S := Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))
    ¬ π.IsPurelyInseparableMorphism ∧
      ∀ (hX : (p : Γ(X, ⊤)) = 0), ¬ π.IsHeightOnePurelyInseparable p hX :=
  ⟨fun h ↦ not_isFinite_SpecMap_polynomial_C (ZMod p) h.1,
    fun _ h ↦ not_isFinite_SpecMap_polynomial_C (ZMod p) h.1.1⟩

end Witnesses

end Scheme.Hom

end AlgebraicGeometry
