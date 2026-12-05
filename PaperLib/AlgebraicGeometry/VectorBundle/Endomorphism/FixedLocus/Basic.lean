module

public import PaperLib.AlgebraicGeometry.Morphisms.RelativeGraph
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic

import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Basic

/-!
# Fixed-Point Subschemes, Periodic Iterate Inclusions, and Affine Presentations

For a scheme endomorphism `f : X ⟶ X`, the categorical equalizer
`f.fixedLocus := Limits.equalizer f (𝟙 X)` with monomorphic immersion
`f.fixedLocusι : f.fixedLocus ⟶ X` retains nilpotent multiplicity and residue-field twists.
This module develops difference ideals of ring endomorphisms, the fixed-point and `n`-periodic
subschemes, their universal Hom and relative `ValuedPoint` equivalences, closed-immersion
structure over separated morphisms and separated schemes, base-change compatibility, divisibility
inclusions for `m ∣ n`, the identity isomorphism `Fix(𝟙 X) ≅ X`, and the affine coinvariant
presentation `Spec (A ⧸ φ.diffIdeal) ≅ Fix(Spec φ)`.

## Main declarations

* `RingHom.diffIdeal`: the difference ideal `⟨φ a - a | a ∈ A⟩` of a commutative ring endomorphism.
* `AlgebraicGeometry.Scheme.Hom.fixedLocus`, `AlgebraicGeometry.Scheme.Hom.fixedLocusι`,
  `AlgebraicGeometry.Scheme.Hom.fixedLocusLift`, `AlgebraicGeometry.Scheme.Hom.fixedLocusHomEquiv`,
  `AlgebraicGeometry.Scheme.Hom.fixedLocusValuedPointEquiv`,
  `AlgebraicGeometry.Scheme.Hom.isPullback_fixedLocusι_diagonal`,
  `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_fixedLocusι`, and
  `AlgebraicGeometry.Scheme.Hom.fixedLocusBaseChangeIso`: categorical fixed-point subscheme,
  universal properties, closed-immersion structure, and base change.
* `AlgebraicGeometry.Scheme.Hom.periodicLocus`, `AlgebraicGeometry.Scheme.Hom.periodicLocusι`,
  `AlgebraicGeometry.Scheme.Hom.periodicLocusOneIso`,
  `AlgebraicGeometry.Scheme.Hom.periodicLocusInclusion`, and
  `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_periodicLocusInclusion`: `n`-periodic subschemes
  and closed divisibility inclusions for `m ∣ n`.
* `AlgebraicGeometry.Scheme.fixedLocusIdIso`: canonical isomorphism `Fix(𝟙 X) ≅ X`.
* `AlgebraicGeometry.Spec.fixedLocusIso` and `AlgebraicGeometry.Spec.range_fixedLocusι`:
  affine difference-ideal presentation and set-theoretic zero-locus identification.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
universe u

/-! ### Difference ideals of ring endomorphisms -/

namespace RingHom
section DiffIdeal
variable {A B : Type*} [CommRing A] [CommRing B]
/-- The difference ideal `I_φ = ⟨φ a - a | a ∈ A⟩` of a commutative ring endomorphism `φ`. -/
def diffIdeal (φ : A →+* A) : Ideal A := Ideal.span (Set.range fun a : A ↦ φ a - a)

/-- Definitional equation unfolding `RingHom.diffIdeal` as the ideal spanned by `φ a - a`. -/
theorem diffIdeal_def (φ : A →+* A) :
    φ.diffIdeal = Ideal.span (Set.range fun a : A ↦ φ a - a) := by rfl

/-- Every difference `φ a - a` belongs to the difference ideal `φ.diffIdeal`. -/
@[simp] theorem sub_mem_diffIdeal (φ : A →+* A) (a : A) : φ a - a ∈ φ.diffIdeal :=
  Ideal.subset_span ⟨a, rfl⟩

/-- A ring homomorphism `ψ : A →+* B` equalizes `φ` and `id` iff `φ.diffIdeal ≤ RingHom.ker ψ`. -/
theorem comp_eq_iff_diffIdeal_le_ker (φ : A →+* A) (ψ : A →+* B) :
    ψ.comp φ = ψ ↔ φ.diffIdeal ≤ RingHom.ker ψ := by
  refine ⟨fun h ↦ Ideal.span_le.mpr ?_, fun h ↦ RingHom.ext fun a ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact RingHom.congr_fun h a
  · rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
    exact h (φ.sub_mem_diffIdeal a)

/-- The quotient map modulo `I` equalizes `φ` and `id` iff `φ.diffIdeal ≤ I`. -/
theorem quotientMk_comp_eq_iff (φ : A →+* A) (I : Ideal A) :
    (Ideal.Quotient.mk I).comp φ = Ideal.Quotient.mk I ↔ φ.diffIdeal ≤ I := by
  rw [φ.comp_eq_iff_diffIdeal_le_ker, Ideal.mk_ker]

/-- Quotienting by `φ.diffIdeal` equalizes `φ` with the identity endomorphism. -/
@[simp] theorem quotientMk_diffIdeal_comp (φ : A →+* A) :
    (Ideal.Quotient.mk φ.diffIdeal).comp φ = Ideal.Quotient.mk φ.diffIdeal :=
  (φ.quotientMk_comp_eq_iff φ.diffIdeal).mpr le_rfl

/-- The difference ideal of the identity ring endomorphism is `⊥`. -/
@[simp] theorem diffIdeal_id : (RingHom.id A).diffIdeal = ⊥ := by
  rw [diffIdeal_def, Ideal.span_eq_bot]; rintro _ ⟨a, rfl⟩; exact sub_self a
end DiffIdeal
end RingHom

/-! ### Fixed-point subschemes, periodic subschemes, universal properties, and base change -/

namespace AlgebraicGeometry
namespace Scheme.Hom
section FixedAndPeriodic
variable {X S T : Scheme.{u}}
/-- The fixed-point scheme `Fix(f) := Eq(f, 𝟙 X)` of a scheme endomorphism `f : X ⟶ X`. -/
@[expose] def fixedLocus (f : X ⟶ X) : Scheme.{u} := Limits.equalizer f (𝟙 X)

/-- Definitional equation identifying `f.fixedLocus` with `Limits.equalizer f (𝟙 X)`. -/
theorem fixedLocus_def (f : X ⟶ X) : f.fixedLocus = Limits.equalizer f (𝟙 X) := rfl

/-- The canonical immersion `ι_f : f.fixedLocus ⟶ X` from the fixed-point scheme into `X`. -/
@[expose] def fixedLocusι (f : X ⟶ X) : f.fixedLocus ⟶ X := Limits.equalizer.ι f (𝟙 X)

/-- Definitional equation identifying `f.fixedLocusι` with `Limits.equalizer.ι f (𝟙 X)`. -/
theorem fixedLocusι_def (f : X ⟶ X) : f.fixedLocusι = Limits.equalizer.ι f (𝟙 X) := rfl

/-- Canonical `S`-scheme structure on `f.fixedLocus` inherited from `X` via `f.fixedLocusι`. -/
instance instOverFixedLocus [X.Over S] (f : X ⟶ X) : f.fixedLocus.Over S :=
  ⟨f.fixedLocusι ≫ (X ↘ S)⟩

/-- Compatibility of `f.fixedLocusι` with the inherited `S`-scheme structure. -/
instance instIsOverFixedLocusι [X.Over S] (f : X ⟶ X) : f.fixedLocusι.IsOver S := ⟨rfl⟩

/-- The canonical inclusion `f.fixedLocusι` is fixed under postcomposition with `f`. -/
@[reassoc (attr := simp), grind =] theorem fixedLocusι_comp (f : X ⟶ X) :
    f.fixedLocusι ≫ f = f.fixedLocusι :=
  (Limits.equalizer.condition f (𝟙 X)).trans (Category.comp_id _)

/-- Every point in the image of `f.fixedLocusι` is set-theoretically fixed by `f`. -/
@[simp, grind =] theorem fixedLocusι_apply_fixed (f : X ⟶ X) (z : f.fixedLocus) :
    f (f.fixedLocusι z) = f.fixedLocusι z := by rw [← Scheme.Hom.comp_apply, f.fixedLocusι_comp]

/-- The canonical inclusion `f.fixedLocusι` is a categorical monomorphism. -/
instance instMonoFixedLocusι (f : X ⟶ X) : Mono f.fixedLocusι :=
  inferInstanceAs (Mono (Limits.equalizer.ι f (𝟙 X)))

/-- Unconditionally, the canonical inclusion `f.fixedLocusι` is an immersion of schemes. -/
instance instIsImmersionFixedLocusι (f : X ⟶ X) : IsImmersion f.fixedLocusι :=
  inferInstanceAs (IsImmersion (Limits.equalizer.ι f (𝟙 X)))

/-- Universal lift of a morphism `g : T ⟶ X` satisfying `g ≫ f = g` to `T ⟶ f.fixedLocus`. -/
@[expose] def fixedLocusLift (f : X ⟶ X) (g : T ⟶ X) (hg : g ≫ f = g) : T ⟶ f.fixedLocus :=
  Limits.equalizer.lift g (hg.trans (Category.comp_id g).symm)

/-- Definitional equation unfolding `f.fixedLocusLift` as a `Limits.equalizer.lift`. -/
theorem fixedLocusLift_def (f : X ⟶ X) (g : T ⟶ X) (hg : g ≫ f = g) :
    f.fixedLocusLift g hg = Limits.equalizer.lift g (hg.trans (Category.comp_id g).symm) := rfl

/-- Composing `f.fixedLocusLift g hg` with `f.fixedLocusι` recovers `g`. -/
@[reassoc (attr := simp), grind =] theorem fixedLocusLift_ι (f : X ⟶ X) (g : T ⟶ X)
    (hg : g ≫ f = g) : f.fixedLocusLift g hg ≫ f.fixedLocusι = g :=
  Limits.equalizer.lift_ι g (hg.trans (Category.comp_id g).symm)

/-- Morphisms into `f.fixedLocus` are determined by postcomposition with `f.fixedLocusι`. -/
theorem fixedLocus_hom_ext {f : X ⟶ X} {h₁ h₂ : T ⟶ f.fixedLocus}
    (h : h₁ ≫ f.fixedLocusι = h₂ ≫ f.fixedLocusι) : h₁ = h₂ := Limits.equalizer.hom_ext h

/-- Universal bijection identifying `T ⟶ f.fixedLocus` with `{g : T ⟶ X // g ≫ f = g}`. -/
def fixedLocusHomEquiv (f : X ⟶ X) (T : Scheme.{u}) :
    (T ⟶ f.fixedLocus) ≃ {g : T ⟶ X // g ≫ f = g} where
  toFun h := ⟨h ≫ f.fixedLocusι, by rw [Category.assoc, f.fixedLocusι_comp]⟩
  invFun g := f.fixedLocusLift g.1 g.2
  left_inv _ := fixedLocus_hom_ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- The forward map of `f.fixedLocusHomEquiv T` postcomposes with `f.fixedLocusι`. -/
@[simp, grind =] theorem fixedLocusHomEquiv_apply_coe (f : X ⟶ X) (T : Scheme.{u})
    (h : T ⟶ f.fixedLocus) : (f.fixedLocusHomEquiv T h : T ⟶ X) = h ≫ f.fixedLocusι := by rfl

/-- The inverse map of `f.fixedLocusHomEquiv T` lifts a fixed morphism via `fixedLocusLift`. -/
@[simp, grind =] theorem fixedLocusHomEquiv_symm_apply (f : X ⟶ X) (T : Scheme.{u})
    (g : {g : T ⟶ X // g ≫ f = g}) :
    (f.fixedLocusHomEquiv T).symm g = f.fixedLocusLift g.1 g.2 := by rfl

/-- Relative `ValuedPoint` equivalence between `f.fixedLocusι ≫ π` and `f`-fixed valued points. -/
def fixedLocusValuedPointEquiv (f : X ⟶ X) (π : X ⟶ S) (g : T ⟶ S) :
    (f.fixedLocusι ≫ π).ValuedPoint g ≃ {x : π.ValuedPoint g // x.hom ≫ f = x.hom} where
  toFun z := ⟨ValuedPoint.mk (z.hom ≫ f.fixedLocusι) (by rw [Category.assoc, z.comp_eq]), by simp⟩
  invFun x := ValuedPoint.mk (f.fixedLocusLift x.1.hom x.2)
    (by rw [← Category.assoc, fixedLocusLift_ι, x.1.comp_eq])
  left_inv _ := ValuedPoint.ext (fixedLocus_hom_ext (by simp))
  right_inv _ := Subtype.ext (ValuedPoint.ext (by simp))

/-- Underlying morphism formula for the forward map of `f.fixedLocusValuedPointEquiv`. -/
@[simp, grind =] theorem fixedLocusValuedPointEquiv_apply_coe_hom (f : X ⟶ X) (π : X ⟶ S)
    (g : T ⟶ S) (z : (f.fixedLocusι ≫ π).ValuedPoint g) :
    ((f.fixedLocusValuedPointEquiv π g z : π.ValuedPoint g).hom) = z.hom ≫ f.fixedLocusι := by rfl

/-- Underlying morphism formula for the inverse map of `f.fixedLocusValuedPointEquiv`. -/
@[simp, grind =] theorem fixedLocusValuedPointEquiv_symm_apply_hom (f : X ⟶ X) (π : X ⟶ S)
    (g : T ⟶ S) (x : {x : π.ValuedPoint g // x.hom ≫ f = x.hom}) :
    ((f.fixedLocusValuedPointEquiv π g).symm x).hom = f.fixedLocusLift x.1.hom x.2 := by rfl

/-- Bridge relating `pullback.lift (𝟙 X) f` to `f.graphOver π` when `h : f ≫ π = π`. -/
theorem pullback_lift_id_eq_graphOver_comp (f : X ⟶ X) (π : X ⟶ S) (h : f ≫ π = π) :
    pullback.lift (𝟙 X) f ((Category.id_comp π).trans h.symm) =
      f.graphOver π ≫ (pullback.congrHom h rfl).hom := by apply pullback.hom_ext <;> simp

/-- Cartesian pullback square identifying `f.fixedLocusι` as the fiber product of the relative
graph `pullback.lift (𝟙 X) f` and `pullback.diagonal π` in `X ×_S X`. -/
theorem isPullback_fixedLocusι_diagonal (f : X ⟶ X) (π : X ⟶ S) (h : f ≫ π = π) :
    IsPullback f.fixedLocusι f.fixedLocusι
      (pullback.lift (𝟙 X) f ((Category.id_comp π).trans h.symm)) (pullback.diagonal π) := by
  have hs : ∀ (s : PullbackCone
      (pullback.lift (𝟙 X) f ((Category.id_comp π).trans h.symm)) (pullback.diagonal π)),
      s.fst ≫ f = s.fst := fun s ↦ by
    have h₁ := congrArg (· ≫ pullback.fst π π) s.condition
    have h₂ := congrArg (· ≫ pullback.snd π π) s.condition
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd, Category.comp_id] at h₁ h₂; exact h₂.trans h₁.symm
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by apply pullback.hom_ext <;> simp)
    (fun s ↦ f.fixedLocusLift s.fst (hs s)) (fun s ↦ f.fixedLocusLift_ι s.fst (hs s))
    (fun s ↦ (f.fixedLocusLift_ι s.fst (hs s)).trans (by
      simpa using congrArg (· ≫ pullback.fst π π) s.condition))
    (fun s _ hm _ ↦ fixedLocus_hom_ext (hm.trans (f.fixedLocusLift_ι s.fst (hs s)).symm)))

/-- Over separated `π : X ⟶ S`, `f.fixedLocusι` is a closed immersion when `f ≫ π = π`. -/
theorem isClosedImmersion_fixedLocusι (f : X ⟶ X) (π : X ⟶ S) [IsSeparated π] (h : f ≫ π = π) :
    IsClosedImmersion f.fixedLocusι :=
  MorphismProperty.of_isPullback (f.isPullback_fixedLocusι_diagonal π h).flip inferInstance

/-- On a separated scheme `X`, `f.fixedLocusι` is a closed immersion for every `f : X ⟶ X`. -/
instance instIsClosedImmersionFixedLocusι [X.IsSeparated] (f : X ⟶ X) :
    IsClosedImmersion f.fixedLocusι :=
  inferInstanceAs (IsClosedImmersion (Limits.equalizer.ι f (𝟙 X)))

/-- The `n`-periodic subscheme `Fix(f^{[n]}) := Fix(((End.of f) ^ n).asHom)` of `f : X ⟶ X`. -/
@[expose] def periodicLocus (f : X ⟶ X) (n : ℕ) : Scheme.{u} := (((End.of f) ^ n).asHom).fixedLocus

/-- Definitional equation expressing `f.periodicLocus n` as the fixed locus of `f^n`. -/
theorem periodicLocus_def (f : X ⟶ X) (n : ℕ) :
    f.periodicLocus n = (((End.of f) ^ n).asHom).fixedLocus := rfl

/-- The canonical immersion `f.periodicLocus n ⟶ X` from the `n`-periodic subscheme into `X`. -/
@[expose] def periodicLocusι (f : X ⟶ X) (n : ℕ) : f.periodicLocus n ⟶ X :=
  (((End.of f) ^ n).asHom).fixedLocusι

/-- Definitional equation expressing `f.periodicLocusι n` as the fixed-locus inclusion of `f^n`. -/
theorem periodicLocusι_def (f : X ⟶ X) (n : ℕ) :
    f.periodicLocusι n = (((End.of f) ^ n).asHom).fixedLocusι := rfl

/-- The canonical inclusion `f.periodicLocusι n` is a categorical monomorphism. -/
instance instMonoPeriodicLocusι (f : X ⟶ X) (n : ℕ) : Mono (f.periodicLocusι n) :=
  inferInstanceAs (Mono ((((End.of f) ^ n).asHom).fixedLocusι))

/-- Unconditionally, `f.periodicLocusι n` is an immersion of schemes. -/
instance instIsImmersionPeriodicLocusι (f : X ⟶ X) (n : ℕ) : IsImmersion (f.periodicLocusι n) :=
  inferInstanceAs (IsImmersion ((((End.of f) ^ n).asHom).fixedLocusι))

/-- The `0`-periodic subscheme of `f` coincides with the fixed locus of `𝟙 X`. -/
@[simp, grind =] theorem periodicLocus_zero (f : X ⟶ X) : f.periodicLocus 0 = fixedLocus (𝟙 X) :=
  rfl

/-- The `0`-periodic inclusion of `f` coincides with `fixedLocusι (𝟙 X)`. -/
@[simp, grind =] theorem periodicLocusι_zero (f : X ⟶ X) :
    f.periodicLocusι 0 = fixedLocusι (𝟙 X) := rfl

/-- At `n = 1`, `f.periodicLocus 1` coincides with `f.fixedLocus`. -/
theorem periodicLocus_one (f : X ⟶ X) : f.periodicLocus 1 = f.fixedLocus := by
  rw [periodicLocus_def, pow_one]

/-- Canonical isomorphism identifying `f.periodicLocus 1` with `f.fixedLocus` over `X`. -/
def periodicLocusOneIso (f : X ⟶ X) : f.periodicLocus 1 ≅ f.fixedLocus :=
  eqToIso f.periodicLocus_one

/-- Definitional equation unfolding `f.periodicLocusOneIso` as `eqToIso f.periodicLocus_one`. -/
theorem periodicLocusOneIso_def (f : X ⟶ X) :
    f.periodicLocusOneIso = eqToIso f.periodicLocus_one := by rfl

/-- Compatibility of `(f.periodicLocusOneIso).hom` with the canonical immersions into `X`. -/
@[reassoc (attr := simp)] theorem periodicLocusOneIso_hom_ι (f : X ⟶ X) :
    (f.periodicLocusOneIso).hom ≫ f.fixedLocusι = f.periodicLocusι 1 := by
  rw [periodicLocusOneIso_def, periodicLocusι_def]
  have h : (End.of f ^ 1).asHom = f := by rw [pow_one]
  cases h; exact Category.id_comp _

/-- Compatibility of `(f.periodicLocusOneIso).inv` with the canonical immersions into `X`. -/
@[reassoc (attr := simp)] theorem periodicLocusOneIso_inv_ι (f : X ⟶ X) :
    (f.periodicLocusOneIso).inv ≫ f.periodicLocusι 1 = f.fixedLocusι := by
  rw [← periodicLocusOneIso_hom_ι, Iso.inv_hom_id_assoc]

private abbrev baseChangeEnd {S' : Scheme.{u}} (f : X ⟶ X) (π : X ⟶ S) (hf : f ≫ π = π)
    (u : S' ⟶ S) : pullback π u ⟶ pullback π u :=
  pullback.map π u π u f (𝟙 S') (𝟙 S) ((Category.comp_id π).trans hf.symm)
    ((Category.comp_id u).trans (Category.id_comp u).symm)

/-- Base change of fixed-point subschemes: `Fix(f_{S'}) ≅ pullback (f.fixedLocusι ≫ π) u`. -/
def fixedLocusBaseChangeIso {S' : Scheme.{u}} (f : X ⟶ X) (π : X ⟶ S) (hf : f ≫ π = π)
    (u : S' ⟶ S) :
    (pullback.map π u π u f (𝟙 S') (𝟙 S) ((Category.comp_id π).trans hf.symm)
        ((Category.comp_id u).trans (Category.id_comp u).symm)).fixedLocus ≅
      pullback (f.fixedLocusι ≫ π) u where
  hom := pullback.lift
    (f.fixedLocusLift ((baseChangeEnd f π hf u).fixedLocusι ≫ pullback.fst π u) <| by
      have hfst : baseChangeEnd f π hf u ≫ pullback.fst π u = pullback.fst π u ≫ f := by
        simp [baseChangeEnd]
      rw [Category.assoc, ← hfst, ← Category.assoc, (baseChangeEnd f π hf u).fixedLocusι_comp])
    ((baseChangeEnd f π hf u).fixedLocusι ≫ pullback.snd π u)
    (by rw [fixedLocusLift_ι_assoc, Category.assoc, pullback.condition, Category.assoc])
  inv := (baseChangeEnd f π hf u).fixedLocusLift
    (pullback.map (f.fixedLocusι ≫ π) u π u f.fixedLocusι (𝟙 S') (𝟙 S)
      (Category.comp_id _) ((Category.comp_id u).trans (Category.id_comp u).symm))
    (by apply pullback.hom_ext <;> simp [baseChangeEnd])
  hom_inv_id := fixedLocus_hom_ext
    (by apply pullback.hom_ext <;> simp [baseChangeEnd, Category.assoc])
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [← cancel_mono f.fixedLocusι]; simp [Category.assoc]
    · simp [Category.assoc]

/-- Compatibility of `(f.fixedLocusBaseChangeIso π hf u).hom` with the canonical immersions
into `pullback π u`. -/
@[reassoc (attr := simp)] theorem fixedLocusBaseChangeIso_hom_comp {S' : Scheme.{u}} (f : X ⟶ X)
    (π : X ⟶ S) (hf : f ≫ π = π) (u : S' ⟶ S) :
    (f.fixedLocusBaseChangeIso π hf u).hom ≫
        pullback.map (f.fixedLocusι ≫ π) u π u f.fixedLocusι (𝟙 S') (𝟙 S)
          (Category.comp_id _) ((Category.comp_id u).trans (Category.id_comp u).symm) =
      (pullback.map π u π u f (𝟙 S') (𝟙 S) ((Category.comp_id π).trans hf.symm)
          ((Category.comp_id u).trans (Category.id_comp u).symm)).fixedLocusι := by
  apply pullback.hom_ext <;> simp [fixedLocusBaseChangeIso, baseChangeEnd]

/-- Compatibility of `(f.fixedLocusBaseChangeIso π hf u).inv` with the canonical immersions
into `pullback π u`. -/
@[reassoc (attr := simp)] theorem fixedLocusBaseChangeIso_inv_ι {S' : Scheme.{u}} (f : X ⟶ X)
    (π : X ⟶ S) (hf : f ≫ π = π) (u : S' ⟶ S) :
    (f.fixedLocusBaseChangeIso π hf u).inv ≫
      (pullback.map π u π u f (𝟙 S') (𝟙 S) ((Category.comp_id π).trans hf.symm)
          ((Category.comp_id u).trans (Category.id_comp u).symm)).fixedLocusι =
      pullback.map (f.fixedLocusι ≫ π) u π u f.fixedLocusι (𝟙 S') (𝟙 S)
        (Category.comp_id _) ((Category.comp_id u).trans (Category.id_comp u).symm) := by
  rw [← f.fixedLocusBaseChangeIso_hom_comp π hf u, Iso.inv_hom_id_assoc]

private lemma comp_end_pow_asHom_eq {g : T ⟶ X} {f : X ⟶ X} {m : ℕ}
    (hg : g ≫ ((End.of f) ^ m).asHom = g) : ∀ k : ℕ, g ≫ ((End.of f) ^ (m * k)).asHom = g
  | 0 => by rw [Nat.mul_zero, pow_zero]; exact Category.comp_id g
  | k + 1 => by rw [Nat.mul_succ, pow_add, End.mul_asHom, ← Category.assoc, hg,
      comp_end_pow_asHom_eq hg k]

/-- Divisibility inclusion `ι_{f, m, n} : f.periodicLocus m ⟶ f.periodicLocus n` for `m ∣ n`. -/
def periodicLocusInclusion (f : X ⟶ X) {m n : ℕ} (h : m ∣ n) :
    f.periodicLocus m ⟶ f.periodicLocus n :=
  (((End.of f) ^ n).asHom).fixedLocusLift (f.periodicLocusι m) <| by
    obtain ⟨k, rfl⟩ := h; exact comp_end_pow_asHom_eq (((End.of f) ^ m).asHom).fixedLocusι_comp k

/-- Compatibility of `f.periodicLocusInclusion h` with the canonical immersions into `X`. -/
@[reassoc (attr := simp), grind =] theorem periodicLocusInclusion_ι (f : X ⟶ X) {m n : ℕ}
    (h : m ∣ n) : f.periodicLocusInclusion h ≫ f.periodicLocusι n = f.periodicLocusι m :=
  (((End.of f) ^ n).asHom).fixedLocusLift_ι _ _

/-- Every periodic-subscheme divisibility inclusion `f.periodicLocusInclusion h` is monic. -/
instance instMonoPeriodicLocusInclusion (f : X ⟶ X) {m n : ℕ} (h : m ∣ n) :
    Mono (f.periodicLocusInclusion h) := mono_of_mono_fac (f.periodicLocusInclusion_ι h)

/-- Reflexivity of periodic-subscheme divisibility inclusions. -/
@[simp, grind =] theorem periodicLocusInclusion_refl (f : X ⟶ X) (m : ℕ) :
    f.periodicLocusInclusion (dvd_refl m) = 𝟙 (f.periodicLocus m) := by
  rw [← cancel_mono (f.periodicLocusι m), periodicLocusInclusion_ι, Category.id_comp]

/-- Transitivity (composition compatibility) of periodic-subscheme divisibility inclusions. -/
@[reassoc (attr := simp), grind =] theorem periodicLocusInclusion_trans (f : X ⟶ X) {m n r : ℕ}
    (hmn : m ∣ n) (hnr : n ∣ r) :
    f.periodicLocusInclusion hmn ≫ f.periodicLocusInclusion hnr =
      f.periodicLocusInclusion (dvd_trans hmn hnr) := by
  rw [← cancel_mono (f.periodicLocusι r), Category.assoc, periodicLocusInclusion_ι,
    periodicLocusInclusion_ι, periodicLocusInclusion_ι]

/-- Over separated `π : X ⟶ S`, `f.periodicLocusInclusion h` is a closed immersion (`f ≫ π = π`). -/
theorem isClosedImmersion_periodicLocusInclusion (f : X ⟶ X) (π : X ⟶ S) [IsSeparated π]
    (hf : f ≫ π = π) {m n : ℕ} (h : m ∣ n) : IsClosedImmersion (f.periodicLocusInclusion h) := by
  have : IsClosedImmersion (f.periodicLocusι m) :=
    (((End.of f) ^ m).asHom).isClosedImmersion_fixedLocusι π (f.iterateHom_comp_eq hf m)
  have : IsClosedImmersion (f.periodicLocusι n) :=
    (((End.of f) ^ n).asHom).isClosedImmersion_fixedLocusι π (f.iterateHom_comp_eq hf n)
  have : IsClosedImmersion (f.periodicLocusInclusion h ≫ f.periodicLocusι n) := by
    rwa [f.periodicLocusInclusion_ι h]
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (f.periodicLocusInclusion h) (f.periodicLocusι n)

/-- On a separated scheme `X`, every `f.periodicLocusInclusion h` is a closed immersion. -/
instance instIsClosedImmersionPeriodicLocusInclusion [X.IsSeparated] (f : X ⟶ X) {m n : ℕ}
    (h : m ∣ n) : IsClosedImmersion (f.periodicLocusInclusion h) := by
  have : IsClosedImmersion (f.periodicLocusInclusion h ≫ f.periodicLocusι n) := by
    rw [f.periodicLocusInclusion_ι h]
    exact inferInstanceAs (IsClosedImmersion ((((End.of f) ^ m).asHom).fixedLocusι))
  have : IsClosedImmersion (f.periodicLocusι n) :=
    inferInstanceAs (IsClosedImmersion ((((End.of f) ^ n).asHom).fixedLocusι))
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (f.periodicLocusInclusion h) (f.periodicLocusι n)
end FixedAndPeriodic
end Scheme.Hom

section IdentityFixedLocus
/-- The canonical inclusion `(𝟙 X).fixedLocusι : (𝟙 X).fixedLocus ⟶ X` is an isomorphism. -/
instance instIsIsoFixedLocusιId (X : Scheme.{u}) : IsIso (𝟙 X : X ⟶ X).fixedLocusι :=
  ⟨(𝟙 X : X ⟶ X).fixedLocusLift (𝟙 X) (Category.id_comp _),
    Scheme.Hom.fixedLocus_hom_ext (by simp), by simp⟩
namespace Scheme
/-- Canonical isomorphism `Fix(𝟙 X) ≅ X` for the identity endomorphism of a scheme `X`. -/
def fixedLocusIdIso (X : Scheme.{u}) : (𝟙 X : X ⟶ X).fixedLocus ≅ X where
  hom := (𝟙 X : X ⟶ X).fixedLocusι
  inv := (𝟙 X : X ⟶ X).fixedLocusLift (𝟙 X) (Category.id_comp _)
  hom_inv_id := Hom.fixedLocus_hom_ext (by simp)
  inv_hom_id := by simp

/-- The forward morphism of `Scheme.fixedLocusIdIso X` is `(𝟙 X).fixedLocusι`. -/
@[simp, grind =] theorem fixedLocusIdIso_hom (X : Scheme.{u}) :
    (fixedLocusIdIso X).hom = (𝟙 X : X ⟶ X).fixedLocusι := by rfl

/-- The inverse morphism of `Scheme.fixedLocusIdIso X` is the universal lift of `𝟙 X`. -/
@[simp, grind =] theorem fixedLocusIdIso_inv (X : Scheme.{u}) :
    (fixedLocusIdIso X).inv =
      (𝟙 X : X ⟶ X).fixedLocusLift (𝟙 X) (Category.id_comp _) := by rfl
end Scheme
end IdentityFixedLocus

/-! ### Affine difference-ideal presentation of fixed-point subschemes -/

namespace Spec
section AffinePresentation
variable {A : Type u} [CommRing A]
private lemma hom_to_spec_eq {T : Scheme.{u}} {R : CommRingCat.{u}} (g : T ⟶ Spec R) :
    g = T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

private lemma quotientMk_diffIdeal_specMap_comp (φ : A →+* A) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal)) ≫
        Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.quotientMk_diffIdeal_comp]

private lemma fixedLocus_appTop_mem_ker (φ : A →+* A) :
    ∀ a ∈ φ.diffIdeal, ((Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec.map (CommRingCat.ofHom φ)).fixedLocusι.appTop).hom a = 0 := by
  refine ((φ.comp_eq_iff_diffIdeal_le_ker _).mp ?_)
  let f := Spec.map (CommRingCat.ofHom φ)
  have hnat : CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of A)).inv ≫ f.fixedLocusι.appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ f.fixedLocusι.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom φ),
      ← Scheme.Hom.comp_appTop, f.fixedLocusι_comp]
  exact RingHom.ext fun b ↦ ConcreteCategory.congr_hom hnat b

private def fixedLocusInv (φ : A →+* A) :
    (Spec.map (CommRingCat.ofHom φ)).fixedLocus ⟶ Spec (.of (A ⧸ φ.diffIdeal)) :=
  (Spec.map (CommRingCat.ofHom φ)).fixedLocus.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom <| Ideal.Quotient.lift φ.diffIdeal
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).fixedLocusι.appTop).hom
      (fixedLocus_appTop_mem_ker φ))

private lemma fixedLocusInv_comp_specMap (φ : A →+* A) :
    fixedLocusInv φ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal)) =
      (Spec.map (CommRingCat.ofHom φ)).fixedLocusι := by
  rw [fixedLocusInv, Category.assoc, ← Spec.map_comp]
  have hq : CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal) ≫
      CommRingCat.ofHom (Ideal.Quotient.lift φ.diffIdeal
        ((Scheme.ΓSpecIso (.of A)).inv ≫
          (Spec.map (CommRingCat.ofHom φ)).fixedLocusι.appTop).hom
        (fixedLocus_appTop_mem_ker φ)) =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).fixedLocusι.appTop := by
    ext a; rfl
  rw [hq, ← hom_to_spec_eq]

/-- Canonical affine fixed-locus isomorphism `Spec (A ⧸ φ.diffIdeal) ≅ Fix(Spec φ)`. -/
def fixedLocusIso (φ : A →+* A) :
    Spec (.of (A ⧸ φ.diffIdeal)) ≅ (Spec.map (CommRingCat.ofHom φ)).fixedLocus where
  hom := (Spec.map (CommRingCat.ofHom φ)).fixedLocusLift
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal)))
    (quotientMk_diffIdeal_specMap_comp φ)
  inv := fixedLocusInv φ
  hom_inv_id := by
    let q := CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal)
    have : IsClosedImmersion (Spec.map q) :=
      IsClosedImmersion.spec_of_surjective q Ideal.Quotient.mk_surjective
    rw [← cancel_mono (Spec.map q), Category.id_comp, Category.assoc,
      fixedLocusInv_comp_specMap, Scheme.Hom.fixedLocusLift_ι]
  inv_hom_id := Scheme.Hom.fixedLocus_hom_ext <| by
    rw [Category.id_comp, Category.assoc, Scheme.Hom.fixedLocusLift_ι, fixedLocusInv_comp_specMap]

/-- Compatibility of `(Spec.fixedLocusIso φ).hom` with the canonical immersions into
`Spec (.of A)`. -/
@[reassoc (attr := simp), grind =] theorem fixedLocusIso_hom_ι (φ : A →+* A) :
    (Spec.fixedLocusIso φ).hom ≫ (Spec.map (CommRingCat.ofHom φ)).fixedLocusι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal)) :=
  (Spec.map (CommRingCat.ofHom φ)).fixedLocusLift_ι _ (quotientMk_diffIdeal_specMap_comp φ)

/-- Compatibility of `(Spec.fixedLocusIso φ).inv` with the canonical immersions into
`Spec (.of A)`. -/
@[reassoc (attr := simp), grind =] theorem fixedLocusIso_inv_specMap (φ : A →+* A) :
    (Spec.fixedLocusIso φ).inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk φ.diffIdeal)) =
      (Spec.map (CommRingCat.ofHom φ)).fixedLocusι := by
  rw [← fixedLocusIso_hom_ι φ, Iso.inv_hom_id_assoc]

/-- Set-theoretic range of `(Spec.map (CommRingCat.ofHom φ)).fixedLocusι` as `zeroLocus`. -/
theorem range_fixedLocusι (φ : A →+* A) :
    Set.range (Spec.map (CommRingCat.ofHom φ)).fixedLocusι =
      PrimeSpectrum.zeroLocus (φ.diffIdeal : Set A) := by
  have hsurj := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (Spec.fixedLocusIso φ))).surjective
  rw [← hsurj.range_comp]
  change Set.range ((Spec.fixedLocusIso φ).hom ≫ (Spec.map (CommRingCat.ofHom φ)).fixedLocusι) = _
  rw [fixedLocusIso_hom_ι]
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk φ.diffIdeal)) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
end AffinePresentation
end Spec
end AlgebraicGeometry
