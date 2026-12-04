module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceMultiplicity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ExcellentNagata
public import PaperLib.AlgebraicGeometry.RegularLocus.Openness

import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Localization.Integral
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicRing.Quotient
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.KrullDimension.Equidimensional
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.RingTheory.UniversallyJapanese
import TauCeti.RingTheory.Nagata

/-!
# Properness, Nonempty Open Regular Locus, and Complete-Base 1D Curves

This module builds proper-morphism, J-2 permanence, separating-derivation regularity, and
complete-base 1-dimensional curve N-1 infrastructure on top of `HypersurfaceMultiplicity`:

* `AlgebraicGeometry.isClosedMap_blowupToBase`: blowup morphisms of locally Noetherian schemes are
  closed maps.
* `AlgebraicGeometry.IsEmbeddedBlowupTower.exists_ambient_isProper`: extracts an ambient proper
  morphism `W_n ⟶ W_0` compatible with the induced blowup tower on the hypersurface.
* `AlgebraicGeometry.IsJ2Scheme.of_embeddedBlowupTower`.
* `AlgebraicGeometry.HasNonemptyOpenRegular`: existence of a nonempty open inside `X.regularLocus`,
  proved from `[IsJ2Scheme X]`, from a separating derivation `E f ∉ (f)` on `Spec (S ⧸ (f))`, and
  preserved under strict transforms and embedded blowup towers.
* `AlgebraicGeometry.hasNonemptyOpenRegular_of_isProper_specLocal` and
  `AlgebraicGeometry.isN1_stalk_of_isProper_specComplete`: pure-proofs under standard Lean axioms
  (requiring no J-2
  assumption on the local base `S`) that every 1-dimensional integral Noetherian scheme proper over
  `Spec S` has a nonempty open regular locus (for any Noetherian local `S`) and N-1 stalks (for any
  complete Noetherian local `S`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry
open TauCeti.Excellence
open scoped Polynomial MvPolynomial

namespace AlgebraicGeometry

section ProperAndCurves

/-- The blowup morphism `I.blowupToBase : I.blowup ⟶ W` of any locally Noetherian scheme is a
closed map (as it is proper, hence universally closed). -/
theorem isClosedMap_blowupToBase {W : Scheme.{u}} [IsLocallyNoetherian W]
    (I : W.IdealSheafData) : IsClosedMap I.blowupToBase :=
  I.blowupToBase.isClosedMap

/-- On an integral scheme `X`, the generic point lies in every nonempty open subset `U`. -/
private theorem genericPoint_mem_of_nonempty_open {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} (hUne : (U : Set X).Nonempty) : genericPoint X ∈ U := by
  by_contra hnot
  obtain ⟨x, hx⟩ := hUne
  have hcl : closure ({genericPoint X} : Set X) ⊆ (U : Set X)ᶜ :=
    U.2.isClosed_compl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hnot)
  exact hcl (by rw [genericPoint_spec X]; trivial) hx

/-- On an integral scheme `X`, any nonzero ideal sheaf `C ≠ ⊥` has generic point outside
`C.support`. -/
private theorem genericPoint_notMem_support_of_ne_bot {X : Scheme.{u}} [IsIntegral X]
    (C : X.IdealSheafData) (hC : C ≠ ⊥) : genericPoint X ∉ (C.support : Set X) := by
  intro hmem
  have hne_top : C.stalkIdeal (genericPoint X) ≠ ⊤ :=
    (mem_support_iff_stalkIdeal_ne_top C (genericPoint X)).mp hmem
  let _ : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
  have hbot : C.stalkIdeal (genericPoint X) = ⊥ :=
    (Ideal.eq_bot_or_top (C.stalkIdeal (genericPoint X))).resolve_right hne_top
  apply hC
  apply Scheme.IdealSheafData.ext
  funext ⟨U, hU⟩
  change C.ideal ⟨U, hU⟩ = ⊥
  by_cases hUne : (U : Set X).Nonempty
  · have _ : Nonempty U := hUne.to_subtype
    have _ : IsDomain Γ(X, U) := inferInstance
    have hηU : genericPoint X ∈ U := genericPoint_mem_of_nonempty_open hUne
    ext t
    simp only [Ideal.mem_bot]
    refine ⟨fun ht ↦ ?_, fun h0 ↦ h0 ▸ Ideal.zero_mem _⟩
    have hgerm : X.presheaf.germ U (genericPoint X) hηU t = 0 := by
      have hm : X.presheaf.germ U (genericPoint X) hηU t ∈ C.stalkIdeal (genericPoint X) := by
        rw [C.stalkIdeal_eq_map_germ ⟨U, hU⟩ (genericPoint X) hηU]
        exact Ideal.mem_map_of_mem _ ht
      rwa [hbot, Ideal.mem_bot] at hm
    let _ := X.presheaf.algebra_section_stalk ⟨genericPoint X, hηU⟩
    have _ : IsLocalization.AtPrime (X.presheaf.stalk (genericPoint X))
        (hU.primeIdealOf ⟨genericPoint X, hηU⟩).asIdeal :=
      hU.isLocalization_stalk ⟨genericPoint X, hηU⟩
    exact IsLocalization.injective (X.presheaf.stalk (genericPoint X))
      (hU.primeIdealOf ⟨genericPoint X, hηU⟩).asIdeal.primeCompl_le_nonZeroDivisors
      (hgerm.trans (map_zero _).symm)
  · ext t
    simp only [Ideal.mem_bot]
    refine ⟨fun _ ↦ eq_zero_of_basicOpen_eq_bot t ?_, fun h0 ↦ h0 ▸ Ideal.zero_mem _⟩
    rw [eq_bot_iff]; intro y hy; exact hUne ⟨y, X.basicOpen_le t hy⟩

/-- For a nonzero ideal sheaf `C ≠ ⊥` on an integral locally Noetherian scheme `X`, the blowup
morphism `C.blowupToBase` is a modification. -/
private theorem isModification_blowupToBase_of_ne_bot' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsIntegral X] (C : X.IdealSheafData) (hC : C ≠ ⊥) : IsModification C.blowupToBase := by
  refine C.isModification_blowupToBase_of_isLocallyNoetherian ?_
  have hne : (C.support.compl : Set X).Nonempty :=
    ⟨genericPoint X, genericPoint_notMem_support_of_ne_bot C hC⟩
  refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
  have h1 := PreirreducibleSpace.isPreirreducible_univ
    (C.support.compl : Set X) V C.support.compl.isOpen hV
    (by simpa using hne) (by simpa using hVne)
  simpa [Set.inter_comm] using h1

/-- Every `IsEmbeddedBlowupTower H_n H_0` induces an ambient proper morphism `π : W_n ⟶ W_0`
compatible with a blowup tower `f : X_n ⟶ X_0` via `ι_n ≫ π = f ≫ ι_0`. -/
theorem IsEmbeddedBlowupTower.exists_ambient_isProper
    {W_n X_n W_0 X_0 : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_0 : X_0 ⟶ W_0}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_0 : EmbeddedHypersurface W_0 X_0 ι_0}
    (htower : IsEmbeddedBlowupTower H_n H_0) :
    ∃ (π : W_n ⟶ W_0) (n : ℕ) (f : X_n ⟶ X_0),
      IsProper π ∧ IsBlowupTower n f ∧ ι_n ≫ π = f ≫ ι_0 := by
  induction htower with
  | refl =>
    exact ⟨𝟙 _, 0, 𝟙 _, inferInstance, IsBlowupTower.id _, by simp⟩
  | @step W_k X_k ι_k H_k I _ hI _ ih =>
    obtain ⟨π', n, g, hprop', hg, hsq⟩ := ih
    have _ := H_k.isNoetherianW
    have _ := H_k.isClosedImmersion
    have _ := H_k.isIntegralX
    have _ : IsLocallyNoetherian X_k := LocallyOfFiniteType.isLocallyNoetherian ι_k
    have _ : IsProper π' := hprop'
    have _ : IsProper I.blowupToBase := inferInstance
    have _ : IsModification (I.comap ι_k).blowupToBase :=
      isModification_blowupToBase_of_ne_bot' (I.comap ι_k) hI
    refine ⟨π' ≫ I.blowupToBase, n + 1, g ≫ (I.comap ι_k).blowupToBase, inferInstance,
      IsBlowupTower.succ (I.comap ι_k) g hg, ?_⟩
    rw [← Category.assoc, hsq, Category.assoc, I.blowupMap_blowupToBase, ← Category.assoc]

/-- J-2 permanence along any embedded blowup tower: if `W_0` is J-2, then so is `W_n`. -/
theorem IsJ2Scheme.of_embeddedBlowupTower
    {W_n X_n W_0 X_0 : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_0 : X_0 ⟶ W_0}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_0 : EmbeddedHypersurface W_0 X_0 ι_0}
    [IsJ2Scheme W_0] (htower : IsEmbeddedBlowupTower H_n H_0) :
    IsJ2Scheme W_n := by
  obtain ⟨π, -, -, hprop, -, -⟩ := htower.exists_ambient_isProper
  have _ : IsProper π := hprop
  exact IsJ2Scheme.of_locallyOfFiniteType π

/-- A scheme `X` satisfies `HasNonemptyOpenRegular X` if its regular locus contains a nonempty
open subscheme of `X`. This is strictly weaker than `IsJ2Scheme X` and suffices for the
Noetherian open-dense criterion on `X` without requiring `IsJ2` over imperfect fields. -/
def HasNonemptyOpenRegular (X : Scheme.{u}) : Prop :=
  ∃ U : X.Opens, (U : Set X).Nonempty ∧ (U : Set X) ⊆ X.regularLocus

/-- Every integral J-2 scheme satisfies `HasNonemptyOpenRegular`. -/
theorem HasNonemptyOpenRegular.of_isJ2Scheme (X : Scheme.{u}) [IsIntegral X] [IsJ2Scheme X] :
    HasNonemptyOpenRegular X := by
  refine ⟨⟨X.regularLocus, IsJ2Scheme.isOpen_regularLocus X⟩, ?_, subset_rfl⟩
  refine ⟨genericPoint X, ?_⟩
  change genericPoint X ∈ X.regularLocus
  rw [Scheme.mem_regularLocus]
  let _ : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
  infer_instance

/-- **Separating-derivation regularity**: on `Spec (S ⧸ Ideal.span {f})` where `S` is a regular
local ring, `f` is prime, and `E : Derivation ℤ S S` satisfies `E f ∉ Ideal.span {f}`, the
nonempty basic open `D(E f)` lies inside the regular locus. -/
theorem HasNonemptyOpenRegular.of_derivation {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {f : S} (hf : Prime f) (E : Derivation ℤ S S) (hEf : E f ∉ Ideal.span {f}) :
    HasNonemptyOpenRegular (Spec (.of (S ⧸ Ideal.span {f}))) := by
  let B := S ⧸ Ideal.span {f}
  let q : S →+* B := Ideal.Quotient.mk (Ideal.span {f})
  have hfp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have _ : IsDomain B := (Ideal.Quotient.isDomain_iff_prime _).mpr hfp
  let g : B := q (E f)
  have hg0 : g ≠ 0 := fun h0 ↦ hEf (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let U : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen g
  refine ⟨U, ?_, ?_⟩
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    change g ∉ (⊥ : Ideal B)
    rwa [Ideal.mem_bot]
  · intro x hx
    rw [Scheme.mem_regularLocus]
    have _ : x.asIdeal.IsPrime := x.2
    have _ : (x.asIdeal.comap q).IsPrime := x.2.comap q
    have _ : IsRegularLocalRing (Localization.AtPrime (x.asIdeal.comap q)) :=
      isRegularRing_iff.mp inferInstance (x.asIdeal.comap q)
    have hEf_not : E f ∉ x.asIdeal.comap q := hx
    have _ : IsRegularLocalRing (Localization.AtPrime x.asIdeal) :=
      Ideal.isRegularLocalRing_localization_of_derivation_notMem x.asIdeal (D := E) hEf_not
    exact .of_ringEquiv (Spec.stalkIso (.of B) x).symm.commRingCatIsoToRingEquiv

/-- `HasNonemptyOpenRegular` is preserved under any strict transform `H.strictTransform I hI`. -/
theorem HasNonemptyOpenRegular.strictTransform {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) (hI : I.comap ι ≠ ⊥)
    (hreg : HasNonemptyOpenRegular X) :
    HasNonemptyOpenRegular (I.comap ι).blowup := by
  have _ := H.isNoetherianW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian ι
  obtain ⟨U, hUne, hUreg⟩ := hreg
  let C : X.IdealSheafData := I.comap ι
  let V : X.Opens := U ⊓ C.support.compl
  have hC_ne : (C.support.compl : Set X).Nonempty :=
    ⟨genericPoint X, genericPoint_notMem_support_of_ne_bot C hI⟩
  have hVne : (V : Set X).Nonempty := by
    obtain ⟨x, -, hxU, hxC⟩ := PreirreducibleSpace.isPreirreducible_univ
      (U : Set X) (C.support.compl : Set X) U.2 C.support.compl.2
      (by simpa using hUne) (by simpa using hC_ne)
    exact ⟨x, hxU, hxC⟩
  let V' : C.blowup.Opens := C.blowupToBase ⁻¹ᵁ V
  have hdisj : Disjoint (V : Set X) (C.support : Set X) :=
    Set.disjoint_of_subset_left Set.inter_subset_right disjoint_compl_left
  have _ : IsIso (C.blowupToBase ∣_ V) :=
    C.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  refine ⟨V', ?_, ?_⟩
  · obtain ⟨x, hxV⟩ := hVne
    let y : V'.toScheme := (asIso (C.blowupToBase ∣_ V)).inv ⟨x, hxV⟩
    exact ⟨y.1, y.2⟩
  · intro y hy
    rw [Scheme.mem_regularLocus]
    have hiso : IsIso (C.blowupToBase.stalkMap y) :=
      isIso_stalkMap_of_isIso_morphismRestrict C.blowupToBase (U := V) hy
    have _ : IsRegularLocalRing (X.presheaf.stalk (C.blowupToBase y)) :=
      Scheme.mem_regularLocus.mp (hUreg hy.1)
    exact .of_ringEquiv (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv

/-- `HasNonemptyOpenRegular` is preserved along any `IsEmbeddedBlowupTower`. -/
theorem HasNonemptyOpenRegular.of_embeddedBlowupTower
    {W_n X_n W_0 X_0 : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_0 : X_0 ⟶ W_0}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_0 : EmbeddedHypersurface W_0 X_0 ι_0}
    (htower : IsEmbeddedBlowupTower H_n H_0) (hreg : HasNonemptyOpenRegular X_0) :
    HasNonemptyOpenRegular X_n := by
  induction htower with
  | refl => exact hreg
  | @step W_k X_k ι_k H_k I _ hI _ ih =>
    exact ih (hreg.strictTransform H_k I hI)

/-- Any N-1 Noetherian domain `D` of Krull dimension `≤ 1` admits a nonzero element `g : D` such
that `Localization.Away g` is a regular ring. -/
private theorem exists_regular_localization_away_of_isN1_dim_le_one {D : Type u} [CommRing D]
    [IsDomain D] [IsNoetherianRing D] [TauCeti.Ring.IsN1 D] (hdim : ringKrullDim D ≤ 1) :
    ∃ g : D, g ≠ 0 ∧ IsRegularRing (Localization.Away g) := by
  obtain ⟨g, hg0, hIC⟩ := TauCeti.Ring.IsN1.exists_isIntegrallyClosed_localization_away (R := D)
  refine ⟨g, hg0, ?_⟩
  have _ : IsDomain (Localization.Away g) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away g)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg0)
  have hdim_g : ringKrullDim (Localization.Away g) ≤ 1 :=
    (ringKrullDim_localization_le (Submonoid.powers g) _).trans hdim
  refine isRegularRing_iff.mpr fun P _ ↦ ?_
  have _ : IsIntegrallyClosed (Localization.Away g) := hIC
  have _ : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors
  have _ : IsIntegrallyClosed (Localization.AtPrime P) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime P)
      P.primeCompl P.primeCompl_le_nonZeroDivisors
  have hdimP : ringKrullDim (Localization.AtPrime P) ≤ 1 :=
    (ringKrullDim_localization_le P.primeCompl _).trans hdim_g
  by_cases hbot : maximalIdeal (Localization.AtPrime P) = ⊥
  · let _ : Field (Localization.AtPrime P) :=
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
    infer_instance
  · have hdim1 : ringKrullDim (Localization.AtPrime P) = 1 := by
      refine le_antisymm hdimP ?_
      let l : LTSeries (PrimeSpectrum (Localization.AtPrime P)) :=
        ⟨1, ![⟨⊥, Ideal.isPrime_bot⟩, ⟨maximalIdeal _, Ideal.IsMaximal.isPrime' _⟩], fun i ↦ by
          fin_cases i
          exact lt_of_le_of_ne bot_le (fun h ↦ hbot (congrArg PrimeSpectrum.asIdeal h.symm))⟩
      rw [ringKrullDim]
      exact le_iSup (fun s : LTSeries (PrimeSpectrum (Localization.AtPrime P)) ↦
        (s.length : WithBot ℕ∞)) l
    have _ : IsDiscreteValuationRing (Localization.AtPrime P) :=
      IsDiscreteValuationRing.of_ringKrullDim_eq_one hdim1
    infer_instance

/-- On a nonempty affine open `U` of an integral scheme `C`, the generic point corresponds to the
zero prime `⊥` in `Spec Γ(C, U)`. -/
private theorem primeIdealOf_genericPoint_eq_bot {C : Scheme.{u}} [IsIntegral C]
    {U : C.Opens} (hU : IsAffineOpen U) (hηU : genericPoint C ∈ U) :
    have _ : Nonempty U := ⟨⟨genericPoint C, hηU⟩⟩
    hU.primeIdealOf ⟨genericPoint C, hηU⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := by
  have _ : Nonempty U := ⟨⟨genericPoint C, hηU⟩⟩
  have _ : IsDomain Γ(C, U) := inferInstance
  ext r
  simp only [Ideal.mem_bot]
  have h1 : (hU.primeIdealOf ⟨genericPoint C, hηU⟩).asIdeal = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    by_contra ha0
    have hsp : hU.fromSpec ⟨⊥, Ideal.isPrime_bot⟩ ⤳ genericPoint C := by
      have hle : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(C, U)) ≤
          hU.primeIdealOf ⟨genericPoint C, hηU⟩ := bot_le
      have := ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map hU.fromSpec.continuous
      simpa [IsAffineOpen.fromSpec_primeIdealOf] using this
    have heq : hU.fromSpec ⟨⊥, Ideal.isPrime_bot⟩ = genericPoint C :=
      (hsp.antisymm (genericPoint_specializes _)).eq
    have hbot_eq : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(C, U)) =
        hU.primeIdealOf ⟨genericPoint C, hηU⟩ :=
      hU.fromSpec.isOpenEmbedding.injective
        (by simpa [IsAffineOpen.fromSpec_primeIdealOf] using heq)
    exact ha0 (by rw [← hbot_eq] at ha; exact ha)
  rw [h1]; rfl

/-- Given `π : C ⟶ Spec (.of S)` and a nonempty affine open `U` of an integral scheme `C`, the
induced ring map `φ : S →+* Γ(C, U)` has kernel equal to `(π (genericPoint C)).asIdeal`, and
factors `hU.fromSpec ≫ π = Spec.map (CommRingCat.ofHom φ)`. -/
private theorem ker_affineRingHom_eq_genericPoint {C : Scheme.{u}} [IsIntegral C]
    {S : Type u} [CommRing S] (π : C ⟶ Spec (.of S))
    {U : C.Opens} (hU : IsAffineOpen U) (hUne : (U : Set C).Nonempty) :
    let φ : S →+* Γ(C, U) := (π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of S)).inv.hom
    hU.fromSpec ≫ π = Spec.map (CommRingCat.ofHom φ) ∧
      RingHom.ker φ = (π (genericPoint C)).asIdeal := by
  intro φ
  have _ : Nonempty U := hUne.to_subtype
  have _ : IsDomain Γ(C, U) := inferInstance
  have hfac : hU.fromSpec ≫ π = Spec.map (CommRingCat.ofHom φ) :=
    hU.fromSpec_comp_eq_SpecMap π
  refine ⟨hfac, ?_⟩
  have hηU : genericPoint C ∈ U := genericPoint_mem_of_nonempty_open hUne
  have hη_bot := primeIdealOf_genericPoint_eq_bot hU hηU
  ext s
  have h2 := congrArg (fun m : Spec (.of Γ(C, U)) ⟶ Spec (.of S) ↦
    m (hU.primeIdealOf ⟨genericPoint C, hηU⟩)) hfac
  have h2' : Spec.map (CommRingCat.ofHom φ) (hU.primeIdealOf ⟨genericPoint C, hηU⟩) =
      π (genericPoint C) := by
    have hcomp : (hU.fromSpec ≫ π) (hU.primeIdealOf ⟨genericPoint C, hηU⟩) =
        π (hU.fromSpec (hU.primeIdealOf ⟨genericPoint C, hηU⟩)) := rfl
    rw [hcomp, hU.fromSpec_primeIdealOf] at h2
    exact h2.symm
  rw [← h2', hη_bot]
  change φ s = 0 ↔ φ s ∈ (⊥ : Ideal Γ(C, U))
  rw [Ideal.mem_bot]

/-- For a locally-of-finite-type morphism `π : C ⟶ Spec (.of S)` and an affine open `U` of `C`,
`Γ(C, U)` is a finite-type `S`-algebra via `(π.appLE ⊤ U le_top).hom.comp (ΓSpecIso S).inv.hom`. -/
private theorem finiteType_affineSection_of_locallyOfFiniteType {C : Scheme.{u}}
    {S : Type u} [CommRing S] (π : C ⟶ Spec (.of S)) [LocallyOfFiniteType π]
    {U : C.Opens} (hU : IsAffineOpen U) :
    let φ : S →+* Γ(C, U) := (π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of S)).inv.hom
    let _ : Algebra S Γ(C, U) := φ.toAlgebra
    Algebra.FiniteType S Γ(C, U) := by
  intro φ _
  have hft1 : RingHom.FiniteType (π.appLE ⊤ U le_top).hom :=
    π.finiteType_appLE (isAffineOpen_top _) hU le_top
  have hft2 : RingHom.FiniteType (Scheme.ΓSpecIso (.of S)).inv.hom :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv.surjective
  exact RingHom.finiteType_algebraMap.mp (hft1.comp hft2)

/-- A nontrivial commutative ring whose only prime ideal is `⊥` is a field. -/
private theorem isField_of_forall_isPrime_eq_bot {R : Type*} [CommRing R] [Nontrivial R]
    (h : ∀ Q : Ideal R, Q.IsPrime → Q = ⊥) : IsField R := by
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
  by_contra hno
  have hnu : ¬ IsUnit a := fun hu ↦ hno ⟨(hu.unit⁻¹ : Rˣ), hu.mul_val_inv⟩
  have hne : Ideal.span {a} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hnu
  obtain ⟨M, hM, haM⟩ := Ideal.exists_le_maximal (Ideal.span {a}) hne
  have ha0 : a ∈ (⊥ : Ideal R) := h M hM.isPrime ▸ haM (Ideal.mem_span_singleton_self a)
  exact ha (Ideal.mem_bot.mp ha0)

/-- Localizing a 1-dimensional local domain `S₀` away from a nonzero element `a₀` of its maximal
ideal produces a field. -/
private theorem isField_localization_away_of_dim_le_one {S₀ : Type u} [CommRing S₀]
    [IsDomain S₀] [IsLocalRing S₀] (hdimS₀ : ringKrullDim S₀ ≤ 1)
    {a₀ : S₀} (ha₀_max : a₀ ∈ maximalIdeal S₀) (ha₀_ne : a₀ ≠ 0) :
    IsField (Localization.Away a₀) := by
  have _ : IsDomain (Localization.Away a₀) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a₀)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha₀_ne)
  refine isField_of_forall_isPrime_eq_bot fun Q hQ ↦ ?_
  have _ : Ring.KrullDimLE 1 S₀ := Ring.krullDimLE_iff.mpr hdimS₀
  let Q' := Q.comap (algebraMap S₀ (Localization.Away a₀))
  have _ : Q'.IsPrime := hQ.comap _
  have ha₀_not : a₀ ∉ Q' := fun hmem ↦
    hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem (IsLocalization.Away.algebraMap_isUnit a₀))
  rcases Ring.krullDimLE_one_iff.mp inferInstance Q' inferInstance with hmin | hmax
  · have hQbot : Q' = ⊥ := le_antisymm (hmin.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
    rw [← IsLocalization.map_under (Submonoid.powers a₀) (Localization.Away a₀) Q]
    change Q'.map (algebraMap S₀ (Localization.Away a₀)) = ⊥
    rw [hQbot, Ideal.map_bot]
  · exact absurd (IsLocalRing.eq_maximalIdeal hmax ▸ ha₀_max) ha₀_not

/-- If `D` is a finite-type `S₀`-algebra and `a₀ : S₀` maps to `aD : D`, then `Localization.Away aD`
is a finite-type `Localization.Away a₀`-algebra. -/
private theorem finiteType_localization_away {S₀ D : Type u} [CommRing S₀] [CommRing D]
    [Algebra S₀ D] [Algebra.FiniteType S₀ D] (a₀ : S₀) :
    let aD : D := algebraMap S₀ D a₀
    let Da := Localization.Away aD
    let f_loc : Localization.Away a₀ →+* Da :=
      IsLocalization.Away.lift (g := (algebraMap D Da).comp (algebraMap S₀ D)) (x := a₀)
        (IsLocalization.Away.algebraMap_isUnit (S := Da) aD)
    let _ : Algebra (Localization.Away a₀) Da := f_loc.toAlgebra
    Algebra.FiniteType (Localization.Away a₀) Da := by
  classical
  intro aD Da f_loc _
  obtain ⟨t, ht⟩ := ‹Algebra.FiniteType S₀ D›.out
  let gen : Finset Da := t.image (algebraMap D Da) ∪ {IsLocalization.Away.invSelf (S := Da) aD}
  have hD_mem : ∀ d : D,
      algebraMap D Da d ∈ Algebra.adjoin (Localization.Away a₀) (gen : Set Da) := by
    intro d
    have hd : d ∈ Algebra.adjoin S₀ (t : Set D) := ht ▸ Algebra.mem_top
    induction hd using Algebra.adjoin_induction with
    | mem y hy =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hy)))
    | algebraMap r =>
      have hcomp : algebraMap D Da (algebraMap S₀ D r) =
          algebraMap (Localization.Away a₀) Da (algebraMap S₀ (Localization.Away a₀) r) :=
        (IsLocalization.Away.lift_eq (S := Localization.Away a₀)
          (g := (algebraMap D Da).comp (algebraMap S₀ D)) a₀
          (IsLocalization.Away.algebraMap_isUnit (S := Da) aD) r).symm
      rw [hcomp]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨gen, ?_⟩
  rw [Algebra.eq_top_iff]
  intro z
  obtain ⟨⟨d, ⟨_, n, rfl⟩⟩, hdz⟩ := IsLocalization.surj (Submonoid.powers aD) z
  have hz_eq : z = algebraMap D Da d * (IsLocalization.Away.invSelf (S := Da) aD) ^ n := by
    have h1 : z * algebraMap D Da aD ^ n = algebraMap D Da d := by simpa using hdz
    have h2 : algebraMap D Da aD * IsLocalization.Away.invSelf (S := Da) aD = 1 :=
      IsLocalization.Away.mul_invSelf aD
    calc z = z * (algebraMap D Da aD * IsLocalization.Away.invSelf (S := Da) aD) ^ n := by
          rw [h2, one_pow, mul_one]
      _ = (z * algebraMap D Da aD ^ n) * IsLocalization.Away.invSelf (S := Da) aD ^ n := by
          rw [mul_pow, ← mul_assoc]
      _ = algebraMap D Da d * IsLocalization.Away.invSelf (S := Da) aD ^ n := by rw [h1]
  rw [hz_eq]
  exact mul_mem (hD_mem d) (pow_mem (Algebra.subset_adjoin (by simp [gen])) n)

/-- Build a length-2 strict chain in `IrreducibleCloseds C` from `genericPoint C ⤳ y ⤳ x` with
`genericPoint C ≠ y` and `y ≠ x`, showing `2 ≤ topologicalKrullDim C`. -/
private theorem two_le_topologicalKrullDim_of_chain {C : Scheme.{u}} [IsIntegral C]
    {y x : C} (hyx : y ⤳ x) (hne1 : genericPoint C ≠ y) (hne2 : y ≠ x) :
    (2 : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  let c₀ : IrreducibleCloseds C := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  let c₁ : IrreducibleCloseds C := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  let c₂ : IrreducibleCloseds C :=
    ⟨closure {genericPoint C}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hx_cl : x ∈ closure ({y} : Set C) := specializes_iff_mem_closure.mp hyx
  have hc01 : c₀ < c₁ := by
    refine lt_of_le_of_ne (isClosed_closure.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hx_cl)) fun heq ↦ hne2 ?_
    have h1 : y ∈ (c₀ : Set C) := (congrArg SetLike.coe heq.symm) ▸
      (subset_closure rfl : y ∈ (c₁ : Set C))
    exact (hyx.antisymm (specializes_iff_mem_closure.mpr h1)).eq
  have hc12 : c₁ < c₂ := by
    refine lt_of_le_of_ne (isClosed_closure.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (by rw [(genericPoint_spec C).def]; trivial)))
      fun heq ↦ hne1 ?_
    have h1 : genericPoint C ∈ (c₁ : Set C) := (congrArg SetLike.coe heq.symm) ▸
      (subset_closure rfl : genericPoint C ∈ (c₂ : Set C))
    exact ((genericPoint_specializes y).antisymm (specializes_iff_mem_closure.mpr h1)).eq
  let l : LTSeries (IrreducibleCloseds C) :=
    ⟨2, ![c₀, c₁, c₂], fun i ↦ by
      fin_cases i
      · exact hc01
      · exact hc12⟩
  calc (2 : WithBot ℕ∞) = ((l.length : ℕ) : WithBot ℕ∞) := rfl
    _ ≤ topologicalKrullDim C := by
      rw [topologicalKrullDim, Order.krullDim]
      exact le_iSup (fun s : LTSeries (IrreducibleCloseds C) ↦ (s.length : WithBot ℕ∞)) l

/-- If `C` is an integral Noetherian scheme of `topologicalKrullDim C ≤ 1` and
`π : C ⟶ Spec (.of S)` is proper, then `p_S := π (genericPoint C)` has
`ringKrullDim (S ⧸ p_S.asIdeal) ≤ 1`. -/
private theorem ringKrullDim_quotient_genericPoint_le_one {C : Scheme.{u}} [IsIntegral C]
    (hdimC : topologicalKrullDim C ≤ 1)
    {S : Type u} [CommRing S] (π : C ⟶ Spec (.of S)) [IsProper π] :
    ringKrullDim (S ⧸ (π (genericPoint C)).asIdeal) ≤ 1 := by
  let pS := π (genericPoint C)
  have _ : pS.asIdeal.IsPrime := pS.2
  have hclosed : IsClosedMap π := π.isClosedMap
  have hrange : Set.range π = closure {pS} := by
    apply subset_antisymm
    · rintro _ ⟨c, rfl⟩
      have hc : c ∈ closure ({genericPoint C} : Set C) := by
        rw [(genericPoint_spec C).def]; trivial
      have h1 : π c ∈ closure (π '' {genericPoint C}) :=
        image_closure_subset_closure_image π.continuous ⟨c, hc, rfl⟩
      rwa [Set.image_singleton] at h1
    · exact hclosed.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint C, rfl⟩)
  by_contra hgt
  have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ pS.asIdeal) := by
    have hlt : (1 : WithBot ℕ∞) < ringKrullDim (S ⧸ pS.asIdeal) := lt_of_not_ge hgt
    cases hd : ringKrullDim (S ⧸ pS.asIdeal) with
    | bot => rw [hd] at hlt; exact absurd hlt (by decide)
    | coe a =>
      cases a with
      | top => simp
      | coe n =>
        rw [hd] at hlt
        have hn : 1 < n := by exact_mod_cast hlt
        have h2n : (2 : ℕ) ≤ n := by omega
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h2n)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h2
  have hchain : ∃ (q₁ q₂ : Spec (.of S)), pS.asIdeal < q₁.asIdeal ∧ q₁.asIdeal < q₂.asIdeal := by
    have hex : ∃ s : LTSeries (PrimeSpectrum (S ⧸ pS.asIdeal)), 2 ≤ s.length := by
      by_contra hno
      push Not at hno
      have hle1 : topologicalKrullDim (PrimeSpectrum (S ⧸ pS.asIdeal)) ≤ 1 := by
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim, Order.krullDim]
        refine iSup_le fun s ↦ ?_
        have hs : s.length ≤ 1 := Nat.lt_succ_iff.mp (hno s)
        exact_mod_cast hs
      exact absurd (h2.trans hle1) (by decide)
    obtain ⟨s, hs⟩ := hex
    let f : PrimeSpectrum (S ⧸ pS.asIdeal) → Spec (.of S) :=
      PrimeSpectrum.comap (Ideal.Quotient.mk pS.asIdeal)
    have hf_strict : ∀ a b : PrimeSpectrum (S ⧸ pS.asIdeal), a < b →
        (f a).asIdeal < (f b).asIdeal := fun a b hab ↦
      lt_of_le_of_ne (Ideal.comap_mono hab.le) fun heq ↦ hab.ne (PrimeSpectrum.ext (by
        have := congrArg (Ideal.map (Ideal.Quotient.mk pS.asIdeal)) heq
        simpa [f, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] using this))
    have hp_le : ∀ a : PrimeSpectrum (S ⧸ pS.asIdeal), pS.asIdeal ≤ (f a).asIdeal := fun a r hr ↦ by
      change Ideal.Quotient.mk pS.asIdeal r ∈ a.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]; exact a.asIdeal.zero_mem
    have h01 : (f (s ⟨0, by omega⟩)).asIdeal < (f (s ⟨1, by omega⟩)).asIdeal :=
      hf_strict _ _ (s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ from
        Nat.zero_lt_one))
    have h12 : (f (s ⟨1, by omega⟩)).asIdeal < (f (s ⟨2, by omega⟩)).asIdeal :=
      hf_strict _ _ (s.strictMono (show (⟨1, by omega⟩ : Fin (s.length + 1)) < ⟨2, by omega⟩ from
        Nat.lt_succ_self 1))
    exact ⟨f (s ⟨1, by omega⟩), f (s ⟨2, by omega⟩), (hp_le _).trans_lt h01, h12⟩
  obtain ⟨q₁, q₂, hpq₁, hq₁q₂⟩ := hchain
  have hq₁_mem : q₁ ∈ Set.range π := by
    rw [hrange, ← specializes_iff_mem_closure]
    exact (PrimeSpectrum.le_iff_specializes pS q₁).mp hpq₁.le
  obtain ⟨y, hy⟩ := hq₁_mem
  have hq₂_mem : q₂ ∈ π '' closure ({y} : Set C) := by
    have hcl : IsClosed (π '' closure ({y} : Set C)) := hclosed _ isClosed_closure
    have hsub : closure {π y} ⊆ π '' closure ({y} : Set C) :=
      hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨y, subset_closure rfl, rfl⟩)
    exact hsub (by
      rw [hy, ← specializes_iff_mem_closure]
      exact (PrimeSpectrum.le_iff_specializes q₁ q₂).mp hq₁q₂.le)
  obtain ⟨x, hx_cl, hx⟩ := hq₂_mem
  have hxy : y ⤳ x := specializes_iff_mem_closure.mpr hx_cl
  have hne1 : genericPoint C ≠ y := fun h ↦ hpq₁.ne (by rw [← hy, ← h])
  have hne2 : y ≠ x := fun h ↦ hq₁q₂.ne (by rw [← hy, ← hx, h])
  exact absurd ((two_le_topologicalKrullDim_of_chain hxy hne1 hne2).trans hdimC) (by decide)

/-- **Under standard Lean axioms, generic regularity of proper 1D curves over a Noetherian local
base** (no J-2
assumption on `S`!): every 1-dimensional integral Noetherian scheme `C` proper over `Spec S`
(for a Noetherian local ring `S`) satisfies `HasNonemptyOpenRegular C`. -/
theorem hasNonemptyOpenRegular_of_isProper_specLocal {C : Scheme.{u}} [IsIntegral C]
    [IsNoetherian C] (hdimC : topologicalKrullDim C ≤ 1)
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (π : C ⟶ Spec (.of S)) [IsProper π] :
    HasNonemptyOpenRegular C := by
  obtain ⟨U, hU, hUne⟩ : ∃ U : C.Opens, IsAffineOpen U ∧ (U : Set C).Nonempty := by
    obtain ⟨c⟩ := (inferInstance : Nonempty C)
    obtain ⟨U, hU, hcU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top c)
    exact ⟨U, hU, c, hcU⟩
  have _ : Nonempty U := hUne.to_subtype
  let D := Γ(C, U)
  have _ : IsDomain D := inferInstance
  have _ : IsNoetherianRing D := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hdimD : ringKrullDim D ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hdimC
  let φ : S →+* D := (π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of S)).inv.hom
  let _ : Algebra S D := φ.toAlgebra
  have _ : Algebra.FiniteType S D := finiteType_affineSection_of_locallyOfFiniteType π hU
  let pS : Ideal S := RingHom.ker φ
  have _ : pS.IsPrime := RingHom.ker_isPrime φ
  have hpS_eq : pS = (π (genericPoint C)).asIdeal :=
    (ker_affineRingHom_eq_genericPoint π hU hUne).2
  let S₀ := S ⧸ pS
  have _ : IsDomain S₀ := (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance
  have _ : IsLocalRing S₀ := IsLocalRing.of_surjective' (Ideal.Quotient.mk pS)
    Ideal.Quotient.mk_surjective
  have hdimS₀ : ringKrullDim S₀ ≤ 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hpS_eq)]
    exact ringKrullDim_quotient_genericPoint_le_one hdimC π
  let φ₀ : S₀ →+* D := Ideal.Quotient.lift pS φ (fun _ hr ↦ hr)
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let _ : Algebra S₀ D := φ₀.toAlgebra
  have _ : IsScalarTower S S₀ D := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.FiniteType S₀ D := Algebra.FiniteType.of_restrictScalars_finiteType S S₀ D
  have hreg_away : ∃ g : D, g ≠ 0 ∧ IsRegularRing (Localization.Away g) := by
    by_cases hbot : maximalIdeal S₀ = ⊥
    · let _ : Field S₀ := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
      have _ : TauCeti.Ring.IsNagata D :=
        TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType S₀ D
      exact exists_regular_localization_away_of_isN1_dim_le_one hdimD
    · obtain ⟨a₀, ha₀_max, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let _ : Field (Localization.Away a₀) :=
        (isField_localization_away_of_dim_le_one hdimS₀ ha₀_max ha₀_ne).toField
      let aD : D := φ₀ a₀
      have haD0 : aD ≠ 0 := fun h0 ↦ ha₀_ne (hφ₀_inj (h0.trans (map_zero φ₀).symm))
      let Da := Localization.Away aD
      have _ : IsDomain Da :=
        IsLocalization.isDomain_of_le_nonZeroDivisors Da
          (powers_le_nonZeroDivisors_of_noZeroDivisors haD0)
      let f_loc : Localization.Away a₀ →+* Da :=
        IsLocalization.Away.lift (g := (algebraMap D Da).comp φ₀) (x := a₀)
          (IsLocalization.Away.algebraMap_isUnit (S := Da) aD)
      let _ : Algebra (Localization.Away a₀) Da := f_loc.toAlgebra
      have _ : Algebra.FiniteType (Localization.Away a₀) Da :=
        finiteType_localization_away (S₀ := S₀) (D := D) a₀
      have _ : TauCeti.Ring.IsNagata Da :=
        TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType (Localization.Away a₀) Da
      have hdimDa : ringKrullDim Da ≤ 1 :=
        (ringKrullDim_localization_le (Submonoid.powers aD) _).trans hdimD
      obtain ⟨g', hg'0, hreg_g'⟩ := exists_regular_localization_away_of_isN1_dim_le_one hdimDa
      obtain ⟨⟨d, ⟨_, n, rfl⟩⟩, hdg'⟩ := IsLocalization.surj (Submonoid.powers aD) g'
      have hd0 : d ≠ 0 := fun h0 ↦ hg'0 (by
        have h1 : g' * algebraMap D Da aD ^ n = 0 := by simpa [h0] using hdg'
        exact ((IsLocalization.Away.algebraMap_isUnit (S := Da) aD).pow n).mul_left_eq_zero.mp h1)
      refine ⟨aD * d, mul_ne_zero haD0 hd0, ?_⟩
      let φ₁ : D →+* Localization.Away g' :=
        (algebraMap Da (Localization.Away g')).comp (algebraMap D Da)
      let _ : Algebra D (Localization.Away g') := φ₁.toAlgebra
      have hdg'_eq : algebraMap D Da d = g' * algebraMap D Da aD ^ n := by
        simpa [map_pow] using hdg'.symm
      have hu_aD : IsUnit (algebraMap D (Localization.Away g') aD) :=
        (IsLocalization.Away.algebraMap_isUnit (S := Da) aD).map
          (algebraMap Da (Localization.Away g'))
      have hu_g' : IsUnit (algebraMap Da (Localization.Away g') g') :=
        IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g') g'
      have hu_d : IsUnit (algebraMap D (Localization.Away g') d) := by
        change IsUnit (algebraMap Da (Localization.Away g') (algebraMap D Da d))
        rw [hdg'_eq, map_mul, map_pow]
        exact hu_g'.mul (hu_aD.pow n)
      have hloc_eq : IsLocalization.Away (aD * d) (Localization.Away g') := by
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨_, k, rfl⟩
          rw [map_pow, map_mul]
          exact (hu_aD.mul hu_d).pow k
        · intro z
          obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hbz⟩ := IsLocalization.surj (Submonoid.powers g') z
          obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hcb⟩ := IsLocalization.surj (Submonoid.powers aD) b
          refine ⟨(c * aD ^ (k * n + k) * d ^ m, ⟨(aD * d) ^ (k + m), k + m, rfl⟩), ?_⟩
          have h1 : z * algebraMap Da (Localization.Away g') g' ^ k =
              algebraMap Da (Localization.Away g') b := by simpa [map_pow] using hbz
          have h2 : algebraMap Da (Localization.Away g') b *
              algebraMap D (Localization.Away g') aD ^ m =
              algebraMap D (Localization.Away g') c := by
            have := congrArg (algebraMap Da (Localization.Away g')) hcb
            rw [map_mul, map_pow, map_pow] at this
            exact this
          have h3 : algebraMap D (Localization.Away g') d =
              algebraMap Da (Localization.Away g') g' *
                algebraMap D (Localization.Away g') aD ^ n := by
            change algebraMap Da (Localization.Away g') (algebraMap D Da d) = _
            rw [hdg'_eq, map_mul, map_pow]; rfl
          simp only [map_pow, map_mul, h3]
          calc z * (algebraMap D (Localization.Away g') aD *
                (algebraMap Da (Localization.Away g') g' *
                  algebraMap D (Localization.Away g') aD ^ n)) ^ (k + m)
              = (z * algebraMap Da (Localization.Away g') g' ^ k) *
                  algebraMap D (Localization.Away g') aD ^ m *
                  (algebraMap D (Localization.Away g') aD ^ (k * n + k) *
                    (algebraMap Da (Localization.Away g') g' *
                      algebraMap D (Localization.Away g') aD ^ n) ^ m) := by
                rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm n k]; ring
            _ = algebraMap D (Localization.Away g') c *
                  (algebraMap D (Localization.Away g') aD ^ (k * n + k) *
                    (algebraMap Da (Localization.Away g') g' *
                      algebraMap D (Localization.Away g') aD ^ n) ^ m) := by rw [h1, h2]
            _ = algebraMap D (Localization.Away g') c *
                  algebraMap D (Localization.Away g') aD ^ (k * n + k) *
                  (algebraMap Da (Localization.Away g') g' *
                    algebraMap D (Localization.Away g') aD ^ n) ^ m := by ring
        · intro x y hxy
          refine ⟨1, ?_⟩
          have hinj1 : Function.Injective (algebraMap D Da) :=
            IsLocalization.injective Da (powers_le_nonZeroDivisors_of_noZeroDivisors haD0)
          have hinj2 : Function.Injective (algebraMap Da (Localization.Away g')) :=
            IsLocalization.injective (Localization.Away g')
              (powers_le_nonZeroDivisors_of_noZeroDivisors hg'0)
          rw [OneMemClass.coe_one, one_mul, one_mul]
          exact hinj1 (hinj2 hxy)
      let eAw : Localization.Away g' ≃+* Localization.Away (aD * d) :=
        (IsLocalization.algEquiv (Submonoid.powers (aD * d)) (Localization.Away g')
          (Localization.Away (aD * d))).toRingEquiv
      refine isRegularRing_iff.mpr fun Q _ ↦ ?_
      let Q' := Q.comap eAw.toRingHom
      have _ : Q'.IsPrime := Ideal.IsPrime.comap eAw.toRingHom
      have _ : IsRegularLocalRing (Localization.AtPrime Q') :=
        isRegularRing_iff.mp hreg_g' Q'
      exact .of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
        (Localization.AtPrime Q') (Localization.AtPrime Q) eAw
        (show Submonoid.map eAw.toMonoidHom Q'.primeCompl = Q.primeCompl by
          ext t
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro ht
            exact ⟨eAw.symm t, by
              change eAw (eAw.symm t) ∉ Q; rwa [eAw.apply_symm_apply], eAw.apply_symm_apply t⟩))
  obtain ⟨g, hg0, hreg_g⟩ := hreg_away
  let V : C.Opens := C.basicOpen (U := U) g
  have hVset : (hU.fromSpec '' (PrimeSpectrum.basicOpen g).1) = (V : Set C) :=
    congrArg SetLike.coe (hU.fromSpec_image_basicOpen g)
  refine ⟨V, ?_, ?_⟩
  · refine ⟨hU.fromSpec ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    rw [← hVset]
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, show g ∉ (⊥ : Ideal D) by rwa [Ideal.mem_bot], rfl⟩
  · intro x hx
    rw [Scheme.mem_regularLocus]
    have hxU : x ∈ U := C.basicOpen_le g hx
    let P := hU.primeIdealOf ⟨x, hxU⟩
    have hgP : g ∉ P.asIdeal := by
      have h2 : x ∈ hU.fromSpec '' (PrimeSpectrum.basicOpen g).1 := hVset ▸ hx
      obtain ⟨q, hq, hqx⟩ := h2
      have : q = P := hU.fromSpec.isOpenEmbedding.injective
        (hqx.trans (hU.fromSpec_primeIdealOf ⟨x, hxU⟩).symm)
      exact this ▸ hq
    let _ := C.presheaf.algebra_section_stalk ⟨x, hxU⟩
    have _ : IsLocalization.AtPrime (C.presheaf.stalk x) P.asIdeal :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    have hdisj : Disjoint (Submonoid.powers g : Set D) (P.asIdeal : Set D) := by
      rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk
      exact hgP (P.2.mem_of_pow_mem k hk)
    let Pg := P.asIdeal.map (algebraMap D (Localization.Away g))
    have _ : Pg.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers g) _ P.asIdeal P.2 hdisj
    have _ : IsRegularLocalRing (Localization.AtPrime Pg) := isRegularRing_iff.mp hreg_g Pg
    have hloc_Pg := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers g) (Localization.AtPrime Pg) Pg
    have hcomap : Pg.comap (algebraMap D (Localization.Away g)) = P.asIdeal :=
      IsLocalization.under_map_of_isPrime_disjoint (.powers g) _ P.2 hdisj
    have hsubP : (Pg.comap (algebraMap D (Localization.Away g))).primeCompl =
        P.asIdeal.primeCompl := by ext t; simp [hcomap]
    let e1 : Localization.AtPrime Pg ≃+* C.presheaf.stalk x :=
      (@IsLocalization.algEquiv D _ P.asIdeal.primeCompl (Localization.AtPrime Pg) _ _
        (hsubP ▸ hloc_Pg) (C.presheaf.stalk x) _ _ _).toRingEquiv
    exact .of_ringEquiv e1

/-- Pure-algebra Dedekind-overring bridge: if `S₀` is a 1-dimensional Noetherian domain, `A` is a
Noetherian domain containing `S₀` with fraction field `L`, and `O := integralClosure S₀ L` is a
finite `S₀`-module with `IsFractionRing O L`, then `A` is N-1 (indeed `integralClosure A L = A[O]`
is a finite `A`-module). -/
private theorem isN1_of_subring_finite_integralClosure {S₀ A L : Type u}
    [CommRing S₀] [IsNoetherianRing S₀]
    [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field L] [Algebra S₀ A] [Algebra S₀ L] [Algebra A L] [IsScalarTower S₀ A L]
    [IsFractionRing A L] [IsFractionRing (integralClosure S₀ L) L]
    (hdimS₀ : ringKrullDim S₀ ≤ 1) (hS₀_inj : Function.Injective (algebraMap S₀ A))
    (hO_fin : Module.Finite S₀ (integralClosure S₀ L)) :
    TauCeti.Ring.IsN1 A := by
  classical
  let O := integralClosure S₀ L
  have _ : IsNoetherianRing O := isNoetherian_of_tower S₀ (M := O) inferInstance
  have _ : Algebra.IsIntegral S₀ O := Algebra.IsIntegral.of_finite S₀ O
  have _ : FaithfulSMul S₀ O := (faithfulSMul_iff_algebraMap_injective S₀ O).mpr fun x y h ↦
    hS₀_inj (IsFractionRing.injective A L (by
      have h1 : algebraMap S₀ L x = algebraMap S₀ L y := congrArg Subtype.val h
      simpa [IsScalarTower.algebraMap_apply S₀ A L] using h1))
  have hdimO : ringKrullDim O ≤ 1 := by
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := S₀) (S := O)]
    exact hdimS₀
  have _ : IsIntegrallyClosed O := IsIntegrallyClosed.of_isIntegrallyClosedIn O L
  let R : Subalgebra A L := Algebra.adjoin A (Subtype.val '' (Set.univ : Set O))
  have hR_fin : Module.Finite A R := by
    have hfg : (⊤ : Submodule S₀ O).FG := Module.Finite.fg_top
    obtain ⟨s, hs⟩ := hfg
    let M : Submodule A L := Submodule.span A (s.image (Subtype.val : O → L) : Set L)
    have hO_sub_M : ∀ o : O, (o : L) ∈ M := fun o ↦ by
      have ho : o ∈ Submodule.span S₀ (s : Set O) := hs ▸ Submodule.mem_top
      induction ho using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | zero => exact M.zero_mem
      | add x y _ _ hx hy => exact M.add_mem hx hy
      | smul r x _ hx =>
        have hsmul : ((r • x : O) : L) = algebraMap S₀ A r • (x : L) := by
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply S₀ A L]
        rw [hsmul]
        exact M.smul_mem _ hx
    have hR_sub_M : ∀ x : L, x ∈ R → x ∈ M := fun x hx ↦ by
      induction hx using Algebra.adjoin_induction with
      | mem _ h => rcases h with ⟨o, -, rfl⟩; exact hO_sub_M o
      | algebraMap a =>
        have h1 : (1 : L) ∈ M := hO_sub_M 1
        simpa [Algebra.smul_def] using M.smul_mem a h1
      | add x y _ _ hx hy => exact M.add_mem hx hy
      | mul x y hx' hy' hx hy =>
        clear hx' hy'
        induction hx using Submodule.span_induction with
        | mem u hu =>
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨uo, -, rfl⟩
          induction hy using Submodule.span_induction with
          | mem v hv =>
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨vo, -, rfl⟩
            exact hO_sub_M (uo * vo)
          | zero => rw [mul_zero]; exact M.zero_mem
          | add v₁ v₂ _ _ hv₁ hv₂ => rw [mul_add]; exact M.add_mem hv₁ hv₂
          | smul a v _ hv => rw [mul_smul_comm]; exact M.smul_mem a hv
        | zero => rw [zero_mul]; exact M.zero_mem
        | add u₁ u₂ _ _ hu₁ hu₂ => rw [add_mul]; exact M.add_mem hu₁ hu₂
        | smul a u _ hu => rw [smul_mul_assoc]; exact M.smul_mem a hu
    have hM_fg : M.FG := ⟨s.image Subtype.val, rfl⟩
    have _ : Module.Finite A M := Module.Finite.iff_fg.mpr hM_fg
    let fRM : R →ₗ[A] M :=
      { toFun := fun r ↦ ⟨r.1, hR_sub_M r.1 r.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfRM_inj : Function.Injective fRM := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : M → L) h)
    exact Module.Finite.of_injective fRM hfRM_inj
  have hB_sub_R : ∀ y ∈ integralClosure A L, y ∈ R := by
    intro y hy_int
    let ιOR : O →+* R :=
      { toFun := fun o ↦ ⟨o.1, Algebra.subset_adjoin ⟨o, trivial, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let I : Ideal R :=
      { carrier := {r : R | (r : L) * y ∈ R}
        add_mem' := fun {r₁ r₂} h₁ h₂ ↦ by
          change ((r₁ : L) + (r₂ : L)) * y ∈ R
          rw [add_mul]; exact R.add_mem h₁ h₂
        zero_mem' := by change (0 : L) * y ∈ R; rw [zero_mul]; exact R.zero_mem
        smul_mem' := fun c {r} hr ↦ by
          change ((c : L) * (r : L)) * y ∈ R
          rw [mul_assoc]; exact R.mul_mem c.2 hr }
    by_contra hyR
    have hI_ne : I ≠ ⊤ := fun htop ↦ hyR (by
      have h1 : (1 : R) ∈ I := htop ▸ trivial
      change (1 : L) * y ∈ R at h1
      rwa [one_mul] at h1)
    obtain ⟨𝔐, h𝔐_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne
    let p : Ideal O := 𝔐.comap ιOR
    have _ : p.IsPrime := h𝔐_max.isPrime.comap ιOR
    by_cases hp_bot : p = ⊥
    · obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := O) y
      have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have hb_in : ιOR b ∈ I := by
        change (b : L) * y ∈ R
        have hby : (b : L) * y = (a : L) := by
          rw [← hab]
          exact mul_div_cancel₀ (algebraMap O L a)
            (show (algebraMap O L b) ≠ 0 from fun h0 ↦ hb0 (Subtype.ext h0))
        rw [hby]; exact (ιOR a).2
      have hbp : b ∈ p := hI_le hb_in
      rw [hp_bot, Ideal.mem_bot] at hbp
      exact hb0 hbp
    · let Op := Localization.AtPrime p
      have _ : IsDomain Op :=
        IsLocalization.isDomain_of_le_nonZeroDivisors Op p.primeCompl_le_nonZeroDivisors
      have _ : IsIntegrallyClosed Op :=
        isIntegrallyClosed_of_isLocalization Op p.primeCompl p.primeCompl_le_nonZeroDivisors
      have hdim_Op : ringKrullDim Op = 1 := by
        refine le_antisymm ((ringKrullDim_localization_le p.primeCompl _).trans hdimO) ?_
        have hm_ne : maximalIdeal Op ≠ ⊥ := by
          obtain ⟨t, htp, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_bot
          intro hbot
          have hmem : algebraMap O Op t ∈ maximalIdeal Op := by
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p]
            exact Ideal.mem_map_of_mem _ htp
          rw [hbot, Ideal.mem_bot] at hmem
          exact ht0 (IsLocalization.injective Op p.primeCompl_le_nonZeroDivisors
            (hmem.trans (map_zero _).symm))
        let l : LTSeries (PrimeSpectrum Op) :=
          ⟨1, ![⟨⊥, Ideal.isPrime_bot⟩, ⟨maximalIdeal Op, Ideal.IsMaximal.isPrime' _⟩], fun i ↦ by
            fin_cases i
            exact lt_of_le_of_ne bot_le (fun h ↦ hm_ne (congrArg PrimeSpectrum.asIdeal h.symm))⟩
        rw [ringKrullDim]
        exact le_iSup (fun s : LTSeries (PrimeSpectrum Op) ↦ (s.length : WithBot ℕ∞)) l
      have _ : IsDiscreteValuationRing Op :=
        IsDiscreteValuationRing.of_ringKrullDim_eq_one hdim_Op
      have hunit_p : ∀ s : p.primeCompl, IsUnit (algebraMap O L s.1) := fun s ↦
        IsUnit.mk0 (s.1 : L) fun h0 ↦ s.2 (by
          have : s.1 = 0 := Subtype.ext h0
          rw [this]; exact p.zero_mem)
      let ψp : Op →+* L := IsLocalization.lift hunit_p
      let _ : Algebra Op L := ψp.toAlgebra
      have hψp_O : ∀ o : O, algebraMap Op L (algebraMap O Op o) = (o : L) := fun o ↦
        IsLocalization.lift_eq hunit_p o
      have _ : IsFractionRing Op L := by
        refine ⟨?_, ?_, ?_⟩
        · intro x
          refine IsUnit.mk0 (algebraMap Op L x.1) fun h0 ↦
            (mem_nonZeroDivisors_iff_ne_zero.mp x.2) ?_
          obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p.primeCompl x.1
          have ha0 : a = 0 := Subtype.ext (by
            have h1 := congrArg (algebraMap Op L) has
            rw [map_mul, h0, zero_mul, hψp_O] at h1
            exact h1.symm)
          rw [ha0, map_zero] at has
          exact (IsLocalization.map_units Op s).mul_left_eq_zero.mp has
        · intro z
          obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors O) z
          have hs0 : s.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
          refine ⟨(algebraMap O Op a, ⟨algebraMap O Op s.1,
            mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs0
              (IsLocalization.injective Op p.primeCompl_le_nonZeroDivisors
                (h0.trans (map_zero _).symm))⟩), ?_⟩
          rw [hψp_O, hψp_O]
          exact has
        · intro x₁ x₂ hx
          refine ⟨1, ?_⟩
          rw [OneMemClass.coe_one, one_mul, one_mul]
          have hsub : algebraMap Op L (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
          obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p.primeCompl (x₁ - x₂)
          have ha0 : a = 0 := Subtype.ext (by
            have h1 := congrArg (algebraMap Op L) has
            rw [map_mul, hsub, zero_mul, hψp_O] at h1
            exact h1.symm)
          rw [ha0, map_zero] at has
          exact sub_eq_zero.mp ((IsLocalization.map_units Op s).mul_left_eq_zero.mp has)
      have hR_in_Op : ∀ r : R, ∃ q : Op, algebraMap Op L q = (r : L) := fun r ↦ by
        by_cases hr0 : (r : L) = 0
        · exact ⟨0, by rw [map_zero, hr0]⟩
        rcases ValuationRing.isInteger_or_isInteger Op (r : L) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q, hq⟩
        · by_cases hqu : IsUnit q
          · refine ⟨((hqu.unit⁻¹ : Opˣ) : Op), ?_⟩
            have hmul : algebraMap Op L ((hqu.unit⁻¹ : Opˣ) : Op) * (r : L)⁻¹ = 1 := by
              rw [← hq, ← map_mul, hqu.val_inv_mul, map_one]
            calc algebraMap Op L ((hqu.unit⁻¹ : Opˣ) : Op)
                = algebraMap Op L ((hqu.unit⁻¹ : Opˣ) : Op) * (r : L)⁻¹ * (r : L) := by
                    rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
              _ = (r : L) := by rw [hmul, one_mul]
          · exfalso
            have hqm : q ∈ maximalIdeal Op := by
              by_contra hnm; exact hqu (IsLocalRing.notMem_maximalIdeal.mp hnm)
            obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p.primeCompl q
            have ham : algebraMap O Op a ∈ maximalIdeal Op := by
              rw [← has]; exact Ideal.mul_mem_right _ _ hqm
            have hap : a ∈ p := (IsLocalization.AtPrime.to_map_mem_maximal_iff Op p a).mp ham
            have hmulL : (r : L)⁻¹ * (s.1 : L) = (a : L) := by
              have h1 := congrArg (algebraMap Op L) has
              rw [map_mul, hq, hψp_O, hψp_O] at h1
              exact h1
            have hs_eq : (s.1 : L) = (r : L) * (a : L) := by
              rw [← hmulL, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
            have hsR : ιOR s.1 = r * ιOR a := Subtype.ext hs_eq
            have hs𝔐 : ιOR s.1 ∈ 𝔐 := by rw [hsR]; exact Ideal.mul_mem_left 𝔐 r hap
            exact s.2 hs𝔐
      have hy_Op : ∃ q : Op, algebraMap Op L q = y := by
        obtain ⟨P, hP_monic, hPy⟩ := hy_int
        let coeffOp : ℕ → Op := fun n ↦
          (hR_in_Op ⟨algebraMap A L (P.coeff n), R.algebraMap_mem _⟩).choose
        have hcoeffOp : ∀ n, algebraMap Op L (coeffOp n) = algebraMap A L (P.coeff n) := fun n ↦
          (hR_in_Op ⟨algebraMap A L (P.coeff n), R.algebraMap_mem _⟩).choose_spec
        let Q : Polynomial Op :=
          Polynomial.X ^ P.natDegree +
            ∑ i ∈ Finset.range P.natDegree, Polynomial.C (coeffOp i) * Polynomial.X ^ i
        have hQ_monic : Q.Monic := by
          refine Polynomial.monic_X_pow_add ?_
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
          intro i hi
          have hi' : i < P.natDegree := Finset.mem_range.mp hi
          exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hi')
        have hQy : Polynomial.aeval y Q = 0 := by
          have hP_split : P = Polynomial.X ^ P.natDegree +
              ∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
            conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
            rw [Finset.sum_range_succ, add_comm, hP_monic.coeff_natDegree, map_one, one_mul]
          have h1 : Polynomial.eval₂RingHom (algebraMap A L) y
              (Polynomial.X ^ P.natDegree +
                ∑ i ∈ Finset.range P.natDegree,
                  Polynomial.C (P.coeff i) * Polynomial.X ^ i) = 0 := by
            rw [← hP_split]; exact hPy
          change Polynomial.eval₂RingHom (algebraMap Op L) y Q = 0
          refine Eq.trans ?_ h1
          simp only [Q, map_add, map_pow, map_sum, map_mul]
          congr 1
          · simp [Polynomial.eval₂RingHom]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Polynomial.eval₂RingHom, hcoeffOp]
        exact (isIntegrallyClosed_iff L).mp inferInstance ⟨Q, hQ_monic, hQy⟩
      obtain ⟨q, hq⟩ := hy_Op
      obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p.primeCompl q
      have hsy : (s.1 : L) * y = (a : L) := by
        have h1 := congrArg (algebraMap Op L) has
        rw [map_mul, hq, hψp_O, hψp_O, mul_comm] at h1
        exact h1
      have hsI : ιOR s.1 ∈ I := by
        change (s.1 : L) * y ∈ R
        rw [hsy]; exact (ιOR a).2
      exact s.2 (hI_le hsI)
  let B := integralClosure A L
  let fBR : B →ₗ[A] R :=
    { toFun := fun b ↦ ⟨b.1, hB_sub_R b.1 b.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfBR_inj : Function.Injective fBR := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : R → L) h)
  have _ : Module.Finite A B := Module.Finite.of_injective fBR hfBR_inj
  exact TauCeti.Ring.IsN1.of_finite_integralClosure L

/-- Every stalk of a 1-dimensional integral Noetherian scheme `C` proper over `Spec (.of S)`
(where `S` is a complete Noetherian local ring) is an N-1 ring. -/
theorem isN1_stalk_of_isProper_specComplete {C : Scheme.{u}} [IsIntegral C]
    [IsNoetherian C] (hdimC : topologicalKrullDim C ≤ 1)
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (π : C ⟶ Spec (.of S)) [IsProper π] (c : C) :
    TauCeti.Ring.IsN1 (C.presheaf.stalk c) := by
  classical
  obtain ⟨U, hU, hcU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top c)
  have _ : Nonempty U := ⟨⟨c, hcU⟩⟩
  let D := Γ(C, U)
  have _ : IsDomain D := inferInstance
  have _ : IsNoetherianRing D := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let P := hU.primeIdealOf ⟨c, hcU⟩
  have _ : P.asIdeal.IsPrime := P.2
  let _ := C.presheaf.algebra_section_stalk ⟨c, hcU⟩
  have _ : IsLocalization.AtPrime (C.presheaf.stalk c) P.asIdeal := hU.isLocalization_stalk ⟨c, hcU⟩
  let φ : S →+* D := (π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of S)).inv.hom
  let _ : Algebra S D := φ.toAlgebra
  have _ : Algebra.FiniteType S D := finiteType_affineSection_of_locallyOfFiniteType π hU
  let pS : Ideal S := RingHom.ker φ
  have _ : pS.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨hfac, hpS_eq⟩ := ker_affineRingHom_eq_genericPoint π hU ⟨c, hcU⟩
  let S₀ := S ⧸ pS
  have _ : IsDomain S₀ := (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance
  have _ : IsLocalRing S₀ := IsLocalRing.of_surjective' (Ideal.Quotient.mk pS)
    Ideal.Quotient.mk_surjective
  have hdimS₀ : ringKrullDim S₀ ≤ 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hpS_eq)]
    exact ringKrullDim_quotient_genericPoint_le_one hdimC π
  let φ₀ : S₀ →+* D := Ideal.Quotient.lift pS φ (fun _ hr ↦ hr)
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let _ : Algebra S₀ D := φ₀.toAlgebra
  have _ : IsScalarTower S S₀ D := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.FiniteType S₀ D := Algebra.FiniteType.of_restrictScalars_finiteType S S₀ D
  -- Case 1: `maximalIdeal S₀ = ⊥` (`S₀` is a field) ⇒ `D` is Nagata ⇒ stalk is N-1.
  by_cases hbot : maximalIdeal S₀ = ⊥
  · let _ : Field S₀ := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
    have _ : TauCeti.Ring.IsNagata D :=
      TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType S₀ D
    exact TauCeti.Ring.isN1_of_isLocalization P.asIdeal.primeCompl (C.presheaf.stalk c)
  · obtain ⟨a₀, ha₀_max, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let aD : D := φ₀ a₀
    have haD0 : aD ≠ 0 := fun h0 ↦ ha₀_ne (hφ₀_inj (h0.trans (map_zero φ₀).symm))
    let _ : Field (Localization.Away a₀) :=
      (isField_localization_away_of_dim_le_one hdimS₀ ha₀_max ha₀_ne).toField
    let Da := Localization.Away aD
    have _ : IsDomain Da :=
      IsLocalization.isDomain_of_le_nonZeroDivisors Da
        (powers_le_nonZeroDivisors_of_noZeroDivisors haD0)
    let f_loc : Localization.Away a₀ →+* Da :=
      IsLocalization.Away.lift (g := (algebraMap D Da).comp φ₀) (x := a₀)
        (IsLocalization.Away.algebraMap_isUnit (S := Da) aD)
    have hf_loc_eq : ∀ r : S₀, f_loc (algebraMap S₀ (Localization.Away a₀) r) =
        algebraMap D Da (φ₀ r) := fun r ↦
      IsLocalization.Away.lift_eq (g := (algebraMap D Da).comp φ₀) a₀
        (IsLocalization.Away.algebraMap_isUnit (S := Da) aD) r
    let _ : Algebra (Localization.Away a₀) Da := f_loc.toAlgebra
    have _ : Algebra.FiniteType (Localization.Away a₀) Da :=
      finiteType_localization_away (S₀ := S₀) (D := D) a₀
    -- Case 2a: `aD ∉ P.asIdeal` ⇒ `stalk c` is a localization of the Nagata ring `Da`.
    by_cases haP : aD ∉ P.asIdeal
    · have _ : TauCeti.Ring.IsNagata Da :=
        TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType (Localization.Away a₀) Da
      have hdisj : Disjoint (Submonoid.powers aD : Set D) (P.asIdeal : Set D) := by
        rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact haP (P.2.mem_of_pow_mem k hk)
      let Pa := P.asIdeal.map (algebraMap D Da)
      have _ : Pa.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers aD) _ P.asIdeal
        P.2 hdisj
      have _ : IsDomain (Localization.AtPrime Pa) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime Pa)
          Pa.primeCompl_le_nonZeroDivisors
      have _ : TauCeti.Ring.IsN1 (Localization.AtPrime Pa) := inferInstance
      have hloc_Pa := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Submonoid.powers aD) (Localization.AtPrime Pa) Pa
      have hcomap : Pa.comap (algebraMap D Da) = P.asIdeal :=
        IsLocalization.under_map_of_isPrime_disjoint (.powers aD) _ P.2 hdisj
      have hsubP : (Pa.comap (algebraMap D Da)).primeCompl = P.asIdeal.primeCompl := by
        ext t; simp [hcomap]
      let e1 : Localization.AtPrime Pa ≃+* C.presheaf.stalk c :=
        (@IsLocalization.algEquiv D _ P.asIdeal.primeCompl (Localization.AtPrime Pa) _ _
          (hsubP ▸ hloc_Pa) (C.presheaf.stalk c) _ _ _).toRingEquiv
      let _ : Algebra (Localization.AtPrime Pa) (C.presheaf.stalk c) := e1.toRingHom.toAlgebra
      have _ : IsLocalization (⊥ : Submonoid (Localization.AtPrime Pa)) (C.presheaf.stalk c) :=
        ⟨fun ⟨x, hx⟩ ↦ by
            change IsUnit (e1 x)
            rw [Submonoid.mem_bot.mp hx, map_one]; exact isUnit_one,
         fun y ↦ ⟨(e1.symm y, 1), by
            change y * e1 1 = e1 (e1.symm y)
            rw [map_one, mul_one, e1.apply_symm_apply]⟩,
         fun {x₁ x₂} h ↦ ⟨1, by
            rw [OneMemClass.coe_one, one_mul, one_mul]
            exact e1.injective h⟩⟩
      exact TauCeti.Ring.isN1_of_isLocalization (⊥ : Submonoid (Localization.AtPrime Pa))
        (C.presheaf.stalk c)
    · -- Case 2b: `aD ∈ P.asIdeal` ⇒ `Da` is a field finite over `Frac(S₀)`, apply complete `S₀`!
      push Not at haP
      have hDa_field : IsField Da := by
        refine isField_of_forall_isPrime_eq_bot fun Q hQ ↦ ?_
        let q₁ := Q.comap (algebraMap D Da)
        have hq₁_prime : q₁.IsPrime := hQ.comap _
        by_contra hQne
        have hq₁_ne : q₁ ≠ ⊥ := fun h0 ↦ hQne (by
          rw [← IsLocalization.map_under (Submonoid.powers aD) Da Q]
          change q₁.map (algebraMap D Da) = ⊥
          rw [h0, Ideal.map_bot])
        have haD_not : aD ∉ q₁ := fun hm ↦
          hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hm (IsLocalization.Away.algebraMap_isUnit aD))
        let y₁ : C := hU.fromSpec ⟨q₁, hq₁_prime⟩
        have hπy₁ : (π y₁).asIdeal = pS := by
          have h1 : π y₁ = Spec.map (CommRingCat.ofHom φ) ⟨q₁, hq₁_prime⟩ :=
            congrArg (fun m : Spec (.of D) ⟶ Spec (.of S) ↦ m ⟨q₁, hq₁_prime⟩) hfac
          rw [h1]
          have hcomap_S₀ : q₁.comap φ₀ = ⊥ := by
            have _ : Ring.KrullDimLE 1 S₀ := Ring.krullDimLE_iff.mpr hdimS₀
            rcases Ring.krullDimLE_one_iff.mp inferInstance (q₁.comap φ₀) (hq₁_prime.comap φ₀)
              with hmin | hmax
            · exact le_antisymm (hmin.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
            · exfalso
              have hm : aD ∈ q₁ := by
                change φ₀ a₀ ∈ q₁
                rw [← Ideal.mem_comap, IsLocalRing.eq_maximalIdeal hmax]
                exact ha₀_max
              exact haD_not hm
          ext s
          change φ s ∈ q₁ ↔ s ∈ pS
          have : φ s = φ₀ (Ideal.Quotient.mk pS s) := rfl
          rw [this, ← Ideal.mem_comap, hcomap_S₀, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
        have hclosed : IsClosedMap π := π.isClosedMap
        have hmax_mem : IsLocalRing.closedPoint S ∈ π '' closure ({y₁} : Set C) := by
          have hcl := hclosed _ (isClosed_closure (s := ({y₁} : Set C)))
          have hsub : closure {π y₁} ⊆ π '' closure ({y₁} : Set C) :=
            hcl.closure_subset_iff.mpr
              (Set.singleton_subset_iff.mpr ⟨y₁, subset_closure rfl, rfl⟩)
          refine hsub (specializes_iff_mem_closure.mp
            ((PrimeSpectrum.le_iff_specializes _ _).mp ?_))
          change (π y₁).asIdeal ≤ maximalIdeal S
          rw [hπy₁]; exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
        obtain ⟨x₁, hx₁_cl, hx₁_eq⟩ := hmax_mem
        have hne_pS_max : pS ≠ maximalIdeal S := fun h0 ↦ hbot (by
          have hmap : (maximalIdeal S).map (Ideal.Quotient.mk pS) = maximalIdeal (S ⧸ pS) :=
            IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
          change maximalIdeal (S ⧸ pS) = ⊥
          rw [← hmap, ← h0]
          exact Ideal.map_quotient_self pS)
        have hne1 : genericPoint C ≠ y₁ := by
          intro heq
          have hηU : genericPoint C ∈ U := genericPoint_mem_of_nonempty_open ⟨c, hcU⟩
          have hη_eq : hU.fromSpec (hU.primeIdealOf ⟨genericPoint C, hηU⟩) = genericPoint C :=
            hU.fromSpec_primeIdealOf ⟨genericPoint C, hηU⟩
          have h1 : hU.fromSpec ⟨q₁, hq₁_prime⟩ =
              hU.fromSpec (hU.primeIdealOf ⟨genericPoint C, hηU⟩) :=
            heq.symm.trans hη_eq.symm
          have h2 : (⟨q₁, hq₁_prime⟩ : PrimeSpectrum D) =
              hU.primeIdealOf ⟨genericPoint C, hηU⟩ :=
            hU.fromSpec.isOpenEmbedding.injective h1
          have hbot' : q₁ = ⊥ :=
            (congrArg PrimeSpectrum.asIdeal h2).trans
              (congrArg PrimeSpectrum.asIdeal (primeIdealOf_genericPoint_eq_bot hU hηU))
          exact hq₁_ne hbot'
        have hne2 : y₁ ≠ x₁ := fun h ↦ hne_pS_max (by rw [← hπy₁, h, hx₁_eq]; rfl)
        exact absurd ((two_le_topologicalKrullDim_of_chain
          (specializes_iff_mem_closure.mpr hx₁_cl) hne1 hne2).trans hdimC) (by decide)
      let _ : Field Da := hDa_field.toField
      have hDa_fin : Module.Finite (Localization.Away a₀) Da := by
        obtain ⟨s, g, hg_inj, hg_fin⟩ :=
          exists_finite_inj_algHom_of_fg (Localization.Away a₀) Da
        let _ : Algebra (MvPolynomial (Fin s) (Localization.Away a₀)) Da := g.toRingHom.toAlgebra
        have _ : Module.Finite (MvPolynomial (Fin s) (Localization.Away a₀)) Da :=
          RingHom.finite_algebraMap.mp hg_fin
        have _ : Algebra.IsIntegral (MvPolynomial (Fin s) (Localization.Away a₀)) Da :=
          Algebra.IsIntegral.of_finite _ _
        have hpoly_field : IsField (MvPolynomial (Fin s) (Localization.Away a₀)) :=
          (Algebra.IsIntegral.isField_iff_isField hg_inj).mpr (Field.toIsField Da)
        have hs0 : s = 0 := by
          by_contra hne
          obtain ⟨q, hq⟩ := hpoly_field.mul_inv_cancel (MvPolynomial.X_ne_zero
            (R := Localization.Away a₀) (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin s))
          have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : Localization.Away a₀))) hq
          simp at h1
        subst hs0
        let _ : Module.Finite (Localization.Away a₀)
            (MvPolynomial (Fin 0) (Localization.Away a₀)) :=
          Module.Finite.equiv
            (MvPolynomial.isEmptyAlgEquiv (Localization.Away a₀) (Fin 0)).symm.toLinearEquiv
        exact Module.Finite.trans (MvPolynomial (Fin 0) (Localization.Away a₀)) Da
      have _ : Module.Finite S S₀ :=
        RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
      have hcompS : IsAdicComplete (maximalIdeal S) S₀ :=
        IsAdicComplete.of_finite (maximalIdeal S) S₀
      have hmax_S₀ : (maximalIdeal S).map (algebraMap S S₀) = maximalIdeal S₀ :=
        IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
      have _ : IsAdicComplete (maximalIdeal S₀) S₀ :=
        hmax_S₀ ▸ (IsAdicComplete.map_algebraMap_iff (maximalIdeal S) S₀).mpr hcompS
      have _ : TauCeti.Ring.IsJapanese S₀ :=
        TauCeti.Excellence.isJapanese_of_isAdicComplete_dim_le_one S₀ hdimS₀
      let ψ_stalk : C.presheaf.stalk c →+* Da :=
        IsLocalization.lift (M := P.asIdeal.primeCompl) (g := algebraMap D Da) (fun s ↦
          IsUnit.mk0 (algebraMap D Da s.1) (fun h0 ↦ s.2 (by
            have : s.1 = 0 := IsLocalization.injective Da
              (powers_le_nonZeroDivisors_of_noZeroDivisors haD0) (h0.trans (map_zero _).symm)
            rw [this]; exact P.asIdeal.zero_mem)))
      let _ : Algebra (C.presheaf.stalk c) Da := ψ_stalk.toAlgebra
      let _ : Algebra S₀ (C.presheaf.stalk c) :=
        ((algebraMap D (C.presheaf.stalk c)).comp φ₀).toAlgebra
      have _ : IsScalarTower S₀ (C.presheaf.stalk c) Da := ⟨fun r x y ↦ by
        simp only [Algebra.smul_def, map_mul, mul_assoc]
        congr 1
        change ψ_stalk (algebraMap D (C.presheaf.stalk c) (φ₀ r)) = algebraMap D Da (φ₀ r)
        exact IsLocalization.lift_eq _ (φ₀ r)⟩
      have _ : IsScalarTower S₀ (Localization.Away a₀) Da := ⟨fun r x y ↦ by
        simp only [Algebra.smul_def, map_mul, mul_assoc]
        congr 1
        exact hf_loc_eq r⟩
      have _ : IsFractionRing S₀ (Localization.Away a₀) := by
        refine ⟨?_, ?_, ?_⟩
        · intro x
          exact IsUnit.mk0 (algebraMap S₀ _ x.1) (fun h0 ↦
            (mem_nonZeroDivisors_iff_ne_zero.mp x.2)
              (IsLocalization.injective (Localization.Away a₀)
                (powers_le_nonZeroDivisors_of_noZeroDivisors ha₀_ne) (h0.trans (map_zero _).symm)))
        · intro z
          obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers a₀) z
          exact ⟨(r, ⟨a₀ ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k ha₀_ne)⟩), by
            simpa [map_pow] using hr⟩
        · intro x y hxy
          exact ⟨1, by
            rw [OneMemClass.coe_one, one_mul, one_mul]
            exact IsLocalization.injective (Localization.Away a₀)
              (powers_le_nonZeroDivisors_of_noZeroDivisors ha₀_ne) hxy⟩
      have _ : IsFractionRing (C.presheaf.stalk c) Da := by
        refine ⟨?_, ?_, ?_⟩
        · intro x
          refine IsUnit.mk0 (ψ_stalk x) fun h0 ↦ (mem_nonZeroDivisors_iff_ne_zero.mp x.2) ?_
          obtain ⟨⟨d, s⟩, hds⟩ := IsLocalization.surj P.asIdeal.primeCompl x.1
          have h1 : algebraMap D Da d = 0 := by
            have := congrArg ψ_stalk hds
            rw [map_mul, h0, zero_mul, IsLocalization.lift_eq] at this
            exact this.symm
          have hd0 : d = 0 := IsLocalization.injective Da
            (powers_le_nonZeroDivisors_of_noZeroDivisors haD0) (h1.trans (map_zero _).symm)
          rw [hd0, map_zero] at hds
          exact (IsLocalization.map_units (C.presheaf.stalk c) s).mul_left_eq_zero.mp hds
        · intro z
          obtain ⟨⟨d, ⟨_, k, rfl⟩⟩, hdz⟩ := IsLocalization.surj (Submonoid.powers aD) z
          refine ⟨(algebraMap D (C.presheaf.stalk c) d,
            ⟨algebraMap D (C.presheaf.stalk c) (aD ^ k),
              mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ pow_ne_zero k haD0
                (IsLocalization.injective (C.presheaf.stalk c)
                  P.asIdeal.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)))⟩), ?_⟩
          change z * ψ_stalk (algebraMap D (C.presheaf.stalk c) (aD ^ k)) =
            ψ_stalk (algebraMap D (C.presheaf.stalk c) d)
          rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
          exact hdz
        · intro x y hxy
          refine ⟨1, ?_⟩
          rw [OneMemClass.coe_one, one_mul, one_mul]
          have hsub : ψ_stalk (x - y) = 0 := by
            change ψ_stalk x = ψ_stalk y at hxy
            rw [map_sub, hxy, sub_self]
          obtain ⟨⟨d, s⟩, hds⟩ := IsLocalization.surj P.asIdeal.primeCompl (x - y)
          have h1 : algebraMap D Da d = 0 := by
            have := congrArg ψ_stalk hds
            rw [map_mul, hsub, zero_mul, IsLocalization.lift_eq] at this
            exact this.symm
          have hd0 : d = 0 := IsLocalization.injective Da
            (powers_le_nonZeroDivisors_of_noZeroDivisors haD0) (h1.trans (map_zero _).symm)
          rw [hd0, map_zero] at hds
          exact sub_eq_zero.mp
            ((IsLocalization.map_units (C.presheaf.stalk c) s).mul_left_eq_zero.mp hds)
      have _ : IsFractionRing (integralClosure S₀ Da) Da :=
        integralClosure.isFractionRing_of_finite_extension (Localization.Away a₀) Da
      have hO_fin : Module.Finite S₀ (integralClosure S₀ Da) :=
        TauCeti.Ring.IsJapanese.finite_integralClosure (R := S₀) (Localization.Away a₀) Da
      have hS₀_inj : Function.Injective (algebraMap S₀ (C.presheaf.stalk c)) := fun x y hxy ↦
        hφ₀_inj (IsLocalization.injective (C.presheaf.stalk c)
          P.asIdeal.primeCompl_le_nonZeroDivisors hxy)
      exact isN1_of_subring_finite_integralClosure hdimS₀ hS₀_inj hO_fin

end ProperAndCurves

end AlgebraicGeometry
