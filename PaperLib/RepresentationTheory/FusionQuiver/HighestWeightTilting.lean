module

public import PaperLib.RepresentationTheory.Tilting.Defs.ExtOrthogonal
public import PaperLib.RepresentationTheory.Tilting.Defs.Coresolution
public import PaperLib.RepresentationTheory.Tilting.Defs.TiltingObject
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Data.Fintype.Card
public import TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Injective
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic

/-!
# Highest-Weight Categories, Finite Filtrations, and Characteristic Tilting Objects

This module develops finite $\mathcal{P}$-filtrations in abelian categories, the
Cline--Parshall--Scott highest-weight category formalism with standard and costandard objects,
Ringel's standard--costandard $\mathrm{Ext}$-orthogonality and finite homological dimension
bounds on finite weight posets, the bridge to Bongartz--Miyashita tilting and cotilting objects,
and a concrete non-semisimple witness on pointwise finite-dimensional representations of the
oriented $A_2$ quiver over an arbitrary field. All results are proved under standard Lean axioms.

## Main declarations

* `CategoryTheory.ObjectProperty.hasFiltrationOfLength`, `hasFiltration`: finite filtration hulls,
  closure properties, exact-functor preservation, double-filtration $\mathrm{Ext}$- and
  $\mathrm{Hom}$-vanishing, and homological dimension transfer.
* `CategoryTheory.Abelian.HighestWeightCategory`: Cline--Parshall--Scott highest-weight structure,
  $\mathcal{F}(\Delta)$, $\mathcal{F}(\nabla)$, $\mathcal{F}(\Delta) \cap \mathcal{F}(\nabla)$,
  $\mathrm{Ext}$-orthogonality, maximal-weight identifications, finite-poset dimension bounds,
  and the bridge to `IsTiltingObject` and `IsCotiltingObject`.
* `CategoryTheory.Abelian.kroneckerA2HighestWeightCategory`,
  `exists_ext_ne_zero_finDimKroneckerA2`, `isTiltingObject_finDimA2CharTilting`,
  `not_projective_finDimA2CharTilting`: non-semisimple $A_2$ witness with non-projective
  characteristic $1$-tilting object $P_1 \oplus S_1$.
-/

public section

universe w t v' v u' u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-! ## Section 1: Finite `P`-filtrations in abelian categories -/

namespace CategoryTheory.ObjectProperty

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti ZeroObject

section FiltrationGeneral

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Length-`n` finite `P`-filtration hull $\mathcal{F}_n(\mathcal{P})$: length `0` is zero
objects, and length `n + 1` is extensions of `P`-objects by length-`n` `P`-filtered subobjects. -/
inductive hasFiltrationOfLength (P : ObjectProperty C) : ℕ → ObjectProperty C
  | /-- Every zero object admits a length-`0` `P`-filtration. -/
    zero (X : C) (hX : IsZero X) : hasFiltrationOfLength P 0 X
  | /-- Extending a length-`n` `P`-filtered `S.X₁` by `S.X₃ ∈ P` gives length `n + 1`. -/
    succ (S : ShortComplex C) (n : ℕ) (hS : S.ShortExact)
      (h₁ : hasFiltrationOfLength P n S.X₁) (h₃ : P S.X₃) :
      hasFiltrationOfLength P (n + 1) S.X₂

/-- The finite `P`-filtration hull $\mathcal{F}(\mathcal{P}) := \bigcup_{n \in \mathbb{N}}
\mathcal{F}_n(\mathcal{P})$. -/
@[expose] def hasFiltration (P : ObjectProperty C) : ObjectProperty C :=
  ⨆ n : ℕ, P.hasFiltrationOfLength n

/-- Definitional equation for `hasFiltration`. -/
lemma hasFiltration_def (P : ObjectProperty C) :
    P.hasFiltration = ⨆ n : ℕ, P.hasFiltrationOfLength n := rfl

/-- `X` belongs to `P.hasFiltration` iff it belongs to `P.hasFiltrationOfLength n` for some `n`. -/
@[simp, grind =] theorem hasFiltration_iff {P : ObjectProperty C} {X : C} :
    P.hasFiltration X ↔ ∃ n : ℕ, P.hasFiltrationOfLength n X := prop_iSup_iff _ X

/-- Length-`0` `P`-filtration characterizes zero objects. -/
@[simp, grind =] theorem hasFiltrationOfLength_zero_iff {P : ObjectProperty C} {X : C} :
    P.hasFiltrationOfLength 0 X ↔ IsZero X :=
  ⟨fun h ↦ match h with | .zero _ hX => hX, hasFiltrationOfLength.zero X⟩

namespace hasFiltrationOfLength

/-- Monotonicity of `hasFiltrationOfLength n` in `P`. -/
theorem monotone {P Q : ObjectProperty C} {n : ℕ} (hPQ : P ≤ Q) :
    P.hasFiltrationOfLength n ≤ Q.hasFiltrationOfLength n := fun _ hX ↦ by
  induction hX with
  | zero X hX => exact .zero X hX
  | succ S n hS _ h₃ ih => exact .succ S n hS ih (hPQ S.X₃ h₃)

/-- `hasFiltrationOfLength P n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphisms (P : ObjectProperty C) (n : ℕ) :
    (P.hasFiltrationOfLength n).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := match hX with
    | .zero _ hX => .zero Y (hX.of_iso e.symm)
    | .succ S n hS h₁ h₃ =>
      let T : ShortComplex C := ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)
      let eS : S ≅ T := ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [T]) (by simp [T])
      .succ T n (ShortComplex.shortExact_of_iso eS hS) h₁ h₃

/-- Exact functors preserving zero morphisms preserve `hasFiltrationOfLength n`. -/
theorem map_exactFunctor {P : ObjectProperty C} {n : ℕ}
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] {Q : ObjectProperty D}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : P ≤ Q.inverseImage F) :
    P.hasFiltrationOfLength n ≤ (Q.hasFiltrationOfLength n).inverseImage F := fun _ hX ↦ by
  induction hX with
  | zero X hX => exact .zero (F.obj X) (F.map_isZero hX)
  | succ S n hS _ h₃ ih => exact .succ (S.map F) n (hS.map_of_exact F) ih (hF S.X₃ h₃)

/-- Every length-`n` `P`-filtration belongs to `P.hasFiltration`. -/
theorem le_hasFiltration {P : ObjectProperty C} {n : ℕ} :
    P.hasFiltrationOfLength n ≤ P.hasFiltration := le_iSup _ n

/-- If `P` is empty on all objects, every `P`-filtered object of length `n` is zero. -/
theorem isZero_of_forall_not {P : ObjectProperty C} {n : ℕ} {X : C}
    (hP : ∀ Y, ¬ P Y) (hX : P.hasFiltrationOfLength n X) : IsZero X := by
  cases hX with | zero _ hZ => exact hZ | succ _ _ _ _ h₃ => exact False.elim (hP _ h₃)

end hasFiltrationOfLength

namespace hasFiltration

/-- Monotonicity of `hasFiltration` in `P`. -/
theorem monotone {P Q : ObjectProperty C} (hPQ : P ≤ Q) : P.hasFiltration ≤ Q.hasFiltration :=
  iSup_mono fun _ ↦ hasFiltrationOfLength.monotone hPQ

/-- `P.hasFiltration` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphisms (P : ObjectProperty C) :
    P.hasFiltration.IsClosedUnderIsomorphisms :=
  inferInstanceAs (⨆ n : ℕ, P.hasFiltrationOfLength n).IsClosedUnderIsomorphisms

/-- Exact functors preserving zero morphisms preserve `hasFiltration`. -/
theorem map_exactFunctor {P : ObjectProperty C}
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] {Q : ObjectProperty D}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : P ≤ Q.inverseImage F) : P.hasFiltration ≤ Q.hasFiltration.inverseImage F := fun X hX ↦ by
  obtain ⟨n, hX⟩ := hasFiltration_iff.mp hX
  exact hasFiltrationOfLength.le_hasFiltration _ (hasFiltrationOfLength.map_exactFunctor F hF X hX)

/-- Every zero object belongs to `P.hasFiltration`. -/
theorem prop_of_isZero {P : ObjectProperty C} {X : C} (hX : IsZero X) : P.hasFiltration X :=
  hasFiltrationOfLength.le_hasFiltration _ (.zero X hX)

/-- If `P` is empty on all objects, every `P`-filtered object is zero. -/
theorem isZero_of_forall_not {P : ObjectProperty C} {X : C}
    (hP : ∀ Y, ¬ P Y) (hX : P.hasFiltration X) : IsZero X := by
  obtain ⟨n, hn⟩ := hasFiltration_iff.mp hX
  exact hasFiltrationOfLength.isZero_of_forall_not hP hn

end hasFiltration

end FiltrationGeneral

section FiltrationAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `P.hasFiltration` contains a zero object. -/
instance instContainsZeroHasFiltration (P : ObjectProperty C) : P.hasFiltration.ContainsZero :=
  ⟨0, isZero_zero C, hasFiltration.prop_of_isZero (isZero_zero C)⟩

/-- Every object satisfying `P` admits a length-`1` `P`-filtration. -/
theorem hasFiltrationOfLength.of_prop {P : ObjectProperty C} : P ≤ P.hasFiltrationOfLength 1 :=
  fun X hX ↦ .succ (ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) (by simp)) 0
    (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) inferInstance).shortExact
    (.zero 0 (isZero_zero C)) hX

/-- Every object satisfying `P` belongs to `P.hasFiltration`. -/
theorem hasFiltration.le {P : ObjectProperty C} : P ≤ P.hasFiltration :=
  hasFiltrationOfLength.of_prop.trans hasFiltrationOfLength.le_hasFiltration

private lemma isIso_f_of_shortExact_of_isZero_X₃ {S : ShortComplex C} (hS : S.ShortExact)
    (h₃ : IsZero S.X₃) : IsIso S.f := by
  have : Mono S.f := hS.mono_f; have hg : S.g = 0 := h₃.eq_of_tgt _ _
  have : Epi S.f := ⟨fun {Z} u v huv ↦ by
    have hcomp : S.f ≫ (u - v) = 0 := by rw [Preadditive.comp_sub, huv, sub_self]
    let d : S.X₃ ⟶ Z := hS.gIsCokernel.desc (CokernelCofork.ofπ (u - v) hcomp)
    have hfac : S.g ≫ d = u - v :=
      hS.gIsCokernel.fac (CokernelCofork.ofπ (u - v) hcomp) WalkingParallelPair.one
    rw [hg, zero_comp] at hfac; exact sub_eq_zero.mp hfac.symm⟩
  exact isIso_of_mono_of_epi S.f

private lemma exists_middle_shortExact_of_shortExact {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (e : S.X₃ ≅ T.X₂) :
    ∃ (K : C) (a : S.X₁ ⟶ K) (b : K ⟶ T.X₁) (i : K ⟶ S.X₂) (p : S.X₂ ⟶ T.X₃)
      (hab : a ≫ b = 0) (hip : i ≫ p = 0),
      (ShortComplex.mk a b hab).ShortExact ∧ (ShortComplex.mk i p hip).ShortExact := by
  have := hS.mono_f; have := hS.epi_g; have := hT.mono_f; have := hT.epi_g
  let g' : S.X₂ ⟶ T.X₂ := S.g ≫ e.hom; have : Epi g' := epi_comp S.g e.hom
  let p : S.X₂ ⟶ T.X₃ := g' ≫ T.g; have : Epi p := epi_comp g' T.g
  let K : C := kernel p; let i : K ⟶ S.X₂ := kernel.ι p; have hip : i ≫ p = 0 := kernel.condition p
  have hOuter : (ShortComplex.mk i p hip).ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)) inferInstance inferInstance
  have hfp : S.f ≫ p = 0 := by simp only [p, g', ← Category.assoc, S.zero, zero_comp]
  let a : S.X₁ ⟶ K := kernel.lift p S.f hfp
  have hai : a ≫ i = S.f := kernel.lift_ι p S.f hfp; have : Mono a := mono_of_mono_fac hai
  have hig : (i ≫ g') ≫ T.g = 0 := by simpa only [p, Category.assoc] using hip
  let b : K ⟶ T.X₁ := hT.fIsKernel.lift (KernelFork.ofι (i ≫ g') hig)
  have hbu : b ≫ T.f = i ≫ g' :=
    hT.fIsKernel.fac (KernelFork.ofι (i ≫ g') hig) WalkingParallelPair.zero
  have hab : a ≫ b = 0 := by
    rw [← cancel_mono T.f, zero_comp, Category.assoc, hbu, ← Category.assoc, hai]
    simp only [g', ← Category.assoc, S.zero, zero_comp]
  have hPb : IsPullback i b g' T.f := IsPullback.of_isLimit (PullbackCone.IsLimit.mk hbu.symm
    (fun s ↦ kernel.lift p s.fst (by
      change s.fst ≫ g' ≫ T.g = 0
      rw [← Category.assoc, s.condition, Category.assoc, T.zero, comp_zero]))
    (fun s ↦ kernel.lift_ι p s.fst _)
    (fun s ↦ by rw [← cancel_mono T.f, Category.assoc, hbu, ← Category.assoc, kernel.lift_ι,
      s.condition]) (fun s m hm₁ _ ↦ by rw [← cancel_mono i, kernel.lift_ι]; exact hm₁))
  have : Epi (pullback.snd g' T.f) := Abelian.epi_pullback_of_epi_f g' T.f
  have : Epi b := by rw [← hPb.isoPullback_hom_snd]; exact epi_comp _ _
  have hEx : (ShortComplex.mk a b hab).Exact := ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι' _ _ fun {W} t ht ↦ by
      have htg : (t ≫ i) ≫ S.g = 0 := by
        rw [← cancel_mono e.hom, zero_comp, Category.assoc, Category.assoc]
        change t ≫ i ≫ g' = 0; rw [← hbu, ← Category.assoc, ht, zero_comp]
      refine ⟨hS.fIsKernel.lift (KernelFork.ofι (t ≫ i) htg), ?_⟩
      rw [← cancel_mono i, Category.assoc, hai]
      exact hS.fIsKernel.fac (KernelFork.ofι (t ≫ i) htg) WalkingParallelPair.zero)
  exact ⟨K, a, b, i, p, hab, hip,
    ShortComplex.ShortExact.mk' hEx inferInstance inferInstance, hOuter⟩

/-- Extension stability of finite `P`-filtrations with exact length additivity. -/
theorem hasFiltrationOfLength.of_shortExact {P : ObjectProperty C} {m n : ℕ}
    {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : P.hasFiltrationOfLength m S.X₁) (h₃ : P.hasFiltrationOfLength n S.X₃) :
    P.hasFiltrationOfLength (m + n) S.X₂ := by
  generalize hX₃ : S.X₃ = Y at h₃
  induction h₃ generalizing S with
  | zero Y hY =>
    have : IsIso S.f := isIso_f_of_shortExact_of_isZero_X₃ hS (hX₃ ▸ hY)
    simpa only [Nat.add_zero] using (P.hasFiltrationOfLength m).prop_of_iso (asIso S.f) h₁
  | succ T k hT _ hT₃ ih =>
    obtain ⟨K, a, b, i, p, hab, hip, hInner, hOuter⟩ :=
      exists_middle_shortExact_of_shortExact hS hT (eqToIso hX₃)
    exact .succ (ShortComplex.mk i p hip) (m + k) hOuter (ih hInner h₁ rfl) hT₃

/-- Opposite-direction step constructor: `P S.X₁` and `X₃ ∈ ℱ_n(P)` imply `X₂ ∈ ℱ_{n + 1}(P)`. -/
theorem hasFiltrationOfLength.succ_left {P : ObjectProperty C} {n : ℕ}
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : P S.X₁) (h₃ : P.hasFiltrationOfLength n S.X₃) :
    P.hasFiltrationOfLength (n + 1) S.X₂ := by
  rw [Nat.add_comm]; exact hasFiltrationOfLength.of_shortExact hS (.of_prop _ h₁) h₃

/-- Binary biproducts add `P`-filtration lengths. -/
theorem hasFiltrationOfLength.prop_biprod {P : ObjectProperty C} {m n : ℕ} {X Y : C}
    (hX : P.hasFiltrationOfLength m X) (hY : P.hasFiltrationOfLength n Y) :
    P.hasFiltrationOfLength (m + n) (X ⊞ Y) :=
  hasFiltrationOfLength.of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
    hX hY

/-- `P.hasFiltration` is closed under extensions. -/
instance instIsClosedUnderExtensionsHasFiltration (P : ObjectProperty C) :
    P.hasFiltration.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    obtain ⟨m, hm⟩ := hasFiltration_iff.mp h₁; obtain ⟨n, hn⟩ := hasFiltration_iff.mp h₃
    exact hasFiltrationOfLength.le_hasFiltration _ (hasFiltrationOfLength.of_shortExact hS hm hn)

/-- `P.hasFiltration` is closed under binary biproducts. -/
instance instIsClosedUnderBinaryProductsHasFiltration (P : ObjectProperty C) :
    P.hasFiltration.IsClosedUnderBinaryProducts :=
  P.hasFiltration.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦
    P.hasFiltration.prop_biprod hX hY

/-- `P.hasFiltration` is closed under finite biproducts. -/
instance instIsClosedUnderFiniteProductsHasFiltration (P : ObjectProperty C) :
    P.hasFiltration.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Universal property of `P.hasFiltration`: smallest replete extension-closed class containing
`P` and zero objects. -/
theorem hasFiltration_le_of_isClosedUnderExtensions {P R : ObjectProperty C}
    [R.ContainsZero] [R.IsClosedUnderIsomorphisms] [R.IsClosedUnderExtensions] (hPR : P ≤ R) :
    P.hasFiltration ≤ R := fun X hX ↦ by
  obtain ⟨n, hn⟩ := hasFiltration_iff.mp hX; clear hX
  induction hn with
  | zero Y hY => exact R.prop_of_isZero hY
  | succ S _ hS _ h₃ ih => exact R.prop_X₂_of_shortExact hS ih (hPR S.X₃ h₃)

/-- `hasFiltration` is idempotent. -/
theorem hasFiltration_idempotent (P : ObjectProperty C) :
    P.hasFiltration.hasFiltration = P.hasFiltration :=
  le_antisymm (hasFiltration_le_of_isClosedUnderExtensions le_rfl) hasFiltration.le

/-- Transfer of degree-`n` right `Ext`-orthogonality along finite filtrations. -/
theorem hasFiltration_le_extRightOrthogonal [HasExt.{w} C] {P Q : ObjectProperty C} {n : ℕ}
    (hPQ : P ≤ Q.extRightOrthogonal n) : P.hasFiltration ≤ Q.extRightOrthogonal n :=
  hasFiltration_le_of_isClosedUnderExtensions hPQ

/-- Transfer of degree-`n` left `Ext`-orthogonality along finite filtrations. -/
theorem hasFiltration_le_extLeftOrthogonal [HasExt.{w} C] {P Q : ObjectProperty C} {n : ℕ}
    (hPQ : P ≤ Q.extLeftOrthogonal n) : P.hasFiltration ≤ Q.extLeftOrthogonal n :=
  hasFiltration_le_of_isClosedUnderExtensions hPQ

/-- Transfer of positive right `Ext`-orthogonality along finite filtrations. -/
theorem hasFiltration_le_posExtRightOrthogonal [HasExt.{w} C] {P Q : ObjectProperty C}
    (hPQ : P ≤ Q.posExtRightOrthogonal) : P.hasFiltration ≤ Q.posExtRightOrthogonal :=
  hasFiltration_le_of_isClosedUnderExtensions hPQ

/-- Transfer of positive left `Ext`-orthogonality along finite filtrations. -/
theorem hasFiltration_le_posExtLeftOrthogonal [HasExt.{w} C] {P Q : ObjectProperty C}
    (hPQ : P ≤ Q.posExtLeftOrthogonal) : P.hasFiltration ≤ Q.posExtLeftOrthogonal :=
  hasFiltration_le_of_isClosedUnderExtensions hPQ

/-- Double-filtration vanishing for positive `Ext`. -/
theorem ext_eq_zero_of_hasFiltration [HasExt.{w} C] {P Q : ObjectProperty C}
    (hPQ : ∀ ⦃X Y : C⦄, P X → Q Y → ∀ (k : ℕ) (e : Ext.{w} X Y (k + 1)), e = 0)
    {M N : C} (hM : P.hasFiltration M) (hN : Q.hasFiltration N)
    (k : ℕ) (e : Ext.{w} M N (k + 1)) : e = 0 :=
  (hasFiltration_le_posExtLeftOrthogonal (Q := Q.hasFiltration) fun _ hX k' _ hY e' ↦
    hasFiltration_le_posExtRightOrthogonal (fun _ hY' k'' _ hX' e'' ↦ hPQ hX' hY' k'' e'')
      _ hY k' hX e') M hM k hN e

/-- Double-filtration `Hom`-vanishing. -/
theorem subsingleton_hom_of_hasFiltration {P Q : ObjectProperty C}
    (hPQ : ∀ ⦃X Y : C⦄, P X → Q Y → Subsingleton (X ⟶ Y))
    {M N : C} (hM : P.hasFiltration M) (hN : Q.hasFiltration N) : Subsingleton (M ⟶ N) := by
  let _ := HasExt.standard C
  have hQ : Q.hasFiltration ≤ P.extRightOrthogonal 0 :=
    hasFiltration_le_extRightOrthogonal fun _ hY _ hX _ ↦ by
      have := hPQ hX hY; exact Ext.addEquiv₀.injective (Subsingleton.elim _ _)
  have hP : P.hasFiltration ≤ Q.hasFiltration.extLeftOrthogonal 0 :=
    hasFiltration_le_extLeftOrthogonal fun _ hX ↦
      extLeftOrthogonal_iff.mpr fun _ hY e ↦ hQ _ hY hX e
  have h0 : ∀ f : M ⟶ N, f = 0 := fun f ↦ Ext.addEquiv₀.symm.injective
    (by simpa using (extLeftOrthogonal_iff.mp (hP M hM)) hN (Ext.mk₀ f))
  exact ⟨fun f g ↦ (h0 f).trans (h0 g).symm⟩

/-- Transfer of projective dimension bounds along finite filtrations. -/
theorem hasProjectiveDimensionLE_of_hasFiltration {P : ObjectProperty C} {d : ℕ}
    (hP : ∀ ⦃X : C⦄, P X → HasProjectiveDimensionLE X d)
    {M : C} (hM : P.hasFiltration M) : HasProjectiveDimensionLE M d := by
  obtain ⟨n, hn⟩ := hasFiltration_iff.mp hM; clear hM
  induction hn with
  | zero X hX =>
    have := projective_iff_hasProjectiveDimensionLT_one.mp hX.projective
    exact hasProjectiveDimensionLT_of_ge X 1 (d + 1) (Nat.succ_le_succ (Nat.zero_le d))
  | succ S _ hS _ h₃ ih => exact hS.hasProjectiveDimensionLT_X₂ (d + 1) ih (hP h₃)

/-- Transfer of injective dimension bounds along finite filtrations. -/
theorem hasInjectiveDimensionLE_of_hasFiltration {P : ObjectProperty C} {d : ℕ}
    (hP : ∀ ⦃X : C⦄, P X → HasInjectiveDimensionLE X d)
    {N : C} (hN : P.hasFiltration N) : HasInjectiveDimensionLE N d := by
  obtain ⟨n, hn⟩ := hasFiltration_iff.mp hN; clear hN
  induction hn with
  | zero X hX =>
    have := injective_iff_hasInjectiveDimensionLT_one.mp hX.injective
    exact hasInjectiveDimensionLT_of_ge X 1 (d + 1) (Nat.succ_le_succ (Nat.zero_le d))
  | succ S _ hS _ h₃ ih => exact hS.hasInjectiveDimensionLT_X₂ (d + 1) ih (hP h₃)

end FiltrationAbelian

end CategoryTheory.ObjectProperty

/-! ## Section 2: Cline--Parshall--Scott highest-weight categories and tilting objects -/

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty TauCeti ZeroObject

section HighestWeightTheory

/-- Cline--Parshall--Scott highest-weight category structure on an abelian category `C` indexed
by a poset `Λ`, specifying simples $L(\lambda)$, standard objects $\Delta(\lambda)$, costandard
objects $\nabla(\lambda)$, projectives $P(\lambda)$ with $\Delta({>}\lambda)$-filtered kernels,
injectives $I(\lambda)$ with $\nabla({>}\lambda)$-filtered cokernels, and standard
$\mathrm{Hom}$- and $\mathrm{Ext}$-orthogonality axioms. -/
structure HighestWeightCategory (C : Type u) [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (Λ : Type t) [PartialOrder Λ] where
  /-- Simple object $L(\lambda)$. -/
  simpleObj : Λ → C
  /-- Each $L(\lambda)$ is simple. -/
  simple_isSimple : ∀ i : Λ, Simple (simpleObj i)
  /-- Distinct weights give non-isomorphic simples. -/
  simple_not_iso_of_ne : ∀ {i j : Λ}, i ≠ j → IsEmpty (simpleObj i ≅ simpleObj j)
  /-- Standard object $\Delta(\lambda)$. -/
  stdObj : Λ → C
  /-- Costandard object $\nabla(\lambda)$. -/
  costdObj : Λ → C
  /-- Head epimorphism $\Delta(\lambda) \twoheadrightarrow L(\lambda)$. -/
  stdHead (i : Λ) : stdObj i ⟶ simpleObj i
  /-- `stdHead i` is an epimorphism. -/
  epi_stdHead : ∀ i : Λ, Epi (stdHead i)
  /-- Socle monomorphism $L(\lambda) \hookrightarrow \nabla(\lambda)$. -/
  costdSocle (i : Λ) : simpleObj i ⟶ costdObj i
  /-- `costdSocle i` is a monomorphism. -/
  mono_costdSocle : ∀ i : Λ, Mono (costdSocle i)
  /-- Projective object $P(\lambda)$ covering $\Delta(\lambda)$. -/
  projObj : Λ → C
  /-- Each $P(\lambda)$ is projective. -/
  proj_isProjective : ∀ i : Λ, Projective (projObj i)
  /-- Kernel $K(\lambda)$ of $P(\lambda) \twoheadrightarrow \Delta(\lambda)$. -/
  projKernel : Λ → C
  /-- Inclusion $K(\lambda) \hookrightarrow P(\lambda)$. -/
  projKernelIncl (i : Λ) : projKernel i ⟶ projObj i
  /-- Cover $P(\lambda) \twoheadrightarrow \Delta(\lambda)$. -/
  projToStd (i : Λ) : projObj i ⟶ stdObj i
  /-- Composition $K(\lambda) \to P(\lambda) \to \Delta(\lambda)$ vanishes. -/
  projSeq_comp : ∀ i : Λ, projKernelIncl i ≫ projToStd i = 0
  /-- `0 ⟶ K(λ) ⟶ P(λ) ⟶ Δ(λ) ⟶ 0` is short exact. -/
  projSeq_shortExact : ∀ i : Λ,
    (ShortComplex.mk (projKernelIncl i) (projToStd i) (projSeq_comp i)).ShortExact
  /-- $K(\lambda)$ is filtered by $\{\Delta(\mu) \mid \lambda < \mu\}$. -/
  projKernel_filtered : ∀ i : Λ,
    (ObjectProperty.hasFiltration (fun X ↦ ∃ j : Λ, i < j ∧ X = stdObj j)) (projKernel i)
  /-- Injective object $I(\lambda)$ containing $\nabla(\lambda)$. -/
  injObj : Λ → C
  /-- Each $I(\lambda)$ is injective. -/
  inj_isInjective : ∀ i : Λ, Injective (injObj i)
  /-- Cokernel $Q(\lambda)$ of $\nabla(\lambda) \hookrightarrow I(\lambda)$. -/
  injCokernel : Λ → C
  /-- Inclusion $\nabla(\lambda) \hookrightarrow I(\lambda)$. -/
  costdToInj (i : Λ) : costdObj i ⟶ injObj i
  /-- Projection $I(\lambda) \twoheadrightarrow Q(\lambda)$. -/
  injCokernelProj (i : Λ) : injObj i ⟶ injCokernel i
  /-- Composition $\nabla(\lambda) \to I(\lambda) \to Q(\lambda)$ vanishes. -/
  injSeq_comp : ∀ i : Λ, costdToInj i ≫ injCokernelProj i = 0
  /-- `0 ⟶ ∇(λ) ⟶ I(λ) ⟶ Q(λ) ⟶ 0` is short exact. -/
  injSeq_shortExact : ∀ i : Λ,
    (ShortComplex.mk (costdToInj i) (injCokernelProj i) (injSeq_comp i)).ShortExact
  /-- $Q(\lambda)$ is filtered by $\{\nabla(\mu) \mid \lambda < \mu\}$. -/
  injCokernel_filtered : ∀ i : Λ,
    (ObjectProperty.hasFiltration (fun X ↦ ∃ j : Λ, i < j ∧ X = costdObj j)) (injCokernel i)
  /-- $\mathrm{Ext}^{k+1}(\Delta(\lambda), \nabla(\mu)) = 0$ for all $\lambda, \mu, k$. -/
  ext_std_costd : ∀ (i j : Λ) (k : ℕ) (e : Ext.{w} (stdObj i) (costdObj j) (k + 1)), e = 0
  /-- $\mathrm{Hom}(\Delta(\lambda), \nabla(\mu)) = 0$ for $\lambda \neq \mu$. -/
  hom_std_costd_eq_zero : ∀ {i j : Λ}, i ≠ j → ∀ f : stdObj i ⟶ costdObj j, f = 0
  /-- $\mathrm{Hom}(\Delta(\lambda), \Delta(\mu)) = 0$ unless $\lambda \le \mu$. -/
  hom_std_eq_zero_of_not_le : ∀ {i j : Λ}, ¬ (i ≤ j) → ∀ f : stdObj i ⟶ stdObj j, f = 0
  /-- $\mathrm{Hom}(\nabla(\lambda), \nabla(\mu)) = 0$ unless $\mu \le \lambda$. -/
  hom_costd_eq_zero_of_not_le : ∀ {i j : Λ}, ¬ (j ≤ i) → ∀ f : costdObj i ⟶ costdObj j, f = 0

namespace HighestWeightCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {Λ : Type t} [PartialOrder Λ] (H : HighestWeightCategory.{w} C Λ)

/-- Object property of standard objects $\{\Delta(\lambda) \mid \lambda \in \Lambda\}$. -/
@[expose] def stdProp : ObjectProperty C := fun X ↦ ∃ i : Λ, X = H.stdObj i

/-- Definitional equation for `stdProp`. -/
lemma stdProp_def : H.stdProp = fun X ↦ ∃ i : Λ, X = H.stdObj i := rfl

/-- Membership characterization for `stdProp`. -/
@[simp, grind =] lemma stdProp_iff (X : C) : H.stdProp X ↔ ∃ i : Λ, X = H.stdObj i := Iff.rfl

/-- Object property of costandard objects $\{\nabla(\lambda) \mid \lambda \in \Lambda\}$. -/
@[expose] def costdProp : ObjectProperty C := fun X ↦ ∃ i : Λ, X = H.costdObj i

/-- Definitional equation for `costdProp`. -/
lemma costdProp_def : H.costdProp = fun X ↦ ∃ i : Λ, X = H.costdObj i := rfl

/-- Membership characterization for `costdProp`. -/
@[simp, grind =] lemma costdProp_iff (X : C) : H.costdProp X ↔ ∃ i : Λ, X = H.costdObj i := Iff.rfl

/-- The class $\mathcal{F}(\Delta)$ of standard-filtered objects. -/
@[expose] def stdFiltered : ObjectProperty C := H.stdProp.hasFiltration

/-- Definitional equation for `stdFiltered`. -/
lemma stdFiltered_def : H.stdFiltered = H.stdProp.hasFiltration := rfl

/-- Membership characterization for `stdFiltered`. -/
@[simp, grind =] lemma stdFiltered_iff (X : C) :
    H.stdFiltered X ↔ H.stdProp.hasFiltration X := Iff.rfl

/-- The class $\mathcal{F}(\nabla)$ of costandard-filtered objects. -/
@[expose] def costdFiltered : ObjectProperty C := H.costdProp.hasFiltration

/-- Definitional equation for `costdFiltered`. -/
lemma costdFiltered_def : H.costdFiltered = H.costdProp.hasFiltration := rfl

/-- Membership characterization for `costdFiltered`. -/
@[simp, grind =] lemma costdFiltered_iff (X : C) :
    H.costdFiltered X ↔ H.costdProp.hasFiltration X := Iff.rfl

/-- The class $\mathcal{F}(\Delta) \cap \mathcal{F}(\nabla)$ of Ringel tilting objects. -/
@[expose] def tiltingFiltered : ObjectProperty C := H.stdFiltered ⊓ H.costdFiltered

/-- Definitional equation for `tiltingFiltered`. -/
lemma tiltingFiltered_def : H.tiltingFiltered = (H.stdFiltered ⊓ H.costdFiltered) := rfl

/-- Membership characterization for `tiltingFiltered`. -/
@[simp, grind =] lemma tiltingFiltered_iff (X : C) :
    H.tiltingFiltered X ↔ H.stdFiltered X ∧ H.costdFiltered X := Iff.rfl

/-- `H.tiltingFiltered` contains a zero object. -/
instance instContainsZeroTiltingFiltered : H.tiltingFiltered.ContainsZero :=
  ⟨0, isZero_zero C, ⟨.prop_of_isZero (isZero_zero C), .prop_of_isZero (isZero_zero C)⟩⟩

/-- `H.tiltingFiltered` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTiltingFiltered :
    H.tiltingFiltered.IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨H.stdProp.hasFiltration.prop_of_iso e hX.1,
    H.costdProp.hasFiltration.prop_of_iso e hX.2⟩

/-- `H.tiltingFiltered` is closed under extensions. -/
instance instIsClosedUnderExtensionsTiltingFiltered :
    H.tiltingFiltered.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    ⟨H.stdProp.hasFiltration.prop_X₂_of_shortExact hS h₁.1 h₃.1,
      H.costdProp.hasFiltration.prop_X₂_of_shortExact hS h₁.2 h₃.2⟩

/-- `H.tiltingFiltered` is closed under binary biproducts. -/
instance instIsClosedUnderBinaryProductsTiltingFiltered :
    H.tiltingFiltered.IsClosedUnderBinaryProducts :=
  H.tiltingFiltered.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦
    H.tiltingFiltered.prop_biprod hX hY

/-- Every standard object belongs to `H.stdFiltered`. -/
theorem stdFiltered_stdObj (i : Λ) : H.stdFiltered (H.stdObj i) := hasFiltration.le _ ⟨i, rfl⟩

/-- Every costandard object belongs to `H.costdFiltered`. -/
theorem costdFiltered_costdObj (i : Λ) : H.costdFiltered (H.costdObj i) :=
  hasFiltration.le _ ⟨i, rfl⟩

/-- Every standard object is nonzero. -/
theorem not_isZero_stdObj (i : Λ) : ¬ IsZero (H.stdObj i) := fun hZ ↦ by
  have := H.simple_isSimple i; have := H.epi_stdHead i
  exact Simple.not_isZero (H.simpleObj i) (IsZero.of_epi (H.stdHead i) hZ)

/-- Every costandard object is nonzero. -/
theorem not_isZero_costdObj (i : Λ) : ¬ IsZero (H.costdObj i) := fun hZ ↦ by
  have := H.simple_isSimple i; have := H.mono_costdSocle i
  exact Simple.not_isZero (H.simpleObj i) (IsZero.of_mono (H.costdSocle i) hZ)

/-- The canonical composite $\Delta(i) \twoheadrightarrow L(i) \hookrightarrow \nabla(i)$ is
nonzero. -/
theorem stdHead_comp_costdSocle_ne_zero (i : Λ) : H.stdHead i ≫ H.costdSocle i ≠ 0 := fun h0 ↦ by
  have := H.simple_isSimple i; have := H.epi_stdHead i; have := H.mono_costdSocle i
  have h1 : H.costdSocle i = 0 := by rw [← cancel_epi (H.stdHead i), h0, comp_zero]
  exact Simple.not_isZero (H.simpleObj i) ((IsZero.iff_id_eq_zero _).mpr (by
    rw [← cancel_mono (H.costdSocle i), Category.id_comp, zero_comp, h1]))

/-- Distinct weights give non-isomorphic standard objects. -/
theorem stdObj_not_iso_of_ne {i j : Λ} (hij : i ≠ j) : IsEmpty (H.stdObj i ≅ H.stdObj j) :=
  ⟨fun e ↦ by
    by_cases hle : i ≤ j
    · exact H.not_isZero_stdObj j ((IsZero.iff_id_eq_zero _).mpr (by
        rw [← e.inv_hom_id, H.hom_std_eq_zero_of_not_le (fun h ↦ hij (le_antisymm hle h)) e.inv,
          zero_comp]))
    · exact H.not_isZero_stdObj i ((IsZero.iff_id_eq_zero _).mpr
        (by rw [← e.hom_inv_id, H.hom_std_eq_zero_of_not_le hle e.hom, zero_comp]))⟩

/-- Distinct weights give non-isomorphic costandard objects. -/
theorem costdObj_not_iso_of_ne {i j : Λ} (hij : i ≠ j) : IsEmpty (H.costdObj i ≅ H.costdObj j) :=
  ⟨fun e ↦ by
    by_cases hle : j ≤ i
    · exact H.not_isZero_costdObj j ((IsZero.iff_id_eq_zero _).mpr (by
        rw [← e.inv_hom_id, H.hom_costd_eq_zero_of_not_le (fun h ↦ hij (le_antisymm h hle)) e.inv,
          zero_comp]))
    · exact H.not_isZero_costdObj i ((IsZero.iff_id_eq_zero _).mpr
        (by rw [← e.hom_inv_id, H.hom_costd_eq_zero_of_not_le hle e.hom, zero_comp]))⟩

/-- **Standard--costandard $\mathrm{Ext}$-orthogonality** (Cline--Parshall--Scott / Ringel):
$\mathrm{Ext}^{k+1}(M, N) = 0$ for all $M \in \mathcal{F}(\Delta)$, $N \in \mathcal{F}(\nabla)$. -/
theorem ext_eq_zero_of_stdFiltered_of_costdFiltered {M N : C}
    (hM : H.stdFiltered M) (hN : H.costdFiltered N)
    (k : ℕ) (e : Ext.{w} M N (k + 1)) : e = 0 :=
  ext_eq_zero_of_hasFiltration (by
    rintro X Y ⟨i, rfl⟩ ⟨j, rfl⟩ k' e'; exact H.ext_std_costd i j k' e') hM hN k e

/-- $\mathcal{F}(\Delta) \subseteq {}^{\perp_{>0}}\mathcal{F}(\nabla)$. -/
theorem stdFiltered_le_posExtLeftOrthogonal_costdFiltered :
    H.stdFiltered ≤ H.costdFiltered.posExtLeftOrthogonal :=
  fun _ hM k _ hN e ↦ H.ext_eq_zero_of_stdFiltered_of_costdFiltered hM hN k e

/-- $\mathcal{F}(\nabla) \subseteq \mathcal{F}(\Delta)^{\perp_{>0}}$. -/
theorem costdFiltered_le_posExtRightOrthogonal_stdFiltered :
    H.costdFiltered ≤ H.stdFiltered.posExtRightOrthogonal :=
  fun _ hN k _ hM e ↦ H.ext_eq_zero_of_stdFiltered_of_costdFiltered hM hN k e

/-- **Tilting self-orthogonality**: every $T \in \mathcal{F}(\Delta) \cap \mathcal{F}(\nabla)$
is self-orthogonal. -/
theorem isSelfOrthogonal_of_tiltingFiltered {T : C} (hT : H.tiltingFiltered T) :
    IsSelfOrthogonal T :=
  isSelfOrthogonal_iff.mpr fun k e ↦ H.ext_eq_zero_of_stdFiltered_of_costdFiltered hT.1 hT.2 k e

/-- Every $P(\lambda)$ belongs to $\mathcal{F}(\Delta)$. -/
theorem stdFiltered_projObj (i : Λ) : H.stdFiltered (H.projObj i) :=
  H.stdProp.hasFiltration.prop_X₂_of_shortExact (H.projSeq_shortExact i)
    (hasFiltration.monotone (fun _ ⟨j, _, hX⟩ ↦ ⟨j, hX⟩) _ (H.projKernel_filtered i))
    (H.stdFiltered_stdObj i)

/-- Every $I(\lambda)$ belongs to $\mathcal{F}(\nabla)$. -/
theorem costdFiltered_injObj (i : Λ) : H.costdFiltered (H.injObj i) :=
  H.costdProp.hasFiltration.prop_X₂_of_shortExact (H.injSeq_shortExact i)
    (H.costdFiltered_costdObj i)
    (hasFiltration.monotone (fun _ ⟨j, _, hX⟩ ↦ ⟨j, hX⟩) _ (H.injCokernel_filtered i))

/-- $\mathrm{Hom}(P(\lambda), \nabla(\mu)) = 0$ whenever $\neg (\lambda \le \mu)$. -/
theorem hom_projObj_costdObj_eq_zero_of_not_le {i j : Λ} (hij : ¬ (i ≤ j))
    (f : H.projObj i ⟶ H.costdObj j) : f = 0 := by
  let Pge : ObjectProperty C := fun X ↦ ∃ k : Λ, i ≤ k ∧ X = H.stdObj k
  have hP : Pge.hasFiltration (H.projObj i) :=
    Pge.hasFiltration.prop_X₂_of_shortExact (H.projSeq_shortExact i)
      (hasFiltration.monotone (fun _ ⟨k, hik, hX⟩ ↦ ⟨k, le_of_lt hik, hX⟩) _
        (H.projKernel_filtered i)) (hasFiltration.le _ ⟨i, le_rfl, rfl⟩)
  exact (subsingleton_hom_of_hasFiltration (P := Pge) (Q := singleton (H.costdObj j))
    (by rintro _ _ ⟨k, hik, rfl⟩ hY; rw [← (singleton_iff _ _).mp hY]
        have hkj : k ≠ j := fun h ↦ hij (h ▸ hik)
        exact ⟨fun u v ↦ (H.hom_std_costd_eq_zero hkj u).trans
          (H.hom_std_costd_eq_zero hkj v).symm⟩)
    hP (hasFiltration.le (H.costdObj j) ((singleton_iff _ _).mpr rfl))).elim f 0

/-- For maximal $\lambda$, the kernel $K(\lambda)$ of $P(\lambda) \to \Delta(\lambda)$ is zero. -/
theorem isZero_projKernel_of_isMax (i : Λ) (hi : IsMax i) : IsZero (H.projKernel i) :=
  hasFiltration.isZero_of_forall_not (fun _ ⟨_, hij, _⟩ ↦ hij.not_ge (hi hij.le))
    (H.projKernel_filtered i)

/-- **Maximal-weight theorem (standard side)**: $P(\lambda) \to \Delta(\lambda)$ is an iso. -/
theorem isIso_projToStd_of_isMax (i : Λ) (hi : IsMax i) : IsIso (H.projToStd i) := by
  have hS := H.projSeq_shortExact i; have : Epi (H.projToStd i) := hS.epi_g
  have hZ := H.isZero_projKernel_of_isMax i hi
  have : Mono (H.projToStd i) := ⟨fun {Z} u v huv ↦ by
    have hcomp : (u - v) ≫ H.projToStd i = 0 := by rw [Preadditive.sub_comp, huv, sub_self]
    let l : Z ⟶ H.projKernel i := hS.fIsKernel.lift (KernelFork.ofι (u - v) hcomp)
    have hfac : l ≫ H.projKernelIncl i = u - v :=
      hS.fIsKernel.fac (KernelFork.ofι (u - v) hcomp) WalkingParallelPair.zero
    rw [hZ.eq_of_tgt l 0, zero_comp] at hfac; exact sub_eq_zero.mp hfac.symm⟩
  exact isIso_of_mono_of_epi (H.projToStd i)

/-- Isomorphism $P(\lambda) \cong \Delta(\lambda)$ for maximal $\lambda \in \Lambda$. -/
noncomputable def projIsoStdOfIsMax (i : Λ) (hi : IsMax i) : H.projObj i ≅ H.stdObj i :=
  have := H.isIso_projToStd_of_isMax i hi; asIso (H.projToStd i)

/-- Every standard object of maximal weight is projective. -/
theorem projective_stdObj_of_isMax (i : Λ) (hi : IsMax i) : Projective (H.stdObj i) :=
  Projective.of_iso (H.projIsoStdOfIsMax i hi) (H.proj_isProjective i)

/-- For maximal $\lambda$, the cokernel $Q(\lambda)$ of $\nabla(\lambda) \to I(\lambda)$
is zero. -/
theorem isZero_injCokernel_of_isMax (i : Λ) (hi : IsMax i) : IsZero (H.injCokernel i) :=
  hasFiltration.isZero_of_forall_not (fun _ ⟨_, hij, _⟩ ↦ hij.not_ge (hi hij.le))
    (H.injCokernel_filtered i)

/-- **Maximal-weight theorem (costandard side)**: $\nabla(\lambda) \to I(\lambda)$ is an iso. -/
theorem isIso_costdToInj_of_isMax (i : Λ) (hi : IsMax i) : IsIso (H.costdToInj i) :=
  isIso_f_of_shortExact_of_isZero_X₃ (H.injSeq_shortExact i) (H.isZero_injCokernel_of_isMax i hi)

/-- Isomorphism $\nabla(\lambda) \cong I(\lambda)$ for maximal $\lambda \in \Lambda$. -/
noncomputable def costdIsoInjOfIsMax (i : Λ) (hi : IsMax i) : H.costdObj i ≅ H.injObj i :=
  have := H.isIso_costdToInj_of_isMax i hi; asIso (H.costdToInj i)

/-- Every costandard object of maximal weight is injective. -/
theorem injective_costdObj_of_isMax (i : Λ) (hi : IsMax i) : Injective (H.costdObj i) :=
  Injective.of_iso (H.costdIsoInjOfIsMax i hi).symm (H.inj_isInjective i)

section FinitePoset

private lemma isMax_of_card_gt_eq_zero [Fintype Λ] [DecidableLT Λ] {i : Λ}
    (hcard : Fintype.card {k : Λ // i < k} = 0) : IsMax i := fun j hij ↦ by
  by_contra hji
  have : 0 < Fintype.card {k : Λ // i < k} :=
    Fintype.card_pos_iff.mpr ⟨⟨j, lt_of_le_of_ne hij fun h ↦ hji h.ge⟩⟩
  omega

private lemma card_gt_lt_card_gt [Fintype Λ] [DecidableLT Λ] {i j : Λ} (hij : i < j) :
    Fintype.card {k : Λ // j < k} < Fintype.card {k : Λ // i < k} := by
  classical
  have hst : (Finset.univ.filter fun k : Λ ↦ j < k) ⊂ (Finset.univ.filter fun k : Λ ↦ i < k) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                     exact hij.trans hk,
       fun heq ↦ by have hj : j ∈ Finset.univ.filter (fun k : Λ ↦ i < k) := by simp [hij]
                    rw [← heq] at hj; simp at hj⟩
  simpa only [Fintype.card_subtype] using Finset.card_lt_card hst

private lemma card_gt_le_card_pred [Fintype Λ] [DecidableLT Λ] (i : Λ) :
    Fintype.card {j : Λ // i < j} ≤ Fintype.card Λ - 1 := by
  classical
  have hlt : Fintype.card {j : Λ // i < j} < Fintype.card Λ := by
    simpa only [Fintype.card_subtype, Finset.card_univ] using Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hi : i ∈ Finset.univ.filter (fun j : Λ ↦ i < j) := by rw [h]; exact Finset.mem_univ i
        simp at hi⟩)
  omega

/-- **Finite projective dimension of standard objects**: on a finite poset `Λ`,
$\mathrm{pd}(\Delta(\lambda)) \le |\{\mu \in \Lambda \mid \lambda < \mu\}|$. -/
theorem hasProjectiveDimensionLE_stdObj_card_gt [Fintype Λ] [DecidableLT Λ] (i : Λ) :
    HasProjectiveDimensionLE (H.stdObj i) (Fintype.card {j : Λ // i < j}) := by
  suffices ∀ n (i : Λ), Fintype.card {j : Λ // i < j} = n → HasProjectiveDimensionLE (H.stdObj i) n
    from this _ i rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hcard; cases n with
    | zero =>
      have := H.projective_stdObj_of_isMax i (isMax_of_card_gt_eq_zero hcard)
      exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
    | succ m =>
      have hK : HasProjectiveDimensionLE (H.projKernel i) m :=
        hasProjectiveDimensionLE_of_hasFiltration (by
          rintro X ⟨j, hij, rfl⟩
          have hlt : Fintype.card {k : Λ // j < k} < m + 1 := hcard ▸ card_gt_lt_card_gt hij
          have := ih _ hlt j rfl
          exact hasProjectiveDimensionLT_of_ge _ _ (m + 1)
            (Nat.add_le_add_right (Nat.lt_succ_iff.mp hlt) 1)) (H.projKernel_filtered i)
      have := H.proj_isProjective i
      have := (projective_iff_hasProjectiveDimensionLT_one (X := H.projObj i)).mp inferInstance
      exact (H.projSeq_shortExact i).hasProjectiveDimensionLT_X₃ (m + 1) hK
        (hasProjectiveDimensionLT_of_ge _ 1 (m + 2) (by omega))

/-- Every $M \in \mathcal{F}(\Delta)$ has $\mathrm{pd}(M) \le |\Lambda| - 1$. -/
theorem hasProjectiveDimensionLE_of_stdFiltered_pred [Fintype Λ] {M : C}
    (hM : H.stdFiltered M) : HasProjectiveDimensionLE M (Fintype.card Λ - 1) := by
  classical
  refine hasProjectiveDimensionLE_of_hasFiltration (fun _ ⟨i, hX⟩ ↦ ?_) hM
  rw [hX]; have := H.hasProjectiveDimensionLE_stdObj_card_gt i
  exact hasProjectiveDimensionLT_of_ge _ _ (Fintype.card Λ - 1 + 1)
    (Nat.add_le_add_right (card_gt_le_card_pred i) 1)

/-- Every $M \in \mathcal{F}(\Delta)$ has $\mathrm{pd}(M) \le |\Lambda|$. -/
theorem hasProjectiveDimensionLE_of_stdFiltered [Fintype Λ] {M : C}
    (hM : H.stdFiltered M) : HasProjectiveDimensionLE M (Fintype.card Λ) := by
  have := H.hasProjectiveDimensionLE_of_stdFiltered_pred hM
  exact hasProjectiveDimensionLT_of_ge M (Fintype.card Λ - 1 + 1) (Fintype.card Λ + 1) (by omega)

/-- **Finite injective dimension of costandard objects**: on a finite poset `Λ`,
$\mathrm{id}(\nabla(\lambda)) \le |\{\mu \in \Lambda \mid \lambda < \mu\}|$. -/
theorem hasInjectiveDimensionLE_costdObj_card_gt [Fintype Λ] [DecidableLT Λ] (i : Λ) :
    HasInjectiveDimensionLE (H.costdObj i) (Fintype.card {j : Λ // i < j}) := by
  suffices ∀ n (i : Λ), Fintype.card {j : Λ // i < j} = n →
      HasInjectiveDimensionLE (H.costdObj i) n
    from this _ i rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hcard; cases n with
    | zero =>
      have := H.injective_costdObj_of_isMax i (isMax_of_card_gt_eq_zero hcard)
      exact injective_iff_hasInjectiveDimensionLT_one.mp inferInstance
    | succ m =>
      have hQ : HasInjectiveDimensionLE (H.injCokernel i) m :=
        hasInjectiveDimensionLE_of_hasFiltration (by
          rintro X ⟨j, hij, rfl⟩
          have hlt : Fintype.card {k : Λ // j < k} < m + 1 := hcard ▸ card_gt_lt_card_gt hij
          have := ih _ hlt j rfl
          exact hasInjectiveDimensionLT_of_ge _ _ (m + 1)
            (Nat.add_le_add_right (Nat.lt_succ_iff.mp hlt) 1)) (H.injCokernel_filtered i)
      have := H.inj_isInjective i
      have := (injective_iff_hasInjectiveDimensionLT_one (X := H.injObj i)).mp inferInstance
      exact (H.injSeq_shortExact i).hasInjectiveDimensionLT_X₁ (m + 1) hQ
        (hasInjectiveDimensionLT_of_ge _ 1 (m + 2) (by omega))

/-- Every $N \in \mathcal{F}(\nabla)$ has $\mathrm{id}(N) \le |\Lambda| - 1$. -/
theorem hasInjectiveDimensionLE_of_costdFiltered_pred [Fintype Λ] {N : C}
    (hN : H.costdFiltered N) : HasInjectiveDimensionLE N (Fintype.card Λ - 1) := by
  classical
  refine hasInjectiveDimensionLE_of_hasFiltration (fun _ ⟨i, hX⟩ ↦ ?_) hN
  rw [hX]; have := H.hasInjectiveDimensionLE_costdObj_card_gt i
  exact hasInjectiveDimensionLT_of_ge _ _ (Fintype.card Λ - 1 + 1)
    (Nat.add_le_add_right (card_gt_le_card_pred i) 1)

/-- Every $N \in \mathcal{F}(\nabla)$ has $\mathrm{id}(N) \le |\Lambda|$. -/
theorem hasInjectiveDimensionLE_of_costdFiltered [Fintype Λ] {N : C}
    (hN : H.costdFiltered N) : HasInjectiveDimensionLE N (Fintype.card Λ) := by
  have := H.hasInjectiveDimensionLE_of_costdFiltered_pred hN
  exact hasInjectiveDimensionLT_of_ge N (Fintype.card Λ - 1 + 1) (Fintype.card Λ + 1) (by omega)

/-- Every $T \in \mathcal{F}(\Delta) \cap \mathcal{F}(\nabla)$ is partial
`(Fintype.card Λ)`-tilting. -/
theorem isPartialTilting_of_tiltingFiltered [Fintype Λ] {T : C}
    (hT : H.tiltingFiltered T) : IsPartialTilting T (Fintype.card Λ) :=
  ⟨H.hasProjectiveDimensionLE_of_stdFiltered hT.1, H.isSelfOrthogonal_of_tiltingFiltered hT⟩

/-- Every $T \in \mathcal{F}(\Delta) \cap \mathcal{F}(\nabla)$ is partial
`(Fintype.card Λ)`-cotilting. -/
theorem isPartialCotilting_of_tiltingFiltered [Fintype Λ] {T : C}
    (hT : H.tiltingFiltered T) : IsPartialCotilting T (Fintype.card Λ) :=
  ⟨H.hasInjectiveDimensionLE_of_costdFiltered hT.2, H.isSelfOrthogonal_of_tiltingFiltered hT⟩

/-- **Characteristic tilting theorem (direct bridge to `IsTiltingObject`)**. -/
theorem isTiltingObject_of_tiltingFiltered [Fintype Λ] {T : C} {d : ℕ}
    (hT : H.tiltingFiltered T) (hd : Fintype.card Λ - 1 ≤ d)
    (hproj : isProjective C ≤ (additiveClosure T).hasFiniteCoresolutionOfLength d) :
    IsTiltingObject T d :=
  ⟨IsPartialTilting.mono
    ⟨H.hasProjectiveDimensionLE_of_stdFiltered_pred hT.1, H.isSelfOrthogonal_of_tiltingFiltered hT⟩
    hd, hproj⟩

omit [HasExt.{w} C] in
private lemma prop_fin_biproduct {P : ObjectProperty C}
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts] :
    ∀ {n : ℕ} (f : Fin n → C), (∀ i, P (f i)) → P (⨁ f)
  | 0, f, _ => P.prop_of_isZero
      ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i⟩⟩,
        fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun i ↦ Fin.elim0 i⟩⟩⟩
  | n + 1, f, hf => by
    let tail : Fin n → C := fun i ↦ f i.succ
    let e : (f 0 ⊞ ⨁ tail) ≅ ⨁ f :=
      { hom := biprod.desc (biproduct.ι f 0) (biproduct.desc fun i ↦ biproduct.ι f i.succ)
        inv := biproduct.desc (Fin.cases biprod.inl fun i ↦ biproduct.ι tail i ≫ biprod.inr)
        hom_inv_id := by
          apply biprod.hom_ext'; · simp
          · apply biproduct.hom_ext'; intro i; simp [tail]
        inv_hom_id := by
          apply biproduct.hom_ext'; intro i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [tail] }
    exact P.prop_of_iso e
      (P.prop_biprod_of_isClosedUnderBinaryProducts (hf 0) (prop_fin_biproduct tail fun i ↦ hf _))

/-- **Characteristic tilting theorem via projective generators**. -/
theorem isTiltingObject_of_tiltingFiltered_of_proj_coresolution [Fintype Λ] {T : C} {d : ℕ}
    (hT : H.tiltingFiltered T) (hd : Fintype.card Λ - 1 ≤ d)
    (hcores : ∀ i : Λ, (additiveClosure T).hasFiniteCoresolutionOfLength d (H.projObj i))
    (hgen : ∀ P : C, Projective P →
      ∃ (n : ℕ) (f : Fin n → Λ), Nonempty (P ≅ ⨁ fun k ↦ H.projObj (f k))) :
    IsTiltingObject T d := H.isTiltingObject_of_tiltingFiltered hT hd fun P hP ↦ by
  obtain ⟨n, f, ⟨e⟩⟩ := hgen P hP
  exact ((additiveClosure T).hasFiniteCoresolutionOfLength d).prop_of_iso e.symm
    (prop_fin_biproduct (fun k ↦ H.projObj (f k)) (fun k ↦ hcores (f k)))

/-- **Dual characteristic cotilting theorem via injective cogenerators**. -/
theorem isCotiltingObject_of_tiltingFiltered_of_inj_resolution [Fintype Λ] {T : C} {d : ℕ}
    (hT : H.tiltingFiltered T) (hd : Fintype.card Λ - 1 ≤ d)
    (hres : ∀ i : Λ, (additiveClosure T).hasFiniteResolutionOfLength d (H.injObj i))
    (hgen : ∀ I : C, Injective I →
      ∃ (n : ℕ) (f : Fin n → Λ), Nonempty (I ≅ ⨁ fun k ↦ H.injObj (f k))) :
    IsCotiltingObject T d :=
  ⟨IsPartialCotilting.mono
    ⟨H.hasInjectiveDimensionLE_of_costdFiltered_pred hT.2, H.isSelfOrthogonal_of_tiltingFiltered hT⟩
    hd, fun I hI ↦ by
      obtain ⟨n, f, ⟨e⟩⟩ := hgen I hI
      exact ((additiveClosure T).hasFiniteResolutionOfLength d).prop_of_iso e.symm
        (prop_fin_biproduct (fun k ↦ H.injObj (f k)) (fun k ↦ hres (f k)))⟩

end FinitePoset

end HighestWeightCategory

end HighestWeightTheory

/-! ## Section 3: Non-semisimple `A₂` highest-weight and characteristic tilting witness -/

section KroneckerA2Witness

open Quiver.Kronecker

/-- Pointwise finite-dimensional representations of the oriented $A_2$ quiver
`Quiver.Kronecker Unit` over a field `k`. -/
abbrev FinDimKroneckerA2 (k : Type u) [Field k] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (TauCeti.IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))

variable (k : Type u) [Field k]

/-- The source simple $S_1 = (k \to 0)$ in `FinDimKroneckerA2 k`. -/
@[expose] noncomputable def finDimA2SimpleSrc : FinDimKroneckerA2 k :=
  ⟨simpleRep k (Quiver.Kronecker Unit) src,
    isFinDim_iff.mpr fun v ↦ finiteDimensional_simpleRep_obj src v⟩

/-- The target simple $S_2 = (0 \to k)$ in `FinDimKroneckerA2 k`. -/
@[expose] noncomputable def finDimA2SimpleTgt : FinDimKroneckerA2 k :=
  ⟨simpleRep k (Quiver.Kronecker Unit) tgt,
    isFinDim_iff.mpr fun v ↦ finiteDimensional_simpleRep_obj tgt v⟩

/-- The indecomposable projective-injective $P_1 = (k \xrightarrow{\mathrm{id}} k)$. -/
@[expose] noncomputable def finDimA2IndecProjSrc : FinDimKroneckerA2 k :=
  ⟨indecProjRep k (Quiver.Kronecker Unit) src,
    isFinDim_iff.mpr fun v ↦ by cases v <;> exact finiteDimensional_indecProjRep_obj _ _⟩

/-- The characteristic tilting object $T = P_1 \oplus S_1$ in `FinDimKroneckerA2 k`. -/
@[expose] noncomputable def finDimA2CharTilting : FinDimKroneckerA2 k :=
  finDimA2IndecProjSrc k ⊞ finDimA2SimpleSrc k

/-- Definitional equation for `finDimA2CharTilting`. -/
lemma finDimA2CharTilting_def :
    finDimA2CharTilting k = (finDimA2IndecProjSrc k ⊞ finDimA2SimpleSrc k) := rfl

private lemma simple_of_simple_ι {X : FinDimKroneckerA2 k}
    (hX : Simple ((ObjectProperty.ι _).obj X)) : Simple X := by
  let ι := ObjectProperty.ι (TauCeti.IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))
  refine Simple.mk fun {Y} f _ ↦ ⟨fun hf h0 ↦ ?_, fun hne ↦ ?_⟩
  · have : IsIso (ι.map f) := inferInstance
    exact (Simple.mono_isIso_iff_nonzero (ι.map f)).mp inferInstance (by rw [h0, Functor.map_zero])
  · have hne' : ι.map f ≠ 0 := fun h ↦ hne (ι.map_injective (by simpa using h))
    have : Mono (ι.map f) := inferInstance
    have : IsIso (ι.map f) := (Simple.mono_isIso_iff_nonzero (ι.map f)).mpr hne'
    exact isIso_of_reflects_iso f ι

private lemma projective_of_projective_ι {X : FinDimKroneckerA2 k}
    (hX : Projective ((ObjectProperty.ι _).obj X)) : Projective X := by
  let ι := ObjectProperty.ι (TauCeti.IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))
  exact Projective.mk fun {A B} f e _ ↦ by
    have : Epi (ι.map e) := inferInstance
    exact ⟨ι.preimage (Projective.factorThru (ι.map f) (ι.map e)), ι.map_injective (by simp)⟩

private lemma injective_of_injective_ι {X : FinDimKroneckerA2 k}
    (hX : Injective ((ObjectProperty.ι _).obj X)) : Injective X := by
  let ι := ObjectProperty.ι (TauCeti.IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))
  exact Injective.mk fun {A B} f i _ ↦ by
    have : Mono (ι.map i) := inferInstance
    exact ⟨ι.preimage (Injective.factorThru (ι.map f) (ι.map i)), ι.map_injective (by simp)⟩

/-- The Auslander--Reiten short exact sequence `0 ⟶ S₂ ⟶ P₁ ⟶ S₁ ⟶ 0` in
`FinDimKroneckerA2 k`. -/
@[expose] noncomputable def finDimA2ARSequence : ShortComplex (FinDimKroneckerA2 k) :=
  ShortComplex.mk
    (ObjectProperty.homMk (X := finDimA2SimpleTgt k) (Y := finDimA2IndecProjSrc k)
      (kroneckerARSequence k Unit).f)
    (ObjectProperty.homMk (X := finDimA2IndecProjSrc k) (Y := finDimA2SimpleSrc k)
      (kroneckerARSequence k Unit).g)
    (ObjectProperty.hom_ext _ (kroneckerARSequence k Unit).zero)

/-- `finDimA2ARSequence k` is short exact in `FinDimKroneckerA2 k`. -/
theorem shortExact_finDimA2ARSequence : (finDimA2ARSequence k).ShortExact := by
  let ι := ObjectProperty.ι (TauCeti.IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))
  have hAR := shortExact_kroneckerARSequence k Unit
  have : Mono (finDimA2ARSequence k).f :=
    ι.mono_of_mono_map (show Mono (kroneckerARSequence k Unit).f from hAR.mono_f)
  have : Epi (finDimA2ARSequence k).g :=
    ι.epi_of_epi_map (show Epi (kroneckerARSequence k Unit).g from hAR.epi_g)
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι' _ _ fun {W} u hu ↦ by
      have hu' : u.hom ≫ (kroneckerARSequence k Unit).g = 0 := congrArg (fun φ ↦ φ.hom) hu
      exact ⟨ObjectProperty.homMk (X := W) (Y := finDimA2SimpleTgt k)
          (hAR.fIsKernel.lift (KernelFork.ofι u.hom hu')),
        ObjectProperty.hom_ext _ (hAR.fIsKernel.fac (KernelFork.ofι u.hom hu')
          WalkingParallelPair.zero)⟩)) inferInstance inferInstance

private lemma hom_simpleSrc_indecProjSrc_eq_zero
    (f : finDimA2SimpleSrc k ⟶ finDimA2IndecProjSrc k) : f = 0 := by
  apply ObjectProperty.hom_ext
  refine kroneckerRep_hom_ext ?_ ((isZero_simpleRep_obj src_ne_tgt.symm).eq_of_src _ _)
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hnat : (indecProjRep k (Quiver.Kronecker Unit) src).map (arrowPath ()) (f.hom.app src x) =
      f.hom.app tgt ((simpleRep k (Quiver.Kronecker Unit) src).map (arrowPath ()) x) :=
    (congrArg (fun ψ ↦ ψ x) (f.hom.naturality (arrowPath ()))).symm
  have hz : (simpleRep k (Quiver.Kronecker Unit) src).map (arrowPath ()) x = 0 :=
    (ModuleCat.subsingleton_of_isZero (isZero_simpleRep_obj src_ne_tgt.symm)).elim _ _
  exact indecProjRep_map_arrowPath_injective ()
    ((hnat.trans ((congrArg (f.hom.app tgt) hz).trans (map_zero _))).trans (map_zero _).symm)

private lemma hom_simpleTgt_simpleSrc_eq_zero
    (f : finDimA2SimpleTgt k ⟶ finDimA2SimpleSrc k) : f = 0 :=
  ObjectProperty.hom_ext _ (kroneckerRep_hom_ext
    ((isZero_simpleRep_obj src_ne_tgt).eq_of_src _ _)
    ((isZero_simpleRep_obj src_ne_tgt.symm).eq_of_tgt _ _))

private lemma injective_finDimA2SimpleSrc : Injective (finDimA2SimpleSrc k) := by
  obtain ⟨e⟩ := nonempty_iso_indecInjRep_src_simpleRep_kronecker k Unit
  exact injective_of_injective_ι k (Injective.of_iso e inferInstance)

private lemma injective_finDimA2IndecProjSrc : Injective (finDimA2IndecProjSrc k) := by
  obtain ⟨e⟩ := nonempty_iso_indecInjRep_tgt_indecProjRep_kronecker k Unit
  exact injective_of_injective_ι k (Injective.of_iso e inferInstance)

private lemma projective_finDimA2SimpleTgt : Projective (finDimA2SimpleTgt k) := by
  rcases nonempty_iso_simpleRep_src_or_simpleRep_tgt_or_indecProjRep_of_indecomposable_kronecker
    (indecProjRep k (Quiver.Kronecker Unit) tgt)
    (indecomposable_indecProjRep_of_isAcyclic Quiver.Kronecker.isAcyclic tgt) with h | h | h
  · obtain ⟨e⟩ := h; have hd := congrFun (dimVector_eq_of_iso e) tgt
    rw [dimVector_indecProjRep, dimVector_simpleRep] at hd; simp at hd
  · obtain ⟨e⟩ := h
    exact projective_of_projective_ι k (Projective.of_iso e (projective_indecProjRep tgt))
  · obtain ⟨e⟩ := h; exact False.elim
      (not_nonempty_indecProjRep_iso_of_isAcyclic Quiver.Kronecker.isAcyclic src_ne_tgt.symm ⟨e⟩)

private lemma projective_finDimA2IndecProjSrc : Projective (finDimA2IndecProjSrc k) :=
  projective_of_projective_ι k (projective_indecProjRep src)

/-- Explicit Cline--Parshall--Scott highest-weight structure on `FinDimKroneckerA2 k` indexed by
`Fin 2` ($0 < 1$), with $L(0) = \Delta(0) = \nabla(0) = I(0) = S_1$,
$L(1) = \Delta(1) = P(1) = S_2$, and $P(0) = \nabla(1) = I(1) = P_1$. -/
noncomputable def kroneckerA2HighestWeightCategory [HasExt.{w} (FinDimKroneckerA2 k)] :
    HighestWeightCategory.{w} (FinDimKroneckerA2 k) (Fin 2) where
  simpleObj := fun i ↦ match i with | 0 => finDimA2SimpleSrc k | 1 => finDimA2SimpleTgt k
  simple_isSimple := fun i ↦ match i with
    | 0 => simple_of_simple_ι k (simpleRep_simple src)
    | 1 => simple_of_simple_ι k (simpleRep_simple tgt)
  simple_not_iso_of_ne := fun {i j} hij ↦ match i, j with
    | 0, 0 => False.elim (hij rfl) | 1, 1 => False.elim (hij rfl)
    | 0, 1 => ⟨fun e ↦ not_nonempty_simpleRep_iso (k := k) (Q := Quiver.Kronecker Unit) src_ne_tgt
        ⟨(ObjectProperty.ι _).mapIso e⟩⟩
    | 1, 0 => ⟨fun e ↦ not_nonempty_simpleRep_iso (k := k) (Q := Quiver.Kronecker Unit)
        src_ne_tgt.symm ⟨(ObjectProperty.ι _).mapIso e⟩⟩
  stdObj := fun i ↦ match i with | 0 => finDimA2SimpleSrc k | 1 => finDimA2SimpleTgt k
  costdObj := fun i ↦ match i with | 0 => finDimA2SimpleSrc k | 1 => finDimA2IndecProjSrc k
  stdHead := fun _ ↦ 𝟙 _
  epi_stdHead := fun _ ↦ inferInstance
  costdSocle := fun i ↦ match i with | 0 => 𝟙 _ | 1 => (finDimA2ARSequence k).f
  mono_costdSocle := fun i ↦ match i with
    | 0 => inferInstance | 1 => (shortExact_finDimA2ARSequence k).mono_f
  projObj := fun i ↦ match i with | 0 => finDimA2IndecProjSrc k | 1 => finDimA2SimpleTgt k
  proj_isProjective := fun i ↦ match i with
    | 0 => projective_finDimA2IndecProjSrc k | 1 => projective_finDimA2SimpleTgt k
  projKernel := fun i ↦ match i with | 0 => finDimA2SimpleTgt k | 1 => 0
  projKernelIncl := fun i ↦ match i with | 0 => (finDimA2ARSequence k).f | 1 => 0
  projToStd := fun i ↦ match i with | 0 => (finDimA2ARSequence k).g | 1 => 𝟙 _
  projSeq_comp := fun i ↦ match i with | 0 => (finDimA2ARSequence k).zero | 1 => zero_comp
  projSeq_shortExact := fun i ↦ match i with
    | 0 => shortExact_finDimA2ARSequence k
    | 1 => (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero _) inferInstance).shortExact
  projKernel_filtered := fun i ↦ match i with
    | 0 => hasFiltration.le _ ⟨1, by decide,
      rfl⟩ | 1 => hasFiltration.prop_of_isZero (isZero_zero _)
  injObj := fun i ↦ match i with | 0 => finDimA2SimpleSrc k | 1 => finDimA2IndecProjSrc k
  inj_isInjective := fun i ↦ match i with
    | 0 => injective_finDimA2SimpleSrc k | 1 => injective_finDimA2IndecProjSrc k
  injCokernel := fun _ ↦ 0
  costdToInj := fun _ ↦ 𝟙 _
  injCokernelProj := fun _ ↦ 0
  injSeq_comp := fun _ ↦ comp_zero
  injSeq_shortExact := fun _ ↦
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ inferInstance (isZero_zero _)).shortExact
  injCokernel_filtered := fun _ ↦ hasFiltration.prop_of_isZero (isZero_zero _)
  ext_std_costd := fun _ j _ e ↦ match j with
    | 0 => by have := injective_finDimA2SimpleSrc k; exact Ext.eq_zero_of_injective e
    | 1 => by have := injective_finDimA2IndecProjSrc k; exact Ext.eq_zero_of_injective e
  hom_std_costd_eq_zero := fun {i j} hij f ↦ match i, j with
    | 0, 0 => False.elim (hij rfl) | 0, 1 => hom_simpleSrc_indecProjSrc_eq_zero k f
    | 1, 0 => hom_simpleTgt_simpleSrc_eq_zero k f | 1, 1 => False.elim (hij rfl)
  hom_std_eq_zero_of_not_le := fun {i j} hij f ↦ match i, j with
    | 0, 0 => False.elim (hij le_rfl) | 0, 1 => False.elim (hij (by decide))
    | 1, 0 => hom_simpleTgt_simpleSrc_eq_zero k f | 1, 1 => False.elim (hij le_rfl)
  hom_costd_eq_zero_of_not_le := fun {i j} hij f ↦ match i, j with
    | 0, 0 => False.elim (hij le_rfl) | 0, 1 => hom_simpleSrc_indecProjSrc_eq_zero k f
    | 1, 0 => False.elim (hij (by decide)) | 1, 1 => False.elim (hij le_rfl)

/-- Weight-`0` simple of `kroneckerA2HighestWeightCategory k` is `finDimA2SimpleSrc k`. -/
@[simp] theorem kroneckerA2HighestWeightCategory_simpleObj_zero
    [HasExt.{w} (FinDimKroneckerA2 k)] :
    (kroneckerA2HighestWeightCategory.{w} k).simpleObj 0 = finDimA2SimpleSrc k := by
  dsimp [kroneckerA2HighestWeightCategory]

/-- Weight-`1` simple of `kroneckerA2HighestWeightCategory k` is `finDimA2SimpleTgt k`. -/
@[simp] theorem kroneckerA2HighestWeightCategory_simpleObj_one
    [HasExt.{w} (FinDimKroneckerA2 k)] :
    (kroneckerA2HighestWeightCategory.{w} k).simpleObj 1 = finDimA2SimpleTgt k := by
  dsimp [kroneckerA2HighestWeightCategory]

/-- Weight-`0` projective of `kroneckerA2HighestWeightCategory k` is `finDimA2IndecProjSrc k`. -/
@[simp] theorem kroneckerA2HighestWeightCategory_projObj_zero
    [HasExt.{w} (FinDimKroneckerA2 k)] :
    (kroneckerA2HighestWeightCategory.{w} k).projObj 0 = finDimA2IndecProjSrc k := by
  dsimp [kroneckerA2HighestWeightCategory]

/-- Weight-`1` projective of `kroneckerA2HighestWeightCategory k` is `finDimA2SimpleTgt k`. -/
@[simp] theorem kroneckerA2HighestWeightCategory_projObj_one
    [HasExt.{w} (FinDimKroneckerA2 k)] :
    (kroneckerA2HighestWeightCategory.{w} k).projObj 1 = finDimA2SimpleTgt k := by
  dsimp [kroneckerA2HighestWeightCategory]

/-- `FinDimKroneckerA2 k` carries a highest-weight structure indexed by `Fin 2`. -/
theorem nonempty_highestWeightCategory_finDimKroneckerA2 [HasExt.{w} (FinDimKroneckerA2 k)] :
    Nonempty (HighestWeightCategory.{w} (FinDimKroneckerA2 k) (Fin 2)) :=
  ⟨kroneckerA2HighestWeightCategory k⟩

private lemma isSplitEpi_g_of_extClass_eq_zero {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact)
    (h0 : hS.extClass = (0 : Ext.{w} S.X₃ S.X₁ 1)) : IsSplitEpi S.g := by
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS S.X₁ (Ext.mk₀ (𝟙 S.X₁))
    (n₁ := 1) rfl (by simp [h0])
  exact hS.isSplitMono_f_iff_isSplitEpi_g.mp (IsSplitMono.mk' ⟨Ext.addEquiv₀ x,
    Ext.homEquiv₀.symm.injective (by
      rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx; exact hx)⟩)

private lemma not_isSplitEpi_finDimA2ARSequence_g :
    ¬ IsSplitEpi (finDimA2ARSequence k).g := fun _ ↦
  (isRightAlmostSplit_kroneckerARSequence_g k Unit).not_isSplitEpi
    (IsSplitEpi.mk' ⟨(section_ (finDimA2ARSequence k).g).hom,
      congrArg (fun φ ↦ φ.hom) (IsSplitEpi.id (finDimA2ARSequence k).g)⟩)

/-- `FinDimKroneckerA2 k` is genuinely non-semisimple: $\mathrm{Ext}^1(S_1, S_2) \neq 0$. -/
theorem exists_ext_ne_zero_finDimKroneckerA2 [HasExt.{w} (FinDimKroneckerA2 k)] :
    ∃ e : Ext.{w} (finDimA2SimpleSrc k) (finDimA2SimpleTgt k) 1, e ≠ 0 :=
  ⟨(shortExact_finDimA2ARSequence k).extClass, fun h0 ↦
    not_isSplitEpi_finDimA2ARSequence_g k
      (isSplitEpi_g_of_extClass_eq_zero (shortExact_finDimA2ARSequence k) h0)⟩

/-- `finDimA2SimpleSrc k` is not projective in `FinDimKroneckerA2 k`. -/
theorem not_projective_finDimA2SimpleSrc : ¬ Projective (finDimA2SimpleSrc k) := fun hP ↦ by
  have : Projective (finDimA2ARSequence k).X₃ := hP
  exact not_isSplitEpi_finDimA2ARSequence_g k
    (shortExact_finDimA2ARSequence k).splittingOfProjective.isSplitEpi_g

/-- `finDimA2CharTilting k` ($P_1 \oplus S_1$) is not projective in `FinDimKroneckerA2 k`. -/
theorem not_projective_finDimA2CharTilting : ¬ Projective (finDimA2CharTilting k) := fun hP ↦ by
  rw [finDimA2CharTilting_def] at hP
  exact not_projective_finDimA2SimpleSrc k (Retract.projective
    (BinaryBiproduct.bicone (finDimA2IndecProjSrc k) (finDimA2SimpleSrc k)).retract_right)

/-- `finDimA2CharTilting k` belongs to $\mathcal{F}(\Delta) \cap \mathcal{F}(\nabla)$. -/
theorem tiltingFiltered_finDimA2CharTilting [HasExt.{w} (FinDimKroneckerA2 k)] :
    (kroneckerA2HighestWeightCategory k).tiltingFiltered (finDimA2CharTilting k) := by
  let H := kroneckerA2HighestWeightCategory.{w} k
  have hP₁ : H.tiltingFiltered (finDimA2IndecProjSrc k) := by
    have h1 := H.stdFiltered_projObj 0; have h2 := H.costdFiltered_costdObj 1
    dsimp [H, kroneckerA2HighestWeightCategory] at h1 h2; exact ⟨h1, h2⟩
  have hS₁ : H.tiltingFiltered (finDimA2SimpleSrc k) := by
    have h1 := H.stdFiltered_stdObj 0; have h2 := H.costdFiltered_costdObj 0
    dsimp [H, kroneckerA2HighestWeightCategory] at h1 h2; exact ⟨h1, h2⟩
  exact H.tiltingFiltered.prop_biprod_of_isClosedUnderBinaryProducts hP₁ hS₁

private lemma exists_fin_biproduct_proj_finDimKroneckerA2 [HasExt.{w} (FinDimKroneckerA2 k)]
    (P : FinDimKroneckerA2 k) [Projective P] :
    ∃ (n : ℕ) (f : Fin n → Fin 2),
      Nonempty (P ≅ ⨁ fun j ↦ (kroneckerA2HighestWeightCategory.{w} k).projObj (f j)) := by
  let ι := ObjectProperty.ι (TauCeti.IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))
  obtain ⟨n, M, hInd, hFin, ⟨eM⟩⟩ :=
    QuiverRep.exists_indecomposable_iso_biproduct P.obj P.property
  let M' : Fin n → FinDimKroneckerA2 k := fun j ↦ ⟨M j, hFin j⟩
  have eP : P ≅ ⨁ M' := by
    have := preservesBiproduct_of_preservesProduct ι (f := M')
    exact ObjectProperty.isoMk _ (eM ≪≫ (ι.mapBiproduct M').symm)
  have hM'proj : ∀ j : Fin n, Projective (M' j) := fun j ↦
    Retract.projective ⟨biproduct.ι M' j ≫ eP.inv, eP.hom ≫ biproduct.π M' j, by simp⟩
  have hStep : ∀ j : Fin n, ∃ a : Fin 2,
      Nonempty (M' j ≅ (kroneckerA2HighestWeightCategory.{w} k).projObj a) := fun j ↦ by
    rcases nonempty_iso_simpleRep_src_or_simpleRep_tgt_or_indecProjRep_of_indecomposable_kronecker
      (M j) (hInd j) with h | h | h
    · obtain ⟨e⟩ := h; have := hM'proj j
      exact False.elim (not_projective_finDimA2SimpleSrc k (Projective.of_iso
        (ObjectProperty.isoMk _ (X := M' j) (Y := finDimA2SimpleSrc k) e) inferInstance))
    · obtain ⟨e⟩ := h
      exact ⟨1, ⟨(ObjectProperty.isoMk _ (X := M' j) (Y := finDimA2SimpleTgt k) e) ≪≫
        eqToIso (kroneckerA2HighestWeightCategory_projObj_one k).symm⟩⟩
    · obtain ⟨e⟩ := h
      exact ⟨0, ⟨(ObjectProperty.isoMk _ (X := M' j) (Y := finDimA2IndecProjSrc k) e) ≪≫
        eqToIso (kroneckerA2HighestWeightCategory_projObj_zero k).symm⟩⟩
  choose f hf using hStep
  exact ⟨n, f, ⟨eP ≪≫ biproduct.mapIso fun j ↦ (hf j).some⟩⟩

/-- **Characteristic $1$-tilting theorem on $A_2$**: `finDimA2CharTilting k` ($P_1 \oplus S_1$) is
a genuine $1$-tilting object in `FinDimKroneckerA2 k`. -/
theorem isTiltingObject_finDimA2CharTilting : IsTiltingObject (finDimA2CharTilting k) 1 := by
  let _ := HasExt.standard (FinDimKroneckerA2 k)
  let H := kroneckerA2HighestWeightCategory k
  have hP₁ : additiveClosure (finDimA2CharTilting k) (finDimA2IndecProjSrc k) :=
    (additiveClosure _).prop_of_retract
      (BinaryBiproduct.bicone (finDimA2IndecProjSrc k) (finDimA2SimpleSrc k)).retract_left
      (additiveClosure_self _)
  have hS₁ : additiveClosure (finDimA2CharTilting k) (finDimA2SimpleSrc k) :=
    (additiveClosure _).prop_of_retract
      (BinaryBiproduct.bicone (finDimA2IndecProjSrc k) (finDimA2SimpleSrc k)).retract_right
      (additiveClosure_self _)
  refine H.isTiltingObject_of_tiltingFiltered_of_proj_coresolution
    (tiltingFiltered_finDimA2CharTilting k) (by decide) (fun i ↦ ?_) (fun P _ ↦ ?_)
  · match i with
    | 0 =>
      rw [kroneckerA2HighestWeightCategory_projObj_zero]
      exact hasFiniteCoresolutionOfLength.le_succ (additiveClosure _) 0 _ (.zero _ hP₁)
    | 1 =>
      rw [kroneckerA2HighestWeightCategory_projObj_one]
      exact .succ (finDimA2ARSequence k) 0 (shortExact_finDimA2ARSequence k) hP₁ (.zero _ hS₁)
  · exact exists_fin_biproduct_proj_finDimKroneckerA2 k P

/-- `finDimA2CharTilting k` ($P_1 \oplus S_1$) is partial `0`-cotilting in `FinDimKroneckerA2 k`. -/
theorem isPartialCotilting_finDimA2CharTilting : IsPartialCotilting (finDimA2CharTilting k) 0 := by
  rw [finDimA2CharTilting_def]
  have := injective_finDimA2IndecProjSrc k; have := injective_finDimA2SimpleSrc k
  have hid : HasInjectiveDimensionLE (finDimA2IndecProjSrc k ⊞ finDimA2SimpleSrc k) 0 :=
    inferInstance
  exact isPartialCotilting_zero_iff.mpr ((injective_iff_hasInjectiveDimensionLE_zero _).mpr hid)

/-- Bundled non-semisimple existential witness of a highest-weight category with non-vanishing
$\mathrm{Ext}^1$ between simples and a non-projective characteristic $1$-tilting object. -/
theorem exists_nonsemisimple_highestWeight_characteristicTilting :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : HasExt.{1} C)
      (H : HighestWeightCategory.{1} C (Fin 2)) (T : C),
      (∃ e : Ext.{1} (H.simpleObj 0) (H.simpleObj 1) 1, e ≠ 0) ∧
      H.tiltingFiltered T ∧ IsTiltingObject T 1 ∧ ¬ Projective T := by
  let _ := HasExt.standard (FinDimKroneckerA2 ℚ)
  refine ⟨FinDimKroneckerA2 ℚ, inferInstance, inferInstance, inferInstance,
    kroneckerA2HighestWeightCategory ℚ, finDimA2CharTilting ℚ, ?_,
    tiltingFiltered_finDimA2CharTilting ℚ, isTiltingObject_finDimA2CharTilting ℚ,
    not_projective_finDimA2CharTilting ℚ⟩
  rw [kroneckerA2HighestWeightCategory_simpleObj_zero,
    kroneckerA2HighestWeightCategory_simpleObj_one]
  exact exists_ext_ne_zero_finDimKroneckerA2 ℚ

end KroneckerA2Witness

end CategoryTheory.Abelian
