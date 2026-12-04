module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.Positivity.FrobeniusTwist
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Sum

import PaperLib.AlgebraicGeometry.Modules.Nakayama.Vanishing
import PaperLib.AlgebraicGeometry.Picard.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Cohomological $p$-Ampleness, Hartshorne $p$-Ampleness, and $(\varphi, D)$-Ampleness

Building on the iterated Frobenius twist $\mathcal{E}^{(p^r)} := (F_X^r)^* \mathcal{E}$ from
`PaperLib.AlgebraicGeometry.Positivity.FrobeniusTwist`, this module formalizes three
positive-characteristic positivity notions for finite locally free sheaves:

1. **Cohomological $p$-ampleness** (`FiniteLocallyFreeSheaf.IsCohomologicallyPAmple`): for every
   test bundle $\mathcal{F}$ and $i > 0$, $H^i(X, \mathcal{E}^{(p^r)} \otimes \mathcal{F}) = 0$
   for all sufficiently large $r$.
2. **Global-generation $p$-ampleness** (`FiniteLocallyFreeSheaf.IsPAmple`): for every test bundle
   $\mathcal{F}$, $\mathcal{E}^{(p^r)} \otimes \mathcal{F}$ is globally generated over $X$ for
   all sufficiently large $r$ (implying nefness, closure under direct sums, quotients, tensor
   products, tensor powers, and symmetric powers, and including every ample invertible sheaf).
3. **$(\varphi, D)$-ampleness** (`FiniteLocallyFreeSheaf.IsFrobeniusDivisorAmple`): relative to an
   effective Cartier divisor $D$ cut out by $\mathcal{I}$, for every $\mathcal{F}$ and all
   sufficiently large $r$ there exists $n \ge 1$ such that
   $\mathcal{E}^{(p^r)} \otimes \mathcal{F} \otimes \mathcal{O}_X(-nD)$ is globally generated over
   $X \setminus \mathrm{supp}(D)$. This reduces to $p$-ampleness when $D = 0$, is invariant under
   replacing $D$ by $m D$ ($m \ge 1$), and is closed under direct sums, quotients, tensor products,
   tensor powers, symmetric powers, affine pullback, and nonnegativity on curves meeting
   $X \setminus D$.

## Main declarations

- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsCohomologicallyPAmple`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsPAmple`: cohomological and
  global-generation $p$-ampleness, nefness, permanence, twist reduction, and ample invertible
  sheaf criterion (`InvertibleSheaf.IsAmple.isPAmple`).
- `AlgebraicGeometry.Scheme.IdealSheafData.divisorComplOpen`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsFrobeniusDivisorAmple`:
  $(\varphi, D)$-ampleness, $D = 0$ and $m D$ invariance, permanence, pullback, ample-twist
  criterion, and curve quotient nonnegativity.
- `TauCeti.AlgebraicGeometry.projectiveLine`: positive and negative witnesses on $\mathbb{P}^1_K$
  ($\mathrm{char}(K) = p$) and $\mathbb{P}^1_{\mathbb{F}_p}$.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory BraidedCategory Opposite
  TopologicalSpace
open scoped TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-! ### Part 1: Private Stalk-Surjectivity & Monoidal Biproduct Helpers -/

section Helpers

variable {X Y : Scheme.{u}}

private def objIso {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) : E.obj ≅ F.obj :=
  (ObjectProperty.ι _).mapIso e

private def frobeniusTwistMapObj {X : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (r : ℕ) {E F : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ F.obj) :
    (frobeniusTwist p hX r E).obj ⟶ (frobeniusTwist p hX r F).obj :=
  eqToHom (frobeniusTwist_obj p hX r E) ≫
    (Scheme.Modules.pullback (X.iterateFrobenius p hX r)).map φ ≫
    eqToHom (frobeniusTwist_obj p hX r F).symm

private lemma epi_frobeniusTwistMapObj {X : Scheme.{u}} (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (r : ℕ) {E F : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ F.obj)
    [Epi φ] : Epi (frobeniusTwistMapObj p hX r φ) :=
  epi_comp' inferInstance (epi_comp' (Functor.map_epi _ φ) inferInstance)

private def tensorRightBiprodIso (A B M : X.Modules) : (A ⊞ B) ⊗ M ≅ (A ⊗ M) ⊞ (B ⊗ M) := by
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : PreservesBinaryBiproducts (tensorRight M) :=
    preservesBinaryBiproducts_of_preservesBiproducts (tensorRight M)
  exact (tensorRight M).mapBiprod A B

private lemma stalkMap_eq_stalkFunctor_map {F G : X.Modules} (φ : F ⟶ G) (x : X)
    (y : F.presheaf.stalk x) :
    Scheme.Modules.stalkMap φ x y =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.mapPresheaf y := by
  obtain ⟨V, hxV, s, rfl⟩ := F.presheaf.exists_germ_eq y
  exact (Scheme.Modules.stalkMap_germ φ V x hxV s).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV φ.mapPresheaf s).symm

private lemma of_stalkMap_surjective_on {F G : X.Modules} {U : X.Opens} (φ : F ⟶ G)
    (hφ : ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap φ x))
    (hF : F.IsGloballyGeneratedOn U) : G.IsGloballyGeneratedOn U :=
  Scheme.Modules.IsGloballyGeneratedOn.of_stalkMap_surjective φ
    (fun x hx z ↦ let ⟨y, hy⟩ := hφ x hx z; ⟨y, (stalkMap_eq_stalkFunctor_map φ x y).symm.trans hy⟩)
    hF

private lemma stalkMap_surjective_comp {A B C : X.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) {x : X}
    (hφ : Function.Surjective (Scheme.Modules.stalkMap φ x))
    (hψ : Function.Surjective (Scheme.Modules.stalkMap ψ x)) :
    Function.Surjective (Scheme.Modules.stalkMap (φ ≫ ψ) x) := by
  rw [Scheme.Modules.stalkMap_comp]; exact hψ.comp hφ

private lemma stalkMap_surjective_of_epi {A B : X.Modules} (φ : A ⟶ B) [Epi φ] (x : X) :
    Function.Surjective (Scheme.Modules.stalkMap φ x) :=
  (Scheme.Modules.epi_iff_forall_surjective_stalkMap φ).mp inferInstance x

private lemma stalkMap_surjective_pullback (f : Y ⟶ X) {F G : X.Modules}
    {U : X.Opens} (φ : F ⟶ G)
    (hφ : ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap φ x)) :
    ∀ y ∈ f ⁻¹ᵁ U, Function.Surjective
      (Scheme.Modules.stalkMap ((Scheme.Modules.pullback f).map φ) y) := by
  have hEpiU : Epi ((Scheme.Modules.restrictFunctor U.ι).map φ) := by
    rw [Scheme.Modules.epi_iff_forall_surjective_stalkMap]
    intro ux z
    obtain ⟨w, hw⟩ := hφ (U.ι ux) ux.2 ((Scheme.Modules.restrictStalkAddEquiv U.ι ux G) z)
    refine ⟨(Scheme.Modules.restrictStalkAddEquiv U.ι ux F).symm w, ?_⟩
    apply (Scheme.Modules.restrictStalkAddEquiv U.ι ux G).injective
    refine (Scheme.Modules.restrictStalkAddEquiv_stalkMap U.ι φ ux _).trans ?_
    exact (congrArg (Scheme.Modules.stalkMap φ (U.ι ux))
      ((Scheme.Modules.restrictStalkAddEquiv U.ι ux F).apply_symm_apply w)).trans hw
  let fU : (f ⁻¹ᵁ U).toScheme ⟶ U.toScheme := f.resLE U (f ⁻¹ᵁ U) le_rfl
  have hEpiPull : Epi ((Scheme.Modules.pullback fU).map
      ((Scheme.Modules.restrictFunctor U.ι).map φ)) := Functor.map_epi _ _
  let natIso := Scheme.Modules.restrictPullbackIso f U (f ⁻¹ᵁ U) le_rfl
  have hEpiRes : Epi ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
      ((Scheme.Modules.pullback f).map φ)) := by
    have hnat : ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
        ((Scheme.Modules.pullback f).map φ)) =
        natIso.hom.app F ≫ (Scheme.Modules.pullback fU).map
          ((Scheme.Modules.restrictFunctor U.ι).map φ) ≫ natIso.inv.app G := by
      change _ = natIso.hom.app F ≫
        (Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback fU).map φ ≫ natIso.inv.app G
      rw [← natIso.hom.naturality_assoc φ, Iso.hom_inv_id_app, Category.comp_id]; rfl
    rw [hnat]; exact epi_comp' inferInstance (epi_comp' hEpiPull inferInstance)
  intro y hy z
  let uy : (f ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  let z' : ((Scheme.Modules.pullback f).obj G).presheaf.stalk ((f ⁻¹ᵁ U).ι uy) := z
  obtain ⟨w, hw⟩ := (Scheme.Modules.epi_iff_forall_surjective_stalkMap _).mp hEpiRes uy
    ((Scheme.Modules.restrictStalkAddEquiv (f ⁻¹ᵁ U).ι uy _).symm z')
  refine ⟨Scheme.Modules.restrictStalkAddEquiv (f ⁻¹ᵁ U).ι uy _ w, ?_⟩
  have hcomm := Scheme.Modules.restrictStalkAddEquiv_stalkMap (f ⁻¹ᵁ U).ι
    ((Scheme.Modules.pullback f).map φ) uy w
  have hz' := (Scheme.Modules.restrictStalkAddEquiv (f ⁻¹ᵁ U).ι uy
    ((Scheme.Modules.pullback f).obj G)).apply_symm_apply z'
  exact hcomm.symm.trans ((congrArg _ hw).trans hz')

private noncomputable def modTensor (F G : X.Modules) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf F G

private noncomputable def modTensorStalkEquiv (F G : X.Modules) (x : X) :
    (modTensor F G).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      F.presheaf.stalk x ⊗[X.presheaf.stalk x] G.presheaf.stalk x :=
  TauCeti.SheafOfModules.tensorStalkEquiv X.sheaf F G x

private lemma stalkMap_surjective_whiskerLeft {M A B : X.Modules} {U : X.Opens} (φ : A ⟶ B)
    (hφ : ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap φ x)) :
    ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap (M ◁ φ) x) := by
  intro x hx
  let M' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
  let A' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := A
  let B' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := B
  let eP' : M' ⊗ A' ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf M' A' :=
    _root_.SheafOfModules.tensorUnderlyingIso M' A' ≪≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf M' A').symm
  let eQ' : M' ⊗ B' ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf M' B' :=
    _root_.SheafOfModules.tensorUnderlyingIso M' B' ≪≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf M' B').symm
  let idM : M' ⟶ M' := 𝟙 M'
  let φ' : A' ⟶ B' := φ
  let Φ' : TauCeti.SheafOfModules.tensorProduct X.sheaf M' A' ⟶
      TauCeti.SheafOfModules.tensorProduct X.sheaf M' B' :=
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf M' A').hom ≫
      (_root_.PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
        X.sheaf).obj)).map (idM.val ⊗ₘ φ'.val) ≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf M' B').inv
  let eP : (M ⊗ A : X.Modules) ≅ modTensor M A :=
    Iso.mk eP'.hom eP'.inv eP'.hom_inv_id eP'.inv_hom_id
  let eQ : (M ⊗ B : X.Modules) ≅ modTensor M B :=
    Iso.mk eQ'.hom eQ'.inv eQ'.hom_inv_id eQ'.inv_hom_id
  let Φ : modTensor M A ⟶ modTensor M B := Φ'
  have hfac : (M ◁ φ : M ⊗ A ⟶ M ⊗ B) = eP.hom ≫ Φ ≫ eQ.inv := by
    have hnat := _root_.SheafOfModules.tensorUnderlyingIso_naturality (R := X.sheaf) idM φ'
    rw [MonoidalCategory.id_tensorHom M' φ'] at hnat
    have hnat' := congrArg (· ≫ (M'.tensorUnderlyingIso B').inv) hnat
    have heq : (M' ◁ φ' : M' ⊗ A' ⟶ M' ⊗ B') =
        (M'.tensorUnderlyingIso A').hom ≫
          (_root_.PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
            X.sheaf).obj)).map (idM.val ⊗ₘ φ'.val) ≫
          (M'.tensorUnderlyingIso B').inv := by
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hnat'
    have hrhs : eP'.hom ≫ Φ' ≫ eQ'.inv =
        (M'.tensorUnderlyingIso A').hom ≫
          (_root_.PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
            X.sheaf).obj)).map (idM.val ⊗ₘ φ'.val) ≫
          (M'.tensorUnderlyingIso B').inv := by
      dsimp only [eP', eQ', Φ', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact heq.trans hrhs.symm
  let e1 := modTensorStalkEquiv M A x
  let e2 := modTensorStalkEquiv M B x
  have hten : Function.Surjective
      (TensorProduct.map (Scheme.Modules.stalkMap (𝟙 M) x) (Scheme.Modules.stalkMap φ x)) :=
    TensorProduct.map_surjective (by rw [Scheme.Modules.stalkMap_id]; exact Function.surjective_id)
      (hφ x hx)
  have hnat := TauCeti.SheafOfModules.tensorStalkEquiv_naturality X.sheaf M' A' x idM φ'
  have hΦ_surj : Function.Surjective (Scheme.Modules.stalkMap Φ x) := fun q ↦ by
    obtain ⟨p, hp⟩ := (e2.symm.surjective.comp (hten.comp e1.surjective)) q
    refine ⟨p, e2.injective ?_⟩
    have hstep : e2 (Scheme.Modules.stalkMap Φ x p) =
        TensorProduct.map (Scheme.Modules.stalkMap (𝟙 M) x) (Scheme.Modules.stalkMap φ x) (e1 p) :=
      LinearMap.congr_fun hnat p
    have hp' : TensorProduct.map (Scheme.Modules.stalkMap (𝟙 M) x) (Scheme.Modules.stalkMap φ x)
        (e1 p) = e2 q := by
      have hq := congrArg e2 hp
      exact (e2.apply_symm_apply _).symm.trans hq
    exact hstep.trans hp'
  rw [hfac]
  exact stalkMap_surjective_comp eP.hom _ (stalkMap_surjective_of_epi eP.hom x)
    (stalkMap_surjective_comp Φ eQ.inv hΦ_surj (stalkMap_surjective_of_epi eQ.inv x))

private lemma stalkMap_surjective_whiskerRight {A B : X.Modules} (M : X.Modules) {U : X.Opens}
    (φ : A ⟶ B) (hφ : ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap φ x)) :
    ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap (φ ▷ M) x) := by
  intro x hx
  have hfac : φ ▷ M = (β_ A M).hom ≫ (M ◁ φ) ≫ (β_ M B).hom := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id]
  rw [hfac]
  exact stalkMap_surjective_comp (β_ A M).hom _ (stalkMap_surjective_of_epi (β_ A M).hom x)
    (stalkMap_surjective_comp (M ◁ φ) (β_ M B).hom
      (stalkMap_surjective_whiskerLeft φ hφ x hx) (stalkMap_surjective_of_epi (β_ M B).hom x))

end Helpers

/-! ### Part 2: Cohomological and Global-Generation `p`-Ampleness -/

section PAmpleness

variable {X : Scheme.{u}} (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- A finite locally free sheaf `E` on `X` is **cohomologically `p`-ample** (Kleiman) if for every
finite locally free sheaf `F` on `X` and every `i > 0`, `H^i(X, E^{(p^r)} ⊗ F) = 0` for all
sufficiently large `r`. -/
def IsCohomologicallyPAmple (E : FiniteLocallyFreeSheaf X) : Prop :=
  ∀ (F : FiniteLocallyFreeSheaf X) (i : ℕ), 0 < i → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    Subsingleton (Scheme.Modules.Cohomology ((frobeniusTwist p hX r E).obj ⊗ F.obj) i)

/-- Definitional equality unfolding `IsCohomologicallyPAmple`. -/
theorem isCohomologicallyPAmple_def (E : FiniteLocallyFreeSheaf X) :
    IsCohomologicallyPAmple p hX E =
      (∀ (F : FiniteLocallyFreeSheaf X) (i : ℕ), 0 < i → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        Subsingleton (Scheme.Modules.Cohomology ((frobeniusTwist p hX r E).obj ⊗ F.obj) i)) := by
  rfl

/-- Characterization of `IsCohomologicallyPAmple`. -/
theorem isCohomologicallyPAmple_iff {E : FiniteLocallyFreeSheaf X} :
    IsCohomologicallyPAmple p hX E ↔
      ∀ (F : FiniteLocallyFreeSheaf X) (i : ℕ), 0 < i → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        Subsingleton (Scheme.Modules.Cohomology ((frobeniusTwist p hX r E).obj ⊗ F.obj) i) :=
  Iff.rfl

private lemma subsingleton_cohomology_congr {M N : X.Modules} (e : M ≅ N) (i : ℕ) :
    Subsingleton (Scheme.Modules.Cohomology M i) ↔ Subsingleton (Scheme.Modules.Cohomology N i) :=
  let eqv := ((Scheme.Modules.cohomologyFunctor X i).mapIso e).addCommGroupIsoToAddEquiv.toEquiv
  eqv.subsingleton_congr

/-- Cohomological `p`-ampleness is invariant under isomorphism. -/
theorem isCohomologicallyPAmple_iff_of_iso {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) :
    IsCohomologicallyPAmple p hX E ↔ IsCohomologicallyPAmple p hX F := by
  have himp {A B : FiniteLocallyFreeSheaf X} (i : A ≅ B)
      (hA : IsCohomologicallyPAmple p hX A) : IsCohomologicallyPAmple p hX B := by
    intro G q hq
    obtain ⟨r₀, hr₀⟩ := hA G q hq
    refine ⟨r₀, fun r hr ↦ ?_⟩
    have e' : (frobeniusTwist p hX r A).obj ⊗ G.obj ≅ (frobeniusTwist p hX r B).obj ⊗ G.obj :=
      whiskerRightIso (objIso ((frobeniusTwistFunctor p hX r).mapIso i)) G.obj
    exact (subsingleton_cohomology_congr e' q).mp (hr₀ r hr)
  exact ⟨himp e, himp e.symm⟩

private lemma isZero_addCommGrpCat_of_subsingleton (G : AddCommGrpCat.{u}) [Subsingleton G] :
    IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  exact ConcreteCategory.hom_ext _ _ fun x ↦ Subsingleton.elim _ _

private lemma subsingleton_addCommGrpCat_of_isZero {G : AddCommGrpCat.{u}} (h : IsZero G) :
    Subsingleton G :=
  ⟨fun x y ↦ by
    have hid : (𝟙 G : G ⟶ G) = 0 := h.eq_of_src _ _
    have hx := ConcreteCategory.congr_hom hid x
    have hy := ConcreteCategory.congr_hom hid y
    exact hx.trans hy.symm⟩

/-- Direct sums of cohomologically `p`-ample finite locally free sheaves are cohomologically
`p`-ample. -/
theorem IsCohomologicallyPAmple.biprod {E₁ E₂ : FiniteLocallyFreeSheaf X}
    (h₁ : IsCohomologicallyPAmple p hX E₁) (h₂ : IsCohomologicallyPAmple p hX E₂) :
    IsCohomologicallyPAmple p hX (E₁ ⊞ E₂) := by
  intro F i hi
  obtain ⟨r₁, hr₁⟩ := h₁ F i hi
  obtain ⟨r₂, hr₂⟩ := h₂ F i hi
  refine ⟨max r₁ r₂, fun r hr ↦ ?_⟩
  let A := (frobeniusTwist p hX r E₁).obj ⊗ F.obj
  let B := (frobeniusTwist p hX r E₂).obj ⊗ F.obj
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X))
  let eBip : (frobeniusTwist p hX r (E₁ ⊞ E₂)).obj ⊗ F.obj ≅ A ⊞ B :=
    whiskerRightIso (objIso (frobeniusTwistBiprodIso p hX r E₁ E₂) ≪≫
        (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod
          (frobeniusTwist p hX r E₁) (frobeniusTwist p hX r E₂)) F.obj ≪≫
      tensorRightBiprodIso _ _ F.obj
  refine (subsingleton_cohomology_congr eBip i).mpr ?_
  have : PreservesBinaryBiproducts (Scheme.Modules.cohomologyFunctor X i) :=
    preservesBinaryBiproducts_of_preservesBiproducts (Scheme.Modules.cohomologyFunctor X i)
  have hZA := @isZero_addCommGrpCat_of_subsingleton
    ((Scheme.Modules.cohomologyFunctor X i).obj A) (hr₁ r (le_trans (le_max_left _ _) hr))
  have hZB := @isZero_addCommGrpCat_of_subsingleton
    ((Scheme.Modules.cohomologyFunctor X i).obj B) (hr₂ r (le_trans (le_max_right _ _) hr))
  have hZ : IsZero ((Scheme.Modules.cohomologyFunctor X i).obj A ⊞
      (Scheme.Modules.cohomologyFunctor X i).obj B) := by
    rw [IsZero.iff_id_eq_zero, ← Limits.biprod.total,
      hZA.eq_of_tgt Limits.biprod.fst 0, hZB.eq_of_tgt Limits.biprod.snd 0,
      Limits.zero_comp, Limits.zero_comp, zero_add]
  exact subsingleton_addCommGrpCat_of_isZero
    (hZ.of_iso ((Scheme.Modules.cohomologyFunctor X i).mapBiprod A B))

/-- A finite locally free sheaf is cohomologically `p`-ample if and only if its `s`-th Frobenius
twist is cohomologically `p`-ample. -/
theorem isCohomologicallyPAmple_frobeniusTwist_iff (s : ℕ) (E : FiniteLocallyFreeSheaf X) :
    IsCohomologicallyPAmple p hX (frobeniusTwist p hX s E) ↔ IsCohomologicallyPAmple p hX E := by
  constructor
  · intro h F i hi
    obtain ⟨r₀, hr₀⟩ := h F i hi
    refine ⟨r₀ + s, fun r hr ↦ ?_⟩
    have hrs : r = (r - s) + s := (Nat.sub_add_cancel (by omega)).symm
    have e : (frobeniusTwist p hX (r - s) (frobeniusTwist p hX s E)).obj ⊗ F.obj ≅
        (frobeniusTwist p hX r E).obj ⊗ F.obj :=
      whiskerRightIso (objIso ((frobeniusTwistAddIso p hX (r - s) s E).symm ≪≫
        eqToIso (congrArg (fun n ↦ frobeniusTwist p hX n E) hrs.symm))) F.obj
    exact (subsingleton_cohomology_congr e i).mp (hr₀ (r - s) (by omega))
  · intro h F i hi
    obtain ⟨r₀, hr₀⟩ := h F i hi
    refine ⟨r₀, fun r hr ↦ ?_⟩
    have e : (frobeniusTwist p hX (r + s) E).obj ⊗ F.obj ≅
        (frobeniusTwist p hX r (frobeniusTwist p hX s E)).obj ⊗ F.obj :=
      whiskerRightIso (objIso (frobeniusTwistAddIso p hX r s E)) F.obj
    exact (subsingleton_cohomology_congr e i).mp (hr₀ (r + s) (by omega))

/-- If for every invertible sheaf `L` on `X`, `L ⊗ E^{(p^r)}` is cohomologically `p`-ample for all
sufficiently large `r`, then `E` is cohomologically `p`-ample. -/
theorem isCohomologicallyPAmple_of_forall_invertible_exists_frobeniusTwist
    {E : FiniteLocallyFreeSheaf X}
    (h : ∀ L : InvertibleSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      IsCohomologicallyPAmple p hX
        ((InvertibleSheaf.toFiniteLocallyFree X).obj L ⊗ frobeniusTwist p hX r E)) :
    IsCohomologicallyPAmple p hX E := by
  obtain ⟨r₀, hr₀⟩ := h (InvertibleSheaf.trivial X)
  have e : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X) ⊗
      frobeniusTwist p hX r₀ E ≅ frobeniusTwist p hX r₀ E :=
    ObjectProperty.isoMk _ (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) _ ≪≫ λ_ _)
  rw [← isCohomologicallyPAmple_frobeniusTwist_iff p hX r₀ E]
  exact (isCohomologicallyPAmple_iff_of_iso p hX e).mp (hr₀ r₀ le_rfl)

/-- A finite locally free sheaf `E` on `X` is **`p`-ample** (Hartshorne) if for every finite
locally free sheaf `F` on `X`, there exists `r₀ : ℕ` such that `(E^{(p^r)} ⊗ F)` is globally
generated on `⊤` for all `r ≥ r₀`. -/
def IsPAmple (E : FiniteLocallyFreeSheaf X) : Prop :=
  ∀ F : FiniteLocallyFreeSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ((frobeniusTwist p hX r E).obj ⊗ F.obj).IsGloballyGeneratedOn ⊤

/-- Definitional equality unfolding `FiniteLocallyFreeSheaf.IsPAmple`. -/
theorem isPAmple_def (E : FiniteLocallyFreeSheaf X) :
    IsPAmple p hX E =
      (∀ F : FiniteLocallyFreeSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        ((frobeniusTwist p hX r E).obj ⊗ F.obj).IsGloballyGeneratedOn ⊤) := by rfl

/-- Characterization of `FiniteLocallyFreeSheaf.IsPAmple`. -/
theorem isPAmple_iff {E : FiniteLocallyFreeSheaf X} :
    IsPAmple p hX E ↔
      ∀ F : FiniteLocallyFreeSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        ((frobeniusTwist p hX r E).obj ⊗ F.obj).IsGloballyGeneratedOn ⊤ :=
  Iff.rfl

/-- `p`-ampleness is invariant under isomorphism. -/
theorem isPAmple_iff_of_iso {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) :
    IsPAmple p hX E ↔ IsPAmple p hX F := by
  have himp {A B : FiniteLocallyFreeSheaf X} (i : A ≅ B) (hA : IsPAmple p hX A) :
      IsPAmple p hX B := by
    intro G
    obtain ⟨r₀, hr₀⟩ := hA G
    refine ⟨r₀, fun r hr ↦ ?_⟩
    have e' : (frobeniusTwist p hX r A).obj ⊗ G.obj ≅ (frobeniusTwist p hX r B).obj ⊗ G.obj :=
      whiskerRightIso (objIso ((frobeniusTwistFunctor p hX r).mapIso i)) G.obj
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso e' ⊤).mp (hr₀ r hr)
  exact ⟨himp e, himp e.symm⟩

/-- Every `p`-ample finite locally free sheaf on a `k`-scheme is nef over `k`. -/
theorem IsPAmple.isNef (k : Type u) [Field k] [X.Over (Spec (.of k))]
    {E : FiniteLocallyFreeSheaf X} (hE : IsPAmple p hX E) : E.IsNef k := by
  rw [isNef_iff]
  intro C _ _ _ γ _ L φ hφ
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  let T := ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).obj
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k T 0
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k T 1
  obtain ⟨r₀, hr₀⟩ := hE (𝟙_ (FiniteLocallyFreeSheaf X))
  have hgg := (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (ρ_ _) ⊤).mp (hr₀ r₀ le_rfl)
  have hC : (p : Γ(C, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom γ hX
  have hgg_pb := hgg.pullback γ
  rw [show (γ ⁻¹ᵁ (⊤ : X.Opens)) = ⊤ by rfl] at hgg_pb
  let ePb : (Scheme.Modules.pullback γ).obj (frobeniusTwist p hX r₀ E).obj ≅
      (frobeniusTwist p hC r₀ ((pullback γ).obj E)).obj :=
    eqToIso (pullback_obj_obj γ _).symm ≪≫ objIso (frobeniusTwistPullbackIso p hX γ hC r₀ E).symm
  have hggC := (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso ePb ⊤).mp hgg_pb
  let φ' : ((pullback γ).obj E).obj ⟶ ((InvertibleSheaf.toFiniteLocallyFree C).obj L).obj := φ
  have : Epi φ' := hφ
  let ψ : (frobeniusTwist p hC r₀ ((pullback γ).obj E)).obj ⟶ (L.npow (p ^ r₀)).obj :=
    frobeniusTwistMapObj p hC r₀ φ' ≫ (objIso (frobeniusTwistInvertibleIso p hC r₀ L)).hom
  have hψ : Epi ψ := epi_comp' (epi_frobeniusTwistMapObj p hC r₀ φ') inferInstance
  have hggL : (L.npow (p ^ r₀)).obj.IsGloballyGeneratedOn ⊤ :=
    @Scheme.Modules.IsGloballyGeneratedOn.of_epi C _ _ ⊤ ψ hψ hggC
  have hdeg : 0 ≤ (L.npow (p ^ r₀)).eulerDegree k :=
    eulerDegree_nonneg_of_isGloballyGeneratedOn k hggL (Opens.mem_top (genericPoint C))
  have hpow_deg (m : ℕ) :
      LineBundleClass.eulerDegree k (LineBundleClass.mk L ^ m) = (m : ℤ) * L.eulerDegree k := by
    induction m with
    | zero => rw [pow_zero, LineBundleClass.eulerDegree_one, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, LineBundleClass.eulerDegree_mul_of_smooth k, ih, LineBundleClass.eulerDegree_mk]
      push_cast; ring
  have hdeg' : 0 ≤ ((p ^ r₀ : ℕ) : ℤ) * L.eulerDegree k := by
    rw [← LineBundleClass.eulerDegree_mk, InvertibleSheaf.mk_npow, hpow_deg] at hdeg
    exact hdeg
  have hp_pos : (0 : ℤ) < ((p ^ r₀ : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp.out.pos r₀)
  exact nonneg_of_mul_nonneg_right hdeg' hp_pos

/-- Direct sums of `p`-ample finite locally free sheaves are `p`-ample. -/
theorem IsPAmple.biprod {E₁ E₂ : FiniteLocallyFreeSheaf X}
    (h₁ : IsPAmple p hX E₁) (h₂ : IsPAmple p hX E₂) : IsPAmple p hX (E₁ ⊞ E₂) := by
  intro F
  obtain ⟨r₁, hr₁⟩ := h₁ F
  obtain ⟨r₂, hr₂⟩ := h₂ F
  refine ⟨max r₁ r₂, fun r hr ↦ ?_⟩
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X))
  let eBip : (frobeniusTwist p hX r (E₁ ⊞ E₂)).obj ⊗ F.obj ≅
      ((frobeniusTwist p hX r E₁).obj ⊗ F.obj) ⊞ ((frobeniusTwist p hX r E₂).obj ⊗ F.obj) :=
    whiskerRightIso (objIso (frobeniusTwistBiprodIso p hX r E₁ E₂) ≪≫
        (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod
          (frobeniusTwist p hX r E₁) (frobeniusTwist p hX r E₂)) F.obj ≪≫
      tensorRightBiprodIso _ _ F.obj
  exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso eBip ⊤).mpr
    (Scheme.Modules.IsGloballyGeneratedOn.biprod (hr₁ r (le_trans (le_max_left _ _) hr))
      (hr₂ r (le_trans (le_max_right _ _) hr)))

/-- Quotients of `p`-ample finite locally free sheaves are `p`-ample. -/
theorem IsPAmple.of_epi {E G : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ G.obj) [Epi φ]
    (hE : IsPAmple p hX E) : IsPAmple p hX G := by
  intro F
  obtain ⟨r₀, hr₀⟩ := hE F
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hEpi := epi_frobeniusTwistMapObj p hX r φ
  let ψ : (frobeniusTwist p hX r E).obj ⊗ F.obj ⟶ (frobeniusTwist p hX r G).obj ⊗ F.obj :=
    frobeniusTwistMapObj p hX r φ ▷ F.obj
  have hψ : Epi ψ := Functor.map_epi (tensorRight F.obj) _
  exact @Scheme.Modules.IsGloballyGeneratedOn.of_epi X _ _ ⊤ ψ hψ (hr₀ r hr)

private lemma isGloballyGeneratedOn_frobeniusTwistTensor_of_free_surjective
    {E₁ E₂ F : FiniteLocallyFreeSheaf X} {U : X.Opens} {r m : ℕ}
    (φ : (free X (ULift.{u} (Fin m))).obj ⟶ (frobeniusTwist p hX r E₂).obj)
    (hφ : ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap φ x))
    (hA : ((frobeniusTwist p hX r E₁).obj ⊗ F.obj).IsGloballyGeneratedOn U) :
    ((frobeniusTwist p hX r (E₁ ⊗ E₂)).obj ⊗ F.obj).IsGloballyGeneratedOn U := by
  let A := (frobeniusTwist p hX r E₁).obj ⊗ F.obj
  let eRearr : (frobeniusTwist p hX r E₂).obj ⊗ A ≅
      (frobeniusTwist p hX r (E₁ ⊗ E₂)).obj ⊗ F.obj :=
    (α_ _ (frobeniusTwist p hX r E₁).obj F.obj).symm ≪≫
      whiskerRightIso (β_ (frobeniusTwist p hX r E₂).obj (frobeniusTwist p hX r E₁).obj ≪≫
        objIso (frobeniusTwistTensorIso p hX r E₁ E₂).symm) F.obj
  have hfree : ((free X (ULift.{u} (Fin m))).obj ⊗ A).IsGloballyGeneratedOn U :=
    (Scheme.Modules.isGloballyGeneratedOn_free (ULift.{u} (Fin m)) U).tensor hA
  exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso eRearr U).mp
    (of_stalkMap_surjective_on (φ ▷ A) (stalkMap_surjective_whiskerRight A φ hφ) hfree)

/-- Tensoring a `p`-ample bundle with a globally generated finite locally free sheaf on a compact
scheme remains `p`-ample. -/
theorem IsPAmple.tensor_of_isGloballyGeneratedOn [CompactSpace X]
    {E G : FiniteLocallyFreeSheaf X} (hE : IsPAmple p hX E) (hG : G.obj.IsGloballyGeneratedOn ⊤) :
    IsPAmple p hX (E ⊗ G) := by
  obtain ⟨m, ψ, hψ_surj⟩ :=
    Scheme.Modules.exists_fin_free_stalkMap_surjective_on G.obj isCompact_univ hG
  have hψ : Epi ψ :=
    (Scheme.Modules.epi_iff_forall_surjective_stalkMap ψ).mpr fun x ↦ hψ_surj x (Opens.mem_top x)
  intro F
  obtain ⟨r₀, hr₀⟩ := hE F
  refine ⟨r₀, fun r hr ↦ ?_⟩
  let φ : (free X (ULift.{u} (Fin m))).obj ⟶ (frobeniusTwist p hX r G).obj :=
    (objIso (pullbackFreeIso (X.iterateFrobenius p hX r) (ULift.{u} (Fin m)))).inv ≫
      frobeniusTwistMapObj p hX r ψ
  have hφ : Epi φ := epi_comp' inferInstance (epi_frobeniusTwistMapObj p hX r ψ)
  exact isGloballyGeneratedOn_frobeniusTwistTensor_of_free_surjective p hX φ
    (fun x _ ↦ stalkMap_surjective_of_epi φ x) (hr₀ r hr)

/-- Tensor product of two `p`-ample finite locally free sheaves on a compact scheme is `p`-ample. -/
theorem IsPAmple.tensor [CompactSpace X] {E₁ E₂ : FiniteLocallyFreeSheaf X}
    (h₁ : IsPAmple p hX E₁) (h₂ : IsPAmple p hX E₂) : IsPAmple p hX (E₁ ⊗ E₂) := by
  obtain ⟨r₂, hr₂⟩ := h₂ (𝟙_ (FiniteLocallyFreeSheaf X))
  have hgg₂ : (frobeniusTwist p hX r₂ E₂).obj.IsGloballyGeneratedOn ⊤ :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (ρ_ _) ⊤).mp (hr₂ r₂ le_rfl)
  obtain ⟨m, ψ, hψ_surj⟩ :=
    Scheme.Modules.exists_fin_free_stalkMap_surjective_on _ isCompact_univ hgg₂
  have hψ : Epi ψ :=
    (Scheme.Modules.epi_iff_forall_surjective_stalkMap ψ).mpr fun x ↦ hψ_surj x (Opens.mem_top x)
  intro F
  obtain ⟨r₁, hr₁⟩ := h₁ F
  refine ⟨max r₁ r₂, fun r hr ↦ ?_⟩
  let d := r - r₂
  have hrs : d + r₂ = r := Nat.sub_add_cancel (le_trans (le_max_right _ _) hr)
  let φ : (free X (ULift.{u} (Fin m))).obj ⟶ (frobeniusTwist p hX r E₂).obj :=
    (objIso (pullbackFreeIso (X.iterateFrobenius p hX d) (ULift.{u} (Fin m)))).inv ≫
      frobeniusTwistMapObj p hX d ψ ≫
      (objIso ((frobeniusTwistAddIso p hX d r₂ E₂).symm ≪≫
        eqToIso (congrArg (fun n ↦ frobeniusTwist p hX n E₂) hrs))).hom
  have hφ : Epi φ :=
    epi_comp' inferInstance (epi_comp' (epi_frobeniusTwistMapObj p hX d ψ) inferInstance)
  exact isGloballyGeneratedOn_frobeniusTwistTensor_of_free_surjective p hX φ
    (fun x _ ↦ stalkMap_surjective_of_epi φ x) (hr₁ r (le_trans (le_max_left _ _) hr))

/-- Every positive tensor power `E^{⊗ k}` (`k ≥ 1`) of a `p`-ample bundle on a compact scheme is
`p`-ample. -/
theorem IsPAmple.tensorPow [CompactSpace X] {E : FiniteLocallyFreeSheaf X} (hE : IsPAmple p hX E) :
    ∀ k : ℕ, 0 < k → IsPAmple p hX (TauCeti.tensorPow E k)
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => (isPAmple_iff_of_iso p hX (ObjectProperty.isoMk _ (ρ_ E.obj))).mpr hE
  | k + 2, _ => hE.tensor p hX (IsPAmple.tensorPow hE (k + 1) (Nat.succ_pos _))

/-- Every positive symmetric power `Sym^k E` (`k ≥ 1`) of a `p`-ample bundle on a compact scheme is
`p`-ample. -/
theorem IsPAmple.symmetricPower [CompactSpace X] {E : FiniteLocallyFreeSheaf X}
    (hE : IsPAmple p hX E) {k : ℕ} (hk : 0 < k) :
    IsPAmple p hX ((symmetricPower X k).obj E) := by
  obtain ⟨φ, hφ⟩ := exists_epi_tensorPow_to_symmetricPower E k hk
  exact (hE.tensorPow p hX k hk).of_epi p hX φ

/-- A finite locally free sheaf is `p`-ample if and only if its `s`-th Frobenius twist is
`p`-ample. -/
theorem isPAmple_frobeniusTwist_iff (s : ℕ) (E : FiniteLocallyFreeSheaf X) :
    IsPAmple p hX (frobeniusTwist p hX s E) ↔ IsPAmple p hX E := by
  constructor
  · intro h F
    obtain ⟨r₀, hr₀⟩ := h F
    refine ⟨r₀ + s, fun r hr ↦ ?_⟩
    have hrs : r = (r - s) + s := (Nat.sub_add_cancel (by omega)).symm
    have e : (frobeniusTwist p hX (r - s) (frobeniusTwist p hX s E)).obj ⊗ F.obj ≅
        (frobeniusTwist p hX r E).obj ⊗ F.obj :=
      whiskerRightIso (objIso ((frobeniusTwistAddIso p hX (r - s) s E).symm ≪≫
        eqToIso (congrArg (fun n ↦ frobeniusTwist p hX n E) hrs.symm))) F.obj
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso e ⊤).mp (hr₀ (r - s) (by omega))
  · intro h F
    obtain ⟨r₀, hr₀⟩ := h F
    refine ⟨r₀, fun r hr ↦ ?_⟩
    have e : (frobeniusTwist p hX (r + s) E).obj ⊗ F.obj ≅
        (frobeniusTwist p hX r (frobeniusTwist p hX s E)).obj ⊗ F.obj :=
      whiskerRightIso (objIso (frobeniusTwistAddIso p hX r s E)) F.obj
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso e ⊤).mp (hr₀ (r + s) (by omega))

/-- Twist-reduction criterion for `p`-ampleness: if for every invertible sheaf `L` on `X`,
`L ⊗ E^{(p^r)}` is `p`-ample for all sufficiently large `r`, then `E` is `p`-ample. -/
theorem isPAmple_of_forall_invertible_exists_frobeniusTwist {E : FiniteLocallyFreeSheaf X}
    (h : ∀ L : InvertibleSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      IsPAmple p hX ((InvertibleSheaf.toFiniteLocallyFree X).obj L ⊗ frobeniusTwist p hX r E)) :
    IsPAmple p hX E := by
  obtain ⟨r₀, hr₀⟩ := h (InvertibleSheaf.trivial X)
  have e : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X) ⊗
      frobeniusTwist p hX r₀ E ≅ frobeniusTwist p hX r₀ E :=
    ObjectProperty.isoMk _ (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) _ ≪≫ λ_ _)
  rw [← isPAmple_frobeniusTwist_iff p hX r₀ E]
  exact (isPAmple_iff_of_iso p hX e).mp (hr₀ r₀ le_rfl)

end PAmpleness

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- Every ample invertible sheaf on a scheme in characteristic `p` is `p`-ample. -/
theorem IsAmple.isPAmple {X : Scheme.{u}} (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    {A : InvertibleSheaf X} (hA : A.IsAmple) :
    FiniteLocallyFreeSheaf.IsPAmple p hX ((toFiniteLocallyFree X).obj A) := by
  intro F
  obtain ⟨m₀, _, hm₀⟩ := hA.exists_forall_ge_isGloballyGeneratedOn_tensor_npow F.obj
  refine ⟨m₀, fun r hr ↦ ?_⟩
  have hle : m₀ ≤ p ^ r :=
    hr.trans (Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt))
  let eInv := FiniteLocallyFreeSheaf.frobeniusTwistInvertibleIso p hX r A
  have e : F.obj ⊗ (A.npow (p ^ r)).obj ≅
      (FiniteLocallyFreeSheaf.frobeniusTwist p hX r ((toFiniteLocallyFree X).obj A)).obj ⊗ F.obj :=
    whiskerLeftIso F.obj
      ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapIso eInv.symm) ≪≫ β_ _ _
  exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso e ⊤).mp (hm₀ (p ^ r) hle)

end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-! ### Part 3: $(\varphi, D)$-Ampleness -/

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The open complement `X \ supp(I)` of the closed subscheme cut out by an ideal sheaf `I`. -/
@[expose]
def divisorComplOpen (I : X.IdealSheafData) : X.Opens :=
  ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩

/-- Definitional equality unfolding `divisorComplOpen`. -/
theorem divisorComplOpen_def (I : X.IdealSheafData) :
    I.divisorComplOpen = ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩ := by rfl

/-- Membership characterization for `divisorComplOpen`. -/
@[simp]
theorem mem_divisorComplOpen_iff (I : X.IdealSheafData) (x : X) :
    x ∈ I.divisorComplOpen ↔ x ∉ I.support := Iff.rfl

/-- The open complement of the empty divisor `⊤` is all of `X` (`⊤`). -/
@[simp]
theorem divisorComplOpen_top (X : Scheme.{u}) :
    (⊤ : X.IdealSheafData).divisorComplOpen = ⊤ :=
  SetLike.ext fun x ↦ iff_of_true (fun h : x ∈ (⊥ : Closeds X) ↦ h) trivial

/-- Positive powers `I ^ m` (`m ≥ 1`) have the same complement `X \ supp(I)` as `I`. -/
@[simp]
theorem divisorComplOpen_pow (I : X.IdealSheafData) {m : ℕ} (hm : 0 < m) :
    (I ^ m).divisorComplOpen = I.divisorComplOpen := by
  ext x
  change x ∉ (I ^ m).supportSet ↔ x ∉ I.supportSet
  have : (I ^ m).supportSet = I.supportSet := by
    change (if m = 0 then ∅ else I.supportSet) = I.supportSet
    simp [hm.ne']
  rw [this]

/-- On a quasi-compact scheme `X`, the complement `X \ D` of an effective Cartier divisor is
quasi-compact. -/
theorem IsEffectiveCartier.isCompact_divisorComplOpen [CompactSpace X] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : IsCompact (I.divisorComplOpen : Set X) := by
  choose U _ hxU a _ hIa using fun x : X ↦ hI.exists_eq_span_singleton_le ⊤ (Opens.mem_top x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((U x).1 : Set X))
    (fun x ↦ (U x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  have hcomp_piece (x : X) :
      ((U x).1 : Set X) ∩ (I.divisorComplOpen : Set X) = (X.basicOpen (a x) : Set X) := by
    ext y
    constructor
    · rintro ⟨hyU, hyD⟩
      have hnot : y ∉ X.zeroLocus (U := (U x).1) (I.ideal (U x)) :=
        fun hz ↦ hyD ((I.mem_support_iff_of_mem hyU).mpr hz)
      rw [hIa x, Scheme.mem_zeroLocus_iff] at hnot
      push Not at hnot
      obtain ⟨r, hr, hyr⟩ := hnot
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      exact (X.basicOpen_mul c (a x) ▸ hyr).2
    · intro hyb
      refine ⟨X.basicOpen_le (a x) hyb, fun hyD ↦ ?_⟩
      have hz := (I.mem_support_iff_of_mem (X.basicOpen_le (a x) hyb)).mp hyD
      rw [hIa x, Scheme.mem_zeroLocus_iff] at hz
      exact hz (a x) (Ideal.subset_span rfl) hyb
  have hunion : (I.divisorComplOpen : Set X) = ⋃ x ∈ F, (X.basicOpen (a x) : Set X) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hxF, hyU⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
      exact Set.mem_iUnion₂.mpr ⟨x, hxF, hcomp_piece x ▸ ⟨hyU, hy⟩⟩
    · intro hy
      obtain ⟨x, _, hyb⟩ := Set.mem_iUnion₂.mp hy
      exact (hcomp_piece x ▸ hyb).2
  rw [hunion]
  exact F.finite_toSet.isCompact_biUnion fun x _ ↦ ((U x).2.basicOpen (a x)).isCompact

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

section FrobeniusDivisorAmple

variable {X Y : Scheme.{u}} (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- A finite locally free sheaf `E` on `X` is **`(φ, D)`-ample** relative to an effective Cartier
divisor `hD : I.IsEffectiveCartier` if for every finite locally free sheaf `F` on `X`, there exists
`r₀ : ℕ` such that for all `r ≥ r₀` there exists `n ≥ 1` with
`((E^{(p^r)} ⊗ F) ⊗ 𝒪_X(-nD))` globally generated over `X \ supp(D)`. -/
def IsFrobeniusDivisorAmple {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    (E : FiniteLocallyFreeSheaf X) : Prop :=
  ∀ F : FiniteLocallyFreeSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∃ n : ℕ, 0 < n ∧
      (((frobeniusTwist p hX r E).obj ⊗ F.obj) ⊗
        (hD.toInvertibleSheaf.npow n).obj).IsGloballyGeneratedOn I.divisorComplOpen

/-- Definitional equality unfolding `IsFrobeniusDivisorAmple`. -/
theorem isFrobeniusDivisorAmple_def {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    (E : FiniteLocallyFreeSheaf X) :
    IsFrobeniusDivisorAmple p hX hD E =
      (∀ F : FiniteLocallyFreeSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        ∃ n : ℕ, 0 < n ∧
          (((frobeniusTwist p hX r E).obj ⊗ F.obj) ⊗
            (hD.toInvertibleSheaf.npow n).obj).IsGloballyGeneratedOn I.divisorComplOpen) := by rfl

/-- Characterization of `IsFrobeniusDivisorAmple`. -/
theorem isFrobeniusDivisorAmple_iff {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {E : FiniteLocallyFreeSheaf X} :
    IsFrobeniusDivisorAmple p hX hD E ↔
      ∀ F : FiniteLocallyFreeSheaf X, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        ∃ n : ℕ, 0 < n ∧
          (((frobeniusTwist p hX r E).obj ⊗ F.obj) ⊗
            (hD.toInvertibleSheaf.npow n).obj).IsGloballyGeneratedOn I.divisorComplOpen :=
  Iff.rfl

/-- `(φ, D)`-ampleness is invariant under isomorphism. -/
theorem isFrobeniusDivisorAmple_iff_of_iso {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) :
    IsFrobeniusDivisorAmple p hX hD E ↔ IsFrobeniusDivisorAmple p hX hD F := by
  have himp {A B : FiniteLocallyFreeSheaf X} (i : A ≅ B)
      (hA : IsFrobeniusDivisorAmple p hX hD A) : IsFrobeniusDivisorAmple p hX hD B := by
    intro G
    obtain ⟨r₀, hr₀⟩ := hA G
    refine ⟨r₀, fun r hr ↦ ?_⟩
    obtain ⟨n, hn, hgg⟩ := hr₀ r hr
    refine ⟨n, hn, (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (whiskerRightIso (whiskerRightIso (objIso ((frobeniusTwistFunctor p hX r).mapIso i)) G.obj) _)
      I.divisorComplOpen).mp hgg⟩
  exact ⟨himp e, himp e.symm⟩

private lemma stalkMap_surjective_sheafι_of_mem_divisorComplOpen {I : X.IdealSheafData}
    {x : X} (hx : x ∈ I.divisorComplOpen) :
    Function.Surjective (Scheme.Modules.stalkMap I.sheafι x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hnot : x ∉ X.zeroLocus (U := U) (I.ideal ⟨U, hU⟩) :=
    fun hz ↦ hx ((I.mem_support_iff_of_mem hxU).mpr hz)
  rw [Scheme.mem_zeroLocus_iff] at hnot
  push Not at hnot
  obtain ⟨a, ha, hxa⟩ := hnot
  let V : X.affineOpens := ⟨X.basicOpen a, hU.basicOpen a⟩
  have ha_mem : X.presheaf.map (homOfLE (X.basicOpen_le a)).op a ∈ I.ideal V := by
    rw [← I.map_ideal (U := V) (V := ⟨U, hU⟩) (X.basicOpen_le a)]
    exact Ideal.mem_map_of_mem _ ha
  have hunit : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le a)).op a) :=
    X.toRingedSpace.isUnit_res_basicOpen a
  have h1 : (1 : Γ(X, V.1)) ∈ I.sections V.1 := by
    rw [I.sections_eq_ideal V]
    exact (I.ideal V).eq_top_of_isUnit_mem ha_mem hunit ▸ Submodule.mem_top
  intro y
  let O_X : X.Modules := SheafOfModules.unit X.ringCatSheaf
  obtain ⟨W, hxW, r, rfl⟩ := O_X.presheaf.exists_germ_eq y
  have hxWV : x ∈ W ⊓ V.1 := Opens.mem_inf.mpr ⟨hxW, hxa⟩
  let iW : W ⊓ V.1 ⟶ W := homOfLE inf_le_left
  let iV : W ⊓ V.1 ⟶ V.1 := homOfLE inf_le_right
  let r' : Γ(X, W ⊓ V.1) := X.presheaf.map iW.op r
  let s1 : Γ(I.sheaf, W ⊓ V.1) := r' • I.sheaf.presheaf.map iV.op (I.sectionMk 1 h1)
  refine ⟨I.sheaf.presheaf.germ (W ⊓ V.1) x hxWV s1, ?_⟩
  refine (Scheme.Modules.stalkMap_germ I.sheafι (W ⊓ V.1) x hxWV s1).trans ?_
  have happ : Scheme.Modules.Hom.app I.sheafι (W ⊓ V.1) s1 = r' := by
    rw [Scheme.Modules.Hom.app_smul I.sheafι r', Scheme.IdealSheafData.sheafι_app_map,
      Scheme.IdealSheafData.sheafι_app_sectionMk, map_one]
    change r' * 1 = r'; exact mul_one r'
  rw [happ]
  exact O_X.presheaf.germ_res_apply iW x hxWV r

private lemma isGloballyGeneratedOn_npow_le_of_le {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    (M : X.Modules) {a b : ℕ} (hab : a ≤ b)
    (h : (M ⊗ (hD.toInvertibleSheaf.npow b).obj).IsGloballyGeneratedOn I.divisorComplOpen) :
    (M ⊗ (hD.toInvertibleSheaf.npow a).obj).IsGloballyGeneratedOn I.divisorComplOpen := by
  have hstep (k : ℕ)
      (hk : (M ⊗ (hD.toInvertibleSheaf.npow (k + 1)).obj).IsGloballyGeneratedOn
        I.divisorComplOpen) :
      (M ⊗ (hD.toInvertibleSheaf.npow k).obj).IsGloballyGeneratedOn I.divisorComplOpen := by
    let eSucc : (hD.toInvertibleSheaf.npow (k + 1)).obj ≅
        (hD.toInvertibleSheaf.npow k).obj ⊗ I.sheaf :=
      eqToIso (congrArg (·.obj) (hD.toInvertibleSheaf.npow_succ k)) ≪≫
        InvertibleSheaf.tensorProductObjIso (hD.toInvertibleSheaf.npow k) hD.toInvertibleSheaf ≪≫
        whiskerLeftIso _ (eqToIso hD.toInvertibleSheaf_obj)
    let step : (hD.toInvertibleSheaf.npow (k + 1)).obj ⟶ (hD.toInvertibleSheaf.npow k).obj :=
      eSucc.hom ≫ ((hD.toInvertibleSheaf.npow k).obj ◁ I.sheafι) ≫ (ρ_ _).hom
    have hsurj : ∀ x ∈ I.divisorComplOpen, Function.Surjective (Scheme.Modules.stalkMap step x) :=
      fun x hx ↦ stalkMap_surjective_comp eSucc.hom _ (stalkMap_surjective_of_epi eSucc.hom x)
        (stalkMap_surjective_comp _ (ρ_ _).hom
          (stalkMap_surjective_whiskerLeft I.sheafι
            (fun _ hy ↦ stalkMap_surjective_sheafι_of_mem_divisorComplOpen hy) x hx)
          (stalkMap_surjective_of_epi (ρ_ _).hom x))
    exact of_stalkMap_surjective_on (M ◁ step) (stalkMap_surjective_whiskerLeft step hsurj) hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simpa using h
  | succ d ih => exact ih (hstep (a + d) h)

/-- When `D = 0` (`I = ⊤`), `(φ, D)`-ampleness coincides with Hartshorne `p`-ampleness. -/
theorem isFrobeniusDivisorAmple_top_iff_isPAmple {E : FiniteLocallyFreeSheaf X} :
    IsFrobeniusDivisorAmple p hX (Scheme.IdealSheafData.isEffectiveCartier_top X) E ↔
      IsPAmple p hX E := by
  have htriv (n : ℕ) :
      Nonempty (((Scheme.IdealSheafData.isEffectiveCartier_top X).toInvertibleSheaf.npow n).obj ≅
        𝟙_ X.Modules) := by
    have hmk : LineBundleClass.mk
        ((Scheme.IdealSheafData.isEffectiveCartier_top X).toInvertibleSheaf.npow n) =
        LineBundleClass.mk (InvertibleSheaf.trivial X) := by
      rw [InvertibleSheaf.mk_npow, LineBundleClass.mk_toInvertibleSheaf_top, one_pow,
        LineBundleClass.mk_trivial]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    exact ⟨e ≪≫ InvertibleSheaf.trivialObjIsoUnit X⟩
  constructor
  · intro h F
    obtain ⟨r₀, hr₀⟩ := h F
    refine ⟨r₀, fun r hr ↦ ?_⟩
    obtain ⟨n, _, hgg⟩ := hr₀ r hr
    rw [Scheme.IdealSheafData.divisorComplOpen_top] at hgg
    obtain ⟨et⟩ := htriv n
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (whiskerLeftIso _ et ≪≫ ρ_ _) ⊤).mp hgg
  · intro h F
    obtain ⟨r₀, hr₀⟩ := h F
    refine ⟨r₀, fun r hr ↦ ⟨1, Nat.one_pos, ?_⟩⟩
    rw [Scheme.IdealSheafData.divisorComplOpen_top]
    obtain ⟨et⟩ := htriv 1
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (whiskerLeftIso _ et ≪≫ ρ_ _) ⊤).mpr (hr₀ r hr)

/-- Scaling the effective Cartier divisor `D` by any positive integer `m ≥ 1` preserves
`(φ, D)`-ampleness. -/
theorem isFrobeniusDivisorAmple_pow_iff {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {m : ℕ} (hm : 0 < m) (hDm : (I ^ m).IsEffectiveCartier)
    {E : FiniteLocallyFreeSheaf X} :
    IsFrobeniusDivisorAmple p hX hDm E ↔ IsFrobeniusDivisorAmple p hX hD E := by
  have hcongr : LineBundleClass.mk hDm.toInvertibleSheaf =
      LineBundleClass.mk hD.toInvertibleSheaf ^ m :=
    (LineBundleClass.mk_toInvertibleSheaf_congr hDm (TauCeti.isEffectiveCartier_pow hD m) rfl).trans
      (LineBundleClass.mk_toInvertibleSheaf_pow hD m)
  have hmk (k : ℕ) : LineBundleClass.mk (hDm.toInvertibleSheaf.npow k) =
      LineBundleClass.mk (hD.toInvertibleSheaf.npow (m * k)) := by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, hcongr, ← pow_mul]
  constructor
  · intro h F
    obtain ⟨r₀, hr₀⟩ := h F
    refine ⟨r₀, fun r hr ↦ ?_⟩
    obtain ⟨k, hk, hgg⟩ := hr₀ r hr
    rw [I.divisorComplOpen_pow hm] at hgg
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hmk k)
    exact ⟨m * k, Nat.mul_pos hm hk,
      (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (whiskerLeftIso _ e)
        I.divisorComplOpen).mp hgg⟩
  · intro h F
    let L_mD := (InvertibleSheaf.toFiniteLocallyFree X).obj hDm.toInvertibleSheaf
    obtain ⟨r₀, hr₀⟩ := h (F ⊗ L_mD)
    refine ⟨r₀, fun r hr ↦ ?_⟩
    obtain ⟨n, _, hgg⟩ := hr₀ r hr
    have hmk' : LineBundleClass.mk (InvertibleSheaf.tensorProduct hDm.toInvertibleSheaf
        (hD.toInvertibleSheaf.npow n)) =
        LineBundleClass.mk (hD.toInvertibleSheaf.npow (m + n)) := by
      rw [LineBundleClass.mk_tensorProduct, hcongr, InvertibleSheaf.mk_npow,
        InvertibleSheaf.mk_npow, ← pow_add]
    obtain ⟨e1⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk'
    have hiso : (((frobeniusTwist p hX r E).obj ⊗ (F ⊗ L_mD).obj) ⊗
        (hD.toInvertibleSheaf.npow n).obj) ≅
        ((frobeniusTwist p hX r E).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow (m + n)).obj :=
      whiskerRightIso (α_ _ F.obj hDm.toInvertibleSheaf.obj).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ e1)
    have hgg_mn := (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso hiso I.divisorComplOpen).mp hgg
    have hgg_m := isGloballyGeneratedOn_npow_le_of_le hD ((frobeniusTwist p hX r E).obj ⊗ F.obj)
      (Nat.le_add_right m n) hgg_mn
    obtain ⟨e2⟩ := LineBundleClass.mk_eq_mk_iff.mp (hmk 1)
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [I.divisorComplOpen_pow hm]
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (whiskerLeftIso _ e2.symm) I.divisorComplOpen).mp (by simpa [mul_one] using hgg_m)

/-- Direct sums of `(φ, D)`-ample bundles are `(φ, D)`-ample. -/
theorem IsFrobeniusDivisorAmple.biprod {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {E₁ E₂ : FiniteLocallyFreeSheaf X}
    (h₁ : IsFrobeniusDivisorAmple p hX hD E₁) (h₂ : IsFrobeniusDivisorAmple p hX hD E₂) :
    IsFrobeniusDivisorAmple p hX hD (E₁ ⊞ E₂) := by
  intro F
  obtain ⟨r₁, hr₁⟩ := h₁ F
  obtain ⟨r₂, hr₂⟩ := h₂ F
  refine ⟨max r₁ r₂, fun r hr ↦ ?_⟩
  obtain ⟨n₁, hn₁, hgg₁⟩ := hr₁ r (le_trans (le_max_left _ _) hr)
  obtain ⟨n₂, hn₂, hgg₂⟩ := hr₂ r (le_trans (le_max_right _ _) hr)
  let n := min n₁ n₂
  have h1 := isGloballyGeneratedOn_npow_le_of_le hD ((frobeniusTwist p hX r E₁).obj ⊗ F.obj)
    (min_le_left n₁ n₂) hgg₁
  have h2 := isGloballyGeneratedOn_npow_le_of_le hD ((frobeniusTwist p hX r E₂).obj ⊗ F.obj)
    (min_le_right n₁ n₂) hgg₂
  let M := F.obj ⊗ (hD.toInvertibleSheaf.npow n).obj
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X))
  let eBip : ((frobeniusTwist p hX r (E₁ ⊞ E₂)).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow n).obj ≅
      (((frobeniusTwist p hX r E₁).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow n).obj) ⊞
        (((frobeniusTwist p hX r E₂).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow n).obj) :=
    α_ _ F.obj _ ≪≫
      whiskerRightIso (objIso (frobeniusTwistBiprodIso p hX r E₁ E₂) ≪≫
        (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod
          (frobeniusTwist p hX r E₁) (frobeniusTwist p hX r E₂)) M ≪≫
      tensorRightBiprodIso _ _ M ≪≫
      biprod.mapIso (α_ _ F.obj _).symm (α_ _ F.obj _).symm
  exact ⟨n, lt_min hn₁ hn₂,
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso eBip I.divisorComplOpen).mpr
      (Scheme.Modules.IsGloballyGeneratedOn.biprod h1 h2)⟩

/-- Quotients of `(φ, D)`-ample bundles are `(φ, D)`-ample. -/
theorem IsFrobeniusDivisorAmple.of_epi {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {E G : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ G.obj) [Epi φ]
    (hE : IsFrobeniusDivisorAmple p hX hD E) : IsFrobeniusDivisorAmple p hX hD G := by
  intro F
  obtain ⟨r₀, hr₀⟩ := hE F
  refine ⟨r₀, fun r hr ↦ ?_⟩
  obtain ⟨n, hn, hgg⟩ := hr₀ r hr
  have hEpi := epi_frobeniusTwistMapObj p hX r φ
  let ψ₁ : (frobeniusTwist p hX r E).obj ⊗ F.obj ⟶ (frobeniusTwist p hX r G).obj ⊗ F.obj :=
    frobeniusTwistMapObj p hX r φ ▷ F.obj
  have hψ₁ : Epi ψ₁ := Functor.map_epi (tensorRight F.obj) (frobeniusTwistMapObj p hX r φ)
  let ψ : ((frobeniusTwist p hX r E).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow n).obj ⟶
      ((frobeniusTwist p hX r G).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow n).obj :=
    ψ₁ ▷ (hD.toInvertibleSheaf.npow n).obj
  have hψ : Epi ψ := Functor.map_epi (tensorRight (hD.toInvertibleSheaf.npow n).obj) ψ₁
  exact ⟨n, hn, @Scheme.Modules.IsGloballyGeneratedOn.of_epi X _ _ I.divisorComplOpen ψ hψ hgg⟩

/-- Tensoring a `(φ, D)`-ample bundle on a compact scheme with a finite locally free sheaf globally
generated over `X \ supp(D)` remains `(φ, D)`-ample. -/
theorem IsFrobeniusDivisorAmple.tensor_of_isGloballyGeneratedOn [CompactSpace X]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) {E G : FiniteLocallyFreeSheaf X}
    (hE : IsFrobeniusDivisorAmple p hX hD E)
    (hG : G.obj.IsGloballyGeneratedOn I.divisorComplOpen) :
    IsFrobeniusDivisorAmple p hX hD (E ⊗ G) := by
  let U : X.Opens := I.divisorComplOpen
  obtain ⟨m, ψ, hψ⟩ :=
    Scheme.Modules.exists_fin_free_stalkMap_surjective_on G.obj hD.isCompact_divisorComplOpen hG
  intro F
  obtain ⟨r₀, hr₀⟩ := hE F
  refine ⟨r₀, fun r hr ↦ ?_⟩
  obtain ⟨n, hn, hgg⟩ := hr₀ r hr
  let f := X.iterateFrobenius p hX r
  have hU_pre : f ⁻¹ᵁ U = U := by ext x; simp [U, f]
  let φ : (free X (ULift.{u} (Fin m))).obj ⟶ (frobeniusTwist p hX r G).obj :=
    (objIso (pullbackFreeIso f (ULift.{u} (Fin m)))).inv ≫
      eqToHom (pullback_obj_obj f (free X (ULift.{u} (Fin m)))) ≫
      (Scheme.Modules.pullback f).map ψ ≫
      eqToHom (frobeniusTwist_obj p hX r G).symm
  have hφ_surj : ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap φ x) := fun x hx ↦
    stalkMap_surjective_comp _ _ (stalkMap_surjective_of_epi _ x)
      (stalkMap_surjective_comp _ _ (stalkMap_surjective_of_epi _ x)
        (stalkMap_surjective_comp _ _ (stalkMap_surjective_pullback f ψ hψ x (hU_pre.symm ▸ hx))
          (stalkMap_surjective_of_epi _ x)))
  let FD : FiniteLocallyFreeSheaf X :=
    F ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj (hD.toInvertibleSheaf.npow n)
  have hgg' : ((frobeniusTwist p hX r E).obj ⊗ FD.obj).IsGloballyGeneratedOn U :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (α_ _ F.obj _) U).mp hgg
  have hres := isGloballyGeneratedOn_frobeniusTwistTensor_of_free_surjective p hX φ hφ_surj hgg'
  exact ⟨n, hn, (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (α_ _ F.obj _).symm U).mp hres⟩

/-- Tensoring a `(φ, D)`-ample bundle on a compact scheme with a globally generated finite locally
free sheaf on `⊤` remains `(φ, D)`-ample. -/
theorem IsFrobeniusDivisorAmple.tensor_of_isGloballyGeneratedOn_top [CompactSpace X]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) {E G : FiniteLocallyFreeSheaf X}
    (hE : IsFrobeniusDivisorAmple p hX hD E) (hG : G.obj.IsGloballyGeneratedOn ⊤) :
    IsFrobeniusDivisorAmple p hX hD (E ⊗ G) :=
  hE.tensor_of_isGloballyGeneratedOn p hX hD (hG.mono le_top)

/-- Tensor product of two `(φ, D)`-ample bundles on a compact scheme is `(φ, D)`-ample. -/
theorem IsFrobeniusDivisorAmple.tensor [CompactSpace X] {I : X.IdealSheafData}
    (hD : I.IsEffectiveCartier) {E₁ E₂ : FiniteLocallyFreeSheaf X}
    (h₁ : IsFrobeniusDivisorAmple p hX hD E₁) (h₂ : IsFrobeniusDivisorAmple p hX hD E₂) :
    IsFrobeniusDivisorAmple p hX hD (E₁ ⊗ E₂) := by
  let U : X.Opens := I.divisorComplOpen
  obtain ⟨r₂, hr₂⟩ := h₂ (𝟙_ (FiniteLocallyFreeSheaf X))
  obtain ⟨n₂, _, hgg₂⟩ := hr₂ r₂ le_rfl
  let D₂ := (InvertibleSheaf.toFiniteLocallyFree X).obj (hD.toInvertibleSheaf.npow n₂)
  have hgg₂' : (frobeniusTwist p hX r₂ E₂ ⊗ D₂).obj.IsGloballyGeneratedOn U :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso (whiskerRightIso (ρ_ _) _) U).mp hgg₂
  obtain ⟨m, ψ, hψ⟩ := Scheme.Modules.exists_fin_free_stalkMap_surjective_on
    (frobeniusTwist p hX r₂ E₂ ⊗ D₂).obj hD.isCompact_divisorComplOpen hgg₂'
  intro F
  obtain ⟨r₁, hr₁⟩ := h₁ F
  refine ⟨max r₁ r₂, fun r hr ↦ ?_⟩
  obtain ⟨n₁, hn₁, hgg₁⟩ := hr₁ r (le_trans (le_max_left _ _) hr)
  let d := r - r₂
  have hrs : d + r₂ = r := Nat.sub_add_cancel (le_trans (le_max_right _ _) hr)
  let f := X.iterateFrobenius p hX d
  have hU_pre : f ⁻¹ᵁ U = U := by ext x; simp [U, f]
  have hmk_pow : LineBundleClass.mk ((hD.toInvertibleSheaf.npow n₂).npow (p ^ d)) =
      LineBundleClass.mk (hD.toInvertibleSheaf.npow (n₂ * p ^ d)) := by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul]
  obtain ⟨eDpow⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_pow
  let eTwist₂ : (Scheme.Modules.pullback f).obj (frobeniusTwist p hX r₂ E₂ ⊗ D₂).obj ≅
      (frobeniusTwist p hX r E₂).obj ⊗ (hD.toInvertibleSheaf.npow (n₂ * p ^ d)).obj :=
    eqToIso (frobeniusTwist_obj p hX d (frobeniusTwist p hX r₂ E₂ ⊗ D₂)).symm ≪≫
      objIso (frobeniusTwistTensorIso p hX d (frobeniusTwist p hX r₂ E₂) D₂) ≪≫
      tensorIso (objIso ((frobeniusTwistAddIso p hX d r₂ E₂).symm ≪≫
          eqToIso (congrArg (fun k ↦ frobeniusTwist p hX k E₂) hrs)))
        (objIso (frobeniusTwistInvertibleIso p hX d (hD.toInvertibleSheaf.npow n₂)) ≪≫ eDpow)
  let φ : (free X (ULift.{u} (Fin m))).obj ⟶
      (frobeniusTwist p hX r E₂).obj ⊗ (hD.toInvertibleSheaf.npow (n₂ * p ^ d)).obj :=
    (objIso (pullbackFreeIso f (ULift.{u} (Fin m)))).inv ≫
      eqToHom (pullback_obj_obj f (free X (ULift.{u} (Fin m)))) ≫
      (Scheme.Modules.pullback f).map ψ ≫ eTwist₂.hom
  have hφ_surj : ∀ x ∈ U, Function.Surjective (Scheme.Modules.stalkMap φ x) := fun x hx ↦
    stalkMap_surjective_comp _ _ (stalkMap_surjective_of_epi _ x)
      (stalkMap_surjective_comp _ _ (stalkMap_surjective_of_epi _ x)
        (stalkMap_surjective_comp _ _ (stalkMap_surjective_pullback f ψ hψ x (hU_pre.symm ▸ hx))
          (stalkMap_surjective_of_epi eTwist₂.hom x)))
  let A := ((frobeniusTwist p hX r E₁).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow n₁).obj
  have hfree : ((free X (ULift.{u} (Fin m))).obj ⊗ A).IsGloballyGeneratedOn U :=
    (Scheme.Modules.isGloballyGeneratedOn_free (ULift.{u} (Fin m)) U).tensor hgg₁
  have hten :=
    of_stalkMap_surjective_on (φ ▷ A) (stalkMap_surjective_whiskerRight A φ hφ_surj) hfree
  let n := n₁ + n₂ * p ^ d
  have hmk_sum : LineBundleClass.mk (InvertibleSheaf.tensorProduct
      (hD.toInvertibleSheaf.npow (n₂ * p ^ d)) (hD.toInvertibleSheaf.npow n₁)) =
      LineBundleClass.mk (hD.toInvertibleSheaf.npow n) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, ← pow_add, add_comm]
  obtain ⟨eSum⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_sum
  let M₁ := (frobeniusTwist p hX r E₁).obj
  let M₂ := (frobeniusTwist p hX r E₂).obj
  let N₁ := (hD.toInvertibleSheaf.npow n₁).obj
  let N₂ := (hD.toInvertibleSheaf.npow (n₂ * p ^ d)).obj
  have eRearr : (M₂ ⊗ N₂) ⊗ ((M₁ ⊗ F.obj) ⊗ N₁) ≅
      ((frobeniusTwist p hX r (E₁ ⊗ E₂)).obj ⊗ F.obj) ⊗ (hD.toInvertibleSheaf.npow n).obj :=
    α_ M₂ N₂ ((M₁ ⊗ F.obj) ⊗ N₁) ≪≫
      whiskerLeftIso M₂ ((α_ N₂ (M₁ ⊗ F.obj) N₁).symm ≪≫
        whiskerRightIso (β_ N₂ (M₁ ⊗ F.obj)) N₁ ≪≫
        α_ (M₁ ⊗ F.obj) N₂ N₁ ≪≫
        whiskerLeftIso (M₁ ⊗ F.obj) ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eSum)) ≪≫
      (α_ M₂ (M₁ ⊗ F.obj) _).symm ≪≫
      whiskerRightIso ((α_ M₂ M₁ F.obj).symm ≪≫
        whiskerRightIso (β_ M₂ M₁ ≪≫ objIso (frobeniusTwistTensorIso p hX r E₁ E₂).symm) F.obj) _
  exact ⟨n, Nat.add_pos_left hn₁ _,
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso eRearr U).mp hten⟩

/-- Every positive tensor power `E^{⊗ k}` (`k ≥ 1`) of a `(φ, D)`-ample bundle on a compact scheme
is `(φ, D)`-ample. -/
theorem IsFrobeniusDivisorAmple.tensorPow [CompactSpace X] {I : X.IdealSheafData}
    (hD : I.IsEffectiveCartier) {E : FiniteLocallyFreeSheaf X}
    (hE : IsFrobeniusDivisorAmple p hX hD E) :
    ∀ k : ℕ, 0 < k → IsFrobeniusDivisorAmple p hX hD (TauCeti.tensorPow E k)
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => (isFrobeniusDivisorAmple_iff_of_iso p hX hD (ObjectProperty.isoMk _ (ρ_ E.obj))).mpr hE
  | k + 2, _ => hE.tensor p hX hD (IsFrobeniusDivisorAmple.tensorPow hD hE (k + 1) (Nat.succ_pos _))

/-- Every positive symmetric power `Sym^k E` (`k ≥ 1`) of a `(φ, D)`-ample bundle on a compact
scheme is `(φ, D)`-ample. -/
theorem IsFrobeniusDivisorAmple.symmetricPower [CompactSpace X] {I : X.IdealSheafData}
    (hD : I.IsEffectiveCartier) {E : FiniteLocallyFreeSheaf X}
    (hE : IsFrobeniusDivisorAmple p hX hD E) {k : ℕ} (hk : 0 < k) :
    IsFrobeniusDivisorAmple p hX hD ((symmetricPower X k).obj E) := by
  obtain ⟨φ, hφ⟩ := exists_epi_tensorPow_to_symmetricPower E k hk
  exact (hE.tensorPow p hX hD k hk).of_epi p hX hD φ

/-- Pullback of `(φ, D)`-ampleness along an affine morphism `f : Y ⟶ X` from a compact scheme `Y`
over a scheme `X` admitting an ample invertible sheaf `A`. -/
theorem IsFrobeniusDivisorAmple.pullback (f : Y ⟶ X) [IsAffineHom f] [CompactSpace Y]
    (hY : (p : Γ(Y, ⊤)) = 0) {A : InvertibleSheaf X} (hA : A.IsAmple)
    {IX : X.IdealSheafData} (hDX : IX.IsEffectiveCartier)
    {IY : Y.IdealSheafData} (hDY : IY.IsEffectiveCartier)
    (eD : (InvertibleSheaf.pullback f).obj hDX.toInvertibleSheaf ≅ hDY.toInvertibleSheaf)
    (hcompl : IY.divisorComplOpen ≤ f ⁻¹ᵁ IX.divisorComplOpen)
    {E : FiniteLocallyFreeSheaf X} (hE : IsFrobeniusDivisorAmple p hX hDX E) :
    IsFrobeniusDivisorAmple p hY hDY ((FiniteLocallyFreeSheaf.pullback f).obj E) := by
  let AY : InvertibleSheaf Y := (InvertibleSheaf.pullback f).obj A
  have hAY : AY.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hA).pullback_of_isAffineHom f
  intro G
  obtain ⟨m, _, hm_gen⟩ := hAY.exists_forall_ge_isGloballyGeneratedOn_tensor_npow G.obj
  let GAm : FiniteLocallyFreeSheaf Y := G ⊗ (InvertibleSheaf.toFiniteLocallyFree Y).obj (AY.npow m)
  have hGAm : GAm.obj.IsGloballyGeneratedOn ⊤ := hm_gen m le_rfl
  obtain ⟨N, ψ, hψ_surj⟩ :=
    Scheme.Modules.exists_fin_free_stalkMap_surjective_on GAm.obj isCompact_univ hGAm
  have hψ : Epi ψ :=
    (Scheme.Modules.epi_iff_forall_surjective_stalkMap ψ).mpr fun y ↦ hψ_surj y (Opens.mem_top y)
  let B : InvertibleSheaf X := InvertibleSheaf.dual (A.npow m)
  let FX : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj B
  obtain ⟨r₀, hr₀⟩ := hE FX
  refine ⟨r₀, fun r hr ↦ ?_⟩
  obtain ⟨n, hn, hgg⟩ := hr₀ r hr
  let UY : Y.Opens := IY.divisorComplOpen
  have hgg_pb := (hgg.pullback f).mono hcompl
  let BY : InvertibleSheaf Y := (InvertibleSheaf.pullback f).obj B
  have hmk_Dn : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj
      (hDX.toInvertibleSheaf.npow n)) = LineBundleClass.mk (hDY.toInvertibleSheaf.npow n) := by
    rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(ObjectProperty.ι (SheafOfModules.isInvertible Y)).mapIso eD⟩]
  obtain ⟨eDn⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_Dn
  let ErY := (frobeniusTwist p hY r ((FiniteLocallyFreeSheaf.pullback f).obj E)).obj
  let DYn := (hDY.toInvertibleSheaf.npow n).obj
  have ePb : (Scheme.Modules.pullback f).obj
      (((frobeniusTwist p hX r E).obj ⊗ FX.obj) ⊗ (hDX.toInvertibleSheaf.npow n).obj) ≅
      (ErY ⊗ BY.obj) ⊗ DYn :=
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) _ _) ≪≫
      tensorIso (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) _ _) ≪≫
        tensorIso (eqToIso (pullback_obj_obj f _).symm ≪≫
            objIso (frobeniusTwistPullbackIso p hX f hY r E).symm)
          (eqToIso (InvertibleSheaf.pullback_obj_obj f B).symm))
        (eqToIso (InvertibleSheaf.pullback_obj_obj f _).symm ≪≫ eDn)
  have hgg_base : ((ErY ⊗ BY.obj) ⊗ DYn).IsGloballyGeneratedOn UY :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso ePb UY).mp hgg_pb
  have hfree : ((free Y (ULift.{u} (Fin N))).obj ⊗ ((ErY ⊗ BY.obj) ⊗ DYn)).IsGloballyGeneratedOn
      UY :=
    (Scheme.Modules.isGloballyGeneratedOn_free (ULift.{u} (Fin N)) UY).tensor hgg_base
  have hten : (GAm.obj ⊗ ((ErY ⊗ BY.obj) ⊗ DYn)).IsGloballyGeneratedOn UY :=
    @Scheme.Modules.IsGloballyGeneratedOn.of_epi Y _ _ UY (ψ ▷ _)
      (Functor.map_epi (tensorRight _) ψ) hfree
  have hmk_cancel : LineBundleClass.mk (InvertibleSheaf.tensorProduct (AY.npow m) BY) =
      LineBundleClass.mk (InvertibleSheaf.trivial Y) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, InvertibleSheaf.mk_npow,
      ← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply, map_inv, map_pow,
      mul_inv_cancel, LineBundleClass.mk_trivial]
  obtain ⟨eCancel⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_cancel
  let eTriv : (AY.npow m).obj ⊗ BY.obj ≅ 𝟙_ Y.Modules :=
    (InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eCancel ≪≫
      InvertibleSheaf.trivialObjIsoUnit Y
  have eFinal : (G.obj ⊗ (AY.npow m).obj) ⊗ ((ErY ⊗ BY.obj) ⊗ DYn) ≅ (ErY ⊗ G.obj) ⊗ DYn :=
    (α_ _ (ErY ⊗ BY.obj) DYn).symm ≪≫
      whiskerRightIso (α_ G.obj (AY.npow m).obj (ErY ⊗ BY.obj) ≪≫
        whiskerLeftIso G.obj ((α_ (AY.npow m).obj ErY BY.obj).symm ≪≫
          whiskerRightIso (β_ (AY.npow m).obj ErY) BY.obj ≪≫
          α_ ErY (AY.npow m).obj BY.obj ≪≫
          whiskerLeftIso ErY eTriv ≪≫ ρ_ ErY) ≪≫
        β_ G.obj ErY) DYn
  exact ⟨n, hn, (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso eFinal UY).mp hten⟩

/-- **Line-bundle ampleness criterion for `(φ, D)`-ampleness**: if `L^{⊗ n₀}(-D)` is ample for
some `n₀ ≥ 1`, then `L` is `(φ, D)`-ample. -/
theorem isFrobeniusDivisorAmple_of_exists_npow_tensor_isAmple
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) (L : InvertibleSheaf X)
    (hamp : ∃ n₀ : ℕ, 0 < n₀ ∧
      (InvertibleSheaf.tensorProduct (L.npow n₀) hD.toInvertibleSheaf).IsAmple) :
    IsFrobeniusDivisorAmple p hX hD ((InvertibleSheaf.toFiniteLocallyFree X).obj L) := by
  obtain ⟨n₀, hn₀, hA⟩ := hamp
  let A := InvertibleSheaf.tensorProduct (L.npow n₀) hD.toInvertibleSheaf
  intro F
  let FL (k : Fin n₀) : FiniteLocallyFreeSheaf X :=
    F ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj (L.npow k.1)
  have hstep (k : Fin n₀) : ∃ m : ℕ, 0 < m ∧ ∀ q : ℕ, m ≤ q →
      ((FL k).obj ⊗ (A.npow q).obj).IsGloballyGeneratedOn ⊤ :=
    hA.exists_forall_ge_isGloballyGeneratedOn_tensor_npow (FL k).obj
  choose mk _ hmk using hstep
  let M : ℕ := (Finset.univ.sup mk) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  refine ⟨n₀ * M, fun r hr ↦ ?_⟩
  have hpr_ge : n₀ * M ≤ p ^ r :=
    hr.trans (Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt))
  let q := p ^ r / n₀
  let k := p ^ r % n₀
  have hq_ge : M ≤ q := (Nat.le_div_iff_mul_le hn₀).mpr (by simpa [mul_comm] using hpr_ge)
  have hk_lt : k < n₀ := Nat.mod_lt _ hn₀
  have hpr_eq : n₀ * q + k = p ^ r := Nat.div_add_mod (p ^ r) n₀
  let k' : Fin n₀ := ⟨k, hk_lt⟩
  have hq_ge_mk : mk k' ≤ q :=
    (Finset.le_sup (f := mk) (Finset.mem_univ k')).trans ((Nat.le_succ _).trans hq_ge)
  have hggA := (hmk k' q hq_ge_mk).mono (le_top : I.divisorComplOpen ≤ ⊤)
  have hk'_val : k'.1 = k := rfl
  have hpic : LineBundleClass.mk (InvertibleSheaf.tensorProduct (L.npow k'.1) (A.npow q)) =
      LineBundleClass.mk (InvertibleSheaf.tensorProduct (L.npow (p ^ r))
        (hD.toInvertibleSheaf.npow q)) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, mul_pow, ← pow_mul,
      ← mul_assoc, mul_comm (LineBundleClass.mk L ^ k'.1), ← pow_add, hk'_val, hpr_eq]
  obtain ⟨ePic⟩ := LineBundleClass.mk_eq_mk_iff.mp hpic
  have hiso : (F.obj ⊗ (L.npow k'.1).obj) ⊗ (A.npow q).obj ≅
      ((frobeniusTwist p hX r ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).obj ⊗ F.obj) ⊗
        (hD.toInvertibleSheaf.npow q).obj :=
    α_ F.obj _ _ ≪≫
      whiskerLeftIso F.obj ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ ePic ≪≫
        InvertibleSheaf.tensorProductObjIso _ _) ≪≫
      (α_ F.obj _ _).symm ≪≫
      whiskerRightIso (β_ F.obj _ ≪≫
        whiskerRightIso (objIso (frobeniusTwistInvertibleIso p hX r L).symm) F.obj) _
  exact ⟨q, lt_of_lt_of_le hM_pos hq_ge,
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso hiso I.divisorComplOpen).mp hggA⟩

/-- **Curve quotient degree nonnegativity for `(φ, D)`-ample bundles**: if `E` is `(φ, D)`-ample
and `γ : C ⟶ X` is a smooth proper `k`-curve meeting `X \ supp(D)`, then every invertible quotient
of `γ^* E` has nonnegative Euler-characteristic degree. -/
theorem IsFrobeniusDivisorAmple.curve_eulerDegree_nonneg (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {E : FiniteLocallyFreeSheaf X} (hE : IsFrobeniusDivisorAmple p hX hD E)
    (γ : C ⟶ X) {c : C} (hc : γ.base c ∈ I.divisorComplOpen)
    (L : InvertibleSheaf C) (φ : ((FiniteLocallyFreeSheaf.pullback γ).obj E).obj ⟶ L.obj)
    [hφ : Epi φ] :
    0 ≤ L.eulerDegree k := by
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  let T := ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).obj
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k T 0
  have : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth k T 1
  obtain ⟨r₀, hr₀⟩ := hE (𝟙_ (FiniteLocallyFreeSheaf X))
  obtain ⟨n, _, hgg⟩ := hr₀ r₀ le_rfl
  have hgg₀ : ((frobeniusTwist p hX r₀ E).obj ⊗
      (hD.toInvertibleSheaf.npow n).obj).IsGloballyGeneratedOn I.divisorComplOpen :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (whiskerRightIso (ρ_ _) _) I.divisorComplOpen).mp hgg
  have hC : (p : Γ(C, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom γ hX
  have hgg_pb : ((Scheme.Modules.pullback γ).obj ((frobeniusTwist p hX r₀ E).obj ⊗
      (hD.toInvertibleSheaf.npow n).obj)).IsGloballyGeneratedOn (γ ⁻¹ᵁ I.divisorComplOpen) :=
    hgg₀.pullback γ
  let DC : InvertibleSheaf C := (InvertibleSheaf.pullback γ).obj hD.toInvertibleSheaf
  let M : InvertibleSheaf C := InvertibleSheaf.tensorProduct (L.npow (p ^ r₀)) (DC.npow n)
  have hmk_DC : LineBundleClass.mk ((InvertibleSheaf.pullback γ).obj
      (hD.toInvertibleSheaf.npow n)) = LineBundleClass.mk (DC.npow n) := by
    rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk]
  obtain ⟨eDC⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_DC
  have hgg_C : ((frobeniusTwist p hC r₀ ((FiniteLocallyFreeSheaf.pullback γ).obj E)).obj ⊗
      (DC.npow n).obj).IsGloballyGeneratedOn (γ ⁻¹ᵁ I.divisorComplOpen) := by
    let e := asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback γ)
        (frobeniusTwist p hX r₀ E).obj (hD.toInvertibleSheaf.npow n).obj) ≪≫
      tensorIso (eqToIso (pullback_obj_obj γ _).symm ≪≫
          objIso (frobeniusTwistPullbackIso p hX γ hC r₀ E).symm)
        (eqToIso (InvertibleSheaf.pullback_obj_obj γ _).symm ≪≫ eDC)
    exact (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso e (γ ⁻¹ᵁ I.divisorComplOpen)).mp hgg_pb
  let φ' : ((FiniteLocallyFreeSheaf.pullback γ).obj E).obj ⟶
      ((InvertibleSheaf.toFiniteLocallyFree C).obj L).obj := φ
  have : Epi φ' := hφ
  let ψ : (frobeniusTwist p hC r₀ ((FiniteLocallyFreeSheaf.pullback γ).obj E)).obj ⟶
      (L.npow (p ^ r₀)).obj :=
    frobeniusTwistMapObj p hC r₀ φ' ≫ (objIso (frobeniusTwistInvertibleIso p hC r₀ L)).hom
  have hψ : Epi ψ := epi_comp' (epi_frobeniusTwistMapObj p hC r₀ φ') inferInstance
  have hggM : M.obj.IsGloballyGeneratedOn (γ ⁻¹ᵁ I.divisorComplOpen) :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso
      (InvertibleSheaf.tensorProductObjIso _ _).symm _).mp
      (@Scheme.Modules.IsGloballyGeneratedOn.of_epi C _ _ (γ ⁻¹ᵁ I.divisorComplOpen)
        (ψ ▷ (DC.npow n).obj) (Functor.map_epi (tensorRight _) ψ) hgg_C)
  have hdegM : 0 ≤ M.eulerDegree k :=
    eulerDegree_nonneg_of_isGloballyGeneratedOn k hggM hc
  let sC : Γ(((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle).obj, ⊤) :=
    γ.pullbackSectionsLE hD.divisorLineBundle.obj ⊤ ⊤ le_top hD.canonicalSection
  have hsC_nv : c ∈
      ((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle).obj.nonvanishingLocus sC := by
    have hloc : ((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle).obj.nonvanishingLocus sC =
        γ ⁻¹ᵁ I.divisorComplOpen := by
      refine (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE γ hD.divisorLineBundle ⊤ ⊤
        le_top hD.canonicalSection).trans ?_
      rw [top_inf_eq, hD.nonvanishingLocus_canonicalSection]
      rfl
    rw [hloc]
    exact hc
  have hsC_ne : sC ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hsC_nv; exact hsC_nv
  have hdeg_posD : 0 ≤ ((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle).eulerDegree k :=
    InvertibleSheaf.eulerDegree_nonneg_of_ne_zero k
      ((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle) sC hsC_ne
  have hdeg_DC : DC.eulerDegree k =
      - ((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle).eulerDegree k := by
    have hmul : LineBundleClass.mk DC *
        LineBundleClass.mk ((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle) = 1 := by
      change LineBundleClass.mk ((InvertibleSheaf.pullback γ).obj hD.toInvertibleSheaf) *
        LineBundleClass.mk ((InvertibleSheaf.pullback γ).obj hD.divisorLineBundle) = 1
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hD.mk_divisorLineBundle,
        ← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply,
        ← map_mul, mul_inv_cancel, map_one]
    have hsum := congrArg (LineBundleClass.eulerDegree k) hmul
    rw [LineBundleClass.eulerDegree_mul_of_smooth k, LineBundleClass.eulerDegree_one,
      LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk] at hsum
    omega
  have hpow_deg (K : InvertibleSheaf C) (m : ℕ) :
      LineBundleClass.eulerDegree k (LineBundleClass.mk K ^ m) = (m : ℤ) * K.eulerDegree k := by
    induction m with
    | zero => rw [pow_zero, LineBundleClass.eulerDegree_one, Nat.cast_zero, zero_mul]
    | succ m ih =>
      rw [pow_succ, LineBundleClass.eulerDegree_mul_of_smooth k, ih, LineBundleClass.eulerDegree_mk]
      push_cast; ring
  have hM_eq : M.eulerDegree k =
      ((p ^ r₀ : ℕ) : ℤ) * L.eulerDegree k + (n : ℤ) * DC.eulerDegree k := by
    rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
      InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      LineBundleClass.eulerDegree_mul_of_smooth k, hpow_deg, hpow_deg]
  rw [hM_eq, hdeg_DC] at hdegM
  have hprod : 0 ≤ ((p ^ r₀ : ℕ) : ℤ) * L.eulerDegree k := by nlinarith
  have hp_pos : (0 : ℤ) < ((p ^ r₀ : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp.out.pos r₀)
  exact nonneg_of_mul_nonneg_right hprod hp_pos

end FrobeniusDivisorAmple

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-! ### Part 4: Witnesses on $\mathbb{P}^1_K$ and $\mathbb{P}^1_{\mathbb{F}_p}$ -/

namespace TauCeti.AlgebraicGeometry.projectiveLine

section CharPWitnesses

variable (K : Type u) [Field K] (p : ℕ) [CharP K p]

/-- On `ℙ¹_K` over a field `K` of characteristic `p`, `(p : Γ(ℙ¹_K, ⊤)) = 0`. -/
theorem natCast_projectiveLine_eq_zero : (p : Γ(projectiveLine K, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom (projectiveLine K ↘ Spec (.of K))
    (Scheme.natCast_spec_eq_zero (CommRingCat.of K))

variable [Fact p.Prime]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 n) inferInstance :
    InvertibleSheaf (projectiveLine K))

/-- On `ℙ¹_K` in characteristic `p`, `𝒪(1)` is `p`-ample. -/
theorem isPAmple_twistingSheaf_one :
    FiniteLocallyFreeSheaf.IsPAmple p (natCast_projectiveLine_eq_zero K p)
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 1)) :=
  InvertibleSheaf.IsAmple.isPAmple p (natCast_projectiveLine_eq_zero K p)
    (InvertibleSheaf.isAmple_iff.mpr (isAmple_twistingSheaf_one K))

/-- On `ℙ¹_K` in characteristic `p`, `𝒪(1)` is `(φ, 0)`-ample. -/
theorem isFrobeniusDivisorAmple_top_twistingSheaf_one :
    FiniteLocallyFreeSheaf.IsFrobeniusDivisorAmple p (natCast_projectiveLine_eq_zero K p)
      (Scheme.IdealSheafData.isEffectiveCartier_top (projectiveLine K))
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 1)) :=
  (FiniteLocallyFreeSheaf.isFrobeniusDivisorAmple_top_iff_isPAmple p
    (natCast_projectiveLine_eq_zero K p)).mpr (isPAmple_twistingSheaf_one K p)

/-- On `ℙ¹_K` in characteristic `p`, `𝒪(0)` is NOT `p`-ample (separating nefness from
`p`-ampleness). -/
theorem not_isPAmple_twistingSheaf_zero :
    ¬ FiniteLocallyFreeSheaf.IsPAmple p (natCast_projectiveLine_eq_zero K p)
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 0)) := by
  intro hpamp
  obtain ⟨r₀, hr₀⟩ := hpamp ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ (-1)))
  have hgg := hr₀ r₀ le_rfl
  obtain ⟨e0⟩ := (nonempty_iso_twistingSheaf_iff K (InvertibleSheaf.trivial (projectiveLine K))
    0).mpr (InvertibleSheaf.eulerDegree_trivial K)
  have hmk : LineBundleClass.mk
      ((InvertibleSheaf.pullback ((projectiveLine K).iterateFrobenius p
        (natCast_projectiveLine_eq_zero K p) r₀)).obj (ℒ 0)) =
      LineBundleClass.mk (InvertibleSheaf.trivial (projectiveLine K)) := by
    rw [← LineBundleClass.pullback_mk,
      FiniteLocallyFreeSheaf.pullback_iterateFrobenius_mk p (natCast_projectiveLine_eq_zero K p) r₀,
      ← LineBundleClass.mk_eq_mk_iff.mpr ⟨e0⟩, LineBundleClass.mk_trivial, one_pow]
  have hmk2 : LineBundleClass.mk (InvertibleSheaf.tensorProduct
      (InvertibleSheaf.trivial (projectiveLine K)) (ℒ (-1))) = LineBundleClass.mk (ℒ (-1)) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_trivial, one_mul]
  obtain ⟨e1⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  obtain ⟨e2⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk2
  have hiso : (FiniteLocallyFreeSheaf.frobeniusTwist p (natCast_projectiveLine_eq_zero K p) r₀
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ 0))).obj ⊗
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ (-1))).obj ≅
      (ℒ (-1)).obj :=
    whiskerRightIso (eqToIso (FiniteLocallyFreeSheaf.frobeniusTwist_obj p
        (natCast_projectiveLine_eq_zero K p) r₀ _) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ (ℒ 0)).symm ≪≫ e1) _ ≪≫
      (InvertibleSheaf.tensorProductObjIso
        (InvertibleSheaf.trivial (projectiveLine K)) (ℒ (-1))).symm ≪≫ e2
  have hgg1 : (ℒ (-1)).obj.IsGloballyGeneratedOn ⊤ :=
    (Scheme.Modules.isGloballyGeneratedOn_iff_of_iso hiso ⊤).mp hgg
  have hdeg := FiniteLocallyFreeSheaf.eulerDegree_nonneg_of_isGloballyGeneratedOn K hgg1
    (Opens.mem_top (genericPoint (projectiveLine K)))
  rw [eulerDegree_twistingSheaf] at hdeg
  omega

/-- On `ℙ¹_K` in characteristic `p`, `𝒪(-1)` is NOT `p`-ample. -/
theorem not_isPAmple_twistingSheaf_neg_one :
    ¬ FiniteLocallyFreeSheaf.IsPAmple p (natCast_projectiveLine_eq_zero K p)
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ (-1))) :=
  fun h ↦ not_isNef_twistingSheaf_neg_one K (h.isNef p (natCast_projectiveLine_eq_zero K p) K)

/-- On `ℙ¹_K` in characteristic `p`, `𝒪(-1)` is NOT `(φ, 0)`-ample. -/
theorem not_isFrobeniusDivisorAmple_top_twistingSheaf_neg_one :
    ¬ FiniteLocallyFreeSheaf.IsFrobeniusDivisorAmple p (natCast_projectiveLine_eq_zero K p)
      (Scheme.IdealSheafData.isEffectiveCartier_top (projectiveLine K))
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj (ℒ (-1))) :=
  fun h ↦ not_isPAmple_twistingSheaf_neg_one K p
    ((FiniteLocallyFreeSheaf.isFrobeniusDivisorAmple_top_iff_isPAmple p
      (natCast_projectiveLine_eq_zero K p)).mp h)

end CharPWitnesses

section ZModWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- On `ℙ¹_{𝔽_p}`, `(p : Γ(ℙ¹_{𝔽_p}, ⊤)) = 0`. -/
theorem natCast_projectiveLine_zmod_eq_zero :
    (p : Γ(projectiveLine (ZMod p), ⊤)) = 0 :=
  natCast_projectiveLine_eq_zero (ZMod p) p

/-- On `ℙ¹_{𝔽_p}`, `𝒪(1)` is `p`-ample. -/
theorem isPAmple_twistingSheaf_one_zmod :
    FiniteLocallyFreeSheaf.IsPAmple p (natCast_projectiveLine_zmod_eq_zero p)
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine (ZMod p))).obj
        (ObjectProperty.FullSubcategory.mk
          (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule (ZMod p) (Fin 2 → ZMod p)) 1)
          inferInstance)) :=
  isPAmple_twistingSheaf_one (ZMod p) p

/-- On `ℙ¹_{𝔽_p}`, `𝒪(1)` is `(φ, 0)`-ample. -/
theorem isFrobeniusDivisorAmple_top_twistingSheaf_one_zmod :
    FiniteLocallyFreeSheaf.IsFrobeniusDivisorAmple p (natCast_projectiveLine_zmod_eq_zero p)
      (Scheme.IdealSheafData.isEffectiveCartier_top (projectiveLine (ZMod p)))
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine (ZMod p))).obj
        (ObjectProperty.FullSubcategory.mk
          (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule (ZMod p) (Fin 2 → ZMod p)) 1)
          inferInstance)) :=
  isFrobeniusDivisorAmple_top_twistingSheaf_one (ZMod p) p

/-- On `ℙ¹_{𝔽_p}`, `𝒪(0)` is NOT `p`-ample. -/
theorem not_isPAmple_twistingSheaf_zero_zmod :
    ¬ FiniteLocallyFreeSheaf.IsPAmple p (natCast_projectiveLine_zmod_eq_zero p)
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine (ZMod p))).obj
        (ObjectProperty.FullSubcategory.mk
          (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule (ZMod p) (Fin 2 → ZMod p)) 0)
          inferInstance)) :=
  not_isPAmple_twistingSheaf_zero (ZMod p) p

/-- On `ℙ¹_{𝔽_p}`, `𝒪(-1)` is NOT `p`-ample. -/
theorem not_isPAmple_twistingSheaf_neg_one_zmod :
    ¬ FiniteLocallyFreeSheaf.IsPAmple p (natCast_projectiveLine_zmod_eq_zero p)
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine (ZMod p))).obj
        (ObjectProperty.FullSubcategory.mk
          (Proj.twistingSheaf
            (SymmetricAlgebra.homogeneousSubmodule (ZMod p) (Fin 2 → ZMod p)) (-1))
          inferInstance)) :=
  not_isPAmple_twistingSheaf_neg_one (ZMod p) p

/-- On `ℙ¹_{𝔽_p}`, `𝒪(-1)` is NOT `(φ, 0)`-ample. -/
theorem not_isFrobeniusDivisorAmple_top_twistingSheaf_neg_one_zmod :
    ¬ FiniteLocallyFreeSheaf.IsFrobeniusDivisorAmple p (natCast_projectiveLine_zmod_eq_zero p)
      (Scheme.IdealSheafData.isEffectiveCartier_top (projectiveLine (ZMod p)))
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine (ZMod p))).obj
        (ObjectProperty.FullSubcategory.mk
          (Proj.twistingSheaf
            (SymmetricAlgebra.homogeneousSubmodule (ZMod p) (Fin 2 → ZMod p)) (-1))
          inferInstance)) :=
  not_isFrobeniusDivisorAmple_top_twistingSheaf_neg_one (ZMod p) p

end ZModWitnesses

end TauCeti.AlgebraicGeometry.projectiveLine

end
