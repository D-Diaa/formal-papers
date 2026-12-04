module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Picard.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Projective Serre Vanishing and Frobenius-Split Cohomology Vanishing

Standalone pure-proof under standard Lean axioms of higher structure-sheaf cohomology vanishing
for projective schemes
over a field of characteristic $p$ whose global sections of invertible sheaves split iterated
Frobenius pushforwards (the cohomological half of K. E. Smith's theorem on globally $F$-regular
projective varieties).

## Main results

* `AlgebraicGeometry.subsingleton_cohomology_succ_of_projectiveOver_split`: for a nonempty
  projective scheme $X$ over a field $k$ of prime characteristic $p$ such that every nonzero
  morphism $\mathcal{O}_X \to L$ into an invertible sheaf splits after some iterated Frobenius
  pushforward, $H^{i+1}(X, \mathcal{O}_X) = 0$ for all $i \in \mathbb{N}$. Proved directly via
  projective Serre vanishing on $\mathrm{Proj}(\mathrm{Sym}_k M)$ (Serre's Theorem A and
  descending induction on cohomological degree).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Cohomology along Closed Embeddings and Retracts -/

section CohomologyHelpers

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) : Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma subsingleton_of_retract_addCommGrp {A B : AddCommGrpCat.{u}}
    (f : A ⟶ B) (r : B ⟶ A) (hfr : f ≫ r = 𝟙 A) (hB : Subsingleton B) : Subsingleton A :=
  ⟨fun a b ↦ by
    have ha : r (f a) = a := by simpa using ConcreteCategory.congr_hom hfr a
    have hb : r (f b) = b := by simpa using ConcreteCategory.congr_hom hfr b
    rw [← ha, ← hb, @Subsingleton.elim _ hB (f a) (f b)]⟩

private lemma subsingleton_cohomology_of_retract {X : Scheme.{u}} {M N : X.Modules}
    {f : M ⟶ N} {r : N ⟶ M} (hfr : f ≫ r = 𝟙 M) (q : ℕ)
    (hN : Subsingleton (Cohomology N q)) : Subsingleton (Cohomology M q) :=
  subsingleton_of_retract_addCommGrp ((cohomologyFunctor X q).map f)
    ((cohomologyFunctor X q).map r)
    (by rw [← (cohomologyFunctor X q).map_comp, hfr, (cohomologyFunctor X q).map_id]) hN

private noncomputable def cohomologyPushforwardNatIsoOfIsClosedEmbedding {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f.base) (n : ℕ) :
    Scheme.Modules.pushforward f ⋙ cohomologyFunctor Y n ≅ cohomologyFunctor X n := by
  let J := Opens.grothendieckTopology Y
  let K := Opens.grothendieckTopology X
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have htop : (Opens.map f.base).obj ⊤ = ⊤ := rfl
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (eqToIso (TauCeti.AlgebraicGeometry.pushforward_comp_toSheaf f))
      (_root_.CategoryTheory.Sheaf.functorH J n) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F
      ((Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward AddCommGrpCat f.base)
        (_root_.CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH J n
          isTerminalTop).symm) ≪≫
      TauCeti.Topology.cohomologyPushforwardNatIso f.base hf n ⊤ ≪≫
      _root_.CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH K n
        (htop ▸ isTerminalTop))

private lemma subsingleton_cohomology_pushforward_of_isClosedEmbedding {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f.base) (M : X.Modules) (q : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pushforward f).obj M) q) ↔
      Subsingleton (Cohomology M q) :=
  ((cohomologyPushforwardNatIsoOfIsClosedEmbedding f hf q).app
    M).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

end CohomologyHelpers

/-! ### 2. Epimorphism Criterion and Biproduct-Tensor Distributivity -/

section CategoricalHelpers

private lemma epi_of_surjective_app_cover {X : Scheme.{u}} {M N : X.Modules} [N.IsQuasicoherent]
    {ι : Type*} (U : ι → X.Opens) (hUcov : ⨆ i, U i = ⊤) (hUaff : ∀ i, IsAffineOpen (U i))
    (φ : M ⟶ N) (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  refine Abelian.epi_of_cokernel_π_eq_zero φ ?_
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  change (cokernel.π φ).app W s = 0
  refine TopCat.Presheaf.section_ext
    (⟨(cokernel φ).presheaf, (cokernel φ).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X)
    W _ 0 fun x hxW ↦ ?_
  rw [map_zero]
  obtain ⟨i, hxU⟩ := Opens.mem_iSup.mp (hUcov.symm ▸ Opens.mem_top x)
  obtain ⟨⟨t, ⟨c, hc⟩⟩, hct⟩ :=
    (N.isLocalizedModule_germₗ ⟨x, hxU⟩ (hUaff i)).surj (N.presheaf.germ W x hxW s)
  obtain ⟨m, hm⟩ := hsurj i t
  let WU : X.Opens := W ⊓ U i
  have hxWU : x ∈ WU := ⟨hxW, hxU⟩
  have hgerm : N.presheaf.germ WU x hxWU
      (X.presheaf.map (homOfLE (inf_le_right : WU ≤ U i)).op c •
        N.presheaf.map (homOfLE (inf_le_left : WU ≤ W)).op s) =
      N.presheaf.germ WU x hxWU
        (N.presheaf.map (homOfLE (inf_le_right : WU ≤ U i)).op (φ.app (U i) m)) := by
    rw [N.germ_smul, X.presheaf.germ_res_apply, N.presheaf.germ_res_apply,
      N.presheaf.germ_res_apply, hm]
    dsimp only at hct
    rw [Scheme.Modules.germₗ_apply] at hct
    exact hct
  obtain ⟨V, hxV, i₁, i₂, heq⟩ := N.presheaf.germ_eq x hxWU hxWU _ _ hgerm
  have hVW : V ≤ W := i₁.le.trans inf_le_left
  have hVU : V ≤ U i := i₁.le.trans inf_le_right
  have heq' : X.presheaf.map (homOfLE hVU).op c • N.presheaf.map (homOfLE hVW).op s =
      φ.app V (M.presheaf.map (homOfLE hVU).op m) := by
    rw [Subsingleton.elim i₂ i₁] at heq
    rw [N.map_smul, ← X.presheaf.map_comp_apply, ← N.presheaf.map_comp_apply,
      ← N.presheaf.map_comp_apply] at heq
    have hnat := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hVU).op) m
    exact heq.trans hnat.symm
  have hzero : X.presheaf.map (homOfLE hVU).op c •
      (cokernel φ).presheaf.map (homOfLE hVW).op ((cokernel.π φ).app W s) = 0 := by
    have hnatW : (cokernel.π φ).app V (N.presheaf.map (homOfLE hVW).op s) =
        (cokernel φ).presheaf.map (homOfLE hVW).op ((cokernel.π φ).app W s) :=
      ConcreteCategory.congr_hom ((cokernel.π φ).mapPresheaf.naturality (homOfLE hVW).op) s
    have hπ := congrArg ((cokernel.π φ).app V) heq'
    rw [Scheme.Modules.Hom.app_smul, hnatW] at hπ
    have hcond : (cokernel.π φ).app V (φ.app V (M.presheaf.map (homOfLE hVU).op m)) = 0 := by
      have h0 : (φ ≫ cokernel.π φ).app V (M.presheaf.map (homOfLE hVU).op m) = 0 := by
        rw [cokernel.condition]; rfl
      exact h0
    exact hπ.trans hcond
  have hgerm0 : X.presheaf.germ (U i) x hxU c •
      (cokernel φ).presheaf.germ W x hxW ((cokernel.π φ).app W s) = 0 := by
    have hg := congrArg ((cokernel φ).presheaf.germ V x hxV) hzero
    rw [(cokernel φ).germ_smul, X.presheaf.germ_res_apply, (cokernel φ).presheaf.germ_res_apply,
      map_zero] at hg
    exact hg
  let _ : Algebra Γ(X, U i) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x)
      ((hUaff i).primeIdealOf ⟨x, hxU⟩).asIdeal := (hUaff i).isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨u, hu⟩ := @IsLocalization.map_units Γ(X, U i) _
    ((hUaff i).primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x) _ _ hloc ⟨c, hc⟩
  have huc : (u : X.presheaf.stalk x) = X.presheaf.germ (U i) x hxU c := hu
  calc (cokernel φ).presheaf.germ W x hxW ((cokernel.π φ).app W s)
      = (u⁻¹ : (X.presheaf.stalk x)ˣ) • ((u : X.presheaf.stalk x) •
          (cokernel φ).presheaf.germ W x hxW ((cokernel.π φ).app W s)) := by
        rw [Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [huc, hgerm0, smul_zero]

private lemma epi_whiskerRight_of_epi {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B) [Epi f]
    (G : X.Modules) : Epi (f ▷ G) := by
  have h : f ▷ G = (β_ A G).hom ≫ (G ◁ f) ≫ (β_ B G).inv := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  have _ : Epi (G ◁ f) := ⟨fun {Z} g₁ g₂ h' ↦ MonoidalClosed.curry_injective
    ((cancel_epi f).mp (by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, h']))⟩
  infer_instance

private noncomputable def biproductTensorRightIso {X : Scheme.{u}} {I : Type} [Fintype I]
    (F : I → X.Modules) (G : X.Modules) [HasBiproduct F] [HasBiproduct fun i ↦ F i ⊗ G] :
    (⨁ F) ⊗ G ≅ ⨁ fun i ↦ F i ⊗ G := by
  classical
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  refine
    { hom := biproduct.lift fun i ↦ biproduct.π F i ▷ G
      inv := biproduct.desc fun i ↦ biproduct.ι F i ▷ G
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [biproduct.lift_desc]
    have hsum : (∑ i : I, (biproduct.π F i ▷ G) ≫ (biproduct.ι F i ▷ G)) =
        (∑ i : I, biproduct.π F i ≫ biproduct.ι F i) ▷ G := by
      rw [CategoryTheory.sum_whiskerRight]
      refine Finset.sum_congr rfl fun i _ ↦ (comp_whiskerRight _ _ G).symm
    rw [hsum, biproduct.total, id_whiskerRight]
  · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id,
      ← comp_whiskerRight]
    by_cases hij : i = j
    · subst hij; rw [biproduct.ι_π_self, id_whiskerRight, biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne F hij, MonoidalPreadditive.zero_whiskerRight, biproduct.ι_π_ne _ hij]

private lemma isCoherent_biproduct {X : Scheme.{u}} {I : Type} [Finite I] (F : I → X.Modules)
    [HasBiproduct F] (hF : ∀ i, (F i).IsCoherent) : (⨁ F).IsCoherent := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have _ : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have hfin : (⨁ (F ∘ e.symm)).IsCoherent :=
    (Scheme.Modules.isCoherent X).prop_of_isLimit (biproduct.isLimit (F ∘ e.symm))
      fun ⟨j⟩ ↦ hF (e.symm j)
  have hiso : (⨁ F) ≅ ⨁ (F ∘ e.symm) :=
    { hom := biproduct.lift fun j ↦ biproduct.π F (e.symm j)
      inv := biproduct.desc fun j ↦ biproduct.ι F (e.symm j)
      hom_inv_id := by
        rw [biproduct.lift_desc,
          Equiv.sum_comp e.symm (fun i ↦ biproduct.π F i ≫ biproduct.ι F i), biproduct.total]
      inv_hom_id := biproduct.hom_ext' _ _ fun j₁ ↦ biproduct.hom_ext _ _ fun j₂ ↦ by
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
        by_cases h : j₁ = j₂
        · subst h; rw [biproduct.ι_π_self, biproduct.ι_π_self]; rfl
        · rw [biproduct.ι_π_ne F (fun heq ↦ h (e.symm.injective heq)),
            biproduct.ι_π_ne (F ∘ e.symm) h] }
  exact hfin.of_iso hiso.symm

end CategoricalHelpers

/-! ### 3. Quasi-Coherent Section Extension and Serre's Theorem A -/

section SectionExtensionAndTheoremA

variable {X : Scheme.{u}}

private noncomputable def tmulMod (A B : X.Modules) (U : X.Opens) (s : Γ(A, U)) (t : Γ(B, U)) :
    Γ(A ⊗ B, U) :=
  Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B (s ⊗ₜ[Γ(X, U)] t)

private noncomputable def tmulModBilin (A B : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.sectionsFunctor U).obj A) →ₗ[Γ(X, U)]
      ((Scheme.Modules.sectionsFunctor U).obj B) →ₗ[Γ(X, U)]
        ((Scheme.Modules.sectionsFunctor U).obj (A ⊗ B)) :=
  LinearMap.compr₂ (TensorProduct.mk Γ(X, U) _ _)
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B).hom

private lemma tmulMod_zero_right (A B : X.Modules) (U : X.Opens) (s : Γ(A, U)) :
    tmulMod A B U s 0 = 0 := map_zero (tmulModBilin A B U s)

private lemma tmulMod_sub_right (A B : X.Modules) (U : X.Opens) (s : Γ(A, U))
    (t₁ t₂ : Γ(B, U)) : tmulMod A B U s (t₁ - t₂) = tmulMod A B U s t₁ - tmulMod A B U s t₂ :=
  map_sub (tmulModBilin A B U s) t₁ t₂

private lemma tmulMod_smul_left (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(A, U)) (t : Γ(B, U)) : tmulMod A B U (r • s) t = r • tmulMod A B U s t :=
  LinearMap.map_smul₂ (tmulModBilin A B U) r s t

private lemma tmulMod_smul_right (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(A, U)) (t : Γ(B, U)) : tmulMod A B U s (r • t) = r • tmulMod A B U s t :=
  map_smul (tmulModBilin A B U s) r t

private lemma map_tmulMod (A B : X.Modules) {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(A, U)) (t : Γ(B, U)) :
    (A ⊗ B).presheaf.map j.op (tmulMod A B U s t) =
      tmulMod A B V (A.presheaf.map j.op s) (B.presheaf.map j.op t) :=
  Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul A B j s t

private noncomputable def tensorPowLeftMod (L : InvertibleSheaf X) (M : X.Modules) :
    ℕ → X.Modules
  | 0 => M
  | k + 1 => L.obj ⊗ tensorPowLeftMod L M k

private lemma isQuasicoherent_tensorPowLeftMod (L : InvertibleSheaf X) (M : X.Modules)
    [M.IsQuasicoherent] : ∀ k : ℕ, (tensorPowLeftMod L M k).IsQuasicoherent
  | 0 => ‹M.IsQuasicoherent›
  | k + 1 => by
    have _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
    have _ : (tensorPowLeftMod L M k).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M k
    exact Scheme.Modules.isQuasicoherent_tensorObj X L.obj (tensorPowLeftMod L M k)

private noncomputable def tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(M, U) → Γ(tensorPowLeftMod L M k, U)
  | 0, _, _, t => t
  | k + 1, U, s, t =>
    tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)

private lemma map_tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    (tensorPowLeftMod L M k).presheaf.map j.op (tensorPowLeftModSection L M k U s t) =
      tensorPowLeftModSection L M k V (L.obj.presheaf.map j.op s) (M.presheaf.map j.op t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (L.obj ⊗ tensorPowLeftMod L M k).presheaf.map j.op
      (tmulMod L.obj (tensorPowLeftMod L M k) U s (tensorPowLeftModSection L M k U s t)) = _
    rw [map_tmulMod, ih]; rfl

private lemma tensorPowLeftModSection_smul_left (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    tensorPowLeftModSection L M k U (r • s) t = r ^ k • tensorPowLeftModSection L M k U s t := by
  induction k with
  | zero => change t = r ^ 0 • t; rw [pow_zero, one_smul]
  | succ k ih =>
    change tmulMod L.obj (tensorPowLeftMod L M k) U (r • s)
      (tensorPowLeftModSection L M k U (r • s) t) = _
    rw [ih, tmulMod_smul_left, tmulMod_smul_right, smul_smul, ← pow_succ']; rfl

private lemma tensorPowLeftModSection_smul_right (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    tensorPowLeftModSection L M k U s (r • t) = r • tensorPowLeftModSection L M k U s t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tmulMod L.obj (tensorPowLeftMod L M k) U s
      (tensorPowLeftModSection L M k U s (r • t)) = _
    rw [ih, tmulMod_smul_right]; rfl

private noncomputable def mulPowModSection (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ} :
    (d : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(tensorPowLeftMod L M m, U) →
      Γ(tensorPowLeftMod L M (m + d), U)
  | 0, _, _, w => w
  | d + 1, U, s, w =>
    tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s w)

private lemma map_mulPowModSection (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ} (d : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    (tensorPowLeftMod L M (m + d)).presheaf.map j.op (mulPowModSection L d U s w) =
      mulPowModSection L d V (L.obj.presheaf.map j.op s)
        ((tensorPowLeftMod L M m).presheaf.map j.op w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (L.obj ⊗ tensorPowLeftMod L M (m + d)).presheaf.map j.op
      (tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s w)) = _
    rw [map_tmulMod, ih]; rfl

private lemma mulPowModSection_sub (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ} (d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) (w₁ w₂ : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U s (w₁ - w₂) =
      mulPowModSection L d U s w₁ - mulPowModSection L d U s w₂ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s
      (mulPowModSection L d U s (w₁ - w₂)) = _
    rw [ih, tmulMod_sub_right]; rfl

private lemma mulPowModSection_zero (L : InvertibleSheaf X) (M : X.Modules) (m d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) : mulPowModSection L (M := M) (m := m) d U s 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s (mulPowModSection L d U s 0) = 0
    rw [ih, tmulMod_zero_right]

private lemma mulPowModSection_smul_right (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ} (d : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U s (r • w) = r • mulPowModSection L d U s w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s
      (mulPowModSection L d U s (r • w)) = _
    rw [ih, tmulMod_smul_right]; rfl

private lemma mulPowModSection_smul (L : InvertibleSheaf X) {M : X.Modules} {m : ℕ} (d : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (e : Γ(L.obj, U)) (w : Γ(tensorPowLeftMod L M m, U)) :
    mulPowModSection L d U (r • e) w = mulPowModSection L d U e (r ^ d • w) := by
  induction d with
  | zero => change w = r ^ 0 • w; rw [pow_zero, one_smul]
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U (r • e)
      (mulPowModSection L d U (r • e) w) = _
    rw [tmulMod_smul_left, ih, ← tmulMod_smul_right, ← mulPowModSection_smul_right,
      smul_smul, ← pow_succ']; rfl

private lemma mulPowModSection_tensorPowLeftModSection (L : InvertibleSheaf X) (M : X.Modules)
    (m d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    mulPowModSection L d U s (tensorPowLeftModSection L M m U s t) =
      tensorPowLeftModSection L M (m + d) U s t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulMod L.obj (tensorPowLeftMod L M (m + d)) U s
      (mulPowModSection L d U s (tensorPowLeftModSection L M m U s t)) = _
    rw [ih]; rfl

/-- Section extension for an arbitrary quasi-coherent `𝒪_X`-module `M` from the nonvanishing locus
`X_s` of a global section `s` of an invertible sheaf `L` on a qcqs scheme `X`. -/
private lemma exists_tensorPowLeftModSection_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent]
    (s : Γ(L.obj, ⊤)) (t : Γ(M, L.obj.nonvanishingLocus s)) :
    ∃ (k : ℕ) (u : Γ(tensorPowLeftMod L M k, ⊤)),
      (tensorPowLeftMod L M k).presheaf.map (L.obj.nonvanishingLocus s).leTop.op u =
        tensorPowLeftModSection L M k (L.obj.nonvanishingLocus s)
          (L.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op s) t := by
  classical
  let Us : X.Opens := L.obj.nonvanishingLocus s
  have hchart (x : X) : ∃ W : X.affineOpens, x ∈ W.1 ∧
      ∃ (T : X.Opens) (_ : SheafOfModules.free (R := X.ringCatSheaf.over T) PUnit ≅ L.obj.over T),
        W.1 ≤ T := by
    obtain ⟨T, tr, hxT⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWT⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
    exact ⟨⟨W, hW⟩, hxW, T, tr, hWT⟩
  choose W hxW T tr hWT using hchart
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((W x).1 : Set X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hFcov : (⊤ : X.Opens) ≤ ⨆ i : F, (W i.1).1 := fun x _ ↦ by
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hxz⟩
  let e (i : F) : Γ(L.obj, (W i.1).1) := L.obj.presheaf.map (homOfLE (hWT i.1)).op
    (Scheme.Modules.trivializationGenerator L.obj (tr i.1))
  let f (i : F) : Γ(X, (W i.1).1) := Scheme.Modules.trivializationCoordinate L.obj (tr i.1)
    (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hsf (i : F) : L.obj.presheaf.map (W i.1).1.leTop.op s = f i • e i :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj (tr i.1)
      (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hbasic (i : F) : X.basicOpen (f i) = (W i.1).1 ⊓ Us := by
    rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen (tr i.1) (homOfLE (hWT i.1)),
      Scheme.Modules.nonvanishingLocus_map]
  have hext (i : F) := M.exists_pow_smul_eq_map (W i.1).2 (f i) (hbasic i) inf_le_left
    (M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t)
  choose m₀ v₀ hv₀ using hext
  let m : ℕ := Finset.univ.sup m₀
  have hm_ge (i : F) : m₀ i ≤ m := Finset.le_sup (f := m₀) (Finset.mem_univ i)
  let v (i : F) : Γ(M, (W i.1).1) := f i ^ (m - m₀ i) • v₀ i
  let w (i : F) : Γ(tensorPowLeftMod L M m, (W i.1).1) :=
    tensorPowLeftModSection L M m (W i.1).1 (e i) (v i)
  let target₀ : Γ(tensorPowLeftMod L M m, Us) :=
    tensorPowLeftModSection L M m Us (L.obj.presheaf.map Us.leTop.op s) t
  have hw_res (i : F) : (tensorPowLeftMod L M m).presheaf.map
      (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (w i) =
      (tensorPowLeftMod L M m).presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op target₀ := by
    have hv_res : M.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (v i) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) ^ m •
          M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t := by
      rw [Scheme.Modules.map_smul, map_pow, ← hv₀ i, smul_smul, ← pow_add,
        Nat.sub_add_cancel (hm_ge i)]
    have hs_res : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        (L.obj.presheaf.map Us.leTop.op s) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
          (L.obj.presheaf.map Us.leTop.op s) =
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
            (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    dsimp only [w, target₀]; rw [map_tensorPowLeftModSection, map_tensorPowLeftModSection, hv_res,
      hs_res, tensorPowLeftModSection_smul_right, tensorPowLeftModSection_smul_left]
  have _ : (tensorPowLeftMod L M m).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M m
  have hoverlap (p : F × F) : ∃ d₀ : ℕ,
      X.presheaf.map (homOfLE (inf_le_left : (W p.1.1).1 ⊓ (W p.2.1).1 ≤ (W p.1.1).1)).op
          (f p.1) ^ d₀ •
        ((tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_left).op (w p.1) -
          (tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_right).op (w p.2)) = 0 := by
    let O : X.Opens := (W p.1.1).1 ⊓ (W p.2.1).1
    have hOc : IsCompact (O : Set X) :=
      QuasiSeparatedSpace.inter_isCompact ((W p.1.1).1 : Set X) ((W p.2.1).1 : Set X)
        (W p.1.1).1.isOpen (W p.1.1).2.isCompact (W p.2.1).1.isOpen (W p.2.1).2.isCompact
    let fp := X.presheaf.map (homOfLE (inf_le_left : O ≤ (W p.1.1).1)).op (f p.1)
    refine (tensorPowLeftMod L M m).exists_pow_smul_eq_zero_of_isCompact hOc fp _ ?_
    have hbo : X.basicOpen fp ≤ O ⊓ Us := by
      rw [X.basicOpen_res, hbasic p.1]; exact inf_le_inf_left O inf_le_right
    have h1 : X.basicOpen fp ≤ (W p.1.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_left)
    have h2 : X.basicOpen fp ≤ (W p.2.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_right)
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, sub_eq_zero,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_left)
        (homOfLE h1 ≫ homOfLE inf_le_left),
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_right)
        (homOfLE h2 ≫ homOfLE inf_le_left),
      op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
      hw_res p.1, hw_res p.2, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  choose d₀ hd₀ using hoverlap
  let d : ℕ := Finset.univ.sup d₀
  let k : ℕ := m + d
  let z (i : F) : Γ(tensorPowLeftMod L M k, (W i.1).1) :=
    mulPowModSection L d (W i.1).1 (L.obj.presheaf.map (W i.1).1.leTop.op s) (w i)
  have hcompat : TopCat.Presheaf.IsCompatible (tensorPowLeftMod L M k).presheaf
      (fun i : F ↦ (W i.1).1) z := by
    intro i j
    let O : X.Opens := (W i.1).1 ⊓ (W j.1).1
    have hkill : X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) ^ d •
        ((tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_left).op (w i) -
          (tensorPowLeftMod L M m).presheaf.map (homOfLE inf_le_right).op (w j)) = 0 := by
      have hle : d₀ (i, j) ≤ d := Finset.le_sup (f := d₀) (Finset.mem_univ (i, j))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hd₀ (i, j), smul_zero]
    have hsO : L.obj.presheaf.map O.leTop.op s =
        X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map O.leTop.op s = L.obj.presheaf.map
          (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← Functor.map_comp_apply]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    change (tensorPowLeftMod L M k).presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (z i) =
      (tensorPowLeftMod L M k).presheaf.map (homOfLE (inf_le_right : O ≤ (W j.1).1)).op (z j)
    rw [← sub_eq_zero]; dsimp only [z]; rw [map_mulPowModSection, map_mulPowModSection,
      ← Functor.map_comp_apply L.obj.presheaf, ← Functor.map_comp_apply L.obj.presheaf,
      Subsingleton.elim ((W i.1).1.leTop.op ≫ (homOfLE (inf_le_left : O ≤ (W i.1).1)).op)
        O.leTop.op,
      Subsingleton.elim ((W j.1).1.leTop.op ≫ (homOfLE (inf_le_right : O ≤ (W j.1).1)).op)
        O.leTop.op,
      ← mulPowModSection_sub, hsO, mulPowModSection_smul, hkill, mulPowModSection_zero L M m d O _]
  let S_sheaf : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(tensorPowLeftMod L M k).presheaf, (tensorPowLeftMod L M k).isSheaf⟩
  obtain ⟨u, hu, -⟩ := S_sheaf.existsUnique_gluing' (fun i : F ↦ (W i.1).1) ⊤
    (fun i ↦ (W i.1).1.leTop) hFcov z hcompat
  refine ⟨k, u, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' S_sheaf
    (fun i : F ↦ (W i.1).1 ⊓ Us) Us (fun i ↦ homOfLE inf_le_right)
    (by rw [← iSup_inf_eq]; exact le_inf (le_top.trans hFcov) le_rfl) _ _ fun i ↦ ?_
  change (tensorPowLeftMod L M k).presheaf.map (homOfLE inf_le_right).op _ =
    (tensorPowLeftMod L M k).presheaf.map (homOfLE inf_le_right).op _
  have hu_i : (tensorPowLeftMod L M k).presheaf.map
      (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        ((tensorPowLeftMod L M k).presheaf.map Us.leTop.op u) =
      (tensorPowLeftMod L M k).presheaf.map
        (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (z i) := by
    rw [← hu i, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [hu_i]; dsimp only [z]
  have hs_eq : L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
      (L.obj.presheaf.map (W i.1).1.leTop.op s) = L.obj.presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op (L.obj.presheaf.map Us.leTop.op s) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [map_mulPowModSection, hw_res i, hs_eq, ← map_mulPowModSection,
    mulPowModSection_tensorPowLeftModSection]

private noncomputable def mulSectionStepHom (L : InvertibleSheaf X) (M : X.Modules)
    (s : Γ(L.obj, ⊤)) : M ⟶ L.obj ⊗ M :=
  (λ_ M).inv ≫ (L.obj.unitHomEquivTop.symm s ▷ M)

private lemma mulSectionStepHom_app (L : InvertibleSheaf X) (M : X.Modules) (s : Γ(L.obj, ⊤))
    (U : X.Opens) (t : Γ(M, U)) :
    (mulSectionStepHom L M s).app U t = tmulMod L.obj M U (L.obj.presheaf.map U.leTop.op s) t := by
  let F := Scheme.Modules.sectionsFunctor U
  have hlu := ConcreteCategory.congr_hom (Functor.LaxMonoidal.left_unitality F M)
    ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] (t : F.obj M))
  have h1 : (λ_ M).hom.app U (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M
      (Functor.LaxMonoidal.ε F (1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] t)) = t :=
    hlu.symm.trans ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := F.obj M) 1 t).trans
      (one_smul _ _))
  have hid : ∀ z : Γ(𝟙_ X.Modules ⊗ M, U), (λ_ M).inv.app U ((λ_ M).hom.app U z) = z :=
    fun z ↦ ConcreteCategory.congr_hom
      (congrArg (fun ψ : 𝟙_ X.Modules ⊗ M ⟶ 𝟙_ X.Modules ⊗ M ↦ ψ.app U) (λ_ M).hom_inv_id) z
  have hinv : (λ_ M).inv.app U t = Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M
      (Functor.LaxMonoidal.ε F (1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] t) :=
    (congrArg ((λ_ M).inv.app U) h1.symm).trans (hid _)
  let φ : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have hnat := ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural_left F φ M)
    (Functor.LaxMonoidal.ε F (1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] (t : F.obj M))
  have hε : φ.app U (Functor.LaxMonoidal.ε F (1 : Γ(X, U))) =
      L.obj.presheaf.map U.leTop.op s := by
    dsimp only [F]
    rw [Scheme.Modules.sectionsFunctor_ε U]
    change (L.obj.unitHomEquivTop.symm s).val.app (op U) (1 : Γ(X, U)) = _
    rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
  change (φ ▷ M).app U ((λ_ M).inv.app U t) = _
  rw [hinv]
  exact hnat.symm.trans (congrArg (fun x ↦ Functor.LaxMonoidal.μ F L.obj M (x ⊗ₜ[Γ(X, U)] t)) hε)

private noncomputable def mulSectionPowHom (L : InvertibleSheaf X) (M : X.Modules)
    (s : Γ(L.obj, ⊤)) : ∀ k : ℕ, M ⟶ tensorPowLeftMod L M k
  | 0 => 𝟙 M
  | k + 1 => mulSectionPowHom L M s k ≫ mulSectionStepHom L (tensorPowLeftMod L M k) s

private lemma mulSectionPowHom_app (L : InvertibleSheaf X) (M : X.Modules) (s : Γ(L.obj, ⊤))
    (k : ℕ) (U : X.Opens) (t : Γ(M, U)) :
    (mulSectionPowHom L M s k).app U t =
      tensorPowLeftModSection L M k U (L.obj.presheaf.map U.leTop.op s) t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (mulSectionStepHom L (tensorPowLeftMod L M k) s).app U
      ((mulSectionPowHom L M s k).app U t) = _
    rw [ih, mulSectionStepHom_app]; rfl

private lemma isIso_restrictFunctor_unitHomEquivTop_symm (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    IsIso ((Scheme.Modules.restrictFunctor (L.obj.nonvanishingLocus s).ι).map
      (L.obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ L.obj)) := by
  let φ : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  refine Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app φ
    (L.obj.nonvanishingLocus s) fun V hV ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have hbij := (L.obj.le_nonvanishingLocus_iff s (L.obj.nonvanishingLocus s).leTop).mp
    le_rfl V (homOfLE hV)
  rw [Subsingleton.elim (homOfLE hV ≫ (L.obj.nonvanishingLocus s).leTop) V.leTop] at hbij
  have hfun : (⇑(φ.app V) : Γ(𝟙_ X.Modules, V) → Γ(L.obj, V)) =
      fun r : Γ(X, V) ↦ r • L.obj.presheaf.map V.leTop.op s :=
    funext fun r ↦ L.obj.unitHomEquivTop_symm_val_app s V r
  rw [hfun]; exact hbij

private lemma isIso_restrictFunctor_mulSectionStepHom (L : InvertibleSheaf X) (M : X.Modules)
    (s : Γ(L.obj, ⊤)) :
    IsIso ((Scheme.Modules.restrictFunctor (L.obj.nonvanishingLocus s).ι).map
      (mulSectionStepHom L M s)) := by
  let R := Scheme.Modules.restrictFunctor (L.obj.nonvanishingLocus s).ι
  let φ : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have _ : IsIso (R.map φ) := isIso_restrictFunctor_unitHomEquivTop_symm L s
  have _ : IsIso (R.map (φ ▷ M)) := by
    have hnat := Functor.LaxMonoidal.μ_natural_left R φ M
    have _ : IsIso (Functor.LaxMonoidal.μ R (𝟙_ X.Modules) M ≫ R.map (φ ▷ M)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ R (𝟙_ X.Modules) M) _
  change IsIso (R.map ((λ_ M).inv ≫ (φ ▷ M)))
  rw [CategoryTheory.Functor.map_comp]; infer_instance

private lemma isIso_restrictFunctor_mulSectionPowHom (L : InvertibleSheaf X) (M : X.Modules)
    (s : Γ(L.obj, ⊤)) :
    ∀ k : ℕ, IsIso ((Scheme.Modules.restrictFunctor (L.obj.nonvanishingLocus s).ι).map
      (mulSectionPowHom L M s k))
  | 0 => by
    change IsIso ((Scheme.Modules.restrictFunctor (L.obj.nonvanishingLocus s).ι).map (𝟙 M))
    rw [CategoryTheory.Functor.map_id]; infer_instance
  | k + 1 => by
    have _ := isIso_restrictFunctor_mulSectionPowHom L M s k
    have _ := isIso_restrictFunctor_mulSectionStepHom L (tensorPowLeftMod L M k) s
    change IsIso ((Scheme.Modules.restrictFunctor (L.obj.nonvanishingLocus s).ι).map
      (mulSectionPowHom L M s k ≫ mulSectionStepHom L (tensorPowLeftMod L M k) s))
    rw [CategoryTheory.Functor.map_comp]; infer_instance

private lemma surjective_app_mulSectionPowHom (L : InvertibleSheaf X) (M : X.Modules)
    (s : Γ(L.obj, ⊤)) (k : ℕ) :
    Function.Surjective ((mulSectionPowHom L M s k).app (L.obj.nonvanishingLocus s)) := by
  let U := L.obj.nonvanishingLocus s
  have _ : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (mulSectionPowHom L M s k)) :=
    isIso_restrictFunctor_mulSectionPowHom L M s k
  have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  have hiso : IsIso ((mulSectionPowHom L M s k).app (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) := by
    change IsIso (((Scheme.Modules.restrictFunctor U.ι).map (mulSectionPowHom L M s k)).app ⊤)
    infer_instance
  rw [htop] at hiso
  exact ((ConcreteCategory.isIso_iff_bijective _).mp hiso).2

/-- Serre's Theorem A in abstract form on any qcqs scheme covered by affine nonvanishing loci of
global sections of an invertible sheaf `L`. -/
private theorem exists_epi_biproduct_unit_tensorPowLeftMod [CompactSpace X] [QuasiSeparatedSpace X]
    [HasFiniteBiproducts X.Modules] (L : InvertibleSheaf X) {r : ℕ} (s : Fin r → Γ(L.obj, ⊤))
    (hcov : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤)
    (haff : ∀ j, IsAffineOpen (L.obj.nonvanishingLocus (s j)))
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (K : ℕ) (I : Type) (_ : Fintype I)
      (Φ : (⨁ fun _ : I ↦ 𝟙_ X.Modules) ⟶ tensorPowLeftMod L M K), Epi Φ := by
  classical
  let U (j : Fin r) : X.Opens := L.obj.nonvanishingLocus (s j)
  have hgen (j : Fin r) : ∃ (m : ℕ) (g : Fin m → Γ(M, U j)),
      Submodule.span Γ(X, U j) (Set.range g) = ⊤ := by
    have _ : Module.Finite Γ(X, U j) Γ(M, U j) := M.finite_sections_of_isAffineOpen (U j) (haff j)
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Γ(X, U j) Γ(M, U j)
    refine ⟨m, fun l ↦ f (Pi.single l 1), top_unique fun y _ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hf y
    have hc : c = ∑ l : Fin m, c l • Pi.single l (1 : Γ(X, U j)) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    rw [hc, map_sum]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  choose m gen hspan using hgen
  let I : Type := Σ j : Fin r, Fin (m j)
  have hext (a : I) := exists_tensorPowLeftModSection_eq L M (s a.1) (gen a.1 a.2)
  choose k₀ u₀ hu₀ using hext
  let K : ℕ := Finset.univ.sup k₀
  have hle (a : I) : k₀ a ≤ K := Finset.le_sup (f := k₀) (Finset.mem_univ a)
  let eqK (a : I) : tensorPowLeftMod L M (k₀ a + (K - k₀ a)) ≅ tensorPowLeftMod L M K :=
    eqToIso (congrArg (tensorPowLeftMod L M) (Nat.add_sub_cancel' (hle a)))
  let v (a : I) : Γ(tensorPowLeftMod L M K, ⊤) :=
    (eqK a).hom.app ⊤ (mulPowModSection L (K - k₀ a) ⊤ (s a.1) (u₀ a))
  let Φ : (⨁ fun _ : I ↦ 𝟙_ X.Modules) ⟶ tensorPowLeftMod L M K :=
    biproduct.desc fun a ↦ (tensorPowLeftMod L M K).unitHomEquivTop.symm (v a)
  have _ : (tensorPowLeftMod L M K).IsQuasicoherent := isQuasicoherent_tensorPowLeftMod L M K
  refine ⟨K, I, inferInstance, Φ, epi_of_surjective_app_cover U hcov haff Φ fun j y ↦ ?_⟩
  obtain ⟨t, ht⟩ := surjective_app_mulSectionPowHom L M (s j) K y
  let Rsub : Submodule Γ(X, U j) Γ(tensorPowLeftMod L M K, U j) :=
    LinearMap.range ((Scheme.Modules.sectionsFunctor (U j)).map Φ).hom
  let Psub : Submodule Γ(X, U j) Γ(M, U j) :=
    Rsub.comap ((Scheme.Modules.sectionsFunctor (U j)).map (mulSectionPowHom L M (s j) K)).hom
  have hPtop : (⊤ : Submodule Γ(X, U j) Γ(M, U j)) ≤ Psub := by
    rw [← hspan j, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    let a : I := ⟨j, l⟩
    refine ⟨(biproduct.ι (fun _ : I ↦ 𝟙_ X.Modules) a).app (U j) (1 : Γ(X, U j)), ?_⟩
    change Φ.app (U j) ((biproduct.ι (fun _ : I ↦ 𝟙_ X.Modules) a).app (U j) (1 : Γ(X, U j))) =
      (mulSectionPowHom L M (s j) K).app (U j) (gen j l)
    have hΦι : Φ.app (U j) ((biproduct.ι (fun _ : I ↦ 𝟙_ X.Modules) a).app (U j)
        (1 : Γ(X, U j))) = (tensorPowLeftMod L M K).presheaf.map (U j).leTop.op (v a) := by
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (fun ψ : 𝟙_ X.Modules ⟶ tensorPowLeftMod L M K ↦ ψ.app (U j))
          (biproduct.ι_desc (fun b : I ↦ (tensorPowLeftMod L M K).unitHomEquivTop.symm (v b)) a))
        (1 : Γ(X, U j))
      change Φ.app (U j) ((biproduct.ι (fun _ : I ↦ 𝟙_ X.Modules) a).app (U j) (1 : Γ(X, U j))) =
        ((tensorPowLeftMod L M K).unitHomEquivTop.symm (v a)).val.app (op (U j)) (1 : Γ(X, U j))
        at hcomp
      rw [hcomp, Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
    rw [hΦι, mulSectionPowHom_app]
    have hnat := ConcreteCategory.congr_hom ((eqK a).hom.mapPresheaf.naturality (U j).leTop.op)
      (mulPowModSection L (K - k₀ a) ⊤ (s j) (u₀ a))
    have hres : (tensorPowLeftMod L M (k₀ a + (K - k₀ a))).presheaf.map (U j).leTop.op
        (mulPowModSection L (K - k₀ a) ⊤ (s j) (u₀ a)) =
        tensorPowLeftModSection L M (k₀ a + (K - k₀ a)) (U j)
          (L.obj.presheaf.map (U j).leTop.op (s j)) (gen j l) := by
      rw [map_mulPowModSection, hu₀ a, mulPowModSection_tensorPowLeftModSection]
    have heqK_sec : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (sj : Γ(L.obj, U j)) (g : Γ(M, U j)),
        (eqToIso (congrArg (tensorPowLeftMod L M) hn)).hom.app (U j)
          (tensorPowLeftModSection L M n₁ (U j) sj g) =
          tensorPowLeftModSection L M n₂ (U j) sj g := by
      rintro n₁ _ rfl _ _; rfl
    exact hnat.symm.trans ((congrArg ((eqK a).hom.app (U j)) hres).trans
      (heqK_sec _ _ (Nat.add_sub_cancel' (hle a)) _ _))
  have htP : t ∈ Psub := hPtop Submodule.mem_top
  obtain ⟨z, hz⟩ := htP
  exact ⟨z, hz.trans ht⟩

end SectionExtensionAndTheoremA

/-! ### 4. Projective Serre Vanishing on `Proj (Sym_k M)` -/

section ProjectiveSerreVanishing

variable {k M : Type u} [Field k] [AddCommMonoid M] [Module k M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k M

private noncomputable def twistingSheafMulIso (a b : ℤ) :
    Proj.twistingSheaf 𝒜 a ⊗ Proj.twistingSheaf 𝒜 b ≅ Proj.twistingSheaf 𝒜 (a + b) :=
  Proj.twistingSheafMonoidalIso (_root_.SymmetricAlgebra.ι k M)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M id (by simp)) a b

private noncomputable def twistingSheafNegCancelIso (d : ℕ) :
    Proj.twistingSheaf 𝒜 (d : ℤ) ⊗ Proj.twistingSheaf 𝒜 (-(d : ℤ)) ≅ 𝟙_ (Proj 𝒜).Modules :=
  twistingSheafMulIso (k := k) (M := M) (d : ℤ) (-(d : ℤ)) ≪≫
    eqToIso (by rw [add_neg_cancel]) ≪≫
    (Scheme.Modules.isoOfSheafIso (Proj 𝒜) (Proj.unitIsoTwistingSheafZero 𝒜)).symm

private noncomputable def tensorPowLeftModIsoTwistingSheaf (N : (Proj 𝒜).Modules) :
    ∀ d : ℕ, tensorPowLeftMod ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ N d ≅
      N ⊗ Proj.twistingSheaf 𝒜 (d : ℤ)
  | 0 => (ρ_ N).symm ≪≫ whiskerLeftIso N
      (Scheme.Modules.isoOfSheafIso (Proj 𝒜) (Proj.unitIsoTwistingSheafZero 𝒜))
  | d + 1 =>
    whiskerLeftIso (Proj.twistingSheaf 𝒜 1) (tensorPowLeftModIsoTwistingSheaf N d) ≪≫
      (α_ (Proj.twistingSheaf 𝒜 1) N (Proj.twistingSheaf 𝒜 (d : ℤ))).symm ≪≫
      whiskerRightIso (β_ (Proj.twistingSheaf 𝒜 1) N) (Proj.twistingSheaf 𝒜 (d : ℤ)) ≪≫
      α_ N (Proj.twistingSheaf 𝒜 1) (Proj.twistingSheaf 𝒜 (d : ℤ)) ≪≫
      whiskerLeftIso N (twistingSheafMulIso (k := k) (M := M) 1 (d : ℤ) ≪≫
        eqToIso (congrArg (Proj.twistingSheaf 𝒜) (by omega)))

private lemma isCoherent_twistingSheaf [Module.Finite k M] (d : ℤ) :
    (Proj.twistingSheaf 𝒜 d).IsCoherent := by
  have _ : IsNoetherian (Proj 𝒜) := TauCeti.SymmetricAlgebra.instIsNoetherianProj k M
  have _ : (Proj.twistingSheaf 𝒜 d).IsFinitePresentation := by
    let O : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩
    have _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf) O.obj := O.property
    let Q : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := O.obj
    exact inferInstanceAs Q.IsFinitePresentation
  infer_instance

private lemma shortExact_map_tensorRight_twistingSheaf (d : ℤ)
    {S : ShortComplex (Proj 𝒜).Modules} (hS : S.ShortExact) :
    (S.map (tensorRight (Proj.twistingSheaf 𝒜 d))).ShortExact := by
  let O : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩
  have _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf) O.obj := O.property
  let Q : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := O.obj
  have _ : O.obj.IsLocallyFree := inferInstanceAs Q.IsLocallyFree
  have _ : O.obj.IsFiniteType := inferInstanceAs Q.IsFiniteType
  exact Scheme.Modules.shortExact_map_tensorRight (Proj.twistingSheaf 𝒜 d) hS

private theorem exists_epi_biproduct_twistingSheaf_proj_sym [HasFiniteBiproducts (Proj 𝒜).Modules]
    {r : ℕ} (b : Module.Basis (Fin r) k M) (N : (Proj 𝒜).Modules) [N.IsCoherent] :
    ∃ (K : ℕ) (I : Type) (_ : Fintype I)
      (π : (⨁ fun _ : I ↦ Proj.twistingSheaf 𝒜 (-(K : ℤ))) ⟶ N), Epi π := by
  have _ : Module.Finite k M := Module.Finite.of_basis b
  let L : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  have hamp : (LineBundleClass.mk L).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k M Nat.one_pos
  have _ : CompactSpace (Proj 𝒜) := hamp.compactSpace
  have _ : QuasiSeparatedSpace (Proj 𝒜) := hamp.quasiSeparatedSpace
  let s (j : Fin r) : Γ(L.obj, ⊤) :=
    Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
      ⟨_root_.SymmetricAlgebra.ι k M (b j),
        TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M (b j)⟩
  have hloc (j : Fin r) : L.obj.nonvanishingLocus (s j) =
      Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι k M (b j)) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι k M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M id (by simp)) 1
      ⟨_root_.SymmetricAlgebra.ι k M (b j),
        TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M (b j)⟩
  have hcov : ⨆ j : Fin r, L.obj.nonvanishingLocus (s j) = ⊤ := by
    simp_rw [hloc]
    exact TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M b b.span_eq
  have haff (j : Fin r) : IsAffineOpen (L.obj.nonvanishingLocus (s j)) := by
    rw [hloc j]
    exact Proj.isAffineOpen_basicOpen 𝒜 _
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M (b j)) Nat.one_pos
  obtain ⟨K, I, hI, Φ, hΦ⟩ := exists_epi_biproduct_unit_tensorPowLeftMod L s hcov haff N
  let _ : Fintype I := hI
  let _ : Epi Φ := hΦ
  let eL : (⨁ fun _ : I ↦ Proj.twistingSheaf 𝒜 (-(K : ℤ))) ≅
      (⨁ fun _ : I ↦ 𝟙_ (Proj 𝒜).Modules) ⊗ Proj.twistingSheaf 𝒜 (-(K : ℤ)) :=
    biproduct.mapIso (fun _ ↦ (λ_ (Proj.twistingSheaf 𝒜 (-(K : ℤ)))).symm) ≪≫
      (biproductTensorRightIso (fun _ : I ↦ 𝟙_ (Proj 𝒜).Modules)
        (Proj.twistingSheaf 𝒜 (-(K : ℤ)))).symm
  let eR : tensorPowLeftMod L N K ⊗ Proj.twistingSheaf 𝒜 (-(K : ℤ)) ≅ N :=
    whiskerRightIso (tensorPowLeftModIsoTwistingSheaf (k := k) (M := M) N K) _ ≪≫
      α_ N (Proj.twistingSheaf 𝒜 (K : ℤ)) (Proj.twistingSheaf 𝒜 (-(K : ℤ))) ≪≫
      whiskerLeftIso N (twistingSheafNegCancelIso (k := k) (M := M) K) ≪≫ ρ_ N
  have _ : Epi (Φ ▷ Proj.twistingSheaf 𝒜 (-(K : ℤ))) :=
    epi_whiskerRight_of_epi Φ (Proj.twistingSheaf 𝒜 (-(K : ℤ)))
  exact ⟨K, I, inferInstance, eL.hom ≫ (Φ ▷ Proj.twistingSheaf 𝒜 (-(K : ℤ))) ≫ eR.hom,
    inferInstance⟩

private theorem serre_vanishing_coherent_proj_sym_aux {n : ℕ}
    (b : Module.Basis (Fin (n + 2)) k M) :
    ∀ (d : ℕ) (N : (Proj 𝒜).Modules) [N.IsCoherent] (q : ℕ),
      0 < q → n + 2 ≤ q + d →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (Cohomology (N ⊗ Proj.twistingSheaf 𝒜 m) q)
  | 0, N, _, q, _, hq => by
    refine ⟨0, fun m _ ↦ ?_⟩
    have _ : (Proj.twistingSheaf 𝒜 m).IsQuasicoherent := inferInstance
    exact b.subsingleton_cohomology_proj_of_card_le (N ⊗ Proj.twistingSheaf 𝒜 m) q
      (by simpa using hq)
  | d + 1, N, _, q, hqpos, hqle => by
    have _ : Module.Finite k M := Module.Finite.of_basis b
    have _ : HasFiniteBiproducts (Proj 𝒜).Modules := Abelian.hasFiniteBiproducts
    obtain ⟨K, I, hI, π, hπ⟩ := exists_epi_biproduct_twistingSheaf_proj_sym b N
    let _ : Fintype I := hI
    let _ : Epi π := hπ
    let E : (Proj 𝒜).Modules := ⨁ fun _ : I ↦ Proj.twistingSheaf 𝒜 (-(K : ℤ))
    have _ : E.IsCoherent :=
      isCoherent_biproduct _ fun _ ↦ isCoherent_twistingSheaf (k := k) (M := M) (-(K : ℤ))
    let Ksheaf : (Proj 𝒜).Modules := kernel π
    have _ : Ksheaf.IsCoherent := inferInstance
    let S : ShortComplex (Proj 𝒜).Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π)
        mono_f := inferInstance
        epi_g := inferInstance }
    obtain ⟨m₁, hm₁⟩ := serre_vanishing_coherent_proj_sym_aux b d Ksheaf (q + 1)
      (Nat.succ_pos q) (by omega)
    refine ⟨max m₁ ((K : ℤ) - (n + 1 : ℤ)), fun m hm ↦ ?_⟩
    have hm1 : m₁ ≤ m := (le_max_left _ _).trans hm
    have hm2 : (K : ℤ) - (n + 1 : ℤ) ≤ m := (le_max_right _ _).trans hm
    have hEsub : Subsingleton (Cohomology (E ⊗ Proj.twistingSheaf 𝒜 m) q) := by
      let eE : E ⊗ Proj.twistingSheaf 𝒜 m ≅ ⨁ fun _ : I ↦ Proj.twistingSheaf 𝒜 (-(K : ℤ) + m) :=
        biproductTensorRightIso _ (Proj.twistingSheaf 𝒜 m) ≪≫
          biproduct.mapIso fun _ ↦ twistingSheafMulIso (k := k) (M := M) (-(K : ℤ)) m
      refine (subsingleton_cohomology_congr eE q).mpr ?_
      refine (Scheme.Modules.cohomologyBiproductLinearEquiv k
        (fun _ : I ↦ Proj.twistingSheaf 𝒜 (-(K : ℤ) + m)) q).toEquiv.subsingleton_congr.mpr ?_
      have _ : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-(K : ℤ) + m)) q) :=
        b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by simp; omega) hqpos
      infer_instance
    exact Scheme.Modules.subsingleton_cohomology_X₃
      (shortExact_map_tensorRight_twistingSheaf (k := k) (M := M) m hS)
      q (q + 1) rfl hEsub (hm₁ m hm1)

/-- **Projective Serre vanishing on `Proj (Sym_k M)`** for a finite-dimensional `k`-vector space
`M` of dimension `n + 2` and any coherent sheaf `N`. -/
private theorem serre_vanishing_coherent_proj_sym {n : ℕ} (b : Module.Basis (Fin (n + 2)) k M)
    (N : (Proj 𝒜).Modules) [N.IsCoherent] (q : ℕ) (hq : 0 < q) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (Cohomology (N ⊗ Proj.twistingSheaf 𝒜 m) q) :=
  serre_vanishing_coherent_proj_sym_aux b (n + 2) N q hq (by omega)

end ProjectiveSerreVanishing

/-! ### 5. Cohomology Vanishing for Projective Frobenius-Split Schemes -/

section FrobeniusSplitVanishing

/-- If `X` is a nonempty projective scheme over a field `k` of prime characteristic `p` such that
every nonzero morphism `𝒪_X ⟶ L` into an invertible sheaf splits after some iterated Frobenius
pushforward, then `H^{i+1}(X, 𝒪_X) = 0` for all `i : ℕ`. -/
theorem subsingleton_cohomology_succ_of_projectiveOver_split (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [Nonempty X]
    (hX0 : (p : Γ(X, ⊤)) = 0)
    (hsplit : ∀ (L : InvertibleSheaf X) (s : 𝟙_ X.Modules ⟶ L.obj), s ≠ 0 →
      ∃ (e : ℕ) (r : (Scheme.Modules.pushforward (X.iterateFrobenius p hX0 e)).obj L.obj ⟶
          𝟙_ X.Modules),
        SheafOfModules.unitToPushforwardObjUnit
            (X.iterateFrobenius p hX0 e).toRingCatSheafHom ≫
          (Scheme.Modules.pushforward (X.iterateFrobenius p hX0 e)).map s ≫ r = 𝟙 _)
    (i : ℕ) : Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)) := by
  obtain ⟨M, hAddM, hModM, hFinM, ι, hι_cl, hι_over⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let _ : AddCommMonoid M := hAddM
  let _ : Module k M := hModM
  let _ : Module.Finite k M := hFinM
  let _ : IsClosedImmersion ι := hι_cl
  let _ : ι.IsOver (Spec (.of k)) := hι_over
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k M
  let r : ℕ := Module.finrank k M
  let b : Module.Basis (Fin r) k M := Module.finBasis k M
  match hr : r with
  | 0 =>
    let b0 : Module.Basis (Fin 0) k M := b.reindex (finCongr hr)
    have hcov := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M b0 b0.span_eq
    have hbot : (⊥ : (Proj 𝒜).Opens) = ⊤ := by simpa using hcov
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : ι.base x ∈ (⊥ : (Proj 𝒜).Opens) := hbot.symm ▸ Opens.mem_top (ι.base x)
    exact hx.elim
  | 1 =>
    let b1 : Module.Basis (Fin 1) k M := b.reindex (finCongr hr)
    have hcov := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M b1 b1.span_eq
    have htop : Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι k M (b1 0)) = ⊤ := by
      simpa [iSup_unique] using hcov
    have haffP : IsAffineOpen (⊤ : (Proj 𝒜).Opens) :=
      htop ▸ Proj.isAffineOpen_basicOpen 𝒜 _
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M (b1 0)) Nat.one_pos
    have _ : IsAffine (⊤ : (Proj 𝒜).Opens).toScheme := haffP
    have _ : IsAffine (Proj 𝒜) :=
      IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq (𝟙 (Proj 𝒜)) (⊤ : (Proj 𝒜).Opens).ι
        (by simp)).hom
    have _ : IsAffine X := isAffine_of_isAffineHom ι
    exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (𝟙_ X.Modules) i
  | n + 2 =>
    let bn : Module.Basis (Fin (n + 2)) k M := b.reindex (finCongr hr)
    have _ : IsNoetherian (Proj 𝒜) := TauCeti.SymmetricAlgebra.instIsNoetherianProj k M
    let N : (Proj 𝒜).Modules := (Scheme.Modules.pushforward ι).obj (𝟙_ X.Modules)
    have _ : N.IsCoherent := inferInstance
    obtain ⟨m₀, hm₀⟩ := serre_vanishing_coherent_proj_sym bn N (i + 1) (Nat.succ_pos i)
    let m : ℕ := max 1 m₀.toNat
    have hm_ge : m₀ ≤ (m : ℤ) := by omega
    obtain ⟨x⟩ := ‹Nonempty X›
    have hcov := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M bn bn.span_eq
    obtain ⟨j, hjx⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top (ι.base x))
    let Om : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 (m : ℤ), inferInstance⟩
    let Em : FiniteLocallyFreeSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 (m : ℤ), by
        have _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf) Om.obj :=
          Om.property
        let Q : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := Om.obj
        exact ⟨inferInstanceAs Q.IsLocallyFree, inferInstanceAs Q.IsFinitePresentation⟩⟩
    let tm : Γ(Om.obj, ⊤) := Proj.toTwistingSheaf 𝒜 (rfl : (m : ℤ) = (m : ℤ)) ⊤
      ⟨_root_.SymmetricAlgebra.ι k M (bn j) ^ m, by
        simpa using SetLike.pow_mem_graded m
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M (bn j))⟩
    have htm_mem : ι.base x ∈ Om.obj.nonvanishingLocus tm := by
      rw [Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι k M)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M)
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M id (by simp)) m]
      exact fun h ↦ hjx ((ι.base x).isPrime.mem_of_pow_mem m h)
    let Lm : InvertibleSheaf X := (InvertibleSheaf.pullback ι).obj Om
    let sSec : Γ(Lm.obj, ⊤) := ι.pullbackSections Om.obj ⊤ tm
    let s : 𝟙_ X.Modules ⟶ Lm.obj := Lm.obj.unitHomEquivTop.symm sSec
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hsec0 : sSec = 0 := by
        have h := congrArg Lm.obj.unitHomEquivTop hs0
        rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_zero] at h
        exact h
      have hxmem : x ∈ Lm.obj.nonvanishingLocus sSec :=
        (SetLike.ext_iff.mp (InvertibleSheaf.nonvanishingLocus_pullbackSections ι Om ⊤ tm) x).mpr
          htm_mem
      rw [hsec0, Scheme.Modules.nonvanishingLocus_zero] at hxmem
      exact hxmem
    obtain ⟨e, rRet, hrRet⟩ := hsplit Lm s hs_ne
    let F := X.iterateFrobenius p hX0 e
    have hFcl : Topology.IsClosedEmbedding F.base := by
      rw [X.iterateFrobenius_base hX0 e]; exact Topology.IsClosedEmbedding.id
    have hNsub : Subsingleton (Cohomology (N ⊗ Om.obj) (i + 1)) := hm₀ (m : ℤ) hm_ge
    have hOmsub : Subsingleton (Cohomology (Om.obj ⊗ N) (i + 1)) :=
      (subsingleton_cohomology_congr (β_ Om.obj N) (i + 1)).mpr hNsub
    have hprojIso : Om.obj ⊗ N ≅ (Scheme.Modules.pushforward ι).obj Lm.obj :=
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso ι Em ≪≫
        (Scheme.Modules.pushforward ι).mapIso
          (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj ι Em).trans
            (InvertibleSheaf.pullback_obj_obj ι Om).symm))
    have hpushι : Subsingleton (Cohomology ((Scheme.Modules.pushforward ι).obj Lm.obj) (i + 1)) :=
      (subsingleton_cohomology_congr hprojIso (i + 1)).mp hOmsub
    have hLm : Subsingleton (Cohomology Lm.obj (i + 1)) :=
      ((cohomologyPushforwardIso ι Lm.obj
        (i + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mp hpushι
    have hFLm : Subsingleton (Cohomology ((Scheme.Modules.pushforward F).obj Lm.obj) (i + 1)) :=
      (subsingleton_cohomology_pushforward_of_isClosedEmbedding F hFcl Lm.obj (i + 1)).mpr hLm
    have hrRet' : (SheafOfModules.unitToPushforwardObjUnit F.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward F).map s) ≫ rRet = 𝟙 (𝟙_ X.Modules) :=
      (Category.assoc _ _ _).trans hrRet
    exact subsingleton_cohomology_of_retract hrRet' (i + 1) hFLm

end FrobeniusSplitVanishing

end AlgebraicGeometry

end
