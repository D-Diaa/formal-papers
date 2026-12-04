module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality

import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# First Singular Homology Quotients, Resolution Diagrams, and Finite-Quotient Combinations

Reusable degree-one singular homology quotient machinery, commutative resolution / open-inclusion
diagram chases in `AddCommGroup` and `TopCat.{0}`, exact GCD quotient identifications for finitely
generated weighted subgroups of `ZMod b`, and nonzero integer linear combination generation in
finite abelian quotients.

## Main declarations

- `TauCeti.HurewiczOne.firstSingularHomology`, `firstSingularHomologyMap`,
  `firstSingularHomologyHomeo`: `H₁(X; ℤ)`, functorial induced maps, homeomorphism isomorphisms,
  and Hurewicz naturality
- `AddMonoidHom.quotientKerEquivOfCompEquiv`, `equivOfCompEquivKerMap`, `equivOfCompEquivKerEq`,
  image/index transport theorems for quotient resolution diagrams, and
  `AddMonoidHom.range_quotientMk'_comp_eq_closure_of_annihilates`
- `TauCeti.HurewiczOne.firstSingularHomologyEquivOfHomeoPair`,
  `firstSingularHomologyEquivOfResolution`, and `TopCat.{0}` specializations
- `ZMod.weightedNatSpan`, `weightedNatSpan_eq_zmultiples_gcd`, `quotientWeightedNatSpanEquiv`,
  `card_quotient_weightedNatSpan`, `index_weightedNatSpan`, `meridianCombination`
- `AddMonoidHom.nonzeroIntCombImage`, `intCombSubgroup`, `zero_mem_nonzeroIntCombImage`,
  `nonzeroIntCombImage_eq_intCombSubgroup`, and sharpness counterexamples
-/

@[expose] public section

namespace TauCeti.HurewiczOne

noncomputable section FirstSingularHomology

open CategoryTheory

/-- The first singular homology group $H_1(X; \mathbb{Z})$ of $X \in \mathrm{TopCat}_0$
(`TopCat.{0}`). -/
abbrev firstSingularHomology (X : TopCat.{0}) : Type :=
  ((TauCeti.singularChains ℤ).obj X).homology 1

/-- Additive homomorphism $H_1(X; \mathbb{Z}) \to_+ H_1(Y; \mathbb{Z})$ induced by $f : X \to Y$. -/
def firstSingularHomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    firstSingularHomology X →+ firstSingularHomology Y :=
  (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map f) 1).hom.toAddMonoidHom

/-- Definitional unfolding of `TauCeti.HurewiczOne.firstSingularHomologyMap` as the underlying
additive homomorphism of degree-one singular homology functoriality. -/
lemma firstSingularHomologyMap_def {X Y : TopCat.{0}} (f : X ⟶ Y) :
    firstSingularHomologyMap f =
      (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map f) 1).hom.toAddMonoidHom :=
  rfl

/-- The identity morphism induces the identity homomorphism on first singular homology. -/
@[simp]
theorem firstSingularHomologyMap_id (X : TopCat.{0}) :
    firstSingularHomologyMap (𝟙 X) = AddMonoidHom.id (firstSingularHomology X) := by
  ext x; rw [firstSingularHomologyMap_def, AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe,
    CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- Composition of continuous maps induces composition on first singular homology. -/
@[simp]
theorem firstSingularHomologyMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    firstSingularHomologyMap (f ≫ g) =
      (firstSingularHomologyMap g).comp (firstSingularHomologyMap f) := by
  ext x; simp only [firstSingularHomologyMap_def, AddMonoidHom.comp_apply,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply]

/-- Naturality of `firstSingularHomologyMap` under the degree-one Hurewicz isomorphism. -/
theorem firstSingularHomologyMap_hurewiczHomologyAddEquiv {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) {x : X}
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    firstSingularHomologyMap f (hurewiczHomologyAddEquiv x a) =
      hurewiczHomologyAddEquiv (f x) (Additive.ofMul (Group.Abelianization.map
        (FundamentalGroup.map f.hom x) a.toMul)) :=
  homologyMap_hurewiczHomologyAddEquiv f a

/-- Isomorphism $H_1(X; \mathbb{Z}) \simeq_+ H_1(Y; \mathbb{Z})$ induced by $e : X \simeq_t Y$. -/
def firstSingularHomologyHomeo {X Y : TopCat.{0}} (e : X ≃ₜ Y) :
    firstSingularHomology X ≃+ firstSingularHomology Y where
  toFun := firstSingularHomologyMap (TopCat.isoOfHomeo e).hom
  invFun := firstSingularHomologyMap (TopCat.isoOfHomeo e).inv
  left_inv x := by
    have h := (firstSingularHomologyMap_comp (TopCat.isoOfHomeo e).hom
      (TopCat.isoOfHomeo e).inv).symm.trans
      (by rw [(TopCat.isoOfHomeo e).hom_inv_id, firstSingularHomologyMap_id])
    exact DFunLike.congr_fun h x
  right_inv y := by
    have h := (firstSingularHomologyMap_comp (TopCat.isoOfHomeo e).inv
      (TopCat.isoOfHomeo e).hom).symm.trans
      (by rw [(TopCat.isoOfHomeo e).inv_hom_id, firstSingularHomologyMap_id])
    exact DFunLike.congr_fun h y
  map_add' := (firstSingularHomologyMap (TopCat.isoOfHomeo e).hom).map_add

/-- The underlying function of `TauCeti.HurewiczOne.firstSingularHomologyHomeo e` is
`TauCeti.HurewiczOne.firstSingularHomologyMap (TopCat.isoOfHomeo e).hom`. -/
lemma firstSingularHomologyHomeo_def {X Y : TopCat.{0}} (e : X ≃ₜ Y) :
    (firstSingularHomologyHomeo e : firstSingularHomology X → firstSingularHomology Y) =
      firstSingularHomologyMap (TopCat.isoOfHomeo e).hom := rfl

/-- The underlying additive homomorphism of `TauCeti.HurewiczOne.firstSingularHomologyHomeo e` is
`TauCeti.HurewiczOne.firstSingularHomologyMap` of the forward continuous map of `e`. -/
lemma firstSingularHomologyHomeo_toAddMonoidHom {X Y : TopCat.{0}} (e : X ≃ₜ Y) :
    (firstSingularHomologyHomeo e).toAddMonoidHom =
      firstSingularHomologyMap (TopCat.ofHom (e : C(X, Y))) := rfl

/-- The underlying additive homomorphism of `(firstSingularHomologyHomeo e).symm` is
`TauCeti.HurewiczOne.firstSingularHomologyMap` of the inverse continuous map of `e`. -/
lemma firstSingularHomologyHomeo_symm_toAddMonoidHom {X Y : TopCat.{0}} (e : X ≃ₜ Y) :
    (firstSingularHomologyHomeo e).symm.toAddMonoidHom =
      firstSingularHomologyMap (TopCat.ofHom (e.symm : C(Y, X))) := rfl

/-- Evaluation of `TauCeti.HurewiczOne.firstSingularHomologyHomeo e` on a homology class equals
`TauCeti.HurewiczOne.firstSingularHomologyMap` of the forward continuous map of `e`. -/
@[simp, grind =]
lemma firstSingularHomologyHomeo_apply {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    (x : firstSingularHomology X) :
    firstSingularHomologyHomeo e x = firstSingularHomologyMap (TopCat.ofHom (e : C(X, Y))) x := rfl

/-- Evaluation of `(TauCeti.HurewiczOne.firstSingularHomologyHomeo e).symm` on a homology class
equals `TauCeti.HurewiczOne.firstSingularHomologyMap` of the inverse continuous map of `e`. -/
@[simp, grind =]
lemma firstSingularHomologyHomeo_symm_apply {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    (y : firstSingularHomology Y) :
    (firstSingularHomologyHomeo e).symm y =
      firstSingularHomologyMap (TopCat.ofHom (e.symm : C(Y, X))) y := rfl

/-- The identity homeomorphism induces the identity isomorphism on first singular homology. -/
@[simp]
theorem firstSingularHomologyHomeo_refl (X : TopCat.{0}) :
    firstSingularHomologyHomeo (Homeomorph.refl X) = AddEquiv.refl (firstSingularHomology X) := by
  ext x; change firstSingularHomologyMap (𝟙 X) x = x
  rw [firstSingularHomologyMap_id, AddMonoidHom.id_apply]

/-- Composition of homeomorphisms induces composition on first singular homology. -/
@[simp]
theorem firstSingularHomologyHomeo_trans {X Y Z : TopCat.{0}} (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    firstSingularHomologyHomeo (e₁.trans e₂) =
      (firstSingularHomologyHomeo e₁).trans (firstSingularHomologyHomeo e₂) := by
  ext x
  change firstSingularHomologyMap (TopCat.ofHom (e₁ : C(X, Y)) ≫ TopCat.ofHom (e₂ : C(Y, Z))) x = _
  simp only [firstSingularHomologyMap_comp, AddMonoidHom.comp_apply, AddEquiv.trans_apply,
    firstSingularHomologyHomeo_apply]

/-- Reversing a homeomorphism yields the inverse isomorphism on first singular homology. -/
@[simp]
theorem firstSingularHomologyHomeo_symm {X Y : TopCat.{0}} (e : X ≃ₜ Y) :
    firstSingularHomologyHomeo e.symm = (firstSingularHomologyHomeo e).symm := by ext y; rfl

end FirstSingularHomology

end TauCeti.HurewiczOne

namespace AddMonoidHom

noncomputable section QuotientDiagramChase

section BaseQuotient

variable {B₀ B₁ B₂ : Type*} [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
  (j : B₁ →+ B₀) (hj : Function.Surjective j) (σB : B₁ ≃+ B₂)

/-- Canonical equivalence $B_2 / \ker(j \circ \sigma_B^{-1}) \simeq_+ B_0$. -/
def quotientKerEquivOfCompEquiv : B₂ ⧸ (j.comp σB.symm.toAddMonoidHom).ker ≃+ B₀ :=
  QuotientAddGroup.quotientKerEquivOfSurjective (j.comp σB.symm.toAddMonoidHom)
    (hj.comp σB.symm.surjective)

/-- Definitional unfolding of `AddMonoidHom.quotientKerEquivOfCompEquiv` via
`QuotientAddGroup.quotientKerEquivOfSurjective`. -/
lemma quotientKerEquivOfCompEquiv_def :
    quotientKerEquivOfCompEquiv j hj σB =
      QuotientAddGroup.quotientKerEquivOfSurjective (j.comp σB.symm.toAddMonoidHom)
        (hj.comp σB.symm.surjective) := rfl

/-- Evaluation of `AddMonoidHom.quotientKerEquivOfCompEquiv` on a quotient coset
`QuotientAddGroup.mk x` yields $j(\sigma_B^{-1}(x))$. -/
@[grind =]
lemma quotientKerEquivOfCompEquiv_mk (x : B₂) :
    quotientKerEquivOfCompEquiv j hj σB (QuotientAddGroup.mk x) = j (σB.symm x) := rfl

/-- Evaluation of `(AddMonoidHom.quotientKerEquivOfCompEquiv j hj σB).symm` on $j(x)$ yields the
quotient coset of $\sigma_B(x)$. -/
@[grind =]
lemma quotientKerEquivOfCompEquiv_symm_apply (x : B₁) :
    (quotientKerEquivOfCompEquiv j hj σB).symm (j x) = QuotientAddGroup.mk (σB x) := by
  apply (quotientKerEquivOfCompEquiv j hj σB).injective
  rw [AddEquiv.apply_symm_apply, quotientKerEquivOfCompEquiv_mk, AddEquiv.symm_apply_apply]

/-- Composing `AddMonoidHom.quotientKerEquivOfCompEquiv` with the canonical quotient projection
recovers $j \circ \sigma_B^{-1}$. -/
lemma quotientKerEquivOfCompEquiv_comp_mk' :
    (quotientKerEquivOfCompEquiv j hj σB).toAddMonoidHom.comp
        (QuotientAddGroup.mk' (j.comp σB.symm.toAddMonoidHom).ker) =
      j.comp σB.symm.toAddMonoidHom := by ext x; rfl

end BaseQuotient

/-- **Span-decomposition / meridian-annihilation lemma**: if $S \cup M$ generates $A_2$ and
$i(M) \subseteq K$, then the image of $\pi_K \circ i$ in $B_2 / K$ is generated by
$(\pi_K \circ i)(S)$. -/
theorem range_quotientMk'_comp_eq_closure_of_annihilates
    {A₂ B₂ : Type*} [AddCommGroup A₂] [AddCommGroup B₂]
    (i : A₂ →+ B₂) (K : AddSubgroup B₂) (S M : Set A₂)
    (hgen : AddSubgroup.closure (S ∪ M) = ⊤) (hann : ∀ m ∈ M, i m ∈ K) :
    ((QuotientAddGroup.mk' K).comp i).range =
      AddSubgroup.closure ((QuotientAddGroup.mk' K ∘ i) '' S) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    refine AddSubgroup.closure_induction (p := fun x _ ↦
        (QuotientAddGroup.mk' K) (i x) ∈ AddSubgroup.closure ((QuotientAddGroup.mk' K ∘ i) '' S))
      ?_ (by simp only [map_zero]; exact zero_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add]; exact add_mem hx hy)
      (fun _ _ hx ↦ by rw [map_neg, map_neg]; exact neg_mem hx)
      (hgen.symm ▸ AddSubgroup.mem_top a)
    rintro x (hxS | hxM)
    · exact AddSubgroup.subset_closure ⟨x, hxS, rfl⟩
    · rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff (i x)).mpr (hann x hxM)]
      exact zero_mem _
  · rw [AddSubgroup.closure_le]; rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩

section EquivariantTransport

variable {B₀ B₁ B₂ B₀' B₁' B₂' : Type*}
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
  [AddCommGroup B₀'] [AddCommGroup B₁'] [AddCommGroup B₂']
  (j : B₁ →+ B₀) (hj : Function.Surjective j) (σB : B₁ ≃+ B₂)
  (j' : B₁' →+ B₀') (hj' : Function.Surjective j') (σB' : B₁' ≃+ B₂') (hB : B₂ ≃+ B₂')
  (hker : (j.comp σB.symm.toAddMonoidHom).ker.map hB.toAddMonoidHom =
    (j'.comp σB'.symm.toAddMonoidHom).ker)

/-- Induced additive isomorphism $B_0 \simeq_+ B_0'$ from $h_B : B_2 \simeq_+ B_2'$ preserving
quotient kernels. -/
def equivOfCompEquivKerMap : B₀ ≃+ B₀' :=
  (quotientKerEquivOfCompEquiv j hj σB).symm.trans
    ((QuotientAddGroup.congr (j.comp σB.symm.toAddMonoidHom).ker
      (j'.comp σB'.symm.toAddMonoidHom).ker hB hker).trans
      (quotientKerEquivOfCompEquiv j' hj' σB'))

/-- Definitional unfolding of `AddMonoidHom.equivOfCompEquivKerMap` as a composite of quotient
equivalences. -/
lemma equivOfCompEquivKerMap_def :
    equivOfCompEquivKerMap j hj σB j' hj' σB' hB hker =
      (quotientKerEquivOfCompEquiv j hj σB).symm.trans
        ((QuotientAddGroup.congr (j.comp σB.symm.toAddMonoidHom).ker
          (j'.comp σB'.symm.toAddMonoidHom).ker hB hker).trans
          (quotientKerEquivOfCompEquiv j' hj' σB')) := rfl

/-- Evaluation of `AddMonoidHom.equivOfCompEquivKerMap` on $j(x)$ yields
$j'((\sigma_B')^{-1}(h_B(\sigma_B(x))))$. -/
@[simp, grind =]
lemma equivOfCompEquivKerMap_apply_map (x : B₁) :
    equivOfCompEquivKerMap j hj σB j' hj' σB' hB hker (j x) = j' (σB'.symm (hB (σB x))) := by
  rw [equivOfCompEquivKerMap_def, AddEquiv.trans_apply, AddEquiv.trans_apply,
    quotientKerEquivOfCompEquiv_symm_apply]; rfl

/-- Evaluation of the inverse of `AddMonoidHom.equivOfCompEquivKerMap` on $j'(x')$ yields
$j(\sigma_B^{-1}(h_B^{-1}(\sigma_B'(x'))))$. -/
@[simp, grind =]
lemma equivOfCompEquivKerMap_symm_apply_map (x' : B₁') :
    (equivOfCompEquivKerMap j hj σB j' hj' σB' hB hker).symm (j' x') =
      j (σB.symm (hB.symm (σB' x'))) := by
  apply (equivOfCompEquivKerMap j hj σB j' hj' σB' hB hker).injective
  rw [AddEquiv.apply_symm_apply, equivOfCompEquivKerMap_apply_map, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

end EquivariantTransport

section ResolutionIndependence

variable {B₀ B₁ B₂ B₀' B₁' : Type*}
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
  [AddCommGroup B₀'] [AddCommGroup B₁']
  (j : B₁ →+ B₀) (hj : Function.Surjective j) (σB : B₁ ≃+ B₂)
  (j' : B₁' →+ B₀') (hj' : Function.Surjective j') (σB' : B₁' ≃+ B₂)
  (hker : (j.comp σB.symm.toAddMonoidHom).ker = (j'.comp σB'.symm.toAddMonoidHom).ker)

/-- Canonical transport isomorphism $B_0 \simeq_+ B_0'$ between two resolutions sharing $B_2$ and
kernel. -/
def equivOfCompEquivKerEq : B₀ ≃+ B₀' :=
  equivOfCompEquivKerMap j hj σB j' hj' σB' (AddEquiv.refl B₂) (by rw [hker]; ext z; simp)

/-- Definitional unfolding of `AddMonoidHom.equivOfCompEquivKerEq` as
`AddMonoidHom.equivOfCompEquivKerMap` along `AddEquiv.refl B₂`. -/
lemma equivOfCompEquivKerEq_def :
    equivOfCompEquivKerEq j hj σB j' hj' σB' hker =
      equivOfCompEquivKerMap j hj σB j' hj' σB' (AddEquiv.refl B₂)
        (by rw [hker]; ext z; simp) := rfl

/-- Evaluation of `AddMonoidHom.equivOfCompEquivKerEq` on $j(x)$ yields
$j'((\sigma_B')^{-1}(\sigma_B(x)))$. -/
@[simp, grind =]
lemma equivOfCompEquivKerEq_apply_map (x : B₁) :
    equivOfCompEquivKerEq j hj σB j' hj' σB' hker (j x) = j' (σB'.symm (σB x)) :=
  equivOfCompEquivKerMap_apply_map j hj σB j' hj' σB' (AddEquiv.refl B₂) _ x

/-- Evaluation of the inverse of `AddMonoidHom.equivOfCompEquivKerEq` on $j'(x')$ yields
$j(\sigma_B^{-1}(\sigma_B'(x')))$. -/
@[simp, grind =]
lemma equivOfCompEquivKerEq_symm_apply_map (x' : B₁') :
    (equivOfCompEquivKerEq j hj σB j' hj' σB' hker).symm (j' x') = j (σB.symm (σB' x')) :=
  equivOfCompEquivKerMap_symm_apply_map j hj σB j' hj' σB' (AddEquiv.refl B₂) _ x'

end ResolutionIndependence

section DiagramChases

variable {A₀ A₁ A₂ B₀ B₁ B₂ : Type*}
  [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
  (jF : A₁ →+ A₀) (hjF : Function.Surjective jF) (iHat : A₀ →+ B₀) (iTilde : A₁ →+ B₁)
  (σF : A₁ ≃+ A₂) (σB : B₁ ≃+ B₂) (j : B₁ →+ B₀) (hj : Function.Surjective j) (i : A₂ →+ B₂)
  (hcomm₁ : iHat.comp jF = j.comp iTilde)
  (hcomm₂ : i.comp σF.toAddMonoidHom = σB.toAddMonoidHom.comp iTilde)
include hjF hj hcomm₁ hcomm₂

/-- **Image characterization in a commutative quotient resolution diagram**:
$\mathrm{im}(\hat{\imath})$ is the transport of the quotient image of $i$ along
`quotientKerEquivOfCompEquiv`. -/
theorem range_eq_map_quotientKerEquivOfCompEquiv :
    iHat.range =
      (i.range.map (QuotientAddGroup.mk' (j.comp σB.symm.toAddMonoidHom).ker)).map
        (quotientKerEquivOfCompEquiv j hj σB).toAddMonoidHom := by
  ext y; simp only [mem_range, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom,
    QuotientAddGroup.mk'_apply]
  constructor
  · rintro ⟨a₀, rfl⟩; obtain ⟨a₁, rfl⟩ := hjF a₀
    refine ⟨QuotientAddGroup.mk (i (σF a₁)), ⟨i (σF a₁), ⟨σF a₁, rfl⟩, rfl⟩, ?_⟩
    have h₁ : iHat (jF a₁) = j (iTilde a₁) := DFunLike.congr_fun hcomm₁ a₁
    have h₂ : i (σF a₁) = σB (iTilde a₁) := DFunLike.congr_fun hcomm₂ a₁
    rw [quotientKerEquivOfCompEquiv_mk, h₂, AddEquiv.symm_apply_apply, h₁]
  · rintro ⟨_, ⟨_, ⟨a₂, rfl⟩, rfl⟩, rfl⟩; refine ⟨jF (σF.symm a₂), ?_⟩
    have h₁ : iHat (jF (σF.symm a₂)) = j (iTilde (σF.symm a₂)) :=
      DFunLike.congr_fun hcomm₁ (σF.symm a₂)
    have h₂ : i a₂ = σB (iTilde (σF.symm a₂)) := by
      simpa only [comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply] using
        DFunLike.congr_fun hcomm₂ (σF.symm a₂)
    rw [quotientKerEquivOfCompEquiv_mk, h₁, h₂, AddEquiv.symm_apply_apply]

/-- Equivalent form transporting $\mathrm{im}(\hat{\imath})$ back to
$B_2 / \ker(j \circ \sigma_B^{-1})$. -/
theorem range_map_quotientKerEquivOfCompEquiv_symm :
    iHat.range.map (quotientKerEquivOfCompEquiv j hj σB).symm.toAddMonoidHom =
      ((QuotientAddGroup.mk' (j.comp σB.symm.toAddMonoidHom).ker).comp i).range := by
  rw [range_eq_map_quotientKerEquivOfCompEquiv jF hjF iHat iTilde σF σB j hj i hcomm₁ hcomm₂,
    AddSubgroup.map_map, range_comp]
  have hid : (quotientKerEquivOfCompEquiv j hj σB).symm.toAddMonoidHom.comp
      (quotientKerEquivOfCompEquiv j hj σB).toAddMonoidHom = AddMonoidHom.id _ :=
    AddMonoidHom.ext (quotientKerEquivOfCompEquiv j hj σB).symm_apply_apply
  rw [hid, AddSubgroup.map_id]

/-- **Index preservation in a commutative quotient resolution diagram**. -/
theorem range_index_eq_quotient_comp_range_index :
    iHat.range.index =
      ((QuotientAddGroup.mk' (j.comp σB.symm.toAddMonoidHom).ker).comp i).range.index := by
  rw [← range_map_quotientKerEquivOfCompEquiv_symm jF hjF iHat iTilde σF σB j hj i hcomm₁ hcomm₂]
  exact (AddSubgroup.index_map_of_bijective
    (quotientKerEquivOfCompEquiv j hj σB).symm.bijective iHat.range).symm

section EquivariantDiagrams

variable {A₀' A₁' A₂' B₀' B₁' B₂' : Type*}
  [AddCommGroup A₀'] [AddCommGroup A₁'] [AddCommGroup A₂']
  [AddCommGroup B₀'] [AddCommGroup B₁'] [AddCommGroup B₂']
  (jF' : A₁' →+ A₀') (hjF' : Function.Surjective jF') (iHat' : A₀' →+ B₀') (iTilde' : A₁' →+ B₁')
  (σF' : A₁' ≃+ A₂') (σB' : B₁' ≃+ B₂') (j' : B₁' →+ B₀') (hj' : Function.Surjective j')
  (i' : A₂' →+ B₂') (hcomm₁' : iHat'.comp jF' = j'.comp iTilde')
  (hcomm₂' : i'.comp σF'.toAddMonoidHom = σB'.toAddMonoidHom.comp iTilde')
  (hA : A₂ ≃+ A₂') (hB : B₂ ≃+ B₂')
  (hinter : i'.comp hA.toAddMonoidHom = hB.toAddMonoidHom.comp i)
  (hker : (j.comp σB.symm.toAddMonoidHom).ker.map hB.toAddMonoidHom =
    (j'.comp σB'.symm.toAddMonoidHom).ker)
include hjF' hj' hcomm₁' hcomm₂' hinter hker

/-- **Equivariant transport of images across base equivalences**. -/
theorem map_range_equivOfCompEquivKerMap :
    iHat.range.map (equivOfCompEquivKerMap j hj σB j' hj' σB' hB hker).toAddMonoidHom =
      iHat'.range := by
  let q := quotientKerEquivOfCompEquiv j hj σB
  let q' := quotientKerEquivOfCompEquiv j' hj' σB'
  let c := QuotientAddGroup.congr (j.comp σB.symm.toAddMonoidHom).ker
    (j'.comp σB'.symm.toAddMonoidHom).ker hB hker
  have hc : (((QuotientAddGroup.mk' (j.comp σB.symm.toAddMonoidHom).ker).comp i).range).map
      c.toAddMonoidHom =
      ((QuotientAddGroup.mk' (j'.comp σB'.symm.toAddMonoidHom).ker).comp i').range := by
    ext y'; simp only [AddSubgroup.mem_map, mem_range, comp_apply, QuotientAddGroup.mk'_apply,
      AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨_, ⟨a₂, rfl⟩, rfl⟩
      exact ⟨hA a₂, congrArg QuotientAddGroup.mk (DFunLike.congr_fun hinter a₂)⟩
    · rintro ⟨a₂', rfl⟩; refine ⟨QuotientAddGroup.mk (i (hA.symm a₂')), ⟨hA.symm a₂', rfl⟩, ?_⟩
      have h := DFunLike.congr_fun hinter (hA.symm a₂')
      simp only [comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply] at h
      exact congrArg QuotientAddGroup.mk h.symm
  have hcomp : (equivOfCompEquivKerMap j hj σB j' hj' σB' hB hker).toAddMonoidHom =
      q'.toAddMonoidHom.comp (c.toAddMonoidHom.comp q.symm.toAddMonoidHom) := rfl
  rw [hcomp, ← AddSubgroup.map_map, ← AddSubgroup.map_map,
    range_map_quotientKerEquivOfCompEquiv_symm jF hjF iHat iTilde σF σB j hj i hcomm₁ hcomm₂, hc,
    range_eq_map_quotientKerEquivOfCompEquiv jF' hjF' iHat' iTilde' σF' σB' j' hj' i' hcomm₁'
      hcomm₂', range_comp]

/-- **Equivariant index preservation**: $[B_0 : \mathrm{im}(\hat{\imath})] =
[B_0' : \mathrm{im}(\hat{\imath}')]$. -/
theorem range_index_eq_of_equivOfCompEquivKerMap :
    iHat.range.index = iHat'.range.index := by
  rw [← map_range_equivOfCompEquivKerMap jF hjF iHat iTilde σF σB j hj i hcomm₁ hcomm₂
    jF' hjF' iHat' iTilde' σF' σB' j' hj' i' hcomm₁' hcomm₂' hA hB hinter hker]
  exact (AddSubgroup.index_map_of_bijective
    (equivOfCompEquivKerMap j hj σB j' hj' σB' hB hker).bijective iHat.range).symm

end EquivariantDiagrams

section ResolutionDiagrams

variable {A₀' A₁' B₀' B₁' : Type*}
  [AddCommGroup A₀'] [AddCommGroup A₁'] [AddCommGroup B₀'] [AddCommGroup B₁']
  (jF' : A₁' →+ A₀') (hjF' : Function.Surjective jF') (iHat' : A₀' →+ B₀') (iTilde' : A₁' →+ B₁')
  (σF' : A₁' ≃+ A₂) (σB' : B₁' ≃+ B₂) (j' : B₁' →+ B₀') (hj' : Function.Surjective j')
  (hcomm₁' : iHat'.comp jF' = j'.comp iTilde')
  (hcomm₂' : i.comp σF'.toAddMonoidHom = σB'.toAddMonoidHom.comp iTilde')
  (hker : (j.comp σB.symm.toAddMonoidHom).ker = (j'.comp σB'.symm.toAddMonoidHom).ker)
include hjF' hj' hcomm₁' hcomm₂' hker

/-- **Independence of resolution**: two quotient resolution diagrams sharing $i$ and kernel in
$B_2$ have images carried onto one another by `equivOfCompEquivKerEq`. -/
theorem map_range_equivOfCompEquivKerEq :
    iHat.range.map (equivOfCompEquivKerEq j hj σB j' hj' σB' hker).toAddMonoidHom =
      iHat'.range :=
  map_range_equivOfCompEquivKerMap jF hjF iHat iTilde σF σB j hj i hcomm₁ hcomm₂
    jF' hjF' iHat' iTilde' σF' σB' j' hj' i hcomm₁' hcomm₂'
    (AddEquiv.refl A₂) (AddEquiv.refl B₂) rfl (by rw [hker]; ext z; simp)

/-- **Index independence of resolution**: $[B_0 : \mathrm{im}(\hat{\imath})] =
[B_0' : \mathrm{im}(\hat{\imath}')]$. -/
theorem range_index_eq_of_compEquivKerEq :
    iHat.range.index = iHat'.range.index := by
  rw [← map_range_equivOfCompEquivKerEq jF hjF iHat iTilde σF σB j hj i hcomm₁ hcomm₂
    jF' hjF' iHat' iTilde' σF' σB' j' hj' hcomm₁' hcomm₂' hker]
  exact (AddSubgroup.index_map_of_bijective
    (equivOfCompEquivKerEq j hj σB j' hj' σB' hker).bijective iHat.range).symm

end ResolutionDiagrams

end DiagramChases

end QuotientDiagramChase

end AddMonoidHom

namespace TauCeti.HurewiczOne

noncomputable section TopCatQuotientDiagram

open CategoryTheory

private lemma firstSingularHomologyMap_comm {X Y Z W : TopCat.{0}}
    (f₁ : X ⟶ Y) (g₁ : Y ⟶ W) (f₂ : X ⟶ Z) (g₂ : Z ⟶ W) (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    (firstSingularHomologyMap g₁).comp (firstSingularHomologyMap f₁) =
      (firstSingularHomologyMap g₂).comp (firstSingularHomologyMap f₂) := by
  rw [← firstSingularHomologyMap_comp, ← firstSingularHomologyMap_comp, h]

section TopHomeoPairEquiv

variable {Y₀ Y₁ Y₂ Y₀' Y₁' Y₂' : TopCat.{0}}
  (σB : Y₁ ≃ₜ Y₂) (j : Y₁ ⟶ Y₀) (hj : Function.Surjective (firstSingularHomologyMap j))
  (σB' : Y₁' ≃ₜ Y₂') (j' : Y₁' ⟶ Y₀') (hj' : Function.Surjective (firstSingularHomologyMap j'))
  (hY : Y₂ ≃ₜ Y₂')
  (hker : ((firstSingularHomologyMap j).comp
      (firstSingularHomologyHomeo σB).symm.toAddMonoidHom).ker.map
      (firstSingularHomologyHomeo hY).toAddMonoidHom =
    ((firstSingularHomologyMap j').comp
      (firstSingularHomologyHomeo σB').symm.toAddMonoidHom).ker)

/-- Induced isomorphism $H_1(Y_0; \mathbb{Z}) \simeq_+ H_1(Y_0'; \mathbb{Z})$ along $h_Y$. -/
def firstSingularHomologyEquivOfHomeoPair :
    firstSingularHomology Y₀ ≃+ firstSingularHomology Y₀' :=
  AddMonoidHom.equivOfCompEquivKerMap (firstSingularHomologyMap j) hj
    (firstSingularHomologyHomeo σB) (firstSingularHomologyMap j') hj'
    (firstSingularHomologyHomeo σB') (firstSingularHomologyHomeo hY) hker

/-- Definitional unfolding of `TauCeti.HurewiczOne.firstSingularHomologyEquivOfHomeoPair` via
`AddMonoidHom.equivOfCompEquivKerMap`. -/
lemma firstSingularHomologyEquivOfHomeoPair_def :
    firstSingularHomologyEquivOfHomeoPair σB j hj σB' j' hj' hY hker =
      AddMonoidHom.equivOfCompEquivKerMap (firstSingularHomologyMap j) hj
        (firstSingularHomologyHomeo σB) (firstSingularHomologyMap j') hj'
        (firstSingularHomologyHomeo σB') (firstSingularHomologyHomeo hY) hker := rfl

/-- Evaluation of `TauCeti.HurewiczOne.firstSingularHomologyEquivOfHomeoPair` on $j_*(x)$ yields
$j'_*((\sigma_B')_*^{-1}((h_Y)_*((\sigma_B)_*(x))))$. -/
@[simp, grind =]
lemma firstSingularHomologyEquivOfHomeoPair_apply_map (x : firstSingularHomology Y₁) :
    firstSingularHomologyEquivOfHomeoPair σB j hj σB' j' hj' hY hker
        (firstSingularHomologyMap j x) =
      firstSingularHomologyMap j' ((firstSingularHomologyHomeo σB').symm
        (firstSingularHomologyHomeo hY (firstSingularHomologyHomeo σB x))) :=
  AddMonoidHom.equivOfCompEquivKerMap_apply_map _ hj _ _ hj' _ _ hker x

/-- Evaluation of the inverse of `TauCeti.HurewiczOne.firstSingularHomologyEquivOfHomeoPair` on
$j'_*(x')$ yields $j_*((\sigma_B)_*^{-1}((h_Y)_*^{-1}((\sigma_B')_*(x'))))$. -/
@[simp, grind =]
lemma firstSingularHomologyEquivOfHomeoPair_symm_apply_map (x' : firstSingularHomology Y₁') :
    (firstSingularHomologyEquivOfHomeoPair σB j hj σB' j' hj' hY hker).symm
        (firstSingularHomologyMap j' x') =
      firstSingularHomologyMap j ((firstSingularHomologyHomeo σB).symm
        ((firstSingularHomologyHomeo hY).symm (firstSingularHomologyHomeo σB' x'))) :=
  AddMonoidHom.equivOfCompEquivKerMap_symm_apply_map _ hj _ _ hj' _ _ hker x'

end TopHomeoPairEquiv

section TopResolutionEquiv

variable {Y₀ Y₁ Y₂ Y₀' Y₁' : TopCat.{0}}
  (σB : Y₁ ≃ₜ Y₂) (j : Y₁ ⟶ Y₀) (hj : Function.Surjective (firstSingularHomologyMap j))
  (σB' : Y₁' ≃ₜ Y₂) (j' : Y₁' ⟶ Y₀') (hj' : Function.Surjective (firstSingularHomologyMap j'))
  (hker : ((firstSingularHomologyMap j).comp
      (firstSingularHomologyHomeo σB).symm.toAddMonoidHom).ker =
    ((firstSingularHomologyMap j').comp
      (firstSingularHomologyHomeo σB').symm.toAddMonoidHom).ker)

/-- Canonical isomorphism $H_1(Y_0; \mathbb{Z}) \simeq_+ H_1(Y_0'; \mathbb{Z})$ between two
resolutions sharing $Y_2$ and kernel. -/
def firstSingularHomologyEquivOfResolution :
    firstSingularHomology Y₀ ≃+ firstSingularHomology Y₀' :=
  AddMonoidHom.equivOfCompEquivKerEq (firstSingularHomologyMap j) hj
    (firstSingularHomologyHomeo σB) (firstSingularHomologyMap j') hj'
    (firstSingularHomologyHomeo σB') hker

/-- Definitional unfolding of `TauCeti.HurewiczOne.firstSingularHomologyEquivOfResolution` via
`AddMonoidHom.equivOfCompEquivKerEq`. -/
lemma firstSingularHomologyEquivOfResolution_def :
    firstSingularHomologyEquivOfResolution σB j hj σB' j' hj' hker =
      AddMonoidHom.equivOfCompEquivKerEq (firstSingularHomologyMap j) hj
        (firstSingularHomologyHomeo σB) (firstSingularHomologyMap j') hj'
        (firstSingularHomologyHomeo σB') hker := rfl

/-- Evaluation of `TauCeti.HurewiczOne.firstSingularHomologyEquivOfResolution` on $j_*(x)$ yields
$j'_*((\sigma_B')_*^{-1}((\sigma_B)_*(x)))$. -/
@[simp, grind =]
lemma firstSingularHomologyEquivOfResolution_apply_map (x : firstSingularHomology Y₁) :
    firstSingularHomologyEquivOfResolution σB j hj σB' j' hj' hker
        (firstSingularHomologyMap j x) =
      firstSingularHomologyMap j'
        ((firstSingularHomologyHomeo σB').symm (firstSingularHomologyHomeo σB x)) :=
  AddMonoidHom.equivOfCompEquivKerEq_apply_map _ hj _ _ hj' _ hker x

/-- Evaluation of the inverse of `TauCeti.HurewiczOne.firstSingularHomologyEquivOfResolution` on
$j'_*(x')$ yields $j_*((\sigma_B)_*^{-1}((\sigma_B')_*(x')))$. -/
@[simp, grind =]
lemma firstSingularHomologyEquivOfResolution_symm_apply_map (x' : firstSingularHomology Y₁') :
    (firstSingularHomologyEquivOfResolution σB j hj σB' j' hj' hker).symm
        (firstSingularHomologyMap j' x') =
      firstSingularHomologyMap j
        ((firstSingularHomologyHomeo σB).symm (firstSingularHomologyHomeo σB' x')) :=
  AddMonoidHom.equivOfCompEquivKerEq_symm_apply_map _ hj _ _ hj' _ hker x'

end TopResolutionEquiv

section TopDiagramChases

variable {X₀ X₁ X₂ Y₀ Y₁ Y₂ : TopCat.{0}}
  (jF : X₁ ⟶ X₀) (hjF : Function.Surjective (firstSingularHomologyMap jF))
  (iHat : X₀ ⟶ Y₀) (iTilde : X₁ ⟶ Y₁) (σF : X₁ ≃ₜ X₂) (σB : Y₁ ≃ₜ Y₂)
  (j : Y₁ ⟶ Y₀) (hj : Function.Surjective (firstSingularHomologyMap j)) (i : X₂ ⟶ Y₂)
  (hcomm₁ : jF ≫ iHat = iTilde ≫ j)
  (hcomm₂ : (TopCat.isoOfHomeo σF).hom ≫ i = iTilde ≫ (TopCat.isoOfHomeo σB).hom)
include hjF hj hcomm₁ hcomm₂

/-- **Topological first-homology image characterization** in a `TopCat.{0}` resolution diagram. -/
theorem firstSingularHomology_range_eq_map_quotient :
    (firstSingularHomologyMap iHat).range =
      ((firstSingularHomologyMap i).range.map
        (QuotientAddGroup.mk' ((firstSingularHomologyMap j).comp
          (firstSingularHomologyHomeo σB).symm.toAddMonoidHom).ker)).map
        (AddMonoidHom.quotientKerEquivOfCompEquiv (firstSingularHomologyMap j) hj
          (firstSingularHomologyHomeo σB)).toAddMonoidHom :=
  AddMonoidHom.range_eq_map_quotientKerEquivOfCompEquiv _ hjF _ _ (firstSingularHomologyHomeo σF) _
    _ hj _ (firstSingularHomologyMap_comm jF iHat iTilde j hcomm₁)
    (firstSingularHomologyMap_comm _ i iTilde _ hcomm₂)

/-- Equivalent form transporting $\mathrm{im}(\hat{\imath}_*)$ back to
$H_1(Y_2; \mathbb{Z}) / \ker(j_* \circ (\sigma_B)_*^{-1})$. -/
theorem firstSingularHomology_range_map_quotient_symm :
    (firstSingularHomologyMap iHat).range.map
        (AddMonoidHom.quotientKerEquivOfCompEquiv (firstSingularHomologyMap j) hj
          (firstSingularHomologyHomeo σB)).symm.toAddMonoidHom =
      ((QuotientAddGroup.mk' ((firstSingularHomologyMap j).comp
        (firstSingularHomologyHomeo σB).symm.toAddMonoidHom).ker).comp
        (firstSingularHomologyMap i)).range :=
  AddMonoidHom.range_map_quotientKerEquivOfCompEquiv_symm _ hjF _ _ (firstSingularHomologyHomeo σF)
    _ _ hj _ (firstSingularHomologyMap_comm jF iHat iTilde j hcomm₁)
    (firstSingularHomologyMap_comm _ i iTilde _ hcomm₂)

/-- **Topological first-homology index preservation** in a `TopCat.{0}` resolution diagram. -/
theorem firstSingularHomology_range_index_eq :
    (firstSingularHomologyMap iHat).range.index =
      ((QuotientAddGroup.mk' ((firstSingularHomologyMap j).comp
        (firstSingularHomologyHomeo σB).symm.toAddMonoidHom).ker).comp
        (firstSingularHomologyMap i)).range.index :=
  AddMonoidHom.range_index_eq_quotient_comp_range_index _ hjF _ _ (firstSingularHomologyHomeo σF) _
    _ hj _ (firstSingularHomologyMap_comm jF iHat iTilde j hcomm₁)
    (firstSingularHomologyMap_comm _ i iTilde _ hcomm₂)

section TopHomeoPair

variable {X₀' X₁' X₂' Y₀' Y₁' Y₂' : TopCat.{0}}
  (jF' : X₁' ⟶ X₀') (hjF' : Function.Surjective (firstSingularHomologyMap jF'))
  (iHat' : X₀' ⟶ Y₀') (iTilde' : X₁' ⟶ Y₁') (σF' : X₁' ≃ₜ X₂') (σB' : Y₁' ≃ₜ Y₂')
  (j' : Y₁' ⟶ Y₀') (hj' : Function.Surjective (firstSingularHomologyMap j')) (i' : X₂' ⟶ Y₂')
  (hcomm₁' : jF' ≫ iHat' = iTilde' ≫ j')
  (hcomm₂' : (TopCat.isoOfHomeo σF').hom ≫ i' = iTilde' ≫ (TopCat.isoOfHomeo σB').hom)
  (hX : X₂ ≃ₜ X₂') (hY : Y₂ ≃ₜ Y₂')
  (hinter : (TopCat.isoOfHomeo hX).hom ≫ i' = i ≫ (TopCat.isoOfHomeo hY).hom)
  (hker : ((firstSingularHomologyMap j).comp
      (firstSingularHomologyHomeo σB).symm.toAddMonoidHom).ker.map
      (firstSingularHomologyHomeo hY).toAddMonoidHom =
    ((firstSingularHomologyMap j').comp
      (firstSingularHomologyHomeo σB').symm.toAddMonoidHom).ker)
include hjF' hj' hcomm₁' hcomm₂' hinter hker

/-- **Equivariant transport of first-homology images across homeomorphic bases**. -/
theorem firstSingularHomology_map_range_equivOfHomeoPair :
    (firstSingularHomologyMap iHat).range.map
        (firstSingularHomologyEquivOfHomeoPair σB j hj σB' j' hj' hY hker).toAddMonoidHom =
      (firstSingularHomologyMap iHat').range :=
  AddMonoidHom.map_range_equivOfCompEquivKerMap _ hjF _ _ (firstSingularHomologyHomeo σF) _ _ hj _
    (firstSingularHomologyMap_comm jF iHat iTilde j hcomm₁)
    (firstSingularHomologyMap_comm _ i iTilde _ hcomm₂)
    _ hjF' _ _ (firstSingularHomologyHomeo σF') _ _ hj' _
    (firstSingularHomologyMap_comm jF' iHat' iTilde' j' hcomm₁')
    (firstSingularHomologyMap_comm _ i' iTilde' _ hcomm₂')
    (firstSingularHomologyHomeo hX) _ (firstSingularHomologyMap_comm _ i' i _ hinter) hker

/-- **Equivariant first-homology index preservation across homeomorphic bases**. -/
theorem firstSingularHomology_range_index_eq_of_homeoPair :
    (firstSingularHomologyMap iHat).range.index = (firstSingularHomologyMap iHat').range.index :=
  AddMonoidHom.range_index_eq_of_equivOfCompEquivKerMap _ hjF _ _ (firstSingularHomologyHomeo σF)
    (firstSingularHomologyHomeo σB) _ hj _
    (firstSingularHomologyMap_comm jF iHat iTilde j hcomm₁)
    (firstSingularHomologyMap_comm _ i iTilde _ hcomm₂)
    _ hjF' _ _ (firstSingularHomologyHomeo σF') (firstSingularHomologyHomeo σB') _ hj' _
    (firstSingularHomologyMap_comm jF' iHat' iTilde' j' hcomm₁')
    (firstSingularHomologyMap_comm _ i' iTilde' _ hcomm₂')
    (firstSingularHomologyHomeo hX) (firstSingularHomologyHomeo hY)
    (firstSingularHomologyMap_comm _ i' i _ hinter) hker

end TopHomeoPair

section TopResolution

variable {X₀' X₁' Y₀' Y₁' : TopCat.{0}}
  (jF' : X₁' ⟶ X₀') (hjF' : Function.Surjective (firstSingularHomologyMap jF'))
  (iHat' : X₀' ⟶ Y₀') (iTilde' : X₁' ⟶ Y₁') (σF' : X₁' ≃ₜ X₂) (σB' : Y₁' ≃ₜ Y₂)
  (j' : Y₁' ⟶ Y₀') (hj' : Function.Surjective (firstSingularHomologyMap j'))
  (hcomm₁' : jF' ≫ iHat' = iTilde' ≫ j')
  (hcomm₂' : (TopCat.isoOfHomeo σF').hom ≫ i = iTilde' ≫ (TopCat.isoOfHomeo σB').hom)
  (hker : ((firstSingularHomologyMap j).comp
      (firstSingularHomologyHomeo σB).symm.toAddMonoidHom).ker =
    ((firstSingularHomologyMap j').comp
      (firstSingularHomologyHomeo σB').symm.toAddMonoidHom).ker)
include hjF' hj' hcomm₁' hcomm₂' hker

/-- **Resolution independence on first singular homology**. -/
theorem firstSingularHomology_map_range_equivOfResolution :
    (firstSingularHomologyMap iHat).range.map
        (firstSingularHomologyEquivOfResolution σB j hj σB' j' hj' hker).toAddMonoidHom =
      (firstSingularHomologyMap iHat').range :=
  AddMonoidHom.map_range_equivOfCompEquivKerEq _ hjF _ _ (firstSingularHomologyHomeo σF) _ _ hj _
    (firstSingularHomologyMap_comm jF iHat iTilde j hcomm₁)
    (firstSingularHomologyMap_comm _ i iTilde _ hcomm₂)
    _ hjF' _ _ (firstSingularHomologyHomeo σF') _ _ hj'
    (firstSingularHomologyMap_comm jF' iHat' iTilde' j' hcomm₁')
    (firstSingularHomologyMap_comm _ i iTilde' _ hcomm₂') hker

/-- **Index independence of topological resolutions**. -/
theorem firstSingularHomology_range_index_eq_of_resolution :
    (firstSingularHomologyMap iHat).range.index = (firstSingularHomologyMap iHat').range.index :=
  AddMonoidHom.range_index_eq_of_compEquivKerEq _ hjF _ _ (firstSingularHomologyHomeo σF)
    (firstSingularHomologyHomeo σB) _ hj _
    (firstSingularHomologyMap_comm jF iHat iTilde j hcomm₁)
    (firstSingularHomologyMap_comm _ i iTilde _ hcomm₂)
    _ hjF' _ _ (firstSingularHomologyHomeo σF') (firstSingularHomologyHomeo σB') _ hj'
    (firstSingularHomologyMap_comm jF' iHat' iTilde' j' hcomm₁')
    (firstSingularHomologyMap_comm _ i iTilde' _ hcomm₂') hker

end TopResolution

end TopDiagramChases

/-- Topological specialization of `AddMonoidHom.range_quotientMk'_comp_eq_closure_of_annihilates`.
-/
theorem firstSingularHomology_range_quotientMk'_comp_eq_closure_of_annihilates
    {X₂ Y₂ : TopCat.{0}} (i : X₂ ⟶ Y₂) (K : AddSubgroup (firstSingularHomology Y₂))
    (S M : Set (firstSingularHomology X₂))
    (hgen : AddSubgroup.closure (S ∪ M) = ⊤)
    (hann : ∀ m ∈ M, firstSingularHomologyMap i m ∈ K) :
    ((QuotientAddGroup.mk' K).comp (firstSingularHomologyMap i)).range =
      AddSubgroup.closure ((QuotientAddGroup.mk' K ∘ firstSingularHomologyMap i) '' S) :=
  AddMonoidHom.range_quotientMk'_comp_eq_closure_of_annihilates _ K S M hgen hann

end TopCatQuotientDiagram

section MeridianCombination

/-- Weighted sum $\sum_i w_i \cdot m_i$ in an additive commutative monoid with `ℕ`-weights. -/
def meridianCombination {G : Type*} [AddCommMonoid G] {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (m : ι → G) : G := ∑ i, w i • m i

/-- Definitional unfolding of `TauCeti.HurewiczOne.meridianCombination` as the finite weighted sum
$\sum_i w_i \cdot m_i$. -/
lemma meridianCombination_def {G : Type*} [AddCommMonoid G] {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (m : ι → G) : meridianCombination w m = ∑ i, w i • m i := rfl

/-- Additive monoid homomorphisms preserve `TauCeti.HurewiczOne.meridianCombination`. -/
@[simp, grind =]
theorem map_meridianCombination {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {ι : Type*} [Fintype ι] (f : G →+ H) (w : ι → ℕ) (m : ι → G) :
    f (meridianCombination w m) = meridianCombination w (f ∘ m) := by
  simp only [meridianCombination_def, map_sum, map_nsmul, Function.comp_apply]

end MeridianCombination

end TauCeti.HurewiczOne

namespace ZMod

section WeightedNatSpan

/-- The additive subgroup of `ZMod b` generated by $\{(w_p \bmod b) \mid p \in \iota\}$. -/
def weightedNatSpan (b : ℕ) {ι : Type*} (w : ι → ℕ) : AddSubgroup (ZMod b) :=
  AddSubgroup.closure (Set.range fun p ↦ ((w p : ℕ) : ZMod b))

/-- Definitional unfolding of `ZMod.weightedNatSpan` as the subgroup closure of the weight residues
modulo $b$. -/
lemma weightedNatSpan_def (b : ℕ) {ι : Type*} (w : ι → ℕ) :
    weightedNatSpan b w = AddSubgroup.closure (Set.range fun p ↦ ((w p : ℕ) : ZMod b)) := rfl

/-- Kernel of `ZMod b →+ ZMod (Nat.gcd b d)` is generated by `(d : ZMod b)`. -/
theorem ker_castHom_gcd (b d : ℕ) :
    (ZMod.castHom (Nat.gcd_dvd_left b d) (ZMod (Nat.gcd b d))).toAddMonoidHom.ker =
      AddSubgroup.zmultiples ((d : ℕ) : ZMod b) := by
  ext x; rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx; obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; rw [map_intCast] at hx
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n (Nat.gcd b d)).mp hx
    refine ⟨Nat.gcdB b d * q, ?_⟩
    have hn : (n : ZMod b) = (((b : ℤ) * Nat.gcdA b d + (d : ℤ) * Nat.gcdB b d) * q : ℤ) := by
      rw [← Nat.gcd_eq_gcd_ab b d, ← hq]
    rw [hn, zsmul_eq_mul]; push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]; ring
  · rintro ⟨k, rfl⟩; rw [zsmul_eq_mul, map_mul, map_natCast,
      (ZMod.natCast_eq_zero_iff d (Nat.gcd b d)).mpr (Nat.gcd_dvd_right b d), mul_zero]

private lemma finset_gcd_mem_weightedNatSpan {ι : Type*} (b : ℕ) (w : ι → ℕ) (s : Finset ι) :
    ((s.gcd w : ℕ) : ZMod b) ∈ weightedNatSpan b w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.gcd_empty, Nat.cast_zero]; exact zero_mem _
  | @insert a s _ ih =>
    rw [Finset.gcd_insert]; set g : ℕ := s.gcd w
    have hcast : ((Nat.gcd (w a) g : ℕ) : ZMod b) =
        Nat.gcdA (w a) g • ((w a : ℕ) : ZMod b) + Nat.gcdB (w a) g • ((g : ℕ) : ZMod b) := by
      have h1 := congrArg (Int.cast : ℤ → ZMod b) (Nat.gcd_eq_gcd_ab (w a) g)
      push_cast at h1; simpa only [zsmul_eq_mul, mul_comm] using h1
    change ((Nat.gcd (w a) g : ℕ) : ZMod b) ∈ weightedNatSpan b w; rw [hcast]
    exact add_mem (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self a)) _) (zsmul_mem ih _)

/-- For finite $w : \iota \to \mathbb{N}$, `weightedNatSpan b w` is generated by $\gcd_p w_p$. -/
theorem weightedNatSpan_eq_zmultiples_gcd {ι : Type*} [Fintype ι] (b : ℕ) (w : ι → ℕ) :
    weightedNatSpan b w = AddSubgroup.zmultiples ((Finset.univ.gcd w : ℕ) : ZMod b) := by
  apply le_antisymm
  · rw [weightedNatSpan_def, AddSubgroup.closure_le]; rintro _ ⟨p, rfl⟩
    obtain ⟨k, hk⟩ := Finset.gcd_dvd (f := w) (Finset.mem_univ p)
    exact ⟨(k : ℤ), by dsimp only; rw [hk, Nat.cast_mul, zsmul_eq_mul, Int.cast_natCast, mul_comm]⟩
  · rw [AddSubgroup.zmultiples_le]; exact finset_gcd_mem_weightedNatSpan b w Finset.univ

/-- Membership in `ZMod.weightedNatSpan b w` via reduction modulo $\gcd(b, \gcd_p w_p)$. -/
@[simp, grind =]
theorem mem_weightedNatSpan_iff {ι : Type*} [Fintype ι] (b : ℕ) (w : ι → ℕ) (x : ZMod b) :
    x ∈ weightedNatSpan b w ↔ (ZMod.cast x : ZMod (Nat.gcd b (Finset.univ.gcd w))) = 0 := by
  rw [weightedNatSpan_eq_zmultiples_gcd, ← ker_castHom_gcd, AddMonoidHom.mem_ker,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, ZMod.castHom_apply]

/-- Membership in `ZMod.weightedNatSpan b w` as integer multiples of $\gcd_{p \in \iota} w_p$. -/
theorem mem_weightedNatSpan_iff_zmultiples {ι : Type*} [Fintype ι] (b : ℕ) (w : ι → ℕ)
    (x : ZMod b) :
    x ∈ weightedNatSpan b w ↔ ∃ k : ℤ, k • ((Finset.univ.gcd w : ℕ) : ZMod b) = x := by
  rw [weightedNatSpan_eq_zmultiples_gcd, AddSubgroup.mem_zmultiples_iff]

/-- **Exact GCD quotient isomorphism**: $(\mathbb{Z}/b\mathbb{Z}) / \langle w_p \rangle \simeq_+
\mathbb{Z} / \gcd(b, \gcd_p w_p)\mathbb{Z}$. -/
noncomputable def quotientWeightedNatSpanEquiv (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    ZMod b ⧸ weightedNatSpan b w ≃+ ZMod (Nat.gcd b (Finset.univ.gcd w)) :=
  (QuotientAddGroup.quotientAddEquivOfEq ((weightedNatSpan_eq_zmultiples_gcd b w).trans
      (ker_castHom_gcd b (Finset.univ.gcd w)).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (ZMod.castHom (Nat.gcd_dvd_left b (Finset.univ.gcd w))
        (ZMod (Nat.gcd b (Finset.univ.gcd w)))).toAddMonoidHom
      (ZMod.castHom_surjective (Nat.gcd_dvd_left b (Finset.univ.gcd w))))

/-- Definitional unfolding of `ZMod.quotientWeightedNatSpanEquiv` via the first isomorphism theorem
for `ZMod.castHom`. -/
lemma quotientWeightedNatSpanEquiv_def (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    quotientWeightedNatSpanEquiv b w =
      (QuotientAddGroup.quotientAddEquivOfEq ((weightedNatSpan_eq_zmultiples_gcd b w).trans
          (ker_castHom_gcd b (Finset.univ.gcd w)).symm)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective
          (ZMod.castHom (Nat.gcd_dvd_left b (Finset.univ.gcd w))
            (ZMod (Nat.gcd b (Finset.univ.gcd w)))).toAddMonoidHom
          (ZMod.castHom_surjective (Nat.gcd_dvd_left b (Finset.univ.gcd w)))) := rfl

/-- Evaluation of `ZMod.quotientWeightedNatSpanEquiv` on a coset `QuotientAddGroup.mk x` yields
the reduced residue `ZMod.cast x`. -/
@[simp, grind =]
lemma quotientWeightedNatSpanEquiv_mk (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ZMod b) :
    quotientWeightedNatSpanEquiv b w (QuotientAddGroup.mk x) =
      (ZMod.cast x : ZMod (Nat.gcd b (Finset.univ.gcd w))) := rfl

/-- Evaluation of `(ZMod.quotientWeightedNatSpanEquiv b w).symm` on the reduced residue
`ZMod.cast x` recovers the quotient coset `QuotientAddGroup.mk x`. -/
@[simp, grind =]
lemma quotientWeightedNatSpanEquiv_symm_cast (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (x : ZMod b) :
    (quotientWeightedNatSpanEquiv b w).symm
        (ZMod.cast x : ZMod (Nat.gcd b (Finset.univ.gcd w))) =
      QuotientAddGroup.mk x := by
  apply (quotientWeightedNatSpanEquiv b w).injective
  rw [AddEquiv.apply_symm_apply, quotientWeightedNatSpanEquiv_mk]

/-- Evaluation of `(ZMod.quotientWeightedNatSpanEquiv b w).symm` on an integer cast yields the
quotient coset of `(k : ZMod b)`. -/
@[simp, grind =]
lemma quotientWeightedNatSpanEquiv_symm_intCast (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (k : ℤ) :
    (quotientWeightedNatSpanEquiv b w).symm (k : ZMod (Nat.gcd b (Finset.univ.gcd w))) =
      QuotientAddGroup.mk (k : ZMod b) := by
  apply (quotientWeightedNatSpanEquiv b w).injective
  rw [AddEquiv.apply_symm_apply, quotientWeightedNatSpanEquiv_mk,
    ZMod.cast_intCast (Nat.gcd_dvd_left b _)]

/-- Evaluation of `(ZMod.quotientWeightedNatSpanEquiv b w).symm` on a natural-number cast yields
the quotient coset of `(k : ZMod b)`. -/
@[simp, grind =]
lemma quotientWeightedNatSpanEquiv_symm_natCast (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (k : ℕ) :
    (quotientWeightedNatSpanEquiv b w).symm (k : ZMod (Nat.gcd b (Finset.univ.gcd w))) =
      QuotientAddGroup.mk (k : ZMod b) := by
  apply (quotientWeightedNatSpanEquiv b w).injective
  rw [AddEquiv.apply_symm_apply, quotientWeightedNatSpanEquiv_mk,
    ZMod.cast_natCast (Nat.gcd_dvd_left b _)]

/-- Exact cardinality of the quotient `ZMod b ⧸ weightedNatSpan b w`. -/
theorem card_quotient_weightedNatSpan (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    Nat.card (ZMod b ⧸ weightedNatSpan b w) = Nat.gcd b (Finset.univ.gcd w) := by
  rw [Nat.card_congr (quotientWeightedNatSpanEquiv b w).toEquiv, Nat.card_zmod]

/-- Exact index of `ZMod.weightedNatSpan b w` in `ZMod b`. -/
theorem index_weightedNatSpan (b : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    (weightedNatSpan b w).index = Nat.gcd b (Finset.univ.gcd w) :=
  card_quotient_weightedNatSpan b w

/-- Evaluating `meridianCombination` on constant `1` in `ZMod b` lands in `weightedNatSpan b w`. -/
theorem meridianCombination_const_one_mem_weightedNatSpan (b : ℕ) {ι : Type*} [Fintype ι]
    (w : ι → ℕ) :
    TauCeti.HurewiczOne.meridianCombination w (fun _ ↦ (1 : ZMod b)) ∈ weightedNatSpan b w := by
  refine sum_mem fun p _ ↦ ?_
  rw [nsmul_eq_mul, mul_one]; exact AddSubgroup.subset_closure (Set.mem_range_self p)

end WeightedNatSpan

end ZMod

namespace AddMonoidHom

section NonzeroIntComb

variable {Q : Type*} [AddCommGroup Q]

/-- Elements of $Q$ expressible as a **nonzero** integer linear combination
$\sum_{i : \mathrm{Fin}\ l} a_i \cdot g_i$ ($a \ne 0$) of $g : \mathrm{Fin}\ l \to Q$. -/
def nonzeroIntCombImage {l : ℕ} (g : Fin l → Q) : Set Q :=
  {q | ∃ a : Fin l → ℤ, a ≠ 0 ∧ ∑ i, a i • g i = q}

/-- Definitional unfolding of `AddMonoidHom.nonzeroIntCombImage` as the set of nonzero integer
linear combinations of `g`. -/
lemma nonzeroIntCombImage_def {l : ℕ} (g : Fin l → Q) :
    nonzeroIntCombImage g = {q | ∃ a : Fin l → ℤ, a ≠ 0 ∧ ∑ i, a i • g i = q} := rfl

/-- Membership in `AddMonoidHom.nonzeroIntCombImage g` is equivalent to representation as a
nonzero integer linear combination of `g`. -/
@[grind =]
lemma mem_nonzeroIntCombImage_iff {l : ℕ} (g : Fin l → Q) (q : Q) :
    q ∈ nonzeroIntCombImage g ↔ ∃ a : Fin l → ℤ, a ≠ 0 ∧ ∑ i, a i • g i = q := Iff.rfl

/-- The additive subgroup of $Q$ generated by $g : \mathrm{Fin}\ l \to Q$. -/
def intCombSubgroup {l : ℕ} (g : Fin l → Q) : AddSubgroup Q := AddSubgroup.closure (Set.range g)

/-- Definitional unfolding of `AddMonoidHom.intCombSubgroup` as the subgroup closure of the range
of `g`. -/
lemma intCombSubgroup_def {l : ℕ} (g : Fin l → Q) :
    intCombSubgroup g = AddSubgroup.closure (Set.range g) := rfl

/-- Membership in `intCombSubgroup g` is equivalent to an integer linear combination of `g`. -/
theorem mem_intCombSubgroup_iff {l : ℕ} (g : Fin l → Q) (q : Q) :
    q ∈ intCombSubgroup g ↔ ∃ a : Fin l → ℤ, ∑ i, a i • g i = q := by
  refine ⟨fun hq ↦ AddSubgroup.closure_induction
      (p := fun x _ ↦ ∃ a : Fin l → ℤ, ∑ i, a i • g i = x)
      (by classical rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i (1 : ℤ), by simp [Pi.single_apply]⟩)
      ⟨0, by simp⟩
      (by rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a + b, by simp [add_zsmul, Finset.sum_add_distrib]⟩)
      (by rintro _ _ ⟨a, rfl⟩; exact ⟨-a, by simp [Finset.sum_neg_distrib]⟩) hq,
    fun ⟨a, h⟩ ↦ h ▸ sum_mem fun i _ ↦
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _⟩

/-- Every nonzero integer linear combination belongs to the generated subgroup. -/
theorem nonzeroIntCombImage_subset_intCombSubgroup {l : ℕ} (g : Fin l → Q) :
    nonzeroIntCombImage g ⊆ (intCombSubgroup g : Set Q) := by
  rintro q ⟨a, -, rfl⟩; exact (mem_intCombSubgroup_iff g _).mpr ⟨a, rfl⟩

/-- In a finite additive group, any nonempty family represents $0$ as a nonzero combination. -/
theorem zero_mem_nonzeroIntCombImage [Finite Q] {l : ℕ} (hl : 0 < l) (g : Fin l → Q) :
    (0 : Q) ∈ nonzeroIntCombImage g := by
  classical
  let i₀ : Fin l := ⟨0, hl⟩
  have hpos : 0 < addOrderOf (g i₀) := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite (g i₀))
  refine ⟨Pi.single i₀ (addOrderOf (g i₀) : ℤ), fun hzero ↦ hpos.ne' ?_,
    by simp [Pi.single_apply, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  simpa only [Pi.single_eq_same, Pi.zero_apply, Nat.cast_eq_zero] using congrFun hzero i₀

/-- In a finite additive group, for $0 < l$, `nonzeroIntCombImage g` equals `intCombSubgroup g`. -/
theorem nonzeroIntCombImage_eq_intCombSubgroup [Finite Q] {l : ℕ} (hl : 0 < l) (g : Fin l → Q) :
    nonzeroIntCombImage g = (intCombSubgroup g : Set Q) := by
  apply Set.Subset.antisymm (nonzeroIntCombImage_subset_intCombSubgroup g)
  intro q hq; obtain ⟨a, rfl⟩ := (mem_intCombSubgroup_iff g q).mp hq
  by_cases ha : a = 0
  · subst ha; simpa only [Pi.zero_apply, zero_zsmul, Finset.sum_const_zero] using
      zero_mem_nonzeroIntCombImage hl g
  · exact ⟨a, ha, rfl⟩

/-- **Sharpness counterexample for `[Finite Q]`**: $0 \notin \mathrm{nonzeroIntCombImage}(1)$ over
$\mathbb{Z}$. -/
theorem zero_not_mem_nonzeroIntCombImage_int :
    (0 : ℤ) ∉ nonzeroIntCombImage (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  rintro ⟨a, ha, hsum⟩; simp only [Fin.sum_univ_one, zsmul_eq_mul, mul_one] at hsum
  exact ha (funext fun i ↦ by fin_cases i; exact hsum)

/-- **Sharpness counterexample for `[Finite Q]`**: over $\mathbb{Z}$, `nonzeroIntCombImage` is
strictly smaller than `intCombSubgroup`. -/
theorem nonzeroIntCombImage_ne_intCombSubgroup_int :
    nonzeroIntCombImage (fun _ : Fin 1 ↦ (1 : ℤ)) ≠
      (intCombSubgroup (fun _ : Fin 1 ↦ (1 : ℤ)) : Set ℤ) := by
  intro heq; apply zero_not_mem_nonzeroIntCombImage_int; rw [heq]; exact zero_mem _

/-- **Sharpness counterexample for `0 < l`**: for $l = 0$, `nonzeroIntCombImage` differs from
`intCombSubgroup`. -/
theorem nonzeroIntCombImage_fin_zero_ne_intCombSubgroup (g : Fin 0 → Q) :
    nonzeroIntCombImage g ≠ (intCombSubgroup g : Set Q) := by
  intro heq; have h0 : (0 : Q) ∈ nonzeroIntCombImage g := by rw [heq]; exact zero_mem _
  rcases h0 with ⟨a, ha, -⟩; exact ha (Subsingleton.elim a 0)

end NonzeroIntComb

end AddMonoidHom

/-! ### Non-Vacuity Witnesses -/

namespace ZMod

/-- Concrete non-vacuity witness on `ZMod 6` with weights `![2, 4]`. -/
theorem witness_quotientWeightedNatSpan_six_two_four :
    Nonempty (ZMod 6 ⧸ weightedNatSpan 6 ![2, 4] ≃+ ZMod 2) ∧
      Nat.card (ZMod 6 ⧸ weightedNatSpan 6 ![2, 4]) = 2 ∧
      (2 : ZMod 6) ∈ weightedNatSpan 6 ![2, 4] ∧
      (1 : ZMod 6) ∉ weightedNatSpan 6 ![2, 4] := by
  have hgcd : Nat.gcd 6 (Finset.univ.gcd ![2, 4]) = 2 := by decide
  refine ⟨⟨(quotientWeightedNatSpanEquiv 6 ![2, 4]).trans (ZMod.ringEquivCongr hgcd).toAddEquiv⟩,
    by rw [card_quotient_weightedNatSpan, hgcd], AddSubgroup.subset_closure ⟨0, rfl⟩, fun h1 ↦ ?_⟩
  rw [mem_weightedNatSpan_iff] at h1; have h2 := congrArg (ZMod.ringEquivCongr hgcd) h1
  rw [ZMod.cast_one (Nat.gcd_dvd_left 6 _), map_one, map_zero] at h2; exact one_ne_zero h2

/-- Concrete non-vacuity witness on `ZMod 2` with weight `![3]`. -/
theorem witness_quotientWeightedNatSpan_two_three :
    Nonempty (ZMod 2 ⧸ weightedNatSpan 2 ![3] ≃+ ZMod 1) ∧
      Nat.card (ZMod 2 ⧸ weightedNatSpan 2 ![3]) = 1 ∧ weightedNatSpan 2 ![3] = ⊤ := by
  have hgcd : Nat.gcd 2 (Finset.univ.gcd ![3]) = 1 := by decide
  refine ⟨⟨(quotientWeightedNatSpanEquiv 2 ![3]).trans (ZMod.ringEquivCongr hgcd).toAddEquiv⟩,
    by rw [card_quotient_weightedNatSpan, hgcd], ?_⟩
  ext x; simp only [mem_weightedNatSpan_iff, AddSubgroup.mem_top, iff_true]
  have : Subsingleton (ZMod (Nat.gcd 2 (Finset.univ.gcd ![3]))) := by rw [hgcd]; infer_instance
  exact Subsingleton.elim _ _

end ZMod

namespace AddMonoidHom

/-- Concrete non-vacuity witness for `nonzeroIntCombImage` on `ZMod 4` with `g 0 = 2`. -/
theorem witness_nonzeroIntCombImage_zmod4 :
    (0 : ZMod 4) ∈ nonzeroIntCombImage (fun _ : Fin 1 ↦ (2 : ZMod 4)) ∧
      (2 : ZMod 4) ∈ nonzeroIntCombImage (fun _ : Fin 1 ↦ (2 : ZMod 4)) ∧
      (1 : ZMod 4) ∉ nonzeroIntCombImage (fun _ : Fin 1 ↦ (2 : ZMod 4)) ∧
      nonzeroIntCombImage (fun _ : Fin 1 ↦ (2 : ZMod 4)) =
        (intCombSubgroup (fun _ : Fin 1 ↦ (2 : ZMod 4)) : Set (ZMod 4)) := by
  refine ⟨zero_mem_nonzeroIntCombImage Nat.one_pos _,
    ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), by simp⟩, ?_,
    nonzeroIntCombImage_eq_intCombSubgroup Nat.one_pos _⟩
  rintro ⟨a, -, hsum⟩; have hmap := congrArg (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) hsum
  simp only [Fin.sum_univ_one, map_zsmul, map_one,
    show ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (2 : ZMod 4) = 0 from rfl, smul_zero] at hmap
  exact zero_ne_one hmap

/-- Concrete non-vacuity witness for the quotient diagram chase on `ℤ` and `ZMod 6`. -/
theorem witness_quotientKerEquivOfCompEquiv_zmod6 :
    let j : ℤ →+ ZMod 6 := Int.castAddHom (ZMod 6)
    let i : ℤ →+ ℤ := (2 : ℤ) • AddMonoidHom.id ℤ
    let iHat : ZMod 6 →+ ZMod 6 := (2 : ℤ) • AddMonoidHom.id (ZMod 6)
    iHat.range.index =
      ((QuotientAddGroup.mk' (j.comp (AddEquiv.refl ℤ).symm.toAddMonoidHom).ker).comp i).range.index
      ∧ iHat.range.index = 2 := by
  let j : ℤ →+ ZMod 6 := Int.castAddHom (ZMod 6)
  let i : ℤ →+ ℤ := (2 : ℤ) • AddMonoidHom.id ℤ
  let iHat : ZMod 6 →+ ZMod 6 := (2 : ℤ) • AddMonoidHom.id (ZMod 6)
  refine ⟨range_index_eq_quotient_comp_range_index j ZMod.intCast_surjective iHat i
    (AddEquiv.refl ℤ) (AddEquiv.refl ℤ) j ZMod.intCast_surjective i
    (by ext; simp [iHat, i, j]) rfl, ?_⟩
  have hrange : iHat.range = ZMod.weightedNatSpan 6 ![2] := by
    rw [ZMod.weightedNatSpan_eq_zmultiples_gcd, show Finset.univ.gcd ![2] = 2 by decide]
    ext x; simp only [mem_range, AddSubgroup.mem_zmultiples_iff, iHat, smul_apply, id_apply]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_,
      fun ⟨k, hk⟩ ↦ ⟨(k : ZMod 6), by simpa [zsmul_eq_mul, mul_comm] using hk⟩⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hy⟩
  rw [hrange, ZMod.index_weightedNatSpan]; decide

end AddMonoidHom

namespace TauCeti.HurewiczOne

/-- Positive topological witness in `TopCat.{0}`: the first singular homology group
$H_1(S^1; \mathbb{Z})$ of the unit circle `TopCat.of Circle` is nontrivial. -/
theorem nontrivial_firstSingularHomology_circle :
    Nontrivial (firstSingularHomology (TopCat.of Circle)) := by
  let e : Additive (Group.Abelianization (FundamentalGroup (TopCat.of Circle) (1 : Circle))) ≃+
      firstSingularHomology (TopCat.of Circle) :=
    hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)
  let φ : FundamentalGroup (TopCat.of Circle) (1 : Circle) ≃* Multiplicative ℤ :=
    Circle.fundamentalGroupMulEquiv (1 : Circle)
  let ψ : Group.Abelianization (FundamentalGroup (TopCat.of Circle) (1 : Circle)) →*
      Multiplicative ℤ :=
    Group.Abelianization.lift φ.toMonoidHom
  have hne : (Group.Abelianization.of (φ.symm (Multiplicative.ofAdd (0 : ℤ))) :
      Group.Abelianization (FundamentalGroup (TopCat.of Circle) (1 : Circle))) ≠
      Group.Abelianization.of (φ.symm (Multiplicative.ofAdd (1 : ℤ))) := by
    intro h
    have h' := congrArg ψ h
    simp only [ψ, Group.Abelianization.lift_apply_of, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] at h'
    exact zero_ne_one (Multiplicative.ofAdd.injective h')
  exact ⟨⟨e (Additive.ofMul (Group.Abelianization.of (φ.symm (Multiplicative.ofAdd 0)))),
    e (Additive.ofMul (Group.Abelianization.of (φ.symm (Multiplicative.ofAdd 1)))),
    fun h ↦ hne (Additive.ofMul.injective (e.injective h))⟩⟩

/-- Contrast topological witness in `TopCat.{0}`: the first singular homology group
$H_1(*; \mathbb{Z})$ of the contractible one-point space `TopCat.of PUnit` is a subsingleton. -/
theorem subsingleton_firstSingularHomology_punit :
    Subsingleton (firstSingularHomology (TopCat.of PUnit)) := by
  let e : Additive (Group.Abelianization (FundamentalGroup (TopCat.of PUnit) PUnit.unit)) ≃+
      firstSingularHomology (TopCat.of PUnit) :=
    hurewiczHomologyAddEquiv (X := TopCat.of PUnit) PUnit.unit
  have hfg : Subsingleton (FundamentalGroup (TopCat.of PUnit) PUnit.unit) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    induction a using Path.Homotopic.Quotient.ind with | mk γ =>
    induction b using Path.Homotopic.Quotient.ind with | mk δ =>
    have hγ : γ = δ := by ext t
    rw [hγ]
  have : Subsingleton
      (Additive (Group.Abelianization (FundamentalGroup (TopCat.of PUnit) PUnit.unit))) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Additive.rec with | ofMul a =>
    induction b using Additive.rec with | ofMul b =>
    induction a using Quot.ind with | mk g =>
    induction b using Quot.ind with | mk h =>
    exact congrArg (fun z ↦ Additive.ofMul (Quot.mk _ z)) (hfg.elim g h)
  exact e.symm.injective.subsingleton

end TauCeti.HurewiczOne
