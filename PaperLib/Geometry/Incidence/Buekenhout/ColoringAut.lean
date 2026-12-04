module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fintype.Perm

/-!
# Colorblind and Color-Preserving Automorphisms of Vertex Colorings

This module develops the theory of colorblind automorphisms (`\mathrm{Aut}_{\mathrm{cb}}`) and
color-preserving automorphisms (`\mathrm{Aut}_{\mathrm{c}}`) of a proper vertex coloring
`C : G.Coloring I` on a simple graph `G : SimpleGraph V`.

In the Buekenhout incidence-system viewpoint, an incidence system corresponds to a proper vertex
coloring with surjective type map, its correlation group is the subgroup `colorblindAut C` of
graph automorphisms `G ≃g G` preserving the partition into color classes, and its type-preserving
automorphism group is the subgroup `colorAut C ≤ colorblindAut C` fixing every color.

## Main declarations

- **Colorblind automorphisms**: `PaperLib.SimpleGraph.Coloring.IsColorblind`,
  `PaperLib.SimpleGraph.Coloring.isColorblind_def`,
  `PaperLib.SimpleGraph.Coloring.isColorblind_iff`,
  `PaperLib.SimpleGraph.Coloring.IsColorblind.one`,
  `PaperLib.SimpleGraph.Coloring.IsColorblind.mul`,
  `PaperLib.SimpleGraph.Coloring.IsColorblind.inv`,
  `PaperLib.SimpleGraph.Coloring.IsColorblind.apply_eq_iff`,
  `PaperLib.SimpleGraph.Coloring.colorblindAut`,
  `PaperLib.SimpleGraph.Coloring.mem_colorblindAut_iff`,
  `PaperLib.SimpleGraph.Coloring.colorblindAut_apply_eq_iff`.
- **Color-preserving automorphisms and normality**:
  `PaperLib.SimpleGraph.Coloring.IsColorPreserving`,
  `PaperLib.SimpleGraph.Coloring.isColorPreserving_def`,
  `PaperLib.SimpleGraph.Coloring.isColorPreserving_iff`,
  `PaperLib.SimpleGraph.Coloring.IsColorPreserving.one`,
  `PaperLib.SimpleGraph.Coloring.IsColorPreserving.mul`,
  `PaperLib.SimpleGraph.Coloring.IsColorPreserving.inv`,
  `PaperLib.SimpleGraph.Coloring.IsColorPreserving.isColorblind`,
  `PaperLib.SimpleGraph.Coloring.colorAut`,
  `PaperLib.SimpleGraph.Coloring.mem_colorAut_iff`,
  `PaperLib.SimpleGraph.Coloring.instNormalColorAut`.
- **Induced type permutations and Lagrange divisibility**:
  `PaperLib.SimpleGraph.Coloring.typePerm`,
  `PaperLib.SimpleGraph.Coloring.typePerm_apply_color`,
  `PaperLib.SimpleGraph.Coloring.typePerm_eq_iff`,
  `PaperLib.SimpleGraph.Coloring.typePermHom`,
  `PaperLib.SimpleGraph.Coloring.typePermHom_apply`,
  `PaperLib.SimpleGraph.Coloring.ker_typePermHom`,
  `PaperLib.SimpleGraph.Coloring.mem_colorAut_iff_typePerm_eq_one`,
  `PaperLib.SimpleGraph.Coloring.index_colorAut_dvd_factorial`.
- **Invariants and colorblind isomorphism transport**:
  `PaperLib.SimpleGraph.Coloring.image_colorClass_typePerm`,
  `PaperLib.SimpleGraph.Coloring.ncard_colorClass_typePerm`,
  `PaperLib.SimpleGraph.Coloring.natCard_colorClass_typePerm`,
  `PaperLib.SimpleGraph.Coloring.isClique_image_colorblindAut`,
  `PaperLib.SimpleGraph.Coloring.ncard_neighborSet_colorblindAut`,
  `PaperLib.SimpleGraph.Coloring.natCard_neighborSet_colorblindAut`,
  `PaperLib.SimpleGraph.Coloring.colorblindAutCongr`,
  `PaperLib.SimpleGraph.Coloring.colorblindAutCongr_apply`,
  `PaperLib.SimpleGraph.Coloring.colorblindAutCongr_symm_apply`,
  `PaperLib.SimpleGraph.Coloring.map_colorAut_colorblindAutCongr`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.Coloring.colorblindAutSelfEquiv`,
  `PaperLib.SimpleGraph.Coloring.colorblindAutSelfEquiv_apply`,
  `PaperLib.SimpleGraph.Coloring.colorblindAutSelfEquiv_symm_apply`,
  `PaperLib.SimpleGraph.Coloring.colorAut_self`,
  `PaperLib.SimpleGraph.Coloring.subsingleton_colorAut_self`,
  `PaperLib.SimpleGraph.Coloring.nontrivial_colorblindAut_self_fin_three`,
  `PaperLib.SimpleGraph.Coloring.subsingleton_colorAut_self_fin_three`,
  `PaperLib.SimpleGraph.Coloring.selfFinThreeSwap_notMem_colorAut`,
  `PaperLib.SimpleGraph.Coloring.botFinThreeColoring`,
  `PaperLib.SimpleGraph.Coloring.botFinThreeColoring_surjective`,
  `PaperLib.SimpleGraph.Coloring.botFinThreeSwapIso`,
  `PaperLib.SimpleGraph.Coloring.not_isColorblind_botFinThreeSwapIso`,
  `PaperLib.SimpleGraph.Coloring.botFinThreeSwapIso_notMem_colorblindAut`,
  `PaperLib.SimpleGraph.Coloring.botFinThreeSwapZeroOne_mem_colorAut`.

## References

* F. Buekenhout, *Diagrams for geometries and groups*, J. Combin. Theory Ser. A **27** (1979),
  121–151, `doi:10.1016/0097-3165(79)90041-4`.
* F. Buekenhout and A. M. Cohen, *Diagram Geometry*, Springer-Verlag, Berlin, 2013,
  `doi:10.1007/978-3-642-34453-4`.
* A. Pasini, *Diagram Geometries*, Oxford University Press, 1994,
  `doi:10.1093/oso/9780198534976.001.0001`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

namespace Coloring

section ColorblindAndColorAut

variable {V I : Type*} {G : SimpleGraph V} (C : G.Coloring I)

/-- A graph automorphism `f : G ≃g G` is *colorblind* for a vertex coloring `C : G.Coloring I` if
it preserves equality of colors: `C x = C y ↔ C (f x) = C (f y)` for all vertices `x` and `y`. -/
@[expose]
def IsColorblind (f : G ≃g G) : Prop :=
  ∀ ⦃x y : V⦄, C x = C y ↔ C (f x) = C (f y)

theorem isColorblind_def (f : G ≃g G) :
    IsColorblind C f ↔ ∀ ⦃x y : V⦄, C x = C y ↔ C (f x) = C (f y) :=
  Iff.rfl

@[grind =]
theorem isColorblind_iff {f : G ≃g G} :
    IsColorblind C f ↔ ∀ x y : V, C x = C y ↔ C (f x) = C (f y) :=
  ⟨fun h x y ↦ @h x y, fun h _ _ ↦ h _ _⟩

/-- The identity graph automorphism is colorblind for every coloring `C`. -/
theorem IsColorblind.one : IsColorblind C 1 :=
  fun _ _ ↦ Iff.rfl

/-- Colorblind graph automorphisms are closed under composition (group multiplication in
`G ≃g G`). -/
theorem IsColorblind.mul {f g : G ≃g G} (hf : IsColorblind C f) (hg : IsColorblind C g) :
    IsColorblind C (f * g) :=
  fun x y ↦ (@hg x y).trans (@hf (g x) (g y))

/-- The inverse of a colorblind graph automorphism is colorblind. -/
theorem IsColorblind.inv {f : G ≃g G} (hf : IsColorblind C f) :
    IsColorblind C f⁻¹ := by
  intro x y
  have hxy : C (f⁻¹ x) = C (f⁻¹ y) ↔ C (f (f⁻¹ x)) = C (f (f⁻¹ y)) := @hf (f⁻¹ x) (f⁻¹ y)
  simpa using hxy.symm

/-- Rewriting color equality after applying a colorblind automorphism `f`. -/
theorem IsColorblind.apply_eq_iff {f : G ≃g G} (hf : IsColorblind C f) {x y : V} :
    C (f x) = C (f y) ↔ C x = C y :=
  (@hf x y).symm

/-- The subgroup `colorblindAut C ≤ (G ≃g G)` of colorblind automorphisms of `G` with respect to
the coloring `C`. -/
@[expose]
def colorblindAut : Subgroup (G ≃g G) where
  carrier := { f : G ≃g G | IsColorblind C f }
  one_mem' := IsColorblind.one C
  mul_mem' hf hg := IsColorblind.mul C hf hg
  inv_mem' hf := IsColorblind.inv C hf

@[simp, grind =]
theorem mem_colorblindAut_iff {f : G ≃g G} :
    f ∈ colorblindAut C ↔ IsColorblind C f :=
  Iff.rfl

/-- Applying an element `f : colorblindAut C` preserves equality of vertex colors. -/
theorem colorblindAut_apply_eq_iff (f : colorblindAut C) {x y : V} :
    C (f.1 x) = C (f.1 y) ↔ C x = C y :=
  f.2.apply_eq_iff

/-- A graph automorphism `f : G ≃g G` is *color-preserving* for `C : G.Coloring I` if
`C (f x) = C x` for every vertex `x`. -/
@[expose]
def IsColorPreserving (f : G ≃g G) : Prop :=
  ∀ x : V, C (f x) = C x

theorem isColorPreserving_def (f : G ≃g G) :
    IsColorPreserving C f ↔ ∀ x : V, C (f x) = C x :=
  Iff.rfl

@[grind =]
theorem isColorPreserving_iff {f : G ≃g G} :
    IsColorPreserving C f ↔ ∀ x : V, C (f x) = C x :=
  Iff.rfl

/-- The identity graph automorphism is color-preserving for every coloring `C`. -/
theorem IsColorPreserving.one : IsColorPreserving C 1 :=
  fun _ ↦ rfl

/-- Color-preserving graph automorphisms are closed under composition in `G ≃g G`. -/
theorem IsColorPreserving.mul {f g : G ≃g G} (hf : IsColorPreserving C f)
    (hg : IsColorPreserving C g) : IsColorPreserving C (f * g) :=
  fun x ↦ (hf (g x)).trans (hg x)

/-- The inverse of a color-preserving graph automorphism is color-preserving. -/
theorem IsColorPreserving.inv {f : G ≃g G} (hf : IsColorPreserving C f) :
    IsColorPreserving C f⁻¹ := by
  intro x
  have hx := hf (f⁻¹ x)
  simp only [RelIso.apply_inv_self] at hx
  exact hx.symm

/-- Every color-preserving automorphism is colorblind. -/
theorem IsColorPreserving.isColorblind {f : G ≃g G} (hf : IsColorPreserving C f) :
    IsColorblind C f :=
  fun x y ↦ by simp [hf x, hf y]

/-- The subgroup `colorAut C ≤ colorblindAut C` of color-preserving automorphisms of `G` with
respect to `C`. -/
@[expose]
def colorAut : Subgroup (colorblindAut C) where
  carrier := { f : colorblindAut C | ∀ x : V, C (f.1 x) = C x }
  one_mem' := IsColorPreserving.one C
  mul_mem' := IsColorPreserving.mul C
  inv_mem' := IsColorPreserving.inv C

@[grind =]
theorem mem_colorAut_iff {f : colorblindAut C} :
    f ∈ colorAut C ↔ ∀ x : V, C (f.1 x) = C x :=
  Iff.rfl

/-- The color-preserving automorphism subgroup `colorAut C` is normal in `colorblindAut C` without
requiring surjectivity of `C`. -/
instance instNormalColorAut : (colorAut C).Normal where
  conj_mem f hf g x := by
    change C (g.1 (f.1 (g.1⁻¹ x))) = C x
    have hfg : C (f.1 (g.1⁻¹ x)) = C (g.1⁻¹ x) := hf (g.1⁻¹ x)
    have hconj := (colorblindAut_apply_eq_iff C g).mpr hfg
    simpa using hconj

end ColorblindAndColorAut

section TypePerm

variable {V I : Type*} {G : SimpleGraph V} (C : G.Coloring I)

private theorem choose_color_apply_color (hC : Function.Surjective C) (g : colorblindAut C)
    (x : V) : C (g.1 (hC (C x)).choose) = C (g.1 x) :=
  (colorblindAut_apply_eq_iff C g).mpr (hC (C x)).choose_spec

/-- Given a surjective coloring `C : G.Coloring I` and a colorblind automorphism
`f : colorblindAut C`, `typePerm C hC f` is the unique permutation of the color set `I` satisfying
`typePerm C hC f (C x) = C (f.1 x)` for all vertices `x : V`. -/
noncomputable def typePerm (hC : Function.Surjective C) (f : colorblindAut C) :
    Equiv.Perm I where
  toFun i := C (f.1 (hC i).choose)
  invFun i := C (f⁻¹.1 (hC i).choose)
  left_inv i := by
    obtain ⟨x, rfl⟩ := hC i
    dsimp only
    rw [choose_color_apply_color C hC f x, choose_color_apply_color C hC f⁻¹ (f.1 x)]
    simp
  right_inv i := by
    obtain ⟨x, rfl⟩ := hC i
    dsimp only
    rw [choose_color_apply_color C hC f⁻¹ x, choose_color_apply_color C hC f (f⁻¹.1 x)]
    simp

/-- Evaluating `typePerm C hC f` on a vertex color `C x` yields `C (f.1 x)`. -/
@[simp, grind =]
theorem typePerm_apply_color (hC : Function.Surjective C) (f : colorblindAut C) (x : V) :
    typePerm C hC f (C x) = C (f.1 x) :=
  choose_color_apply_color C hC f x

/-- Uniqueness characterization of `typePerm C hC f` among permutations of `I`. -/
theorem typePerm_eq_iff (hC : Function.Surjective C) (f : colorblindAut C)
    (σ : Equiv.Perm I) : typePerm C hC f = σ ↔ ∀ x : V, σ (C x) = C (f.1 x) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl x
    exact typePerm_apply_color C hC f x
  · ext i
    obtain ⟨x, rfl⟩ := hC i
    rw [typePerm_apply_color C hC f x, h x]

/-- For a surjective coloring `C : G.Coloring I`, the induced action of colorblind automorphisms on
colors defines a group homomorphism `colorblindAut C →* Equiv.Perm I`. -/
noncomputable def typePermHom (hC : Function.Surjective C) :
    colorblindAut C →* Equiv.Perm I where
  toFun := typePerm C hC
  map_one' := by
    ext i
    obtain ⟨x, rfl⟩ := hC i
    simp
  map_mul' f g := by
    ext i
    obtain ⟨x, rfl⟩ := hC i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, typePerm_apply_color C hC]
    rfl

@[simp, grind =]
theorem typePermHom_apply (hC : Function.Surjective C) (f : colorblindAut C) :
    typePermHom C hC f = typePerm C hC f := by
  rfl

/-- A colorblind automorphism preserves every vertex color if and only if its induced type
permutation is the identity. -/
theorem mem_colorAut_iff_typePerm_eq_one (hC : Function.Surjective C)
    {f : colorblindAut C} : f ∈ colorAut C ↔ typePerm C hC f = 1 := by
  rw [typePerm_eq_iff C hC f 1, mem_colorAut_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- For a surjective coloring `C`, `colorAut C` is the kernel of `typePermHom C hC`. -/
theorem ker_typePermHom (hC : Function.Surjective C) :
    (typePermHom C hC).ker = colorAut C := by
  ext f
  simp [MonoidHom.mem_ker, mem_colorAut_iff_typePerm_eq_one C hC]

/-- By the first isomorphism theorem and Lagrange's theorem in `Equiv.Perm I`, for a surjective
coloring `C` on a finite color type `I`, the index `[colorblindAut C : colorAut C]` divides
`(Fintype.card I)!`. -/
theorem index_colorAut_dvd_factorial [Fintype I] (hC : Function.Surjective C) :
    (colorAut C).index ∣ Nat.factorial (Fintype.card I) := by
  classical
  rw [← ker_typePermHom C hC, Subgroup.index_ker]
  simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using
    (typePermHom C hC).range.card_subgroup_dvd_card

end TypePerm

section InvariantsAndCongr

variable {V I : Type*} {G : SimpleGraph V} (C : G.Coloring I)

/-- A colorblind automorphism `f` maps the color class `C.colorClass i` onto
`C.colorClass (typePerm C hC f i)`. -/
theorem image_colorClass_typePerm (hC : Function.Surjective C) (f : colorblindAut C)
    (i : I) : f.1 '' C.colorClass i = C.colorClass (typePerm C hC f i) := by
  ext v
  simp only [Set.mem_image, _root_.SimpleGraph.Coloring.colorClass, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← hu, typePerm_apply_color C hC f u]
  · intro hv
    refine ⟨f.1⁻¹ v, ?_, f.1.apply_symm_apply v⟩
    apply (typePerm C hC f).injective
    rw [typePerm_apply_color C hC f (f.1⁻¹ v), RelIso.apply_inv_self, hv]

/-- Every colorblind automorphism preserves the `Set.ncard` of color classes under the induced
type permutation. -/
theorem ncard_colorClass_typePerm (hC : Function.Surjective C) (f : colorblindAut C)
    (i : I) : (C.colorClass (typePerm C hC f i)).ncard = (C.colorClass i).ncard := by
  rw [← image_colorClass_typePerm C hC f i, Set.ncard_image_of_injective _ f.1.injective]

/-- Every colorblind automorphism preserves the `Nat.card` of color classes under the induced
type permutation. -/
theorem natCard_colorClass_typePerm (hC : Function.Surjective C) (f : colorblindAut C)
    (i : I) : Nat.card (C.colorClass (typePerm C hC f i)) = Nat.card (C.colorClass i) := by
  rw [← image_colorClass_typePerm C hC f i]
  exact Nat.card_congr (Equiv.Set.image f.1 (C.colorClass i) f.1.injective).symm

/-- Colorblind automorphisms preserve cliques of `G`. -/
theorem isClique_image_colorblindAut (f : colorblindAut C) (s : Set V) :
    G.IsClique (f.1 '' s) ↔ G.IsClique s := by
  refine ⟨fun h a ha b hb hab ↦ ?_, ?_⟩
  · rw [← f.1.map_adj_iff]
    exact h (Set.mem_image_of_mem f.1 ha) (Set.mem_image_of_mem f.1 hb) (f.1.injective.ne hab)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [f.1.map_adj_iff]
    exact h ha hb (ne_of_apply_ne f.1 hab)

/-- Colorblind automorphisms preserve the `Set.ncard` vertex degree of every vertex. -/
theorem ncard_neighborSet_colorblindAut (f : colorblindAut C) (x : V) :
    (G.neighborSet (f.1 x)).ncard = (G.neighborSet x).ncard := by
  rw [← f.1.image_neighborSet, Set.ncard_image_of_injective _ f.1.injective]

/-- Colorblind automorphisms preserve the `Nat.card` vertex degree of every vertex. -/
theorem natCard_neighborSet_colorblindAut (f : colorblindAut C) (x : V) :
    Nat.card (G.neighborSet (f.1 x)) = Nat.card (G.neighborSet x) :=
  Nat.card_congr (f.1.mapNeighborSet x).symm

/-- A graph isomorphism `e : G ≃g G'` preserving equality of colors
(`C x = C y ↔ C' (e x) = C' (e y)`) induces a group isomorphism
`colorblindAut C ≃* colorblindAut C'` by conjugation. -/
def colorblindAutCongr {V' I' : Type*} {G' : SimpleGraph V'} (C' : G'.Coloring I')
    (e : G ≃g G') (he : ∀ x y : V, C x = C y ↔ C' (e x) = C' (e y)) :
    colorblindAut C ≃* colorblindAut C' where
  toFun f :=
    ⟨(e.symm.trans f.1).trans e, by
      intro u v
      have hu : e (e.symm u) = u := e.apply_symm_apply u
      have hv : e (e.symm v) = v := e.apply_symm_apply v
      calc C' u = C' v
          ↔ C' (e (e.symm u)) = C' (e (e.symm v)) := by rw [hu, hv]
        _ ↔ C (e.symm u) = C (e.symm v) := (he (e.symm u) (e.symm v)).symm
        _ ↔ C (f.1 (e.symm u)) = C (f.1 (e.symm v)) := (colorblindAut_apply_eq_iff C f).symm
        _ ↔ C' (e (f.1 (e.symm u))) = C' (e (f.1 (e.symm v))) :=
          he (f.1 (e.symm u)) (f.1 (e.symm v))⟩
  invFun g :=
    ⟨(e.trans g.1).trans e.symm, by
      intro x y
      have hx : e (e.symm (g.1 (e x))) = g.1 (e x) := e.apply_symm_apply (g.1 (e x))
      have hy : e (e.symm (g.1 (e y))) = g.1 (e y) := e.apply_symm_apply (g.1 (e y))
      calc C x = C y
          ↔ C' (e x) = C' (e y) := he x y
        _ ↔ C' (g.1 (e x)) = C' (g.1 (e y)) := (colorblindAut_apply_eq_iff C' g).symm
        _ ↔ C' (e (e.symm (g.1 (e x)))) = C' (e (e.symm (g.1 (e y)))) := by rw [hx, hy]
        _ ↔ C (e.symm (g.1 (e x))) = C (e.symm (g.1 (e y))) :=
          (he (e.symm (g.1 (e x))) (e.symm (g.1 (e y)))).symm⟩
  left_inv f := Subtype.ext <| RelIso.ext fun x ↦ by simp
  right_inv g := Subtype.ext <| RelIso.ext fun y ↦ by simp
  map_mul' f₁ f₂ := Subtype.ext <| RelIso.ext fun y ↦ by
    change e (f₁.1 (f₂.1 (e.symm y))) = e (f₁.1 (e.symm (e (f₂.1 (e.symm y)))))
    simp

@[simp]
theorem colorblindAutCongr_apply {V' I' : Type*} {G' : SimpleGraph V'}
    (C' : G'.Coloring I') (e : G ≃g G')
    (he : ∀ x y : V, C x = C y ↔ C' (e x) = C' (e y))
    (f : colorblindAut C) (y : V') :
    (colorblindAutCongr C C' e he f).1 y = e (f.1 (e.symm y)) := by
  rfl

@[simp]
theorem colorblindAutCongr_symm_apply {V' I' : Type*} {G' : SimpleGraph V'}
    (C' : G'.Coloring I') (e : G ≃g G')
    (he : ∀ x y : V, C x = C y ↔ C' (e x) = C' (e y))
    (g : colorblindAut C') (x : V) :
    ((colorblindAutCongr C C' e he).symm g).1 x = e.symm (g.1 (e x)) := by
  rfl

/-- Transport along a colorblind graph isomorphism `e : G ≃g G'` maps `colorAut C` onto
`colorAut C'`. -/
theorem map_colorAut_colorblindAutCongr {V' I' : Type*} {G' : SimpleGraph V'}
    (C' : G'.Coloring I') (e : G ≃g G')
    (he : ∀ x y : V, C x = C y ↔ C' (e x) = C' (e y)) :
    (colorAut C).map (colorblindAutCongr C C' e he).toMonoidHom = colorAut C' := by
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨f, hf, rfl⟩ y
    rw [colorblindAutCongr_apply C C' e he f y]
    exact ((he (f.1 (e.symm y)) (e.symm y)).mp (hf (e.symm y))).trans
      (congrArg C' (e.apply_symm_apply y))
  · intro hg
    refine ⟨(colorblindAutCongr C C' e he).symm g, fun x ↦ ?_,
      (colorblindAutCongr C C' e he).apply_symm_apply g⟩
    rw [colorblindAutCongr_symm_apply C C' e he g x]
    have hgx : C' (e (e.symm (g.1 (e x)))) = C' (e x) := by
      simpa using hg (e x)
    exact (he (e.symm (g.1 (e x))) x).mpr hgx

end InvariantsAndCongr

section Witnesses

/-- Every permutation of `I` defines a colorblind automorphism of `(⊤ : SimpleGraph I).selfColoring`
on `⊤ : SimpleGraph I`, yielding
`colorblindAut (⊤ : SimpleGraph I).selfColoring ≃* Equiv.Perm I`. -/
def colorblindAutSelfEquiv (I : Type*) :
    colorblindAut (⊤ : SimpleGraph I).selfColoring ≃* Equiv.Perm I where
  toFun f := f.1.toEquiv
  invFun σ := ⟨Iso.completeGraph σ, fun _ _ ↦ σ.injective.eq_iff.symm⟩
  left_inv _ := Subtype.ext <| RelIso.ext fun _ ↦ rfl
  right_inv _ := Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ rfl

@[simp]
theorem colorblindAutSelfEquiv_apply (I : Type*)
    (f : colorblindAut (⊤ : SimpleGraph I).selfColoring) (i : I) :
    colorblindAutSelfEquiv I f i = f.1 i := by
  rfl

@[simp]
theorem colorblindAutSelfEquiv_symm_apply (I : Type*) (σ : Equiv.Perm I) (i : I) :
    ((colorblindAutSelfEquiv I).symm σ).1 i = σ i := by
  rfl

/-- The color-preserving automorphism group of `(⊤ : SimpleGraph I).selfColoring` on
`⊤ : SimpleGraph I` is trivial. -/
theorem colorAut_self (I : Type*) : colorAut (⊤ : SimpleGraph I).selfColoring = ⊥ := by
  ext f
  rw [mem_colorAut_iff, Subgroup.mem_bot, Subtype.ext_iff, RelIso.ext_iff]
  rfl

/-- For every type `I`, `colorAut (⊤ : SimpleGraph I).selfColoring` is a subsingleton. -/
theorem subsingleton_colorAut_self (I : Type*) :
    Subsingleton (colorAut (⊤ : SimpleGraph I).selfColoring) := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have ha : a.1 = 1 := Subgroup.mem_bot.mp (colorAut_self I ▸ a.2)
  have hb : b.1 = 1 := Subgroup.mem_bot.mp (colorAut_self I ▸ b.2)
  exact ha.trans hb.symm

/-- On `Fin 3`, `colorblindAut (⊤ : SimpleGraph (Fin 3)).selfColoring` is nontrivial. -/
theorem nontrivial_colorblindAut_self_fin_three :
    Nontrivial (colorblindAut (⊤ : SimpleGraph (Fin 3)).selfColoring) := by
  refine ⟨(colorblindAutSelfEquiv (Fin 3)).symm (Equiv.swap 0 1), 1, fun h ↦ ?_⟩
  have h0 := congrArg (fun f : colorblindAut (⊤ : SimpleGraph (Fin 3)).selfColoring ↦ f.1 0) h
  simp at h0

/-- On `Fin 3`, `colorAut (⊤ : SimpleGraph (Fin 3)).selfColoring` is a subsingleton. -/
theorem subsingleton_colorAut_self_fin_three :
    Subsingleton (colorAut (⊤ : SimpleGraph (Fin 3)).selfColoring) :=
  subsingleton_colorAut_self (Fin 3)

/-- Swapping `0` and `1` gives a colorblind automorphism of
`(⊤ : SimpleGraph (Fin 3)).selfColoring` that is not color-preserving. -/
theorem selfFinThreeSwap_notMem_colorAut :
    (colorblindAutSelfEquiv (Fin 3)).symm (Equiv.swap 0 1) ∉
      colorAut (⊤ : SimpleGraph (Fin 3)).selfColoring := by
  intro h
  have h0 : ((colorblindAutSelfEquiv (Fin 3)).symm (Equiv.swap 0 1)).1 0 = 0 := h 0
  simp at h0

/-- Proper `Fin 2`-coloring of the edgeless graph `⊥ : SimpleGraph (Fin 3)` sending `0, 1 ↦ 0`
and `2 ↦ 1`. -/
def botFinThreeColoring : (⊥ : SimpleGraph (Fin 3)).Coloring (Fin 2) :=
  _root_.SimpleGraph.Coloring.mk ![(0 : Fin 2), 0, 1] fun h ↦ False.elim h

theorem botFinThreeColoring_def :
    botFinThreeColoring =
      _root_.SimpleGraph.Coloring.mk ![(0 : Fin 2), 0, 1] (fun h ↦ False.elim h) := by
  rfl

@[simp, grind =]
theorem botFinThreeColoring_apply (i : Fin 3) :
    botFinThreeColoring i = ![(0 : Fin 2), 0, 1] i := by
  rfl

/-- `botFinThreeColoring` hits both colors of `Fin 2`. -/
theorem botFinThreeColoring_surjective : Function.Surjective botFinThreeColoring := by
  intro c
  fin_cases c
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩

/-- The graph automorphism of `⊥ : SimpleGraph (Fin 3)` swapping vertices `1` and `2`. -/
def botFinThreeSwapIso : (⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.swap (1 : Fin 3) 2
  map_rel_iff' := by simp

@[simp, grind =]
theorem botFinThreeSwapIso_apply (i : Fin 3) :
    botFinThreeSwapIso i = Equiv.swap (1 : Fin 3) 2 i := by
  rfl

/-- Swapping `1` and `2` in `⊥ : SimpleGraph (Fin 3)` is a graph automorphism that is not
colorblind for `botFinThreeColoring`. -/
theorem not_isColorblind_botFinThreeSwapIso :
    ¬ IsColorblind botFinThreeColoring botFinThreeSwapIso := by
  intro h
  have h01 : botFinThreeColoring (0 : Fin 3) = botFinThreeColoring (1 : Fin 3) := by decide
  have himg := (@h 0 1).mp h01
  revert himg
  decide

/-- Swapping `1` and `2` does not belong to `colorblindAut botFinThreeColoring`. -/
theorem botFinThreeSwapIso_notMem_colorblindAut :
    botFinThreeSwapIso ∉ colorblindAut botFinThreeColoring :=
  not_isColorblind_botFinThreeSwapIso

/-- Swapping `0` and `1` in `⊥ : SimpleGraph (Fin 3)` preserves colors of `botFinThreeColoring`,
giving a nontrivial color-preserving automorphism. -/
theorem botFinThreeSwapZeroOne_mem_colorAut :
    (⟨⟨Equiv.swap (0 : Fin 3) 1, by simp⟩, by
      intro x y
      fin_cases x <;> fin_cases y <;> decide⟩ : colorblindAut botFinThreeColoring) ∈
      colorAut botFinThreeColoring := by
  intro x
  fin_cases x <;> decide

end Witnesses

end Coloring

end PaperLib.SimpleGraph
