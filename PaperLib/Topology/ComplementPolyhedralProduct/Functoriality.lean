module

public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import PaperLib.Topology.ComplementPolyhedralProduct.Basic
public import Mathlib.Analysis.Convex.Contractible

/-!
# Functoriality and Pair Homotopy Invariance of Polyhedral and Complement Polyhedral Products

Given an index type $\iota$, a lower set $F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$, and
coordinatewise families of pairs $(X_i, A_i)$ and $(Y_i, B_i)$, this module develops the
set-theoretic, continuous, homeomorphic, and pair-homotopy functoriality of polyhedral products
$\mathcal{Z}_F(\underline{X}, \underline{A})$ and complement polyhedral products
$\mathcal{U}_F(\underline{X}, \underline{A})$:

- Coordinatewise maps $f_i : X_i \to Y_i$ satisfying $f_i(A_i) \subseteq B_i$ restrict to maps
  `TopologicalSpace.polyhedralProductFun` and bundled continuous maps
  `TopologicalSpace.polyhedralProductMap`, preserving identities and compositions.
- Coordinatewise maps satisfy $f_i(X_i \setminus A_i) \subseteq Y_i \setminus B_i$ if and only if
  $f_i^{-1}(B_i) \subseteq A_i$ (`TopologicalSpace.mapsTo_compl_iff_preimage_subset`). Under this
  condition they restrict to `TopologicalSpace.complementPolyhedralProductFun` and
  `TopologicalSpace.complementPolyhedralProductMap`, agreeing pointwise with
  `TopologicalSpace.polyhedralProductMap` on $F^\vee$ and complementary pairs
  (`TopologicalSpace.coe_complementPolyhedralProductMap_eq_dual`).
- Coordinatewise pair homeomorphisms $e_i : X_i \simeq_{\mathrm{t}} Y_i$ with $e_i(A_i) = B_i$
  induce homeomorphisms `TopologicalSpace.polyhedralProductHomeomorph` and
  `TopologicalSpace.complementPolyhedralProductHomeomorph`.
- Coordinatewise pair homotopies and pair homotopy equivalences induce homotopies and bundled
  homotopy equivalences `TopologicalSpace.polyhedralProductHomotopyEquiv` and
  `TopologicalSpace.complementPolyhedralProductHomotopyEquiv`. Multiplying each coordinate pair
  $(X_i, A_i)$ by a contractible space $W_i$ preserves the homotopy types of both constructions
  (`TopologicalSpace.polyhedralProductProdContractibleHomotopyEquiv` and
  `TopologicalSpace.complementPolyhedralProductProdContractibleHomotopyEquiv`), witnessed
  nontrivially on $\mathrm{Fin}\,2$ with $X_i = W_i = \mathbb{R}$.

## Main declarations

- `TopologicalSpace.polyhedralProductFun`, `TopologicalSpace.polyhedralProductMap`: set-theoretic
  and continuous functoriality of polyhedral products under $f_i(A_i) \subseteq B_i$.
- `TopologicalSpace.mapsTo_compl_iff_preimage_subset`,
  `TopologicalSpace.complementPolyhedralProductFun`,
  `TopologicalSpace.complementPolyhedralProductMap`,
  `TopologicalSpace.coe_complementPolyhedralProductMap_eq_dual`: preimage functoriality of
  complement polyhedral products and agreement with combinatorial Alexander duality.
- `TopologicalSpace.polyhedralProductHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductHomeomorph`: pair homeomorphism invariance.
- `TopologicalSpace.polyhedralProductHomotopy`, `TopologicalSpace.polyhedralProductHomotopyEquiv`,
  `TopologicalSpace.complementPolyhedralProductHomotopy`,
  `TopologicalSpace.complementPolyhedralProductHomotopyEquiv`: pair homotopy and pair homotopy
  equivalence invariance.
- `TopologicalSpace.polyhedralProductProdContractibleHomotopyEquiv`,
  `TopologicalSpace.complementPolyhedralProductProdContractibleHomotopyEquiv`: homotopy invariance
  under products with contractible factors, with concrete nontrivial witnesses on $\mathrm{Fin}\,2$
  and $\mathbb{R}$.

## Source correspondence

- Section `\label{sec:complement_polyhedral_product}` and Subsection
  `\label{subsec:topology_and_functoriality}`: module overview of coordinatewise functoriality and
  pair homotopy invariance.
- Theorem `\label{thm:functoriality_and_deformation_retract}` (item 1):
  `TopologicalSpace.polyhedralSupport_subset_of_mapsTo`,
  `TopologicalSpace.mem_polyhedralProduct_of_mapsTo`, `TopologicalSpace.polyhedralProductFun`,
  `TopologicalSpace.polyhedralProductFun_def`, `TopologicalSpace.coe_polyhedralProductFun_apply`,
  `TopologicalSpace.polyhedralProductFun_id`, `TopologicalSpace.polyhedralProductFun_comp`,
  `TopologicalSpace.polyhedralProductMap`, `TopologicalSpace.polyhedralProductMap_def`,
  `TopologicalSpace.coe_polyhedralProductMap_apply`, `TopologicalSpace.polyhedralProductMap_id`,
  `TopologicalSpace.polyhedralProductMap_comp`.
- Theorem `\label{thm:functoriality_and_deformation_retract}` (item 2):
  `TopologicalSpace.mapsTo_compl_iff_preimage_subset`,
  `TopologicalSpace.mem_complementPolyhedralProduct_of_preimage_subset`,
  `TopologicalSpace.complementPolyhedralProductFun`,
  `TopologicalSpace.complementPolyhedralProductFun_def`,
  `TopologicalSpace.coe_complementPolyhedralProductFun_apply`,
  `TopologicalSpace.complementPolyhedralProductFun_id`,
  `TopologicalSpace.complementPolyhedralProductFun_comp`,
  `TopologicalSpace.complementPolyhedralProductMap`,
  `TopologicalSpace.complementPolyhedralProductMap_def`,
  `TopologicalSpace.coe_complementPolyhedralProductMap_apply`,
  `TopologicalSpace.complementPolyhedralProductMap_id`,
  `TopologicalSpace.complementPolyhedralProductMap_comp`,
  `TopologicalSpace.coe_complementPolyhedralProductMap_eq_dual`,
  `TopologicalSpace.polyhedralProductHomeomorph`,
  `TopologicalSpace.polyhedralProductHomeomorph_def`,
  `TopologicalSpace.coe_polyhedralProductHomeomorph_apply`,
  `TopologicalSpace.coe_polyhedralProductHomeomorph_symm_apply`,
  `TopologicalSpace.polyhedralProductHomeomorph_refl`,
  `TopologicalSpace.polyhedralProductHomeomorph_trans`,
  `TopologicalSpace.complementPolyhedralProductHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductHomeomorph_def`,
  `TopologicalSpace.coe_complementPolyhedralProductHomeomorph_apply`,
  `TopologicalSpace.coe_complementPolyhedralProductHomeomorph_symm_apply`,
  `TopologicalSpace.complementPolyhedralProductHomeomorph_refl`,
  `TopologicalSpace.complementPolyhedralProductHomeomorph_trans`.
- Theorem `\label{thm:functoriality_and_deformation_retract}` (item 3):
  `TopologicalSpace.polyhedralProductHomotopy`, `TopologicalSpace.polyhedralProductHomotopy_def`,
  `TopologicalSpace.coe_polyhedralProductHomotopy_apply`,
  `TopologicalSpace.polyhedralProductMap_homotopic`,
  `TopologicalSpace.complementPolyhedralProductHomotopy`,
  `TopologicalSpace.complementPolyhedralProductHomotopy_def`,
  `TopologicalSpace.coe_complementPolyhedralProductHomotopy_apply`,
  `TopologicalSpace.complementPolyhedralProductMap_homotopic`,
  `TopologicalSpace.polyhedralProductHomotopyEquiv`,
  `TopologicalSpace.polyhedralProductHomotopyEquiv_def`,
  `TopologicalSpace.polyhedralProductHomotopyEquiv_apply`,
  `TopologicalSpace.polyhedralProductHomotopyEquiv_symm_apply`,
  `TopologicalSpace.complementPolyhedralProductHomotopyEquiv`,
  `TopologicalSpace.complementPolyhedralProductHomotopyEquiv_def`,
  `TopologicalSpace.complementPolyhedralProductHomotopyEquiv_apply`,
  `TopologicalSpace.complementPolyhedralProductHomotopyEquiv_symm_apply`,
  `TopologicalSpace.polyhedralProductProdContractibleHomotopyEquiv`,
  `TopologicalSpace.polyhedralProductProdContractibleHomotopyEquiv_def`,
  `TopologicalSpace.coe_polyhedralProductProdContractibleHomotopyEquiv_apply`,
  `TopologicalSpace.complementPolyhedralProductProdContractibleHomotopyEquiv`,
  `TopologicalSpace.complementPolyhedralProductProdContractibleHomotopyEquiv_def`,
  `TopologicalSpace.coe_complementPolyhedralProductProdContractibleHomotopyEquiv_apply`,
  `TopologicalSpace.instNontrivialPolyhedralProductZeroSingletonSimplexOneBoundary`,
  `TopologicalSpace.instNontrivialComplementPolyhedralProductZeroSingletonSimplexOneBoundary`,
  `TopologicalSpace.polyhedralProductRealProdHomotopyEquiv`,
  `TopologicalSpace.polyhedralProductRealProdHomotopyEquiv_def`,
  `TopologicalSpace.coe_polyhedralProductRealProdHomotopyEquiv_apply`,
  `TopologicalSpace.complementPolyhedralProductRealProdHomotopyEquiv`,
  `TopologicalSpace.complementPolyhedralProductRealProdHomotopyEquiv_def`,
  `TopologicalSpace.coe_complementPolyhedralProductRealProdHomotopyEquiv_apply`,
  `TopologicalSpace.exists_ne_map_polyhedralProductRealProdHomotopyEquiv`,
  `TopologicalSpace.exists_ne_map_complementPolyhedralProductRealProdHomotopyEquiv`.
-/

@[expose] public section

namespace TopologicalSpace

open scoped ContinuousMap

/-! ### Set-theoretic coordinatewise functoriality -/

section SetFunctoriality

section TwoTypes

variable {ι : Type*} {X Y : ι → Type*} {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)}

/-- Coordinatewise maps satisfying `Set.MapsTo (f i) (A i) (B i)` shrink outside-subspace support:
$\mathrm{supp}_B(i \mapsto f_i(x_i)) \subseteq \mathrm{supp}_A(x)$. -/
theorem polyhedralSupport_subset_of_mapsTo {f : ∀ i, X i → Y i}
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (x : ∀ i, X i) :
    polyhedralSupport B (fun i ↦ f i (x i)) ⊆ polyhedralSupport A x :=
  fun i hi ↦ mem_polyhedralSupport_iff.mpr fun hxA ↦ mem_polyhedralSupport_iff.mp hi (hf i hxA)

/-- Coordinatewise maps satisfying `Set.MapsTo (f i) (A i) (B i)` map `polyhedralProduct A F` into
`polyhedralProduct B F`. -/
theorem mem_polyhedralProduct_of_mapsTo {F : LowerSet (Set ι)} {f : ∀ i, X i → Y i}
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) {x : ∀ i, X i} (hx : x ∈ polyhedralProduct A F) :
    (fun i ↦ f i (x i)) ∈ polyhedralProduct B F :=
  mem_polyhedralProduct_iff.mpr
    (F.lower (polyhedralSupport_subset_of_mapsTo hf x) (mem_polyhedralProduct_iff.mp hx))

/-- Set-theoretic restriction of $x \mapsto (i \mapsto f_i(x_i))$ to
`polyhedralProduct A F → polyhedralProduct B F` when $f_i(A_i) \subseteq B_i$ for every $i$. -/
def polyhedralProductFun (F : LowerSet (Set ι)) (f : ∀ i, X i → Y i)
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (x : polyhedralProduct A F) : polyhedralProduct B F :=
  ⟨fun i ↦ f i (x.1 i), mem_polyhedralProduct_of_mapsTo hf x.2⟩

lemma polyhedralProductFun_def (F : LowerSet (Set ι)) (f : ∀ i, X i → Y i)
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (x : polyhedralProduct A F) :
    polyhedralProductFun F f hf x =
      ⟨fun i ↦ f i (x.1 i), mem_polyhedralProduct_of_mapsTo hf x.2⟩ := rfl

@[simp, grind =]
lemma coe_polyhedralProductFun_apply (F : LowerSet (Set ι)) (f : ∀ i, X i → Y i)
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (x : polyhedralProduct A F) :
    (polyhedralProductFun F f hf x : ∀ i, Y i) = fun i ↦ f i (x.1 i) := rfl

/-- Coordinatewise maps send $X_i \setminus A_i$ into $Y_i \setminus B_i$ if and only if
$f_i^{-1}(B_i) \subseteq A_i$ for every $i \in \iota$. -/
theorem mapsTo_compl_iff_preimage_subset {f : ∀ i, X i → Y i} :
    (∀ i, Set.MapsTo (f i) (A i)ᶜ (B i)ᶜ) ↔ (∀ i, f i ⁻¹' B i ⊆ A i) :=
  forall_congr' fun _ ↦
    ⟨fun h _ hxB ↦ by_contra fun hxA ↦ h hxA hxB, fun h _ hxA hxB ↦ hxA (h hxB)⟩

/-- Coordinatewise maps satisfying $f_i^{-1}(B_i) \subseteq A_i$ map
`complementPolyhedralProduct A F` into `complementPolyhedralProduct B F`. -/
theorem mem_complementPolyhedralProduct_of_preimage_subset {F : LowerSet (Set ι)}
    {f : ∀ i, X i → Y i} (hf : ∀ i, f i ⁻¹' B i ⊆ A i) {x : ∀ i, X i}
    (hx : x ∈ complementPolyhedralProduct A F) :
    (fun i ↦ f i (x i)) ∈ complementPolyhedralProduct B F := by
  rw [mem_complementPolyhedralProduct_iff] at hx ⊢
  exact fun hB ↦ hx (F.lower (fun i hi ↦
    mem_polyhedralSupport_iff.mpr fun hxB ↦ mem_polyhedralSupport_iff.mp hi (hf i hxB)) hB)

/-- Set-theoretic restriction of $x \mapsto (i \mapsto f_i(x_i))$ to
`complementPolyhedralProduct A F → complementPolyhedralProduct B F` when
$f_i^{-1}(B_i) \subseteq A_i$ for every $i$. -/
def complementPolyhedralProductFun (F : LowerSet (Set ι)) (f : ∀ i, X i → Y i)
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (x : complementPolyhedralProduct A F) :
    complementPolyhedralProduct B F :=
  ⟨fun i ↦ f i (x.1 i), mem_complementPolyhedralProduct_of_preimage_subset hf x.2⟩

lemma complementPolyhedralProductFun_def (F : LowerSet (Set ι)) (f : ∀ i, X i → Y i)
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (x : complementPolyhedralProduct A F) :
    complementPolyhedralProductFun F f hf x =
      ⟨fun i ↦ f i (x.1 i), mem_complementPolyhedralProduct_of_preimage_subset hf x.2⟩ := rfl

@[simp, grind =]
lemma coe_complementPolyhedralProductFun_apply (F : LowerSet (Set ι)) (f : ∀ i, X i → Y i)
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (x : complementPolyhedralProduct A F) :
    (complementPolyhedralProductFun F f hf x : ∀ i, Y i) = fun i ↦ f i (x.1 i) := rfl

end TwoTypes

section IdComp

variable {ι : Type*}

/-- `polyhedralProductFun` sends the coordinatewise identity family to `id`. -/
@[simp]
theorem polyhedralProductFun_id {X : ι → Type*} {A : ∀ i, Set (X i)} (F : LowerSet (Set ι))
    (hf : ∀ i, Set.MapsTo (id : X i → X i) (A i) (A i)) :
    polyhedralProductFun F (fun i ↦ (id : X i → X i)) hf = id :=
  funext fun _ ↦ Subtype.ext rfl

/-- `polyhedralProductFun` commutes with coordinatewise function composition. -/
@[simp]
theorem polyhedralProductFun_comp {X Y Z : ι → Type*} {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)}
    {C : ∀ i, Set (Z i)} (F : LowerSet (Set ι)) (f : ∀ i, X i → Y i) (g : ∀ i, Y i → Z i)
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (hg : ∀ i, Set.MapsTo (g i) (B i) (C i)) :
    polyhedralProductFun F g hg ∘ polyhedralProductFun F f hf =
      polyhedralProductFun F (fun i ↦ g i ∘ f i) (fun i ↦ (hg i).comp (hf i)) := rfl

/-- `complementPolyhedralProductFun` sends the coordinatewise identity family to `id`. -/
@[simp]
theorem complementPolyhedralProductFun_id {X : ι → Type*} {A : ∀ i, Set (X i)}
    (F : LowerSet (Set ι)) (hf : ∀ i, (id : X i → X i) ⁻¹' A i ⊆ A i) :
    complementPolyhedralProductFun F (fun i ↦ (id : X i → X i)) hf = id :=
  funext fun _ ↦ Subtype.ext rfl

/-- `complementPolyhedralProductFun` commutes with coordinatewise function composition. -/
@[simp]
theorem complementPolyhedralProductFun_comp {X Y Z : ι → Type*} {A : ∀ i, Set (X i)}
    {B : ∀ i, Set (Y i)} {C : ∀ i, Set (Z i)} (F : LowerSet (Set ι))
    (f : ∀ i, X i → Y i) (g : ∀ i, Y i → Z i)
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hg : ∀ i, g i ⁻¹' C i ⊆ B i) :
    complementPolyhedralProductFun F g hg ∘ complementPolyhedralProductFun F f hf =
      complementPolyhedralProductFun F (fun i ↦ g i ∘ f i)
        (fun i ↦ (Set.preimage_mono (hg i)).trans (hf i)) := rfl

end IdComp

end SetFunctoriality

/-! ### Continuous functoriality, Alexander-dual agreement, and pair homeomorphisms -/

section ContinuousAndHomeomorph

section TwoSpaces

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)} (F : LowerSet (Set ι))

/-- Bundled continuous map `C(polyhedralProduct A F, polyhedralProduct B F)` induced by
coordinatewise continuous maps $f_i : C(X_i, Y_i)$ satisfying $f_i(A_i) \subseteq B_i$. -/
def polyhedralProductMap (f : ∀ i, C(X i, Y i)) (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) :
    C(polyhedralProduct A F, polyhedralProduct B F) where
  toFun := polyhedralProductFun F (fun i ↦ f i) hf
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ (f i).continuous.comp ((continuous_apply i).comp continuous_subtype_val))
    _

lemma polyhedralProductMap_def (f : ∀ i, C(X i, Y i)) (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) :
    polyhedralProductMap F f hf =
      ⟨polyhedralProductFun F (fun i ↦ f i) hf, Continuous.subtype_mk
        (continuous_pi fun i ↦
          (f i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)) _⟩ := rfl

@[simp, grind =]
lemma coe_polyhedralProductMap_apply (f : ∀ i, C(X i, Y i))
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (x : polyhedralProduct A F) :
    (polyhedralProductMap F f hf x : ∀ i, Y i) = fun i ↦ f i (x.1 i) := rfl

/-- Bundled continuous map `C(complementPolyhedralProduct A F, complementPolyhedralProduct B F)`
induced by coordinatewise continuous maps $f_i : C(X_i, Y_i)$ with $f_i^{-1}(B_i) \subseteq A_i$.
-/
def complementPolyhedralProductMap (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i ⁻¹' B i ⊆ A i) :
    C(complementPolyhedralProduct A F, complementPolyhedralProduct B F) where
  toFun := complementPolyhedralProductFun F (fun i ↦ f i) hf
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ (f i).continuous.comp ((continuous_apply i).comp continuous_subtype_val))
    _

lemma complementPolyhedralProductMap_def (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i ⁻¹' B i ⊆ A i) :
    complementPolyhedralProductMap F f hf =
      ⟨complementPolyhedralProductFun F (fun i ↦ f i) hf, Continuous.subtype_mk
        (continuous_pi fun i ↦
          (f i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)) _⟩ := rfl

@[simp, grind =]
lemma coe_complementPolyhedralProductMap_apply (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i ⁻¹' B i ⊆ A i)
    (x : complementPolyhedralProduct A F) :
    (complementPolyhedralProductMap F f hf x : ∀ i, Y i) = fun i ↦ f i (x.1 i) := rfl

/-- Dual agreement: `complementPolyhedralProductMap F f hf` agrees in ambient coordinates with
`polyhedralProductMap F.alexanderDual f` on the complementary pair family $(X_i, A_i^c)$. -/
theorem coe_complementPolyhedralProductMap_eq_dual (f : ∀ i, C(X i, Y i))
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (x : complementPolyhedralProduct A F)
    (hx_dual : x.1 ∈ polyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual := by
      rw [mem_polyhedralProduct_iff, polyhedralSupport_compl, LowerSet.mem_alexanderDual_iff,
        compl_compl]
      exact mem_complementPolyhedralProduct_iff.mp x.2) :
    (complementPolyhedralProductMap F f hf x : ∀ i, Y i) =
      (polyhedralProductMap F.alexanderDual f
        (mapsTo_compl_iff_preimage_subset.mpr hf) ⟨x.1, hx_dual⟩ : ∀ i, Y i) := rfl

/-- Homeomorphism `polyhedralProduct A F ≃ₜ polyhedralProduct B F` induced by coordinatewise
homeomorphisms $e_i : X_i \simeq_{\mathrm{t}} Y_i$ satisfying $e_i(A_i) = B_i$. -/
def polyhedralProductHomeomorph (e : ∀ i, X i ≃ₜ Y i) (he : ∀ i, e i '' A i = B i) :
    polyhedralProduct A F ≃ₜ polyhedralProduct B F where
  toFun := polyhedralProductFun F (fun i ↦ e i)
    (fun i _ hx ↦ he i ▸ Set.mem_image_of_mem (e i) hx)
  invFun := polyhedralProductFun F (fun i ↦ (e i).symm)
    (fun i _ hy ↦ by obtain ⟨a, ha, rfl⟩ := he i ▸ hy; simpa using ha)
  left_inv x := Subtype.ext (funext fun i ↦ (e i).symm_apply_apply (x.1 i))
  right_inv y := Subtype.ext (funext fun i ↦ (e i).apply_symm_apply (y.1 i))
  continuous_toFun := (polyhedralProductMap F (fun i ↦ (e i : C(X i, Y i)))
    (fun i _ hx ↦ he i ▸ Set.mem_image_of_mem (e i) hx)).continuous
  continuous_invFun := (polyhedralProductMap F (fun i ↦ ((e i).symm : C(Y i, X i)))
    (fun i _ hy ↦ by obtain ⟨a, ha, rfl⟩ := he i ▸ hy; simpa using ha)).continuous

lemma polyhedralProductHomeomorph_def (e : ∀ i, X i ≃ₜ Y i) (he : ∀ i, e i '' A i = B i) :
    polyhedralProductHomeomorph F e he =
      ⟨⟨polyhedralProductFun F (fun i ↦ e i) (fun i _ hx ↦ he i ▸ Set.mem_image_of_mem (e i) hx),
        polyhedralProductFun F (fun i ↦ (e i).symm)
          (fun i _ hy ↦ by obtain ⟨a, ha, rfl⟩ := he i ▸ hy; simpa using ha),
        fun x ↦ Subtype.ext (funext fun i ↦ (e i).symm_apply_apply (x.1 i)),
        fun y ↦ Subtype.ext (funext fun i ↦ (e i).apply_symm_apply (y.1 i))⟩,
        (polyhedralProductMap F (fun i ↦ (e i : C(X i, Y i)))
          (fun i _ hx ↦ he i ▸ Set.mem_image_of_mem (e i) hx)).continuous,
        (polyhedralProductMap F (fun i ↦ ((e i).symm : C(Y i, X i)))
          (fun i _ hy ↦ by obtain ⟨a, ha, rfl⟩ := he i ▸ hy; simpa using ha)).continuous⟩ := rfl

@[simp, grind =]
lemma coe_polyhedralProductHomeomorph_apply (e : ∀ i, X i ≃ₜ Y i) (he : ∀ i, e i '' A i = B i)
    (x : polyhedralProduct A F) :
    (polyhedralProductHomeomorph F e he x : ∀ i, Y i) = fun i ↦ e i (x.1 i) := rfl

@[simp, grind =]
lemma coe_polyhedralProductHomeomorph_symm_apply (e : ∀ i, X i ≃ₜ Y i) (he : ∀ i, e i '' A i = B i)
    (y : polyhedralProduct B F) :
    ((polyhedralProductHomeomorph F e he).symm y : ∀ i, X i) = fun i ↦ (e i).symm (y.1 i) := rfl

/-- Homeomorphism `complementPolyhedralProduct A F ≃ₜ complementPolyhedralProduct B F` induced by
coordinatewise homeomorphisms $e_i : X_i \simeq_{\mathrm{t}} Y_i$ satisfying $e_i(A_i) = B_i$. -/
def complementPolyhedralProductHomeomorph (e : ∀ i, X i ≃ₜ Y i) (he : ∀ i, e i '' A i = B i) :
    complementPolyhedralProduct A F ≃ₜ complementPolyhedralProduct B F where
  toFun := complementPolyhedralProductFun F (fun i ↦ e i)
    (fun i x hx ↦ by
      obtain ⟨a, ha, hae⟩ := he i ▸ (hx : e i x ∈ B i)
      exact (e i).injective hae ▸ ha)
  invFun := complementPolyhedralProductFun F (fun i ↦ (e i).symm)
    (fun i y hy ↦ he i ▸ ⟨(e i).symm y, hy, (e i).apply_symm_apply y⟩)
  left_inv x := Subtype.ext (funext fun i ↦ (e i).symm_apply_apply (x.1 i))
  right_inv y := Subtype.ext (funext fun i ↦ (e i).apply_symm_apply (y.1 i))
  continuous_toFun := (complementPolyhedralProductMap F (fun i ↦ (e i : C(X i, Y i)))
    (fun i x hx ↦ by
      obtain ⟨a, ha, hae⟩ := he i ▸ (hx : e i x ∈ B i)
      exact (e i).injective hae ▸ ha)).continuous
  continuous_invFun := (complementPolyhedralProductMap F (fun i ↦ ((e i).symm : C(Y i, X i)))
    (fun i y hy ↦ he i ▸ ⟨(e i).symm y, hy, (e i).apply_symm_apply y⟩)).continuous

lemma complementPolyhedralProductHomeomorph_def (e : ∀ i, X i ≃ₜ Y i)
    (he : ∀ i, e i '' A i = B i) :
    complementPolyhedralProductHomeomorph F e he =
      ⟨⟨complementPolyhedralProductFun F (fun i ↦ e i)
          (fun i x hx ↦ by
            obtain ⟨a, ha, hae⟩ := he i ▸ (hx : e i x ∈ B i)
            exact (e i).injective hae ▸ ha),
        complementPolyhedralProductFun F (fun i ↦ (e i).symm)
          (fun i y hy ↦ he i ▸ ⟨(e i).symm y, hy, (e i).apply_symm_apply y⟩),
        fun x ↦ Subtype.ext (funext fun i ↦ (e i).symm_apply_apply (x.1 i)),
        fun y ↦ Subtype.ext (funext fun i ↦ (e i).apply_symm_apply (y.1 i))⟩,
        (complementPolyhedralProductMap F (fun i ↦ (e i : C(X i, Y i)))
          (fun i x hx ↦ by
            obtain ⟨a, ha, hae⟩ := he i ▸ (hx : e i x ∈ B i)
            exact (e i).injective hae ▸ ha)).continuous,
        (complementPolyhedralProductMap F (fun i ↦ ((e i).symm : C(Y i, X i)))
          (fun i y hy ↦ he i ▸ ⟨(e i).symm y, hy, (e i).apply_symm_apply y⟩)).continuous⟩ := rfl

@[simp, grind =]
lemma coe_complementPolyhedralProductHomeomorph_apply (e : ∀ i, X i ≃ₜ Y i)
    (he : ∀ i, e i '' A i = B i) (x : complementPolyhedralProduct A F) :
    (complementPolyhedralProductHomeomorph F e he x : ∀ i, Y i) = fun i ↦ e i (x.1 i) := rfl

@[simp, grind =]
lemma coe_complementPolyhedralProductHomeomorph_symm_apply (e : ∀ i, X i ≃ₜ Y i)
    (he : ∀ i, e i '' A i = B i) (y : complementPolyhedralProduct B F) :
    ((complementPolyhedralProductHomeomorph F e he).symm y : ∀ i, X i) =
      fun i ↦ (e i).symm (y.1 i) := rfl

end TwoSpaces

section IdRefl

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {A : ∀ i, Set (X i)}
  (F : LowerSet (Set ι))

/-- `polyhedralProductMap` preserves the identity continuous map. -/
@[simp]
theorem polyhedralProductMap_id (hf : ∀ i, Set.MapsTo (ContinuousMap.id (X i)) (A i) (A i)) :
    polyhedralProductMap F (fun i ↦ ContinuousMap.id (X i)) hf =
      ContinuousMap.id (polyhedralProduct A F) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext rfl

/-- `complementPolyhedralProductMap` preserves the identity continuous map. -/
@[simp]
theorem complementPolyhedralProductMap_id (hf : ∀ i, (ContinuousMap.id (X i)) ⁻¹' A i ⊆ A i) :
    complementPolyhedralProductMap F (fun i ↦ ContinuousMap.id (X i)) hf =
      ContinuousMap.id (complementPolyhedralProduct A F) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext rfl

/-- `polyhedralProductHomeomorph` sends `Homeomorph.refl` in each coordinate to `Homeomorph.refl`.
-/
@[simp]
theorem polyhedralProductHomeomorph_refl (he : ∀ i, Homeomorph.refl (X i) '' A i = A i) :
    polyhedralProductHomeomorph F (fun i ↦ Homeomorph.refl (X i)) he =
      Homeomorph.refl (polyhedralProduct A F) :=
  Homeomorph.ext fun _ ↦ Subtype.ext rfl

/-- `complementPolyhedralProductHomeomorph` sends `Homeomorph.refl` in each coordinate to
`Homeomorph.refl`. -/
@[simp]
theorem complementPolyhedralProductHomeomorph_refl (he : ∀ i, Homeomorph.refl (X i) '' A i = A i) :
    complementPolyhedralProductHomeomorph F (fun i ↦ Homeomorph.refl (X i)) he =
      Homeomorph.refl (complementPolyhedralProduct A F) :=
  Homeomorph.ext fun _ ↦ Subtype.ext rfl

end IdRefl

section CompTrans

variable {ι : Type*} {X Y Z : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] [∀ i, TopologicalSpace (Z i)]
  {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)} {C : ∀ i, Set (Z i)} (F : LowerSet (Set ι))

/-- `polyhedralProductMap` commutes with composition of continuous maps. -/
@[simp]
theorem polyhedralProductMap_comp (f : ∀ i, C(X i, Y i)) (g : ∀ i, C(Y i, Z i))
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (hg : ∀ i, Set.MapsTo (g i) (B i) (C i)) :
    (polyhedralProductMap F g hg).comp (polyhedralProductMap F f hf) =
      polyhedralProductMap F (fun i ↦ (g i).comp (f i)) (fun i ↦ (hg i).comp (hf i)) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext rfl

/-- `complementPolyhedralProductMap` commutes with composition of continuous maps. -/
@[simp]
theorem complementPolyhedralProductMap_comp (f : ∀ i, C(X i, Y i)) (g : ∀ i, C(Y i, Z i))
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hg : ∀ i, g i ⁻¹' C i ⊆ B i) :
    (complementPolyhedralProductMap F g hg).comp (complementPolyhedralProductMap F f hf) =
      complementPolyhedralProductMap F (fun i ↦ (g i).comp (f i))
        (fun i ↦ (Set.preimage_mono (hg i)).trans (hf i)) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext rfl

/-- `polyhedralProductHomeomorph` commutes with `Homeomorph.trans`. -/
@[simp]
theorem polyhedralProductHomeomorph_trans (e₁ : ∀ i, X i ≃ₜ Y i) (e₂ : ∀ i, Y i ≃ₜ Z i)
    (he₁ : ∀ i, e₁ i '' A i = B i) (he₂ : ∀ i, e₂ i '' B i = C i) :
    (polyhedralProductHomeomorph F e₁ he₁).trans (polyhedralProductHomeomorph F e₂ he₂) =
      polyhedralProductHomeomorph F (fun i ↦ (e₁ i).trans (e₂ i))
        (fun i ↦ (Set.image_comp (e₂ i) (e₁ i) (A i)).trans
          ((congrArg (Set.image (e₂ i)) (he₁ i)).trans (he₂ i))) :=
  Homeomorph.ext fun _ ↦ Subtype.ext rfl

/-- `complementPolyhedralProductHomeomorph` commutes with `Homeomorph.trans`. -/
@[simp]
theorem complementPolyhedralProductHomeomorph_trans (e₁ : ∀ i, X i ≃ₜ Y i) (e₂ : ∀ i, Y i ≃ₜ Z i)
    (he₁ : ∀ i, e₁ i '' A i = B i) (he₂ : ∀ i, e₂ i '' B i = C i) :
    (complementPolyhedralProductHomeomorph F e₁ he₁).trans
        (complementPolyhedralProductHomeomorph F e₂ he₂) =
      complementPolyhedralProductHomeomorph F (fun i ↦ (e₁ i).trans (e₂ i))
        (fun i ↦ (Set.image_comp (e₂ i) (e₁ i) (A i)).trans
          ((congrArg (Set.image (e₂ i)) (he₁ i)).trans (he₂ i))) :=
  Homeomorph.ext fun _ ↦ Subtype.ext rfl

end CompTrans

end ContinuousAndHomeomorph

/-! ### Pair homotopies, pair homotopy equivalences, and contractible factor invariance -/

section HomotopyInvariance

section PairHomotopyAndEquiv

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  {A : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)}

/-- Homotopy between `polyhedralProductMap F f hf` and `polyhedralProductMap F g hg` induced by
coordinatewise pair homotopies $H_i$ satisfying $H_i(t, A_i) \subseteq B_i$ for all $t \in [0, 1]$.
-/
def polyhedralProductHomotopy (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (hg : ∀ i, Set.MapsTo (g i) (A i) (B i))
    (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H i (t, x)) (A i) (B i)) :
    (polyhedralProductMap F f hf).Homotopy (polyhedralProductMap F g hg) where
  toFun tx := polyhedralProductFun F (fun i x ↦ H i (tx.1, x)) (fun i ↦ hH i tx.1) tx.2
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ (H i).continuous_toFun.comp
      (continuous_fst.prodMk
        (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd))) _
  map_zero_left x := Subtype.ext (funext fun i ↦ (H i).apply_zero (x.1 i))
  map_one_left x := Subtype.ext (funext fun i ↦ (H i).apply_one (x.1 i))

lemma polyhedralProductHomotopy_def (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (hg : ∀ i, Set.MapsTo (g i) (A i) (B i))
    (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H i (t, x)) (A i) (B i)) :
    polyhedralProductHomotopy F hf hg H hH =
      ⟨⟨fun tx ↦ polyhedralProductFun F (fun i x ↦ H i (tx.1, x)) (fun i ↦ hH i tx.1) tx.2,
        Continuous.subtype_mk (continuous_pi fun i ↦ (H i).continuous_toFun.comp
          (continuous_fst.prodMk
            (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd))) _⟩,
        fun x ↦ Subtype.ext (funext fun i ↦ (H i).apply_zero (x.1 i)),
        fun x ↦ Subtype.ext (funext fun i ↦ (H i).apply_one (x.1 i))⟩ := rfl

@[simp, grind =]
lemma coe_polyhedralProductHomotopy_apply (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (hg : ∀ i, Set.MapsTo (g i) (A i) (B i))
    (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H i (t, x)) (A i) (B i))
    (tx : unitInterval × polyhedralProduct A F) :
    (polyhedralProductHomotopy F hf hg H hH tx : ∀ i, Y i) =
      fun i ↦ H i (tx.1, (tx.2 : ∀ i, X i) i) := rfl

/-- Coordinatewise pair homotopies $H_i$ with $H_i(t, A_i) \subseteq B_i$ imply that
`polyhedralProductMap F f hf` and `polyhedralProductMap F g hg` are homotopic. -/
theorem polyhedralProductMap_homotopic (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, Set.MapsTo (f i) (A i) (B i)) (hg : ∀ i, Set.MapsTo (g i) (A i) (B i))
    (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H i (t, x)) (A i) (B i)) :
    (polyhedralProductMap F f hf).Homotopic (polyhedralProductMap F g hg) :=
  ⟨polyhedralProductHomotopy F hf hg H hH⟩

/-- Homotopy between `complementPolyhedralProductMap F f hf` and
`complementPolyhedralProductMap F g hg` induced by coordinatewise homotopies $H_i$ satisfying
$H_i(t, \cdot)^{-1}(B_i) \subseteq A_i$ for all $t \in [0, 1]$. -/
def complementPolyhedralProductHomotopy (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hg : ∀ i, g i ⁻¹' B i ⊆ A i) (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), (fun x ↦ H i (t, x)) ⁻¹' B i ⊆ A i) :
    (complementPolyhedralProductMap F f hf).Homotopy (complementPolyhedralProductMap F g hg) where
  toFun tx := complementPolyhedralProductFun F (fun i x ↦ H i (tx.1, x)) (fun i ↦ hH i tx.1) tx.2
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ (H i).continuous_toFun.comp
      (continuous_fst.prodMk
        (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd))) _
  map_zero_left x := Subtype.ext (funext fun i ↦ (H i).apply_zero (x.1 i))
  map_one_left x := Subtype.ext (funext fun i ↦ (H i).apply_one (x.1 i))

lemma complementPolyhedralProductHomotopy_def (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hg : ∀ i, g i ⁻¹' B i ⊆ A i) (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), (fun x ↦ H i (t, x)) ⁻¹' B i ⊆ A i) :
    complementPolyhedralProductHomotopy F hf hg H hH =
      ⟨⟨fun tx ↦ complementPolyhedralProductFun F (fun i x ↦ H i (tx.1, x))
          (fun i ↦ hH i tx.1) tx.2,
        Continuous.subtype_mk (continuous_pi fun i ↦ (H i).continuous_toFun.comp
          (continuous_fst.prodMk
            (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd))) _⟩,
        fun x ↦ Subtype.ext (funext fun i ↦ (H i).apply_zero (x.1 i)),
        fun x ↦ Subtype.ext (funext fun i ↦ (H i).apply_one (x.1 i))⟩ := rfl

@[simp, grind =]
lemma coe_complementPolyhedralProductHomotopy_apply (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hg : ∀ i, g i ⁻¹' B i ⊆ A i) (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), (fun x ↦ H i (t, x)) ⁻¹' B i ⊆ A i)
    (tx : unitInterval × complementPolyhedralProduct A F) :
    (complementPolyhedralProductHomotopy F hf hg H hH tx : ∀ i, Y i) =
      fun i ↦ H i (tx.1, (tx.2 : ∀ i, X i) i) := rfl

/-- Coordinatewise homotopies $H_i$ with $H_i(t, \cdot)^{-1}(B_i) \subseteq A_i$ imply that
`complementPolyhedralProductMap F f hf` and `complementPolyhedralProductMap F g hg` are homotopic.
-/
theorem complementPolyhedralProductMap_homotopic (F : LowerSet (Set ι)) {f g : ∀ i, C(X i, Y i)}
    (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hg : ∀ i, g i ⁻¹' B i ⊆ A i) (H : ∀ i, (f i).Homotopy (g i))
    (hH : ∀ i (t : unitInterval), (fun x ↦ H i (t, x)) ⁻¹' B i ⊆ A i) :
    (complementPolyhedralProductMap F f hf).Homotopic (complementPolyhedralProductMap F g hg) :=
  ⟨complementPolyhedralProductHomotopy F hf hg H hH⟩

/-- Homotopy equivalence `polyhedralProduct A F ≃ₕ polyhedralProduct B F` induced by coordinatewise
pair homotopy equivalences $(f_i, k_i)$ between $(X_i, A_i)$ and $(Y_i, B_i)$. -/
def polyhedralProductHomotopyEquiv (F : LowerSet (Set ι)) (f : ∀ i, C(X i, Y i))
    (k : ∀ i, C(Y i, X i)) (hf : ∀ i, Set.MapsTo (f i) (A i) (B i))
    (hk : ∀ i, Set.MapsTo (k i) (B i) (A i))
    (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H₁ i (t, x)) (A i) (A i))
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), Set.MapsTo (fun y ↦ H₂ i (t, y)) (B i) (B i)) :
    polyhedralProduct A F ≃ₕ polyhedralProduct B F where
  toFun := polyhedralProductMap F f hf
  invFun := polyhedralProductMap F k hk
  left_inv := by
    rw [polyhedralProductMap_comp, ← polyhedralProductMap_id F (fun _ ↦ Set.mapsTo_id _)]
    exact polyhedralProductMap_homotopic F _ _ H₁ hH₁
  right_inv := by
    rw [polyhedralProductMap_comp, ← polyhedralProductMap_id F (fun _ ↦ Set.mapsTo_id _)]
    exact polyhedralProductMap_homotopic F _ _ H₂ hH₂

lemma polyhedralProductHomotopyEquiv_def (F : LowerSet (Set ι)) (f : ∀ i, C(X i, Y i))
    (k : ∀ i, C(Y i, X i)) (hf : ∀ i, Set.MapsTo (f i) (A i) (B i))
    (hk : ∀ i, Set.MapsTo (k i) (B i) (A i))
    (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H₁ i (t, x)) (A i) (A i))
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), Set.MapsTo (fun y ↦ H₂ i (t, y)) (B i) (B i)) :
    polyhedralProductHomotopyEquiv F f k hf hk H₁ hH₁ H₂ hH₂ =
      ⟨polyhedralProductMap F f hf, polyhedralProductMap F k hk,
        by
          rw [polyhedralProductMap_comp, ← polyhedralProductMap_id F (fun _ ↦ Set.mapsTo_id _)]
          exact polyhedralProductMap_homotopic F _ _ H₁ hH₁,
        by
          rw [polyhedralProductMap_comp, ← polyhedralProductMap_id F (fun _ ↦ Set.mapsTo_id _)]
          exact polyhedralProductMap_homotopic F _ _ H₂ hH₂⟩ := rfl

@[simp, grind =]
lemma polyhedralProductHomotopyEquiv_apply (F : LowerSet (Set ι)) (f : ∀ i, C(X i, Y i))
    (k : ∀ i, C(Y i, X i)) (hf : ∀ i, Set.MapsTo (f i) (A i) (B i))
    (hk : ∀ i, Set.MapsTo (k i) (B i) (A i))
    (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H₁ i (t, x)) (A i) (A i))
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), Set.MapsTo (fun y ↦ H₂ i (t, y)) (B i) (B i))
    (x : polyhedralProduct A F) :
    polyhedralProductHomotopyEquiv F f k hf hk H₁ hH₁ H₂ hH₂ x =
      polyhedralProductMap F f hf x := rfl

@[simp, grind =]
lemma polyhedralProductHomotopyEquiv_symm_apply (F : LowerSet (Set ι)) (f : ∀ i, C(X i, Y i))
    (k : ∀ i, C(Y i, X i)) (hf : ∀ i, Set.MapsTo (f i) (A i) (B i))
    (hk : ∀ i, Set.MapsTo (k i) (B i) (A i))
    (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), Set.MapsTo (fun x ↦ H₁ i (t, x)) (A i) (A i))
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), Set.MapsTo (fun y ↦ H₂ i (t, y)) (B i) (B i))
    (y : polyhedralProduct B F) :
    (polyhedralProductHomotopyEquiv F f k hf hk H₁ hH₁ H₂ hH₂).symm y =
      polyhedralProductMap F k hk y := rfl

/-- Homotopy equivalence `complementPolyhedralProduct A F ≃ₕ complementPolyhedralProduct B F`
induced by coordinatewise preimage-preserving homotopy equivalences $(f_i, k_i)$. -/
def complementPolyhedralProductHomotopyEquiv (F : LowerSet (Set ι)) (f : ∀ i, C(X i, Y i))
    (k : ∀ i, C(Y i, X i)) (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hk : ∀ i, k i ⁻¹' A i ⊆ B i)
    (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), (fun x ↦ H₁ i (t, x)) ⁻¹' A i ⊆ A i)
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), (fun y ↦ H₂ i (t, y)) ⁻¹' B i ⊆ B i) :
    complementPolyhedralProduct A F ≃ₕ complementPolyhedralProduct B F where
  toFun := complementPolyhedralProductMap F f hf
  invFun := complementPolyhedralProductMap F k hk
  left_inv := by
    rw [complementPolyhedralProductMap_comp,
      ← complementPolyhedralProductMap_id F (fun _ ↦ Set.Subset.rfl)]
    exact complementPolyhedralProductMap_homotopic F _ _ H₁ hH₁
  right_inv := by
    rw [complementPolyhedralProductMap_comp,
      ← complementPolyhedralProductMap_id F (fun _ ↦ Set.Subset.rfl)]
    exact complementPolyhedralProductMap_homotopic F _ _ H₂ hH₂

lemma complementPolyhedralProductHomotopyEquiv_def (F : LowerSet (Set ι)) (f : ∀ i, C(X i, Y i))
    (k : ∀ i, C(Y i, X i)) (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hk : ∀ i, k i ⁻¹' A i ⊆ B i)
    (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), (fun x ↦ H₁ i (t, x)) ⁻¹' A i ⊆ A i)
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), (fun y ↦ H₂ i (t, y)) ⁻¹' B i ⊆ B i) :
    complementPolyhedralProductHomotopyEquiv F f k hf hk H₁ hH₁ H₂ hH₂ =
      ⟨complementPolyhedralProductMap F f hf, complementPolyhedralProductMap F k hk,
        by
          rw [complementPolyhedralProductMap_comp,
            ← complementPolyhedralProductMap_id F (fun _ ↦ Set.Subset.rfl)]
          exact complementPolyhedralProductMap_homotopic F _ _ H₁ hH₁,
        by
          rw [complementPolyhedralProductMap_comp,
            ← complementPolyhedralProductMap_id F (fun _ ↦ Set.Subset.rfl)]
          exact complementPolyhedralProductMap_homotopic F _ _ H₂ hH₂⟩ := rfl

@[simp, grind =]
lemma complementPolyhedralProductHomotopyEquiv_apply (F : LowerSet (Set ι)) (f : ∀ i, C(X i, Y i))
    (k : ∀ i, C(Y i, X i)) (hf : ∀ i, f i ⁻¹' B i ⊆ A i) (hk : ∀ i, k i ⁻¹' A i ⊆ B i)
    (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), (fun x ↦ H₁ i (t, x)) ⁻¹' A i ⊆ A i)
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), (fun y ↦ H₂ i (t, y)) ⁻¹' B i ⊆ B i)
    (x : complementPolyhedralProduct A F) :
    complementPolyhedralProductHomotopyEquiv F f k hf hk H₁ hH₁ H₂ hH₂ x =
      complementPolyhedralProductMap F f hf x := rfl

@[simp, grind =]
lemma complementPolyhedralProductHomotopyEquiv_symm_apply (F : LowerSet (Set ι))
    (f : ∀ i, C(X i, Y i)) (k : ∀ i, C(Y i, X i)) (hf : ∀ i, f i ⁻¹' B i ⊆ A i)
    (hk : ∀ i, k i ⁻¹' A i ⊆ B i) (H₁ : ∀ i, ((k i).comp (f i)).Homotopy (.id (X i)))
    (hH₁ : ∀ i (t : unitInterval), (fun x ↦ H₁ i (t, x)) ⁻¹' A i ⊆ A i)
    (H₂ : ∀ i, ((f i).comp (k i)).Homotopy (.id (Y i)))
    (hH₂ : ∀ i (t : unitInterval), (fun y ↦ H₂ i (t, y)) ⁻¹' B i ⊆ B i)
    (y : complementPolyhedralProduct B F) :
    (complementPolyhedralProductHomotopyEquiv F f k hf hk H₁ hH₁ H₂ hH₂).symm y =
      complementPolyhedralProductMap F k hk y := rfl

end PairHomotopyAndEquiv

section ContractibleFactors

variable {ι : Type*} {X W : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (W i)]

/-- Multiplying each coordinate pair $(X_i, A_i)$ by a contractible space $W_i$ preserves the
homotopy type of `polyhedralProduct` via coordinatewise first-factor projection. -/
noncomputable def polyhedralProductProdContractibleHomotopyEquiv [∀ i, ContractibleSpace (W i)]
    (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    polyhedralProduct (fun i ↦ A i ×ˢ (Set.univ : Set (W i))) F ≃ₕ polyhedralProduct A F :=
  polyhedralProductHomotopyEquiv F (fun _ ↦ ContinuousMap.fst)
    (fun i ↦ (ContinuousMap.id (X i)).prodMk
      (ContinuousMap.const (X i) (id_nullhomotopic (W i)).choose))
    (fun _ _ hp ↦ hp.1) (fun _ _ hx ↦ ⟨hx, Set.mem_univ _⟩)
    (fun i ↦ ⟨⟨fun tp ↦ (tp.2.1, (id_nullhomotopic (W i)).choose_spec.some.symm (tp.1, tp.2.2)),
      by fun_prop⟩, fun _ ↦ Prod.ext rfl (by simp), fun _ ↦ Prod.ext rfl (by simp)⟩)
    (fun _ _ _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
    (fun i ↦ ContinuousMap.Homotopy.refl (ContinuousMap.id (X i))) (fun _ _ _ hx ↦ hx)

lemma polyhedralProductProdContractibleHomotopyEquiv_def [∀ i, ContractibleSpace (W i)]
    (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    polyhedralProductProdContractibleHomotopyEquiv (W := W) A F =
      polyhedralProductHomotopyEquiv (A := fun i ↦ A i ×ˢ (Set.univ : Set (W i))) (B := A) F
        (fun _ ↦ ContinuousMap.fst)
        (fun i ↦ (ContinuousMap.id (X i)).prodMk
          (ContinuousMap.const (X i) (id_nullhomotopic (W i)).choose))
        (fun _ _ hp ↦ hp.1) (fun _ _ hx ↦ ⟨hx, Set.mem_univ _⟩)
        (fun i ↦ ⟨⟨fun tp ↦
          (tp.2.1, (id_nullhomotopic (W i)).choose_spec.some.symm (tp.1, tp.2.2)),
          by fun_prop⟩, fun _ ↦ Prod.ext rfl (by simp), fun _ ↦ Prod.ext rfl (by simp)⟩)
        (fun _ _ _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
        (fun i ↦ ContinuousMap.Homotopy.refl (ContinuousMap.id (X i))) (fun _ _ _ hx ↦ hx) := rfl

@[simp, grind =]
lemma coe_polyhedralProductProdContractibleHomotopyEquiv_apply [∀ i, ContractibleSpace (W i)]
    (A : ∀ i, Set (X i)) (F : LowerSet (Set ι))
    (x : polyhedralProduct (fun i ↦ A i ×ˢ (Set.univ : Set (W i))) F) :
    (polyhedralProductProdContractibleHomotopyEquiv A F x : ∀ i, X i) = fun i ↦ (x.1 i).1 := rfl

/-- Multiplying each coordinate pair $(X_i, A_i)$ by a contractible space $W_i$ preserves the
homotopy type of `complementPolyhedralProduct` via coordinatewise first-factor projection. -/
noncomputable def complementPolyhedralProductProdContractibleHomotopyEquiv
    [∀ i, ContractibleSpace (W i)] (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    complementPolyhedralProduct (fun i ↦ A i ×ˢ (Set.univ : Set (W i))) F ≃ₕ
      complementPolyhedralProduct A F :=
  complementPolyhedralProductHomotopyEquiv F (fun _ ↦ ContinuousMap.fst)
    (fun i ↦ (ContinuousMap.id (X i)).prodMk
      (ContinuousMap.const (X i) (id_nullhomotopic (W i)).choose))
    (fun _ _ hp ↦ ⟨hp, Set.mem_univ _⟩) (fun _ _ hx ↦ hx.1)
    (fun i ↦ ⟨⟨fun tp ↦ (tp.2.1, (id_nullhomotopic (W i)).choose_spec.some.symm (tp.1, tp.2.2)),
      by fun_prop⟩, fun _ ↦ Prod.ext rfl (by simp), fun _ ↦ Prod.ext rfl (by simp)⟩)
    (fun _ _ _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
    (fun i ↦ ContinuousMap.Homotopy.refl (ContinuousMap.id (X i))) (fun _ _ _ hx ↦ hx)

lemma complementPolyhedralProductProdContractibleHomotopyEquiv_def [∀ i, ContractibleSpace (W i)]
    (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    complementPolyhedralProductProdContractibleHomotopyEquiv (W := W) A F =
      complementPolyhedralProductHomotopyEquiv
        (A := fun i ↦ A i ×ˢ (Set.univ : Set (W i))) (B := A) F
        (fun _ ↦ ContinuousMap.fst)
        (fun i ↦ (ContinuousMap.id (X i)).prodMk
          (ContinuousMap.const (X i) (id_nullhomotopic (W i)).choose))
        (fun _ _ hp ↦ ⟨hp, Set.mem_univ _⟩) (fun _ _ hx ↦ hx.1)
        (fun i ↦ ⟨⟨fun tp ↦
          (tp.2.1, (id_nullhomotopic (W i)).choose_spec.some.symm (tp.1, tp.2.2)),
          by fun_prop⟩, fun _ ↦ Prod.ext rfl (by simp), fun _ ↦ Prod.ext rfl (by simp)⟩)
        (fun _ _ _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
        (fun i ↦ ContinuousMap.Homotopy.refl (ContinuousMap.id (X i))) (fun _ _ _ hx ↦ hx) := rfl

@[simp, grind =]
lemma coe_complementPolyhedralProductProdContractibleHomotopyEquiv_apply
    [∀ i, ContractibleSpace (W i)] (A : ∀ i, Set (X i)) (F : LowerSet (Set ι))
    (x : complementPolyhedralProduct (fun i ↦ A i ×ˢ (Set.univ : Set (W i))) F) :
    (complementPolyhedralProductProdContractibleHomotopyEquiv A F x : ∀ i, X i) =
      fun i ↦ (x.1 i).1 := rfl

end ContractibleFactors

end HomotopyInvariance

/-! ### Concrete nontrivial contractible-factor witnesses on `Fin 2` and `ℝ` -/

section ConcreteWitnesses

/-- The planar coordinate-axes polyhedral product $(\mathbb{R}, \{0\})^{\partial \Delta^1}$ on
`Fin 2` is `Nontrivial`. -/
instance instNontrivialPolyhedralProductZeroSingletonSimplexOneBoundary :
    Nontrivial (polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary) :=
  ⟨⟨fun _ ↦ 0, by
      rw [polyhedralProduct_zeroSingleton_simplexOneBoundary_eq, Set.mem_ofPred_eq]
      exact Or.inl rfl⟩,
   ⟨fun i ↦ if i = 0 then 1 else 0, mem_polyhedralProduct_zeroSingleton_simplexOneBoundary⟩,
   fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)⟩

/-- The punctured-plane complement polyhedral product of $(\mathbb{R}, \{0\})$ over
`simplexOneBoundary` on `Fin 2` is `Nontrivial`. -/
instance instNontrivialComplementPolyhedralProductZeroSingletonSimplexOneBoundary :
    Nontrivial (complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary) :=
  ⟨⟨fun _ ↦ 1, mem_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary⟩,
   ⟨fun _ ↦ 2, by
      rw [complementPolyhedralProduct_zeroSingleton_simplexOneBoundary_eq, Set.mem_ofPred_eq]
      exact ⟨two_ne_zero, two_ne_zero⟩⟩,
   fun h ↦ by
     have h0 : (1 : ℝ) = 2 := congrFun (congrArg Subtype.val h) 0
     norm_num at h0⟩

/-- Concrete homotopy equivalence over `Fin 2` between the $\mathbb{R}$-thickened polyhedral product
$(\mathbb{R} \times \mathbb{R}, \{0\} \times \mathbb{R})^{\partial \Delta^1}$ and
$(\mathbb{R}, \{0\})^{\partial \Delta^1}$, using `ContractibleSpace ℝ`. -/
noncomputable def polyhedralProductRealProdHomotopyEquiv :
    polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) simplexOneBoundary ≃ₕ
      polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
  polyhedralProductProdContractibleHomotopyEquiv (fun _ : Fin 2 ↦ ({0} : Set ℝ))
    simplexOneBoundary

lemma polyhedralProductRealProdHomotopyEquiv_def :
    polyhedralProductRealProdHomotopyEquiv =
      polyhedralProductProdContractibleHomotopyEquiv (W := fun _ : Fin 2 ↦ ℝ)
        (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary := rfl

@[simp, grind =]
lemma coe_polyhedralProductRealProdHomotopyEquiv_apply
    (x : polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
      simplexOneBoundary) :
    (polyhedralProductRealProdHomotopyEquiv x : Fin 2 → ℝ) = fun i ↦ (x.1 i).1 := rfl

/-- Concrete homotopy equivalence over `Fin 2` between the $\mathbb{R}$-thickened complement
polyhedral product of $(\mathbb{R} \times \mathbb{R}, \{0\} \times \mathbb{R})$ and that of
$(\mathbb{R}, \{0\})$ over `simplexOneBoundary`, using `ContractibleSpace ℝ`. -/
noncomputable def complementPolyhedralProductRealProdHomotopyEquiv :
    complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
        simplexOneBoundary ≃ₕ
      complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
  complementPolyhedralProductProdContractibleHomotopyEquiv (fun _ : Fin 2 ↦ ({0} : Set ℝ))
    simplexOneBoundary

lemma complementPolyhedralProductRealProdHomotopyEquiv_def :
    complementPolyhedralProductRealProdHomotopyEquiv =
      complementPolyhedralProductProdContractibleHomotopyEquiv (W := fun _ : Fin 2 ↦ ℝ)
        (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary := rfl

@[simp, grind =]
lemma coe_complementPolyhedralProductRealProdHomotopyEquiv_apply
    (x : complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
      simplexOneBoundary) :
    (complementPolyhedralProductRealProdHomotopyEquiv x : Fin 2 → ℝ) = fun i ↦ (x.1 i).1 := rfl

private lemma support_prod_univ_zero {x : Fin 2 → ℝ} :
    polyhedralSupport (fun _ : Fin 2 ↦ ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
      (fun i ↦ (x i, (0 : ℝ))) = polyhedralSupport (fun _ : Fin 2 ↦ ({0} : Set ℝ)) x := by
  ext i; simp

/-- Non-vacuity witness on `Fin 2` with $X_i = W_i = \mathbb{R}$: the thickened polyhedral product
homotopy equivalence takes distinct values at distinct points. -/
theorem exists_ne_map_polyhedralProductRealProdHomotopyEquiv :
    ∃ x y : polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
        simplexOneBoundary,
      polyhedralProductRealProdHomotopyEquiv x ≠ polyhedralProductRealProdHomotopyEquiv y := by
  let x₀ : polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
    ⟨fun _ ↦ 0, by
      rw [polyhedralProduct_zeroSingleton_simplexOneBoundary_eq, Set.mem_ofPred_eq]
      exact Or.inl rfl⟩
  let x₁ : polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
    ⟨fun i ↦ if i = 0 then 1 else 0, mem_polyhedralProduct_zeroSingleton_simplexOneBoundary⟩
  refine ⟨⟨fun i ↦ (x₀.1 i, 0), ?_⟩, ⟨fun i ↦ (x₁.1 i, 0), ?_⟩,
    fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)⟩
  · rw [mem_polyhedralProduct_iff, support_prod_univ_zero]
    exact mem_polyhedralProduct_iff.mp x₀.2
  · rw [mem_polyhedralProduct_iff, support_prod_univ_zero]
    exact mem_polyhedralProduct_iff.mp x₁.2

/-- Non-vacuity witness on `Fin 2` with $X_i = W_i = \mathbb{R}$: the thickened complement
polyhedral product homotopy equivalence takes distinct values at distinct points. -/
theorem exists_ne_map_complementPolyhedralProductRealProdHomotopyEquiv :
    ∃ x y : complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
        simplexOneBoundary,
      complementPolyhedralProductRealProdHomotopyEquiv x ≠
        complementPolyhedralProductRealProdHomotopyEquiv y := by
  let y₁ : complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
    ⟨fun _ ↦ 1, mem_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary⟩
  let y₂ : complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
    ⟨fun _ ↦ 2, by
      rw [complementPolyhedralProduct_zeroSingleton_simplexOneBoundary_eq, Set.mem_ofPred_eq]
      exact ⟨two_ne_zero, two_ne_zero⟩⟩
  refine ⟨⟨fun i ↦ (y₁.1 i, 0), ?_⟩, ⟨fun i ↦ (y₂.1 i, 0), ?_⟩, fun h ↦ ?_⟩
  · rw [mem_complementPolyhedralProduct_iff, support_prod_univ_zero]
    exact mem_complementPolyhedralProduct_iff.mp y₁.2
  · rw [mem_complementPolyhedralProduct_iff, support_prod_univ_zero]
    exact mem_complementPolyhedralProduct_iff.mp y₂.2
  · have h0 : (1 : ℝ) = 2 := congrFun (congrArg Subtype.val h) 0
    norm_num at h0

end ConcreteWitnesses

end TopologicalSpace
