module

public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import TauCeti.AlgebraicTopology.Cellular.Permutation

import TauCeti.Algebra.Homology.ShortComplex.Splitting

/-!
# Subcomplex Cellular Chains, Incidence Rigidity, and Relative Quotient Splitting

For a relative CW complex `(C, D)` in a Hausdorff space `X` and a subcomplex
`E : Topology.RelCWComplex.Subcomplex C`, the relative cells of `(C, D)` partition into the cells
`E.I n` of `(E, D)` and the complementary cells `(E.I n)ᶜ` of `(C, E)`
(`Topology.RelCWComplex.Subcomplex.relCWComplex`). This module establishes the cellular chain and
homology consequences of this partition for a single subcomplex (cellular excision and the
cellular Mayer–Vietoris sequence for pairs of subcomplexes are developed in
`PaperLib.AlgebraicTopology.Cellular.MayerVietoris`):

1. **Subcomplex inclusions and quotient cellular maps**: the subspace inclusions
   `TauCeti.subcomplexHomOfLE` (`F ↪ E` for `F ≤ E`) and `TauCeti.subcomplexInclusion` (`E ↪ C`),
   their functoriality, cellularity (`TauCeti.isCellular_subcomplexHomOfLE`,
   `TauCeti.isCellular_subcomplexInclusion`), cellularity of the identity as a quotient map
   `q_E : (C, D) → (C, E)` (`TauCeti.isCellular_subcomplexQuotient`), and induced chain maps
   (`TauCeti.subcomplexChainMap`, `TauCeti.subcomplexHomOfLEChainMap`,
   `TauCeti.subcomplexQuotientChainMap`).
2. **Basis action and incidence rigidity**: over any unital ring `R`, subcomplex inclusions
   preserve cellular basis vectors (`TauCeti.subcomplexChainGroupMap_cellularChainBasis`,
   `TauCeti.subcomplexHomOfLEChainGroupMap_cellularChainBasis`), cellular incidence coefficients
   restrict unchanged (`TauCeti.cellularIncidence_subcomplex`) and vanish across subcomplex
   boundaries (`TauCeti.cellularIncidence_eq_zero_of_mem_of_notMem`), and the quotient chain map
   annihilates cells of `E` (`TauCeti.subcomplexQuotientChainGroupMap_cellularChainBasis_of_mem`)
   while preserving complementary cells
   (`TauCeti.subcomplexQuotientChainGroupMap_cellularChainBasis_of_notMem`), yielding
   `TauCeti.cellularIncidence_relCWComplex`.
3. **Degreewise split short exactness and separation witness**:
   `TauCeti.subcomplexChainShortComplex` splits in every degree via explicit `R`-linear basis
   retraction and section maps
   (`TauCeti.subcomplexChainRetraction`, `TauCeti.subcomplexChainSection`,
   `TauCeti.subcomplexChainSplitting`, `TauCeti.subcomplexChainLinearEquivProd`), is short exact
   (`TauCeti.shortExact_subcomplexChainShortComplex`), induces the long exact cellular homology
   sequence (`TauCeti.subcomplexCellularHomologyδ` and its three exactness theorems), and admits a
   domain-authentic separation witness on `ℤ`
   (`TauCeti.exists_nontrivial_subcomplex_mono_not_epi_int`).

## Main declarations

- `TauCeti.subcomplexInclusion`, `TauCeti.subcomplexHomOfLE`,
  `TauCeti.isCellular_subcomplexInclusion`, `TauCeti.isCellular_subcomplexHomOfLE`,
  `TauCeti.isCellular_subcomplexQuotient`
- `TauCeti.subcomplexChainMap`, `TauCeti.subcomplexHomOfLEChainMap`,
  `TauCeti.subcomplexQuotientChainMap`
- `TauCeti.cellularIncidence_subcomplex`, `TauCeti.cellularIncidence_eq_zero_of_mem_of_notMem`,
  `TauCeti.subcomplexQuotientChainGroupMap_cellularChainBasis_of_mem`,
  `TauCeti.subcomplexQuotientChainGroupMap_cellularChainBasis_of_notMem`,
  `TauCeti.cellularIncidence_relCWComplex`
- `TauCeti.subcomplexChainShortComplex`, `TauCeti.subcomplexChainRetraction`,
  `TauCeti.subcomplexChainSection`, `TauCeti.subcomplexChainSplitting`,
  `TauCeti.subcomplexChainLinearEquivProd`, `TauCeti.shortExact_subcomplexChainShortComplex`,
  `TauCeti.subcomplexCellularHomologyδ`
- `TauCeti.exists_nontrivial_subcomplex_mono_not_epi_int`
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

private def basisExtend {ι : Type*} (R : Type w) [Ring R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (b : Module.Basis ι R M) (f : ι → N) : M →ₗ[R] N :=
  (Finsupp.linearCombination R f).comp b.repr.toLinearMap

private lemma basisExtend_apply {ι : Type*} (R : Type w) [Ring R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (b : Module.Basis ι R M) (f : ι → N) (i : ι) :
    basisExtend R b f (b i) = f i := by
  change (Finsupp.linearCombination R f) (b.repr (b i)) = f i
  rw [Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]

/-! ### 1. Subcomplex Inclusions, Quotient Cellular Maps, and Induced Chain Maps -/

section SubcomplexTopMaps

variable {X : Type w} [TopologicalSpace X] {D : Set X} {C : Set X} [RelCWComplex C D]

/-- The subspace inclusion morphism `E ↪ C` in `TopCat` for a subcomplex `E : Subcomplex C`. -/
def subcomplexInclusion (E : Subcomplex C) : TopCat.of E ⟶ TopCat.of C :=
  TopCat.ofHom (ContinuousMap.inclusion E.subset_complex)

/-- Defining formula for `TauCeti.subcomplexInclusion`. -/
lemma subcomplexInclusion_def (E : Subcomplex C) : subcomplexInclusion E =
    TopCat.ofHom (ContinuousMap.inclusion E.subset_complex) := by rw [subcomplexInclusion]

/-- Pointwise evaluation of `TauCeti.subcomplexInclusion` in the ambient space `X`. -/
@[simp, grind =]
lemma coe_subcomplexInclusion_apply (E : Subcomplex C) (x : E) :
    (subcomplexInclusion E x).1 = x.1 := by rw [subcomplexInclusion]; rfl

/-- For nested subcomplexes `F ≤ E` of `(C, D)`, the subspace inclusion `F ↪ E` in `TopCat`. -/
def subcomplexHomOfLE {F E : Subcomplex C} (h : F ≤ E) : TopCat.of F ⟶ TopCat.of E :=
  TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h))

/-- Defining formula for `TauCeti.subcomplexHomOfLE`. -/
lemma subcomplexHomOfLE_def {F E : Subcomplex C} (h : F ≤ E) : subcomplexHomOfLE h =
    TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 h)) := by
  rw [subcomplexHomOfLE]

/-- Pointwise evaluation of `TauCeti.subcomplexHomOfLE` in the ambient space `X`. -/
@[simp, grind =]
lemma coe_subcomplexHomOfLE_apply {F E : Subcomplex C} (h : F ≤ E) (x : F) :
    (subcomplexHomOfLE h x).1 = x.1 := by rw [subcomplexHomOfLE]; rfl

/-- The inclusion `E ↪ E` along `le_refl E` is the identity morphism in `TopCat`. -/
@[simp, grind =]
lemma subcomplexHomOfLE_refl (E : Subcomplex C) :
    subcomplexHomOfLE (le_refl E) = 𝟙 (TopCat.of E) := by
  apply ConcreteCategory.hom_ext; intro x; exact Subtype.ext (coe_subcomplexHomOfLE_apply _ x)

/-- Subcomplex inclusions compose along `F ≤ E ≤ G`. -/
@[reassoc]
lemma subcomplexHomOfLE_trans {F E G : Subcomplex C} (h₁ : F ≤ E) (h₂ : E ≤ G) :
    subcomplexHomOfLE h₁ ≫ subcomplexHomOfLE h₂ = subcomplexHomOfLE (h₁.trans h₂) := by
  apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
  rw [TopCat.comp_app, coe_subcomplexHomOfLE_apply, coe_subcomplexHomOfLE_apply,
    coe_subcomplexHomOfLE_apply]

/-- Including `F ↪ E` and then `E ↪ C` recovers the inclusion `F ↪ C`. -/
@[reassoc (attr := simp)]
lemma subcomplexHomOfLE_comp_inclusion {F E : Subcomplex C} (h : F ≤ E) :
    subcomplexHomOfLE h ≫ subcomplexInclusion E = subcomplexInclusion F := by
  apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
  rw [TopCat.comp_app, coe_subcomplexInclusion_apply, coe_subcomplexHomOfLE_apply,
    coe_subcomplexInclusion_apply]

/-- On the top subcomplex `⊤ : Subcomplex C`, `subcomplexInclusion ⊤` is `eqToHom`. -/
@[simp, grind =]
lemma subcomplexInclusion_top [T2Space X] :
    subcomplexInclusion (⊤ : Subcomplex C) =
      eqToHom (congrArg (fun S : Set X ↦ TopCat.of S) (Subcomplex.coe_top (C := C))) := by
  have htop : ((⊤ : Subcomplex C) : Set X) = C := Subcomplex.coe_top
  cases htop; apply ConcreteCategory.hom_ext; intro x
  exact Subtype.ext (coe_subcomplexInclusion_apply (⊤ : Subcomplex C) x)

end SubcomplexTopMaps

section CellularityAndChainMaps

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

private abbrev chainBasisX {D' : Set X} (C' : Set X) [RelCWComplex C' D'] (R : Type w) [Ring R]
    (n : ℕ) : Module.Basis (cell C' n) R
      ((cellularChainComplex C' (ModuleCat.of R R)).X n : ModuleCat.{w} R) :=
  (cellularChainBasis C' R n).map
    (eqToIso (cellularChainComplex_X C' (ModuleCat.of R R) n)).symm.toLinearEquiv

private lemma chainMap_f_chainBasisX {D₁ D₂ : Set X} (C₁ C₂ : Set X) [RelCWComplex C₁ D₁]
    [RelCWComplex C₂ D₂] {f : TopCat.of C₁ ⟶ TopCat.of C₂} (hf : IsCellular C₁ C₂ f)
    (R : Type w) [Ring R] (n : ℕ) (i : cell C₁ n) :
    ((cellularChainComplexMap C₁ C₂ hf (ModuleCat.of R R)).f n).hom (chainBasisX C₁ R n i) =
      (eqToHom (cellularChainComplex_X C₂ (ModuleCat.of R R) n).symm).hom
        ((cellularChainGroupMap C₁ C₂ hf (ModuleCat.of R R) n).hom
          (cellularChainBasis C₁ R n i)) := by
  rw [cellularChainComplexMap_f, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply]
  change (eqToHom (cellularChainComplex_X C₂ (ModuleCat.of R R) n).symm).hom
    ((cellularChainGroupMap C₁ C₂ hf (ModuleCat.of R R) n).hom
      (((eqToHom (cellularChainComplex_X C₁ (ModuleCat.of R R) n).symm) ≫
        (eqToHom (cellularChainComplex_X C₁ (ModuleCat.of R R) n))).hom
        (cellularChainBasis C₁ R n i))) = _
  rw [eqToHom_trans, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]

/-- The subspace inclusion `E ↪ C` of any subcomplex is cellular relative to `D`. -/
theorem isCellular_subcomplexInclusion (E : Subcomplex C) :
    IsCellular (E : Set X) C (subcomplexInclusion E) :=
  isCellular_of_map_eq (E : Set X) C (fun x hx ↦ (coe_subcomplexInclusion_apply E x).symm ▸ hx)
    fun _ i ↦ ⟨i.1, fun _ _ hx ↦ by simpa using coe_subcomplexInclusion_apply E ⟨_, hx⟩⟩

/-- For nested subcomplexes `F ≤ E`, the subspace inclusion `F ↪ E` is cellular relative to `D`. -/
theorem isCellular_subcomplexHomOfLE {F E : Subcomplex C} (h : F ≤ E) :
    IsCellular (F : Set X) (E : Set X) (subcomplexHomOfLE h) :=
  isCellular_of_map_eq (F : Set X) (E : Set X)
    (fun x hx ↦ (coe_subcomplexHomOfLE_apply h x).symm ▸ hx) fun n i ↦
    ⟨⟨i.1, Subcomplex.le_iff_I_subset.1 h n i.2⟩,
      fun _ _ hx ↦ by simpa using coe_subcomplexHomOfLE_apply h ⟨_, hx⟩⟩

/-- Equipping `C` with its complementary relative CW structure `E.relCWComplex` over `E`, the
identity map `𝟙 (TopCat.of C)` is cellular from `(C, D)` to `(C, E)`. -/
theorem isCellular_subcomplexQuotient (E : Subcomplex C) :
    @IsCellular X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex (𝟙 (TopCat.of C)) := by
  rintro n ⟨x, _⟩ (hx : x ∈ skeletonLT C (n : ℕ∞))
  rw [RelCWComplex.mem_skeletonLT_iff] at hx
  change x ∈ (@skeletonLT X _ _ C (E : Set X) E.relCWComplex (n : ℕ∞) : Set X)
  rw [SetLike.mem_coe, @RelCWComplex.mem_skeletonLT_iff X _ C (E : Set X) _ E.relCWComplex]
  rcases hx with hxD | ⟨m, hmn, i, hxopen⟩
  · exact Or.inl (E.base_subset hxD)
  · by_cases hi : i ∈ E.I m
    · exact Or.inl (E.openCell_subset_of_mem hi hxopen)
    · exact Or.inr ⟨m, hmn, (E.relCWComplexCellEquiv m).symm ⟨i, hi⟩, by
        simpa [E.openCell_relCWComplex] using hxopen⟩

section AbelianCoefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- Degree-`n` cellular chain-group morphism induced by `E ↪ C`. -/
def subcomplexChainGroupMap (E : Subcomplex C) (R : A) (n : ℕ) :
    cellularChainGroup (E : Set X) R n ⟶ cellularChainGroup C R n :=
  cellularChainGroupMap (E : Set X) C (isCellular_subcomplexInclusion C E) R n

/-- Definitional unfolding of `TauCeti.subcomplexChainGroupMap`. -/
lemma subcomplexChainGroupMap_def (E : Subcomplex C) (R : A) (n : ℕ) :
    subcomplexChainGroupMap C E R n = cellularChainGroupMap (E : Set X) C
      (isCellular_subcomplexInclusion C E) R n := by rw [subcomplexChainGroupMap]

/-- Cellular chain map `C_*^{\mathrm{cell}}(E, D; R) ⟶ C_*^{\mathrm{cell}}(C, D; R)`. -/
def subcomplexChainMap (E : Subcomplex C) (R : A) :
    cellularChainComplex (E : Set X) R ⟶ cellularChainComplex C R :=
  cellularChainComplexMap (E : Set X) C (isCellular_subcomplexInclusion C E) R

/-- Definitional unfolding of `TauCeti.subcomplexChainMap`. -/
lemma subcomplexChainMap_def (E : Subcomplex C) (R : A) : subcomplexChainMap C E R =
    cellularChainComplexMap (E : Set X) C (isCellular_subcomplexInclusion C E) R := by
  rw [subcomplexChainMap]

/-- Degree-`n` component of `TauCeti.subcomplexChainMap`. -/
@[simp, grind =]
lemma subcomplexChainMap_f (E : Subcomplex C) (R : A) (n : ℕ) :
    (subcomplexChainMap C E R).f n =
      eqToHom (cellularChainComplex_X (E : Set X) R n) ≫ subcomplexChainGroupMap C E R n ≫
        eqToHom (cellularChainComplex_X C R n).symm := by
  rw [subcomplexChainMap_def, subcomplexChainGroupMap_def, cellularChainComplexMap_f]

/-- Degree-`n` cellular chain-group morphism induced by `F ↪ E` for `F ≤ E`. -/
def subcomplexHomOfLEChainGroupMap {F E : Subcomplex C} (h : F ≤ E) (R : A) (n : ℕ) :
    cellularChainGroup (F : Set X) R n ⟶ cellularChainGroup (E : Set X) R n :=
  cellularChainGroupMap (F : Set X) (E : Set X) (isCellular_subcomplexHomOfLE C h) R n

/-- Definitional unfolding of `TauCeti.subcomplexHomOfLEChainGroupMap`. -/
lemma subcomplexHomOfLEChainGroupMap_def {F E : Subcomplex C} (h : F ≤ E) (R : A) (n : ℕ) :
    subcomplexHomOfLEChainGroupMap C h R n = cellularChainGroupMap (F : Set X) (E : Set X)
      (isCellular_subcomplexHomOfLE C h) R n := by rw [subcomplexHomOfLEChainGroupMap]

/-- Cellular chain map `C_*^{\mathrm{cell}}(F, D; R) ⟶ C_*^{\mathrm{cell}}(E, D; R)`. -/
def subcomplexHomOfLEChainMap {F E : Subcomplex C} (h : F ≤ E) (R : A) :
    cellularChainComplex (F : Set X) R ⟶ cellularChainComplex (E : Set X) R :=
  cellularChainComplexMap (F : Set X) (E : Set X) (isCellular_subcomplexHomOfLE C h) R

/-- Definitional unfolding of `TauCeti.subcomplexHomOfLEChainMap`. -/
lemma subcomplexHomOfLEChainMap_def {F E : Subcomplex C} (h : F ≤ E) (R : A) :
    subcomplexHomOfLEChainMap C h R = cellularChainComplexMap (F : Set X) (E : Set X)
      (isCellular_subcomplexHomOfLE C h) R := by rw [subcomplexHomOfLEChainMap]

/-- Degree-`n` component of `TauCeti.subcomplexHomOfLEChainMap`. -/
@[simp, grind =]
lemma subcomplexHomOfLEChainMap_f {F E : Subcomplex C} (h : F ≤ E) (R : A) (n : ℕ) :
    (subcomplexHomOfLEChainMap C h R).f n =
      eqToHom (cellularChainComplex_X (F : Set X) R n) ≫ subcomplexHomOfLEChainGroupMap C h R n ≫
        eqToHom (cellularChainComplex_X (E : Set X) R n).symm := by
  rw [subcomplexHomOfLEChainMap_def, subcomplexHomOfLEChainGroupMap_def, cellularChainComplexMap_f]

/-- On `le_refl E`, `subcomplexHomOfLEChainGroupMap` is the identity morphism. -/
@[simp, grind =]
lemma subcomplexHomOfLEChainGroupMap_refl (E : Subcomplex C) (R : A) (n : ℕ) :
    subcomplexHomOfLEChainGroupMap C (le_refl E) R n = 𝟙 _ := by
  have hfg : subcomplexHomOfLEChainGroupMap C (le_refl E) R n =
      cellularChainGroupMap (E : Set X) (E : Set X) (isCellular_id (E : Set X)) R n := by
    rw [subcomplexHomOfLEChainGroupMap_def]; congr 1
  exact hfg.trans (cellularChainGroupMap_id (E : Set X) R n)

/-- On `le_refl E`, `subcomplexHomOfLEChainMap` is the identity chain map. -/
@[simp, grind =]
lemma subcomplexHomOfLEChainMap_refl (E : Subcomplex C) (R : A) :
    subcomplexHomOfLEChainMap C (le_refl E) R = 𝟙 _ :=
  HomologicalComplex.Hom.ext (funext fun _ ↦ by simp)

/-- Subcomplex chain-group inclusions compose functorially along `F ≤ E ≤ G`. -/
@[reassoc]
lemma subcomplexHomOfLEChainGroupMap_trans {F E G : Subcomplex C} (h₁ : F ≤ E) (h₂ : E ≤ G)
    (R : A) (n : ℕ) :
    subcomplexHomOfLEChainGroupMap C h₁ R n ≫ subcomplexHomOfLEChainGroupMap C h₂ R n =
      subcomplexHomOfLEChainGroupMap C (h₁.trans h₂) R n := by
  rw [subcomplexHomOfLEChainGroupMap_def, subcomplexHomOfLEChainGroupMap_def,
    subcomplexHomOfLEChainGroupMap_def, ← cellularChainGroupMap_comp]; congr 1

/-- Subcomplex chain-map inclusions compose functorially along `F ≤ E ≤ G`. -/
@[reassoc]
lemma subcomplexHomOfLEChainMap_trans {F E G : Subcomplex C} (h₁ : F ≤ E) (h₂ : E ≤ G) (R : A) :
    subcomplexHomOfLEChainMap C h₁ R ≫ subcomplexHomOfLEChainMap C h₂ R =
      subcomplexHomOfLEChainMap C (h₁.trans h₂) R := by
  rw [subcomplexHomOfLEChainMap_def, subcomplexHomOfLEChainMap_def,
    subcomplexHomOfLEChainMap_def, ← cellularChainComplexMap_comp]; congr 1

/-- Composing `subcomplexHomOfLEChainGroupMap` for `F ≤ E` with the inclusion of `E` into `C`
recovers the inclusion of `F` into `C`. -/
@[reassoc (attr := simp)]
lemma subcomplexHomOfLEChainGroupMap_comp_inclusion {F E : Subcomplex C} (h : F ≤ E) (R : A)
    (n : ℕ) :
    subcomplexHomOfLEChainGroupMap C h R n ≫ subcomplexChainGroupMap C E R n =
      subcomplexChainGroupMap C F R n := by
  rw [subcomplexHomOfLEChainGroupMap_def, subcomplexChainGroupMap_def,
    subcomplexChainGroupMap_def, ← cellularChainGroupMap_comp]; congr 1

/-- Composing `subcomplexHomOfLEChainMap` for `F ≤ E` with the inclusion of `E` into `C` recovers
the inclusion of `F` into `C`. -/
@[reassoc (attr := simp)]
lemma subcomplexHomOfLEChainMap_comp_inclusion {F E : Subcomplex C} (h : F ≤ E) (R : A) :
    subcomplexHomOfLEChainMap C h R ≫ subcomplexChainMap C E R = subcomplexChainMap C F R := by
  rw [subcomplexHomOfLEChainMap_def, subcomplexChainMap_def, subcomplexChainMap_def,
    ← cellularChainComplexMap_comp]; congr 1

/-- Degree-`n` cellular chain-group morphism induced by `q_E : (C, D) → (C, E)`. -/
def subcomplexQuotientChainGroupMap (E : Subcomplex C) (R : A) (n : ℕ) :
    cellularChainGroup C R n ⟶ @cellularChainGroup X _ _ (E : Set X) C E.relCWComplex A _ _ _ R n :=
  @cellularChainGroupMap X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex _
    (isCellular_subcomplexQuotient C E) A _ _ _ R n

/-- Definitional unfolding of `TauCeti.subcomplexQuotientChainGroupMap`. -/
lemma subcomplexQuotientChainGroupMap_def (E : Subcomplex C) (R : A) (n : ℕ) :
    subcomplexQuotientChainGroupMap C E R n = @cellularChainGroupMap X X _ _ _ _ D (E : Set X) C _ C
      E.relCWComplex _ (isCellular_subcomplexQuotient C E) A _ _ _ R n := by
  rw [subcomplexQuotientChainGroupMap]

/-- Cellular chain map `C_*^{\mathrm{cell}}(C, D; R) ⟶ C_*^{\mathrm{cell}}(C, E; R)`. -/
def subcomplexQuotientChainMap (E : Subcomplex C) (R : A) :
    cellularChainComplex C R ⟶ @cellularChainComplex X _ _ (E : Set X) C E.relCWComplex A _ _ _ R :=
  @cellularChainComplexMap X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex _
    (isCellular_subcomplexQuotient C E) A _ _ _ R

/-- Definitional unfolding of `TauCeti.subcomplexQuotientChainMap`. -/
lemma subcomplexQuotientChainMap_def (E : Subcomplex C) (R : A) :
    subcomplexQuotientChainMap C E R = @cellularChainComplexMap X X _ _ _ _ D (E : Set X) C _ C
      E.relCWComplex _ (isCellular_subcomplexQuotient C E) A _ _ _ R := by
  rw [subcomplexQuotientChainMap]

/-- Degree-`n` component of `TauCeti.subcomplexQuotientChainMap`. -/
@[simp, grind =]
lemma subcomplexQuotientChainMap_f (E : Subcomplex C) (R : A) (n : ℕ) :
    (subcomplexQuotientChainMap C E R).f n =
      eqToHom (cellularChainComplex_X C R n) ≫ subcomplexQuotientChainGroupMap C E R n ≫
        eqToHom (@cellularChainComplex_X X _ _ (E : Set X) C E.relCWComplex A _ _ _ R n).symm := by
  rw [subcomplexQuotientChainMap_def, subcomplexQuotientChainGroupMap_def,
    @cellularChainComplexMap_f X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex]

end AbelianCoefficients

/-! ### 2. Basis Action and Incidence Rigidity for Subcomplexes -/

section IncidenceRigidity

variable (E : Subcomplex C) (R : Type w) [Ring R]

/-- The inclusion chain-group map sends each cellular basis vector `e_i^E` of `(E, D)` to `e_i^C`
in `(C, D)`. -/
theorem subcomplexChainGroupMap_cellularChainBasis (n : ℕ) (i : cell (E : Set X) n) :
    subcomplexChainGroupMap C E (ModuleCat.of R R) n (cellularChainBasis (E : Set X) R n i) =
      cellularChainBasis C R n i.1 := by
  rw [subcomplexChainGroupMap_def]
  exact cellularChainGroupMap_cellularChainBasis (E : Set X) C
    (isCellular_subcomplexInclusion C E) R
    fun _ _ hx ↦ by simpa using coe_subcomplexInclusion_apply E ⟨_, hx⟩

/-- For nested subcomplexes `F ≤ E`, the chain-group map sends `e_i^F` to `e_i^E`. -/
theorem subcomplexHomOfLEChainGroupMap_cellularChainBasis {F E : Subcomplex C} (h : F ≤ E)
    (n : ℕ) (i : cell (F : Set X) n) :
    subcomplexHomOfLEChainGroupMap C h (ModuleCat.of R R) n
        (cellularChainBasis (F : Set X) R n i) =
      cellularChainBasis (E : Set X) R n ⟨i.1, Subcomplex.le_iff_I_subset.1 h n i.2⟩ := by
  rw [subcomplexHomOfLEChainGroupMap_def]
  exact cellularChainGroupMap_cellularChainBasis (F : Set X) (E : Set X)
    (isCellular_subcomplexHomOfLE C h) R
    fun _ _ hx ↦ by simpa using coe_subcomplexHomOfLE_apply h ⟨_, hx⟩

private lemma repr_subcomplexChainGroupMap {n : ℕ}
    (v : (cellularChainGroup (E : Set X) (ModuleCat.of R R) n : ModuleCat.{w} R)) :
    (∀ i : cell (E : Set X) n, (cellularChainBasis C R n).repr
        (subcomplexChainGroupMap C E (ModuleCat.of R R) n v) i.1 =
      (cellularChainBasis (E : Set X) R n).repr v i) ∧
    (∀ {k : cell C n}, k ∉ E.I n → (cellularChainBasis C R n).repr
        (subcomplexChainGroupMap C E (ModuleCat.of R R) n v) k = 0) := by
  classical
  refine ⟨fun i ↦ ?_, fun {k} hk ↦ ?_⟩
  · let f := (Finsupp.lapply i.1).comp ((cellularChainBasis C R n).repr.toLinearMap.comp
      (subcomplexChainGroupMap C E (ModuleCat.of R R) n).hom)
    let g := (Finsupp.lapply i).comp (cellularChainBasis (E : Set X) R n).repr.toLinearMap
    have hfg : f = g := (cellularChainBasis (E : Set X) R n).ext fun m ↦ by
      change (cellularChainBasis C R n).repr (subcomplexChainGroupMap C E (ModuleCat.of R R) n
          (cellularChainBasis (E : Set X) R n m)) i.1 =
        (cellularChainBasis (E : Set X) R n).repr (cellularChainBasis (E : Set X) R n m) i
      simp only [subcomplexChainGroupMap_cellularChainBasis, Module.Basis.repr_self,
        Finsupp.single_apply]
      exact ite_congr (propext Subtype.val_inj) (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact DFunLike.congr_fun hfg v
  · let f := (Finsupp.lapply k).comp ((cellularChainBasis C R n).repr.toLinearMap.comp
      (subcomplexChainGroupMap C E (ModuleCat.of R R) n).hom)
    have hf : f = 0 := (cellularChainBasis (E : Set X) R n).ext fun m ↦ by
      change (cellularChainBasis C R n).repr (subcomplexChainGroupMap C E (ModuleCat.of R R) n
          (cellularChainBasis (E : Set X) R n m)) k = 0
      rw [subcomplexChainGroupMap_cellularChainBasis, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne fun h ↦ hk (h ▸ m.2)
    exact DFunLike.congr_fun hf v

private lemma differential_subcomplex_basis {n : ℕ} (j : cell (E : Set X) (n + 1)) :
    (cellularDifferential C (ModuleCat.of R R) n).hom (cellularChainBasis C R (n + 1) j.1) =
      subcomplexChainGroupMap C E (ModuleCat.of R R) n
        (cellularDifferential (E : Set X) (ModuleCat.of R R) n
          (cellularChainBasis (E : Set X) R (n + 1) j)) := by
  have hcomm := congrArg (fun f ↦ f.hom (cellularChainBasis (E : Set X) R (n + 1) j))
    (cellularChainGroupMap_comp_cellularDifferential (E : Set X) C
      (isCellular_subcomplexInclusion C E) (ModuleCat.of R R) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← subcomplexChainGroupMap_def] at hcomm
  rwa [subcomplexChainGroupMap_cellularChainBasis] at hcomm

/-- **Incidence restriction to a subcomplex**: `[j : i]_E = [j : i]_C`. -/
@[simp, grind =]
theorem cellularIncidence_subcomplex (n : ℕ) (i : cell (E : Set X) n)
    (j : cell (E : Set X) (n + 1)) :
    cellularIncidence (E : Set X) R n i j = cellularIncidence C R n i.1 j.1 := by
  have hrepr := congrArg (fun v ↦ (cellularChainBasis C R n).repr v i.1)
    (differential_subcomplex_basis C E R j)
  rw [(repr_subcomplexChainGroupMap C E R _).1 i, ← cellularIncidence_def C R n i.1 j.1,
    ← cellularIncidence_def (E : Set X) R n i j] at hrepr
  exact hrepr.symm

/-- **Incidence vanishing across a subcomplex boundary**: if `j ∈ E.I (n + 1)` and `i ∉ E.I n`,
then `[j : i]_C = 0`. -/
theorem cellularIncidence_eq_zero_of_mem_of_notMem {n : ℕ} {i : cell C n} {j : cell C (n + 1)}
    (hj : j ∈ E.I (n + 1)) (hi : i ∉ E.I n) :
    cellularIncidence C R n i j = 0 := by
  have hrepr := congrArg (fun v ↦ (cellularChainBasis C R n).repr v i)
    (differential_subcomplex_basis C E R ⟨j, hj⟩)
  rwa [(repr_subcomplexChainGroupMap C E R _).2 hi, ← cellularIncidence_def C R n i j] at hrepr

/-- On `i ∉ E.I n`, the quotient chain-group map sends `e_i^C` to the relative basis vector in
`C_n^{\mathrm{cell}}(C, E; R)`. -/
theorem subcomplexQuotientChainGroupMap_cellularChainBasis_of_notMem {n : ℕ} {i : cell C n}
    (hi : i ∉ E.I n) :
    subcomplexQuotientChainGroupMap C E (ModuleCat.of R R) n (cellularChainBasis C R n i) =
      @cellularChainBasis X _ _ (E : Set X) C E.relCWComplex R _ n
        ((E.relCWComplexCellEquiv n).symm ⟨i, hi⟩) := by
  rw [subcomplexQuotientChainGroupMap_def]
  refine @cellularChainGroupMap_cellularChainBasis X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex
    (𝟙 (TopCat.of C)) (isCellular_subcomplexQuotient C E) R _ n i
    ((E.relCWComplexCellEquiv n).symm ⟨i, hi⟩) fun _ _ _ ↦ ?_
  rw [E.map_relCWComplex, Equiv.apply_symm_apply]; rfl

/-- On `i ∈ E.I n`, the quotient chain-group map sends `e_i^C` to `0`. -/
theorem subcomplexQuotientChainGroupMap_cellularChainBasis_of_mem {n : ℕ} {i : cell C n}
    (hi : i ∈ E.I n) :
    subcomplexQuotientChainGroupMap C E (ModuleCat.of R R) n (cellularChainBasis C R n i) = 0 := by
  rw [subcomplexQuotientChainGroupMap_def, cellularChainBasis_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply,
    ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap_assoc,
    @cellularChainGroupMap_def X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex,
    ← TopPair.singularHomologyMap_comp]
  let φ : diskBoundaryPair.{w} n ⟶ @skeletonPair X _ _ (E : Set X) C E.relCWComplex n :=
    characteristicCellPairMap C i ≫ @skeletonPairMap X X _ _ _ _ D (E : Set X) C _ C
      E.relCWComplex _ (isCellular_subcomplexQuotient C E) n
  let hC := cellDiskHom (C := C) i
  have hmem (p : (diskBoundaryPair.{w} n).fst) : ((hC.hom p : skeletonObj C (n + 1)).1 : X) ∈
      (@skeletonLT X _ _ C (E : Set X) E.relCWComplex (n : ℕ∞) : Set X) := by
    rw [coe_cellDiskHom_apply i p]
    exact (@Subcomplex.base_subset X _ C (E : Set X) E.relCWComplex
      (@skeletonLT X _ _ C (E : Set X) E.relCWComplex (n : ℕ∞)))
      (E.closedCell_subset_of_mem hi ⟨_, (diskHomeomorphClosedBall n p).2, rfl⟩)
  let g : (diskBoundaryPair.{w} n).fst ⟶ (@skeletonPair X _ _ (E : Set X) C E.relCWComplex n).snd :=
    TopCat.ofHom ⟨fun p ↦ ⟨(hC.hom p : skeletonObj C (n + 1)).1, hmem p⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp hC.hom.continuous) hmem⟩
  have hfac : g ≫ (@skeletonPair X _ _ (E : Set X) C E.relCWComplex n).map = TopPair.Hom.fst φ := by
    apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
    change (hC.hom p : skeletonObj C (n + 1)).1 = (ConcreteCategory.hom (TopPair.Hom.fst φ) p).1
    dsimp only [φ]
    erw [TopPair.Hom.fst_comp, characteristicCellPairMap_fst,
      @skeletonPairMap_fst X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex,
      ConcreteCategory.comp_apply]
    exact (congrArg Subtype.val (@skeletonMap_apply X X _ _ _ _ D (E : Set X) C _ C E.relCWComplex _
      (isCellular_subcomplexQuotient C E) (n + 1) (hC.hom p))).symm
  have hzero := TopPair.singularHomologyMap_eq_zero_of_fac φ (ModuleCat.of R R) g hfac n
  dsimp only [φ] at hzero; rw [hzero, comp_zero]; rfl

private lemma repr_subcomplexQuotientChainGroupMap_apply (n : ℕ)
    (v : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat.{w} R))
    (i : @cell X _ C (E : Set X) E.relCWComplex n) :
    (@cellularChainBasis X _ _ (E : Set X) C E.relCWComplex R _ n).repr
        (subcomplexQuotientChainGroupMap C E (ModuleCat.of R R) n v) i =
      (cellularChainBasis C R n).repr v (E.relCWComplexCellEquiv n i).1 := by
  classical
  let bCE := @cellularChainBasis X _ _ (E : Set X) C E.relCWComplex R _ n
  let f := (Finsupp.lapply i).comp
    (bCE.repr.toLinearMap.comp (subcomplexQuotientChainGroupMap C E (ModuleCat.of R R) n).hom)
  let g := (Finsupp.lapply (E.relCWComplexCellEquiv n i).1).comp
    (cellularChainBasis C R n).repr.toLinearMap
  have hfg : f = g := (cellularChainBasis C R n).ext fun k ↦ by
    change bCE.repr (subcomplexQuotientChainGroupMap C E (ModuleCat.of R R) n
        (cellularChainBasis C R n k)) i =
      (cellularChainBasis C R n).repr (cellularChainBasis C R n k) (E.relCWComplexCellEquiv n i).1
    rw [Module.Basis.repr_self]
    by_cases hk : k ∈ E.I n
    · rw [subcomplexQuotientChainGroupMap_cellularChainBasis_of_mem C E R hk, map_zero,
        Finsupp.zero_apply, eq_comm]
      exact Finsupp.single_eq_of_ne fun h ↦ (E.relCWComplexCellEquiv n i).2 (h ▸ hk)
    · rw [subcomplexQuotientChainGroupMap_cellularChainBasis_of_notMem C E R hk,
        Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      congr 1; refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hval := congrArg (fun a ↦ (E.relCWComplexCellEquiv n a).1) h; simpa using hval
      · exact (E.relCWComplexCellEquiv n).injective
          ((Equiv.apply_symm_apply _ _).trans (Subtype.ext h))
  exact DFunLike.congr_fun hfg v

/-- **Incidence rigidity for `(C, E)`**: complementary cells have the same incidence in `(C, E)`
and `(C, D)`. -/
@[simp, grind =]
theorem cellularIncidence_relCWComplex (n : ℕ) (i : @cell X _ C (E : Set X) E.relCWComplex n)
    (j : @cell X _ C (E : Set X) E.relCWComplex (n + 1)) :
    @cellularIncidence X _ _ (E : Set X) C E.relCWComplex R _ n i j =
      cellularIncidence C R n (E.relCWComplexCellEquiv n i).1
        (E.relCWComplexCellEquiv (n + 1) j).1 := by
  set jC := E.relCWComplexCellEquiv (n + 1) j
  have hj_symm : (E.relCWComplexCellEquiv (n + 1)).symm jC = j := Equiv.symm_apply_apply _ _
  have hcomm := congrArg (fun f ↦ f.hom (cellularChainBasis C R (n + 1) jC.1))
    (@cellularChainGroupMap_comp_cellularDifferential X X _ _ _ _ D (E : Set X) C _ C
      E.relCWComplex _ (isCellular_subcomplexQuotient C E) _ _ _ _ (ModuleCat.of R R) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← subcomplexQuotientChainGroupMap_def]
    at hcomm
  rw [subcomplexQuotientChainGroupMap_cellularChainBasis_of_notMem C E R jC.2, hj_symm] at hcomm
  have hrepr := congrArg
    (fun v ↦ (@cellularChainBasis X _ _ (E : Set X) C E.relCWComplex R _ n).repr v i) hcomm
  rwa [← @cellularIncidence_def X _ _ (E : Set X) C E.relCWComplex R _ n i j,
    repr_subcomplexQuotientChainGroupMap_apply,
    ← cellularIncidence_def C R n (E.relCWComplexCellEquiv n i).1 jC.1] at hrepr

end IncidenceRigidity

/-! ### 3. Degreewise Split Short Exact Subcomplex Cellular Chain Sequence -/

section SubcomplexShortExact

variable (E : Subcomplex C) (R : Type w) [Ring R]

/-- In every degree `n`, the inclusion chain-group map followed by the quotient chain-group map
vanishes. -/
@[reassoc (attr := simp)]
theorem subcomplexChainGroupMap_comp_quotientChainGroupMap (n : ℕ) :
    subcomplexChainGroupMap C E (ModuleCat.of R R) n ≫
      subcomplexQuotientChainGroupMap C E (ModuleCat.of R R) n = 0 := by
  apply ModuleCat.hom_ext
  refine (cellularChainBasis (E : Set X) R n).ext fun i ↦ ?_
  change subcomplexQuotientChainGroupMap C E (ModuleCat.of R R) n
      (subcomplexChainGroupMap C E (ModuleCat.of R R) n (cellularChainBasis (E : Set X) R n i)) = 0
  rw [subcomplexChainGroupMap_cellularChainBasis,
    subcomplexQuotientChainGroupMap_cellularChainBasis_of_mem C E R i.2]

/-- The inclusion chain map followed by the quotient chain map vanishes. -/
@[reassoc (attr := simp)]
theorem subcomplexChainMap_comp_quotientChainMap :
    subcomplexChainMap C E (ModuleCat.of R R) ≫
      subcomplexQuotientChainMap C E (ModuleCat.of R R) = 0 := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, subcomplexChainMap_f,
    subcomplexQuotientChainMap_f]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    reassoc_of% subcomplexChainGroupMap_comp_quotientChainGroupMap C E R n, zero_comp, comp_zero]

/-- The short complex of cellular chain complexes
`C_*^{\mathrm{cell}}(E, D; R) ⟶ C_*^{\mathrm{cell}}(C, D; R) ⟶ C_*^{\mathrm{cell}}(C, E; R)`. -/
@[expose, simps]
def subcomplexChainShortComplex : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ) :=
  ShortComplex.mk (subcomplexChainMap C E (ModuleCat.of R R))
    (subcomplexQuotientChainMap C E (ModuleCat.of R R))
    (subcomplexChainMap_comp_quotientChainMap C E R)

/-- Definitional unfolding of `TauCeti.subcomplexChainShortComplex`. -/
lemma subcomplexChainShortComplex_def : subcomplexChainShortComplex C E R = ShortComplex.mk
    (subcomplexChainMap C E (ModuleCat.of R R)) (subcomplexQuotientChainMap C E (ModuleCat.of R R))
    (subcomplexChainMap_comp_quotientChainMap C E R) := rfl

private abbrev relChainBasisX (n : ℕ) :
    Module.Basis (@cell X _ C (E : Set X) E.relCWComplex n) R
      ((@cellularChainComplex X _ _ (E : Set X) C E.relCWComplex (ModuleCat.{w} R) _ _ _
        (ModuleCat.of R R)).X n : ModuleCat.{w} R) :=
  @chainBasisX X _ _ (E : Set X) C E.relCWComplex R _ n

/-- Explicit `R`-linear basis retraction
`r_{E, n} : C_n^{\mathrm{cell}}(C, D; R) →ₗ[R] C_n^{\mathrm{cell}}(E, D; R)`. -/
def subcomplexChainRetraction (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).X n : ModuleCat.{w} R) →ₗ[R]
      ((cellularChainComplex (E : Set X) (ModuleCat.of R R)).X n : ModuleCat.{w} R) :=
  let _ := Classical.propDecidable
  basisExtend R (chainBasisX C R n) fun i ↦
    if hi : i ∈ E.I n then chainBasisX (E : Set X) R n ⟨i, hi⟩ else 0

/-- Explicit `R`-linear basis section
`s_{E, n} : C_n^{\mathrm{cell}}(C, E; R) →ₗ[R] C_n^{\mathrm{cell}}(C, D; R)`. -/
def subcomplexChainSection (n : ℕ) :
    ((@cellularChainComplex X _ _ (E : Set X) C E.relCWComplex (ModuleCat.{w} R) _ _ _
        (ModuleCat.of R R)).X n : ModuleCat.{w} R) →ₗ[R]
      ((cellularChainComplex C (ModuleCat.of R R)).X n : ModuleCat.{w} R) :=
  basisExtend R (relChainBasisX C E R n) fun i ↦
    chainBasisX C R n (E.relCWComplexCellEquiv n i).1

/-- On a basis cell `i ∈ E.I n`, `subcomplexChainRetraction` returns the corresponding basis vector
of `(E, D)`. -/
lemma subcomplexChainRetraction_basis_of_mem {n : ℕ} {i : cell C n} (hi : i ∈ E.I n) :
    subcomplexChainRetraction C E R n
        ((eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm).hom
          (cellularChainBasis C R n i)) =
      (eqToHom (cellularChainComplex_X (E : Set X) (ModuleCat.of R R) n).symm).hom
        (cellularChainBasis (E : Set X) R n ⟨i, hi⟩) := by
  change subcomplexChainRetraction C E R n (chainBasisX C R n i) =
    chainBasisX (E : Set X) R n ⟨i, hi⟩
  rw [subcomplexChainRetraction, basisExtend_apply]; split_ifs; rfl

/-- On a basis cell `i ∉ E.I n`, `subcomplexChainRetraction` vanishes. -/
lemma subcomplexChainRetraction_basis_of_notMem {n : ℕ} {i : cell C n} (hi : i ∉ E.I n) :
    subcomplexChainRetraction C E R n
        ((eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm).hom
          (cellularChainBasis C R n i)) = 0 := by
  change subcomplexChainRetraction C E R n (chainBasisX C R n i) = 0
  rw [subcomplexChainRetraction, basisExtend_apply]; split_ifs; rfl

/-- On a relative basis cell `i` of `(C, E)`, `subcomplexChainSection` returns the corresponding
basis vector of `(C, D)`. -/
lemma subcomplexChainSection_basis (n : ℕ) (i : @cell X _ C (E : Set X) E.relCWComplex n) :
    subcomplexChainSection C E R n
        ((eqToHom (@cellularChainComplex_X X _ _ (E : Set X) C E.relCWComplex
            (ModuleCat.{w} R) _ _ _ (ModuleCat.of R R) n).symm).hom
          (@cellularChainBasis X _ _ (E : Set X) C E.relCWComplex R _ n i)) =
      (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm).hom
        (cellularChainBasis C R n (E.relCWComplexCellEquiv n i).1) := by
  rw [subcomplexChainSection]; exact basisExtend_apply R (relChainBasisX C E R n) _ i

private lemma subcomplexQuotientChainMap_f_basis_of_mem {n : ℕ} {i : cell C n} (hi : i ∈ E.I n) :
    ((subcomplexQuotientChainMap C E (ModuleCat.of R R)).f n).hom (chainBasisX C R n i) = 0 := by
  rw [subcomplexQuotientChainMap_def, @chainMap_f_chainBasisX X _ _ D (E : Set X) C C _
    E.relCWComplex _ (isCellular_subcomplexQuotient C E) R _ n i,
    ← subcomplexQuotientChainGroupMap_def,
    subcomplexQuotientChainGroupMap_cellularChainBasis_of_mem C E R hi, map_zero]

private lemma subcomplexQuotientChainMap_f_basis_of_notMem {n : ℕ} {i : cell C n}
    (hi : i ∉ E.I n) :
    ((subcomplexQuotientChainMap C E (ModuleCat.of R R)).f n).hom (chainBasisX C R n i) =
      relChainBasisX C E R n ((E.relCWComplexCellEquiv n).symm ⟨i, hi⟩) := by
  rw [subcomplexQuotientChainMap_def, @chainMap_f_chainBasisX X _ _ D (E : Set X) C C _
    E.relCWComplex _ (isCellular_subcomplexQuotient C E) R _ n i,
    ← subcomplexQuotientChainGroupMap_def,
    subcomplexQuotientChainGroupMap_cellularChainBasis_of_notMem C E R hi]; rfl

/-- Canonical biproduct splitting of the subcomplex cellular chain sequence in degree `n`. -/
def subcomplexChainSplitting (n : ℕ) :
    ((subcomplexChainShortComplex C E R).map
      (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting where
  r := ModuleCat.ofHom (subcomplexChainRetraction C E R n)
  s := ModuleCat.ofHom (subcomplexChainSection C E R n)
  f_r := by
    change (subcomplexChainMap C E (ModuleCat.of R R)).f n ≫
      ModuleCat.ofHom (subcomplexChainRetraction C E R n) = 𝟙 _
    refine ModuleCat.hom_ext <| (chainBasisX (E : Set X) R n).ext fun i ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.id_apply, subcomplexChainMap_def, chainMap_f_chainBasisX,
      ← subcomplexChainGroupMap_def, subcomplexChainGroupMap_cellularChainBasis,
      subcomplexChainRetraction_basis_of_mem C E R i.2]
    exact congrArg (chainBasisX (E : Set X) R n) (Subtype.ext rfl)
  s_g := by
    change ModuleCat.ofHom (subcomplexChainSection C E R n) ≫
      (subcomplexQuotientChainMap C E (ModuleCat.of R R)).f n = 𝟙 _
    refine ModuleCat.hom_ext <| (relChainBasisX C E R n).ext fun i ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.id_apply]
    have hs : subcomplexChainSection C E R n (relChainBasisX C E R n i) =
        chainBasisX C R n (E.relCWComplexCellEquiv n i).1 := subcomplexChainSection_basis C E R n i
    rw [hs, subcomplexQuotientChainMap_f_basis_of_notMem C E R (E.relCWComplexCellEquiv n i).2]
    exact congrArg (relChainBasisX C E R n) (Equiv.symm_apply_apply _ _)
  id := by
    change ModuleCat.ofHom (subcomplexChainRetraction C E R n) ≫
        (subcomplexChainMap C E (ModuleCat.of R R)).f n +
      (subcomplexQuotientChainMap C E (ModuleCat.of R R)).f n ≫
        ModuleCat.ofHom (subcomplexChainSection C E R n) = 𝟙 _
    refine ModuleCat.hom_ext <| (chainBasisX C R n).ext fun i ↦ ?_
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hi : i ∈ E.I n
    · have hr : subcomplexChainRetraction C E R n (chainBasisX C R n i) =
          chainBasisX (E : Set X) R n ⟨i, hi⟩ := subcomplexChainRetraction_basis_of_mem C E R hi
      rw [hr, subcomplexChainMap_def, chainMap_f_chainBasisX, ← subcomplexChainGroupMap_def,
        subcomplexChainGroupMap_cellularChainBasis,
        subcomplexQuotientChainMap_f_basis_of_mem C E R hi, map_zero, add_zero]; rfl
    · have hr : subcomplexChainRetraction C E R n (chainBasisX C R n i) = 0 :=
        subcomplexChainRetraction_basis_of_notMem C E R hi
      rw [hr, map_zero, zero_add, subcomplexQuotientChainMap_f_basis_of_notMem C E R hi]
      exact (subcomplexChainSection_basis C E R n _).trans (by rw [Equiv.apply_symm_apply]; rfl)

/-- The retraction component of `TauCeti.subcomplexChainSplitting` is
`TauCeti.subcomplexChainRetraction`. -/
@[simp, grind =]
lemma subcomplexChainSplitting_r (n : ℕ) : (subcomplexChainSplitting C E R n).r =
    ModuleCat.ofHom (subcomplexChainRetraction C E R n) := by rw [subcomplexChainSplitting]; rfl

/-- The section component of `TauCeti.subcomplexChainSplitting` is
`TauCeti.subcomplexChainSection`. -/
@[simp, grind =]
lemma subcomplexChainSplitting_s (n : ℕ) : (subcomplexChainSplitting C E R n).s =
    ModuleCat.ofHom (subcomplexChainSection C E R n) := by rw [subcomplexChainSplitting]; rfl

/-- Canonical `R`-linear direct-sum decomposition of `C_n^{\mathrm{cell}}(C, D; R)` into
`C_n^{\mathrm{cell}}(E, D; R) × C_n^{\mathrm{cell}}(C, E; R)`. -/
def subcomplexChainLinearEquivProd (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).X n : ModuleCat.{w} R) ≃ₗ[R]
      (((cellularChainComplex (E : Set X) (ModuleCat.of R R)).X n : ModuleCat.{w} R) ×
        ((@cellularChainComplex X _ _ (E : Set X) C E.relCWComplex (ModuleCat.{w} R) _ _ _
          (ModuleCat.of R R)).X n : ModuleCat.{w} R)) :=
  ((subcomplexChainSplitting C E R n).isoBinaryBiproduct ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- The first coordinate of `TauCeti.subcomplexChainLinearEquivProd` is
`TauCeti.subcomplexChainRetraction`. -/
@[simp]
lemma subcomplexChainLinearEquivProd_fst (n : ℕ)
    (x : ((cellularChainComplex C (ModuleCat.of R R)).X n : ModuleCat.{w} R)) :
    (subcomplexChainLinearEquivProd C E R n x).1 = subcomplexChainRetraction C E R n x := by
  rw [subcomplexChainLinearEquivProd]
  change (((subcomplexChainSplitting C E R n).isoBinaryBiproduct.hom ≫ biprod.fst).hom x) = _
  rw [ShortComplex.Splitting.isoBinaryBiproduct_hom, biprod.lift_fst, subcomplexChainSplitting_r]
  rfl

/-- The second coordinate of `TauCeti.subcomplexChainLinearEquivProd` is the degree-`n` component
of `TauCeti.subcomplexQuotientChainMap`. -/
@[simp]
lemma subcomplexChainLinearEquivProd_snd (n : ℕ)
    (x : ((cellularChainComplex C (ModuleCat.of R R)).X n : ModuleCat.{w} R)) :
    (subcomplexChainLinearEquivProd C E R n x).2 =
      ((subcomplexQuotientChainMap C E (ModuleCat.of R R)).f n).hom x := by
  rw [subcomplexChainLinearEquivProd]
  change (((subcomplexChainSplitting C E R n).isoBinaryBiproduct.hom ≫ biprod.snd).hom x) = _
  rw [ShortComplex.Splitting.isoBinaryBiproduct_hom_snd]; rfl

/-- **Short exactness of the subcomplex cellular chain sequence**: `subcomplexChainShortComplex`
is short exact in `ChainComplex (ModuleCat R) ℕ`. -/
theorem shortExact_subcomplexChainShortComplex : (subcomplexChainShortComplex C E R).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (subcomplexChainSplitting C E R n).shortExact

/-- Connecting homomorphism
`∂_n : H_n^{\mathrm{cell}}(C, E; R) ⟶ H_m^{\mathrm{cell}}(E, D; R)` (`m + 1 = n`). -/
def subcomplexCellularHomologyδ (n m : ℕ) (h : m + 1 = n) :
    (@cellularChainComplex X _ _ (E : Set X) C E.relCWComplex (ModuleCat.{w} R) _ _ _
        (ModuleCat.of R R)).homology n ⟶
      (cellularChainComplex (E : Set X) (ModuleCat.of R R)).homology m :=
  (shortExact_subcomplexChainShortComplex C E R).δ n m h

/-- Definitional unfolding of `TauCeti.subcomplexCellularHomologyδ`. -/
lemma subcomplexCellularHomologyδ_def (n m : ℕ) (h : m + 1 = n) :
    subcomplexCellularHomologyδ C E R n m h =
      (shortExact_subcomplexChainShortComplex C E R).δ n m h := by rw [subcomplexCellularHomologyδ]

/-- Composing `subcomplexCellularHomologyδ` with the homology map of the subcomplex inclusion
vanishes. -/
@[reassoc (attr := simp)]
lemma subcomplexCellularHomologyδ_comp (n m : ℕ) (h : m + 1 = n) :
    subcomplexCellularHomologyδ C E R n m h ≫
      HomologicalComplex.homologyMap (subcomplexChainMap C E (ModuleCat.of R R)) m = 0 := by
  rw [subcomplexCellularHomologyδ_def]
  exact (shortExact_subcomplexChainShortComplex C E R).δ_comp n m h

/-- Composing the homology map of the quotient chain map with `subcomplexCellularHomologyδ`
vanishes. -/
@[reassoc (attr := simp)]
lemma comp_subcomplexCellularHomologyδ (n m : ℕ) (h : m + 1 = n) :
    HomologicalComplex.homologyMap (subcomplexQuotientChainMap C E (ModuleCat.of R R)) n ≫
      subcomplexCellularHomologyδ C E R n m h = 0 := by
  rw [subcomplexCellularHomologyδ_def]
  exact (shortExact_subcomplexChainShortComplex C E R).comp_δ n m h

/-- Exactness at `H_m^{\mathrm{cell}}(E, D; R)` in the cellular homology sequence of `(C, E, D)`. -/
theorem subcomplexCellularHomology_exact₁ (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk _ _ (subcomplexCellularHomologyδ_comp C E R n m h)).Exact :=
  (ShortComplex.exact_iff_of_iso <| ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans
      ((subcomplexCellularHomologyδ_def C E R n m h).trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans (Category.comp_id _).symm)).1
    ((shortExact_subcomplexChainShortComplex C E R).homology_exact₁ n m h)

/-- Exactness at `H_n^{\mathrm{cell}}(C, D; R)` in the cellular homology sequence of `(C, E, D)`. -/
theorem subcomplexCellularHomology_exact₂ (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (subcomplexChainMap C E (ModuleCat.of R R)) n)
      (HomologicalComplex.homologyMap (subcomplexQuotientChainMap C E (ModuleCat.of R R)) n)
      (by rw [← HomologicalComplex.homologyMap_comp, subcomplexChainMap_comp_quotientChainMap,
            HomologicalComplex.homologyMap_zero])).Exact :=
  (shortExact_subcomplexChainShortComplex C E R).homology_exact₂ n

/-- Exactness at `H_n^{\mathrm{cell}}(C, E; R)` in the cellular homology sequence of `(C, E, D)`. -/
theorem subcomplexCellularHomology_exact₃ (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk _ _ (comp_subcomplexCellularHomologyδ C E R n m h)).Exact :=
  (ShortComplex.exact_iff_of_iso <| ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans
      ((subcomplexCellularHomologyδ_def C E R n m h).trans (Category.comp_id _).symm))).1
    ((shortExact_subcomplexChainShortComplex C E R).homology_exact₃ n m h)

end SubcomplexShortExact

end CellularityAndChainMaps

/-! ### 4. Domain-Authentic Separation Witness -/

section Witness

private def intSubcomplex (S : Set ℤ) : CWComplex.Subcomplex (univ : Set ℤ) :=
  CWComplex.Subcomplex.ofIsCellularClosed (I := fun
    | 0 => {c : cell (univ : Set ℤ) 0 | map (C := (univ : Set ℤ)) 0 c ![] ∈ S}
    | _ + 1 => ∅) (by
      rw [CWComplex.isCellularClosed_iff]; rintro (_ | _) _ hi
      · simp [cellFrontier_zero_eq_empty]
      · exact hi.elim)

private lemma exists_zero_cell_int (x : ℤ) :
    ∃ c : cell (univ : Set ℤ) 0, map (C := (univ : Set ℤ)) 0 c ![] = x := by
  have hx : x ∈ (univ : Set ℤ) := mem_univ x
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set ℤ))] at hx
  obtain ⟨n, c, hxc⟩ := mem_iUnion₂.1 hx
  cases n with
  | zero => exact ⟨c, (by simpa [openCell_zero_eq_singleton] using hxc : x = _).symm⟩
  | succ _ => exact c.elim

private lemma coe_intSubcomplex (S : Set ℤ) : (intSubcomplex S : Set ℤ) = S := by
  ext x; rw [intSubcomplex, CWComplex.Subcomplex.coe_ofIsCellularClosed, mem_iUnion₂]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨(_ | _), j, hxj⟩
    · exact (by simpa [openCell_zero_eq_singleton] using hxj : x = _) ▸ j.2
    · exact j.2.elim
  · obtain ⟨c, hc⟩ := exists_zero_cell_int x
    refine ⟨0, ⟨c, ?_⟩, by rw [openCell_zero_eq_singleton, mem_singleton_iff, hc]⟩
    dsimp only [intSubcomplex, Subcomplex.ofIsCellularClosed_I]
    change map (C := (univ : Set ℤ)) 0 c ![] ∈ S; rwa [hc]

/-- **Domain-authentic separation witness on `ℤ`**: on `univ : Set ℤ`, there exists a nontrivial
subcomplex `E` (`{0, 1}`) such that the degree-`0` chain inclusion is `Mono`, `¬ Epi`, and
`C_0^{\mathrm{cell}}(ℤ, E; ℤ)` is `Nontrivial`. -/
theorem exists_nontrivial_subcomplex_mono_not_epi_int :
    ∃ E : CWComplex.Subcomplex (univ : Set ℤ),
      Nontrivial (E : Set ℤ) ∧
      Mono ((subcomplexChainMap (univ : Set ℤ) E (ModuleCat.of ℤ ℤ)).f 0) ∧
      ¬ Epi ((subcomplexChainMap (univ : Set ℤ) E (ModuleCat.of ℤ ℤ)).f 0) ∧
      Nontrivial ((@cellularChainComplex ℤ _ _ (E : Set ℤ) (univ : Set ℤ) E.relCWComplex
        (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ)).X 0 : ModuleCat.{0} ℤ) := by
  let E : CWComplex.Subcomplex (univ : Set ℤ) := intSubcomplex ({0, 1} : Set ℤ)
  have hcoe : (E : Set ℤ) = ({0, 1} : Set ℤ) := coe_intSubcomplex ({0, 1} : Set ℤ)
  have hntE : Nontrivial (E : Set ℤ) :=
    ⟨⟨0, hcoe ▸ mem_insert 0 {1}⟩, ⟨1, hcoe ▸ mem_insert_of_mem 0 (mem_singleton 1)⟩, fun h ↦ by
      have hval := congrArg Subtype.val h; norm_num at hval⟩
  obtain ⟨c2_raw, hc2_raw⟩ := exists_zero_cell_int 2
  have h2notE : c2_raw ∉ E.I 0 := fun hmem ↦ by
    have h2S : (2 : ℤ) ∈ ({0, 1} : Set ℤ) := hc2_raw ▸ hmem
    simp only [mem_insert_iff, mem_singleton_iff] at h2S; omega
  let bCE := @chainBasisX ℤ _ _ (E : Set ℤ) (univ : Set ℤ) E.relCWComplex ℤ _ 0
  let Mrel := (@cellularChainComplex ℤ _ _ (E : Set ℤ) (univ : Set ℤ) E.relCWComplex
    (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ)).X 0
  have hntRel : Nontrivial (Mrel : Type) :=
    ⟨bCE ((E.relCWComplexCellEquiv 0).symm ⟨c2_raw, h2notE⟩), 0, bCE.ne_zero _⟩
  have hmono : Mono ((subcomplexChainMap (univ : Set ℤ) E (ModuleCat.of ℤ ℤ)).f 0) :=
    (subcomplexChainSplitting (univ : Set ℤ) E ℤ 0).mono_f
  refine ⟨E, hntE, hmono, fun hepi ↦ ?_, hntRel⟩
  have hiso : IsIso ((subcomplexChainMap (univ : Set ℤ) E (ModuleCat.of ℤ ℤ)).f 0) :=
    isIso_of_mono_of_epi _
  have hzero : IsZero Mrel :=
    (subcomplexChainSplitting (univ : Set ℤ) E ℤ 0).shortExact.isIso_f_iff.1 hiso
  have : Subsingleton (Mrel : Type) := ⟨fun x y ↦ by
    have hid : 𝟙 Mrel = 0 := hzero.eq_of_src _ _
    exact (congrArg (fun f ↦ f.hom x) hid).trans (congrArg (fun f ↦ f.hom y) hid).symm⟩
  exact false_of_nontrivial_of_subsingleton (Mrel : Type)

end Witness

end TauCeti
