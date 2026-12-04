module

public import PaperLib.AlgebraicTopology.SingularHomology.MappingCone
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.Singular.Excision

import PaperLib.AlgebraicTopology.SingularHomology.WedgeSum
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Puppe Mapping-Cone Exact Sequence and Homology Equivalence Criterion

Collapsing the source face $A_f = \mathrm{range}(\mathrm{incl}_f)$ of the mapping cylinder
$\mathrm{M}_f$ to the cone apex $v_f \in \mathrm{C}_f$ induces relative singular homology
isomorphisms $H_n(\mathrm{M}_f, A_f; R) \xrightarrow{\sim} H_n(\mathrm{C}_f, \{v_f\}; R)
\xleftarrow{\sim} \widetilde{H}_n(\mathrm{C}_f; R)$ in every degree $n \in \mathbb{N}$.
Transporting the long exact sequence of the mapping cylinder pair $(\mathrm{M}_f, A_f)$ along the
source homeomorphism $X \simeq_{\mathrm{t}} A_f$ and the deformation retraction
$\mathrm{M}_f \simeq_{\mathrm{h}} Y$ produces the Puppe long exact homology sequence of a
continuous map $f \colon X \to Y$ and characterizes homology isomorphisms by the $R$-acyclicity
of $\mathrm{C}_f$.

## Main declarations

- `TauCeti.MappingCone.contractibleSpace_upperConeSet`: contractibility of the half-open upper
  cone neighborhood $U_f \subseteq \mathrm{C}_f$.
- `TauCeti.MappingCylinder.inclHomeomorph_symm_incl`, `TauCeti.MappingCylinder.collarSet`,
  `TauCeti.MappingCylinder.isOpen_collarSet`, `TauCeti.MappingCylinder.mapsTo_range_incl_collarSet`,
  `TauCeti.MappingCylinder.collarRetract`, `TauCeti.MappingCylinder.collarHomotopy`,
  `TauCeti.MappingCylinder.lowerClosedSet`, `TauCeti.MappingCylinder.isClosed_lowerClosedSet`,
  `TauCeti.MappingCylinder.lowerClosedSet_subset_collarSet`,
  `TauCeti.MappingCylinder.isIso_interPairMap_complLowerClosed`, `TauCeti.MappingCylinder.map`,
  `TauCeti.MappingCylinder.mapsTo_map_range_incl`, `TauCeti.mappingCylinderSourcePairMap_comp`:
  shared topological collar thickening, excision pair isomorphism, and commutative-square
  functoriality for mapping cylinders.
- `TauCeti.mappingConeApexPair`, `TauCeti.mappingCylinderSourcePair`,
  `TauCeti.mappingConeFromCylinderPairMap`: the pairs $(\mathrm{C}_f, \{v_f\})$ and
  $(\mathrm{M}_f, A_f)$ and the cylinder collapse map of pairs between them.
- `TauCeti.isIso_reducedSingularHomologyι_comp_mappingConeApexPair_π`,
  `TauCeti.mappingConeReducedToRelIso`, `TauCeti.mappingConeReducedToRelIso_hom_naturality`:
  natural isomorphism $\widetilde{H}_n(\mathrm{C}_f; R) \cong H_n(\mathrm{C}_f, \{v_f\}; R)$.
- `TauCeti.isIso_singularHomologyMap_mappingConeFromCylinderPairMap`,
  `TauCeti.mappingConeFromCylinderHomologyIso`: excision and collar-thickening isomorphism
  $H_n(\mathrm{M}_f, A_f; R) \cong H_n(\mathrm{C}_f, \{v_f\}; R)$ in all degrees $n \in \mathbb{N}$.
- `TauCeti.mappingConeHomologyι`, `TauCeti.mappingConeHomologyι_naturality`,
  `TauCeti.mappingConeδ`, `TauCeti.mappingConeδ_naturality`: the base morphism
  $\overline{j}_{f, n} \colon H_n(Y; R) \to \widetilde{H}_n(\mathrm{C}_f; R)$ and connecting
  morphism $\delta_n^f \colon \widetilde{H}_{n+1}(\mathrm{C}_f; R) \to H_n(X; R)$, natural in
  commutative squares.
- `TauCeti.mappingCone_exact_target`, `TauCeti.mappingCone_exact_cone`,
  `TauCeti.mappingCone_exact_source`, `TauCeti.epi_mappingConeHomologyι_zero`: exactness of the
  Puppe mapping-cone long exact sequence in every degree.
- `TauCeti.isIso_singularHomologyMap_iff_isZero_reducedSingularHomology_mappingCone`: acyclicity
  criterion $(\forall n,\; \mathrm{IsIso}\; H_n(f; R)) \iff
  (\forall n,\; \widetilde{H}_n(\mathrm{C}_f; R) = 0)$.
- `TauCeti.isZero_reducedSingularHomology_mappingCone_homotopyEquiv`,
  `TauCeti.isZero_reducedSingularHomology_mappingCone_sphere_id`,
  `TauCeti.nontrivial_singularHomology_one_sphere_int`,
  `TauCeti.nontrivial_reducedSingularHomology_one_mappingCone_sphere_const`,
  `TauCeti.nontrivial_reducedSingularHomology_two_mappingCone_sphere_const`: positive and negative
  $\mathbb{Z}$-acyclicity witnesses on $S^1$.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Limits AlgebraicTopology Set Topology unitInterval

universe u v w u' v'

section MappingCylinderTopology

namespace MappingCone

/-- The half-open upper cone neighborhood $U_f \subseteq \mathrm{C}_f$ is contractible. -/
instance contractibleSpace_upperConeSet
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    ContractibleSpace (upperConeSet f) := by
  obtain ⟨r, -, ⟨H⟩⟩ := exists_strong_deformation_retraction_upperConeSet f
  let v₀ : upperConeSet f :=
    ⟨apex f, apex_mem_upperConeSet f⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨v₀, ⟨?_⟩⟩
  have hconst : (ContinuousMap.subtypeVal ({v₀} : Set (upperConeSet f))).comp r =
      ContinuousMap.const _ v₀ :=
    ContinuousMap.ext fun u ↦ mem_singleton_iff.1 (r u).2
  exact hconst ▸ H.toHomotopy

end MappingCone

namespace MappingCylinder

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Applying `(MappingCylinder.inclHomeomorph f).symm` to `⟨incl f x, ⟨x, rfl⟩⟩` recovers `x`. -/
@[grind =]
lemma inclHomeomorph_symm_incl {f : C(X, Y)} (x : X) :
    (inclHomeomorph f).symm ⟨incl f x, ⟨x, rfl⟩⟩ = x :=
  (inclHomeomorph f).symm_apply_eq.2 (Subtype.ext (inclHomeomorph_apply_coe x).symm)

private def collarShift (τ t : I) : I :=
  projIcc 0 1 zero_le_one (((t : ℝ) - (τ : ℝ) / 2) / (1 - (τ : ℝ) / 2))

private lemma continuous_collarShift : Continuous (fun p : I × I ↦ collarShift p.1 p.2) := by
  have hden : ∀ p : I × I, 1 - (p.1 : ℝ) / 2 ≠ 0 := fun p ↦ by linarith [p.1.2.2]
  exact continuous_projIcc.comp <|
    ((continuous_subtype_val.comp continuous_snd).sub
      ((continuous_subtype_val.comp continuous_fst).div_const 2)).div
      (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)) hden

private lemma collarShift_zero_left (t : I) : collarShift 0 t = t := by
  ext
  simp [collarShift]

private lemma collarShift_zero_right (τ : I) : collarShift τ 0 = 0 := by
  have hpos : 0 < 1 - (τ : ℝ) / 2 := by linarith [τ.2.2]
  have hle : (((0 : I) : ℝ) - (τ : ℝ) / 2) / (1 - (τ : ℝ) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by rw [Icc.coe_zero]; linarith [τ.2.1]) hpos.le
  exact projIcc_of_le_left zero_le_one hle

private lemma collarShift_one_right (τ : I) : collarShift τ 1 = 1 := by
  have hpos : 0 < 1 - (τ : ℝ) / 2 := by linarith [τ.2.2]
  have hge : 1 ≤ (((1 : I) : ℝ) - (τ : ℝ) / 2) / (1 - (τ : ℝ) / 2) := by
    rw [Icc.coe_one, div_self hpos.ne']
  exact projIcc_of_right_le zero_le_one hge

private lemma collarShift_one_of_lt_half {t : I} (ht : (t : ℝ) < 1 / 2) :
    collarShift 1 t = 0 := by
  have hle : ((t : ℝ) - ((1 : I) : ℝ) / 2) / (1 - ((1 : I) : ℝ) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by rw [Icc.coe_one]; linarith) (by rw [Icc.coe_one]; norm_num)
  exact projIcc_of_le_left zero_le_one hle

private lemma collarShift_lt_half {τ t : I} (ht : (t : ℝ) < 1 / 2) :
    (collarShift τ t : ℝ) < 1 / 2 := by
  have hpos : 0 < 1 - (τ : ℝ) / 2 := by linarith [τ.2.2]
  have hlt : ((t : ℝ) - (τ : ℝ) / 2) / (1 - (τ : ℝ) / 2) < 1 / 2 := by
    rw [div_lt_iff₀ hpos]
    linarith [τ.2.1]
  rw [collarShift, coe_projIcc]
  exact max_lt (by norm_num) (min_lt_of_right_lt hlt)

/-- The open half-collar neighborhood $q_f^{-1}(U_f) \subseteq \mathrm{M}_f$ around the source face
$A_f = \mathrm{range}(\mathrm{incl}_f)$. -/
def collarSet (f : C(X, Y)) : Set (MappingCylinder f) :=
  MappingCone.fromMappingCylinder f ⁻¹' MappingCone.upperConeSet f

/-- Definitional expansion of `MappingCylinder.collarSet`. -/
lemma collarSet_def (f : C(X, Y)) :
    collarSet f = MappingCone.fromMappingCylinder f ⁻¹' MappingCone.upperConeSet f := (rfl)

/-- A cylinder point `mkCyl f (t, x)` belongs to `collarSet f` iff `t < 1 / 2`. -/
@[simp]
lemma mkCyl_mem_collarSet_iff (f : C(X, Y)) {t : I} {x : X} :
    mkCyl f (t, x) ∈ collarSet f ↔ (t : ℝ) < 1 / 2 := by
  simp [collarSet]

/-- No codomain base point `mkBase f y` belongs to `collarSet f`. -/
@[simp]
lemma mkBase_notMem_collarSet (f : C(X, Y)) (y : Y) :
    mkBase f y ∉ collarSet f := by
  simp [collarSet]

/-- The half-collar neighborhood `MappingCylinder.collarSet f` is open in $\mathrm{M}_f$. -/
theorem isOpen_collarSet (f : C(X, Y)) : IsOpen (collarSet f) :=
  (MappingCone.isOpen_upperConeSet f).preimage (MappingCone.fromMappingCylinder f).continuous

/-- The identity on $\mathrm{M}_f$ maps the source face $A_f$ into `MappingCylinder.collarSet f`.
-/
lemma mapsTo_range_incl_collarSet (f : C(X, Y)) :
    MapsTo (𝟙 (TopCat.of (MappingCylinder f)))
      (Set.range (incl f)) (collarSet f) := by
  rintro _ ⟨x, rfl⟩
  rw [incl_apply]
  exact (mkCyl_mem_collarSet_iff f).2 (by norm_num)

private def cylCollarAt (f : C(X, Y)) (τ : I) : C(MappingCylinder f, MappingCylinder f) :=
  lift
    ⟨fun p ↦ mkCyl f (collarShift τ p.1, p.2),
      (mkCyl f).continuous.comp
        ((continuous_collarShift.comp (continuous_const.prodMk continuous_fst)).prodMk
          continuous_snd)⟩
    (mkBase f)
    (fun x ↦ by simp [collarShift_one_right])

private lemma cylCollarAt_mkCyl (f : C(X, Y)) (τ : I) (p : I × X) :
    cylCollarAt f τ (mkCyl f p) = mkCyl f (collarShift τ p.1, p.2) :=
  lift_mkCyl _ p

private lemma cylCollarAt_mkBase (f : C(X, Y)) (τ : I) (y : Y) :
    cylCollarAt f τ (mkBase f y) = mkBase f y :=
  lift_mkBase _ y

/-- The continuous self-map of $\mathrm{M}_f$ collapsing the half-collar
`MappingCylinder.collarSet f` onto the source face $A_f$ while fixing the base $Y$. -/
def collarRetract (f : C(X, Y)) : C(MappingCylinder f, MappingCylinder f) :=
  cylCollarAt f 1

/-- `MappingCylinder.collarRetract f` fixes every base point `mkBase f y`. -/
@[simp]
lemma collarRetract_mkBase (f : C(X, Y)) (y : Y) :
    collarRetract f (mkBase f y) = mkBase f y :=
  cylCollarAt_mkBase f 1 y

/-- Homotopy from $\mathrm{id}_{\mathrm{M}_f}$ to `MappingCylinder.collarRetract f` preserving both
the source face $A_f$ and the open half-collar `MappingCylinder.collarSet f`. -/
def collarHomotopy (f : C(X, Y)) :
    (TopCat.Hom.hom (𝟙 (TopCat.of (MappingCylinder f)))).Homotopy
      (TopCat.ofHom (collarRetract f)).hom where
  toFun q := cylCollarAt f q.1 q.2
  continuous_toFun := by
    rw [continuous_prod_iff]
    refine ⟨?_, ?_⟩
    · simp only [cylCollarAt_mkCyl]
      exact (mkCyl f).continuous.comp
        ((continuous_collarShift.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    · simp only [cylCollarAt_mkBase]
      exact (mkBase f).continuous.comp continuous_snd
  map_zero_left m := by
    induction m using ind with
    | cyl p => simp [cylCollarAt_mkCyl, collarShift_zero_left]
    | base y => simp [cylCollarAt_mkBase]
  map_one_left _ := rfl

/-- `MappingCylinder.collarHomotopy f` fixes every base point `mkBase f y` at every time `τ : I`.
-/
@[simp]
lemma collarHomotopy_mkBase (f : C(X, Y)) (τ : I) (y : Y) :
    collarHomotopy f (τ, mkBase f y) = mkBase f y :=
  cylCollarAt_mkBase f τ y

/-- `MappingCylinder.collarHomotopy f` preserves the source face $A_f$ at every time $\tau \in I$.
-/
lemma collarHomotopy_mem_range_incl (f : C(X, Y)) (τ : I) (m : MappingCylinder f)
    (hm : m ∈ Set.range (incl f)) :
    collarHomotopy f (τ, m) ∈ Set.range (incl f) := by
  rcases hm with ⟨x, rfl⟩
  change cylCollarAt f τ (incl f x) ∈ Set.range (incl f)
  rw [incl_apply, cylCollarAt_mkCyl, collarShift_zero_right]
  exact ⟨x, incl_apply x⟩

/-- `MappingCylinder.collarHomotopy f` preserves the open half-collar `MappingCylinder.collarSet f`
at every time $\tau \in I$. -/
lemma collarHomotopy_mem_collarSet (f : C(X, Y)) (τ : I) (m : MappingCylinder f)
    (hm : m ∈ collarSet f) :
    collarHomotopy f (τ, m) ∈ collarSet f := by
  induction m using ind with
  | cyl p =>
    rcases p with ⟨t, x⟩
    change cylCollarAt f τ (mkCyl f (t, x)) ∈ collarSet f
    rw [cylCollarAt_mkCyl]
    exact (mkCyl_mem_collarSet_iff f).2
      (collarShift_lt_half ((mkCyl_mem_collarSet_iff f).1 hm))
  | base y =>
    exact absurd hm (mkBase_notMem_collarSet f y)

/-- `MappingCylinder.collarRetract f` maps the open half-collar `MappingCylinder.collarSet f` into
the source face $A_f$. -/
lemma mapsTo_collarRetract_collarSet_range_incl (f : C(X, Y)) :
    MapsTo (TopCat.ofHom (collarRetract f)) (collarSet f) (Set.range (incl f)) := by
  intro m hm
  induction m using ind with
  | cyl p =>
    rcases p with ⟨t, x⟩
    change cylCollarAt f 1 (mkCyl f (t, x)) ∈ Set.range (incl f)
    rw [cylCollarAt_mkCyl, collarShift_one_of_lt_half ((mkCyl_mem_collarSet_iff f).1 hm)]
    exact ⟨x, incl_apply x⟩
  | base y =>
    exact absurd hm (mkBase_notMem_collarSet f y)

/-- The closed lower neighborhood $q_f^{-1}(Z'_f) \subseteq \mathrm{M}_f$ excised when comparing
$(\mathrm{M}_f, q_f^{-1}(U_f))$ with $(\mathrm{C}_f, U_f)$. -/
def lowerClosedSet (f : C(X, Y)) : Set (MappingCylinder f) :=
  MappingCone.fromMappingCylinder f ⁻¹' MappingCone.lowerClosedSet f

/-- Definitional expansion of `MappingCylinder.lowerClosedSet`. -/
lemma lowerClosedSet_def (f : C(X, Y)) :
    lowerClosedSet f = MappingCone.fromMappingCylinder f ⁻¹' MappingCone.lowerClosedSet f := (rfl)

/-- The lower neighborhood `MappingCylinder.lowerClosedSet f` is closed in $\mathrm{M}_f$. -/
theorem isClosed_lowerClosedSet (f : C(X, Y)) : IsClosed (lowerClosedSet f) :=
  (MappingCone.isClosed_lowerClosedSet f).preimage (MappingCone.fromMappingCylinder f).continuous

/-- The closed lower neighborhood `MappingCylinder.lowerClosedSet f` lies inside the open
half-collar `MappingCylinder.collarSet f`. -/
theorem lowerClosedSet_subset_collarSet (f : C(X, Y)) :
    lowerClosedSet f ⊆ collarSet f :=
  preimage_mono (MappingCone.lowerClosedSet_subset_upperConeSet f)

/-- The collapse map $q_f$ maps the complement of `MappingCylinder.lowerClosedSet f` into the
complement of `MappingCone.lowerClosedSet f`. -/
lemma mapsTo_fromMappingCylinder_compl_lowerClosedSet (f : C(X, Y)) :
    MapsTo (TopCat.ofHom (MappingCone.fromMappingCylinder f))
      ((lowerClosedSet f)ᶜ : Set (TopCat.of (MappingCylinder f)))
      ((MappingCone.lowerClosedSet f)ᶜ : Set (TopCat.of (MappingCone f))) :=
  fun _ h ↦ h

/-- The collapse map $q_f$ maps `MappingCylinder.collarSet f` into `MappingCone.upperConeSet f`.
-/
lemma mapsTo_fromMappingCylinder_collarSet (f : C(X, Y)) :
    MapsTo (TopCat.ofHom (MappingCone.fromMappingCylinder f))
      (collarSet f : Set (TopCat.of (MappingCylinder f)))
      (MappingCone.upperConeSet f : Set (TopCat.of (MappingCone f))) :=
  fun _ h ↦ h

/-- Excising `MappingCylinder.lowerClosedSet f` and `MappingCone.lowerClosedSet f` turns the
cylinder collapse map into an isomorphism of topological pairs. -/
theorem isIso_interPairMap_complLowerClosed (f : C(X, Y)) :
    IsIso (TopPair.interPairMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
      (mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
      (mapsTo_fromMappingCylinder_collarSet f)) := by
  let φ := TopPair.interPairMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
    (mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
    (mapsTo_fromMappingCylinder_collarSet f)
  have hhomeo : IsHomeomorph (TopPair.Hom.fst φ) := by
    have hfg : ⇑(TopPair.Hom.fst φ) =
        fun m : ((MappingCone.fromMappingCylinder f ⁻¹'
            MappingCone.lowerClosedSet f)ᶜ : Set (MappingCylinder f)) ↦
          (⟨MappingCone.fromMappingCylinder f m.1, m.2⟩ :
            ((MappingCone.lowerClosedSet f)ᶜ : Set (MappingCone f))) := by
      funext m
      exact Subtype.ext (TopPair.interPairMap_fst_apply _ _ _ m)
    rw [hfg]
    exact MappingCone.isHomeomorph_fromMappingCylinder_compl_lowerClosedSet f
  have hsurj_fst : Function.Surjective (TopPair.Hom.fst φ) := hhomeo.surjective
  have hiso_fst : IsIso (TopPair.Hom.fst φ) := (TopCat.isIso_iff_isHomeomorph _).2 hhomeo
  refine @TopPair.isIso_of_isIso_fst_of_surjective_snd _ _ φ hiso_fst ?_
  rintro ⟨⟨z, hz⟩, hzU⟩
  obtain ⟨m, hm⟩ := hsurj_fst ⟨z, hz⟩
  have hmU : m ∈ (Subtype.val ⁻¹'
      (collarSet f : Set (TopCat.of (MappingCylinder f)))) := by
    change MappingCone.fromMappingCylinder f m.1 ∈ MappingCone.upperConeSet f
    have h1 : MappingCone.fromMappingCylinder f m.1 = z :=
      (TopPair.interPairMap_fst_apply _ _ _ m).symm.trans (congrArg Subtype.val hm)
    rwa [h1]
  refine ⟨⟨m, hmU⟩, Subtype.ext (Subtype.ext ?_)⟩
  exact (TopPair.interPairMap_snd_apply _ _ _ ⟨m, hmU⟩).trans
    ((TopPair.interPairMap_fst_apply _ _ _ m).symm.trans (congrArg Subtype.val hm))

/-- Functoriality of the mapping cylinder on commutative squares $g \circ f = f' \circ h$. -/
def map (f : C(X, Y)) {X' : Type u'} [TopologicalSpace X'] {Y' : Type v'} [TopologicalSpace Y']
    (f' : C(X', Y')) (h : C(X, X')) (g : C(Y, Y')) (hcomm : g.comp f = f'.comp h) :
    C(MappingCylinder f, MappingCylinder f') :=
  lift ((mkCyl f').comp ((ContinuousMap.id I).prodMap h))
    ((mkBase f').comp g)
    (fun x ↦ by
      have hx := DFunLike.congr_fun hcomm x
      simp only [ContinuousMap.comp_apply] at hx
      simp [hx])

/-- Definitional expansion of `MappingCylinder.map`. -/
lemma map_def (f : C(X, Y)) {X' : Type u'} [TopologicalSpace X']
    {Y' : Type v'} [TopologicalSpace Y'] (f' : C(X', Y')) (h : C(X, X')) (g : C(Y, Y'))
    (hcomm : g.comp f = f'.comp h) :
    map f f' h g hcomm =
      lift ((mkCyl f').comp ((ContinuousMap.id I).prodMap h))
        ((mkBase f').comp g)
        (fun x ↦ by
          have hx := DFunLike.congr_fun hcomm x
          simp only [ContinuousMap.comp_apply] at hx
          simp [hx]) := (rfl)

/-- `MappingCylinder.map` acts on a cylinder point `mkCyl f p` by `(p.1, h p.2)`. -/
@[simp, grind =]
lemma map_mkCyl {f : C(X, Y)} {X' : Type u'} [TopologicalSpace X']
    {Y' : Type v'} [TopologicalSpace Y'] {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')}
    (hcomm : g.comp f = f'.comp h) (p : I × X) :
    map f f' h g hcomm (mkCyl f p) = mkCyl f' (p.1, h p.2) :=
  lift_mkCyl _ p

/-- `MappingCylinder.map` acts on a base point `mkBase f y` by `mkBase f' (g y)`. -/
@[simp, grind =]
lemma map_mkBase {f : C(X, Y)} {X' : Type u'} [TopologicalSpace X']
    {Y' : Type v'} [TopologicalSpace Y'] {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')}
    (hcomm : g.comp f = f'.comp h) (y : Y) :
    map f f' h g hcomm (mkBase f y) = mkBase f' (g y) :=
  lift_mkBase _ y

/-- `MappingCylinder.map` intertwines the source inclusions `incl f` and `incl f'` via `h`. -/
@[grind =]
lemma map_incl {f : C(X, Y)} {X' : Type u'} [TopologicalSpace X']
    {Y' : Type v'} [TopologicalSpace Y'] {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')}
    (hcomm : g.comp f = f'.comp h) (x : X) :
    map f f' h g hcomm (incl f x) = incl f' (h x) := by
  rw [incl_apply, incl_apply, map_mkCyl]

/-- `MappingCylinder.map` sends the source face $A_f$ into $A_{f'}$. -/
lemma mapsTo_map_range_incl {f : C(X, Y)} {X' : Type u'} [TopologicalSpace X']
    {Y' : Type v'} [TopologicalSpace Y'] {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')}
    (hcomm : g.comp f = f'.comp h) :
    MapsTo (map f f' h g hcomm) (Set.range (incl f)) (Set.range (incl f')) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨h x, (map_incl hcomm x).symm⟩

end MappingCylinder

end MappingCylinderTopology

section ContractibleSubspace

variable {Z : Type w} [TopologicalSpace Z] {A : Type u'} [Category.{v'} A]
  [HasCoproducts.{w} A] [Abelian A] (R : A)

private lemma isIso_ofSubsetMap_id_of_contractible {S S' : Set Z}
    (hSS' : MapsTo (𝟙 (TopCat.of Z)) S S') [ContractibleSpace S]
    [ContractibleSpace S'] (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of Z)) hSS') R n) := by
  let α := (reducedSingularHomologyι R n).app (TopCat.of Z) ≫
    (TopPair.ofSubset (X := TopCat.of Z) S).singularHomologyπ R n
  let β := TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of Z)) hSS') R n
  have hα : IsIso α := isIso_reducedSingularHomologyι_comp_ofSubset_π R S n
  have h2 : IsIso ((reducedSingularHomologyι R n).app (TopCat.of Z) ≫
      (TopPair.ofSubset (X := TopCat.of Z) S').singularHomologyπ R n) :=
    isIso_reducedSingularHomologyι_comp_ofSubset_π R S' n
  have hfac : α ≫ β = (reducedSingularHomologyι R n).app (TopCat.of Z) ≫
      (TopPair.ofSubset (X := TopCat.of Z) S').singularHomologyπ R n :=
    (Category.assoc _ _ _).trans (congrArg _
      (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id R hSS' n))
  have : IsIso (α ≫ β) := hfac.symm ▸ h2
  exact IsIso.of_isIso_comp_left α β

end ContractibleSubspace

section CollapseHomology

variable {X : Type w} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y] (f : C(X, Y))
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The pair $(\mathrm{C}_f, \{v_f\})$ of the mapping cone and its apex singleton. -/
abbrev mappingConeApexPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (MappingCone f)) {MappingCone.apex f}

/-- The pair $(\mathrm{M}_f, A_f)$ of the mapping cylinder and its source face
$A_f = \mathrm{range}(\mathrm{incl}_f)$. -/
abbrev mappingCylinderSourcePair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (MappingCylinder f)) (Set.range (MappingCylinder.incl f))

/-- The pair map $q_f \colon (\mathrm{M}_f, A_f) \to (\mathrm{C}_f, \{v_f\})$ induced by collapsing
the source face to the cone apex. -/
def mappingConeFromCylinderPairMap :
    mappingCylinderSourcePair f ⟶ mappingConeApexPair f :=
  TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.fromMappingCylinder f)) <| by
    rintro m ⟨x, rfl⟩
    exact mem_singleton_iff.2 (MappingCone.fromMappingCylinder_incl x)

/-- Definitional expansion of `TauCeti.mappingConeFromCylinderPairMap`. -/
lemma mappingConeFromCylinderPairMap_def :
    mappingConeFromCylinderPairMap f =
      TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
        (by
          rintro m ⟨x, rfl⟩
          exact mem_singleton_iff.2 (MappingCone.fromMappingCylinder_incl x)) := (rfl)

/-- The ambient-space morphism of `mappingConeFromCylinderPairMap f` is
`TopCat.ofHom (MappingCone.fromMappingCylinder f)`. -/
lemma mappingConeFromCylinderPairMap_fst :
    TopPair.Hom.fst (mappingConeFromCylinderPairMap f) =
      TopCat.ofHom (MappingCone.fromMappingCylinder f) :=
  TopPair.ofSubsetMap_fst _ _

/-- Pointwise evaluation of the ambient-space component of `mappingConeFromCylinderPairMap f`. -/
@[simp]
lemma mappingConeFromCylinderPairMap_fst_apply (m : (mappingCylinderSourcePair f).fst) :
    TopPair.Hom.fst (mappingConeFromCylinderPairMap f) m =
      MappingCone.fromMappingCylinder f m :=
  TopPair.ofSubsetMap_fst_apply _ _ m

/-- In every degree $n \in \mathbb{N}$, the composite
$\widetilde{H}_n(\mathrm{C}_f; R) \hookrightarrow H_n(\mathrm{C}_f; R) \to
H_n(\mathrm{C}_f, \{v_f\}; R)$ is an isomorphism. -/
theorem isIso_reducedSingularHomologyι_comp_mappingConeApexPair_π (n : ℕ) :
    IsIso ((reducedSingularHomologyι R n).app (TopCat.of (MappingCone f)) ≫
      (mappingConeApexPair f).singularHomologyπ R n) :=
  isIso_reducedSingularHomologyι_comp_ofSubset_π R {MappingCone.apex f} n

/-- Canonical isomorphism
$\widetilde{H}_n(\mathrm{C}_f; R) \xrightarrow{\sim} H_n(\mathrm{C}_f, \{v_f\}; R)$ induced by the
quotient projection. -/
def mappingConeReducedToRelIso (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of (MappingCone f)) ≅
      (mappingConeApexPair f).singularHomology R n :=
  @asIso _ _ _ _
    ((reducedSingularHomologyι R n).app (TopCat.of (MappingCone f)) ≫
      (mappingConeApexPair f).singularHomologyπ R n)
    (isIso_reducedSingularHomologyι_comp_mappingConeApexPair_π f R n)

/-- The forward morphism of `mappingConeReducedToRelIso f R n` is the composite of the reduced
homology inclusion with the relative projection. -/
lemma mappingConeReducedToRelIso_hom (n : ℕ) :
    (mappingConeReducedToRelIso f R n).hom =
      (reducedSingularHomologyι R n).app (TopCat.of (MappingCone f)) ≫
        (mappingConeApexPair f).singularHomologyπ R n := (rfl)

/-- Naturality of `mappingConeReducedToRelIso` under commutative squares of continuous maps. -/
@[reassoc]
lemma mappingConeReducedToRelIso_hom_naturality
    {X' : Type w} [TopologicalSpace X'] {Y' : Type w} [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (MappingCone.map f f' h g hcomm)) ≫
        (mappingConeReducedToRelIso f' R n).hom =
      (mappingConeReducedToRelIso f R n).hom ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
            (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) R n := by
  rw [mappingConeReducedToRelIso_hom, mappingConeReducedToRelIso_hom]
  have hι := (reducedSingularHomologyι R n).naturality
    (TopCat.ofHom (MappingCone.map f f' h g hcomm))
  have hπ := TopPair.singularHomologyπ_naturality
    (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
      (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) R n
  rw [TopPair.ofSubsetMap_fst] at hπ
  exact ((Category.assoc _ _ _).symm.trans ((hι =≫ _).trans (Category.assoc _ _ _))).trans
    ((congrArg ((reducedSingularHomologyι R n).app (TopCat.of (MappingCone f)) ≫ ·) hπ).trans
      (Category.assoc _ _ _).symm)

private lemma isIso_cylCollar_thickening (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCylinder f)))
        (MappingCylinder.mapsTo_range_incl_collarSet f)) R n) :=
  TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy
    (MappingCylinder.mapsTo_range_incl_collarSet f) (MappingCylinder.collarHomotopy f)
    (MappingCylinder.collarHomotopy_mem_range_incl f)
    (MappingCylinder.collarHomotopy_mem_collarSet f)
    (MappingCylinder.mapsTo_collarRetract_collarSet_range_incl f) R n

private lemma isIso_coneCollar_thickening (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone f)))
        (mapsTo_singleton.2 (MappingCone.apex_mem_upperConeSet f))) R n) :=
  isIso_ofSubsetMap_id_of_contractible R
    (mapsTo_singleton.2 (MappingCone.apex_mem_upperConeSet f)) n

/-- The pair collapse map $q_f \colon (\mathrm{M}_f, A_f) \to (\mathrm{C}_f, \{v_f\})$ induces
isomorphisms on relative singular homology in every degree $n \in \mathbb{N}$. -/
theorem isIso_singularHomologyMap_mappingConeFromCylinderPairMap (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (mappingConeFromCylinderPairMap f) R n) := by
  let Z_cyl : Set (TopCat.of (MappingCylinder f)) := MappingCylinder.lowerClosedSet f
  let B_cyl : Set (TopCat.of (MappingCylinder f)) := MappingCylinder.collarSet f
  let Z_cone : Set (TopCat.of (MappingCone f)) := MappingCone.lowerClosedSet f
  let B_cone : Set (TopCat.of (MappingCone f)) := MappingCone.upperConeSet f
  have h_thick_cyl : IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCylinder f)))
        (MappingCylinder.mapsTo_range_incl_collarSet f)) R n) :=
    isIso_cylCollar_thickening f R n
  have hmaps_apex : MapsTo (𝟙 (TopCat.of (MappingCone f)))
      ({MappingCone.apex f} : Set (MappingCone f)) (MappingCone.upperConeSet f) :=
    mapsTo_singleton.2 (MappingCone.apex_mem_upperConeSet f)
  have h_thick_cone : IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone f))) hmaps_apex) R n) :=
    isIso_coneCollar_thickening f R n
  have h_exc_cyl : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap Z_cylᶜ B_cyl) R n) := by
    refine TopPair.isIso_singularHomologyMap_excisionMap_compl R B_cyl Z_cyl ?_ n
    rw [(MappingCylinder.isClosed_lowerClosedSet f).closure_eq,
      (MappingCylinder.isOpen_collarSet f).interior_eq]
    exact MappingCylinder.lowerClosedSet_subset_collarSet f
  have h_exc_cone : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap Z_coneᶜ B_cone) R n) := by
    refine TopPair.isIso_singularHomologyMap_excisionMap_compl R B_cone Z_cone ?_ n
    rw [(MappingCone.isClosed_lowerClosedSet f).closure_eq,
      (MappingCone.isOpen_upperConeSet f).interior_eq]
    exact MappingCone.lowerClosedSet_subset_upperConeSet f
  have h_inter_pair : IsIso (TopPair.interPairMap
      (TopCat.ofHom (MappingCone.fromMappingCylinder f))
      (MappingCylinder.mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
      (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f)) :=
    MappingCylinder.isIso_interPairMap_complLowerClosed f
  have h_inter : IsIso (TopPair.singularHomologyMap
      (TopPair.interPairMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
        (MappingCylinder.mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
        (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f)) R n) := by
    let φ := TopPair.interPairMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
      (MappingCylinder.mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
      (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f)
    exact ⟨TopPair.singularHomologyMap (inv φ) R n,
      by rw [← TopPair.singularHomologyMap_comp, IsIso.hom_inv_id,
        TopPair.singularHomologyMap_id],
      by rw [← TopPair.singularHomologyMap_comp, IsIso.inv_hom_id,
        TopPair.singularHomologyMap_id]⟩
  have hsq_exc := congrArg (TopPair.singularHomologyMap · R n)
    (TopPair.interPairMap_comp_excisionMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
      (MappingCylinder.mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
      (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f))
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hsq_exc
  have h_collar : IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
        (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f)) R n) := by
    have : IsIso (TopPair.singularHomologyMap (TopPair.excisionMap Z_cylᶜ B_cyl) R n ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
             (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f)) R n) := by
      rw [← hsq_exc]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h_inter h_exc_cone
    exact IsIso.of_isIso_comp_left
      (TopPair.singularHomologyMap (TopPair.excisionMap Z_cylᶜ B_cyl) R n) _
  have hsq_thick : mappingConeFromCylinderPairMap f ≫
      TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone f))) hmaps_apex =
      TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCylinder f)))
          (MappingCylinder.mapsTo_range_incl_collarSet f) ≫
        TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
          (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hsq_thick_H := congrArg (TopPair.singularHomologyMap · R n) hsq_thick
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hsq_thick_H
  have : IsIso (TopPair.singularHomologyMap (mappingConeFromCylinderPairMap f) R n ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone f))) hmaps_apex) R n) := by
    rw [hsq_thick_H]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h_thick_cyl h_collar
  exact IsIso.of_isIso_comp_right _
    (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone f))) hmaps_apex) R n)

end CollapseHomology

section PuppeExactSequence

variable {X : Type w} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y] (f : C(X, Y))
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- Canonical isomorphism
$H_n(\mathrm{M}_f, A_f; R) \xrightarrow{\sim} H_n(\mathrm{C}_f, \{v_f\}; R)$
induced by collapsing the source face of the mapping cylinder to the cone apex. -/
def mappingConeFromCylinderHomologyIso (n : ℕ) :
    (mappingCylinderSourcePair f).singularHomology R n ≅
      (mappingConeApexPair f).singularHomology R n :=
  @asIso _ _ _ _
    (TopPair.singularHomologyMap (mappingConeFromCylinderPairMap f) R n)
    (isIso_singularHomologyMap_mappingConeFromCylinderPairMap f R n)

/-- The forward morphism of `mappingConeFromCylinderHomologyIso f R n` is induced by
`mappingConeFromCylinderPairMap f`. -/
lemma mappingConeFromCylinderHomologyIso_hom (n : ℕ) :
    (mappingConeFromCylinderHomologyIso f R n).hom =
      TopPair.singularHomologyMap (mappingConeFromCylinderPairMap f) R n := (rfl)

private abbrev coneApexπ (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingCone f)) ⟶
      (mappingConeApexPair f).singularHomology R n :=
  (mappingConeApexPair f).singularHomologyπ R n

private abbrev cylSourceπ (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingCylinder f)) ⟶
      (mappingCylinderSourcePair f).singularHomology R n :=
  (mappingCylinderSourcePair f).singularHomologyπ R n

private abbrev cylSourceδ (n : ℕ) :
    (mappingCylinderSourcePair f).singularHomology R (n + 1) ⟶
      ((singularHomologyFunctor A n).obj R).obj
        (TopCat.of (Set.range (MappingCylinder.incl f))) :=
  (mappingCylinderSourcePair f).singularHomologyδ R (n + 1) n rfl

private abbrev cylSourceMapHomology (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj
        (TopCat.of (Set.range (MappingCylinder.incl f))) ⟶
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingCylinder f)) :=
  SSet.homologyMap (TopCat.toSSet.map (mappingCylinderSourcePair f).map) R n

private lemma coneApexπ_naturality
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom (MappingCone.map f f' h g hcomm)) ≫ coneApexπ f' R n =
      coneApexπ f R n ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
            (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) R n := by
  have hπ := TopPair.singularHomologyπ_naturality
    (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
      (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) R n
  rwa [TopPair.ofSubsetMap_fst] at hπ

/-- The Puppe base morphism
$\overline{j}_{f, n} \colon H_n(Y; R) \to \widetilde{H}_n(\mathrm{C}_f; R)$,
defined as the composite
$H_n(Y; R) \xrightarrow{(j_f)_*} H_n(\mathrm{C}_f; R) \to H_n(\mathrm{C}_f, \{v_f\}; R)
\xrightarrow{\sim} \widetilde{H}_n(\mathrm{C}_f; R)$. -/
def mappingConeHomologyι (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of Y) ⟶
      (reducedSingularHomologyFunctor R n).obj (TopCat.of (MappingCone f)) :=
  ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom (MappingCone.mkBase f)) ≫
    (mappingConeApexPair f).singularHomologyπ R n ≫
    (mappingConeReducedToRelIso f R n).inv

/-- Definitional expansion of `TauCeti.mappingConeHomologyι`. -/
lemma mappingConeHomologyι_def (n : ℕ) :
    mappingConeHomologyι f R n =
      ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom (MappingCone.mkBase f)) ≫
        (mappingConeApexPair f).singularHomologyπ R n ≫
        (mappingConeReducedToRelIso f R n).inv := (rfl)

private lemma mappingConeHomologyι_eq_coneApexπ (n : ℕ) :
    mappingConeHomologyι f R n =
      ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom (MappingCone.mkBase f)) ≫
        coneApexπ f R n ≫
        (mappingConeReducedToRelIso f R n).inv := (rfl)

/-- Naturality of `mappingConeHomologyι` under commutative squares $g \circ f = f' \circ h$. -/
@[reassoc]
theorem mappingConeHomologyι_naturality
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (n : ℕ) :
    mappingConeHomologyι f R n ≫
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (MappingCone.map f f' h g hcomm)) =
      ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom g) ≫
        mappingConeHomologyι f' R n := by
  rw [← cancel_mono (mappingConeReducedToRelIso f' R n).hom,
    mappingConeHomologyι_eq_coneApexπ, mappingConeHomologyι_eq_coneApexπ]
  simp only [Category.assoc, mappingConeReducedToRelIso_hom_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← coneApexπ_naturality, ← Category.assoc, ← Functor.map_comp, ← TopCat.ofHom_comp,
    MappingCone.map_comp_mkBase, TopCat.ofHom_comp, Functor.map_comp, Category.assoc]

/-- The Puppe connecting morphism
$\delta_{n+1}^f \colon \widetilde{H}_{n+1}(\mathrm{C}_f; R) \to H_n(X; R)$, transported from the
connecting morphism of the mapping cylinder pair $(\mathrm{M}_f, A_f)$ along the collapse
isomorphism $H_{n+1}(\mathrm{M}_f, A_f; R) \cong \widetilde{H}_{n+1}(\mathrm{C}_f; R)$ and the
source homeomorphism $X \simeq_{\mathrm{t}} A_f$. -/
def mappingConeδ (n : ℕ) :
    (reducedSingularHomologyFunctor R (n + 1)).obj (TopCat.of (MappingCone f)) ⟶
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of X) :=
  (mappingConeReducedToRelIso f R (n + 1)).hom ≫
    (mappingConeFromCylinderHomologyIso f R (n + 1)).inv ≫
    (mappingCylinderSourcePair f).singularHomologyδ R (n + 1) n rfl ≫
    ((singularHomologyFunctor A n).obj R).map
      (TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm)

/-- Definitional expansion of `TauCeti.mappingConeδ`. -/
lemma mappingConeδ_def (n : ℕ) :
    mappingConeδ f R n =
      (mappingConeReducedToRelIso f R (n + 1)).hom ≫
        (mappingConeFromCylinderHomologyIso f R (n + 1)).inv ≫
        (mappingCylinderSourcePair f).singularHomologyδ R (n + 1) n rfl ≫
        ((singularHomologyFunctor A n).obj R).map
          (TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm) := (rfl)

private lemma mappingConeδ_eq_cylSourceδ (n : ℕ) :
    mappingConeδ f R n =
      (mappingConeReducedToRelIso f R (n + 1)).hom ≫
        (mappingConeFromCylinderHomologyIso f R (n + 1)).inv ≫
        cylSourceδ f R n ≫
        ((singularHomologyFunctor A n).obj R).map
          (TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm) := (rfl)

/-- Compatibility of the cylinder-to-cone collapse pair map with commutative squares
$g \circ f = f' \circ h$. -/
lemma mappingCylinderSourcePairMap_comp
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) :
    TopPair.ofSubsetMap (TopCat.ofHom (MappingCylinder.map f f' h g hcomm))
        (MappingCylinder.mapsTo_map_range_incl hcomm) ≫
      mappingConeFromCylinderPairMap f' =
      mappingConeFromCylinderPairMap f ≫
        TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
          (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm))) := by
  apply TopPair.ofSubsetMap_comp_ofSubsetMap_eq
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
  congr 1
  exact MappingCylinder.hom_ext (fun ⟨_, _⟩ ↦ by simp) (fun _ ↦ by simp)

/-- Naturality of `mappingConeδ` under commutative squares $g \circ f = f' \circ h$. -/
@[reassoc]
theorem mappingConeδ_naturality
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (n : ℕ) :
    mappingConeδ f R n ≫ ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom h) =
      (reducedSingularHomologyFunctor R (n + 1)).map
          (TopCat.ofHom (MappingCone.map f f' h g hcomm)) ≫
        mappingConeδ f' R n := by
  set ψ_cyl := TopPair.ofSubsetMap (TopCat.ofHom (MappingCylinder.map f f' h g hcomm))
    (MappingCylinder.mapsTo_map_range_incl hcomm)
  set ψ_cone := TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
    (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))
  have hpair : TopPair.singularHomologyMap ψ_cyl R (n + 1) ≫
      (mappingConeFromCylinderHomologyIso f' R (n + 1)).hom =
      (mappingConeFromCylinderHomologyIso f R (n + 1)).hom ≫
        TopPair.singularHomologyMap ψ_cone R (n + 1) := by
    have h1 := congrArg (TopPair.singularHomologyMap · R (n + 1))
      (mappingCylinderSourcePairMap_comp f hcomm)
    rwa [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
      ← mappingConeFromCylinderHomologyIso_hom, ← mappingConeFromCylinderHomologyIso_hom] at h1
  have hinv : (mappingConeFromCylinderHomologyIso f R (n + 1)).inv ≫
      TopPair.singularHomologyMap ψ_cyl R (n + 1) =
      TopPair.singularHomologyMap ψ_cone R (n + 1) ≫
        (mappingConeFromCylinderHomologyIso f' R (n + 1)).inv := by
    rw [← cancel_mono (mappingConeFromCylinderHomologyIso f' R (n + 1)).hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hpair,
      Iso.inv_hom_id_assoc]
  let φ_snd : TopCat.of (Set.range (MappingCylinder.incl f)) ⟶
      TopCat.of (Set.range (MappingCylinder.incl f')) := TopPair.Hom.snd ψ_cyl
  have hsnd_map : φ_snd ≫ TopCat.ofHom (MappingCylinder.inclHomeomorph f').symm =
      TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm ≫ TopCat.ofHom h := by
    ext ⟨m, x, rfl⟩
    change (MappingCylinder.inclHomeomorph f').symm
        (φ_snd ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩) =
      h ((MappingCylinder.inclHomeomorph f).symm ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩)
    have hφ : φ_snd ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩ =
        ⟨MappingCylinder.incl f' (h x), ⟨h x, rfl⟩⟩ := by
      apply Subtype.ext
      refine (TopPair.ofSubsetMap_snd_apply
        (TopCat.ofHom (MappingCylinder.map f f' h g hcomm))
        (MappingCylinder.mapsTo_map_range_incl hcomm)
        ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩).trans ?_
      exact MappingCylinder.map_incl hcomm x
    rw [hφ, MappingCylinder.inclHomeomorph_symm_incl, MappingCylinder.inclHomeomorph_symm_incl]
  have hδ : cylSourceδ f R n ≫ ((singularHomologyFunctor A n).obj R).map φ_snd =
      TopPair.singularHomologyMap ψ_cyl R (n + 1) ≫ cylSourceδ f' R n :=
    TopPair.singularHomologyδ_naturality R ψ_cyl (n + 1) n rfl
  rw [mappingConeδ_eq_cylSourceδ, mappingConeδ_eq_cylSourceδ]
  simp only [Category.assoc]
  rw [mappingConeReducedToRelIso_hom_naturality_assoc, ← Functor.map_comp, ← hsnd_map,
    Functor.map_comp, ← Category.assoc (cylSourceδ f R n), hδ, Category.assoc,
    ← Category.assoc ((mappingConeFromCylinderHomologyIso f R (n + 1)).inv), hinv,
    Category.assoc]

private def cylRelToConeRedIso (n : ℕ) :
    (mappingCylinderSourcePair f).singularHomology R n ≅
      (reducedSingularHomologyFunctor R n).obj (TopCat.of (MappingCone f)) :=
  mappingConeFromCylinderHomologyIso f R n ≪≫ (mappingConeReducedToRelIso f R n).symm

private def cylSourceHomologyIso (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj
        (TopCat.of (Set.range (MappingCylinder.incl f))) ≅
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of X) :=
  ((singularHomologyFunctor A n).obj R).mapIso
    (TopCat.isoOfHomeo (MappingCylinder.inclHomeomorph f).symm)

private def cylTargetHomologyIso (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingCylinder f)) ≅
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of Y) :=
  (MappingCylinder.homotopyEquiv f).singularHomologyIso R n

private lemma cylSourceHomologyIso_comm_f (n : ℕ) :
    (cylSourceHomologyIso f R n).hom ≫
      ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f) =
      cylSourceMapHomology f R n ≫ (cylTargetHomologyIso f R n).hom := by
  dsimp only [cylSourceHomologyIso, cylTargetHomologyIso, Functor.mapIso_hom]
  rw [TopCat.isoOfHomeo_hom, ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
    MappingCylinder.homotopyEquiv_toFun]
  change ((singularHomologyFunctor A n).obj R).map _ ≫
      ((singularHomologyFunctor A n).obj R).map _ =
    ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (Set.range (MappingCylinder.incl f)))) ≫
      ((singularHomologyFunctor A n).obj R).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext ⟨m, x, rfl⟩
  change f ((MappingCylinder.inclHomeomorph f).symm ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩) =
    MappingCylinder.proj f (MappingCylinder.incl f x)
  rw [MappingCylinder.inclHomeomorph_symm_incl, MappingCylinder.incl_apply,
    MappingCylinder.proj_mkCyl]

private lemma cylTargetHomologyIso_comm_ι (n : ℕ) :
    (cylTargetHomologyIso f R n).hom ≫ mappingConeHomologyι f R n =
      cylSourceπ f R n ≫ (cylRelToConeRedIso f R n).hom := by
  rw [← cancel_epi (cylTargetHomologyIso f R n).inv, Iso.inv_hom_id_assoc]
  dsimp only [cylTargetHomologyIso, cylRelToConeRedIso, Iso.trans_hom, Iso.symm_hom]
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_inv, mappingConeHomologyι_eq_coneApexπ]
  have hnat : ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom (MappingCone.fromMappingCylinder f)) ≫ coneApexπ f R n =
      cylSourceπ f R n ≫ (mappingConeFromCylinderHomologyIso f R n).hom := by
    have h1 := TopPair.singularHomologyπ_naturality (mappingConeFromCylinderPairMap f) R n
    rwa [mappingConeFromCylinderPairMap_fst] at h1
  have hbase : TopCat.ofHom (MappingCylinder.homotopyEquiv f).invFun ≫
      TopCat.ofHom (MappingCone.fromMappingCylinder f) =
      TopCat.ofHom (MappingCone.mkBase f) := by
    ext y
    simp [MappingCylinder.homotopyEquiv_symm_apply]
  have hrhs : cylSourceπ f R n ≫
      (mappingConeFromCylinderHomologyIso f R n).hom ≫
      (mappingConeReducedToRelIso f R n).inv =
      ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom (MappingCone.fromMappingCylinder f)) ≫
      coneApexπ f R n ≫ (mappingConeReducedToRelIso f R n).inv := by
    rw [← Category.assoc, ← hnat, Category.assoc]
  rw [hrhs, ← Functor.map_comp_assoc, hbase]

private lemma cylRelToConeRedIso_comm_δ (n : ℕ) :
    (cylRelToConeRedIso f R (n + 1)).hom ≫ mappingConeδ f R n =
      cylSourceδ f R n ≫ (cylSourceHomologyIso f R n).hom := by
  dsimp only [cylRelToConeRedIso, cylSourceHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [TopCat.isoOfHomeo_hom, mappingConeδ_eq_cylSourceδ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The composite $H_n(X; R) \xrightarrow{f_*} H_n(Y; R) \xrightarrow{\overline{j}_{f, n}}
\widetilde{H}_n(\mathrm{C}_f; R)$ vanishes in every degree $n \in \mathbb{N}$. -/
@[simp, reassoc]
theorem singularHomologyMap_comp_mappingConeHomologyι (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f) ≫
      mappingConeHomologyι f R n = 0 := by
  rw [← cancel_epi (cylSourceHomologyIso f R n).hom, comp_zero, ← Category.assoc,
    cylSourceHomologyIso_comm_f, Category.assoc, cylTargetHomologyIso_comm_ι, ← Category.assoc]
  have hz : cylSourceMapHomology f R n ≫ cylSourceπ f R n = 0 :=
    (mappingCylinderSourcePair f).homologyMap_comp_singularHomologyπ R n
  rw [hz, zero_comp]

/-- The composite $H_{n+1}(Y; R) \xrightarrow{\overline{j}_{f, n+1}}
\widetilde{H}_{n+1}(\mathrm{C}_f; R) \xrightarrow{\delta_{n+1}^f} H_n(X; R)$ vanishes in every
degree $n \in \mathbb{N}$. -/
@[simp, reassoc]
theorem mappingConeHomologyι_comp_mappingConeδ (n : ℕ) :
    mappingConeHomologyι f R (n + 1) ≫ mappingConeδ f R n = 0 := by
  rw [← cancel_epi (cylTargetHomologyIso f R (n + 1)).hom, comp_zero, ← Category.assoc,
    cylTargetHomologyIso_comm_ι, Category.assoc, cylRelToConeRedIso_comm_δ, ← Category.assoc]
  have hz : cylSourceπ f R (n + 1) ≫ cylSourceδ f R n = 0 :=
    (mappingCylinderSourcePair f).singularHomologyπ_comp_singularHomologyδ R (n + 1) n rfl
  rw [hz, zero_comp]

/-- The composite $\widetilde{H}_{n+1}(\mathrm{C}_f; R) \xrightarrow{\delta_{n+1}^f} H_n(X; R)
\xrightarrow{f_*} H_n(Y; R)$ vanishes in every degree $n \in \mathbb{N}$. -/
@[simp, reassoc]
theorem mappingConeδ_comp_singularHomologyMap (n : ℕ) :
    mappingConeδ f R n ≫ ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f) = 0 := by
  rw [← cancel_epi (cylRelToConeRedIso f R (n + 1)).hom, comp_zero, ← Category.assoc,
    cylRelToConeRedIso_comm_δ, Category.assoc, cylSourceHomologyIso_comm_f, ← Category.assoc]
  have hz : cylSourceδ f R n ≫ cylSourceMapHomology f R n = 0 :=
    (mappingCylinderSourcePair f).singularHomologyδ_comp R (n + 1) n rfl
  rw [hz, zero_comp]

/-- Exactness at $H_n(Y; R)$ in the Puppe mapping-cone long exact sequence. -/
theorem mappingCone_exact_target (n : ℕ) :
    (ShortComplex.mk (((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f))
      (mappingConeHomologyι f R n)
      (singularHomologyMap_comp_mappingConeHomologyι f R n)).Exact := by
  let S₀ := ShortComplex.mk (cylSourceMapHomology f R n) (cylSourceπ f R n)
    ((mappingCylinderSourcePair f).homologyMap_comp_singularHomologyπ R n)
  have hS₀ : S₀.Exact := (mappingCylinderSourcePair f).singularHomology_exact_space R n
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (cylSourceHomologyIso f R n) (cylTargetHomologyIso f R n)
      (cylRelToConeRedIso f R n) (cylSourceHomologyIso_comm_f f R n)
      (cylTargetHomologyIso_comm_ι f R n)) hS₀

/-- Exactness at $\widetilde{H}_{n+1}(\mathrm{C}_f; R)$ in the Puppe mapping-cone long exact
sequence. -/
theorem mappingCone_exact_cone (n : ℕ) :
    (ShortComplex.mk (mappingConeHomologyι f R (n + 1)) (mappingConeδ f R n)
      (mappingConeHomologyι_comp_mappingConeδ f R n)).Exact := by
  let S₀ := ShortComplex.mk (cylSourceπ f R (n + 1)) (cylSourceδ f R n)
    ((mappingCylinderSourcePair f).singularHomologyπ_comp_singularHomologyδ R (n + 1) n rfl)
  have hS₀ : S₀.Exact :=
    (mappingCylinderSourcePair f).singularHomology_exact_relative R (n + 1) n rfl
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (cylTargetHomologyIso f R (n + 1))
      (cylRelToConeRedIso f R (n + 1)) (cylSourceHomologyIso f R n)
      (cylTargetHomologyIso_comm_ι f R (n + 1)) (cylRelToConeRedIso_comm_δ f R n)) hS₀

/-- Exactness at $H_n(X; R)$ in the Puppe mapping-cone long exact sequence. -/
theorem mappingCone_exact_source (n : ℕ) :
    (ShortComplex.mk (mappingConeδ f R n)
      (((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f))
      (mappingConeδ_comp_singularHomologyMap f R n)).Exact := by
  let S₀ := ShortComplex.mk (cylSourceδ f R n) (cylSourceMapHomology f R n)
    ((mappingCylinderSourcePair f).singularHomologyδ_comp R (n + 1) n rfl)
  have hS₀ : S₀.Exact :=
    (mappingCylinderSourcePair f).singularHomology_exact_subspace R (n + 1) n rfl
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (cylRelToConeRedIso f R (n + 1))
      (cylSourceHomologyIso f R n) (cylTargetHomologyIso f R n)
      (cylRelToConeRedIso_comm_δ f R n) (cylSourceHomologyIso_comm_f f R n)) hS₀

/-- Epimorphicity of $\overline{j}_{f, 0} \colon H_0(Y; R) \to \widetilde{H}_0(\mathrm{C}_f; R)$,
expressing exactness at $\widetilde{H}_0(\mathrm{C}_f; R) \to 0$. -/
instance epi_mappingConeHomologyι_zero : Epi (mappingConeHomologyι f R 0) := by
  have hepi : Epi (cylSourceπ f R 0 ≫ (cylRelToConeRedIso f R 0).hom) := by
    have : Epi (cylSourceπ f R 0) :=
      inferInstanceAs (Epi ((mappingCylinderSourcePair f).singularHomologyπ R 0))
    exact epi_comp _ _
  rw [← cylTargetHomologyIso_comm_ι] at hepi
  exact epi_of_epi (cylTargetHomologyIso f R 0).hom (mappingConeHomologyι f R 0)

/-- **Acyclicity criterion for homology equivalences**: a continuous map $f \colon X \to Y$ induces
isomorphisms $f_* \colon H_n(X; R) \xrightarrow{\sim} H_n(Y; R)$ in every degree $n \in \mathbb{N}$
if and only if the reduced singular homology $\widetilde{H}_n(\mathrm{C}_f; R)$ vanishes for all
$n \in \mathbb{N}$. -/
theorem isIso_singularHomologyMap_iff_isZero_reducedSingularHomology_mappingCone :
    (∀ n : ℕ, IsIso (((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f))) ↔
      ∀ n : ℕ,
        IsZero ((reducedSingularHomologyFunctor R n).obj (TopCat.of (MappingCone f))) := by
  constructor
  · intro hiso n
    cases n with
    | zero =>
      have := hiso 0
      have h0 : mappingConeHomologyι f R 0 = 0 :=
        (mappingCone_exact_target f R 0).epi_f_iff.1 inferInstance
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (mappingConeHomologyι f R 0),
        Category.comp_id, comp_zero]
      exact h0
    | succ n =>
      have := hiso (n + 1)
      have := hiso n
      have hι0 : mappingConeHomologyι f R (n + 1) = 0 :=
        (mappingCone_exact_target f R (n + 1)).epi_f_iff.1 inferInstance
      have hδ0 : mappingConeδ f R n = 0 :=
        (mappingCone_exact_source f R n).mono_g_iff.1 inferInstance
      exact (mappingCone_exact_cone f R n).isZero_X₂ hι0 hδ0
  · intro hzero n
    have hmono : Mono (((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f)) :=
      (mappingCone_exact_source f R n).mono_g ((hzero (n + 1)).eq_of_src _ _)
    have hepi : Epi (((singularHomologyFunctor A n).obj R).map (TopCat.ofHom f)) :=
      (mappingCone_exact_target f R n).epi_f ((hzero n).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

/-- Every homotopy equivalence $e \colon X \simeq_{\mathrm{h}} Y$ has $R$-acyclic mapping cone
$\mathrm{C}_e$. -/
theorem isZero_reducedSingularHomology_mappingCone_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R k).obj (TopCat.of (MappingCone e.toFun))) := by
  refine (isIso_singularHomologyMap_iff_isZero_reducedSingularHomology_mappingCone
    e.toFun R).1 (fun n ↦ ?_) k
  rw [← e.singularHomologyIso_hom R n]
  infer_instance

end PuppeExactSequence

section SphereWitnesses

/-- Positive non-vacuity witness: the mapping cone of $\mathrm{id}_{S^1}$ has vanishing reduced
integral singular homology in every degree $k \in \mathbb{N}$. -/
theorem isZero_reducedSingularHomology_mappingCone_sphere_id (k : ℕ) :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj
      (TopCat.of (MappingCone (ContinuousMap.id (TopCat.sphere.{0} 1))))) :=
  isZero_reducedSingularHomology_mappingCone_homotopyEquiv (ModuleCat.of ℤ ℤ)
    (ContinuousMap.HomotopyEquiv.refl (TopCat.sphere.{0} 1)) k

/-- Non-vacuity guard: the first integral singular homology $H_1(S^1; \mathbb{Z})$ is nontrivial. -/
theorem nontrivial_singularHomology_one_sphere_int :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.sphere.{0} 1)) := by
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.sphere.{0} 1)) ≃ₗ[ℤ] ℤ :=
    (((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app
        (TopCat.sphere.{0} 1)).symm ≪≫
      reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 1).toLinearEquiv
  exact e.toEquiv.nontrivial

private lemma singularHomologyMap_one_const_sphere_eq_zero (p₀ : TopCat.sphere.{0} 1) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (ContinuousMap.const (TopCat.sphere.{0} 1) p₀)) = 0 := by
  let pt : TopCat.{0} := TopCat.of PUnit.{1}
  let p : TopCat.sphere.{0} 1 ⟶ pt := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let s : pt ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom (ContinuousMap.const pt p₀)
  have hfac : TopCat.ofHom (ContinuousMap.const (TopCat.sphere.{0} 1) p₀) = p ≫ s := rfl
  have hpt : IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) 1
      (ModuleCat.of ℤ ℤ) pt one_ne_zero
  have hs0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map s =
      0 :=
    hpt.eq_of_src _ 0
  rw [hfac, Functor.map_comp, hs0, comp_zero]

/-- Negative witness (degree $1$): for the constant map $c \colon S^1 \to S^1$ at any basepoint
$p_0 \in S^1$, the reduced homology $\widetilde{H}_1(\mathrm{C}_c; \mathbb{Z})$ is nontrivial. -/
theorem nontrivial_reducedSingularHomology_one_mappingCone_sphere_const
    (p₀ : TopCat.sphere.{0} 1) :
    Nontrivial ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (MappingCone (ContinuousMap.const (TopCat.sphere.{0} 1) p₀)))) := by
  set c : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1) :=
    ContinuousMap.const (TopCat.sphere.{0} 1) p₀
  have hc1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom c) = 0 :=
    singularHomologyMap_one_const_sphere_eq_zero p₀
  have hmono : Mono (mappingConeHomologyι c (ModuleCat.of ℤ ℤ) 1) :=
    (mappingCone_exact_target c (ModuleCat.of ℤ ℤ) 1).mono_g hc1
  have hpc : PathConnectedSpace (TopCat.sphere.{0} 1) :=
    pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (K := ℤ)
      (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℤ ℤ) zero_ne_one)
  have hc0_iso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom c)) := by
    rw [singularHomology₀_map_eq_id_of_pathConnectedSpace (ModuleCat.of ℤ ℤ) (TopCat.ofHom c)]
    infer_instance
  have hδ0 : mappingConeδ c (ModuleCat.of ℤ ℤ) 0 = 0 :=
    (mappingCone_exact_source c (ModuleCat.of ℤ ℤ) 0).mono_g_iff.1 inferInstance
  have hepi : Epi (mappingConeHomologyι c (ModuleCat.of ℤ ℤ) 1) :=
    (mappingCone_exact_cone c (ModuleCat.of ℤ ℤ) 0).epi_f hδ0
  have hiso : IsIso (mappingConeHomologyι c (ModuleCat.of ℤ ℤ) 1) :=
    isIso_of_mono_of_epi _
  have := nontrivial_singularHomology_one_sphere_int
  let e := (asIso (mappingConeHomologyι c (ModuleCat.of ℤ ℤ) 1)).symm.toLinearEquiv
  exact e.toEquiv.nontrivial

/-- Negative witness (degree $1$, categorical form): $\widetilde{H}_1(\mathrm{C}_c; \mathbb{Z})$ is
not a zero object in $\mathrm{ModuleCat}\;\mathbb{Z}$. -/
theorem not_isZero_reducedSingularHomology_one_mappingCone_sphere_const
    (p₀ : TopCat.sphere.{0} 1) :
    ¬ IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (MappingCone (ContinuousMap.const (TopCat.sphere.{0} 1) p₀)))) := by
  intro hz
  have := nontrivial_reducedSingularHomology_one_mappingCone_sphere_const p₀
  exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero hz)

/-- Negative witness (degree $2$): for the constant map $c \colon S^1 \to S^1$ at any basepoint
$p_0 \in S^1$, the reduced homology $\widetilde{H}_2(\mathrm{C}_c; \mathbb{Z})$ is nontrivial. -/
theorem nontrivial_reducedSingularHomology_two_mappingCone_sphere_const
    (p₀ : TopCat.sphere.{0} 1) :
    Nontrivial ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (MappingCone (ContinuousMap.const (TopCat.sphere.{0} 1) p₀)))) := by
  set c : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1) :=
    ContinuousMap.const (TopCat.sphere.{0} 1) p₀
  have h2zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} 1)) :=
    isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℤ ℤ) (n := 1) (q := 1)
      (by norm_num)
  have hι2 : mappingConeHomologyι c (ModuleCat.of ℤ ℤ) 2 = 0 :=
    h2zero.eq_of_src _ _
  have hmono : Mono (mappingConeδ c (ModuleCat.of ℤ ℤ) 1) :=
    (mappingCone_exact_cone c (ModuleCat.of ℤ ℤ) 1).mono_g hι2
  have hc1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom c) = 0 :=
    singularHomologyMap_one_const_sphere_eq_zero p₀
  have hepi : Epi (mappingConeδ c (ModuleCat.of ℤ ℤ) 1) :=
    (mappingCone_exact_source c (ModuleCat.of ℤ ℤ) 1).epi_f hc1
  have hiso : IsIso (mappingConeδ c (ModuleCat.of ℤ ℤ) 1) :=
    isIso_of_mono_of_epi _
  have := nontrivial_singularHomology_one_sphere_int
  exact (asIso (mappingConeδ c (ModuleCat.of ℤ ℤ) 1)).toLinearEquiv.toEquiv.nontrivial

/-- Negative witness (degree $2$, categorical form): $\widetilde{H}_2(\mathrm{C}_c; \mathbb{Z})$ is
not a zero object in $\mathrm{ModuleCat}\;\mathbb{Z}$. -/
theorem not_isZero_reducedSingularHomology_two_mappingCone_sphere_const
    (p₀ : TopCat.sphere.{0} 1) :
    ¬ IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (MappingCone (ContinuousMap.const (TopCat.sphere.{0} 1) p₀)))) := by
  intro hz
  have := nontrivial_reducedSingularHomology_two_mappingCone_sphere_const p₀
  exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero hz)

end SphereWitnesses

end TauCeti
