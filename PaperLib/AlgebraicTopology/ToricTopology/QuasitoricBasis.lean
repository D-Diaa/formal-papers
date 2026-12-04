module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.CharacteristicPair
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph

/-!
# Polytope Face Bridges, Characteristic Invariance, and Vertex Degree-$2$ Bases

Provides geometric-to-combinatorial $H$-polytope bridges (`GeomHPolytope.toFaceLowerSet`,
`GeomHPolytope.carrierFacet`, `GeomHPolytope.prodSimplexCarrierToStdHomeomorph`), vertex facet
avoidance and ridge exchange on compact simple $H$-polytopes, target-automorphism, column-sign,
and polytope-nerve invariance for `TopologicalSpace.QuasitoricManifold` and
`AlgebraicTopology.QuasitoricCohomologyRing`, and the free degree-$2$ vertex basis
`AlgebraicTopology.quasitoricH2BasisOfVertex`.

## Main declarations

- `GeomHPolytope.toFaceLowerSet`, `GeomHPolytope.empty_mem_toFaceLowerSet`,
  `GeomHPolytope.singleton_mem_toFaceLowerSet`, `GeomHPolytope.toFaceLowerSet_stdSimplex`,
  `GeomHPolytope.toFaceLowerSet_prodSimplex`, `GeomHPolytope.activeFacets_mem_geomNerve`,
  `GeomHPolytope.carrierFacet`, `GeomHPolytope.isClosed_carrierFacet`,
  `GeomHPolytope.prodSimplexCarrierToStdHomeomorph`,
  `GeomHPolytope.prodSimplexCarrierToStdHomeomorph_image_carrierFacet`,
  `GeomHPolytope.IsCompactSimpleHPolytope.exists_vertex_notMem`,
  `GeomHPolytope.IsCompactSimpleHPolytope.exists_ridge_exchange`: polytope face bridges,
  carrier facets, facet avoidance, and ridge exchange.
- `TopologicalSpace.signDiag`, `TopologicalSpace.quasitoricHomeomorphOfTargetEquiv`,
  `TopologicalSpace.quasitoricHomeomorphOfColumnSigns`,
  `TopologicalSpace.exists_quasitoricHomeomorph_of_geomNerve_equiv`,
  `TopologicalSpace.exists_quasitoricHomeomorph_prodComplexProjectiveSpace_of_equiv`,
  `AlgebraicTopology.isGradedRingEquiv_quasitoricCohomologyAlgEquivOfEquiv`,
  `AlgebraicTopology.quasitoricCohomologyAlgEquivOfTargetEquiv`,
  `AlgebraicTopology.quasitoricCohomologyAlgEquivOfColumnSigns`: target-automorphism,
  column-sign, and polytope-nerve invariance for quasitoric manifolds and cohomology rings.
- `AlgebraicTopology.map_eq_zero_of_mem_charLinearIdeal`, `AlgebraicTopology.vertexFaceEquiv`,
  `AlgebraicTopology.quasitoricH2BasisOfVertex`,
  `AlgebraicTopology.quasitoricH2BasisOfVertex_apply`: vertex face restriction isomorphism and
  free degree-$2$ vertex basis of `QuasitoricCohomologyRing`.
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Geometric $H$-polytope face lower sets, carrier facets, and ridge exchange -/

namespace GeomHPolytope
section FaceLowerSet
open Finset
variable {F : Type*} {d : ℕ}

/-- The downward-closed `LowerSet (Set F)` of finite facet collections in `P.geomNerve`. -/
noncomputable def toFaceLowerSet [Fintype F] (P : GeomHPolytope F d) : LowerSet (Set F) where
  carrier := {S : Set F | ∃ σ ∈ P.geomNerve, S = (σ : Set F)}
  lower' := by
    rintro S T hTS ⟨σ, hσ, rfl⟩; have hTfin : T.Finite := σ.finite_toSet.subset hTS
    exact ⟨hTfin.toFinset, mem_geomNerve_iff.mpr <| (mem_geomNerve_iff.mp hσ).mono
      (P.faceSet_anti fun f hf ↦ mem_coe.mp (hTS (hTfin.mem_toFinset.mp hf))),
      hTfin.coe_toFinset.symm⟩

lemma toFaceLowerSet_def [Fintype F] (P : GeomHPolytope F d) :
    (P.toFaceLowerSet : Set (Set F)) = {S : Set F | ∃ σ ∈ P.geomNerve, S = (σ : Set F)} := rfl

@[simp, grind =] lemma mem_toFaceLowerSet_iff [Fintype F] {P : GeomHPolytope F d} {S : Set F} :
    S ∈ P.toFaceLowerSet ↔ ∃ σ ∈ P.geomNerve, S = (σ : Set F) := Iff.rfl

/-- A finset coercion `(σ : Set F)` belongs to `P.toFaceLowerSet` iff `σ ∈ P.geomNerve`. -/
@[grind =] theorem coe_mem_toFaceLowerSet_iff [Fintype F] {P : GeomHPolytope F d} {σ : Finset F} :
    (σ : Set F) ∈ P.toFaceLowerSet ↔ σ ∈ P.geomNerve :=
  ⟨fun ⟨_, hτ, hEq⟩ ↦ coe_injective hEq ▸ hτ, fun h ↦ ⟨σ, h, rfl⟩⟩

/-- For every compact simple $H$-polytope `P`, `∅ ∈ P.toFaceLowerSet`. -/
theorem empty_mem_toFaceLowerSet [Fintype F] {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope) : (∅ : Set F) ∈ P.toFaceLowerSet :=
  ⟨∅, mem_geomNerve_iff.mpr (by simpa using hP.nonempty), coe_empty.symm⟩

/-- For every compact simple $H$-polytope `P` and facet `f`, `{f} ∈ P.toFaceLowerSet`. -/
theorem singleton_mem_toFaceLowerSet [Fintype F] {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope) (f : F) : ({f} : Set F) ∈ P.toFaceLowerSet := by
  obtain ⟨x, hxP, hact⟩ := hP.irredundant f
  refine ⟨{f}, mem_geomNerve_iff.mpr ⟨x, mem_faceSet_iff.mpr ⟨hxP, fun g hg ↦ ?_⟩⟩,
    (coe_singleton f).symm⟩
  rw [mem_singleton.mp hg, ← mem_activeFacets_iff, hact]; exact mem_singleton_self f

/-- `(stdSimplex n).toFaceLowerSet` coincides with `AlgebraicTopology.stdSimplexLowerSet n`. -/
theorem toFaceLowerSet_stdSimplex (n : ℕ) :
    (stdSimplex n).toFaceLowerSet = AlgebraicTopology.stdSimplexLowerSet n := SetLike.ext fun S ↦ by
  obtain ⟨σ, rfl⟩ : ∃ σ : Finset (Fin (n + 1)), (σ : Set _) = S :=
    ⟨(Set.toFinite S).toFinset, (Set.toFinite S).coe_toFinset⟩
  rw [coe_mem_toFaceLowerSet_iff, mem_geomNerve_stdSimplex_iff,
    AlgebraicTopology.mem_stdSimplexLowerSet_iff, ne_eq, not_iff_not, coe_eq_univ]

/-- `(prodSimplex n).toFaceLowerSet` coincides with `AlgebraicTopology.prodSimplexLowerSet n`. -/
theorem toFaceLowerSet_prodSimplex {h : ℕ} (n : Fin h → ℕ) :
    (prodSimplex n).toFaceLowerSet = AlgebraicTopology.prodSimplexLowerSet n :=
  SetLike.ext fun S ↦ by
    obtain ⟨σ, rfl⟩ : ∃ σ : Finset (Σ i : Fin h, Fin (n i + 1)), (σ : Set _) = S :=
      ⟨(Set.toFinite S).toFinset, (Set.toFinite S).coe_toFinset⟩
    rw [coe_mem_toFaceLowerSet_iff, mem_geomNerve_prodSimplex_iff,
      AlgebraicTopology.mem_prodSimplexLowerSet_iff]; simp only [mem_coe, not_forall]

/-- The active facets of every vertex `w ∈ P.vertices` form a simplex in `P.geomNerve`. -/
theorem activeFacets_mem_geomNerve [Fintype F] {P : GeomHPolytope F d}
    {w : Fin d → ℝ} (hw : w ∈ P.vertices) : P.activeFacets w ∈ P.geomNerve :=
  mem_geomNerve_iff.mpr ⟨w, (subset_activeFacets_iff_mem_faceSet (mem_vertices_iff.mp hw).1).mp
    Subset.rfl⟩

/-- Facet slice of `P` viewed as a subset of the compact carrier subtype `P.carrier`. -/
def carrierFacet (P : GeomHPolytope F d) (f : F) : Set P.carrier := {x | x.1 ∈ P.facet f}

lemma carrierFacet_def (P : GeomHPolytope F d) (f : F) :
    P.carrierFacet f = {x : P.carrier | x.1 ∈ P.facet f} := rfl

@[simp, grind =] lemma mem_carrierFacet_iff {P : GeomHPolytope F d} {f : F} {x : P.carrier} :
    x ∈ P.carrierFacet f ↔ x.1 ∈ P.facet f := Iff.rfl

/-- Every carrier facet `P.carrierFacet f` is closed in `P.carrier`. -/
theorem isClosed_carrierFacet (P : GeomHPolytope F d) (f : F) : IsClosed (P.carrierFacet f) := by
  rw [show P.carrierFacet f = Subtype.val ⁻¹' P.faceSet {f} by
    ext x; simp [carrierFacet_def, faceSet_singleton]]
  exact (P.isClosed_faceSet {f}).preimage continuous_subtype_val

/-- Facet-preserving homeomorphism identifying `(prodSimplex n).carrier` with
`∀ i, TopologicalSpace.stdSimplexCarrier (n i)`. -/
def prodSimplexCarrierToStdHomeomorph {h : ℕ} (n : Fin h → ℕ) :
    (prodSimplex n).carrier ≃ₜ ∀ i : Fin h, TopologicalSpace.stdSimplexCarrier (n i) :=
  (prodSimplexCarrierHomeomorph n).trans (Homeomorph.piCongrRight fun i ↦ Homeomorph.setCongr <| by
    ext x; rw [mem_stdSimplex_carrier_iff, TopologicalSpace.mem_stdSimplexCarrier_iff])

/-- `prodSimplexCarrierToStdHomeomorph n` carries each `carrierFacet p` onto `piFacet ... p`. -/
theorem prodSimplexCarrierToStdHomeomorph_image_carrierFacet {h : ℕ} (n : Fin h → ℕ)
    (p : Σ i : Fin h, Fin (n i + 1)) :
    prodSimplexCarrierToStdHomeomorph n '' (prodSimplex n).carrierFacet p =
      TopologicalSpace.piFacet (fun i ↦ TopologicalSpace.stdSimplexFacet (n i)) p := by
  rcases p with ⟨i, r⟩
  have hiff : ∀ x : (prodSimplex n).carrier, x ∈ (prodSimplex n).carrierFacet ⟨i, r⟩ ↔
      prodSimplexCarrierToStdHomeomorph n x ∈
        TopologicalSpace.piFacet (fun a ↦ TopologicalSpace.stdSimplexFacet (n a)) ⟨i, r⟩ := by
    intro x; rw [mem_carrierFacet_iff, prodSimplexCarrierHomeomorph_mem_facet_iff,
      TopologicalSpace.mem_piFacet_iff]
    cases r using Fin.lastCases with
    | last =>
      rw [mem_stdSimplex_facet_last_iff, TopologicalSpace.mem_stdSimplexFacet_last_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(prodSimplexCarrierHomeomorph n x i).2, h⟩⟩
    | cast j =>
      rw [mem_stdSimplex_facet_castSucc_iff, TopologicalSpace.mem_stdSimplexFacet_castSucc_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(prodSimplexCarrierHomeomorph n x i).2, h⟩⟩
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hiff x).mp hx, fun hy ↦
    ⟨(prodSimplexCarrierToStdHomeomorph n).symm y,
      (hiff _).mpr (by rwa [Homeomorph.apply_symm_apply]), Homeomorph.apply_symm_apply _ y⟩⟩

private lemma convex_hyperplane (P : GeomHPolytope F d) (f : F) :
    Convex ℝ {x : Fin d → ℝ | P.normal f ⬝ᵥ x = P.bound f} := fun _ hx _ hy _ _ _ _ hab ↦ by
  change P.normal f ⬝ᵥ (_ + _) = P.bound f
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx, hy,
    ← add_mul, hab, one_mul]

/-- Every facet `f` of a compact simple $H$-polytope `P` is avoided by at least one vertex. -/
theorem IsCompactSimpleHPolytope.exists_vertex_notMem [Fintype F] {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope) (f : F) : ∃ w ∈ P.vertices, f ∉ P.activeFacets w := by
  by_contra h; push Not at h
  have hsub : P.carrier ⊆ {x | P.normal f ⬝ᵥ x = P.bound f} := hP.carrier_eq_convexHull_vertices ▸
    (convex_hyperplane P f).convexHull_subset_iff.mpr fun w hw ↦ mem_activeFacets_iff.mp (h w hw)
  obtain ⟨x₀, hx₀⟩ := hP.interior_nonempty
  exact (mem_strictInterior_iff.mp hx₀ f).ne (hsub (P.strictInterior_subset_carrier hx₀))

/-- **Ridge exchange on a compact simple $H$-polytope**: moving along the edge determined by
`(P.activeFacets w).erase f` from a vertex `w` reaches a vertex `w'` with active facets
`insert f' ((P.activeFacets w).erase f)` for some `f' ∉ P.activeFacets w`. -/
theorem IsCompactSimpleHPolytope.exists_ridge_exchange [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {w : Fin d → ℝ} (hw : w ∈ P.vertices) {f : F} (hf : f ∈ P.activeFacets w) :
    ∃ w' ∈ P.vertices, ∃ f' : F,
      f' ∉ P.activeFacets w ∧ P.activeFacets w' = insert f' ((P.activeFacets w).erase f) := by
  obtain ⟨hwP, hτcard⟩ := mem_vertices_iff.mp hw; set τ := P.activeFacets w; set ρ := τ.erase f
  have hwρ : w ∈ P.faceSet ρ := (subset_activeFacets_iff_mem_faceSet hwP).mp (erase_subset _ _)
  obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq
    ⟨w, (subset_activeFacets_iff_mem_faceSet hwP).mp Subset.rfl⟩ hτcard
  set v : Fin d → ℝ := -u ⟨f, hf⟩
  have hvf : P.normal f ⬝ᵥ v = -1 := by simp [v, dotProduct_neg, hu ⟨f, hf⟩ ⟨f, hf⟩]
  have hv_er : ∀ g ∈ ρ, P.normal g ⬝ᵥ v = 0 := fun g hg ↦ by
    have ⟨hgf, hgτ⟩ := mem_erase.mp hg
    simp [v, dotProduct_neg, hu ⟨f, hf⟩ ⟨g, hgτ⟩,
      show (⟨g, hgτ⟩ : τ) ≠ ⟨f, hf⟩ from fun h ↦ hgf (congrArg Subtype.val h)]
  let M : ℝ := ∑ g : F, |P.normal g ⬝ᵥ v| + 1
  have hM : 0 < M := by linarith [sum_nonneg (s := univ) fun g _ ↦ abs_nonneg (P.normal g ⬝ᵥ v)]
  have hm_pos : ∀ hc : (univ \ τ).Nonempty,
      0 < (univ \ τ).inf' hc fun g ↦ P.bound g - P.normal g ⬝ᵥ w := fun hc ↦
    (lt_inf'_iff hc).mpr fun g hg ↦ sub_pos.mpr ((mem_carrier_iff.mp hwP g).lt_of_ne
      fun heq ↦ (mem_sdiff.mp hg).2 (mem_activeFacets_iff.mpr heq))
  let δ : ℝ := if hc : (univ \ τ).Nonempty then
    ((univ \ τ).inf' hc fun g ↦ P.bound g - P.normal g ⬝ᵥ w) / (2 * M) else 1
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hc; · exact div_pos (hm_pos hc) (by positivity)
    · exact one_pos
  have hxρ : w + δ • v ∈ P.faceSet ρ := mem_faceSet_iff.mpr ⟨mem_carrier_iff.mpr fun g ↦ by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; by_cases hgτ : g ∈ τ
    · by_cases hgf : g = f
      · subst hgf; rw [hvf]; linarith [mem_carrier_iff.mp hwP g]
      · rw [hv_er g (mem_erase.mpr ⟨hgf, hgτ⟩)]; linarith [mem_carrier_iff.mp hwP g]
    · have hc : (univ \ τ).Nonempty := ⟨g, mem_sdiff.mpr ⟨mem_univ g, hgτ⟩⟩
      have hgm := inf'_le (f := fun g ↦ P.bound g - P.normal g ⬝ᵥ w)
        (mem_sdiff.mpr ⟨mem_univ g, hgτ⟩)
      have hgM : P.normal g ⬝ᵥ v ≤ M := (le_abs_self _).trans <| by
        linarith [single_le_sum (f := fun g' ↦ |P.normal g' ⬝ᵥ v|) (fun _ _ ↦ abs_nonneg _)
          (mem_univ g)]
      have hδ_eq : δ = ((univ \ τ).inf' hc fun g' ↦ P.bound g' - P.normal g' ⬝ᵥ w) / (2 * M) :=
        dite_eq_left hc
      have h1 : δ * (P.normal g ⬝ᵥ v) ≤
          ((univ \ τ).inf' hc fun g' ↦ P.bound g' - P.normal g' ⬝ᵥ w) / 2 :=
        (mul_le_mul_of_nonneg_left hgM hδ.le).trans_eq (by rw [hδ_eq]; field_simp)
      linarith [hm_pos hc], fun g hg ↦ by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hv_er g hg, mul_zero, add_zero]
    exact mem_activeFacets_iff.mp (erase_subset f τ hg)⟩
  have hxf : P.normal f ⬝ᵥ (w + δ • v) < P.bound f := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hvf, mem_activeFacets_iff.mp hf]; linarith
  have hex_v : ∃ w' ∈ P.vertices ∩ P.faceSet ρ, P.normal f ⬝ᵥ w' < P.bound f := by
    by_contra hall; push Not at hall
    have hsub : convexHull ℝ (P.vertices ∩ P.faceSet ρ) ⊆ {y | P.normal f ⬝ᵥ y = P.bound f} :=
      (convex_hyperplane P f).convexHull_subset_iff.mpr fun y hy ↦
        le_antisymm (mem_carrier_iff.mp (mem_vertices_iff.mp hy.1).1 f) (hall y hy)
    exact hxf.ne (hsub (hP.faceSet_eq_convexHull_vertices ⟨w, hwρ⟩ ▸ hxρ))
  obtain ⟨w', ⟨hw'v, hw'ρ⟩, hw'f⟩ := hex_v
  have hρ_sub' : ρ ⊆ P.activeFacets w' :=
    (subset_activeFacets_iff_mem_faceSet (mem_vertices_iff.mp hw'v).1).mpr hw'ρ
  have hcard_ρ : ρ.card = d - 1 := by rw [card_erase_of_mem hf, hτcard]
  have hpos_τ : 0 < τ.card := card_pos.mpr ⟨f, hf⟩
  obtain ⟨f', hf'⟩ := card_pos.mp (show 0 < (P.activeFacets w' \ ρ).card by
    have h1 := card_sdiff_add_card_eq_card hρ_sub'; rw [(mem_vertices_iff.mp hw'v).2, hcard_ρ] at h1
    omega)
  obtain ⟨hf'w', hf'ρ⟩ := mem_sdiff.mp hf'
  exact ⟨w', hw'v, f', fun hf't ↦
    if hEq : f' = f then hw'f.ne (mem_activeFacets_iff.mp (hEq ▸ hf'w'))
    else hf'ρ (mem_erase.mpr ⟨hEq, hf't⟩), (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hf'w', hρ_sub'⟩) (by
        rw [card_insert_of_notMem hf'ρ, hcard_ρ, (mem_vertices_iff.mp hw'v).2]; omega)).symm⟩

end FaceLowerSet
end GeomHPolytope

/-! ### 2. Target-automorphism, column-sign, and polytope-nerve invariance -/

namespace TopologicalSpace
section Invariance

/-- Coordinatewise sign-flip automorphism of `ι → ℤ` induced by `ε : ι → ℤˣ`. -/
def signDiag {ι : Type*} (ε : ι → ℤˣ) : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) where
  toFun u i := (ε i : ℤ) * u i
  invFun v i := ((ε i)⁻¹ : ℤˣ) * v i
  left_inv _ := funext fun _ ↦ by
    simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv _ := funext fun _ ↦ by
    simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma signDiag_def {ι : Type*} (ε : ι → ℤˣ) (u : ι → ℤ) (i : ι) :
    signDiag ε u i = (ε i : ℤ) * u i := rfl

@[simp, grind =] lemma signDiag_apply {ι : Type*} (ε : ι → ℤˣ) (u : ι → ℤ) (i : ι) :
    signDiag ε u i = (ε i : ℤ) * u i := rfl

@[simp, grind =] lemma signDiag_symm_apply {ι : Type*} (ε : ι → ℤˣ) (v : ι → ℤ) (i : ι) :
    (signDiag ε).symm v i = ((ε i)⁻¹ : ℤˣ) * v i := rfl

@[simp, grind =] lemma signDiag_classicalSingle {ι : Type*} (ε : ι → ℤˣ) (i : ι) :
    signDiag ε (Pi.classicalSingle i 1) = (ε i : ℤ) • Pi.classicalSingle i 1 := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [Pi.classicalSingle_eq_of_ne, *]

section TargetAndSigns
variable {X ι κ₁ κ₂ : Type*} [TopologicalSpace X] [Fintype ι] [Fintype κ₁] [Fintype κ₂]
  (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ₁ → ℤ))

/-- Post-composing `Λ` with a lattice isomorphism `A` induces a weakly equivariant homeomorphism
`QuasitoricManifold F Λ ≃ₜ QuasitoricManifold F (A ∘ Λ)`. -/
@[no_expose] noncomputable def quasitoricHomeomorphOfTargetEquiv (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) :
    QuasitoricManifold F Λ ≃ₜ QuasitoricManifold F (A.toLinearMap.comp Λ) :=
  quasitoricHomeomorphOfEquiv (Homeomorph.refl X) (Equiv.refl ι) (fun _ ↦ by simp) A
    (fun _ ↦ 1) (fun _ ↦ by simp)

@[simp, grind =] lemma quasitoricHomeomorphOfTargetEquiv_mk (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ))
    (x : X) (t : κ₁ → Circle) :
    quasitoricHomeomorphOfTargetEquiv F Λ A (quasitoricMk F Λ x t) =
      quasitoricMk F (A.toLinearMap.comp Λ) x (LinearMap.circleTorusEquiv A t) :=
  quasitoricHomeomorphOfEquiv_mk (Homeomorph.refl X) (Equiv.refl ι) (fun _ ↦ by simp) A
    (fun _ ↦ 1) (fun _ ↦ by simp) x t

/-- Weak equivariance of `quasitoricHomeomorphOfTargetEquiv` along `circleTorusEquiv A`. -/
theorem quasitoricHomeomorphOfTargetEquiv_smul (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ))
    (g : κ₁ → Circle) (p : QuasitoricManifold F Λ) :
    quasitoricHomeomorphOfTargetEquiv F Λ A (g • p) =
      LinearMap.circleTorusEquiv A g • quasitoricHomeomorphOfTargetEquiv F Λ A p :=
  quasitoricHomeomorphOfEquiv_smul (Homeomorph.refl X) (Equiv.refl ι) (fun _ ↦ by simp) A
    (fun _ ↦ 1) (fun _ ↦ by simp) g p

/-- Flipping columns of `Λ` by `ε : ι → ℤˣ` induces an equivariant homeomorphism
`QuasitoricManifold F Λ ≃ₜ QuasitoricManifold F (Λ ∘ signDiag ε)`. -/
@[no_expose] noncomputable def quasitoricHomeomorphOfColumnSigns (ε : ι → ℤˣ) :
    QuasitoricManifold F Λ ≃ₜ QuasitoricManifold F (Λ.comp (signDiag ε).toLinearMap) :=
  quasitoricHomeomorphOfEquiv (Homeomorph.refl X) (Equiv.refl ι) (fun _ ↦ by simp)
    (LinearEquiv.refl ℤ (κ₁ → ℤ)) (fun i ↦ (ε i)⁻¹) (fun i ↦ by
      simp only [LinearEquiv.refl_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Equiv.refl_apply, signDiag_classicalSingle, map_smul, smul_smul]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

@[simp, grind =] lemma quasitoricHomeomorphOfColumnSigns_mk (ε : ι → ℤˣ) (x : X) (t : κ₁ → Circle) :
    quasitoricHomeomorphOfColumnSigns F Λ ε (quasitoricMk F Λ x t) =
      quasitoricMk F (Λ.comp (signDiag ε).toLinearMap) x t := by
  have h1 : LinearMap.circleTorusEquiv (LinearEquiv.refl ℤ (κ₁ → ℤ)) t = t := by
    change (LinearMap.id : (κ₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)).circleTorusHom t = t
    rw [LinearMap.circleTorusHom_id, MonoidHom.id_apply]
  unfold quasitoricHomeomorphOfColumnSigns
  rw [quasitoricHomeomorphOfEquiv_mk (Homeomorph.refl X) (Equiv.refl ι) (fun _ ↦ by simp)
    (LinearEquiv.refl ℤ (κ₁ → ℤ)) (fun i ↦ (ε i)⁻¹) _ x t, h1]; rfl

/-- Equivariance of `quasitoricHomeomorphOfColumnSigns` under `(κ₁ → Circle)`. -/
theorem quasitoricHomeomorphOfColumnSigns_smul (ε : ι → ℤˣ)
    (g : κ₁ → Circle) (p : QuasitoricManifold F Λ) :
    quasitoricHomeomorphOfColumnSigns F Λ ε (g • p) =
      g • quasitoricHomeomorphOfColumnSigns F Λ ε p := by
  induction p using quasitoricManifold_inductionOn with | h x t => simp [smul_quasitoricMk]

end TargetAndSigns

/-- Combinatorially equivalent compact simple $H$-polytopes with equivalent characteristic maps
yield weakly equivariantly homeomorphic quasitoric manifolds. -/
theorem exists_quasitoricHomeomorph_of_geomNerve_equiv
    {F₁ F₂ κ₁ κ₂ : Type*} [Fintype F₁] [Fintype F₂] [Fintype κ₁] [Fintype κ₂] {d : ℕ}
    {P : GeomHPolytope F₁ d} {Q : GeomHPolytope F₂ d}
    (hP : P.IsCompactSimpleHPolytope) (hQ : Q.IsCompactSimpleHPolytope)
    {Λ₁ : (F₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (F₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)} (φ : F₁ ≃ F₂)
    (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map φ.toEmbedding ∈ Q.geomNerve)
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : F₁ → ℤˣ)
    (hA : ∀ f, A (Λ₁ (Pi.classicalSingle f 1)) = (ε f : ℤ) • Λ₂ (Pi.classicalSingle (φ f) 1)) :
    ∃ Ψ : QuasitoricManifold P.carrierFacet Λ₁ ≃ₜ QuasitoricManifold Q.carrierFacet Λ₂,
      ∀ (g : κ₁ → Circle) (p : QuasitoricManifold P.carrierFacet Λ₁),
        Ψ (g • p) = LinearMap.circleTorusEquiv A g • Ψ p := by
  obtain ⟨h, hh⟩ :=
    GeomHPolytope.exists_facetPreserving_homeomorph_of_geomNerve_equiv hP hQ φ hnerve
  have hImg : ∀ f : F₁, h '' P.carrierFacet f = Q.carrierFacet (φ f) := fun f ↦ by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hh f x).mp hx,
      fun hy ↦ ⟨h.symm y, (hh f (h.symm y)).mpr (by simpa using hy), h.apply_symm_apply y⟩⟩
  exact ⟨quasitoricHomeomorphOfEquiv h φ hImg A ε hA,
    quasitoricHomeomorphOfEquiv_smul h φ hImg A ε hA⟩

/-- If `(P, Λ)` is equivalent to the trivial generalized Bott tower characteristic pair over
$\prod_i \Delta^{n_i}$, then `QuasitoricManifold P.carrierFacet Λ` is homeomorphic to
$\prod_i \mathbb{C}P^{n_i}$. -/
theorem exists_quasitoricHomeomorph_prodComplexProjectiveSpace_of_equiv
    {F : Type*} [Fintype F] {d h : ℕ} {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)} {n : Fin h → ℕ} (hn : ∀ i : Fin h, 0 < n i)
    (hd : d = ∑ i, n i) (φ : F ≃ Σ i : Fin h, Fin (n i + 1))
    (hF : ∀ S : Set F, S ∈ P.toFaceLowerSet ↔ φ '' S ∈ AlgebraicTopology.prodSimplexLowerSet n)
    (hΛ : IsEquivCharMap φ Λ
      (PaperLib.AlgebraicTopology.GeneralizedBottTower.trivialGeneralizedBottTower n
        hn).bottCharMap) :
    Nonempty (QuasitoricManifold P.carrierFacet Λ ≃ₜ
      ∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i)) := by
  subst hd; obtain ⟨A, ε, hA⟩ := hΛ
  have hnerve : ∀ s : Finset F,
      s ∈ P.geomNerve ↔ s.map φ.toEmbedding ∈ (GeomHPolytope.prodSimplex n).geomNerve := fun s ↦ by
    rw [← GeomHPolytope.coe_mem_toFaceLowerSet_iff, hF (s : Set F),
      ← GeomHPolytope.toFaceLowerSet_prodSimplex, ← GeomHPolytope.coe_mem_toFaceLowerSet_iff,
      show ((s.map φ.toEmbedding : Finset _) : Set _) = φ '' (s : Set F) by ext; simp]
  obtain ⟨hP_prod, hh⟩ := GeomHPolytope.exists_facetPreserving_homeomorph_of_geomNerve_equiv
    hP (GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn) φ hnerve
  let hStd := hP_prod.trans (GeomHPolytope.prodSimplexCarrierToStdHomeomorph n)
  have hImg : ∀ f : F, hStd '' P.carrierFacet f =
      piFacet (fun i ↦ stdSimplexFacet (n i)) (φ f) := fun f ↦ by
    have h1 : hP_prod '' P.carrierFacet f = (GeomHPolytope.prodSimplex n).carrierFacet (φ f) := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hh f x).mp hx, fun hy ↦ ⟨hP_prod.symm y,
        (hh f (hP_prod.symm y)).mpr (by simpa using hy), hP_prod.apply_symm_apply y⟩⟩
    rw [← GeomHPolytope.prodSimplexCarrierToStdHomeomorph_image_carrierFacet n (φ f), ← h1]
    exact Set.image_comp (GeomHPolytope.prodSimplexCarrierToStdHomeomorph n) hP_prod _
  have hA' : ∀ f : F, A (Λ (Pi.classicalSingle f 1)) =
      (ε f : ℤ) • (piCharMap fun i ↦ stdSimplexCharMap (n i)) (Pi.classicalSingle (φ f) 1) := by
    open PaperLib.AlgebraicTopology.GeneralizedBottTower in
    have hEq := bottCharMap_trivialGeneralizedBottTower_eq_piCharMap n hn
    rw [← hEq]; exact hA
  let Ψ₁ : QuasitoricManifold P.carrierFacet Λ ≃ₜ
      QuasitoricManifold (piFacet fun i ↦ stdSimplexFacet (n i))
        (piCharMap fun i ↦ stdSimplexCharMap (n i)) :=
    quasitoricHomeomorphOfEquiv hStd φ hImg A ε hA'
  exact ⟨Ψ₁.trans (prodSimplexQuasitoricHomeomorph n)⟩

end Invariance
end TopologicalSpace

namespace AlgebraicTopology
section CohomologyInvariance

/-- `quasitoricCohomologyAlgEquivOfEquiv` is a graded ring isomorphism. -/
theorem isGradedRingEquiv_quasitoricCohomologyAlgEquivOfEquiv
    {ι₁ ι₂ κ₁ κ₂ R : Type*} [CommRing R] [Fintype ι₁] [Fintype ι₂] [Finite κ₁] [Finite κ₂]
    {F₁ : LowerSet (Set ι₁)} {F₂ : LowerSet (Set ι₂)}
    {Λ₁ : (ι₁ → ℤ) →ₗ[ℤ] (κ₁ → ℤ)} {Λ₂ : (ι₂ → ℤ) →ₗ[ℤ] (κ₂ → ℤ)}
    (σ : ι₁ ≃ ι₂) (hF : ∀ S : Set ι₁, S ∈ F₁ ↔ σ '' S ∈ F₂)
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (ε : ι₁ → ℤˣ)
    (hA : ∀ i, A (Λ₁ (Pi.classicalSingle i 1)) = (ε i : ℤ) • Λ₂ (Pi.classicalSingle (σ i) 1)) :
    PaperLib.AlgebraicTopology.IsGradedRingEquiv
      (fun d ↦ (quasitoricHomogeneousSubmodule F₁ Λ₁ R d : Set _))
      (fun d ↦ (quasitoricHomogeneousSubmodule F₂ Λ₂ R d : Set _))
      (quasitoricCohomologyAlgEquivOfEquiv (R := R) σ hF A ε hA).toRingEquiv := by
  intro d x; have hmap := map_quasitoricHomogeneousSubmodule_ofEquiv (R := R) σ hF A ε hA d
  let e := quasitoricCohomologyAlgEquivOfEquiv (R := R) σ hF A ε hA
  change (e x ∈ quasitoricHomogeneousSubmodule F₂ Λ₂ R d) ↔ x ∈ _
  rw [← hmap, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

section CohomTargetAndSigns
variable {ι κ₁ κ₂ R : Type*} [CommRing R] [Fintype ι] [Finite κ₁] [Finite κ₂]
  (F : LowerSet (Set ι)) (Λ : (ι → ℤ) →ₗ[ℤ] (κ₁ → ℤ))

/-- Graded $R$-algebra isomorphism on `QuasitoricCohomologyRing` induced by `A`. -/
@[no_expose] noncomputable def quasitoricCohomologyAlgEquivOfTargetEquiv
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) :
    QuasitoricCohomologyRing F Λ R ≃ₐ[R] QuasitoricCohomologyRing F (A.toLinearMap.comp Λ) R :=
  quasitoricCohomologyAlgEquivOfEquiv (Equiv.refl ι) (fun _ ↦ by simp) A (fun _ ↦ 1)
    (fun _ ↦ by simp)

@[simp, grind =] lemma quasitoricCohomologyAlgEquivOfTargetEquiv_var
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (i : ι) :
    quasitoricCohomologyAlgEquivOfTargetEquiv (R := R) F Λ A (quasitoricCohomologyVar F Λ R i) =
      quasitoricCohomologyVar F (A.toLinearMap.comp Λ) R i := by
  change quasitoricCohomologyAlgEquivOfEquiv (R := R) (Equiv.refl ι) (fun _ ↦ by simp) A
      (fun _ ↦ 1) (fun _ ↦ by simp) (quasitoricCohomologyVar F Λ R i) = _; simp

/-- `quasitoricCohomologyAlgEquivOfTargetEquiv` preserves every homogeneous degree-$d$ submodule. -/
theorem map_quasitoricHomogeneousSubmodule_ofTargetEquiv
    (A : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (d : ℕ) :
    (quasitoricHomogeneousSubmodule F Λ R d).map
        (quasitoricCohomologyAlgEquivOfTargetEquiv (R := R) F Λ A).toLinearMap =
      quasitoricHomogeneousSubmodule F (A.toLinearMap.comp Λ) R d :=
  map_quasitoricHomogeneousSubmodule_ofEquiv (R := R) (Equiv.refl ι) (fun _ ↦ by simp) A
    (fun _ ↦ 1) (fun _ ↦ by simp) d

/-- Graded $R$-algebra isomorphism on `QuasitoricCohomologyRing` induced by column signs `ε`. -/
@[no_expose] noncomputable def quasitoricCohomologyAlgEquivOfColumnSigns (ε : ι → ℤˣ) :
    QuasitoricCohomologyRing F Λ R ≃ₐ[R]
      QuasitoricCohomologyRing F (Λ.comp (TopologicalSpace.signDiag ε).toLinearMap) R :=
  quasitoricCohomologyAlgEquivOfEquiv (Equiv.refl ι) (fun _ ↦ by simp)
    (LinearEquiv.refl ℤ (κ₁ → ℤ)) (fun i ↦ (ε i)⁻¹) (fun i ↦ by
      simp only [LinearEquiv.refl_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Equiv.refl_apply, TopologicalSpace.signDiag_classicalSingle, map_smul, smul_smul]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

@[simp, grind =] lemma quasitoricCohomologyAlgEquivOfColumnSigns_var (ε : ι → ℤˣ) (i : ι) :
    quasitoricCohomologyAlgEquivOfColumnSigns (R := R) F Λ ε (quasitoricCohomologyVar F Λ R i) =
      (((ε i)⁻¹ : ℤˣ) : R) •
        quasitoricCohomologyVar F (Λ.comp (TopologicalSpace.signDiag ε).toLinearMap) R i := by
  change quasitoricCohomologyAlgEquivOfEquiv (R := R) (Equiv.refl ι) (fun _ ↦ by simp)
      (LinearEquiv.refl ℤ (κ₁ → ℤ)) (fun j ↦ (ε j)⁻¹) _ (quasitoricCohomologyVar F Λ R i) = _; simp

/-- `quasitoricCohomologyAlgEquivOfColumnSigns` preserves every homogeneous degree-$d$ submodule. -/
theorem map_quasitoricHomogeneousSubmodule_ofColumnSigns (ε : ι → ℤˣ) (d : ℕ) :
    (quasitoricHomogeneousSubmodule F Λ R d).map
        (quasitoricCohomologyAlgEquivOfColumnSigns (R := R) F Λ ε).toLinearMap =
      quasitoricHomogeneousSubmodule F (Λ.comp (TopologicalSpace.signDiag ε).toLinearMap) R d :=
  map_quasitoricHomogeneousSubmodule_ofEquiv (R := R) (Equiv.refl ι) (fun _ ↦ by simp)
    (LinearEquiv.refl ℤ (κ₁ → ℤ)) (fun i ↦ (ε i)⁻¹) _ d

end CohomTargetAndSigns
end CohomologyInvariance

/-! ### 3. Degree-$2$ vertex basis of `QuasitoricCohomologyRing` -/

section VertexH2Basis
open Finset MvPolynomial GeomHPolytope

/-- Distinct indices produce distinct nonzero `Finsupp.single` exponent vectors. -/
theorem finsupp_single_ne_of_ne {ι : Type*} {i j : ι} {N : ℕ} (hN : N ≠ 0) (hne : i ≠ j) :
    Finsupp.single i N ≠ Finsupp.single j N := fun h ↦ hne <| by
  have := congrArg (fun u : ι →₀ ℕ ↦ u i) h; simp [Finsupp.single_eq_of_ne hne, hN] at this

/-- An $R$-algebra homomorphism annihilating every characteristic linear form
`charLinearForm Λ R j` vanishes on `charLinearIdeal Λ R`. -/
theorem map_eq_zero_of_mem_charLinearIdeal {F κ R A : Type*} [Fintype F] [CommRing R]
    [CommRing A] [Algebra R A] {Λ : (F → ℤ) →ₗ[ℤ] (κ → ℤ)} (φ : MvPolynomial F R →ₐ[R] A)
    (hφ : ∀ j : κ, φ (charLinearForm Λ R j) = 0) {l : MvPolynomial F R}
    (hl : l ∈ charLinearIdeal Λ R) : φ l = 0 := by
  rw [charLinearIdeal_def] at hl; refine Submodule.span_induction ?_ (map_zero φ)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hl
  rintro _ ⟨j, rfl⟩; exact hφ j

/-- Matrix-entry expansion of `B (Λ (Pi.classicalSingle f 1)) a` over standard basis vectors. -/
theorem linearEquiv_comp_apply_eq_sum {F κ₁ κ₂ : Type*} [Fintype κ₁]
    (B : (κ₁ → ℤ) ≃ₗ[ℤ] (κ₂ → ℤ)) (Λ : (F → ℤ) →ₗ[ℤ] (κ₁ → ℤ)) (f : F) (a : κ₂) :
    B (Λ (Pi.classicalSingle f 1)) a =
      ∑ j : κ₁, B (Pi.classicalSingle j 1) a * Λ (Pi.classicalSingle f 1) j := by
  conv_lhs => rw [Pi.eq_sum_classicalSingle (Λ (Pi.classicalSingle f 1)), map_sum]
  rw [Finset.sum_apply]; simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The coefficient of `X i` in the linear form `∑ j, c j • X j` is `c i`. -/
theorem coeff_single_one_sum_smul_X {ι R : Type*} [Fintype ι] [CommRing R]
    (c : ι → R) (i : ι) :
    (∑ j : ι, c j • (X j : MvPolynomial ι R)).coeff (Finsupp.single i 1) = c i := by
  classical
  rw [coeff_sum, sum_eq_single i]
  · simp [coeff_X]
  · intro j _ hji; simp [coeff_X, finsupp_single_ne_of_ne one_ne_zero hji]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- A finitely supported `ℕ`-valued function of total weight `N > 0` with `N ≤ m i` equals
`Finsupp.single i N`. -/
theorem finsupp_eq_single_of_sum_eq_of_le {ι : Type*} {m : ι →₀ ℕ} {i : ι} {N : ℕ}
    (hN : 0 < N) (hsum : ∑ j ∈ m.support, m j = N) (hle : N ≤ m i) : m = Finsupp.single i N := by
  classical
  have him : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
  have hmi : m i = N :=
    le_antisymm ((single_le_sum (fun _ _ ↦ Nat.zero_le _) him).trans_eq hsum) hle
  have hrest : ∑ j ∈ m.support.erase i, m j = 0 := by have := add_sum_erase m.support m him; omega
  exact Finsupp.ext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [hmi]
    · rw [Finsupp.single_eq_of_ne hji]
      exact if hj : j ∈ m.support then sum_eq_zero_iff.mp hrest j (mem_erase.mpr ⟨hji, hj⟩)
        else Finsupp.notMem_support_iff.mp hj

/-- A multivariate polynomial `p` is homogeneous of degree $1$ if and only if it equals
`∑ i, p.coeff (Finsupp.single i 1) • X i` (in particular, every linear combination
`∑ i, c i • X i` is homogeneous of degree $1$). -/
theorem isHomogeneous_one_iff_eq_sum {ι R : Type*} [Fintype ι] [CommRing R]
    {p : MvPolynomial ι R} :
    p.IsHomogeneous 1 ↔ p = ∑ i : ι, p.coeff (Finsupp.single i 1) • X i := by
  classical
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [Algebra.smul_def, algebraMap_eq]; exact isHomogeneous_C_mul_X _ i⟩
  ext m; by_cases hm : m ∈ p.support
  · have hsum1 : ∑ i ∈ m.support, m i = 1 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hm)
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < m.support.card by
      by_contra h0; simp only [Nat.not_lt, Nat.le_zero, card_eq_zero] at h0
      rw [h0, sum_empty] at hsum1; omega)
    have hm_eq := finsupp_eq_single_of_sum_eq_of_le one_pos hsum1
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    subst hm_eq
    exact (coeff_single_one_sum_smul_X (fun j ↦ p.coeff (Finsupp.single j 1)) i).symm
  · have h0 : p.coeff m = 0 := notMem_support_iff.mp hm
    rw [h0, coeff_sum]; symm; refine sum_eq_zero fun i _ ↦ ?_
    by_cases hmi : Finsupp.single i 1 = m <;> simp [coeff_X, hmi, h0]

/-- Any $R$-linear combination of indeterminates `∑ i, c i • X i` is homogeneous of degree $1$. -/
theorem isHomogeneous_sum_smul_X {ι R : Type*} [Fintype ι] [CommRing R] (c : ι → R) :
    (∑ i : ι, c i • (X i : MvPolynomial ι R)).IsHomogeneous 1 :=
  isHomogeneous_one_iff_eq_sum.mpr <| Finset.sum_congr rfl fun i _ ↦ by
    rw [coeff_single_one_sum_smul_X]

/-- Every degree-$1$ homogeneous multivariate polynomial expands as the sum of its linear
coefficients times `X i`. -/
theorem isHomogeneous_one_eq_sum {ι R : Type*} [Fintype ι] [CommRing R]
    {p : MvPolynomial ι R} (hp : p.IsHomogeneous 1) :
    p = ∑ i : ι, p.coeff (Finsupp.single i 1) • X i :=
  isHomogeneous_one_iff_eq_sum.mp hp

private lemma homogeneousComponent_one_aeval_eq_zero_of_mem_stanleyReisnerIdeal
    {F ι R : Type*} [CommRing R] {K : LowerSet (Set F)}
    (h0 : (∅ : Set F) ∈ K) (h1 : ∀ f : F, ({f} : Set F) ∈ K)
    {v : F → MvPolynomial ι R} (hv : ∀ f : F, (v f).IsHomogeneous 1)
    {s : MvPolynomial F R} (hs : s ∈ stanleyReisnerIdeal R K) :
    homogeneousComponent 1 (aeval v s) = 0 := by
  classical
  rw [s.as_sum, map_sum, map_sum]; refine sum_eq_zero fun m hm ↦ ?_
  have hnot : (m.support : Set F) ∉ K := (mem_stanleyReisnerIdeal_iff R).mp hs m hm
  have hcard : 2 ≤ m.support.card := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m.support.card ≤ 1) with h0c | h1c
    · rw [card_eq_zero.mp h0c, coe_empty] at hnot; exact hnot h0
    · obtain ⟨f, hf⟩ := card_eq_one.mp h1c; rw [hf, coe_singleton] at hnot; exact hnot (h1 f)
  have hdeg_ge : 2 ≤ ∑ f ∈ m.support, m f := hcard.trans <| by
    simpa using sum_le_sum fun f (hf : f ∈ m.support) ↦
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hf)
  have hhom : (aeval v (monomial m (s.coeff m))).IsHomogeneous (∑ f ∈ m.support, m f) := by
    rw [aeval_monomial, algebraMap_eq]; refine IsHomogeneous.C_mul ?_ _
    simpa [Finsupp.prod] using IsHomogeneous.prod m.support (fun f ↦ v f ^ m f) (fun f ↦ m f)
      fun f _ ↦ by simpa using (hv f).pow (m f)
  rw [homogeneousComponent_of_mem hhom, ite_eq_right_iff]; intro; omega

/-- For a unimodularly split characteristic map `Λ` on `P.toFaceLowerSet` and a vertex face
`τ ∈ P.geomNerve` of cardinality `d`, restriction to `τ` is a $\mathbb{Z}$-linear isomorphism
`(τ → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)`. -/
@[no_expose] noncomputable def vertexFaceEquiv {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)}
    (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {τ : Finset F} (hτ : τ ∈ P.geomNerve) (hτcard : τ.card = d) : (τ → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) :=
  LinearEquiv.ofBijective (Λ.faceRestrict (τ : Set F))
    (LinearMap.bijective_faceRestrict_of_exists_leftInverse
      (Fintype.equivOfCardEq (by simp [hτcard])) (hΛ τ (coe_mem_toFaceLowerSet_iff.mpr hτ)))

lemma vertexFaceEquiv_def {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)}
    (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {τ : Finset F} (hτ : τ ∈ P.geomNerve) (hτcard : τ.card = d) (u : τ → ℤ) :
    vertexFaceEquiv hΛ hτ hτcard u = Λ.faceRestrict (τ : Set F) u := by rfl

@[simp, grind =] lemma vertexFaceEquiv_apply {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)}
    (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {τ : Finset F} (hτ : τ ∈ P.geomNerve) (hτcard : τ.card = d) (u : τ → ℤ) :
    vertexFaceEquiv hΛ hτ hτcard u = Λ.faceRestrict (τ : Set F) u := by rfl

private lemma sum_sdiff_eq_sum_notMem {F M : Type*} [Fintype F] [DecidableEq F]
    [AddCommMonoid M] (τ : Finset F) (f : F → M) :
    ∑ g ∈ univ \ τ, f g = ∑ g : {g : F // g ∉ τ}, f g.1 :=
  sum_bij (fun g hg ↦ (⟨g, (mem_sdiff.mp hg).2⟩ : {g : F // g ∉ τ})) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun g _ ↦ ⟨g.1, mem_sdiff.mpr ⟨mem_univ _, g.2⟩, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)

/-- For any compact simple $H$-polytope `P`, unimodularly split characteristic map `Λ`, vertex
face `τ ∈ P.geomNerve` of size `d`, and commutative ring `R`, the facet variables outside `τ` form
a free $R$-module basis of `quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ R 1`. -/
@[no_expose] noncomputable def quasitoricH2BasisOfVertex {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)} (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {τ : Finset F} (hτ : τ ∈ P.geomNerve) (hτcard : τ.card = d) (R : Type*) [CommRing R] :
    Module.Basis {g : F // g ∉ τ} R (quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ R 1) := by
  classical
  let Lτ := vertexFaceEquiv hΛ hτ hτcard; let Bτ := Lτ.symm
  let M : τ → F → ℤ := fun a f ↦ Bτ (Λ (Pi.classicalSingle f 1)) a
  have hMa : ∀ a b : τ, M a b.1 = if a = b then 1 else 0 := fun a b ↦ by
    have hL : Λ (Pi.classicalSingle b.1 1) = Lτ (Pi.classicalSingle b 1) :=
      (LinearMap.faceRestrict_classicalSingle Λ (τ : Set F) b 1).symm
    simp only [M, hL, Bτ, LinearEquiv.symm_apply_apply]; by_cases hab : a = b <;> simp [hab]
  have hΛ_decomp : ∀ (f : F) (j : Fin d),
      Λ (Pi.classicalSingle f 1) j = ∑ a : τ, M a f * Λ (Pi.classicalSingle a.1 1) j := fun f j ↦ by
    have h2 := congrFun (Lτ.apply_symm_apply (Λ (Pi.classicalSingle f 1))) j
    change Λ.faceRestrict (τ : Set F) (Bτ (Λ (Pi.classicalSingle f 1))) j = _ at h2
    rw [LinearMap.faceRestrict_apply_eq_sum, Finset.sum_apply] at h2
    simpa [M, Pi.smul_apply, smul_eq_mul] using h2.symm
  let v : F → MvPolynomial {g : F // g ∉ τ} R := fun f ↦
    if hf : f ∈ τ then -∑ g : {g : F // g ∉ τ}, (M ⟨f, hf⟩ g.1 : R) • X g else X ⟨f, hf⟩
  have hv_hom : ∀ f : F, (v f).IsHomogeneous 1 := fun f ↦ by
    dsimp only [v]; split_ifs; · exact (isHomogeneous_sum_smul_X _).neg
    · exact isHomogeneous_X R _
  let elim : MvPolynomial F R →ₐ[R] MvPolynomial {g : F // g ∉ τ} R := aeval v
  have helim_lin : ∀ j : Fin d, elim (charLinearForm Λ R j) = 0 := fun j ↦ by
    change aeval v (charLinearForm Λ R j) = 0
    rw [aeval_charLinearForm, ← union_sdiff_of_subset (subset_univ τ), sum_union disjoint_sdiff,
      sum_sdiff_eq_sum_notMem]
    have h1 : ∑ f ∈ τ, (Λ (Pi.classicalSingle f 1) j : R) • v f =
        -∑ g : {g : F // g ∉ τ}, (Λ (Pi.classicalSingle g.1 1) j : R) • X g := by
      rw [← sum_coe_sort τ]
      have ht : ∀ a : τ, (Λ (Pi.classicalSingle a.1 1) j : R) • v a.1 = -∑ g : {g : F // g ∉ τ},
          ((M a g.1 * Λ (Pi.classicalSingle a.1 1) j : ℤ) : R) • X g := fun a ↦ by
        simp only [v, a.2, ↓reduceDIte, smul_neg, smul_sum, smul_smul, Int.cast_mul, mul_comm]
      simp_rw [ht, sum_neg_distrib]; congr 1; rw [sum_comm]
      exact sum_congr rfl fun g _ ↦ by rw [← sum_smul, ← Int.cast_sum, ← hΛ_decomp]
    have h2 : ∑ g : {g : F // g ∉ τ}, (Λ (Pi.classicalSingle g.1 1) j : R) • v g.1 =
        ∑ g : {g : F // g ∉ τ}, (Λ (Pi.classicalSingle g.1 1) j : R) • X g :=
      sum_congr rfl fun g _ ↦ by simp [v, g.2]
    rw [h1, h2, neg_add_cancel]
  have hvar_tau : ∀ a : τ, quasitoricCohomologyVar P.toFaceLowerSet Λ R a.1 =
      -∑ g : {g : F // g ∉ τ},
        (M a g.1 : R) • quasitoricCohomologyVar P.toFaceLowerSet Λ R g.1 := fun a ↦ by
    have h0 : ∑ j : Fin d, (Bτ (Pi.classicalSingle j 1) a : R) •
        quasitoricCohomologyMk P.toFaceLowerSet Λ R (charLinearForm Λ R j) = 0 :=
      sum_eq_zero fun j _ ↦ by rw [quasitoricCohomologyMk_charLinearForm_eq_zero, smul_zero]
    have hcomb : ∑ j : Fin d, (Bτ (Pi.classicalSingle j 1) a : R) •
        quasitoricCohomologyMk P.toFaceLowerSet Λ R (charLinearForm Λ R j) =
        ∑ f : F, (M a f : R) • quasitoricCohomologyVar P.toFaceLowerSet Λ R f := by
      simp_rw [charLinearForm_def, map_sum, map_smul, quasitoricCohomologyMk_X, smul_sum,
        smul_smul]; rw [sum_comm]; refine sum_congr rfl fun f _ ↦ ?_; rw [← sum_smul]; congr 1
      rw [show M a f = _ from linearEquiv_comp_apply_eq_sum Bτ Λ f a, Int.cast_sum]
      exact sum_congr rfl fun j _ ↦ (Int.cast_mul _ _).symm
    rw [hcomb, ← union_sdiff_of_subset (subset_univ τ), sum_union disjoint_sdiff,
      sum_sdiff_eq_sum_notMem] at h0
    have hτs : ∑ f ∈ τ, (M a f : R) • quasitoricCohomologyVar P.toFaceLowerSet Λ R f =
        quasitoricCohomologyVar P.toFaceLowerSet Λ R a.1 := by
      rw [← sum_coe_sort τ, sum_eq_single a]; · simp [hMa a a]
      · intro b _ hba; simp [hMa a b, hba.symm]
      · exact fun h ↦ (h (mem_univ _)).elim
    rw [hτs] at h0; exact eq_neg_of_add_eq_zero_left h0
  let gen : {g : F // g ∉ τ} → quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ R 1 := fun g ↦
    ⟨quasitoricCohomologyVar P.toFaceLowerSet Λ R g.1,
      quasitoricCohomologyVar_mem_quasitoricHomogeneousSubmodule_one _ _ _ g.1⟩
  have hli : LinearIndependent R gen := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmem : (∑ g : {g : F // g ∉ τ}, c g • X g.1) ∈
        quasitoricCohomologyIdeal P.toFaceLowerSet Λ R :=
      quasitoricCohomologyMk_eq_zero_iff.mp <| by
        rw [map_sum]; simpa [gen, map_smul, quasitoricCohomologyMk_X] using congrArg Subtype.val hc
    rw [quasitoricCohomologyIdeal_def, Submodule.mem_sup] at hmem
    obtain ⟨s, hs, l, hl, hsl⟩ := hmem
    have hl0 : elim l = 0 := map_eq_zero_of_mem_charLinearIdeal elim helim_lin hl
    have helim_lhs : elim (∑ g : {g : F // g ∉ τ}, c g • X g.1) =
        ∑ g : {g : F // g ∉ τ}, c g • X g := by
      rw [map_sum]; exact sum_congr rfl fun g _ ↦ by simp [elim, v, g.2]
    have hcomp0 : (∑ g : {g : F // g ∉ τ}, c g • (X g : MvPolynomial _ R)) = 0 := by
      calc _ = homogeneousComponent 1 (∑ g : {g : F // g ∉ τ}, c g • (X g : MvPolynomial _ R)) := by
              rw [homogeneousComponent_of_mem (isHomogeneous_sum_smul_X c)]; simp
        _ = homogeneousComponent 1 (elim s) := by rw [← helim_lhs, ← hsl, map_add, hl0, add_zero]
        _ = 0 := homogeneousComponent_one_aeval_eq_zero_of_mem_stanleyReisnerIdeal
              (empty_mem_toFaceLowerSet hP) (singleton_mem_toFaceLowerSet hP) hv_hom hs
    intro g; have h := congrArg
      (fun p : MvPolynomial {g : F // g ∉ τ} R ↦ p.coeff (Finsupp.single g 1)) hcomp0
    rwa [coeff_single_one_sum_smul_X, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h
  have hspan : ⊤ ≤ Submodule.span R (Set.range gen) := by
    intro x _; obtain ⟨p, hp, hpx⟩ := mem_quasitoricHomogeneousSubmodule_iff.mp x.2
    have hgen_all : ∀ f : F, (⟨quasitoricCohomologyVar P.toFaceLowerSet Λ R f,
        quasitoricCohomologyVar_mem_quasitoricHomogeneousSubmodule_one _ _ _ f⟩ :
        quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ R 1) ∈
        Submodule.span R (Set.range gen) := fun f ↦ by
      by_cases hf : f ∈ τ
      · have hmem : (-∑ g : {g : F // g ∉ τ}, (M ⟨f, hf⟩ g.1 : R) • gen g) ∈
            Submodule.span R (Set.range gen) :=
          Submodule.neg_mem _ (Submodule.sum_mem _ fun g _ ↦
            Submodule.smul_mem _ (M ⟨f, hf⟩ g.1 : R) (Submodule.subset_span ⟨g, rfl⟩))
        convert hmem using 1; ext1; simpa [gen] using hvar_tau ⟨f, hf⟩
      · exact Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩
    rw [show x = ∑ f : F, p.coeff (Finsupp.single f 1) •
        ⟨quasitoricCohomologyVar P.toFaceLowerSet Λ R f,
          quasitoricCohomologyVar_mem_quasitoricHomogeneousSubmodule_one _ _ _ f⟩ by
      ext1; rw [← hpx, isHomogeneous_one_eq_sum hp, map_sum]
      simp [map_smul, quasitoricCohomologyMk_X]]
    exact Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (hgen_all f)
  exact Module.Basis.mk hli hspan

@[simp, grind =] lemma quasitoricH2BasisOfVertex_apply {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)} (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {τ : Finset F} (hτ : τ ∈ P.geomNerve) (hτcard : τ.card = d)
    (R : Type*) [CommRing R] (g : {g : F // g ∉ τ}) :
    (quasitoricH2BasisOfVertex hP hΛ hτ hτcard R g :
        QuasitoricCohomologyRing P.toFaceLowerSet Λ R) =
      quasitoricCohomologyVar P.toFaceLowerSet Λ R g.1 := by simp [quasitoricH2BasisOfVertex]

end VertexH2Basis
end AlgebraicTopology
