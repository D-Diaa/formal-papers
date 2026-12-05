module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.Quotient

/-!
# Inner Conjugation and Free Homotopy Triviality on Milnor's Classifying Space

For every group $G$ and $g \in G$, inner conjugation $\mathrm{conj}(g) : x \mapsto g x g^{-1}$
induces a continuous self-map of `TauCeti.classifyingSpace G` freely homotopic to `id`, while
pointed homotopic to `id` relative to `{classifyingSpaceBasepoint G}` iff $g \in Z(G)$.

1. **Contiguous simplicial maps (`AreContiguous`, `contiguousHomotopy`)**: straight-line homotopies
   on weak realizations, disjoint-index `indexedJoinMap` contiguity, and `(φ, G, H)`-equivariance
   on `universalGSpace` (`contiguousHomotopy_smul`, `contiguousHomotopy_indexedJoinMap_smul`).
2. **Shifts and right multiplication**: left-$G$-equivariant `universalGSpaceEvenShift`,
   `universalGSpaceOddShift`, and `universalGSpaceRightMul`; `classifyingSpaceEvenShift` is a
   homotopy equivalence (`classifyingSpaceEvenShiftHomotopyEquiv`) with
   `(classifyingSpaceEvenShift G).comp (MulAut.conj g).toMonoidHom.classifyingSpaceMap ≃
   classifyingSpaceOddShift G`.
3. **Free vs. pointed homotopy and (co)homological triviality**: conjugation invariance on
   `classifyingSpace`, singular (co)homology, and group (co)homology with trivial coefficients;
   center characterization of pointed homotopy, non-contractibility of `classifyingSpace G`, and
   separation for every `g ≠ 1` in `Equiv.Perm (Fin 3)`.

## Main declarations

- `PreAbstractSimplicialComplex.SimplicialMap.AreContiguous`,
  `PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy`,
  `TauCeti.areContiguous_indexedJoinMap_of_forall_ne`, `TauCeti.contiguousHomotopy_smul`,
  `TauCeti.contiguousHomotopy_indexedJoinMap_smul`
- `TauCeti.universalGSpaceEvenShift`, `TauCeti.universalGSpaceOddShift`,
  `TauCeti.universalGSpaceRightMul`, `TauCeti.classifyingSpaceEvenShift`,
  `TauCeti.classifyingSpaceOddShift`, `TauCeti.isWeakHomotopyEquivalence_classifyingSpaceEvenShift`,
  `TauCeti.classifyingSpaceEvenShiftHomotopyEquiv`,
  `TauCeti.universalGSpaceEvenShiftRightMulHomotopy`,
  `TauCeti.classifyingSpaceEvenShiftConjHomotopy`
- `MonoidHom.homotopic_conj_classifyingSpaceMap_id`,
  `MonoidHom.homotopic_classifyingSpaceMap_of_forall_conj`,
  `MonoidHom.homotopic_classifyingSpaceMap_of_exists_conj`,
  `MonoidHom.homotopicRel_classifyingSpaceMap_iff`,
  `MonoidHom.homotopicRel_conj_classifyingSpaceMap_id_iff`,
  `MonoidHom.homologyMap_singularChains_conj_classifyingSpaceMap`,
  `MonoidHom.singularCohomologyMap_conj_classifyingSpaceMap`
- `groupHomology.map_conj_trivial_eq_id`, `groupHomology.map_trivial_eq_of_conj`,
  `groupCohomology.map_conj_trivial_eq_id`, `groupCohomology.map_trivial_eq_of_conj`
- `TauCeti.instNontrivialClassifyingSpace`, `TauCeti.not_contractibleSpace_classifyingSpace`,
  `Equiv.Perm.swap_zero_one_notMem_center_fin_three`,
  `TauCeti.homotopicRel_conj_classifyingSpaceMap_perm_fin_three_iff`,
  `TauCeti.homotopic_and_not_homotopicRel_conj_perm_fin_three_of_ne_one`,
  `TauCeti.homotopic_and_not_homotopicRel_conj_swap_perm_fin_three`
-/

public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory Set Topology
open scoped ContinuousMap

universe u v w z

/-! ### Part 1: Contiguous Simplicial Maps and Straight-Line Realization Homotopy -/


namespace PreAbstractSimplicialComplex.SimplicialMap


section Contiguous

variable {α β : Type*} [DecidableEq β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
/-- Two simplicial maps `f₀, f₁ : SimplicialMap K L` are **contiguous** when, for every face
`σ ∈ K`, the union `σ.image f₀ ∪ σ.image f₁` of their vertex images spans a face of `L`. -/
def AreContiguous (f₀ f₁ : SimplicialMap K L) : Prop :=
  ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f₀ ∪ σ.image f₁ ∈ L

/-- Defining expression for `AreContiguous`. -/
theorem areContiguous_def (f₀ f₁ : SimplicialMap K L) :
    f₀.AreContiguous f₁ = ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f₀ ∪ σ.image f₁ ∈ L := (rfl)

/-- Characterization of `PreAbstractSimplicialComplex.SimplicialMap.AreContiguous` in terms of
unions of face images. -/
@[simp, grind =] theorem areContiguous_iff {f₀ f₁ : SimplicialMap K L} :
    f₀.AreContiguous f₁ ↔ ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f₀ ∪ σ.image f₁ ∈ L := Iff.rfl

/-- Every simplicial map is contiguous to itself. -/
@[refl] theorem AreContiguous.refl (f : SimplicialMap K L) : f.AreContiguous f := fun σ hσ ↦ by
  rw [Finset.union_idempotent]; exact f.map_face hσ

/-- Equal simplicial maps are contiguous. -/
theorem AreContiguous.of_eq {f₀ f₁ : SimplicialMap K L} (h : f₀ = f₁) : f₀.AreContiguous f₁ :=
  h ▸ .refl f₀

/-- Contiguity of simplicial maps is symmetric. -/
@[symm] theorem AreContiguous.symm {f₀ f₁ : SimplicialMap K L} (h : f₀.AreContiguous f₁) :
    f₁.AreContiguous f₀ := fun σ hσ ↦ by rw [Finset.union_comm]; exact h hσ

/-- Symmetry of contiguity as an equivalence. -/
theorem areContiguous_comm {f₀ f₁ : SimplicialMap K L} :
    f₀.AreContiguous f₁ ↔ f₁.AreContiguous f₀ := ⟨AreContiguous.symm, AreContiguous.symm⟩

/-- Postcomposing contiguous simplicial maps with a simplicial map preserves contiguity. -/
theorem AreContiguous.comp_left {γ : Type*} [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    (g : SimplicialMap L P) {f₀ f₁ : SimplicialMap K L} (h : f₀.AreContiguous f₁) :
    (g.comp f₀).AreContiguous (g.comp f₁) := fun σ hσ ↦ by
  rw [coe_comp, coe_comp, ← Finset.image_image, ← Finset.image_image, ← Finset.image_union]
  exact g.map_face (h hσ)

/-- Precomposing contiguous simplicial maps with a simplicial map preserves contiguity. -/
theorem AreContiguous.comp_right [DecidableEq α] {γ : Type*} {M : PreAbstractSimplicialComplex γ}
    {f₀ f₁ : SimplicialMap K L} (h : f₀.AreContiguous f₁) (k : SimplicialMap M K) :
    (f₀.comp k).AreContiguous (f₁.comp k) := fun σ hσ ↦ by
  rw [coe_comp, coe_comp, ← Finset.image_image, ← Finset.image_image]; exact h (k.map_face hσ)

/-- Restricting the domain of contiguous simplicial maps to a subcomplex preserves contiguity. -/
theorem AreContiguous.domainRestrict {K' : PreAbstractSimplicialComplex α}
    {f₀ f₁ : SimplicialMap K L} (h : f₀.AreContiguous f₁) (hK : K' ≤ K) :
    (f₀.domainRestrict hK).AreContiguous (f₁.domainRestrict hK) := fun _ hσ ↦ by
  rw [coe_domainRestrict, coe_domainRestrict]; exact h (hK hσ)

/-- Extending the codomain of contiguous simplicial maps to a supercomplex preserves contiguity. -/
theorem AreContiguous.codomainExtend {L' : PreAbstractSimplicialComplex β}
    {f₀ f₁ : SimplicialMap K L} (h : f₀.AreContiguous f₁) (hL : L ≤ L') :
    (f₀.codomainExtend hL).AreContiguous (f₁.codomainExtend hL) := fun _ hσ ↦ by
  rw [coe_codomainExtend, coe_codomainExtend]; exact hL (h hσ)
end Contiguous

section RealizationHomotopy

variable {α β : Type*} [DecidableEq β]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
private def contiguousSimplexHomotopy {σ : Finset α}
    (f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (p : unitInterval × StandardSimplex σ) : StandardSimplex (σ.image f₀ ∪ σ.image f₁) :=
  ⟨(1 - (p.1 : ℝ)) • (StandardSimplex.map p.2 f₀).1 + (p.1 : ℝ) • (StandardSimplex.map p.2 f₁).1,
    by
      classical
      have h₀ : (StandardSimplex.map p.2 f₀ : β →₀ ℝ) ∈
          convexHull ℝ ((fun b ↦ Finsupp.single b (1 : ℝ)) '' (σ.image f₀ : Set β)) := by
        simpa only [Finset.coe_image] using (StandardSimplex.map p.2 f₀).2
      have h₁ : (StandardSimplex.map p.2 f₁ : β →₀ ℝ) ∈
          convexHull ℝ ((fun b ↦ Finsupp.single b (1 : ℝ)) '' (σ.image f₁ : Set β)) := by
        simpa only [Finset.coe_image] using (StandardSimplex.map p.2 f₁).2
      simpa only [Finset.coe_image] using convex_convexHull ℝ _
        (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) h₀)
        (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) h₁)
        (unitInterval.one_sub_nonneg p.1) (unitInterval.nonneg p.1) (sub_add_cancel 1 (p.1 : ℝ))⟩

private theorem continuous_contiguousSimplexHomotopy {σ : Finset α}
    (f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    Continuous (contiguousSimplexHomotopy f₀ f₁ (σ := σ)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun b ↦ ?_)
  have hcdom₀ : Continuous fun z : StandardSimplex (σ.image f₀) ↦ (z.1 : β → ℝ) :=
    continuous_induced_dom
  have hcdom₁ : Continuous fun z : StandardSimplex (σ.image f₁) ↦ (z.1 : β → ℝ) :=
    continuous_induced_dom
  have hc₀ : Continuous fun p : unitInterval × StandardSimplex σ ↦
      (StandardSimplex.map p.2 f₀).1 b :=
    ((continuous_apply b).comp hcdom₀).comp
      ((StandardSimplex.continuous_map f₀).comp continuous_snd)
  have hc₁ : Continuous fun p : unitInterval × StandardSimplex σ ↦
      (StandardSimplex.map p.2 f₁).1 b :=
    ((continuous_apply b).comp hcdom₁).comp
      ((StandardSimplex.continuous_map f₁).comp continuous_snd)
  have ht : Continuous fun p : unitInterval × StandardSimplex σ ↦ (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hlin : Continuous fun p : unitInterval × StandardSimplex σ ↦
      (1 - (p.1 : ℝ)) * (StandardSimplex.map p.2 f₀).1 b +
        (p.1 : ℝ) * (StandardSimplex.map p.2 f₁).1 b := by fun_prop
  exact hlin.congr fun p ↦ by simp [contiguousSimplexHomotopy]

private theorem convexComb_realizationMap_mem_space
    {f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f₀.AreContiguous f₁) (t : unitInterval) (x : K.Realization) :
    (1 - (t : ℝ)) • (f₀.realizationMap x).1 + (t : ℝ) • (f₁.realizationMap x).1 ∈
      (L.standardGeometricComplex).space := by
  have hm := (faceInclusion L ⟨(carrier K x).1.image f₀ ∪ (carrier K x).1.image f₁,
    h (carrier K x).2⟩
    (contiguousSimplexHomotopy f₀ f₁ (t, ⟨x.1, mem_convexHull_carrier K x⟩))).2
  simpa [contiguousSimplexHomotopy] using hm

/-- The straight-line homotopy `(t, x) ↦ (1 - t) • f₀(x) + t • f₁(x)` between the geometric
realizations of two contiguous simplicial maps `f₀, f₁ : K → L`. Joint continuity in the weak
realization topology follows from `AbstractSimplicialComplex.continuous_prod_iff_faceInclusion`. -/
def contiguousHomotopy
    {f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f₀.AreContiguous f₁) : f₀.realizationMap.Homotopy f₁.realizationMap where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (f₀.realizationMap p.2).1 + (p.1 : ℝ) • (f₁.realizationMap p.2).1,
    convexComb_realizationMap_mem_space h p.1 p.2⟩
  continuous_toFun := continuous_prod_iff_faceInclusion.mpr fun σ ↦
    ((continuous_faceInclusion L ⟨σ.1.image f₀ ∪ σ.1.image f₁, h σ.2⟩).comp
      (continuous_contiguousSimplexHomotopy f₀ f₁)).congr fun p ↦
        Subtype.ext (by simp [contiguousSimplexHomotopy])
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

/-- Defining barycentric coordinate formula for `contiguousHomotopy`. -/
theorem contiguousHomotopy_def
    {f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f₀.AreContiguous f₁) (t : unitInterval) (x : K.Realization) :
    (contiguousHomotopy h (t, x)).1 =
      (1 - (t : ℝ)) • (f₀.realizationMap x).1 + (t : ℝ) • (f₁.realizationMap x).1 := (rfl)

/-- Underlying finitely supported barycentric function of `contiguousHomotopy`. -/
@[simp, grind =] theorem contiguousHomotopy_val
    {f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f₀.AreContiguous f₁) (t : unitInterval) (x : K.Realization) :
    (contiguousHomotopy h (t, x) : β →₀ ℝ) =
      (1 - (t : ℝ)) • (f₀.realizationMap x).1 + (t : ℝ) • (f₁.realizationMap x).1 := (rfl)

/-- Coordinatewise barycentric formula for `contiguousHomotopy` at vertex `b : β`. -/
@[grind =] theorem contiguousHomotopy_apply_val_apply
    {f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f₀.AreContiguous f₁) (t : unitInterval) (x : K.Realization) (b : β) :
    (contiguousHomotopy h (t, x)).1 b =
      (1 - (t : ℝ)) * (f₀.realizationMap x).1 b + (t : ℝ) * (f₁.realizationMap x).1 b := by
  rw [contiguousHomotopy_val, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul]

/-- `contiguousHomotopy` fixes every point `x` where `f₀.realizationMap x = f₁.realizationMap x`. -/
theorem contiguousHomotopy_apply_of_realizationMap_eq
    {f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f₀.AreContiguous f₁) (t : unitInterval) {x : K.Realization}
    (hx : f₀.realizationMap x = f₁.realizationMap x) :
    contiguousHomotopy h (t, x) = f₀.realizationMap x := by
  apply Subtype.ext; rw [contiguousHomotopy_val, hx, ← add_smul, sub_add_cancel, one_smul]

/-- Contiguous simplicial maps induce homotopic continuous maps on geometric realizations. -/
theorem AreContiguous.homotopic
    {f₀ f₁ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f₀.AreContiguous f₁) : f₀.realizationMap.Homotopic f₁.realizationMap :=
  ⟨contiguousHomotopy h⟩

/-- Positive non-vacuity witness on `Fin 2`: distinct simplicial maps into `(⊤ : _)` are
contiguous. -/
theorem exists_areContiguous_ne_fin_two :
    ∃ f₀ f₁ : SimplicialMap
        (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex
        (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex,
      f₀ ≠ f₁ ∧ f₀.AreContiguous f₁ := by
  let K := (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex
  let f₁ : SimplicialMap K K := ⟨Equiv.swap 0 1, fun σ hσ ↦
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      ((TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hσ).image _)⟩
  refine ⟨.id K, f₁, fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [f₁] at h0, fun σ hσ ↦ ?_⟩
  exact TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (((TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hσ).image _).mono Finset.subset_union_left)

/-- Negative non-vacuity witness on `Fin 2`: `id` and `swap 0 1` on `(⊥ : _)` are not contiguous. -/
theorem exists_not_areContiguous_fin_two :
    ∃ f₀ f₁ : SimplicialMap
        (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex
        (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex,
      ¬ f₀.AreContiguous f₁ := by
  let K := (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex
  let f₁ : SimplicialMap K K := ⟨Equiv.swap 0 1, fun σ hσ ↦ by
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨Equiv.swap 0 1 v, by simp⟩⟩
  refine ⟨.id K, f₁, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp
    (h ((⊥ : AbstractSimplicialComplex (Fin 2)).singleton_mem 0))
  have h0 : (0 : Fin 2) ∈
      ({0} : Finset (Fin 2)).image (SimplicialMap.id K) ∪ ({0} : Finset (Fin 2)).image f₁ := by simp
  have h1 : (1 : Fin 2) ∈
      ({0} : Finset (Fin 2)).image (SimplicialMap.id K) ∪ ({0} : Finset (Fin 2)).image f₁ := by
    simp [f₁]
  rw [hv, Finset.mem_singleton] at h0 h1; exact zero_ne_one (h0.trans h1.symm)
end RealizationHomotopy
end PreAbstractSimplicialComplex.SimplicialMap

/-! ### Part 2: Disjoint-Index Indexed-Join Contiguity, Shifts, and Right Multiplication -/


namespace TauCeti


section IndexedJoinContiguous


attribute [local instance] Classical.decEq
/-- Two `indexedJoinMap` simplicial maps `indexedJoin A → indexedJoin B` whose index maps `e₀, e₁`
have disjoint images (`∀ i j, e₀ i ≠ e₁ j`) are contiguous. -/
theorem areContiguous_indexedJoinMap_of_forall_ne {ι : Type u} {κ : Type v}
    {A : ι → Type w} {B : κ → Type z}
    (e₀ : ι → κ) (he₀ : Function.Injective e₀) (f₀ : ∀ i, A i → B (e₀ i))
    (e₁ : ι → κ) (he₁ : Function.Injective e₁) (f₁ : ∀ i, A i → B (e₁ i))
    (hne : ∀ i j, e₀ i ≠ e₁ j) :
    (indexedJoinMap e₀ he₀ f₀).AreContiguous (indexedJoinMap e₁ he₁ f₁) := by
  intro σ hσ
  rw [mem_toPreAbstractSimplicialComplex, mem_indexedJoin_iff] at hσ ⊢
  refine ⟨(hσ.1.image _).mono Finset.subset_union_left, fun v hv w hw hvw ↦ ?_⟩
  rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe] at hv hw
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    rw [indexedJoinMap_apply, indexedJoinMap_apply] at hvw
    exact congrArg _ (hσ.2 hv' hw' (he₀ hvw))
  · obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp hw
    rw [indexedJoinMap_apply, indexedJoinMap_apply] at hvw; exact absurd hvw (hne v'.1 w'.1)
  · obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp hw
    rw [indexedJoinMap_apply, indexedJoinMap_apply] at hvw; exact absurd hvw.symm (hne w'.1 v'.1)
  · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    rw [indexedJoinMap_apply, indexedJoinMap_apply] at hvw
    exact congrArg _ (hσ.2 hv' hw' (he₁ hvw))
end IndexedJoinContiguous

section EquivariantContiguousHomotopy

/-- If two contiguous simplicial maps `Φ₀, Φ₁` between countable joins `J(G) → J(H)` have
`(φ, G, H)`-equivariant geometric realizations along `φ : G →* H`, then their straight-line
homotopy `contiguousHomotopy` is `(φ, G, H)`-equivariant at every time `t : unitInterval`. -/
theorem contiguousHomotopy_smul {G : Type u} {H : Type v} [Group G] [Group H]
    [DecidableEq (Σ _ : ℕ, H)]
    {Φ₀ Φ₁ : PreAbstractSimplicialComplex.SimplicialMap
      (indexedJoin fun _ : ℕ ↦ G).toPreAbstractSimplicialComplex
      (indexedJoin fun _ : ℕ ↦ H).toPreAbstractSimplicialComplex}
    (hcont : Φ₀.AreContiguous Φ₁) (φ : G →* H)
    (h₀ : ∀ (k : G) (x : universalGSpace G),
      Φ₀.realizationMap (k • x) = φ k • Φ₀.realizationMap x)
    (h₁ : ∀ (k : G) (x : universalGSpace G),
      Φ₁.realizationMap (k • x) = φ k • Φ₁.realizationMap x)
    (t : unitInterval) (k : G) (x : universalGSpace G) :
    PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy hcont (t, k • x) =
      φ k • PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy hcont (t, x) := by
  apply Subtype.ext; ext v
  rw [PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy_apply_val_apply, h₀, h₁,
    universalGSpace_smul_apply, universalGSpace_smul_apply, universalGSpace_smul_apply,
    PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy_apply_val_apply]

/-- Disjoint-index `indexedJoinMap` simplicial maps `J(G) → J(H)` with `(φ, G, H)`-equivariant
label families `β₀, β₁` induce a `(φ, G, H)`-equivariant straight-line `contiguousHomotopy`. -/
theorem contiguousHomotopy_indexedJoinMap_smul {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (α₀ : ℕ → ℕ) (hα₀ : Function.Injective α₀) (β₀ : ℕ → G → H)
    (α₁ : ℕ → ℕ) (hα₁ : Function.Injective α₁) (β₁ : ℕ → G → H)
    (hne : ∀ i j, α₀ i ≠ α₁ j)
    (hβ₀ : ∀ i (k h : G), β₀ i (k * h) = φ k * β₀ i h)
    (hβ₁ : ∀ i (k h : G), β₁ i (k * h) = φ k * β₁ i h)
    (t : unitInterval) (k : G) (x : universalGSpace G) :
    (let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq H := Classical.decEq H
     PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy
       (areContiguous_indexedJoinMap_of_forall_ne (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ H)
         α₀ hα₀ β₀ α₁ hα₁ β₁ hne) (t, k • x)) =
      φ k • (let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq H := Classical.decEq H
        PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy
          (areContiguous_indexedJoinMap_of_forall_ne (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ H)
            α₀ hα₀ β₀ α₁ hα₁ β₁ hne) (t, x)) := by
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq H := Classical.decEq H
  refine contiguousHomotopy_smul _ φ (fun k x ↦ Subtype.ext ?_) (fun k x ↦ Subtype.ext ?_) t k x
  · rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, universalGSpace_smul_val,
      universalGSpace_smul_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · x.1) (funext fun v ↦ by simp [hβ₀])
  · rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, universalGSpace_smul_val,
      universalGSpace_smul_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · x.1) (funext fun v ↦ by simp [hβ₁])
end EquivariantContiguousHomotopy

section UniversalGSpaceMaps

/-- The even-index shift continuous map on `universalGSpace G`, sending vertex `⟨i, h⟩` to
`⟨2 * i, h⟩`. -/
def universalGSpaceEvenShift (G : Type u) : C(universalGSpace G, universalGSpace G) :=
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
    (fun i ↦ 2 * i) (mul_right_injective₀ two_ne_zero) (fun _ h ↦ h)).realizationMap

/-- Defining expression for `universalGSpaceEvenShift`. -/
theorem universalGSpaceEvenShift_def (G : Type u) : universalGSpaceEvenShift G =
    let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
    (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
      (fun i ↦ 2 * i) (mul_right_injective₀ two_ne_zero) (fun _ h ↦ h)).realizationMap := (rfl)

/-- Barycentric coordinate pushforward under `TauCeti.universalGSpaceEvenShift`. -/
@[simp, grind =] theorem universalGSpaceEvenShift_val {G : Type u} (x : universalGSpace G) :
    (universalGSpaceEvenShift G x : (Σ _ : ℕ, G) →₀ ℝ) =
      Finsupp.mapDomain (fun v : Σ _ : ℕ, G ↦ (⟨2 * v.1, v.2⟩ : Σ _ : ℕ, G)) x.1 := by
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x).trans
    (congrArg (Finsupp.mapDomain · x.1) (funext (indexedJoinMap_apply _ _ _)))

/-- `TauCeti.universalGSpaceEvenShift` sends vertex `v` to the even-indexed vertex
`⟨2 * v.1, v.2⟩`. -/
@[simp, grind =] theorem universalGSpaceEvenShift_vertex {G : Type u} (v : Σ _ : ℕ, G) :
    universalGSpaceEvenShift G ((indexedJoin fun _ : ℕ ↦ G).vertex v) =
      (indexedJoin fun _ : ℕ ↦ G).vertex ⟨2 * v.1, v.2⟩ := Subtype.ext <| by
  rw [universalGSpaceEvenShift_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- `TauCeti.universalGSpaceEvenShift` fixes `TauCeti.universalGSpaceBasepoint G`. -/
@[simp, grind =] theorem universalGSpaceEvenShift_basepoint (G : Type u) [One G] :
    universalGSpaceEvenShift G (universalGSpaceBasepoint G) = universalGSpaceBasepoint G :=
  Subtype.ext <| by
    rw [universalGSpaceEvenShift_val, universalGSpaceBasepoint_val, Finsupp.mapDomain_single,
      Nat.mul_zero]

/-- `TauCeti.universalGSpaceEvenShift` is left `G`-equivariant. -/
@[simp, grind =] theorem universalGSpaceEvenShift_smul {G : Type u} [Group G] (k : G)
    (x : universalGSpace G) :
    universalGSpaceEvenShift G (k • x) = k • universalGSpaceEvenShift G x := Subtype.ext <| by
  rw [universalGSpaceEvenShift_val, universalGSpace_smul_val, universalGSpace_smul_val,
    universalGSpaceEvenShift_val, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

/-- `universalGSpaceEvenShift` is injective. -/
theorem universalGSpaceEvenShift_injective (G : Type u) :
    Function.Injective (universalGSpaceEvenShift G) := fun x y hxy ↦ Subtype.ext <|
  Finsupp.mapDomain_injective (f := fun v : Σ _ : ℕ, G ↦ (⟨2 * v.1, v.2⟩ : Σ _ : ℕ, G))
    (fun ⟨i, _⟩ ⟨j, _⟩ h ↦ by
      cases mul_right_injective₀ two_ne_zero (congrArg Sigma.fst h); simpa using h)
    (by simpa only [universalGSpaceEvenShift_val] using congrArg Subtype.val hxy)

/-- The odd-index shift continuous map on `universalGSpace G`, sending vertex `⟨i, h⟩` to
`⟨2 * i + 1, h⟩`. -/
def universalGSpaceOddShift (G : Type u) : C(universalGSpace G, universalGSpace G) :=
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G) (fun i ↦ 2 * i + 1)
    (fun _ _ hij ↦ mul_right_injective₀ two_ne_zero (Nat.add_right_cancel hij))
    (fun _ h ↦ h)).realizationMap

/-- Defining expression for `universalGSpaceOddShift`. -/
theorem universalGSpaceOddShift_def (G : Type u) : universalGSpaceOddShift G =
    let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
    (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G) (fun i ↦ 2 * i + 1)
      (fun _ _ hij ↦ mul_right_injective₀ two_ne_zero (Nat.add_right_cancel hij))
      (fun _ h ↦ h)).realizationMap := (rfl)

/-- Barycentric coordinate pushforward under `TauCeti.universalGSpaceOddShift`. -/
@[simp, grind =] theorem universalGSpaceOddShift_val {G : Type u} (x : universalGSpace G) :
    (universalGSpaceOddShift G x : (Σ _ : ℕ, G) →₀ ℝ) =
      Finsupp.mapDomain (fun v : Σ _ : ℕ, G ↦ (⟨2 * v.1 + 1, v.2⟩ : Σ _ : ℕ, G)) x.1 := by
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x).trans
    (congrArg (Finsupp.mapDomain · x.1) (funext (indexedJoinMap_apply _ _ _)))

/-- `TauCeti.universalGSpaceOddShift` sends vertex `v` to the odd-indexed vertex
`⟨2 * v.1 + 1, v.2⟩`. -/
@[simp, grind =] theorem universalGSpaceOddShift_vertex {G : Type u} (v : Σ _ : ℕ, G) :
    universalGSpaceOddShift G ((indexedJoin fun _ : ℕ ↦ G).vertex v) =
      (indexedJoin fun _ : ℕ ↦ G).vertex ⟨2 * v.1 + 1, v.2⟩ := Subtype.ext <| by
  rw [universalGSpaceOddShift_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- `TauCeti.universalGSpaceOddShift` is left `G`-equivariant. -/
@[simp, grind =] theorem universalGSpaceOddShift_smul {G : Type u} [Group G] (k : G)
    (x : universalGSpace G) :
    universalGSpaceOddShift G (k • x) = k • universalGSpaceOddShift G x := Subtype.ext <| by
  rw [universalGSpaceOddShift_val, universalGSpace_smul_val, universalGSpace_smul_val,
    universalGSpaceOddShift_val, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

/-- `universalGSpaceOddShift` is injective. -/
theorem universalGSpaceOddShift_injective (G : Type u) :
    Function.Injective (universalGSpaceOddShift G) := fun x y hxy ↦ Subtype.ext <|
  Finsupp.mapDomain_injective (f := fun v : Σ _ : ℕ, G ↦ (⟨2 * v.1 + 1, v.2⟩ : Σ _ : ℕ, G))
    (fun ⟨i, _⟩ ⟨j, _⟩ h ↦ by
      cases mul_right_injective₀ two_ne_zero (Nat.add_right_cancel (congrArg Sigma.fst h))
      simpa using h)
    (by simpa only [universalGSpaceOddShift_val] using congrArg Subtype.val hxy)

/-- Right multiplication by `g⁻¹` on the vertex labels of `universalGSpace G`, sending each vertex
`⟨i, h⟩` to `⟨i, h * g⁻¹⟩`; strictly left `G`-equivariant by associativity of multiplication. -/
def universalGSpaceRightMul {G : Type u} [Group G] (g : G) :
    C(universalGSpace G, universalGSpace G) :=
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
    id Function.injective_id (fun _ h ↦ h * g⁻¹)).realizationMap

/-- Defining expression for `universalGSpaceRightMul`. -/
theorem universalGSpaceRightMul_def {G : Type u} [Group G] (g : G) : universalGSpaceRightMul g =
    let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
    (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
      id Function.injective_id (fun _ h ↦ h * g⁻¹)).realizationMap := (rfl)

/-- Barycentric coordinate pushforward under `universalGSpaceRightMul g`. -/
theorem universalGSpaceRightMul_val {G : Type u} [Group G] (g : G) (x : universalGSpace G) :
    (universalGSpaceRightMul g x : (Σ _ : ℕ, G) →₀ ℝ) =
      Finsupp.mapDomain (fun v : Σ _ : ℕ, G ↦ (⟨v.1, v.2 * g⁻¹⟩ : Σ _ : ℕ, G)) x.1 := by
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x).trans
    (congrArg (Finsupp.mapDomain · x.1) (funext (indexedJoinMap_apply _ _ _)))

/-- Coordinatewise barycentric formula for `TauCeti.universalGSpaceRightMul g`. -/
@[simp, grind =] theorem universalGSpaceRightMul_apply {G : Type u} [Group G] (g : G)
    (x : universalGSpace G) (v : Σ _ : ℕ, G) :
    (universalGSpaceRightMul g x).1 v = x.1 ⟨v.1, v.2 * g⟩ := by
  have hinj : Function.Injective fun w : Σ _ : ℕ, G ↦ (⟨w.1, w.2 * g⁻¹⟩ : Σ _ : ℕ, G) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h; simpa using h
  rw [universalGSpaceRightMul_val]
  simpa [mul_assoc] using Finsupp.mapDomain_apply_of_injective hinj x.1 ⟨v.1, v.2 * g⟩

/-- `TauCeti.universalGSpaceRightMul g` sends vertex `v` to `⟨v.1, v.2 * g⁻¹⟩`. -/
@[simp, grind =] theorem universalGSpaceRightMul_vertex {G : Type u} [Group G] (g : G)
    (v : Σ _ : ℕ, G) :
    universalGSpaceRightMul g ((indexedJoin fun _ : ℕ ↦ G).vertex v) =
      (indexedJoin fun _ : ℕ ↦ G).vertex ⟨v.1, v.2 * g⁻¹⟩ := Subtype.ext <| by
  rw [universalGSpaceRightMul_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- `universalGSpaceRightMul g` carries the base point `⟨0, 1⟩` to `⟨0, g⁻¹⟩`. -/
theorem universalGSpaceRightMul_basepoint {G : Type u} [Group G] (g : G) :
    universalGSpaceRightMul g (universalGSpaceBasepoint G) =
      (indexedJoin fun _ : ℕ ↦ G).vertex ⟨0, g⁻¹⟩ := Subtype.ext <| by
  rw [universalGSpaceRightMul_val, universalGSpaceBasepoint_val, vertex_val,
    Finsupp.mapDomain_single, one_mul]

/-- `TauCeti.universalGSpaceRightMul g` is left `G`-equivariant. -/
@[simp, grind =] theorem universalGSpaceRightMul_smul {G : Type u} [Group G] (g k : G)
    (x : universalGSpace G) :
    universalGSpaceRightMul g (k • x) = k • universalGSpaceRightMul g x :=
  Subtype.ext <| Finsupp.ext fun v ↦ by simp [mul_assoc]

/-- Right-label translation by `1 : G` is the identity map on `universalGSpace G`. -/
@[simp, grind =] theorem universalGSpaceRightMul_one (G : Type u) [Group G] :
    universalGSpaceRightMul (1 : G) = ContinuousMap.id (universalGSpace G) := by
  ext x : 1; exact Subtype.ext (Finsupp.ext fun v ↦ by simp)

/-- Right-label translation respects group multiplication: `R_{g₁ * g₂} = R_{g₁} ∘ R_{g₂}`. -/
@[simp, grind =] theorem universalGSpaceRightMul_mul {G : Type u} [Group G] (g₁ g₂ : G) :
    universalGSpaceRightMul (g₁ * g₂) =
      (universalGSpaceRightMul g₁).comp (universalGSpaceRightMul g₂) := by
  ext x : 1; exact Subtype.ext (Finsupp.ext fun v ↦ by simp [mul_assoc])

/-- On `universalGSpace G`, `(MulAut.conj g).toMonoidHom.universalGSpaceMap` equals right
translation `universalGSpaceRightMul g` followed by left translation by `g`. -/
theorem conj_universalGSpaceMap_apply {G : Type u} [Group G] (g : G) (x : universalGSpace G) :
    (MulAut.conj g).toMonoidHom.universalGSpaceMap x = g • universalGSpaceRightMul g x := by
  apply Subtype.ext
  rw [MonoidHom.universalGSpaceMap_val, universalGSpace_smul_val, universalGSpaceRightMul_val,
    ← Finsupp.mapDomain_comp]
  congr 1; funext v; simp [MulAut.conj_apply, mul_assoc]
end UniversalGSpaceMaps

/-! ### Part 3: Orbit-Space Descent, Homotopy Equivalence of Even Shift, and Equivariant Homotopy -/


section ClassifyingSpaceShifts

variable {G : Type u} [Group G]
variable (G) in
/-- Descent of `universalGSpaceEvenShift G` to Milnor's classifying space `classifyingSpace G`. -/
def classifyingSpaceEvenShift : C(classifyingSpace G, classifyingSpace G) :=
  classifyingSpaceLift
    ((⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :
      C(universalGSpace G, classifyingSpace G)).comp (universalGSpaceEvenShift G))
    fun k x ↦ by simp

variable (G) in
/-- Defining expression for `classifyingSpaceEvenShift`. -/
theorem classifyingSpaceEvenShift_def : classifyingSpaceEvenShift G =
    classifyingSpaceLift
      ((⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :
        C(universalGSpace G, classifyingSpace G)).comp (universalGSpaceEvenShift G))
      (fun k x ↦ by simp) := (rfl)

/-- `TauCeti.classifyingSpaceEvenShift` intertwines `TauCeti.classifyingSpaceProj` with
`TauCeti.universalGSpaceEvenShift`. -/
@[simp, grind =] theorem classifyingSpaceEvenShift_proj (x : universalGSpace G) :
    classifyingSpaceEvenShift G (classifyingSpaceProj G x) =
      classifyingSpaceProj G (universalGSpaceEvenShift G x) := classifyingSpaceLift_apply _ _ x

variable (G) in
/-- `TauCeti.classifyingSpaceEvenShift` fixes `TauCeti.classifyingSpaceBasepoint G`. -/
@[simp, grind =] theorem classifyingSpaceEvenShift_basepoint :
    classifyingSpaceEvenShift G (classifyingSpaceBasepoint G) = classifyingSpaceBasepoint G := by
  simpa only [classifyingSpaceProj_universalGSpaceBasepoint, universalGSpaceEvenShift_basepoint]
    using classifyingSpaceEvenShift_proj (universalGSpaceBasepoint G)

variable (G) in
/-- Descent of `universalGSpaceOddShift G` to Milnor's classifying space `classifyingSpace G`. -/
def classifyingSpaceOddShift : C(classifyingSpace G, classifyingSpace G) :=
  classifyingSpaceLift
    ((⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :
      C(universalGSpace G, classifyingSpace G)).comp (universalGSpaceOddShift G))
    fun k x ↦ by simp

variable (G) in
/-- Defining expression for `classifyingSpaceOddShift`. -/
theorem classifyingSpaceOddShift_def : classifyingSpaceOddShift G =
    classifyingSpaceLift
      ((⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :
        C(universalGSpace G, classifyingSpace G)).comp (universalGSpaceOddShift G))
      (fun k x ↦ by simp) := (rfl)

/-- `TauCeti.classifyingSpaceOddShift` intertwines `TauCeti.classifyingSpaceProj` with
`TauCeti.universalGSpaceOddShift`. -/
@[simp, grind =] theorem classifyingSpaceOddShift_proj (x : universalGSpace G) :
    classifyingSpaceOddShift G (classifyingSpaceProj G x) =
      classifyingSpaceProj G (universalGSpaceOddShift G x) := classifyingSpaceLift_apply _ _ x

/-- Projecting `TauCeti.universalGSpaceRightMul g x` to `classifyingSpace G` yields the inner
conjugation map applied to `classifyingSpaceProj G x`. -/
@[simp, grind =] theorem classifyingSpaceProj_universalGSpaceRightMul (g : G)
    (x : universalGSpace G) :
    classifyingSpaceProj G (universalGSpaceRightMul g x) =
      (MulAut.conj g).toMonoidHom.classifyingSpaceMap (classifyingSpaceProj G x) := by
  rw [MonoidHom.classifyingSpaceMap_proj, conj_universalGSpaceMap_apply, classifyingSpaceProj_smul]

/-- Descending `classifyingSpaceProj G ∘ universalGSpaceRightMul g` via `classifyingSpaceLift`
recovers `(MulAut.conj g).toMonoidHom.classifyingSpaceMap` strictly. -/
theorem classifyingSpaceLift_comp_universalGSpaceRightMul (g : G) :
    classifyingSpaceLift
        ((⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :
          C(universalGSpace G, classifyingSpace G)).comp (universalGSpaceRightMul g))
        (fun k x ↦ by simp) =
      (MulAut.conj g).toMonoidHom.classifyingSpaceMap :=
  classifyingSpace_continuousMap_ext fun x ↦ by simp

/-- `classifyingSpaceEvenShift G` acts as the identity on every loop class under
`classifyingSpaceFundamentalGroupMulEquiv G`. -/
theorem classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_evenShift
    (γ : FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    classifyingSpaceFundamentalGroupMulEquiv G
        (FundamentalGroup.mapOfEq (classifyingSpaceEvenShift G)
          (classifyingSpaceEvenShift_basepoint G) γ) =
      classifyingSpaceFundamentalGroupMulEquiv G γ := by
  rw [classifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff,
    IsCoveringMap.coe_monodromy_mapOfEq
      (isQuotientCoveringMap_classifyingSpaceProj G).isCoveringMap
      (isQuotientCoveringMap_classifyingSpaceProj G).isCoveringMap
      (g := universalGSpaceEvenShift G)
      (funext fun x ↦ (classifyingSpaceEvenShift_proj x).symm) _ γ
      ⟨universalGSpaceBasepoint G, classifyingSpaceProj_universalGSpaceBasepoint G⟩ _
      (universalGSpaceEvenShift_basepoint G),
    classifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff.mp rfl,
    universalGSpaceEvenShift_vertex, Nat.mul_zero]

variable (G) in
/-- `classifyingSpaceEvenShift G` induces the identity homomorphism on the fundamental group at
`classifyingSpaceBasepoint G`. -/
@[simp, grind =] theorem mapOfEq_classifyingSpaceEvenShift :
    FundamentalGroup.mapOfEq (classifyingSpaceEvenShift G)
        (classifyingSpaceEvenShift_basepoint G) =
      MonoidHom.id (FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)) :=
  MonoidHom.ext fun γ ↦ (classifyingSpaceFundamentalGroupMulEquiv G).injective
    (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_evenShift γ)

variable (G) in
/-- `classifyingSpaceEvenShift G` is a weak homotopy equivalence on `classifyingSpace G`, since
`classifyingSpace G` is aspherical and `classifyingSpaceEvenShift G` induces `id` on `π₁`. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceEvenShift :
    (classifyingSpaceEvenShift G).IsWeakHomotopyEquivalence := by
  have hBG := (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical
  rw [hBG.isWeakHomotopyEquivalence_iff hBG (classifyingSpaceEvenShift_basepoint G),
    mapOfEq_classifyingSpaceEvenShift]
  exact Function.bijective_id

variable (G) in
/-- Whitehead's theorem applied to `isWeakHomotopyEquivalence_classifyingSpaceEvenShift` promotes
`classifyingSpaceEvenShift G` to a self-homotopy equivalence of `classifyingSpace G`. -/
def classifyingSpaceEvenShiftHomotopyEquiv : classifyingSpace G ≃ₕ classifyingSpace G :=
  (isWeakHomotopyEquivalence_classifyingSpaceEvenShift G).homotopyEquiv

variable (G) in
/-- Defining expression for `classifyingSpaceEvenShiftHomotopyEquiv`. -/
theorem classifyingSpaceEvenShiftHomotopyEquiv_def : classifyingSpaceEvenShiftHomotopyEquiv G =
    (isWeakHomotopyEquivalence_classifyingSpaceEvenShift G).homotopyEquiv := (rfl)

variable (G) in
/-- The forward map of `TauCeti.classifyingSpaceEvenShiftHomotopyEquiv` is
`TauCeti.classifyingSpaceEvenShift G`. -/
@[simp, grind =] theorem classifyingSpaceEvenShiftHomotopyEquiv_toFun :
    (classifyingSpaceEvenShiftHomotopyEquiv G).toFun = classifyingSpaceEvenShift G :=
  ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun _

private theorem evenShift_comp_rightMul_eq_realizationMap (g : G) (x : universalGSpace G) :
    universalGSpaceEvenShift G (universalGSpaceRightMul g x) =
      (let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
       (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
         (fun i ↦ 2 * i) (mul_right_injective₀ two_ne_zero) (fun _ h ↦ h * g⁻¹)).realizationMap
         x) := by
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  apply Subtype.ext
  rw [universalGSpaceEvenShift_val, universalGSpaceRightMul_val, ← Finsupp.mapDomain_comp,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  congr 1; funext v; simp

private theorem areContiguous_evenShiftRightMul_oddShift (g : G) :
    let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
    (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
      (fun i ↦ 2 * i) (mul_right_injective₀ two_ne_zero) (fun _ h ↦ h * g⁻¹)).AreContiguous
    (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G) (fun i ↦ 2 * i + 1)
      (fun _ _ hij ↦ mul_right_injective₀ two_ne_zero (Nat.add_right_cancel hij))
      (fun _ h ↦ h)) := by
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  exact areContiguous_indexedJoinMap_of_forall_ne _ _ _ _ _ _ fun i j h ↦ by
    change 2 * i = 2 * j + 1 at h; omega

/-- Straight-line left-`G`-equivariant homotopy on `universalGSpace G` from
`(universalGSpaceEvenShift G).comp (universalGSpaceRightMul g)` to `universalGSpaceOddShift G`. -/
def universalGSpaceEvenShiftRightMulHomotopy (g : G) :
    ((universalGSpaceEvenShift G).comp (universalGSpaceRightMul g)).Homotopy
      (universalGSpaceOddShift G) :=
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  let hcont := areContiguous_evenShiftRightMul_oddShift g
  { toContinuousMap := (PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy
      hcont).toContinuousMap
    map_zero_left x :=
      ((PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy hcont).apply_zero x).trans
        (evenShift_comp_rightMul_eq_realizationMap g x).symm
    map_one_left x :=
      (PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy hcont).apply_one x }

/-- Underlying barycentric coordinates of `TauCeti.universalGSpaceEvenShiftRightMulHomotopy`. -/
@[simp, grind =] theorem universalGSpaceEvenShiftRightMulHomotopy_val (g : G) (t : unitInterval)
    (x : universalGSpace G) :
    (universalGSpaceEvenShiftRightMulHomotopy g (t, x) : (Σ _ : ℕ, G) →₀ ℝ) =
      (1 - (t : ℝ)) • (universalGSpaceEvenShift G (universalGSpaceRightMul g x)).1 +
        (t : ℝ) • (universalGSpaceOddShift G x).1 := by
  let : DecidableEq ℕ := Classical.decEq ℕ; let : DecidableEq G := Classical.decEq G
  have hval := PreAbstractSimplicialComplex.SimplicialMap.contiguousHomotopy_val
    (areContiguous_evenShiftRightMul_oddShift g) t x
  rwa [← evenShift_comp_rightMul_eq_realizationMap g x] at hval

/-- `TauCeti.universalGSpaceEvenShiftRightMulHomotopy` is left `G`-equivariant at every time
`t : unitInterval`. -/
@[simp, grind =] theorem universalGSpaceEvenShiftRightMulHomotopy_smul (g k : G) (t : unitInterval)
    (x : universalGSpace G) :
    universalGSpaceEvenShiftRightMulHomotopy g (t, k • x) =
      k • universalGSpaceEvenShiftRightMulHomotopy g (t, x) :=
  contiguousHomotopy_indexedJoinMap_smul (MonoidHom.id G)
    (fun i ↦ 2 * i) (mul_right_injective₀ two_ne_zero) (fun _ h ↦ h * g⁻¹)
    (fun i ↦ 2 * i + 1) (fun _ _ hij ↦ mul_right_injective₀ two_ne_zero (Nat.add_right_cancel hij))
    (fun _ h ↦ h) (fun i j h ↦ by change 2 * i = 2 * j + 1 at h; omega)
    (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ rfl) t k x

/-- Descent of `universalGSpaceEvenShiftRightMulHomotopy g` along `classifyingSpaceProj G`,
giving an explicit homotopy from
`(classifyingSpaceEvenShift G).comp (MulAut.conj g).toMonoidHom.classifyingSpaceMap` to
`classifyingSpaceOddShift G`. -/
def classifyingSpaceEvenShiftConjHomotopy (g : G) :
    ((classifyingSpaceEvenShift G).comp (MulAut.conj g).toMonoidHom.classifyingSpaceMap).Homotopy
      (classifyingSpaceOddShift G) :=
  (isQuotientMap_classifyingSpaceProj G).liftHomotopy
    ((ContinuousMap.Homotopy.refl
        (⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :
          C(universalGSpace G, classifyingSpace G))).comp
      (universalGSpaceEvenShiftRightMulHomotopy g))
    (fun t x y hxy ↦ by
      obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp (classifyingSpaceProj_eq_iff.mp hxy); simp)
    (fun x ↦ by
      rw [ContinuousMap.comp_apply, MonoidHom.classifyingSpaceMap_proj,
        classifyingSpaceEvenShift_proj, conj_universalGSpaceMap_apply,
        universalGSpaceEvenShift_smul, classifyingSpaceProj_smul]; rfl)
    (fun x ↦ by simp)

/-- Evaluation of `TauCeti.classifyingSpaceEvenShiftConjHomotopy` on an orbit class
`classifyingSpaceProj G x`. -/
@[simp, grind =] theorem classifyingSpaceEvenShiftConjHomotopy_proj (g : G) (t : unitInterval)
    (x : universalGSpace G) :
    classifyingSpaceEvenShiftConjHomotopy g (t, classifyingSpaceProj G x) =
      classifyingSpaceProj G (universalGSpaceEvenShiftRightMulHomotopy g (t, x)) :=
  (isQuotientMap_classifyingSpaceProj G).liftHomotopy_apply _ _ _ _ t x

/-- `(classifyingSpaceEvenShift G).comp (MulAut.conj g).toMonoidHom.classifyingSpaceMap` is
homotopic to `classifyingSpaceOddShift G` for every `g : G`. -/
theorem homotopic_classifyingSpaceEvenShift_comp_conj_oddShift (g : G) :
    ((classifyingSpaceEvenShift G).comp
      (MulAut.conj g).toMonoidHom.classifyingSpaceMap).Homotopic (classifyingSpaceOddShift G) :=
  ⟨classifyingSpaceEvenShiftConjHomotopy g⟩

variable (G) in
/-- `(classifyingSpaceEvenShift G).comp (ContinuousMap.id _)` is homotopic to
`classifyingSpaceOddShift G`. -/
theorem homotopic_classifyingSpaceEvenShift_comp_id_oddShift :
    ((classifyingSpaceEvenShift G).comp (ContinuousMap.id (classifyingSpace G))).Homotopic
      (classifyingSpaceOddShift G) := by
  have h1 := homotopic_classifyingSpaceEvenShift_comp_conj_oddShift (1 : G)
  have hid : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
  rwa [hid, MonoidHom.classifyingSpaceMap_id] at h1

/-- Postcomposing `(MulAut.conj g).toMonoidHom.classifyingSpaceMap` and `ContinuousMap.id _` with
`classifyingSpaceEvenShift G` produces homotopic maps of `classifyingSpace G`. -/
theorem homotopic_classifyingSpaceEvenShift_comp_conj_comp_id (g : G) :
    ((classifyingSpaceEvenShift G).comp
      (MulAut.conj g).toMonoidHom.classifyingSpaceMap).Homotopic
        ((classifyingSpaceEvenShift G).comp (ContinuousMap.id (classifyingSpace G))) :=
  (homotopic_classifyingSpaceEvenShift_comp_conj_oddShift g).trans
    (homotopic_classifyingSpaceEvenShift_comp_id_oddShift G).symm
end ClassifyingSpaceShifts
end TauCeti

/-! ### Part 4: Free vs. Pointed Homotopy, Homological/Cohomological Triviality, and Witnesses -/


namespace MonoidHom


open TauCeti

section Homotopy

variable {G : Type u} {H : Type v} [Group G] [Group H]
/-- **Inner automorphisms induce maps freely homotopic to the identity on `classifyingSpace G`.** -/
theorem homotopic_conj_classifyingSpaceMap_id (g : G) :
    ((MulAut.conj g).toMonoidHom.classifyingSpaceMap).Homotopic
      (ContinuousMap.id (classifyingSpace G)) :=
  (isWeakHomotopyEquivalence_classifyingSpaceEvenShift G).comp_homotopic_comp_iff.mp
    (homotopic_classifyingSpaceEvenShift_comp_conj_comp_id g)

/-- Two homomorphisms `φ, ψ : G →* H` related by conjugation `ψ x = h * φ x * h⁻¹` induce freely
homotopic continuous maps `classifyingSpace G → classifyingSpace H`. -/
theorem homotopic_classifyingSpaceMap_of_forall_conj {φ ψ : G →* H} (h : H)
    (hψ : ∀ x : G, ψ x = h * φ x * h⁻¹) :
    φ.classifyingSpaceMap.Homotopic ψ.classifyingSpaceMap := by
  have heq : ψ = (MulAut.conj h).toMonoidHom.comp φ := by
    ext x; simpa [MulAut.conj_apply] using hψ x
  rw [heq, classifyingSpaceMap_comp]
  simpa only [ContinuousMap.id_comp] using
    (homotopic_conj_classifyingSpaceMap_id h).symm.comp (.refl φ.classifyingSpaceMap)

/-- Existential form of conjugation homotopy invariance: conjugate homomorphisms `φ, ψ : G →* H`
induce freely homotopic maps of classifying spaces. -/
theorem homotopic_classifyingSpaceMap_of_exists_conj {φ ψ : G →* H}
    (h : ∃ h : H, ∀ x : G, ψ x = h * φ x * h⁻¹) :
    φ.classifyingSpaceMap.Homotopic ψ.classifyingSpaceMap :=
  let ⟨h, hψ⟩ := h; homotopic_classifyingSpaceMap_of_forall_conj h hψ

/-- Two group homomorphisms `φ, ψ : G →* H` induce maps homotopic relative to
`{classifyingSpaceBasepoint G}` if and only if `φ = ψ`. -/
@[simp, grind =] theorem homotopicRel_classifyingSpaceMap_iff (φ ψ : G →* H) :
    φ.classifyingSpaceMap.HomotopicRel ψ.classifyingSpaceMap {classifyingSpaceBasepoint G} ↔
      φ = ψ := by
  refine ⟨fun hrel ↦ ?_, fun h ↦ h ▸ .refl _⟩
  have hπ := FundamentalGroup.mapOfEq_eq_of_homotopicRel
    φ.classifyingSpaceMap_basepoint ψ.classifyingSpaceMap_basepoint
    (mem_singleton (classifyingSpaceBasepoint G)) hrel
  ext x
  have hx := congrArg (classifyingSpaceFundamentalGroupMulEquiv H)
    (DFunLike.congr_fun hπ ((classifyingSpaceFundamentalGroupMulEquiv G).symm x))
  simpa only [classifyingSpaceFundamentalGroupMulEquiv_mapOfEq, MulEquiv.apply_symm_apply] using hx

/-- **Sharp pointed vs. free characterization for inner automorphisms**:
`(MulAut.conj g).toMonoidHom.classifyingSpaceMap` is homotopic to `ContinuousMap.id _` relative to
`{classifyingSpaceBasepoint G}` if and only if `g` belongs to the center `Subgroup.center G`. -/
@[grind =] theorem homotopicRel_conj_classifyingSpaceMap_id_iff (g : G) :
    ((MulAut.conj g).toMonoidHom.classifyingSpaceMap).HomotopicRel
        (ContinuousMap.id (classifyingSpace G)) {classifyingSpaceBasepoint G} ↔
      g ∈ Subgroup.center G := by
  rw [← classifyingSpaceMap_id, homotopicRel_classifyingSpaceMap_iff, Subgroup.mem_center_iff]
  refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
  · have hz : g * z * g⁻¹ = z := by simpa [MulAut.conj_apply] using DFunLike.congr_fun h z
    exact (congrArg (· * g) hz).symm.trans (inv_mul_cancel_right (g * z) g)
  · ext z; simp [MulAut.conj_apply, ← h z]
end Homotopy

section HomologyAndCohomology

/-- Inner conjugation induces the identity morphism on the singular homology of `classifyingSpace G`
in every degree `n : ℕ` over any coefficient ring `k`. -/
theorem homologyMap_singularChains_conj_classifyingSpaceMap {G : Type u} [Group G]
    (k : Type u) [Ring k] (g : G) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((singularChains k).map
          (TopCat.ofHom (MulAut.conj g).toMonoidHom.classifyingSpaceMap)) n =
      𝟙 (((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n) := by
  obtain ⟨H⟩ := homotopic_conj_classifyingSpaceMap_id g
  let H' : TopCat.Homotopy (TopCat.ofHom (MulAut.conj g).toMonoidHom.classifyingSpaceMap)
      (TopCat.ofHom (ContinuousMap.id (classifyingSpace G))) := H
  exact (H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of k k) n).trans <| by
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

/-- Conjugate group homomorphisms `φ, ψ : G →* H` induce the same morphism on singular homology of
Milnor classifying spaces in every degree `n : ℕ`. -/
theorem homologyMap_singularChains_classifyingSpaceMap_eq_of_conj {G H : Type u} [Group G]
    [Group H] (k : Type u) [Ring k] {φ ψ : G →* H}
    (h : ∃ h : H, ∀ x : G, ψ x = h * φ x * h⁻¹) (n : ℕ) :
    HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom φ.classifyingSpaceMap)) n =
      HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom ψ.classifyingSpaceMap)) n := by
  obtain ⟨H⟩ := homotopic_classifyingSpaceMap_of_exists_conj h
  let H' : TopCat.Homotopy (TopCat.ofHom φ.classifyingSpaceMap)
      (TopCat.ofHom ψ.classifyingSpaceMap) := H
  exact H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of k k) n

/-- Inner conjugation induces the identity morphism on the singular cohomology of
`classifyingSpace G` in every degree `n : ℕ`. -/
theorem singularCohomologyMap_conj_classifyingSpaceMap {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [Limits.HasCoproducts.{w} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) (g : G) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (MulAut.conj g).toMonoidHom.classifyingSpaceMap) n =
      𝟙 ((TopCat.of (classifyingSpace G)).singularCohomology R k M n) := by
  obtain ⟨H⟩ := homotopic_conj_classifyingSpaceMap_id g
  let H' : TopCat.Homotopy (TopCat.ofHom (MulAut.conj g).toMonoidHom.classifyingSpaceMap)
      (TopCat.ofHom (ContinuousMap.id (classifyingSpace G))) := H
  exact (H'.congr_singularCohomologyMap R k M n).trans <| by
    rw [TopCat.ofHom_id, TopCat.singularCohomologyMap_id]

/-- Conjugate group homomorphisms `φ, ψ : G →* H` induce the same morphism on singular cohomology
of Milnor classifying spaces in every degree `n : ℕ`. -/
theorem singularCohomologyMap_classifyingSpaceMap_eq_of_conj {G H : Type w} [Group G] [Group H]
    {C : Type u} [Category.{v} C] [Limits.HasCoproducts.{w} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) {φ ψ : G →* H}
    (h : ∃ h : H, ∀ x : G, ψ x = h * φ x * h⁻¹) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom φ.classifyingSpaceMap) n =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom ψ.classifyingSpaceMap) n := by
  obtain ⟨H⟩ := homotopic_classifyingSpaceMap_of_exists_conj h
  let H' : TopCat.Homotopy (TopCat.ofHom φ.classifyingSpaceMap)
      (TopCat.ofHom ψ.classifyingSpaceMap) := H
  exact H'.congr_singularCohomologyMap R k M n
end HomologyAndCohomology
end MonoidHom

namespace groupHomology


open TauCeti
/-- **Inner automorphisms act trivially on group homology with trivial coefficients**: for every
commutative ring `k`, group `G`, element `g : G`, and degree `n : ℕ`, `MulAut.conj g` induces the
identity morphism on `groupHomology (Rep.trivial k G k) n`. -/
theorem map_conj_trivial_eq_id (k : Type u) [CommRing k] {G : Type u} [Group G] (g : G)
    (n : ℕ) :
    groupHomology.map (MulAut.conj g).toMonoidHom (A := Rep.trivial k G k)
        (B := Rep.trivial k G k) (𝟙 (Rep.trivial k G k)) n =
      𝟙 (groupHomology (Rep.trivial k G k) n) := by
  refine (cancel_epi (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom).1 ?_
  have hnat :=
    ((MulAut.conj g).toMonoidHom).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality
      k n
  rw [← hnat, MonoidHom.homologyMap_singularChains_conj_classifyingSpaceMap, Category.id_comp,
    Category.comp_id]

/-- Conjugate group homomorphisms `φ, ψ : G →* H` induce the same change-of-group morphism on group
homology with trivial coefficients `Rep.trivial k _ k` in every degree `n : ℕ`. -/
theorem map_trivial_eq_of_conj (k : Type u) [CommRing k] {G H : Type u} [Group G] [Group H]
    {φ ψ : G →* H} (h : ∃ h : H, ∀ x : G, ψ x = h * φ x * h⁻¹) (n : ℕ) :
    groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n =
      groupHomology.map ψ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n := by
  refine (cancel_epi (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom).1 ?_
  rw [← φ.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n,
    ← ψ.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n,
    MonoidHom.homologyMap_singularChains_classifyingSpaceMap_eq_of_conj k h n]
end groupHomology

namespace groupCohomology


open TauCeti
/-- **Inner automorphisms act trivially on group cohomology with trivial coefficients**: for every
commutative ring `k`, group `G`, `k`-module `M`, element `g : G`, and degree `n : ℕ`,
`MulAut.conj g` induces the identity morphism on `groupCohomology (Rep.trivial k G M) n`. -/
theorem map_conj_trivial_eq_id (k : Type u) [CommRing k] {G : Type u} [Group G] (M : Type u)
    [AddCommGroup M] [Module k M] (g : G) (n : ℕ) :
    groupCohomology.map (MulAut.conj g).toMonoidHom (A := Rep.trivial k G M)
        (B := Rep.trivial k G M) (𝟙 (Rep.trivial k G M)) n =
      𝟙 (groupCohomology (Rep.trivial k G M) n) := by
  refine (cancel_epi (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).hom).1 ?_
  let cg := (MulAut.conj g).toMonoidHom
  have hnat := cg.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M n
  rw [← hnat, MonoidHom.singularCohomologyMap_conj_classifyingSpaceMap, Category.id_comp,
    Category.comp_id]

/-- Conjugate group homomorphisms `φ, ψ : G →* H` induce the same change-of-group morphism on group
cohomology with trivial coefficients `Rep.trivial k _ M` in every degree `n : ℕ`. -/
theorem map_trivial_eq_of_conj (k : Type u) [CommRing k] {G H : Type u} [Group G] [Group H]
    (M : Type u) [AddCommGroup M] [Module k M] {φ ψ : G →* H}
    (h : ∃ h : H, ∀ x : G, ψ x = h * φ x * h⁻¹) (n : ℕ) :
    groupCohomology.map φ (A := Rep.trivial k H M) (B := Rep.trivial k G M)
        (𝟙 (Rep.trivial k G M)) n =
      groupCohomology.map ψ (A := Rep.trivial k H M) (B := Rep.trivial k G M)
        (𝟙 (Rep.trivial k G M)) n := by
  refine (cancel_epi (classifyingSpaceSingularCohomologyIsoGroupCohomology k H M n).hom).1 ?_
  rw [← φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M n,
    ← ψ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M n,
    MonoidHom.singularCohomologyMap_classifyingSpaceMap_eq_of_conj _ k _ h n]
end groupCohomology

namespace Equiv.Perm

/-- The transposition `Equiv.swap (0 : Fin 3) 1` does not belong to the center of
`Equiv.Perm (Fin 3)`, as it fails to commute with `Equiv.swap (1 : Fin 3) 2`. -/
theorem swap_zero_one_notMem_center_fin_three :
    Equiv.swap (0 : Fin 3) 1 ∉ Subgroup.center (Equiv.Perm (Fin 3)) := fun h ↦
  absurd (Equiv.congr_fun (Subgroup.mem_center_iff.mp h (Equiv.swap (1 : Fin 3) 2)) 0) (by decide)
end Equiv.Perm

namespace TauCeti

/-- For every nontrivial group `G`, Milnor's classifying space `classifyingSpace G` is nontrivial:
a subsingleton space has subsingleton fundamental group, whereas `π₁(classifyingSpace G) ≃* G`. -/
instance instNontrivialClassifyingSpace (G : Type u) [Group G] [Nontrivial G] :
    Nontrivial (classifyingSpace G) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  have hsub : Subsingleton (FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)) :=
    ⟨fun a b ↦ CategoryTheory.End.ext <| Quotient.ind₂
      (fun _ _ ↦ congrArg Quotient.mk'' (Path.ext (funext fun _ ↦ Subsingleton.elim _ _)))
      a.asHom b.asHom⟩
  have := (classifyingSpaceFundamentalGroupMulEquiv G).toEquiv.subsingleton_congr.mp hsub
  exact false_of_nontrivial_of_subsingleton G

/-- For every nontrivial group `G`, Milnor's classifying space `classifyingSpace G` is not
contractible, because a contractible space is simply connected with trivial fundamental group,
whereas `π₁(classifyingSpace G, classifyingSpaceBasepoint G) ≃* G`. -/
theorem not_contractibleSpace_classifyingSpace (G : Type u) [Group G] [Nontrivial G] :
    ¬ ContractibleSpace (classifyingSpace G) := fun _ ↦ by
  have : Subsingleton G :=
    (classifyingSpaceFundamentalGroupMulEquiv G).toEquiv.subsingleton_congr.mp inferInstance
  exact false_of_nontrivial_of_subsingleton G

/-- On `classifyingSpace (Equiv.Perm (Fin 3))`, inner conjugation by `σ : Equiv.Perm (Fin 3)` is
pointed homotopic to the identity relative to `{classifyingSpaceBasepoint _}` iff `σ = 1`. -/
@[grind =] theorem homotopicRel_conj_classifyingSpaceMap_perm_fin_three_iff
    (σ : Equiv.Perm (Fin 3)) :
    ((MulAut.conj σ).toMonoidHom.classifyingSpaceMap).HomotopicRel
        (ContinuousMap.id (classifyingSpace (Equiv.Perm (Fin 3))))
        {classifyingSpaceBasepoint (Equiv.Perm (Fin 3))} ↔
      σ = 1 := by
  rw [MonoidHom.homotopicRel_conj_classifyingSpaceMap_id_iff, Equiv.Perm.center_fin_three_eq_bot,
    Subgroup.mem_bot]

/-- For every nontrivial permutation `g ≠ 1` in `Equiv.Perm (Fin 3)`, inner conjugation by `g` on
`classifyingSpace (Equiv.Perm (Fin 3))` is freely homotopic to the identity while not pointed
homotopic to the identity relative to `{classifyingSpaceBasepoint _}`. -/
theorem homotopic_and_not_homotopicRel_conj_perm_fin_three_of_ne_one {g : Equiv.Perm (Fin 3)}
    (hg : g ≠ 1) :
    ((MulAut.conj g).toMonoidHom.classifyingSpaceMap).Homotopic
        (ContinuousMap.id (classifyingSpace (Equiv.Perm (Fin 3)))) ∧
      ¬ ((MulAut.conj g).toMonoidHom.classifyingSpaceMap).HomotopicRel
          (ContinuousMap.id (classifyingSpace (Equiv.Perm (Fin 3))))
          {classifyingSpaceBasepoint (Equiv.Perm (Fin 3))} :=
  ⟨MonoidHom.homotopic_conj_classifyingSpaceMap_id g, fun h ↦
    hg ((homotopicRel_conj_classifyingSpaceMap_perm_fin_three_iff g).mp h)⟩

/-- Concrete separation of free vs. pointed homotopy on `classifyingSpace (Equiv.Perm (Fin 3))`:
for `g = Equiv.swap (0 : Fin 3) 1`, `(MulAut.conj g).toMonoidHom.classifyingSpaceMap` is freely
homotopic to the identity, yet not pointed homotopic relative to `{classifyingSpaceBasepoint _}`. -/
theorem homotopic_and_not_homotopicRel_conj_swap_perm_fin_three :
    ((MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom.classifyingSpaceMap).Homotopic
        (ContinuousMap.id (classifyingSpace (Equiv.Perm (Fin 3)))) ∧
      ¬ ((MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom.classifyingSpaceMap).HomotopicRel
          (ContinuousMap.id (classifyingSpace (Equiv.Perm (Fin 3))))
          {classifyingSpaceBasepoint (Equiv.Perm (Fin 3))} :=
  homotopic_and_not_homotopicRel_conj_perm_fin_three_of_ne_one (by decide)

/-- Central positive witness on `Equiv.Perm (Fin 3)`: conjugation by `(1 : Equiv.Perm (Fin 3))` is
pointed homotopic to the identity relative to `{classifyingSpaceBasepoint _}`. -/
theorem homotopicRel_conj_one_perm_fin_three :
    ((MulAut.conj (1 : Equiv.Perm (Fin 3))).toMonoidHom.classifyingSpaceMap).HomotopicRel
      (ContinuousMap.id (classifyingSpace (Equiv.Perm (Fin 3))))
      {classifyingSpaceBasepoint (Equiv.Perm (Fin 3))} := by
  rw [homotopicRel_conj_classifyingSpaceMap_perm_fin_three_iff]

/-- Non-identity central positive witness on `ℤˣ`: `-1 : ℤˣ` satisfies `(-1 : ℤˣ) ≠ 1` yet its
inner conjugation map on `classifyingSpace ℤˣ` is pointed homotopic to the identity relative to
`{classifyingSpaceBasepoint ℤˣ}`. -/
theorem homotopicRel_conj_neg_one_int_units :
    (-1 : ℤˣ) ≠ 1 ∧
      ((MulAut.conj (-1 : ℤˣ)).toMonoidHom.classifyingSpaceMap).HomotopicRel
        (ContinuousMap.id (classifyingSpace ℤˣ)) {classifyingSpaceBasepoint ℤˣ} :=
  ⟨by decide, (MonoidHom.homotopicRel_conj_classifyingSpaceMap_id_iff _).mpr
    (Subgroup.mem_center_iff.mpr fun z ↦ mul_comm z (-1 : ℤˣ))⟩
end TauCeti
