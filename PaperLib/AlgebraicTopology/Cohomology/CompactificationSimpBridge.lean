module

public import PaperLib.AlgebraicTopology.Cohomology.SimplicialASComparison
public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology

/-!
# Compactification Simplicial Comparison and Acyclicity Bridge

This module establishes the natural comparison isomorphism between alternating integral simplicial
cohomology `RelSimpCohomology hL (isSubcomplex_combBoundary hL) k` on finite subcomplexes
`L ⊆ K.faces` and relative Alexander–Spanier cohomology
`RelASCohomology (Metric.GromovCompactification oK) (combExterior K oK L) k`, and derives the
compactification-to-compactly-supported acyclicity bridge
`subsingleton_compactSimpCohomology_of_subsingleton_relASCohomology`.

## Main declarations

- `PaperLib.combInterior`, `PaperLib.isOpen_combInterior`.
- `PaperLib.combExterior`, `PaperLib.isClosed_combExterior`, `PaperLib.combExterior_anti`.
- `PaperLib.closedStarSubcomplex`, `PaperLib.finite_closedStarSubcomplex`.
- `PaperLib.relSimpZeroExtendCohomology`.
- `PaperLib.simpToCompactificationEquiv`, `PaperLib.simpToCompactificationEquiv_natural`.
- `PaperLib.subsingleton_compactSimpCohomology_of_subsingleton_relASCohomology`.

## References

- M. Bestvina and G. Mess, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.*
  4(3) (1991), 469–481, Section 1.
- E. H. Spanier, *Algebraic Topology*, McGraw–Hill (1966), Chapter 6, Section 6.
-/

public section

open Set Topology AlgebraicTopology TauCeti TauCeti.SetLike

namespace PaperLib

universe u

section CompactificationComparison

/-- Helper showing vertex neighborhoods in `K.oneSkeleton` are finite from finite vertex stars. -/
private lemma finite_neighborSet_of_star_finite {V : Type u}
    (K : AbstractSimplicialComplex V) (hfin : ∀ v : V, {τ ∈ K.faces | v ∈ τ}.Finite) (v : V) :
    (K.oneSkeleton.neighborSet v).Finite := by
  classical
  have hsub : K.oneSkeleton.neighborSet v ⊆
      (((hfin v).toFinset.biUnion id : Finset V) : Set V) := fun w hadj ↦ by
    have hmem : ({v, w} : Finset V) ∈ K.faces :=
      (AbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨{v, w},
      (hfin v).mem_toFinset.mpr ⟨hmem, Finset.mem_insert_self v {w}⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩)
  exact ((hfin v).toFinset.biUnion id).finite_toSet.subset hsub

/-- Helper producing `Metric.IsRoughlyGeodesicFrom oK` on a connected simplicial complex metric. -/
private theorem isRoughlyGeodesicFrom_simplicialMetric {V : Type u}
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    (oK : K.SimplicialMetric) : Metric.IsRoughlyGeodesicFrom oK := by
  have hrg := AbstractSimplicialComplex.isRoughlyGeodesicWith_four_simplicialMetric K
  refine ⟨2 * (3 * 4 + 1), Metric.IsRoughlyGeodesicFromWith.of_rough_between (by norm_num)
    fun x r hr hrx ↦ ?_⟩
  obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hrg.2 oK x
  let m : ℕ := min ⌊r⌋₊ N; have hm_le : m ≤ N := min_le_right _ _
  have h0N := abs_sub_le_iff.mp (hγ (Nat.zero_le N) le_rfl)
  rw [hγ0, hγN, Nat.cast_zero, sub_zero] at h0N
  have h0m := abs_sub_le_iff.mp (hγ (Nat.zero_le m) hm_le)
  rw [hγ0, Nat.cast_zero, sub_zero] at h0m
  have hmN := abs_sub_le_iff.mp (hγ hm_le le_rfl); rw [hγN] at hmN
  have hm_hi : (m : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
  have hm_lo : r - 5 ≤ (m : ℝ) := by
    rcases le_total ⌊r⌋₊ N with hle | hle
    · rw [show m = ⌊r⌋₊ from min_eq_left hle]; linarith [Nat.lt_floor_add_one r]
    · rw [show m = N from min_eq_right hle]; linarith
  exact ⟨γ m, by linarith, by linarith, by linarith⟩

/-- The combinatorial interior of a subcomplex `L ⊆ K.faces` inside `K.SimplicialMetric`: points
whose support lies in `L \ combBoundary K.faces L`. -/
@[expose] def combInterior {V : Type u} (K : AbstractSimplicialComplex V) (L : Set (Finset V)) :
    Set K.SimplicialMetric :=
  {x | x.toRealization.1.support ∈ L ∧ x.toRealization.1.support ∉ combBoundary K.faces L}

theorem combInterior_subset_polyhedron {V : Type u} (K : AbstractSimplicialComplex V)
    (L : Set (Finset V)) : combInterior K L ⊆ polyhedron K L :=
  fun _ hx ↦ hx.1

theorem combInterior_mono {V : Type u} (K : AbstractSimplicialComplex V)
    {L₁ L₂ : Set (Finset V)} (h : L₁ ⊆ L₂) : combInterior K L₁ ⊆ combInterior K L₂ := by
  rintro x ⟨hxL₁, hxnot⟩
  refine ⟨h hxL₁, fun ⟨_, τ, hτK, hτnotL₂, hsub⟩ ↦
    hxnot ⟨hxL₁, τ, hτK, fun hτL₁ ↦ hτnotL₂ (h hτL₁), hsub⟩⟩

/-- `combInterior K L` is open in `K.SimplicialMetric`. -/
theorem isOpen_combInterior {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] (L : Set (Finset V)) :
    IsOpen (combInterior K L) := by
  rw [Metric.isOpen_iff]
  intro x ⟨hxL, hxnot⟩
  obtain ⟨v₀, hv₀, hv₀_min⟩ := Finset.exists_min_image x.toRealization.1.support
    (fun v ↦ x.toRealization.1 v)
    (K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K x.toRealization)).1
  have hm : 0 < x.toRealization.1 v₀ :=
    AbstractSimplicialComplex.Realization.pos_of_mem_support K x.toRealization hv₀
  refine ⟨x.toRealization.1 v₀, hm, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  have hsub : x.toRealization.1.support ⊆ y.toRealization.1.support := fun v hv ↦ by
    have hdiff := AbstractSimplicialComplex.abs_sub_le_dist K y x v
    have hle : x.toRealization.1 v₀ ≤ x.toRealization.1 v := hv₀_min v hv
    have hypos : 0 < y.toRealization.1 v := by linarith [(abs_sub_le_iff.mp hdiff).2]
    exact Finsupp.mem_support_iff.mpr (ne_of_gt hypos)
  have hyK : y.toRealization.1.support ∈ K.faces :=
    AbstractSimplicialComplex.support_mem K y.toRealization
  have hyL : y.toRealization.1.support ∈ L := by
    by_contra hnot
    exact hxnot ⟨hxL, y.toRealization.1.support, hyK, hnot, hsub⟩
  refine ⟨hyL, fun ⟨_, ρ, hρK, hρnotL, hyρ⟩ ↦ hxnot ⟨hxL, ρ, hρK, hρnotL, hsub.trans hyρ⟩⟩

/-- The combinatorial exterior of `L` in `Metric.GromovCompactification oK`: the complement of the
open image `inl oK '' combInterior K L`. -/
@[expose] noncomputable def combExterior {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (oK : K.SimplicialMetric) (L : Set (Finset V)) :
    Set (Metric.GromovCompactification oK) :=
  (Metric.GromovCompactification.inl oK '' combInterior K L)ᶜ

/-- Membership characterization for `combExterior`. -/
@[simp]
theorem mem_combExterior_iff {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (oK : K.SimplicialMetric) (L : Set (Finset V)) (z : Metric.GromovCompactification oK) :
    z ∈ combExterior K oK L ↔ z ∉ Metric.GromovCompactification.inl oK '' combInterior K L :=
  Iff.rfl

theorem isClosed_combExterior {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (oK : K.SimplicialMetric) (L : Set (Finset V)) :
    IsClosed (combExterior K oK L) :=
  ((Metric.isOpenEmbedding_inl oK).isOpenMap _ (isOpen_combInterior K L)).isClosed_compl

theorem combExterior_anti {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (oK : K.SimplicialMetric) {L₁ L₂ : Set (Finset V)} (h : L₁ ⊆ L₂) :
    combExterior K oK L₂ ⊆ combExterior K oK L₁ :=
  Set.compl_subset_compl.mpr (Set.image_mono (combInterior_mono K h))

theorem range_inr_subset_combExterior {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (oK : K.SimplicialMetric) (L : Set (Finset V)) :
    Set.range (Metric.GromovCompactification.inr oK) ⊆ combExterior K oK L := by
  rintro _ ⟨ξ, rfl⟩ ⟨x, _, hEq⟩
  exact Metric.GromovCompactification.inl_ne_inr x ξ hEq

/-- The closed star subcomplex generated by a set of simplices `S` in `K`. -/
@[expose] def closedStarSubcomplex {V : Type u} (K : AbstractSimplicialComplex V)
    (S : Set (Finset V)) : Set (Finset V) :=
  {ρ ∈ K.faces | ∃ τ ∈ K.faces, (∃ σ ∈ S, σ ⊆ τ) ∧ ρ ⊆ τ}

theorem isSubcomplex_closedStarSubcomplex {V : Type u} (K : AbstractSimplicialComplex V)
    (S : Set (Finset V)) : IsSubcomplex (closedStarSubcomplex K S) :=
  ⟨fun _ hρ ↦ (K.isRelLowerSet_faces hρ.1).1,
   fun ⟨hσK, τ, hτK, hS, hστ⟩ hsub hne ↦
     ⟨K.isRelLowerSet_faces.mem_of_le hσK hsub hne, τ, hτK, hS, hsub.trans hστ⟩⟩

theorem closedStarSubcomplex_subset_faces {V : Type u} (K : AbstractSimplicialComplex V)
    (S : Set (Finset V)) : closedStarSubcomplex K S ⊆ K.faces :=
  fun _ h ↦ h.1

theorem finite_closedStarSubcomplex {V : Type u}
    (K : AbstractSimplicialComplex V) (hfin : ∀ v : V, {τ ∈ K.faces | v ∈ τ}.Finite)
    {S : Set (Finset V)} (hSfin : S.Finite) (hSne : ∀ σ ∈ S, σ.Nonempty) :
    (closedStarSubcomplex K S).Finite := by
  classical
  have hstar : {τ ∈ K.faces | ∃ σ ∈ S, σ ⊆ τ}.Finite := by
    let verts : Finset V := hSfin.toFinset.biUnion id
    have hsub : {τ ∈ K.faces | ∃ σ ∈ S, σ ⊆ τ} ⊆
        ⋃ v ∈ (verts : Set V), {τ ∈ K.faces | v ∈ τ} := by
      rintro τ ⟨hτK, σ, hσS, hστ⟩
      obtain ⟨v, hvσ⟩ := hSne σ hσS
      exact Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨σ, hSfin.mem_toFinset.mpr hσS, hvσ⟩)
        ⟨hτK, hστ hvσ⟩
    exact (verts.finite_toSet.biUnion fun v _ ↦ hfin v).subset hsub
  refine (hstar.biUnion fun τ _ ↦ τ.powerset.finite_toSet).subset ?_
  rintro ρ ⟨_, τ, hτK, hS, hρτ⟩
  exact Set.mem_biUnion ⟨hτK, hS⟩ (Finset.mem_powerset.mpr hρτ)

theorem mem_combInterior_closedStarSubcomplex {V : Type u} (K : AbstractSimplicialComplex V)
    {S : Set (Finset V)} {x : K.SimplicialMetric} (hx : x.toRealization.1.support ∈ S) :
    x ∈ combInterior K (closedStarSubcomplex K S) := by
  have hxK := AbstractSimplicialComplex.support_mem K x.toRealization
  refine ⟨⟨hxK, x.toRealization.1.support, hxK, ⟨_, hx, Finset.Subset.refl _⟩,
      Finset.Subset.refl _⟩,
    fun ⟨_, τ, hτK, hτnot, hsub⟩ ↦
      hτnot ⟨hτK, τ, hτK, ⟨_, hx, hsub⟩, Finset.Subset.refl _⟩⟩

/-- Canonical zero-extension homomorphism on relative simplicial cohomology
`H^k_simp(L₁, ∂L₁) →+ H^k_simp(L₂, ∂L₂)` for `L₁ ⊆ L₂ ⊆ K`. -/
noncomputable def relSimpZeroExtendCohomology {V : Type u} [DecidableEq V]
    {K L₁ L₂ : Set (Finset V)} (hL₁ : IsSubcomplex L₁) (hL₂ : IsSubcomplex L₂)
    (hL₁₂ : L₁ ⊆ L₂) (hL₂K : L₂ ⊆ K) (k : ℕ) :
    RelSimpCohomology hL₁ (isSubcomplex_combBoundary (K := K) hL₁) k →+
      RelSimpCohomology hL₂ (isSubcomplex_combBoundary (K := K) hL₂) k := by
  classical
  let M : Set (Finset V) := L₂ \ (L₁ \ combBoundary K L₁)
  have hM : IsSubcomplex M :=
    ⟨fun _ hσ ↦ hL₂.nonempty hσ.1, fun {ρ σ} hσ hρσ hρne ↦ by
      refine ⟨hL₂.subset_mem hσ.1 hρσ hρne, fun ⟨hρL₁, hρnot⟩ ↦ ?_⟩
      have hσL₁ : σ ∈ L₁ := by
        by_contra hnot
        exact hρnot ⟨hρL₁, σ, hL₂K hσ.1, hnot, hρσ⟩
      have hσbd : σ ∈ combBoundary K L₁ := by
        by_contra hnot; exact hσ.2 ⟨hσL₁, hnot⟩
      obtain ⟨_, τ, hτK, hτnot, hστ⟩ := hσbd
      exact hρnot ⟨hρL₁, τ, hτK, hτnot, hρσ.trans hστ⟩⟩
  have hbd2M : combBoundary K L₂ ⊆ M := fun σ ⟨hσL₂, τ, hτK, hτnotL₂, hστ⟩ ↦
    ⟨hσL₂, fun ⟨hσL₁, hσnot⟩ ↦ hσnot ⟨hσL₁, τ, hτK, fun hτL₁ ↦ hτnotL₂ (hL₁₂ hτL₁), hστ⟩⟩
  have hL₁M : L₁ ∩ M = combBoundary K L₁ := by
    ext σ; constructor
    · rintro ⟨hσL₁, _, hnot⟩; by_contra h; exact hnot ⟨hσL₁, h⟩
    · intro hσ; exact ⟨hσ.1, hL₁₂ hσ.1, fun h ↦ h.2 hσ⟩
  let toM : ∀ j, RelSimpCochain L₁ (combBoundary K L₁) j →+ RelSimpCochain L₂ M j := fun j ↦
    { toFun := fun f ↦
        ⟨f.1, fun s hs ↦ f.eq_zero_of_not_mem (fun h ↦ hs (hL₁₂ h)),
         fun s hs ↦ by
           by_cases hsL₁ : Finset.image s Finset.univ ∈ L₁
           · exact f.eq_zero_of_mem (hL₁M ▸ ⟨hsL₁, hs⟩)
           · exact f.eq_zero_of_not_mem hsL₁,
         f.comp_perm⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcob : ∀ j (f : RelSimpCochain L₁ (combBoundary K L₁) j),
      relSimpCoboundary hM j (toM j f) =
      toM (j + 1) (relSimpCoboundary (isSubcomplex_combBoundary (K := K) hL₁) j f) := fun j f ↦ by
    ext s
    change rawSimpCoboundary L₂ j f.1 s = rawSimpCoboundary L₁ j f.1 s
    by_cases hsL₁ : Finset.image s Finset.univ ∈ L₁
    · rw [rawSimpCoboundary_apply_of_mem (hL₁₂ hsL₁), rawSimpCoboundary_apply_of_mem hsL₁]
    · rw [rawSimpCoboundary_apply_of_not_mem hsL₁]
      by_cases hsL₂ : Finset.image s Finset.univ ∈ L₂
      · rw [rawSimpCoboundary_apply_of_mem hsL₂, AlgebraicTopology.rawASCoboundary_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hfL₁ : Finset.image (s ∘ i.succAbove) Finset.univ ∈ L₁
        · have hbd : Finset.image (s ∘ i.succAbove) Finset.univ ∈ combBoundary K L₁ :=
            ⟨hfL₁, Finset.image s Finset.univ, hL₂K hsL₂, hsL₁, image_succAbove_subset s i⟩
          rw [f.eq_zero_of_mem hbd, mul_zero]
        · rw [f.eq_zero_of_not_mem hfL₁, mul_zero]
      · exact rawSimpCoboundary_apply_of_not_mem hsL₂
  let liftToM : RelSimpCohomology hL₁ (isSubcomplex_combBoundary (K := K) hL₁) k →+
      RelSimpCohomology hL₂ hM k :=
    QuotientAddGroup.lift (relSimpCoboundarySubgroup hL₁ (isSubcomplex_combBoundary (K := K) hL₁) k)
      ((QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL₂ hM k)).comp
        { toFun := fun c ↦ ⟨toM k c.1, by
            change relSimpCoboundary hM k (toM k c.1) = 0
            rw [hcob k c.1]; ext s; exact congrArg (fun u ↦ u.1 s) c.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl })
      (by
        intro c hc
        cases k with
        | zero =>
          replace hc := AddSubgroup.mem_bot.mp hc
          subst hc; exact map_zero _
        | succ m =>
          obtain ⟨b, hb⟩ := hc
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          refine ⟨toM m b, ?_⟩
          rw [hcob m b]; ext s; exact congrArg (fun u ↦ u.1 s) hb)
  exact (relSimpCohomologyIncl hL₂ (isSubcomplex_combBoundary (K := K) hL₂) hM hbd2M k).comp liftToM

/-- Criterion for `relSimpZeroExtendCohomology` of a `(m + 1)`-cocycle class to vanish. -/
theorem relSimpZeroExtendCohomology_mk_succ_eq_zero_iff {V : Type u} [DecidableEq V]
    {K L₁ L₂ : Set (Finset V)} (hL₁ : IsSubcomplex L₁) (hL₂ : IsSubcomplex L₂)
    (hL₁₂ : L₁ ⊆ L₂) (hL₂K : L₂ ⊆ K) (m : ℕ)
    (c : relSimpCocycleSubgroup (L := L₁) (isSubcomplex_combBoundary (K := K) hL₁) (m + 1)) :
    relSimpZeroExtendCohomology (K := K) hL₁ hL₂ hL₁₂ hL₂K (m + 1)
        (QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL₁
          (isSubcomplex_combBoundary (K := K) hL₁) (m + 1)) c) = 0 ↔
      ∃ b : RelSimpCochain L₂ (combBoundary K L₂) m,
        ∀ s, (relSimpCoboundary (isSubcomplex_combBoundary (K := K) hL₂) m b).1 s = c.1.1 s := by
  change QuotientAddGroup.mk'
      (relSimpCoboundarySubgroup hL₂ (isSubcomplex_combBoundary (K := K) hL₂) (m + 1)) _ = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun s ↦ congrArg (fun u ↦ u.1 s) hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext (by ext s; exact hb s)⟩

/-- Compactification comparison isomorphism
`H^k_simp(L, ∂L) ≃+ H^k_AS(GromovCompactification oK, combExterior K oK L)` for every finite
subcomplex `L ⊆ K.faces`. -/
noncomputable def simpToCompactificationEquiv {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (hfin : ∀ v : V, {τ ∈ K.faces | v ∈ τ}.Finite)
    (oK : K.SimplicialMetric)
    {L : Set (Finset V)} (hL : IsSubcomplex L) (hLK : L ⊆ K.faces) (hLfin : L.Finite) (k : ℕ) :
    RelSimpCohomology hL (isSubcomplex_combBoundary (K := K.faces) hL) k ≃+
      RelASCohomology (Metric.GromovCompactification oK) (combExterior K oK L) k := by
  let _ : K.oneSkeleton.LocallyFinite :=
    fun v ↦ (finite_neighborSet_of_star_finite K hfin v).fintype
  have _ : ProperSpace K.SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite K
  have _ : Metric.IsRoughlyGeodesicFrom oK := isRoughlyGeodesicFrom_simplicialMetric K oK
  let Y := Metric.GromovCompactification oK
  let Z : Set Y := Metric.GromovCompactification.inl oK '' polyhedron K L
  have hZclosed : IsClosed Z :=
    ((isCompact_polyhedron K hL hLK hLfin).image
      (Metric.isOpenEmbedding_inl oK).continuous).isClosed
  have hExtClosed : IsClosed (combExterior K oK L) := isClosed_combExterior K oK L
  have hcov : Z ∪ combExterior K oK L = univ := by
    ext y; simp only [mem_union, mem_univ, iff_true, combExterior, mem_compl_iff]
    by_cases h : y ∈ Metric.GromovCompactification.inl oK '' combInterior K L
    · exact Or.inl (Set.image_mono (combInterior_subset_polyhedron K L) h)
    · exact Or.inr h
  let eExc := AddEquiv.ofBijective (relASCohomologyRestrict k)
    (relASCohomologyRestrict_bijective_of_union_eq_univ hZclosed hExtClosed hcov k)
  let eInl : polyhedron K L ≃ₜ Z :=
    { toFun := fun x ↦ ⟨Metric.GromovCompactification.inl oK x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
      left_inv := fun x ↦ Subtype.ext ((Metric.isOpenEmbedding_inl oK).injective
        (Classical.choose_spec (show ∃ y ∈ polyhedron K L,
          Metric.GromovCompactification.inl oK y =
            Metric.GromovCompactification.inl oK x.1 from ⟨x.1, x.2, rfl⟩)).2)
      right_inv := fun z ↦ Subtype.ext (Classical.choose_spec z.2).2
      continuous_toFun :=
        ((Metric.isOpenEmbedding_inl oK).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hcomp : (fun z : Z ↦ Classical.choose z.2) =
            (Metric.isOpenEmbedding_inl oK).isEmbedding.toHomeomorph.symm ∘
              (fun z : Z ↦ (⟨z.1, by obtain ⟨x, _, hx⟩ := z.2; exact ⟨x, hx⟩⟩ :
                Set.range (Metric.GromovCompactification.inl oK))) := by
          funext z
          apply (Metric.isOpenEmbedding_inl oK).injective
          have hR : Metric.GromovCompactification.inl oK
              ((Metric.isOpenEmbedding_inl oK).isEmbedding.toHomeomorph.symm
                ⟨z.1, by obtain ⟨x, _, hx⟩ := z.2; exact ⟨x, hx⟩⟩) = z.1 :=
            congrArg Subtype.val
              ((Metric.isOpenEmbedding_inl oK).isEmbedding.toHomeomorph.apply_symm_apply _)
          exact (Classical.choose_spec z.2).2.trans hR.symm
        rw [hcomp]
        exact (Metric.isOpenEmbedding_inl oK).isEmbedding.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _) }
  have heInl_img : eInl '' (Subtype.val ⁻¹' polyhedron K (combBoundary K.faces L)) =
      (Subtype.val ⁻¹' combExterior K oK L) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change Metric.GromovCompactification.inl oK x.1 ∉
        Metric.GromovCompactification.inl oK '' combInterior K L
      rintro ⟨y, hy, hEq⟩
      have hxy : y = x.1 := (Metric.isOpenEmbedding_inl oK).injective hEq
      exact hy.2 (hxy ▸ hx)
    · intro hz
      obtain ⟨x, hxL, hxEq⟩ := z.2
      refine ⟨⟨x, hxL⟩, ?_, Subtype.ext hxEq⟩
      change x.toRealization.1.support ∈ combBoundary K.faces L
      by_contra hnot
      exact hz ⟨x, ⟨hxL, hnot⟩, hxEq⟩
  let eInlCoh : RelASCohomology Z (Subtype.val ⁻¹' combExterior K oK L) k ≃+
      RelASCohomology (polyhedron K L) (Subtype.val ⁻¹' polyhedron K (combBoundary K.faces L)) k :=
    AddEquiv.ofBijective (relASCohomologyMap ⟨eInl, eInl.continuous⟩ heInl_img.le k)
      (relASCohomologyMap_bijective_of_homeomorph eInl heInl_img k)
  let eSimp : RelSimpCohomology hL (isSubcomplex_combBoundary (K := K.faces) hL) k ≃+
      RelASCohomology (polyhedron K L) (Subtype.val ⁻¹' polyhedron K (combBoundary K.faces L)) k :=
    AddEquiv.ofBijective (simpToAS K hL (isSubcomplex_combBoundary (K := K.faces) hL) k)
      (simpToAS_bijective K _ hL (isSubcomplex_combBoundary (K := K.faces) hL)
        (fun _ h ↦ h.1) hLK hLfin rfl k)
  exact eSimp.trans (eExc.trans eInlCoh).symm

/-- Naturality of `simpToCompactificationEquiv` under `L₁ ⊆ L₂`: the inclusion map
`H^k_AS(Y, combExterior L₁) → H^k_AS(Y, combExterior L₂)` corresponds to
`relSimpZeroExtendCohomology`. -/
theorem simpToCompactificationEquiv_natural {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (hfin : ∀ v : V, {τ ∈ K.faces | v ∈ τ}.Finite)
    (oK : K.SimplicialMetric)
    {L₁ L₂ : Set (Finset V)} (hL₁ : IsSubcomplex L₁) (hL₂ : IsSubcomplex L₂)
    (hL₁₂ : L₁ ⊆ L₂) (hL₂K : L₂ ⊆ K.faces) (hL₂fin : L₂.Finite) (k : ℕ)
    (α : RelSimpCohomology hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k) :
    relASCohomologyIncl (combExterior_anti K oK hL₁₂) k
        (simpToCompactificationEquiv K hfin oK hL₁ (hL₁₂.trans hL₂K) (hL₂fin.subset hL₁₂) k α) =
      simpToCompactificationEquiv K hfin oK hL₂ hL₂K hL₂fin k
        (relSimpZeroExtendCohomology (K := K.faces) hL₁ hL₂ hL₁₂ hL₂K k α) := by
  classical
  let Y := Metric.GromovCompactification oK
  let L₁K := hL₁₂.trans hL₂K
  let L₁fin := hL₂fin.subset hL₁₂
  let β := simpToCompactificationEquiv K hfin oK hL₁ L₁K L₁fin k α
  let incl₂ : C(polyhedron K L₂, Y) :=
    ⟨fun x ↦ Metric.GromovCompactification.inl oK x.1,
      (Metric.isOpenEmbedding_inl oK).continuous.comp continuous_subtype_val⟩
  have hincl₂ : incl₂ '' (Subtype.val ⁻¹' polyhedron K (combBoundary K.faces L₂)) ⊆
      combExterior K oK L₂ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    exact hy.2 ((Metric.isOpenEmbedding_inl oK).injective hEq ▸ hx)
  have hsimp_apply₂ : ∀ z : RelASCohomology Y (combExterior K oK L₂) k,
      simpToAS K hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂) k
        ((simpToCompactificationEquiv K hfin oK hL₂ hL₂K hL₂fin k).symm z) =
      relASCohomologyMap incl₂ hincl₂ k z := fun z ↦ by
    dsimp only [simpToCompactificationEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
      AddEquiv.trans_apply]
    have hcancel : ∀ u, simpToAS K hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂) k
        ((AddEquiv.ofBijective (simpToAS K hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂) k)
          (simpToAS_bijective K _ hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂)
            (fun _ h ↦ h.1) hL₂K hL₂fin rfl k)).symm u) = u := fun u ↦
      (AddEquiv.ofBijective (simpToAS K hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂) k)
        (simpToAS_bijective K _ hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂)
          (fun _ h ↦ h.1) hL₂K hL₂fin rfl k)).apply_symm_apply u
    rw [hcancel]
    simp only [AddEquiv.ofBijective_apply]
    exact relASCohomologyMap_comp_restrict _ _ incl₂ hincl₂ (fun _ ↦ rfl) k z
  have hpull_eq : ∀ (γ : RelASCohomology Y (combExterior K oK L₂) k)
      (δ : RelSimpCohomology hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂) k),
      γ = simpToCompactificationEquiv K hfin oK hL₂ hL₂K hL₂fin k δ ↔
      relASCohomologyMap incl₂ hincl₂ k γ =
        simpToAS K hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂) k δ := fun γ δ ↦ by
    constructor
    · rintro rfl
      rw [← hsimp_apply₂, AddEquiv.symm_apply_apply]
    · intro h
      apply (simpToCompactificationEquiv K hfin oK hL₂ hL₂K hL₂fin k).symm.injective
      rw [AddEquiv.symm_apply_apply]
      apply (simpToAS_bijective K _ hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂)
        (fun _ h ↦ h.1) hL₂K hL₂fin rfl k).1
      rw [hsimp_apply₂, h]
  rw [hpull_eq]
  let M : Set (Finset V) := L₂ \ (L₁ \ combBoundary K.faces L₁)
  have hM : IsSubcomplex M :=
    ⟨fun _ hσ ↦ hL₂.nonempty hσ.1, fun {ρ σ} hσ hρσ hρne ↦ by
      refine ⟨hL₂.subset_mem hσ.1 hρσ hρne, fun ⟨hρL₁, hρnot⟩ ↦ ?_⟩
      have hσL₁ : σ ∈ L₁ := by
        by_contra hnot
        exact hρnot ⟨hρL₁, σ, hL₂K hσ.1, hnot, hρσ⟩
      have hσbd : σ ∈ combBoundary K.faces L₁ := by
        by_contra hnot; exact hσ.2 ⟨hσL₁, hnot⟩
      obtain ⟨_, τ, hτK, hτnot, hστ⟩ := hσbd
      exact hρnot ⟨hρL₁, τ, hτK, hτnot, hρσ.trans hστ⟩⟩
  have hbd2M : combBoundary K.faces L₂ ⊆ M := fun σ ⟨hσL₂, τ, hτK, hτnotL₂, hστ⟩ ↦
    ⟨hσL₂, fun ⟨hσL₁, hσnot⟩ ↦ hσnot ⟨hσL₁, τ, hτK, fun hτL₁ ↦ hτnotL₂ (hL₁₂ hτL₁), hστ⟩⟩
  have hL₁M : L₁ ∩ M = combBoundary K.faces L₁ := by
    ext σ; constructor
    · rintro ⟨hσL₁, _, hnot⟩; by_contra h; exact hnot ⟨hσL₁, h⟩
    · intro hσ; exact ⟨hσ.1, hL₁₂ hσ.1, fun h ↦ h.2 hσ⟩
  have hincl₂M : incl₂ '' (Subtype.val ⁻¹' polyhedron K M) ⊆ combExterior K oK L₁ := by
    rintro _ ⟨x, hxM, rfl⟩ ⟨y, hyInt, hEq⟩
    have hxy : y = x.1 := (Metric.isOpenEmbedding_inl oK).injective hEq
    exact hxM.2 (hxy ▸ hyInt)
  let incl₁₂ : C(polyhedron K L₁, polyhedron K L₂) :=
    ⟨fun x ↦ ⟨x.1, polyhedron_mono K hL₁₂ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hincl₁₂ : incl₁₂ '' (Subtype.val ⁻¹' polyhedron K (L₁ ∩ M)) ⊆
      (Subtype.val ⁻¹' polyhedron K M) := by
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have _ : CompactSpace (polyhedron K L₂) := isCompact_iff_compactSpace.mp
    (isCompact_polyhedron K hL₂ hL₂K hL₂fin)
  have hL₁closed : IsClosed (Subtype.val ⁻¹' polyhedron K L₁ : Set (polyhedron K L₂)) :=
    (isClosed_polyhedron K hL₁ L₁K L₁fin).preimage continuous_subtype_val
  have hMclosed : IsClosed (Subtype.val ⁻¹' polyhedron K M : Set (polyhedron K L₂)) :=
    (isClosed_polyhedron K hM (Set.sdiff_subset.trans hL₂K)
      (hL₂fin.subset Set.sdiff_subset)).preimage continuous_subtype_val
  have hcovL₂ : (Subtype.val ⁻¹' polyhedron K L₁ : Set (polyhedron K L₂)) ∪
      (Subtype.val ⁻¹' polyhedron K M) = univ := by
    ext x; simp only [mem_union, mem_preimage, mem_univ, iff_true]
    by_cases hx₁ : x.1.toRealization.1.support ∈ L₁
    · exact Or.inl hx₁
    · exact Or.inr ⟨x.2, fun h ↦ hx₁ h.1⟩
  have hExc_inj : Function.Injective (relASCohomologyMap incl₁₂ hincl₁₂ k) := by
    let eL₁ := polyhedronSubtypeHomeomorph K hL₁₂
    have heL₁_sub : (⟨eL₁, eL₁.continuous⟩ : C(polyhedron K L₁, _)) ''
        (Subtype.val ⁻¹' polyhedron K (L₁ ∩ M)) ⊆
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K M)) := by
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have hfac : relASCohomologyMap incl₁₂ hincl₁₂ k =
        (relASCohomologyMap ⟨eL₁, eL₁.continuous⟩ heL₁_sub k).comp
          (relASCohomologyRestrict (A := Subtype.val ⁻¹' polyhedron K M)
            (B := Subtype.val ⁻¹' polyhedron K L₁) k) :=
      AddMonoidHom.ext fun γ ↦
        (relASCohomologyMap_comp_restrict ⟨eL₁, eL₁.continuous⟩ heL₁_sub incl₁₂ hincl₁₂
          (fun _ ↦ rfl) k γ).symm
    rw [hfac]
    have heImg : eL₁ '' (Subtype.val ⁻¹' polyhedron K (L₁ ∩ M)) =
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K M)) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx.2
      · intro hy; exact ⟨⟨y.1.1, y.2⟩, ⟨y.2, hy⟩, rfl⟩
    exact ((relASCohomologyMap_bijective_of_homeomorph eL₁ heImg k).comp
      (relASCohomologyRestrict_bijective_of_union_eq_univ hL₁closed hMclosed hcovL₂ k)).1
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
    (relSimpCoboundarySubgroup hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k) α
  let cM : RelSimpCochain L₂ M k :=
    ⟨c.1.1, fun s hs ↦ c.1.eq_zero_of_not_mem (fun h ↦ hs (hL₁₂ h)),
     fun s hs ↦ by
       by_cases hsL₁ : Finset.image s Finset.univ ∈ L₁
       · exact c.1.eq_zero_of_mem (hL₁M ▸ ⟨hsL₁, hs⟩)
       · exact c.1.eq_zero_of_not_mem hsL₁,
     c.1.comp_perm⟩
  have hcM_coc : cM ∈ relSimpCocycleSubgroup (L := L₂) hM k := by
    change relSimpCoboundary hM k cM = 0
    ext s
    change rawSimpCoboundary L₂ k c.1.1 s = 0
    by_cases hsL₁ : Finset.image s Finset.univ ∈ L₁
    · rw [rawSimpCoboundary_apply_of_mem (hL₁₂ hsL₁)]
      have h := congrArg (fun u ↦ u.1 s) c.2
      change rawSimpCoboundary L₁ k c.1.1 s = 0 at h
      rwa [rawSimpCoboundary_apply_of_mem hsL₁] at h
    · by_cases hsL₂ : Finset.image s Finset.univ ∈ L₂
      · rw [rawSimpCoboundary_apply_of_mem hsL₂, AlgebraicTopology.rawASCoboundary_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hfL₁ : Finset.image (s ∘ i.succAbove) Finset.univ ∈ L₁
        · have hbd : Finset.image (s ∘ i.succAbove) Finset.univ ∈ combBoundary K.faces L₁ :=
            ⟨hfL₁, Finset.image s Finset.univ, hL₂K hsL₂, hsL₁, image_succAbove_subset s i⟩
          rw [c.1.eq_zero_of_mem hbd, mul_zero]
        · rw [c.1.eq_zero_of_not_mem hfL₁, mul_zero]
      · exact rawSimpCoboundary_apply_of_not_mem hsL₂
  let αM : RelSimpCohomology hL₂ hM k :=
    QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL₂ hM k) ⟨cM, hcM_coc⟩
  have hM_eq : relASCohomologyMap incl₂ hincl₂M k β = simpToAS K hL₂ hM k αM := by
    apply hExc_inj
    have hcompM : (incl₂.comp incl₁₂) '' (Subtype.val ⁻¹' polyhedron K (L₁ ∩ M)) ⊆
        combExterior K oK L₁ := by
      rintro _ ⟨x, hx, rfl⟩; exact hincl₂M ⟨incl₁₂ x, hx.2, rfl⟩
    rw [← PaperLib.relASCohomologyMap_comp incl₂ incl₁₂ hincl₂M hincl₁₂ hcompM]
    have hRHS : relASCohomologyMap incl₁₂ hincl₁₂ k (simpToAS K hL₂ hM k αM) =
        simpToAS K hL₁ (isSubcomplex_inter hL₁ hM) k
          (relSimpCohomologyRestrict hL₂ hL₁ hM hL₁₂ k αM) :=
      (simpToAS_restrict K hL₂ hL₁ hM hL₁₂ k αM).symm
    rw [hRHS]
    let incl₁ : C(polyhedron K L₁, Y) :=
      ⟨fun x ↦ Metric.GromovCompactification.inl oK x.1,
        (Metric.isOpenEmbedding_inl oK).continuous.comp continuous_subtype_val⟩
    have hincl₁ : incl₁ '' (Subtype.val ⁻¹' polyhedron K (combBoundary K.faces L₁)) ⊆
        combExterior K oK L₁ := by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      exact hy.2 ((Metric.isOpenEmbedding_inl oK).injective hEq ▸ hx)
    have hβ_pull : relASCohomologyMap incl₁ hincl₁ k β =
        simpToAS K hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k
          (QuotientAddGroup.mk'
            (relSimpCoboundarySubgroup hL₁
              (isSubcomplex_combBoundary (K := K.faces) hL₁) k) c) := by
      have h1 : (simpToCompactificationEquiv K hfin oK hL₁ L₁K L₁fin k).symm β =
          QuotientAddGroup.mk'
            (relSimpCoboundarySubgroup hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k) c :=
        AddEquiv.symm_apply_apply _ _
      have hsimp_apply : ∀ z : RelASCohomology Y (combExterior K oK L₁) k,
          simpToAS K hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k
            ((simpToCompactificationEquiv K hfin oK hL₁ L₁K L₁fin k).symm z) =
          relASCohomologyMap incl₁ hincl₁ k z := fun z ↦ by
        dsimp only [simpToCompactificationEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
          AddEquiv.trans_apply]
        have hcancel : ∀ u, simpToAS K hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k
            ((AddEquiv.ofBijective (simpToAS K hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k)
              (simpToAS_bijective K _ hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁)
                (fun _ h ↦ h.1) L₁K L₁fin rfl k)).symm u) = u := fun u ↦
          (AddEquiv.ofBijective (simpToAS K hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k)
            (simpToAS_bijective K _ hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁)
              (fun _ h ↦ h.1) L₁K L₁fin rfl k)).apply_symm_apply u
        rw [hcancel]
        simp only [AddEquiv.ofBijective_apply]
        exact relASCohomologyMap_comp_restrict _ _ incl₁ hincl₁ (fun _ ↦ rfl) k z
      rw [← hsimp_apply, h1]
    have hrest_cM : ∀ (hEq : L₁ ∩ M = combBoundary K.faces L₁),
        relASCohomologyMap (incl₂.comp incl₁₂) hcompM k β =
          simpToAS K hL₁ (isSubcomplex_inter hL₁ hM) k
            (relSimpCohomologyRestrict hL₂ hL₁ hM hL₁₂ k αM) := by
      intro hEq
      have hres_eq : relSimpCochainRestrict (L := L₂) (B := L₁) (A := M) k cM =
          ⟨c.1.1, c.1.2.1, fun s hs ↦ c.1.eq_zero_of_mem (hEq ▸ hs), c.1.comp_perm⟩ := by
        ext s
        change (if Finset.image s Finset.univ ∈ L₁ then c.1.1 s else 0) = c.1.1 s
        by_cases hs : Finset.image s Finset.univ ∈ L₁
        · simp only [hs, ↓reduceIte]
        · simp only [hs, ↓reduceIte, c.1.eq_zero_of_not_mem hs]
      have hfinal : ∀ (B₁ : Set (Finset V)) (hB₁ : IsSubcomplex B₁)
          (h1 : B₁ = combBoundary K.faces L₁)
          (hc₁ : (⟨c.1.1, c.1.2.1, fun s hs ↦ c.1.eq_zero_of_mem (h1 ▸ hs), c.1.comp_perm⟩ :
            RelSimpCochain L₁ B₁ k) ∈ relSimpCocycleSubgroup (L := L₁) hB₁ k)
          (hin : incl₁ '' (Subtype.val ⁻¹' polyhedron K B₁) ⊆ combExterior K oK L₁),
          relASCohomologyMap incl₁ hin k β =
            simpToAS K hL₁ hB₁ k (QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL₁ hB₁ k)
              ⟨_, hc₁⟩) := by
        rintro _ _ rfl _ _; exact hβ_pull
      have hres_coc : relSimpCohomologyRestrict hL₂ hL₁ hM hL₁₂ k αM =
          QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL₁ (isSubcomplex_inter hL₁ hM) k)
            ⟨⟨c.1.1, c.1.2.1, fun s hs ↦ c.1.eq_zero_of_mem (hEq ▸ hs), c.1.comp_perm⟩,
              by rw [← hres_eq]; change relSimpCoboundary (isSubcomplex_inter hL₁ hM) k
                  (relSimpCochainRestrict k cM) = 0
                 rw [relSimpCoboundary_restrict hL₁ hM hL₁₂ k cM, hcM_coc, map_zero]⟩ := by
        change QuotientAddGroup.mk' _ _ = QuotientAddGroup.mk' _ _
        congr 1; exact Subtype.ext hres_eq
      rw [hres_coc]
      exact hfinal (L₁ ∩ M) (isSubcomplex_inter hL₁ hM) hEq _ _
    exact hrest_cM hL₁M
  have hincl_app := congrArg
    (relASCohomologyIncl (Set.preimage_mono (polyhedron_mono K hbd2M)) k) hM_eq
  rw [← simpToAS_incl K hL₂ (isSubcomplex_combBoundary (K := K.faces) hL₂) hM hbd2M k αM]
    at hincl_app
  have hLHS_eq : relASCohomologyIncl (Set.preimage_mono (polyhedron_mono K hbd2M)) k
      (relASCohomologyMap incl₂ hincl₂M k β) =
      relASCohomologyMap incl₂ hincl₂ k (relASCohomologyIncl (combExterior_anti K oK hL₁₂) k β) :=
    relASCohomologyIncl_comp_map incl₂ _ _ hincl₂M hincl₂ k β
  rw [hLHS_eq] at hincl_app
  exact hincl_app

/-- **Compactification-to-Compactly-Supported Acyclicity Bridge**: if the relative
Alexander–Spanier cohomology `H^k_AS(GromovCompactification oK, range (inr oK))` vanishes, then
compactly supported simplicial cohomology `H^k_c(K; ℤ)` vanishes! -/
theorem subsingleton_compactSimpCohomology_of_subsingleton_relASCohomology {V : Type u}
    [DecidableEq V] (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic K.oneSkeleton.WithGraphDist]
    (hfin : ∀ v : V, {τ ∈ K.faces | v ∈ τ}.Finite)
    (oK : K.SimplicialMetric) (k : ℕ)
    (hAS : Subsingleton (RelASCohomology (Metric.GromovCompactification oK)
      (Set.range (Metric.GromovCompactification.inr oK)) k)) :
    Subsingleton (CompactSimpCohomology (isSubcomplex_faces K) hfin k) := by
  let _ : K.oneSkeleton.LocallyFinite :=
    fun v ↦ (finite_neighborSet_of_star_finite K hfin v).fintype
  have _ : ProperSpace K.SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite K
  have _ : Metric.IsRoughlyGeodesicFrom oK := isRoughlyGeodesicFrom_simplicialMetric K oK
  let Y := Metric.GromovCompactification oK
  let ZY : Set Y := Set.range (Metric.GromovCompactification.inr oK)
  refine subsingleton_iff.mpr fun α β ↦ ?_
  have hzero : ∀ γ : CompactSimpCohomology (isSubcomplex_faces K) hfin k, γ = 0 := fun γ ↦ by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
      (compactSimpCoboundarySubgroup (isSubcomplex_faces K) hfin k) γ
    obtain ⟨Sf, hSf⟩ := c.1.2.2.2
    let S₁ : Set (Finset V) := {σ ∈ K.faces | σ ∈ Sf}
    have hS₁fin : S₁.Finite := Sf.finite_toSet.subset fun _ h ↦ h.2
    have hS₁ne : ∀ σ ∈ S₁, σ.Nonempty := fun _ h ↦ (K.isRelLowerSet_faces h.1).1
    let L₁ : Set (Finset V) := closedStarSubcomplex K S₁
    have hL₁ : IsSubcomplex L₁ := isSubcomplex_closedStarSubcomplex K S₁
    have hL₁K : L₁ ⊆ K.faces := closedStarSubcomplex_subset_faces K S₁
    have hL₁fin : L₁.Finite := finite_closedStarSubcomplex K hfin hS₁fin hS₁ne
    let f₁ : RelSimpCochain L₁ (combBoundary K.faces L₁) k :=
      ⟨c.1.1,
       fun s hs ↦ by
         by_cases hsK : Finset.image s Finset.univ ∈ K.faces
         · by_cases hsSf : Finset.image s Finset.univ ∈ Sf
           · exact (hs ⟨hsK, _, hsK, ⟨_, ⟨hsK, hsSf⟩, Finset.Subset.refl _⟩,
               Finset.Subset.refl _⟩).elim
           · exact hSf s hsSf
         · exact c.1.2.1 s hsK,
       fun s hs ↦ by
         by_cases hsSf : Finset.image s Finset.univ ∈ Sf
         · obtain ⟨hs1, τ, hτK, hτnot, hsub⟩ := hs
           exact (hτnot ⟨hτK, τ, hτK, ⟨_, ⟨hL₁K hs1, hsSf⟩, hsub⟩, Finset.Subset.refl _⟩).elim
         · exact hSf s hsSf,
       c.1.2.2.1⟩
    have hf₁_eq : relSimpToCompact hL₁K hL₁fin k f₁ = c.1 := by ext s; rfl
    have hf₁_coc : f₁ ∈ relSimpCocycleSubgroup (L := L₁)
        (isSubcomplex_combBoundary (K := K.faces) hL₁) k := by
      change relSimpCoboundary (isSubcomplex_combBoundary (K := K.faces) hL₁) k f₁ = 0
      have h := compactSimpCoboundary_relSimpToCompact hL₁ hL₁K hL₁fin hfin k f₁
      rw [hf₁_eq, show compactSimpCoboundary hfin k c.1 = 0 from c.2] at h
      ext s; exact (congrArg (fun u : CompactSimpCochain K.faces (k + 1) ↦ u.1 s) h).symm
    let α₁ : RelSimpCohomology hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k :=
      QuotientAddGroup.mk'
        (relSimpCoboundarySubgroup hL₁ (isSubcomplex_combBoundary (K := K.faces) hL₁) k)
        ⟨f₁, hf₁_coc⟩
    let β₁ : RelASCohomology Y (combExterior K oK L₁) k :=
      simpToCompactificationEquiv K hfin oK hL₁ hL₁K hL₁fin k α₁
    have hZY_sub : ZY ⊆ combExterior K oK L₁ := range_inr_subset_combExterior K oK L₁
    have hincl0 : relASCohomologyIncl hZY_sub k β₁ = 0 := Subsingleton.elim _ _
    cases k with
    | zero =>
      have hβ₁0 : β₁ = 0 := by
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk'_surjective
          (relASCoboundarySubgroup Y (combExterior K oK L₁) 0) β₁
        rw [← hd] at hincl0 ⊢
        rw [relASCohomologyIncl_mk, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff] at hincl0
        replace hincl0 := AddSubgroup.mem_bot.mp hincl0
        have hd0 : d.1.1 = 0 := by
          have := congrArg (fun u ↦ u.1.1) hincl0
          simpa [asCochainMap_id] using this
        have hd_zero : d = 0 := Subtype.ext (Subtype.ext hd0)
        rw [hd_zero, map_zero]
      have hα₁0 : α₁ = 0 := (simpToCompactificationEquiv K hfin oK hL₁ hL₁K hL₁fin 0).injective
        (hβ₁0.trans (map_zero _).symm)
      dsimp only [α₁] at hα₁0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hα₁0
      replace hα₁0 := AddSubgroup.mem_bot.mp hα₁0
      have hc0 : c = 0 := Subtype.ext (by ext s; exact congrArg (fun u ↦ u.1.1 s) hα₁0)
      rw [hc0, map_zero]
    | succ m =>
      have hK₁closed : IsClosed (combExterior K oK L₁) := isClosed_combExterior K oK L₁
      obtain ⟨δ, hδ⟩ := (relASTriple_exact_at_YB hK₁closed hZY_sub m β₁).mp hincl0
      have _ : CompactSpace (combExterior K oK L₁) :=
        isCompact_iff_compactSpace.mp hK₁closed.isCompact
      have hZY_closed_K₁ : IsClosed (Subtype.val ⁻¹' ZY : Set (combExterior K oK L₁)) :=
        (Metric.isClosedEmbedding_inr oK).isClosed_range.preimage continuous_subtype_val
      obtain ⟨WK₁, ψ, hψ_rel, hψ_coc, hWK₁_open, hZY_WK₁, hψ_vanish, hψ_eq⟩ :=
        relASCohomology_tautness hZY_closed_K₁ m δ
      obtain ⟨W, hW_open, hW_pre⟩ := isOpen_induced_iff.mp hWK₁_open
      have hZY_W : ZY ⊆ W := fun z hz ↦ by
        have hzK₁ : (⟨z, hZY_sub hz⟩ : combExterior K oK L₁) ∈ WK₁ := hZY_WK₁ hz
        rw [← hW_pre] at hzK₁; exact hzK₁
      obtain ⟨ξ, hξ⟩ :=
        Metric.exists_ball_compl_subset_of_isOpen_gromovCompactification oK hW_open hZY_W
      obtain ⟨u₀, _, hoK_u₀⟩ := AbstractSimplicialComplex.exists_vertex_dist_le_one K oK
      let N : ℕ := ⌈max ξ 0 + 3⌉₊
      let Sball : Set V := {v : V | K.oneSkeleton.dist u₀ v ≤ N}
      have hSball_fin : Sball.Finite := by
        have hfb : ∀ r : ℕ, {v : V | K.oneSkeleton.dist u₀ v ≤ r}.Finite := by
          intro r; induction r with
          | zero =>
            refine (Set.finite_singleton u₀).subset fun v hv ↦ ?_
            exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
              (Nat.le_zero.mp hv)).resolve_right
              (not_not.mpr (‹Fact K.oneSkeleton.Connected›.out u₀ v))).symm
          | succ r ihr =>
            have hstep : {v : V | K.oneSkeleton.dist u₀ v ≤ r + 1} ⊆
                {v : V | K.oneSkeleton.dist u₀ v ≤ r} ∪
                ⋃ w ∈ {v : V | K.oneSkeleton.dist u₀ v ≤ r},
                  K.oneSkeleton.neighborSet w := by
              intro v hv
              rcases Nat.lt_or_eq_of_le hv with hlt | heq
              · exact Or.inl (Nat.lt_succ_iff.mp hlt)
              · obtain ⟨p, hp⟩ :=
                  ‹Fact K.oneSkeleton.Connected›.out.exists_walk_length_eq_dist u₀ v
                cases hrev : p.reverse with
                | nil => simp at heq
                | @cons _ w _ hadj q =>
                  have hq_len : q.length = r := by
                    have := congrArg SimpleGraph.Walk.length hrev
                    simp only [SimpleGraph.Walk.length_reverse,
                      SimpleGraph.Walk.length_cons] at this
                    omega
                  exact Or.inr (Set.mem_biUnion
                    (by simpa [hq_len] using K.oneSkeleton.dist_le q.reverse) hadj.symm)
            exact (ihr.union (ihr.biUnion fun w _ ↦
              finite_neighborSet_of_star_finite K hfin w)).subset hstep
        exact hfb N
      let Lball : Set (Finset V) := {σ ∈ K.faces | (σ : Set V) ⊆ Sball}
      have hLball : IsSubcomplex Lball :=
        ⟨fun _ hσ ↦ (K.isRelLowerSet_faces hσ.1).1,
         fun {ρ σ} hσ hsub hne ↦ ⟨K.isRelLowerSet_faces.mem_of_le hσ.1 hsub hne,
           (Finset.coe_subset.mpr hsub).trans hσ.2⟩⟩
      have hLball_fin : Lball.Finite :=
        hSball_fin.toFinset.powerset.finite_toSet.subset fun σ hσ ↦
          Finset.mem_powerset.mpr fun v hv ↦ hSball_fin.mem_toFinset.mpr (hσ.2 hv)
      let L₂ : Set (Finset V) := L₁ ∪ Lball
      have hL₂ : IsSubcomplex L₂ := isSubcomplex_union hL₁ hLball
      have hL₁₂ : L₁ ⊆ L₂ := Set.subset_union_left
      have hL₂K : L₂ ⊆ K.faces := Set.union_subset hL₁K (fun _ h ↦ h.1)
      have hL₂fin : L₂.Finite := hL₁fin.union hLball_fin
      have hExt₂_sub_W : combExterior K oK L₂ ⊆ W := by
        intro z hz
        rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
        · by_cases hx : x ∈ Metric.ball oK ξ
          · exfalso
            refine hz ⟨x, combInterior_mono K Set.subset_union_right ?_, rfl⟩
            have hx_dist : ∀ v ∈ x.toRealization.1.support, K.oneSkeleton.dist u₀ v + 1 ≤ N :=
              fun v hv ↦ by
                have hv_le := AbstractSimplicialComplex.dist_vertex_le_of_mem_support K x hv
                have htri := dist_triangle4
                  (AbstractSimplicialComplex.SimplicialMetric.vertex K u₀) oK x
                  (AbstractSimplicialComplex.SimplicialMetric.vertex K v)
                rw [dist_comm (AbstractSimplicialComplex.SimplicialMetric.vertex K u₀) oK,
                  dist_comm oK x, AbstractSimplicialComplex.dist_vertex] at htri
                have hball_lt : dist x oK < ξ := Metric.mem_ball.mp hx
                have hN : max ξ 0 + 3 ≤ (N : ℝ) := Nat.le_ceil _
                have hξle : ξ ≤ max ξ 0 := le_max_left ξ 0
                have hcast : ((K.oneSkeleton.dist u₀ v + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
                  push_cast; linarith
                exact Nat.cast_le.mp hcast
            have hxLball : x.toRealization.1.support ∈ Lball :=
              ⟨AbstractSimplicialComplex.support_mem K x.toRealization,
               fun v hv ↦ le_trans (Nat.le_succ _) (hx_dist v hv)⟩
            refine ⟨hxLball, fun ⟨_, τ, hτK, hτnot, hsub⟩ ↦ hτnot ⟨hτK, fun w hwτ ↦ ?_⟩⟩
            obtain ⟨v, hvx⟩ := (K.isRelLowerSet_faces
              (AbstractSimplicialComplex.support_mem K x.toRealization)).1
            have hvw : K.oneSkeleton.dist v w ≤ 1 := by
              by_cases hEq : v = w
              · subst hEq; simp
              · have hpair : ({v, w} : Finset V) ∈ K.faces :=
                  K.isRelLowerSet_faces.mem_of_le hτK
                    (Finset.insert_subset (hsub hvx) (Finset.singleton_subset_iff.mpr hwτ))
                    (Finset.insert_nonempty v {w})
                have hadj : K.oneSkeleton.Adj v w :=
                  AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hEq, hpair⟩
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
            exact (‹Fact K.oneSkeleton.Connected›.out.dist_triangle
              (u := u₀) (v := v) (w := w)).trans
              (Nat.add_le_add_left hvw _ |>.trans (hx_dist v hvx))
          · exact hξ.2 ⟨x, hx, rfl⟩
        · exact hZY_W ⟨η, rfl⟩
      have hincl₂_zero : relASCohomologyIncl (combExterior_anti K oK hL₁₂) (m + 1) β₁ = 0 := by
        rw [← hδ, ← hψ_eq, relASTripleConnectingHom_mk, relASCohomologyIncl_mk,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          mem_relASCoboundarySubgroup_succ_iff]
        let dY : ASCochain Y m := asZeroExtendCochain hK₁closed m (asCochainMk ψ)
        have hdY_rel : dY ∈ relASCochainSubgroup Y (combExterior K oK L₂) m := by
          rw [← asRestrict_eq_zero_iff_mem]
          let j21 : C(combExterior K oK L₂, combExterior K oK L₁) :=
            ⟨fun x ↦ ⟨x.1, combExterior_anti K oK hL₁₂ x.2⟩,
              continuous_subtype_val.subtype_mk _⟩
          have hfac : asRestrict Y (combExterior K oK L₂) m dY =
              asCochainMap j21 m (asRestrict Y (combExterior K oK L₁) m dY) :=
            DFunLike.congr_fun (asCochainMap_comp
              (⟨Subtype.val, continuous_subtype_val⟩ : C(combExterior K oK L₁, Y)) j21 m) dY
          rw [hfac, asRestrict_asZeroExtendCochain, asCochainMap_asCochainMk,
            asCochainMk_eq_zero_iff]
          refine ⟨{univ}, by simp, by simp, fun _ _ t _ ↦ ?_⟩
          refine hψ_vanish (j21 ∘ t) ?_
          rintro _ ⟨i, rfl⟩
          rw [← hW_pre]
          exact hExt₂_sub_W (t i).2
        refine ⟨⟨dY, hdY_rel⟩, Subtype.ext ?_⟩
        change asCoboundary Y m dY =
          asCochainMap (ContinuousMap.id Y) (m + 1) (asCoboundary Y m dY)
        rw [asCochainMap_id]; rfl
      rw [simpToCompactificationEquiv_natural K hfin oK hL₁ hL₂ hL₁₂ hL₂K hL₂fin (m + 1) α₁]
        at hincl₂_zero
      have hα₂0 : relSimpZeroExtendCohomology (K := K.faces) hL₁ hL₂ hL₁₂ hL₂K (m + 1) α₁ = 0 :=
        (simpToCompactificationEquiv K hfin oK hL₂ hL₂K hL₂fin (m + 1)).injective
          (hincl₂_zero.trans (map_zero _).symm)
      obtain ⟨b₂, hb₂⟩ :=
        (relSimpZeroExtendCohomology_mk_succ_eq_zero_iff hL₁ hL₂ hL₁₂ hL₂K m ⟨f₁, hf₁_coc⟩).mp hα₂0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      refine ⟨relSimpToCompact hL₂K hL₂fin m b₂, ?_⟩
      rw [compactSimpCoboundary_relSimpToCompact hL₂ hL₂K hL₂fin hfin m b₂]
      ext s
      exact hb₂ s
  rw [hzero α, hzero β]

end CompactificationComparison

end PaperLib
