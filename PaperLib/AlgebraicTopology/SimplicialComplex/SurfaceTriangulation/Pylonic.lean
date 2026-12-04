module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Patch

/-!
# Pylonic Patch Structure on Surface Triangulations

Characterization of combinatorially irreducible once-punctured surface triangulations with
$\chi(K) \le 0$ via patch restoration `patchCone` and patch removal `vertexDelete`, including the
incidence of every combinatorial cable of $K^*$ on the central patch vertex `none` and uniqueness of
the pylonic vertex when $K^*$ has at least two distinct combinatorial cables.

## Main declarations

- Inside `AbstractSimplicialComplex.IsOncePuncturedSurfaceTriangulation`:
  `patchCone_cable_incident_none`, `isPylonicVertex_none_of_not_irreducible`,
  `isPylonicVertex_iff_eq_none_of_two_cables`, `isCombinatoriallyIrreducible_iff_patchCone`.
- Inside `AbstractSimplicialComplex.IsClosedSurfaceTriangulation`:
  `irreducible_vertexDelete_of_irreducible`,
  `irreducible_vertexDelete_of_isPylonicVertex`.
-/

public section

namespace AbstractSimplicialComplex

section PylonicPatch

variable {ι : Type*} {K R : AbstractSimplicialComplex ι}

private lemma card_triple [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma map_some_triple [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι).map Function.Embedding.some = {some a, some b, some c} := by
  ext x; simp

private lemma inNonfacialTriangle_of_isBoundaryThreeCycle_of_eulerChar_le_zero
    (hK : K.IsOncePuncturedSurfaceTriangulation) (hchi : K.eulerChar ≤ 0)
    (h3 : K.IsBoundaryThreeCycle) {u v : ι} (hbe : K.IsBoundaryEdge u v) :
    K.InNonfacialTriangle u v := by
  classical
  have hsurf := hK.isSurfaceTriangulation
  have hbdry := hK.pseudomanifoldBoundary_isLinkCycle
  have _ : Finite ι := hsurf.finite; let _ := Fintype.ofFinite ι
  have hBcard : (K.pseudomanifoldBoundary 2).vertices.ncard = 3 := by
    rw [show (K.pseudomanifoldBoundary 2).vertices = {x | K.IsBoundaryVertex x} from
      Set.ext fun _ ↦ hsurf.isBoundaryVertex_iff_mem_vertices_pseudomanifoldBoundary.symm]
    exact isBoundaryThreeCycle_iff.mp h3
  have hadj_uv := oneSkeleton_pseudomanifoldBoundary_adj_iff.mpr hbe
  have huv := (oneSkeleton_adj.mp (isBoundaryEdge_iff.mp hbe).1).1
  have huB := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj_uv.symm
  have hvB := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj_uv
  obtain ⟨hfinB, -, -, -, hdegB⟩ := PreAbstractSimplicialComplex.isLinkCycle_iff.mp hbdry
  obtain ⟨w₁, w₂, hw₁₂, hnbu⟩ := Set.ncard_eq_two.mp (hdegB u huB)
  have hv_mem : v = w₁ ∨ v = w₂ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (hnbu ▸ hadj_uv : v ∈ ({w₁, w₂} : Set ι))
  obtain ⟨w, hwu, hwv, hadj_uw⟩ : ∃ w, w ≠ u ∧ w ≠ v ∧
      (K.pseudomanifoldBoundary 2).oneSkeleton.Adj u w := by
    rcases hv_mem with rfl | rfl
    · have h : (K.pseudomanifoldBoundary 2).oneSkeleton.Adj u w₂ :=
        show w₂ ∈ {x | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj u x} from hnbu.symm ▸ by simp
      exact ⟨w₂, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp h).1.symm, hw₁₂.symm, h⟩
    · have h : (K.pseudomanifoldBoundary 2).oneSkeleton.Adj u w₁ :=
        show w₁ ∈ {x | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj u x} from hnbu.symm ▸ by simp
      exact ⟨w₁, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp h).1.symm, hw₁₂, h⟩
  have hB_eq : (K.pseudomanifoldBoundary 2).vertices = {u, v, w} := by
    have hsub : ({u, v, w} : Set ι) ⊆ (K.pseudomanifoldBoundary 2).vertices := by
      intro x hx; rcases hx with rfl | rfl | rfl
      · exact huB
      · exact hvB
      · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj_uw
    have hc3 : ({u, v, w} : Set ι).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [huv, hwu.symm]) (Set.toFinite _),
        Set.ncard_pair hwv.symm]
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfinB).symm
  have hadj_vw : (K.pseudomanifoldBoundary 2).oneSkeleton.Adj v w := by
    have hsub : {x | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj v x} ⊆ {u, w} := fun x hx ↦ by
      have hxB : x ∈ ({u, v, w} : Set ι) :=
        hB_eq ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hx
      have hxv := (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hx).1.symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxB ⊢; tauto
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_pair hwu.symm, hdegB v hvB]) (Set.toFinite _)
    exact show w ∈ {x | (K.pseudomanifoldBoundary 2).oneSkeleton.Adj v x} from heq.symm ▸ by simp
  have hbe_uw := oneSkeleton_pseudomanifoldBoundary_adj_iff.mp hadj_uw
  have hbe_vw := oneSkeleton_pseudomanifoldBoundary_adj_iff.mp hadj_vw
  refine inNonfacialTriangle_iff.mpr ⟨w, isNonfacialTriangle_iff_not_mem.mpr
    ⟨huv, hwv.symm, hwu.symm, (isBoundaryEdge_iff.mp hbe).1,
      (isBoundaryEdge_iff.mp hbe_vw).1, (isBoundaryEdge_iff.mp hbe_uw).1, fun htri ↦ ?_⟩⟩
  have hno_adj : ∀ τ ∈ K.toPreAbstractSimplicialComplex, τ.card = 3 →
      ¬ PreAbstractSimplicialComplex.RidgeAdjacent 2 ({u, v, w} : Finset ι) τ :=
    fun τ hτK hτc hr ↦ by
      obtain ⟨hne, hcard2⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hr
      obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hcard2
      have ha : a ∈ ({u, v, w} : Finset ι) :=
        Finset.inter_subset_left (hab_eq.symm ▸ (by simp : a ∈ ({a, b} : Finset ι)))
      have hb : b ∈ ({u, v, w} : Finset ι) :=
        Finset.inter_subset_left (hab_eq.symm ▸ (by simp : b ∈ ({a, b} : Finset ι)))
      have hbe_ab : K.IsBoundaryEdge a b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact (hab rfl).elim | exact hbe | exact hbe_uw | exact hbe_vw |
            exact isBoundaryEdge_comm.mp hbe | exact isBoundaryEdge_comm.mp hbe_uw |
            exact isBoundaryEdge_comm.mp hbe_vw
      obtain ⟨σ₀, hσ₀⟩ := Set.encard_eq_one.mp (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp
        (isBoundaryEdge_iff_isBoundaryRidge.mp hbe_ab)).2
      have h1 : ({u, v, w} : Finset ι) = σ₀ := Set.mem_singleton_iff.mp (hσ₀ ▸
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨htri, hab_eq ▸ Finset.inter_subset_left, card_triple huv hwu.symm hwv.symm⟩)
      have h2 : τ = σ₀ := Set.mem_singleton_iff.mp (hσ₀ ▸
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨hτK, hab_eq ▸ Finset.inter_subset_right, hτc⟩)
      exact hne (h1.trans h2.symm)
  let Tri := {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3}
  let t₀ : Tri := ⟨{u, v, w}, htri, card_triple huv hwu.symm hwv.symm⟩
  have hall_tri : ∀ t : Tri, t = t₀ := fun t ↦
    ((PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
      (isPseudomanifold_iff.mp hsurf.isPseudomanifold_two)).2 t₀ t).rec rfl
      fun {_ c} _ hyz ih ↦ (hno_adj c.1 c.2.1 c.2.2 (by subst ih; exact hyz)).elim
  have hcard_le : Nat.card ι ≤ 3 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Finset.card_le_card fun x _ ↦ ?_).trans (card_triple huv hwu.symm hwv.symm).le
    obtain ⟨σ, hσK, hsub, hσc⟩ := hsurf.isPure_two.exists_coface (K.singleton_mem x)
    have hσeq : σ = {u, v, w} := congrArg Subtype.val (hall_tri ⟨σ, hσK, hσc⟩)
    exact hσeq ▸ hsub (by simp)
  have h6 := hK.isClosedSurfaceTriangulation_patchCone.six_le_natCard_of_eulerChar_le_one
    (by rw [hK.eulerChar_patchCone]; omega)
  have hopt : Nat.card (Option ι) = Nat.card ι + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_option
  omega

/-- On a combinatorially irreducible once-punctured surface triangulation with $\chi(K) \le 0$,
every combinatorial cable of `K.patchCone` is incident to the central patch vertex `none`. -/
theorem IsOncePuncturedSurfaceTriangulation.patchCone_cable_incident_none
    (hK : K.IsOncePuncturedSurfaceTriangulation) (hchi : K.eulerChar ≤ 0)
    (hirr : K.IsCombinatoriallyIrreducible) {a b : Option ι}
    (hc : K.patchCone.IsCombinatorialCable a b) : a = none ∨ b = none := by
  classical
  cases a with
  | none => exact Or.inl rfl
  | some u => cases b with
    | none => exact Or.inr rfl
    | some v =>
      exfalso
      have hadj := oneSkeleton_patchCone_adj_some_some.mp (isCombinatorialCable_iff.mp hc).1
      have hrod : K.IsCombinatorialRod u v := by
        by_contra hnr
        exact isCombinatoriallyIrreducible_iff.mp hirr u v
          (isCombinatorialCable_iff.mpr ⟨hadj, hnr⟩)
      have hnf_lift : K.InNonfacialTriangle u v →
          K.patchCone.InNonfacialTriangle (some u) (some v) := by
        intro hnf; obtain ⟨w, hw⟩ := inNonfacialTriangle_iff.mp hnf
        obtain ⟨h1, h2, h3, ha1, ha2, ha3, hnm⟩ := isNonfacialTriangle_iff_not_mem.mp hw
        refine inNonfacialTriangle_iff.mpr ⟨some w, isNonfacialTriangle_iff_not_mem.mpr
          ⟨(Option.some_injective ι).ne h1, (Option.some_injective ι).ne h2,
            (Option.some_injective ι).ne h3, oneSkeleton_patchCone_adj_some_some.mpr ha1,
            oneSkeleton_patchCone_adj_some_some.mpr ha2,
            oneSkeleton_patchCone_adj_some_some.mpr ha3, fun hmem ↦ hnm ?_⟩⟩
        exact map_some_mem_patchCone_iff.mp (map_some_triple u v w ▸ hmem)
      have hnf_cone : K.patchCone.InNonfacialTriangle (some u) (some v) := by
        rcases (hK.isCombinatorialRod_iff.mp hrod).2 with hnf | hch | ⟨hbe, h3⟩
        · exact hnf_lift hnf
        · obtain ⟨huv_adj, hbu, hbv, hnotbe⟩ := isBoundaryChord_iff.mp hch
          have huv_ne := (oneSkeleton_adj.mp huv_adj).1
          refine inNonfacialTriangle_iff.mpr ⟨none, isNonfacialTriangle_iff_not_mem.mpr
            ⟨(Option.some_injective ι).ne huv_ne, by simp, by simp,
              oneSkeleton_patchCone_adj_some_some.mpr huv_adj,
              (oneSkeleton_patchCone_adj_none_some.mpr (Or.inl hbv)).symm,
              (oneSkeleton_patchCone_adj_none_some.mpr (Or.inl hbu)).symm, fun hmem ↦ hnotbe ?_⟩⟩
          have htri : ({none, some u, some v} : Finset (Option ι)) ∈ K.patchCone :=
            (show ({none, some u, some v} : Finset (Option ι)) = {some u, some v, none} by
              ext t; simp; tauto) ▸ hmem
          exact (triple_none_some_mem_patchCone_iff huv_ne).mp htri
        · exact hnf_lift
            (inNonfacialTriangle_of_isBoundaryThreeCycle_of_eulerChar_le_zero hK hchi h3 hbe)
      exact (isCombinatorialCable_iff.mp hc).2
        ((hK.isClosedSurfaceTriangulation_patchCone
          |>.isCombinatorialRod_iff_of_eulerChar_le_one
            (by rw [hK.eulerChar_patchCone]; omega)).mpr hnf_cone)

/-- If `K` is a combinatorially irreducible once-punctured surface triangulation with
$\chi(K) \le 0$ and `K.patchCone` is not irreducible, then `none` is a pylonic vertex of
`K.patchCone`. -/
theorem IsOncePuncturedSurfaceTriangulation.isPylonicVertex_none_of_not_irreducible
    (hK : K.IsOncePuncturedSurfaceTriangulation) (hchi : K.eulerChar ≤ 0)
    (hirr : K.IsCombinatoriallyIrreducible) (hnot : ¬ K.patchCone.IsCombinatoriallyIrreducible) :
    K.patchCone.IsPylonicVertex none :=
  isPylonicVertex_iff.mpr ⟨by
      by_contra hno; push Not at hno; exact hnot (isCombinatoriallyIrreducible_iff.mpr hno),
    fun _ _ hc ↦ (hK.patchCone_cable_incident_none hchi hirr hc).imp Eq.symm Eq.symm⟩

/-- On a combinatorially irreducible once-punctured surface triangulation with $\chi(K) \le 0$, if
`K.patchCone` admits at least two distinct combinatorial cables, then the central patch vertex
`none` is the unique pylonic vertex of `K.patchCone`. -/
theorem IsOncePuncturedSurfaceTriangulation.isPylonicVertex_iff_eq_none_of_two_cables
    (hK : K.IsOncePuncturedSurfaceTriangulation) (hchi : K.eulerChar ≤ 0)
    (hirr : K.IsCombinatoriallyIrreducible) {a₁ b₁ a₂ b₂ : Option ι}
    (hc₁ : K.patchCone.IsCombinatorialCable a₁ b₁) (hc₂ : K.patchCone.IsCombinatorialCable a₂ b₂)
    (hdiff : ¬ (a₁ = a₂ ∧ b₁ = b₂) ∧ ¬ (a₁ = b₂ ∧ b₁ = a₂)) (q : Option ι) :
    K.patchCone.IsPylonicVertex q ↔ q = none := by
  have hnone := hK.isPylonicVertex_none_of_not_irreducible hchi hirr
    fun h ↦ isCombinatoriallyIrreducible_iff.mp h a₁ b₁ hc₁
  exact ⟨fun hq ↦ hq.unique_of_two_cables hnone hc₁ hc₂ hdiff, fun hq ↦ hq ▸ hnone⟩

private lemma isCombinatoriallyIrreducible_vertexDelete_of_no_disjoint_cable
    (hR : R.IsClosedSurfaceTriangulation) (hchi : R.eulerChar ≤ 1) (p : ι)
    (hno : ∀ u v : ι, u ≠ p → v ≠ p → ¬ R.IsCombinatorialCable u v) :
    (R.vertexDelete p).IsCombinatoriallyIrreducible := by
  classical
  have hK := hR.isOncePuncturedSurfaceTriangulation_vertexDelete p
  refine isCombinatoriallyIrreducible_iff.mpr fun u v hc ↦ ?_
  have hadjK := (isCombinatorialCable_iff.mp hc).1
  have hrodR : R.IsCombinatorialRod u.1 v.1 := by
    by_contra hnr
    exact hno u.1 v.1 u.2 v.2
      (isCombinatorialCable_iff.mpr ⟨oneSkeleton_vertexDelete_adj_iff.mp hadjK, hnr⟩)
  obtain ⟨w, hw⟩ := inNonfacialTriangle_iff.mp
    ((hR.isCombinatorialRod_iff_of_eulerChar_le_one hchi).mp hrodR)
  obtain ⟨h1, h2, h3, _, ha2, ha3, hnm⟩ := isNonfacialTriangle_iff_not_mem.mp hw
  refine (isCombinatorialCable_iff.mp hc).2 (hK.isCombinatorialRod_iff.mpr ⟨hadjK, ?_⟩)
  by_cases hwp : w = p
  · subst hwp
    have hbv : ∀ z : {x : ι // x ≠ w}, R.oneSkeleton.Adj w z.1 →
        (R.vertexDelete w).IsBoundaryVertex z := fun z hwz ↦ by
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by
        rw [(PreAbstractSimplicialComplex.isLinkCycle_iff.mp
          (isInteriorVertex_iff.mp (hR.isInteriorVertex w))).2.2.2.2 z.1
          (mem_vertices_vertexLink_iff.mpr hwz)]; decide :
        ({x | (R.vertexLink w).oneSkeleton.Adj z.1 x}).ncard ≠ 0)
      exact hK.isSurfaceTriangulation.isBoundaryVertex_iff_exists_isBoundaryEdge.mpr
        ⟨⟨b, (oneSkeleton_vertexLink_adj_iff.mp hb).2.2.1.symm⟩,
          (hR.isBoundaryEdge_vertexDelete_iff w).mpr hb⟩
    refine Or.inr (Or.inl (isBoundaryChord_iff.mpr
      ⟨hadjK, hbv u ha3.symm, hbv v ha2.symm, fun hbe ↦ ?_⟩))
    have htri :=
      (oneSkeleton_vertexLink_adj_iff.mp ((hR.isBoundaryEdge_vertexDelete_iff w).mp hbe)).2.2.2
    exact hnm ((show ({u.1, v.1, w} : Finset ι) = {w, u.1, v.1} by ext t; simp; tauto) ▸ htri)
  · refine Or.inl (inNonfacialTriangle_iff.mpr ⟨⟨w, hwp⟩, isNonfacialTriangle_iff_not_mem.mpr
      ⟨fun h ↦ h1 (congrArg Subtype.val h), fun h ↦ h2 (congrArg Subtype.val h),
        fun h ↦ h3 (congrArg Subtype.val h), hadjK,
        oneSkeleton_vertexDelete_adj_iff.mpr ha2, oneSkeleton_vertexDelete_adj_iff.mpr ha3,
        fun hmem ↦ hnm ?_⟩⟩)
    exact (by ext t; simp : ({u, v, ⟨w, hwp⟩} : Finset {x : ι // x ≠ p}).map
      (Function.Embedding.subtype _) = {u.1, v.1, w}) ▸ mem_vertexDelete_iff.mp hmem

/-- Deleting any vertex from a combinatorially irreducible closed surface triangulation with
$\chi(R) \le 1$ yields a combinatorially irreducible once-punctured surface triangulation. -/
theorem IsClosedSurfaceTriangulation.irreducible_vertexDelete_of_irreducible
    (hR : R.IsClosedSurfaceTriangulation) (hchi : R.eulerChar ≤ 1)
    (hirr : R.IsCombinatoriallyIrreducible) (p : ι) :
    (R.vertexDelete p).IsCombinatoriallyIrreducible :=
  isCombinatoriallyIrreducible_vertexDelete_of_no_disjoint_cable hR hchi p
    fun u v _ _ ↦ isCombinatoriallyIrreducible_iff.mp hirr u v

/-- Deleting a pylonic vertex from a closed surface triangulation with $\chi(R) \le 1$ yields a
combinatorially irreducible once-punctured surface triangulation. -/
theorem IsClosedSurfaceTriangulation.irreducible_vertexDelete_of_isPylonicVertex
    (hR : R.IsClosedSurfaceTriangulation) (hchi : R.eulerChar ≤ 1) {p : ι}
    (hp : R.IsPylonicVertex p) :
    (R.vertexDelete p).IsCombinatoriallyIrreducible :=
  isCombinatoriallyIrreducible_vertexDelete_of_no_disjoint_cable hR hchi p fun u v hup hvp hc ↦
    ((isPylonicVertex_iff.mp hp).2 u v hc).elim (fun h ↦ hup h.symm) fun h ↦ hvp h.symm

/-- A once-punctured surface triangulation with $\chi(K) \le 0$ is combinatorially irreducible iff
its patch restoration `K.patchCone` is either combinatorially irreducible or has `none` as a
pylonic vertex. -/
theorem IsOncePuncturedSurfaceTriangulation.isCombinatoriallyIrreducible_iff_patchCone
    (hK : K.IsOncePuncturedSurfaceTriangulation) (hchi : K.eulerChar ≤ 0) :
    K.IsCombinatoriallyIrreducible ↔
      K.patchCone.IsCombinatoriallyIrreducible ∨ K.patchCone.IsPylonicVertex none := by
  refine ⟨fun hirr ↦ by_cases Or.inl fun hc ↦
      Or.inr (hK.isPylonicVertex_none_of_not_irreducible hchi hirr hc), fun h ↦ ?_⟩
  have hclosed := hK.isClosedSurfaceTriangulation_patchCone
  have hchi' : K.patchCone.eulerChar ≤ 1 := by rw [hK.eulerChar_patchCone]; omega
  exact (isCombinatoriallyIrreducible_iff_of_simplicialEquiv (vertexDeletePatchConeEquiv K)).mpr
    (h.elim (fun hirr ↦ hclosed.irreducible_vertexDelete_of_irreducible hchi' hirr none)
      fun hp ↦ hclosed.irreducible_vertexDelete_of_isPylonicVertex hchi' hp)

end PylonicPatch

end AbstractSimplicialComplex
