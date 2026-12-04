module

public import PaperLib.AlgebraicTopology.Cohomology.AlternatingSimpCohomology
public import PaperLib.AlgebraicTopology.Cohomology.ASHomotopyInvariance
public import PaperLib.AlgebraicTopology.Cohomology.ASTautnessExcision
public import PaperLib.AlgebraicTopology.SimplicialComplex.RealizationMetric

/-!
# Simplicial-to-Alexander–Spanier Comparison on Finite Subcomplexes

This module proves the natural isomorphism between alternating integral simplicial cohomology
`RelSimpCohomology` and relative Alexander–Spanier cohomology `RelASCohomology` on every finite
subcomplex pair `(L, A)` of a connected simplicial complex `K` equipped with its simplicial metric
`K.SimplicialMetric`.

## Main declarations

- `PaperLib.polyhedron`, `PaperLib.isCompact_polyhedron`, `PaperLib.isClosed_polyhedron`.
- `PaperLib.baryArgmax`, `PaperLib.exists_ball_baryArgmax_mem_support`.
- `PaperLib.simpToASCochain`, `PaperLib.simpToAS`, `PaperLib.simpToAS_bijective`.

## References

- E. H. Spanier, *Algebraic Topology*, McGraw–Hill (1966), Chapter 6, Sections 4–6.
-/

public section

open Set Topology AlgebraicTopology TauCeti TauCeti.SetLike

namespace PaperLib

universe u

/-! ### 1. Polyhedra, Barycentric Argmax, and Simplex Cone Contractions -/

section PolyhedraAndCones

/-- The full face set `K.faces` of an `AbstractSimplicialComplex` is a subcomplex. -/
theorem isSubcomplex_faces {V : Type u} (K : AbstractSimplicialComplex V) :
    IsSubcomplex K.faces :=
  ⟨fun _ hσ ↦ (K.isRelLowerSet_faces hσ).1,
   fun hτ hsub hne ↦ K.isRelLowerSet_faces.mem_of_le hτ hsub hne⟩

/-- The polyhedron `|L|` of a set of simplices `L` inside `K.SimplicialMetric`. -/
@[expose] def polyhedron {V : Type u} (K : AbstractSimplicialComplex V) (L : Set (Finset V)) :
    Set K.SimplicialMetric :=
  {x | x.toRealization.1.support ∈ L}

theorem polyhedron_mono {V : Type u} (K : AbstractSimplicialComplex V) {L₁ L₂ : Set (Finset V)}
    (h : L₁ ⊆ L₂) : polyhedron K L₁ ⊆ polyhedron K L₂ :=
  fun _ hx ↦ h hx

theorem polyhedron_union {V : Type u} (K : AbstractSimplicialComplex V) (L₁ L₂ : Set (Finset V)) :
    polyhedron K (L₁ ∪ L₂) = polyhedron K L₁ ∪ polyhedron K L₂ := rfl

theorem polyhedron_inter {V : Type u} (K : AbstractSimplicialComplex V) (L₁ L₂ : Set (Finset V)) :
    polyhedron K (L₁ ∩ L₂) = polyhedron K L₁ ∩ polyhedron K L₂ := rfl

theorem polyhedron_empty {V : Type u} (K : AbstractSimplicialComplex V) :
    polyhedron K ∅ = ∅ := rfl

theorem vertex_mem_polyhedron_iff {V : Type u} (K : AbstractSimplicialComplex V)
    {L : Set (Finset V)} (v : V) :
    AbstractSimplicialComplex.SimplicialMetric.vertex K v ∈ polyhedron K L ↔
      ({v} : Finset V) ∈ L :=
  by simp [polyhedron, AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex]

/-- The polyhedron of a finite subcomplex `L ⊆ K.faces` is compact in `K.SimplicialMetric`. -/
theorem isCompact_polyhedron {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] {L : Set (Finset V)} (hL : IsSubcomplex L)
    (hLK : L ⊆ K.faces) (hLfin : L.Finite) :
    IsCompact (polyhedron K L) := by
  let Lpre : PreAbstractSimplicialComplex V :=
    { faces := L
      isRelLowerSet_faces := fun {σ} hσ ↦
        ⟨hL.nonempty hσ, fun {τ} hsub hne ↦ hL.subset_mem hσ hsub hne⟩ }
  have hC : IsCompact (AbstractSimplicialComplex.SimplicialMetric.ofRealization ''
      {x : K.Realization | x.1.support ∈ Lpre}) :=
    (K.isCompact_setOf_support_mem (show Lpre ≤ K.toPreAbstractSimplicialComplex from hLK)
      hLfin).image (AbstractSimplicialComplex.continuous_ofRealization K)
  convert hC using 1
  ext x
  exact ⟨fun hx ↦ ⟨x.toRealization, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

/-- The polyhedron of a finite subcomplex `L ⊆ K.faces` is closed in `K.SimplicialMetric`. -/
theorem isClosed_polyhedron {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] {L : Set (Finset V)} (hL : IsSubcomplex L)
    (hLK : L ⊆ K.faces) (hLfin : L.Finite) :
    IsClosed (polyhedron K L) :=
  (isCompact_polyhedron K hL hLK hLfin).isClosed

/-- Barycentric argmax vertex selector `baryArgmax K : K.SimplicialMetric → V`, choosing a vertex
in `x.toRealization.1.support` maximizing the barycentric coordinate. -/
noncomputable def baryArgmax {V : Type u} (K : AbstractSimplicialComplex V)
    (x : K.SimplicialMetric) : V :=
  Classical.choose (Finset.exists_max_image x.toRealization.1.support
    (fun w ↦ x.toRealization.1 w)
    (K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K x.toRealization)).1)

theorem baryArgmax_mem_support {V : Type u} (K : AbstractSimplicialComplex V)
    (x : K.SimplicialMetric) :
    baryArgmax K x ∈ x.toRealization.1.support :=
  (Classical.choose_spec (Finset.exists_max_image x.toRealization.1.support
    (fun w ↦ x.toRealization.1 w)
    (K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K x.toRealization)).1)).1

theorem le_baryArgmax {V : Type u} (K : AbstractSimplicialComplex V)
    (x : K.SimplicialMetric) {w : V} (hw : w ∈ x.toRealization.1.support) :
    x.toRealization.1 w ≤ x.toRealization.1 (baryArgmax K x) :=
  (Classical.choose_spec (Finset.exists_max_image x.toRealization.1.support
    (fun w ↦ x.toRealization.1 w)
    (K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K x.toRealization)).1)).2 w hw

@[simp]
theorem baryArgmax_vertex {V : Type u} (K : AbstractSimplicialComplex V) (v : V) :
    baryArgmax K (AbstractSimplicialComplex.SimplicialMetric.vertex K v) = v := by
  have h := baryArgmax_mem_support K (AbstractSimplicialComplex.SimplicialMetric.vertex K v)
  rw [AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex,
    AbstractSimplicialComplex.support_vertex, Finset.mem_singleton] at h
  exact h

/-- **Barycentric argmax locality**: around every point `x : K.SimplicialMetric`, there exists an
open ball `Metric.ball x ε` on which `baryArgmax K` takes values inside `x.toRealization.1.support`.
-/
theorem exists_ball_baryArgmax_mem_support {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] (x : K.SimplicialMetric) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, baryArgmax K y ∈ x.toRealization.1.support := by
  obtain ⟨v₀, hv₀⟩ :=
    (K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K x.toRealization)).1
  have hpos : 0 < x.toRealization.1 v₀ :=
    AbstractSimplicialComplex.Realization.pos_of_mem_support K x.toRealization hv₀
  refine ⟨x.toRealization.1 v₀ / 2, half_pos hpos, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  have hv₀_diff : |y.toRealization.1 v₀ - x.toRealization.1 v₀| ≤ dist y x :=
    AbstractSimplicialComplex.abs_sub_le_dist K y x v₀
  have hyv₀ : x.toRealization.1 v₀ / 2 < y.toRealization.1 v₀ := by
    linarith [(abs_sub_le_iff.mp hv₀_diff).2]
  have hv₀_supp : v₀ ∈ y.toRealization.1.support :=
    Finsupp.mem_support_iff.mpr (ne_of_gt (lt_trans (half_pos hpos) hyv₀))
  have hmax : x.toRealization.1 v₀ / 2 < y.toRealization.1 (baryArgmax K y) :=
    lt_of_lt_of_le hyv₀ (le_baryArgmax K y hv₀_supp)
  by_contra hnot
  have hx0 : x.toRealization.1 (baryArgmax K y) = 0 :=
    Finsupp.notMem_support_iff.mp hnot
  have hdiff : |y.toRealization.1 (baryArgmax K y) - x.toRealization.1 (baryArgmax K y)| ≤
      dist y x := AbstractSimplicialComplex.abs_sub_le_dist K y x (baryArgmax K y)
  rw [hx0, sub_zero] at hdiff
  linarith [(abs_le.mp hdiff).2]

private lemma simplexConeHomotopy_supp {V : Type u}
    (K : AbstractSimplicialComplex V)
    {σ : Finset V} {v₀ : V} (hv₀ : v₀ ∈ σ)
    (p : unitInterval × polyhedron K (simplexSubcomplex σ)) :
    ((1 - (p.1 : ℝ)) • p.2.1.toRealization.1 + (p.1 : ℝ) • Finsupp.single v₀ (1 : ℝ)).support ⊆
      σ := fun w hw ↦ by
  classical
  have h1 := Finsupp.support_add hw
  rcases Finset.mem_union.mp h1 with hL | hR
  · exact p.2.2.2 (Finsupp.support_smul hL)
  · have hwv : w = v₀ := by
      have h2 := Finsupp.support_smul hR
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h2
      exact h2
    exact hwv ▸ hv₀

private lemma simplexConeHomotopy_mem {V : Type u}
    (K : AbstractSimplicialComplex V)
    {σ : Finset V} (hσK : σ ∈ K.faces) {v₀ : V} (hv₀ : v₀ ∈ σ)
    (p : unitInterval × polyhedron K (simplexSubcomplex σ)) :
    ((1 - (p.1 : ℝ)) • p.2.1.toRealization.1 + (p.1 : ℝ) • Finsupp.single v₀ (1 : ℝ)) ∈
      (AbstractSimplicialComplex.standardGeometricComplex K).space := by
  classical
  refine AbstractSimplicialComplex.mem_realization_iff.mpr ⟨σ, hσK, ?_⟩
  have hx_sub : p.2.1.toRealization.1.support ⊆ σ := p.2.2.2
  rw [Finset.coe_image]
  have hx_hull : p.2.1.toRealization.1 ∈
      convexHull ℝ ((fun v : V ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set V)) := by
    refine convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hx_sub)) ?_
    simpa only [Finset.coe_image, AbstractSimplicialComplex.carrier_val] using
      AbstractSimplicialComplex.mem_convexHull_carrier K p.2.1.toRealization
  have hv₀_hull : Finsupp.single v₀ (1 : ℝ) ∈
      convexHull ℝ ((fun v : V ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set V)) :=
    subset_convexHull ℝ _ ⟨v₀, hv₀, rfl⟩
  exact convex_convexHull ℝ _ hx_hull hv₀_hull (by linarith [p.1.2.2]) p.1.2.1 (by ring)

private lemma simplexConeHomotopy_continuous {V : Type u}
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {σ : Finset V} (hσK : σ ∈ K.faces) {v₀ : V} (hv₀ : v₀ ∈ σ) :
    Continuous (fun p : unitInterval × polyhedron K (simplexSubcomplex σ) ↦
      AbstractSimplicialComplex.SimplicialMetric.ofRealization
        ⟨(1 - (p.1 : ℝ)) • p.2.1.toRealization.1 + (p.1 : ℝ) • Finsupp.single v₀ (1 : ℝ),
          simplexConeHomotopy_mem K hσK hv₀ p⟩) := by
  classical
  let fval : unitInterval × polyhedron K (simplexSubcomplex σ) → V →₀ ℝ := fun p ↦
    (1 - (p.1 : ℝ)) • p.2.1.toRealization.1 + (p.1 : ℝ) • Finsupp.single v₀ (1 : ℝ)
  rw [Metric.continuous_iff]
  intro p ε hε
  let M : ℝ := (σ.card : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / (2 * M), by positivity, fun q hq ↦ ?_⟩
  have hsame : AbstractSimplicialComplex.SameSimplex K
      ⟨fval q, simplexConeHomotopy_mem K hσK hv₀ q⟩
      ⟨fval p, simplexConeHomotopy_mem K hσK hv₀ p⟩ :=
    ⟨σ, hσK, Finset.coe_subset.mpr (simplexConeHomotopy_supp K hv₀ q),
      Finset.coe_subset.mpr (simplexConeHomotopy_supp K hv₀ p)⟩
  have hle := AbstractSimplicialComplex.dist_le_l1HalfDist_of_sameSimplex K hsame
  have hdist_q : dist q.1 p.1 < ε / (2 * M) := (le_max_left _ _).trans_lt hq
  have hdist_x : dist q.2.1 p.2.1 < ε / (2 * M) := (le_max_right _ _).trans_lt hq
  have hsum_le : AbstractSimplicialComplex.l1HalfDist K
      ⟨fval q, simplexConeHomotopy_mem K hσK hv₀ q⟩
      ⟨fval p, simplexConeHomotopy_mem K hσK hv₀ p⟩ ≤ (σ.card : ℝ) * (ε / (2 * M)) := by
    rw [AbstractSimplicialComplex.l1HalfDist_def]
    have hsub_u : (fval q - fval p).support ⊆ σ :=
      Finsupp.support_sub.trans
        (Finset.union_subset (simplexConeHomotopy_supp K hv₀ q) (simplexConeHomotopy_supp K hv₀ p))
    have hsum_eq : (fval q - fval p).sum (fun _ r ↦ |r|) =
        ∑ w ∈ (fval q - fval p).support, |fval q w - fval p w| := by
      simp [Finsupp.sum]
    have hsum1 : ∑ w ∈ (fval q - fval p).support, |fval q w - fval p w| ≤
        ∑ w ∈ σ, |fval q w - fval p w| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ abs_nonneg _
    have hterm : ∀ w ∈ σ, |fval q w - fval p w| ≤ 2 * (ε / (2 * M)) := fun w _ ↦ by
      have hcoord : |q.2.1.toRealization.1 w - p.2.1.toRealization.1 w| ≤ dist q.2.1 p.2.1 :=
        AbstractSimplicialComplex.abs_sub_le_dist K q.2.1 p.2.1 w
      have htq : 0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ 1 := ⟨q.1.2.1, q.1.2.2⟩
      have hpw_nonneg : 0 ≤ p.2.1.toRealization.1 w :=
        AbstractSimplicialComplex.Realization.nonneg K p.2.1.toRealization w
      have hpw_le : p.2.1.toRealization.1 w ≤ 1 :=
        AbstractSimplicialComplex.Realization.le_one K p.2.1.toRealization w
      have hsing : 0 ≤ (Finsupp.single v₀ (1 : ℝ)) w ∧ (Finsupp.single v₀ (1 : ℝ)) w ≤ 1 := by
        by_cases hwv : w = v₀ <;> simp [hwv]
      have hdiff_eq : fval q w - fval p w =
          (1 - (q.1 : ℝ)) * (q.2.1.toRealization.1 w - p.2.1.toRealization.1 w) +
          ((q.1 : ℝ) - (p.1 : ℝ)) * ((Finsupp.single v₀ (1 : ℝ)) w - p.2.1.toRealization.1 w) := by
        simp only [fval, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
      rw [hdiff_eq]
      have h1 : |(1 - (q.1 : ℝ)) * (q.2.1.toRealization.1 w - p.2.1.toRealization.1 w)| ≤
          dist q.2.1 p.2.1 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        calc (1 - (q.1 : ℝ)) * |q.2.1.toRealization.1 w - p.2.1.toRealization.1 w|
            ≤ 1 * dist q.2.1 p.2.1 := mul_le_mul (by linarith) hcoord (abs_nonneg _) zero_le_one
          _ = dist q.2.1 p.2.1 := one_mul _
      have h2 : |((q.1 : ℝ) - (p.1 : ℝ)) *
          ((Finsupp.single v₀ (1 : ℝ)) w - p.2.1.toRealization.1 w)| ≤ dist q.1 p.1 := by
        rw [abs_mul]
        have habs_t : |(q.1 : ℝ) - (p.1 : ℝ)| = dist q.1 p.1 := rfl
        have habs_d : |(Finsupp.single v₀ (1 : ℝ)) w - p.2.1.toRealization.1 w| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [habs_t]
        calc dist q.1 p.1 * |(Finsupp.single v₀ (1 : ℝ)) w - p.2.1.toRealization.1 w|
            ≤ dist q.1 p.1 * 1 := mul_le_mul_of_nonneg_left habs_d dist_nonneg
          _ = dist q.1 p.1 := mul_one _
      calc |(1 - (q.1 : ℝ)) * (q.2.1.toRealization.1 w - p.2.1.toRealization.1 w) +
            ((q.1 : ℝ) - (p.1 : ℝ)) * ((Finsupp.single v₀ (1 : ℝ)) w - p.2.1.toRealization.1 w)|
          ≤ |(1 - (q.1 : ℝ)) * (q.2.1.toRealization.1 w - p.2.1.toRealization.1 w)| +
            |((q.1 : ℝ) - (p.1 : ℝ)) *
              ((Finsupp.single v₀ (1 : ℝ)) w - p.2.1.toRealization.1 w)| := abs_add_le _ _
        _ ≤ dist q.2.1 p.2.1 + dist q.1 p.1 := add_le_add h1 h2
        _ ≤ 2 * (ε / (2 * M)) := by linarith
    change (1 / 2 : ℝ) * (fval q - fval p).sum (fun _ r ↦ |r|) ≤ (σ.card : ℝ) * (ε / (2 * M))
    rw [hsum_eq]
    calc (1 / 2 : ℝ) * ∑ w ∈ (fval q - fval p).support, |fval q w - fval p w|
        ≤ (1 / 2 : ℝ) * ∑ w ∈ σ, |fval q w - fval p w| := by linarith
      _ ≤ (1 / 2 : ℝ) * ∑ _w ∈ σ, (2 * (ε / (2 * M))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (σ.card : ℝ) * (ε / (2 * M)) := by simp; ring
  have hlt : (σ.card : ℝ) * (ε / (2 * M)) < ε := by
    have h1 : (σ.card : ℝ) < 2 * M := by simp only [M]; linarith
    have h2 : (σ.card : ℝ) * (ε / (2 * M)) = ((σ.card : ℝ) / (2 * M)) * ε := by ring
    rw [h2]
    have hfrac : (σ.card : ℝ) / (2 * M) < 1 := (div_lt_one (by positivity)).mpr h1
    nlinarith
  exact (hle.trans hsum_le).trans_lt hlt

/-- Straight-line affine cone homotopy on a closed simplex `|Δ(σ)|` contracting to `vertex K v₀`
and preserving the horn `|Λ(σ, v₀)|`. -/
private noncomputable def simplexConeHomotopy {V : Type u}
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {σ : Finset V} (hσK : σ ∈ K.faces) {v₀ : V} (hv₀ : v₀ ∈ σ) :
    C(unitInterval × polyhedron K (simplexSubcomplex σ), polyhedron K (simplexSubcomplex σ)) where
  toFun p :=
    ⟨AbstractSimplicialComplex.SimplicialMetric.ofRealization
      ⟨(1 - (p.1 : ℝ)) • p.2.1.toRealization.1 + (p.1 : ℝ) • Finsupp.single v₀ (1 : ℝ),
        simplexConeHomotopy_mem K hσK hv₀ p⟩,
      ⟨(K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K
        ⟨_, simplexConeHomotopy_mem K hσK hv₀ p⟩)).1, simplexConeHomotopy_supp K hv₀ p⟩⟩
  continuous_toFun := (simplexConeHomotopy_continuous K hσK hv₀).subtype_mk _

/-- Relative Alexander–Spanier cohomology of a simplex modulo any horn vanishes in all degrees. -/
theorem subsingleton_relASCohomology_simplex_horn {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {σ : Finset V} (hσK : σ ∈ K.faces) {v₀ : V} (hv₀ : v₀ ∈ σ) (hcard : 2 ≤ σ.card) (k : ℕ) :
    Subsingleton (RelASCohomology (polyhedron K (simplexSubcomplex σ))
      (Subtype.val ⁻¹' polyhedron K (simplexHornSubcomplex σ v₀)) k) := by
  let X := polyhedron K (simplexSubcomplex σ)
  let A : Set X := Subtype.val ⁻¹' polyhedron K (simplexHornSubcomplex σ v₀)
  have hσ_sub : simplexSubcomplex σ ⊆ K.faces := fun τ hτ ↦
    K.isRelLowerSet_faces.mem_of_le hσK hτ.2 hτ.1
  have hσ_fin : (simplexSubcomplex σ).Finite :=
    σ.powerset.finite_toSet.subset fun τ hτ ↦ Finset.mem_powerset.mpr hτ.2
  have hhorn_sub : simplexHornSubcomplex σ v₀ ⊆ K.faces :=
    fun _ h ↦ hσ_sub ⟨h.1, h.2.1.subset⟩
  have hhorn_fin : (simplexHornSubcomplex σ v₀).Finite :=
    hσ_fin.subset (fun _ h ↦ ⟨h.1, h.2.1.subset⟩)
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp
    (isCompact_polyhedron K (isSubcomplex_simplexSubcomplex σ) hσ_sub hσ_fin)
  have hAclosed : IsClosed A :=
    (isClosed_polyhedron K (isSubcomplex_simplexHornSubcomplex σ v₀) hhorn_sub hhorn_fin).preimage
      continuous_subtype_val
  let H := simplexConeHomotopy K hσK hv₀
  have hH0 : ∀ x : X, H (0, x) = x := fun x ↦ by
    apply Subtype.ext; apply AbstractSimplicialComplex.SimplicialMetric.ext
    apply Subtype.ext; simp [H, simplexConeHomotopy]
  have hH1 : ∀ x : X, H (1, x) =
      ⟨AbstractSimplicialComplex.SimplicialMetric.vertex K v₀,
        (vertex_mem_polyhedron_iff K v₀).mpr
          ⟨Finset.singleton_nonempty v₀, Finset.singleton_subset_iff.mpr hv₀⟩⟩ := fun x ↦ by
    apply Subtype.ext; apply AbstractSimplicialComplex.SimplicialMetric.ext
    apply Subtype.ext; simp [H, simplexConeHomotopy, AbstractSimplicialComplex.vertex_val]
  have hp0_mem : (⟨AbstractSimplicialComplex.SimplicialMetric.vertex K v₀,
      (vertex_mem_polyhedron_iff K v₀).mpr
        ⟨Finset.singleton_nonempty v₀, Finset.singleton_subset_iff.mpr hv₀⟩⟩ : X) ∈ A := by
    change AbstractSimplicialComplex.SimplicialMetric.vertex K v₀ ∈
      polyhedron K (simplexHornSubcomplex σ v₀)
    rw [vertex_mem_polyhedron_iff]
    refine ⟨Finset.singleton_nonempty v₀, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hv₀, fun h ↦ by
        have := congrArg Finset.card h; simp at this; omega⟩, fun h ↦ ?_⟩
    have hv_in : v₀ ∈ ({v₀} : Finset V) := Finset.mem_singleton_self v₀
    rw [h] at hv_in; exact (Finset.mem_erase.mp hv_in).1 rfl
  have hHA : ∀ (t : unitInterval) (x : X), x ∈ A → H (t, x) ∈ A := fun t x hx ↦ by
    have hsupp : (H (t, x)).1.toRealization.1.support ⊆ insert v₀ x.1.toRealization.1.support := by
      intro w hw
      change w ∈ ((1 - (t : ℝ)) • x.1.toRealization.1 +
        (t : ℝ) • Finsupp.single v₀ (1 : ℝ)).support at hw
      have h1 := Finsupp.support_add hw
      rcases Finset.mem_union.mp h1 with hL | hR
      · exact Finset.mem_insert_of_mem (Finsupp.support_smul hL)
      · have h2 := Finsupp.support_smul hR
        rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h2
        rw [h2]; exact Finset.mem_insert_self v₀ _
    have hins : insert v₀ x.1.toRealization.1.support ∈ simplexHornSubcomplex σ v₀ := by
      refine ⟨Finset.insert_nonempty v₀ _, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.insert_subset hv₀ hx.2.1.subset, fun heq ↦ ?_⟩, fun heq ↦ ?_⟩
      · by_cases hvx : v₀ ∈ x.1.toRealization.1.support
        · rw [Finset.insert_eq_of_mem hvx] at heq; exact hx.2.1.ne heq
        · have hsub : x.1.toRealization.1.support ⊆ σ.erase v₀ :=
            Finset.subset_erase.mpr ⟨hx.2.1.subset, hvx⟩
          have hssub : x.1.toRealization.1.support ⊂ σ.erase v₀ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hx.2.2⟩
          have hlt := Finset.card_lt_card hssub
          have hc1 : (insert v₀ x.1.toRealization.1.support).card =
              x.1.toRealization.1.support.card + 1 := Finset.card_insert_of_notMem hvx
          have hc2 : (σ.erase v₀).card + 1 = σ.card := Finset.card_erase_add_one hv₀
          rw [heq] at hc1; omega
      · have : v₀ ∈ insert v₀ x.1.toRealization.1.support := Finset.mem_insert_self v₀ _
        rw [heq] at this; exact (Finset.mem_erase.mp this).1 rfl
    exact (isSubcomplex_simplexHornSubcomplex σ v₀).subset_mem hins hsupp
      (K.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem K _)).1
  have hhom := relASCohomologyMap_eq_of_homotopy hAclosed H hHA k
  let f0 : C(X, X) := ⟨fun x ↦ H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f1 : C(X, X) := ⟨fun x ↦ H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf0 : f0 '' A ⊆ A := by rintro _ ⟨x, hx, rfl⟩; exact hHA 0 x hx
  have hf1 : f1 '' A ⊆ A := by rintro _ ⟨x, hx, rfl⟩; exact hHA 1 x hx
  refine subsingleton_iff.mpr fun α β ↦ ?_
  have hzero : ∀ γ : RelASCohomology X A k, γ = 0 := fun γ ↦ by
    have h0eq : f0 = ContinuousMap.id X := ContinuousMap.ext hH0
    have hid : relASCohomologyMap f0 hf0 k γ = γ := by
      have hcongr : ∀ (g₁ g₂ : C(X, X)) (hg₁ : g₁ '' A ⊆ A) (hg₂ : g₂ '' A ⊆ A),
          g₁ = g₂ → relASCohomologyMap g₁ hg₁ k γ = relASCohomologyMap g₂ hg₂ k γ := by
        rintro g _ hg₁ hg₂ rfl; rfl
      exact (hcongr f0 (ContinuousMap.id X) hf0 (by simp) h0eq).trans
        (PaperLib.relASCohomologyMap_id (by simp) k γ)
    have h1zero : relASCohomologyMap f1 hf1 k γ = 0 := by
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup X A k) γ
      rw [relASCohomologyMap_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X k) c.1.1
      change asCochainMk φ = c.1.1 at hφ
      have hφA : IsLocallyZeroASCochain k (fun y : Fin (k + 1) → A ↦ φ (Subtype.val ∘ y)) := by
        rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk, hφ]
        exact (asRestrict_eq_zero_iff_mem A k c.1.1).mpr c.1.2
      obtain ⟨UA, _, hUAcov, hUA0⟩ := hφA
      let p₀ : X := ⟨AbstractSimplicialComplex.SimplicialMetric.vertex K v₀,
        (vertex_mem_polyhedron_iff K v₀).mpr
          ⟨Finset.singleton_nonempty v₀, Finset.singleton_subset_iff.mpr hv₀⟩⟩
      obtain ⟨U, hU, hp₀U⟩ := mem_sUnion.mp (hUAcov ▸ mem_univ (⟨p₀, hp0_mem⟩ : A))
      have hφp0 : φ (fun _ ↦ p₀) = 0 :=
        hUA0 U hU (fun _ ↦ ⟨p₀, hp0_mem⟩) (by rintro _ ⟨_, rfl⟩; exact hp₀U)
      have hc0 : asCochainMap f1 k c.1.1 = 0 := by
        rw [← hφ, asCochainMap_asCochainMk, asCochainMk_eq_zero_iff]
        refine ⟨{univ}, by simp, by simp, fun _ _ x _ ↦ ?_⟩
        have hcomp : f1 ∘ x = fun _ ↦ p₀ := funext fun i ↦ hH1 (x i)
        dsimp only
        rw [hcomp, hφp0]
      convert (relASCoboundarySubgroup X A k).zero_mem using 1
      exact Subtype.ext (Subtype.ext hc0)
    rw [← hid, DFunLike.congr_fun hhom γ, h1zero]
  rw [hzero α, hzero β]

/-- On a simplex `σ` with `2 ≤ σ.card`, `H^0_AS(|Δ(σ)|, |∂Δ(σ)|) = 0`. -/
theorem subsingleton_relASCohomology_simplex_boundary_zero {V : Type u}
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {σ : Finset V} (hσK : σ ∈ K.faces) (hcard : 2 ≤ σ.card) :
    Subsingleton (RelASCohomology (polyhedron K (simplexSubcomplex σ))
      (Subtype.val ⁻¹' polyhedron K (simplexBoundarySubcomplex σ)) 0) := by
  classical
  let X := polyhedron K (simplexSubcomplex σ)
  let A : Set X := Subtype.val ⁻¹' polyhedron K (simplexBoundarySubcomplex σ)
  obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces hσK).1
  let H := simplexConeHomotopy K hσK hv₀
  let p₀ : X := ⟨AbstractSimplicialComplex.SimplicialMetric.vertex K v₀,
    (vertex_mem_polyhedron_iff K v₀).mpr
      ⟨Finset.singleton_nonempty v₀, Finset.singleton_subset_iff.mpr hv₀⟩⟩
  have hp₀A : p₀ ∈ A := by
    change AbstractSimplicialComplex.SimplicialMetric.vertex K v₀ ∈
      polyhedron K (simplexBoundarySubcomplex σ)
    rw [vertex_mem_polyhedron_iff]
    refine ⟨Finset.singleton_nonempty v₀, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hv₀, fun h ↦ by
        have := congrArg Finset.card h; simp at this; omega⟩⟩
  have hconnX : PreconnectedSpace X := by
    refine ⟨isPreconnected_iff_subset_of_disjoint_closed.mpr fun U V hU hV hcov hdisj ↦ ?_⟩
    have hUV : U ∩ V = ∅ := by simpa using hdisj
    have hdisj' : ∀ y, y ∈ U → y ∈ V → False := fun y hyU hyV ↦
      Set.eq_empty_iff_forall_notMem.mp hUV y ⟨hyU, hyV⟩
    have hpath : ∀ x : X, (p₀ ∈ U → x ∈ U) ∧ (p₀ ∈ V → x ∈ V) := fun x ↦ by
      let γ : C(unitInterval, X) :=
        ⟨fun t ↦ H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hγ_conn : IsPreconnected (range γ) :=
        Set.image_univ (f := γ) ▸ isPreconnected_univ.image γ γ.continuous.continuousOn
      have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hγ_conn U V hU hV
        (fun y _ ↦ hcov (mem_univ y)) (by rw [hUV, Set.inter_empty])
      have hp_range : p₀ ∈ range γ := ⟨1, by
        apply Subtype.ext; apply AbstractSimplicialComplex.SimplicialMetric.ext
        apply Subtype.ext
        simp [γ, H, simplexConeHomotopy, p₀, AbstractSimplicialComplex.vertex_val]⟩
      have hx_range : x ∈ range γ := ⟨0, by
        apply Subtype.ext; apply AbstractSimplicialComplex.SimplicialMetric.ext
        apply Subtype.ext; simp [γ, H, simplexConeHomotopy]⟩
      rcases hsub with hU' | hV'
      · exact ⟨fun _ ↦ hU' hx_range, fun hpV ↦ (hdisj' p₀ (hU' hp_range) hpV).elim⟩
      · exact ⟨fun hpU ↦ (hdisj' p₀ hpU (hV' hp_range)).elim, fun _ ↦ hV' hx_range⟩
    by_cases hpU : p₀ ∈ U
    · exact Or.inl fun x _ ↦ (hpath x).1 hpU
    · exact Or.inr fun x _ ↦ (hpath x).2 ((hcov (mem_univ p₀)).resolve_left hpU)
  refine subsingleton_iff.mpr fun α β ↦ ?_
  have hzero : ∀ γ : RelASCohomology X A 0, γ = 0 := fun γ ↦ by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup X A 0) γ
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    apply AddSubgroup.mem_bot.mpr
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X 0) c.1.1
    change asCochainMk φ = c.1.1 at hφ
    have hδφ : IsLocallyZeroASCochain 1 (rawASCoboundary 0 φ) := by
      rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hφ]
      exact congrArg Subtype.val c.2
    have hφA : IsLocallyZeroASCochain 0 (fun y : Fin 1 → A ↦ φ (Subtype.val ∘ y)) := by
      rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk, hφ]
      exact (asRestrict_eq_zero_iff_mem A 0 c.1.1).mpr c.1.2
    obtain ⟨UA, _, hUAcov, hUA0⟩ := hφA
    obtain ⟨U₀, hU₀, hp₀U₀⟩ := mem_sUnion.mp (hUAcov ▸ mem_univ (⟨p₀, hp₀A⟩ : A))
    have hφp0 : φ (fun _ ↦ p₀) = 0 :=
      hUA0 U₀ hU₀ (fun _ ↦ ⟨p₀, hp₀A⟩) (by rintro _ ⟨_, rfl⟩; exact hp₀U₀)
    obtain ⟨UX, hUXo, hUXcov, hUX0⟩ := hδφ
    have hlocConst : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∀ y ∈ W, φ (fun _ ↦ y) = φ (fun _ ↦ x) := fun x ↦ by
      obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp (hUXcov ▸ mem_univ x)
      refine ⟨W, hUXo W hW, hxW, fun y hyW ↦ ?_⟩
      have h0 := hUX0 W hW ![x, y] (by
        rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
      have hs0 : (![x, y] ∘ (0 : Fin 2).succAbove) = fun _ : Fin 1 ↦ y := by
        funext i; fin_cases i; rfl
      have hs1 : (![x, y] ∘ (1 : Fin 2).succAbove) = fun _ : Fin 1 ↦ x := by
        funext i; fin_cases i; rfl
      rw [rawASCoboundary, Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul, hs0, hs1] at h0
      linarith
    let S : Set X := {x | φ (fun _ ↦ x) = 0}
    have hSopen : IsOpen S := isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
      obtain ⟨W, hWo, hxW, hW⟩ := hlocConst x
      exact ⟨W, fun y hy ↦ (hW y hy).trans hx, hWo, hxW⟩
    have hSclosed : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
      obtain ⟨W, hWo, hxW, hW⟩ := hlocConst x
      exact ⟨W, fun y hy heq ↦ hx ((hW y hy).symm.trans heq), hWo, hxW⟩)
    have hSuniv : S = univ :=
      (isClopen_iff.mp ⟨hSclosed, hSopen⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨p₀, hφp0⟩)
    apply Subtype.ext; apply Subtype.ext
    change c.1.1 = 0
    rw [← hφ, asCochainMk_eq_zero_iff]
    refine ⟨{univ}, by simp, by simp, fun _ _ x _ ↦ ?_⟩
    have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    rw [hx]
    have : x 0 ∈ S := hSuniv ▸ mem_univ (x 0)
    exact this
  rw [hzero α, hzero β]

/-- On a 0-simplex `{v}`, `RelASCohomology |Δ({v})| ∅ 0 ≃+ ℤ` via evaluation at `vertex K v`. -/
noncomputable def relASCohomologyPointZeroEquiv {V : Type u}
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected] (v : V) :
    RelASCohomology (polyhedron K (simplexSubcomplex ({v} : Finset V)))
      (Subtype.val ⁻¹' polyhedron K ∅) 0 ≃+ ℤ := by
  let X := polyhedron K (simplexSubcomplex ({v} : Finset V))
  let A : Set X := Subtype.val ⁻¹' polyhedron K ∅
  let p₀ : X := ⟨AbstractSimplicialComplex.SimplicialMetric.vertex K v,
    (vertex_mem_polyhedron_iff K v).mpr ⟨Finset.singleton_nonempty v, Finset.Subset.refl _⟩⟩
  have huniq : ∀ x : X, x = p₀ := fun x ↦ by
    have hsupp : x.1.toRealization.1.support = {v} :=
      Finset.Subset.antisymm x.2.2 (by
        obtain ⟨w, hw⟩ := x.2.1
        have hwv : w = v := Finset.mem_singleton.mp (x.2.2 hw)
        exact Finset.singleton_subset_iff.mpr (hwv ▸ hw))
    apply Subtype.ext; apply AbstractSimplicialComplex.SimplicialMetric.ext
    simpa [p₀, AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex] using
      AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq K x.1.toRealization hsupp
  have hloc0 : ∀ (φ : (Fin 1 → X) → ℤ), IsLocallyZeroASCochain 0 φ → φ (fun _ ↦ p₀) = 0 := by
    rintro φ ⟨U, _, hUcov, hU0⟩
    obtain ⟨W, hW, hpW⟩ := mem_sUnion.mp (hUcov ▸ mem_univ p₀)
    exact hU0 W hW (fun _ ↦ p₀) (by rintro _ ⟨_, rfl⟩; exact hpW)
  let evCochain : ASCochain X 0 →+ ℤ :=
    QuotientAddGroup.lift (asLocallyZeroSubgroup X 0)
      { toFun := fun φ ↦ φ (fun _ ↦ p₀)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
      (fun φ hφ ↦ hloc0 φ hφ)
  let ev : RelASCohomology X A 0 →+ ℤ :=
    QuotientAddGroup.lift (relASCoboundarySubgroup X A 0)
      { toFun := fun c ↦ evCochain c.1.1
        map_zero' := map_zero evCochain
        map_add' := fun a b ↦ map_add evCochain a.1.1 b.1.1 }
      (by
        intro c hc
        replace hc := AddSubgroup.mem_bot.mp hc
        subst hc; exact map_zero evCochain)
  refine AddEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero, ← map_sub] at hxy
    rw [← sub_eq_zero]
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup X A 0) (x - y)
    rw [← hc] at hxy ⊢
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    apply AddSubgroup.mem_bot.mpr
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X 0) c.1.1
    change asCochainMk φ = c.1.1 at hφ
    have hφ0 : φ (fun _ ↦ p₀) = 0 := by
      have : evCochain (asCochainMk φ) = 0 := by rw [hφ]; exact hxy
      exact this
    apply Subtype.ext; apply Subtype.ext
    change c.1.1 = 0
    rw [← hφ, asCochainMk_eq_zero_iff]
    refine ⟨{univ}, by simp, by simp, fun _ _ s _ ↦ ?_⟩
    have hs : s = fun _ ↦ p₀ := funext fun i ↦ huniq (s i)
    rw [hs, hφ0]
  · intro m
    let φ : (Fin 1 → X) → ℤ := fun _ ↦ m
    have hφ_rel : asCochainMk φ ∈ relASCochainSubgroup X A 0 := by
      rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff]
      refine ⟨∅, by simp, eq_univ_of_forall fun a ↦ False.elim a.2, fun _ h ↦ False.elim h⟩
    have hφ_coc : (⟨asCochainMk φ, hφ_rel⟩ : RelASCochain X A 0) ∈ relASCocycleSubgroup X A 0 := by
      rw [mem_relASCocycleSubgroup_iff]; ext1
      change asCoboundary X 0 (asCochainMk φ) = 0
      rw [asCoboundary_asCochainMk, asCochainMk_eq_zero_iff]
      refine ⟨{univ}, by simp, by simp, fun _ _ s _ ↦ ?_⟩
      simp [rawASCoboundary, Fin.sum_univ_two, φ]
    exact ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup X A 0) ⟨⟨asCochainMk φ, hφ_rel⟩, hφ_coc⟩,
      rfl⟩

/-- On a 0-simplex `{v}`, `RelASCohomology |Δ({v})| ∅ (k + 1) = 0`. -/
theorem subsingleton_relASCohomology_point_succ {V : Type u}
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected] (v : V) (k : ℕ) :
    Subsingleton (RelASCohomology (polyhedron K (simplexSubcomplex ({v} : Finset V)))
      (Subtype.val ⁻¹' polyhedron K ∅) (k + 1)) := by
  let X := polyhedron K (simplexSubcomplex ({v} : Finset V))
  let A : Set X := Subtype.val ⁻¹' polyhedron K ∅
  let p₀ : X := ⟨AbstractSimplicialComplex.SimplicialMetric.vertex K v,
    (vertex_mem_polyhedron_iff K v).mpr ⟨Finset.singleton_nonempty v, Finset.Subset.refl _⟩⟩
  have huniq : ∀ x : X, x = p₀ := fun x ↦ by
    have hsupp : x.1.toRealization.1.support = {v} :=
      Finset.Subset.antisymm x.2.2 (by
        obtain ⟨w, hw⟩ := x.2.1
        have hwv : w = v := Finset.mem_singleton.mp (x.2.2 hw)
        exact Finset.singleton_subset_iff.mpr (hwv ▸ hw))
    apply Subtype.ext; apply AbstractSimplicialComplex.SimplicialMetric.ext
    simpa [p₀, AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex] using
      AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq K x.1.toRealization hsupp
  refine subsingleton_iff.mpr fun α β ↦ ?_
  have hzero : ∀ γ : RelASCohomology X A (k + 1), γ = 0 := fun γ ↦ by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup X A (k + 1)) γ
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      mem_relASCoboundarySubgroup_succ_iff]
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X (k + 1)) c.1.1
    change asCochainMk φ = c.1.1 at hφ
    have hδφ : IsLocallyZeroASCochain (k + 2) (rawASCoboundary (k + 1) φ) := by
      rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hφ]
      exact congrArg Subtype.val c.2
    obtain ⟨UX, _, hUXcov, hUX0⟩ := hδφ
    obtain ⟨W, hW, hpW⟩ := mem_sUnion.mp (hUXcov ▸ mem_univ p₀)
    have hδ0 : rawASCoboundary (k + 1) φ (fun _ ↦ p₀) = 0 :=
      hUX0 W hW (fun _ ↦ p₀) (by rintro _ ⟨_, rfl⟩; exact hpW)
    let ψ : (Fin (k + 1) → X) → ℤ := fun s ↦ φ (Fin.cons p₀ s)
    have hψ_rel : asCochainMk ψ ∈ relASCochainSubgroup X A k := by
      rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff]
      refine ⟨∅, by simp, eq_univ_of_forall fun a ↦ False.elim a.2, fun _ h ↦ False.elim h⟩
    refine ⟨⟨asCochainMk ψ, hψ_rel⟩, Subtype.ext ?_⟩
    change asCoboundary X k (asCochainMk ψ) = c.1.1
    rw [asCoboundary_asCochainMk, ← hφ, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
    refine ⟨{univ}, by simp, by simp, fun _ _ s _ ↦ ?_⟩
    have hs : s = fun _ ↦ p₀ := funext fun i ↦ huniq (s i)
    rw [hs]
    have hδ0' : ∑ i : Fin (k + 3), ((-1 : ℤ) ^ (i : ℕ)) * φ (fun _ ↦ p₀) = 0 := by
      simpa [rawASCoboundary, Function.comp_def] using hδ0
    rw [Fin.sum_univ_succ] at hδ0'
    have hψsum : rawASCoboundary k ψ (fun _ ↦ p₀) =
        ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) * φ (fun _ ↦ p₀) := by
      simp only [rawASCoboundary, ψ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; funext j; exact huniq _
    change rawASCoboundary k ψ (fun _ ↦ p₀) - φ (fun _ ↦ p₀) = 0
    rw [hψsum]
    have hshift : ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i.succ : ℕ)) * φ (fun _ ↦ p₀) =
        -(∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) * φ (fun _ ↦ p₀)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [pow_succ]
    rw [hshift] at hδ0'
    simp only [Fin.val_zero, pow_zero, one_mul] at hδ0'
    linarith
  rw [hzero α, hzero β]

end PolyhedraAndCones

/-! ### 2. Simplicial-to-Alexander–Spanier Comparison Map -/

section SimpToASMap

/-- Cochain-level comparison homomorphism from alternating simplicial cochains on `(L, A)` to
relative Alexander–Spanier cochains on `(|L|, |L| ∩ |A|)`. -/
noncomputable def simpToASCochain {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {L A : Set (Finset V)} (hA : IsSubcomplex A) (k : ℕ) :
    RelSimpCochain L A k →+
      RelASCochain (polyhedron K L) (Subtype.val ⁻¹' polyhedron K A) k where
  toFun f :=
    ⟨asCochainMk (fun t : Fin (k + 1) → polyhedron K L ↦
        f.1 (fun i ↦ baryArgmax K (t i).1)), by
      rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff]
      let B := (Subtype.val ⁻¹' polyhedron K A : Set (polyhedron K L))
      have hball : ∀ a : B, ∃ ε > 0, ∀ y ∈ Metric.ball a.1.1 ε,
          baryArgmax K y ∈ a.1.1.toRealization.1.support :=
        fun a ↦ exists_ball_baryArgmax_mem_support K a.1.1
      choose ε hε_pos hε using hball
      let U : Set (Set B) := Set.range fun a : B ↦
        {b : B | b.1.1 ∈ Metric.ball a.1.1 (ε a)}
      refine ⟨U, ?_, ?_, ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_subtype_val)
      · refine eq_univ_of_forall fun a ↦ mem_sUnion.mpr
          ⟨{b : B | b.1.1 ∈ Metric.ball a.1.1 (ε a)}, ⟨a, rfl⟩, Metric.mem_ball_self (hε_pos a)⟩
      · rintro _ ⟨a, rfl⟩ t ht
        apply f.eq_zero_of_mem
        have hsub : Finset.image (fun i ↦ baryArgmax K (t i).1.1) Finset.univ ⊆
            a.1.1.toRealization.1.support := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          exact hε a (t i).1.1 (ht ⟨i, rfl⟩)
        exact hA.subset_mem a.2 hsub (Finset.univ_nonempty.image _)⟩
  map_zero' := Subtype.ext (by
    change asCochainMk (fun _ ↦ (0 : ℤ)) = 0
    exact map_zero asCochainMk)
  map_add' f g := Subtype.ext (by
    change asCochainMk (fun t ↦ f.1 _ + g.1 _) = asCochainMk _ + asCochainMk _
    exact map_add asCochainMk _ _)

/-- `simpToASCochain` commutes strictly with coboundaries. -/
theorem asCoboundary_simpToASCochain {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {L A : Set (Finset V)} (hL : IsSubcomplex L) (hA : IsSubcomplex A) (k : ℕ)
    (f : RelSimpCochain L A k) :
    asCoboundary (polyhedron K L) k (simpToASCochain K hA k f).1 =
      (simpToASCochain K hA (k + 1) (relSimpCoboundary hA k f)).1 := by
  change asCoboundary (polyhedron K L) k (asCochainMk _) = asCochainMk _
  rw [asCoboundary_asCochainMk, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
  have hball : ∀ x : polyhedron K L, ∃ ε > 0, ∀ y ∈ Metric.ball x.1 ε,
      baryArgmax K y ∈ x.1.toRealization.1.support :=
    fun x ↦ exists_ball_baryArgmax_mem_support K x.1
  choose ε hε_pos hε using hball
  let U : Set (Set (polyhedron K L)) := Set.range fun x : polyhedron K L ↦
    {y : polyhedron K L | y.1 ∈ Metric.ball x.1 (ε x)}
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball.preimage continuous_subtype_val
  · refine eq_univ_of_forall fun x ↦ mem_sUnion.mpr
      ⟨{y : polyhedron K L | y.1 ∈ Metric.ball x.1 (ε x)}, ⟨x, rfl⟩,
        Metric.mem_ball_self (hε_pos x)⟩
  · rintro _ ⟨x, rfl⟩ t ht
    have hsub : Finset.image (fun i ↦ baryArgmax K (t i).1) Finset.univ ⊆
        x.1.toRealization.1.support := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hε x (t i).1 (ht ⟨i, rfl⟩)
    have hmem : Finset.image (fun i ↦ baryArgmax K (t i).1) Finset.univ ∈ L :=
      hL.subset_mem x.2 hsub (Finset.univ_nonempty.image _)
    change rawASCoboundary k (fun u ↦ f.1 (fun i ↦ baryArgmax K (u i).1)) t -
      rawSimpCoboundary L k f.1 (fun i ↦ baryArgmax K (t i).1) = 0
    rw [rawSimpCoboundary_apply_of_mem hmem]
    exact sub_self _

/-- Cohomology-level comparison homomorphism `H^k_simp(L, A) →+ H^k_AS(|L|, |L| ∩ |A|)`. -/
noncomputable def simpToAS {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {L A : Set (Finset V)} (hL : IsSubcomplex L) (hA : IsSubcomplex A) (k : ℕ) :
    RelSimpCohomology hL hA k →+
      RelASCohomology (polyhedron K L) (Subtype.val ⁻¹' polyhedron K A) k :=
  QuotientAddGroup.lift (relSimpCoboundarySubgroup hL hA k)
    ((QuotientAddGroup.mk' (relASCoboundarySubgroup (polyhedron K L)
      (Subtype.val ⁻¹' polyhedron K A) k)).comp
      { toFun := fun c ↦
          ⟨simpToASCochain K hA k c.1, by
            rw [mem_relASCocycleSubgroup_iff]; ext1
            change asCoboundary (polyhedron K L) k (simpToASCochain K hA k c.1).1 = 0
            rw [asCoboundary_simpToASCochain K hL hA k c.1,
              show relSimpCoboundary hA k c.1 = 0 from c.2, map_zero]; rfl⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b ↦ Subtype.ext (map_add _ _ _) })
    (by
      intro c hc
      cases k with
      | zero =>
        replace hc := AddSubgroup.mem_bot.mp hc
        subst hc; exact map_zero _
      | succ m =>
        obtain ⟨b, hb⟩ := hc
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff, mem_relASCoboundarySubgroup_succ_iff]
        refine ⟨simpToASCochain K hA m b, Subtype.ext ?_⟩
        change asCoboundary (polyhedron K L) m (simpToASCochain K hA m b).1 =
          (simpToASCochain K hA (m + 1) c.1).1
        rw [asCoboundary_simpToASCochain K hL hA m b, hb])

/-- `simpToAS` commutes with inclusion of subcomplexes `A ⊆ B ⊆ L`. -/
theorem simpToAS_incl {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {L A B : Set (Finset V)} (hL : IsSubcomplex L) (hA : IsSubcomplex A) (hB : IsSubcomplex B)
    (hAB : A ⊆ B) (k : ℕ) (α : RelSimpCohomology hL hB k) :
    simpToAS K hL hA k (relSimpCohomologyIncl hL hA hB hAB k α) =
      relASCohomologyIncl (Set.preimage_mono (polyhedron_mono K hAB)) k (simpToAS K hL hB k α) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hB k) α
  change QuotientAddGroup.mk' _ _ = relASCohomologyIncl _ k (QuotientAddGroup.mk' _ _)
  rw [relASCohomologyIncl_mk]
  refine congrArg (QuotientAddGroup.mk' _) (Subtype.ext (Subtype.ext ?_))
  change (simpToASCochain K hA k (relSimpCochainIncl hAB k c.1)).1 =
    asCochainMap (ContinuousMap.id _) k (simpToASCochain K hB k c.1).1
  rw [asCochainMap_id]; rfl

/-- `simpToAS` commutes with restriction to a subcomplex `B ⊆ L`. -/
theorem simpToAS_restrict {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {L B A : Set (Finset V)} (hL : IsSubcomplex L) (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (hBL : B ⊆ L) (k : ℕ) (α : RelSimpCohomology hL hA k) :
    let incl : C(polyhedron K B, polyhedron K L) :=
      ⟨fun x ↦ ⟨x.1, polyhedron_mono K hBL x.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hincl : incl '' (Subtype.val ⁻¹' polyhedron K (B ∩ A)) ⊆
        (Subtype.val ⁻¹' polyhedron K A) := by
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
    simpToAS K hB (isSubcomplex_inter hB hA) k (relSimpCohomologyRestrict hL hB hA hBL k α) =
      relASCohomologyMap incl hincl k (simpToAS K hL hA k α) := by
  classical
  intro incl hincl
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hA k) α
  change QuotientAddGroup.mk' _ _ = relASCohomologyMap incl hincl k (QuotientAddGroup.mk' _ _)
  rw [relASCohomologyMap_mk]
  refine congrArg (QuotientAddGroup.mk' _) (Subtype.ext (Subtype.ext ?_))
  change asCochainMk _ = asCochainMap incl k (asCochainMk _)
  rw [asCochainMap_asCochainMk, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
  have hball : ∀ x : polyhedron K B, ∃ ε > 0, ∀ y ∈ Metric.ball x.1 ε,
      baryArgmax K y ∈ x.1.toRealization.1.support :=
    fun x ↦ exists_ball_baryArgmax_mem_support K x.1
  choose ε hε_pos hε using hball
  let U : Set (Set (polyhedron K B)) := Set.range fun x : polyhedron K B ↦
    {y : polyhedron K B | y.1 ∈ Metric.ball x.1 (ε x)}
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball.preimage continuous_subtype_val
  · refine eq_univ_of_forall fun x ↦ mem_sUnion.mpr
      ⟨{y : polyhedron K B | y.1 ∈ Metric.ball x.1 (ε x)}, ⟨x, rfl⟩,
        Metric.mem_ball_self (hε_pos x)⟩
  · rintro _ ⟨x, rfl⟩ t ht
    have hsub : Finset.image (fun i ↦ baryArgmax K (t i).1) Finset.univ ⊆
        x.1.toRealization.1.support := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hε x (t i).1 (ht ⟨i, rfl⟩)
    have hmem : Finset.image (fun i ↦ baryArgmax K (t i).1) Finset.univ ∈ B :=
      hB.subset_mem x.2 hsub (Finset.univ_nonempty.image _)
    change (if Finset.image (fun i ↦ baryArgmax K (t i).1) Finset.univ ∈ B then
      c.1.1 (fun i ↦ baryArgmax K (t i).1) else 0) - c.1.1 (fun i ↦ baryArgmax K (t i).1) = 0
    simp only [hmem, ↓reduceIte, sub_self]

/-- Helper homeomorphism identifying `polyhedron K B` with the closed subtype
`(Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L))` for `B ⊆ L`. -/
@[expose] def polyhedronSubtypeHomeomorph {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] {B L : Set (Finset V)} (hBL : B ⊆ L) :
    polyhedron K B ≃ₜ (Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)) where
  toFun x := ⟨⟨x.1, polyhedron_mono K hBL x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Homeomorphism between pairs induces a bijection on `RelASCohomology`. -/
theorem relASCohomologyMap_bijective_of_homeomorph {Z₁ Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] {A₁ : Set Z₁} {A₂ : Set Z₂}
    (e : Z₁ ≃ₜ Z₂) (he : e '' A₁ = A₂) (k : ℕ) :
    let F : C(Z₁, Z₂) := ⟨e, e.continuous⟩
    have hF : F '' A₁ ⊆ A₂ := he.le
    Function.Bijective (relASCohomologyMap F hF k) := by
  intro F hF
  let G : C(Z₂, Z₁) := ⟨e.symm, e.symm.continuous⟩
  have hG : G '' A₂ ⊆ A₁ := by
    rintro _ ⟨z₂, hz₂, rfl⟩; rw [← he] at hz₂; obtain ⟨z₁, hz₁, rfl⟩ := hz₂
    change e.symm (e z₁) ∈ A₁; rwa [e.symm_apply_apply]
  have h1 : ∀ y, relASCohomologyMap F hF k (relASCohomologyMap G hG k y) = y := fun y ↦ by
    have hcomp : (G.comp F) '' A₁ ⊆ A₁ := by
      rintro _ ⟨a, ha, rfl⟩; exact hG ⟨F a, hF ⟨a, ha, rfl⟩, rfl⟩
    rw [← PaperLib.relASCohomologyMap_comp G F hG hF hcomp]
    have hfg : G.comp F = ContinuousMap.id Z₁ := ContinuousMap.ext e.symm_apply_apply
    have hcongr : ∀ (f₁ f₂ : C(Z₁, Z₁)) (hf₁ : f₁ '' A₁ ⊆ A₁) (hf₂ : f₂ '' A₁ ⊆ A₁),
        f₁ = f₂ → relASCohomologyMap f₁ hf₁ k y = relASCohomologyMap f₂ hf₂ k y := by
      rintro f _ hf₁ hf₂ rfl; rfl
    rw [hcongr _ (ContinuousMap.id Z₁) _ (by simp) hfg, PaperLib.relASCohomologyMap_id]
  have h2 : ∀ x, relASCohomologyMap G hG k (relASCohomologyMap F hF k x) = x := fun x ↦ by
    have hcomp : (F.comp G) '' A₂ ⊆ A₂ := by
      rintro _ ⟨a, ha, rfl⟩; exact hF ⟨G a, hG ⟨a, ha, rfl⟩, rfl⟩
    rw [← PaperLib.relASCohomologyMap_comp F G hF hG hcomp]
    have hgf : F.comp G = ContinuousMap.id Z₂ := ContinuousMap.ext e.apply_symm_apply
    have hcongr : ∀ (f₁ f₂ : C(Z₂, Z₂)) (hf₁ : f₁ '' A₂ ⊆ A₂) (hf₂ : f₂ '' A₂ ⊆ A₂),
        f₁ = f₂ → relASCohomologyMap f₁ hf₁ k x = relASCohomologyMap f₂ hf₂ k x := by
      rintro f _ hf₁ hf₂ rfl; rfl
    rw [hcongr _ (ContinuousMap.id Z₂) _ (by simp) hgf, PaperLib.relASCohomologyMap_id]
  exact ⟨fun a b hab ↦ by rw [← h2 a, ← h2 b, hab], fun y ↦ ⟨relASCohomologyMap G hG k y, h1 y⟩⟩

/-- Composition of a continuous pair map with `relASCohomologyRestrict`. -/
theorem relASCohomologyMap_comp_restrict {Z₁ Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {A₁ : Set Z₁} {A₂ B₂ : Set Z₂}
    (f : C(Z₁, B₂)) (hf : f '' A₁ ⊆ (Subtype.val ⁻¹' A₂ : Set B₂))
    (g : C(Z₁, Z₂)) (hg : g '' A₁ ⊆ A₂) (hfg : ∀ x, (f x).1 = g x)
    (k : ℕ) (x : RelASCohomology Z₂ A₂ k) :
    relASCohomologyMap f hf k (relASCohomologyRestrict (A := A₂) (B := B₂) k x) =
      relASCohomologyMap g hg k x := by
  have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(B₂, Z₂)).comp f = g :=
    ContinuousMap.ext hfg
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z₂ A₂ k) x
  rw [relASCohomologyRestrict_mk, relASCohomologyMap_mk, relASCohomologyMap_mk]
  congr 1; ext1; ext1
  have h1 := (DFunLike.congr_fun
    (asCochainMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(B₂, Z₂)) f k) c.1.1).symm
  rw [heq] at h1
  exact h1

/-- Naturality of `relASCohomologyIncl` with respect to `relASCohomologyMap`. -/
theorem relASCohomologyIncl_comp_map {Z₁ Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {A₁ B₁ : Set Z₁} {A₂ B₂ : Set Z₂}
    (f : C(Z₁, Z₂)) (hAB₁ : A₁ ⊆ B₁) (hAB₂ : A₂ ⊆ B₂)
    (hfB : f '' B₁ ⊆ B₂) (hfA : f '' A₁ ⊆ A₂) (k : ℕ) (x : RelASCohomology Z₂ B₂ k) :
    relASCohomologyIncl hAB₁ k (relASCohomologyMap f hfB k x) =
      relASCohomologyMap f hfA k (relASCohomologyIncl hAB₂ k x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z₂ B₂ k) x
  rw [relASCohomologyMap_mk, relASCohomologyIncl_mk, relASCohomologyIncl_mk, relASCohomologyMap_mk]
  congr 1; ext1; ext1
  change asCochainMap (ContinuousMap.id Z₁) k (asCochainMap f k c.1.1) =
    asCochainMap f k (asCochainMap (ContinuousMap.id Z₂) k c.1.1)
  rw [asCochainMap_id, asCochainMap_id]; rfl

/-- `simpToAS` commutes with triple connecting homomorphisms for `A ⊆ B ⊆ L` with `B` finite. -/
theorem simpToAS_connectingHom {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected]
    {L B A : Set (Finset V)} (hL : IsSubcomplex L) (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (hAB : A ⊆ B) (hBL : B ⊆ L) (hBK : B ⊆ K.faces) (hBfin : B.Finite) (k : ℕ)
    (β : RelSimpCohomology hB (isSubcomplex_inter hB hA) k) :
    let hBclosed : IsClosed (Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)) :=
      (isClosed_polyhedron K hB hBK hBfin).preimage continuous_subtype_val
    let e := polyhedronSubtypeHomeomorph K hBL
    let eMap : C((Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)), polyhedron K B) :=
      ⟨e.symm, e.symm.continuous⟩
    have heMap : eMap '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K A)) ⊆
        (Subtype.val ⁻¹' polyhedron K (B ∩ A)) := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    simpToAS K hL hB (k + 1) (relSimpTripleConnectingHom hL hB hA hAB hBL k β) =
      relASTripleConnectingHom hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) k
        (relASCohomologyMap eMap heMap k
          (simpToAS K hB (isSubcomplex_inter hB hA) k β)) := by
  intro hBclosed e eMap heMap
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
    (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) β
  change QuotientAddGroup.mk' _ _ =
    relASTripleConnectingHom hBclosed _ k
      (relASCohomologyMap eMap heMap k (QuotientAddGroup.mk' _ _))
  rw [relASCohomologyMap_mk, relASTripleConnectingHom_mk, ← sub_eq_zero, ← map_sub,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    mem_relASCoboundarySubgroup_succ_iff]
  let bExt : RelSimpCochain L A k := relSimpCochainZeroExtend hBL k b.1
  let cAS : ASCochain (polyhedron K L) k := (simpToASCochain K hA k bExt).1
  let zAS : ASCochain (polyhedron K L) k :=
    asZeroExtendCochain hBclosed k (asCochainMap eMap k (simpToASCochain K
      (isSubcomplex_inter hB hA) k b.1).1)
  have hdiff_rel : cAS - zAS ∈
      relASCochainSubgroup (polyhedron K L) (Subtype.val ⁻¹' polyhedron K B) k := by
    rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain]
    change asRestrict (polyhedron K L) (Subtype.val ⁻¹' polyhedron K B) k (asCochainMk _) -
      asCochainMap eMap k (asCochainMk _) = 0
    rw [asRestrict_asCochainMk, asCochainMap_asCochainMk, ← map_sub, asCochainMk_eq_zero_iff]
    refine ⟨{univ}, by simp, by simp, fun _ _ t _ ↦ ?_⟩
    exact sub_self _
  refine ⟨⟨cAS - zAS, hdiff_rel⟩, Subtype.ext ?_⟩
  change asCoboundary (polyhedron K L) k (cAS - zAS) =
    (simpToASCochain K hB (k + 1) _).1 - asCoboundary (polyhedron K L) k zAS
  rw [map_sub]
  congr 1
  exact asCoboundary_simpToASCochain K hL hA k bExt

end SimpToASMap

/-! ### 3. Finite Simplicial-to-Alexander–Spanier Isomorphism -/

section FiniteSimpASIsomorphism

/-- **Base induction**: `simpToAS` is bijective on every simplex-boundary pair `(Δ(σ), ∂Δ(σ))`. -/
theorem simpToAS_bijective_simplex_boundary {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected] :
    ∀ (d : ℕ) {σ : Finset V}, σ ∈ K.faces → σ.card = d + 1 → ∀ k : ℕ,
      Function.Bijective (simpToAS K (isSubcomplex_simplexSubcomplex σ)
        (isSubcomplex_simplexBoundarySubcomplex σ) k)
  | 0, σ, hσK, hcard, k => by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    have hbd_empty : simplexBoundarySubcomplex ({v} : Finset V) = ∅ := by
      ext τ; simp only [mem_simplexBoundarySubcomplex_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hne hssub
      have hle : τ.card < 1 := by simpa using Finset.card_lt_card hssub
      have hpos : 0 < τ.card := Finset.card_pos.mpr hne
      omega
    have hgen : ∀ (B : Set (Finset V)) (hB : IsSubcomplex B), B = ∅ →
        Function.Bijective (simpToAS K (isSubcomplex_simplexSubcomplex ({v} : Finset V)) hB k) := by
      rintro _ _ rfl
      cases k with
      | zero =>
        let eSimp := relSimpCohomologyPointZeroEquiv v
        let eAS := relASCohomologyPointZeroEquiv K v
        have hcomp : ∀ α, eAS (simpToAS K (isSubcomplex_simplexSubcomplex ({v} : Finset V))
            isSubcomplex_empty 0 α) = eSimp α := fun α ↦ by
          obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
            (relSimpCoboundarySubgroup (isSubcomplex_simplexSubcomplex ({v} : Finset V))
              isSubcomplex_empty 0) α
          change c.1.1 (fun _ ↦
              baryArgmax K (AbstractSimplicialComplex.SimplicialMetric.vertex K v)) =
            c.1.1 (fun _ ↦ v)
          simp [baryArgmax_vertex]
        have hcomp_eq : (eAS.toAddMonoidHom.comp (simpToAS K
            (isSubcomplex_simplexSubcomplex ({v} : Finset V)) isSubcomplex_empty 0)) =
            eSimp.toAddMonoidHom := AddMonoidHom.ext hcomp
        have hbij_comp : Function.Bijective (eAS.toAddMonoidHom.comp (simpToAS K
            (isSubcomplex_simplexSubcomplex ({v} : Finset V)) isSubcomplex_empty 0)) := by
          rw [hcomp_eq]; exact eSimp.bijective
        exact ⟨fun a b h ↦ hbij_comp.1 (by simp [h]), fun y ↦ by
          obtain ⟨a, ha⟩ := hbij_comp.2 (eAS y)
          exact ⟨a, eAS.injective ha⟩⟩
      | succ m =>
        have _ := subsingleton_relSimpCohomology_point_succ v m
        have _ := subsingleton_relASCohomology_point_succ K v m
        exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    exact hgen _ _ hbd_empty
  | m + 1, σ, hσK, hcard, k => by
    cases k with
    | zero =>
      have _ := subsingleton_relSimpCohomology_simplex_boundary_zero (σ := σ) (by omega)
      have _ := subsingleton_relASCohomology_simplex_boundary_zero K hσK (by omega)
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    | succ j =>
      obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces hσK).1
      let τ : Finset V := σ.erase v₀
      have hτcard : τ.card = m + 1 := by
        have h1 := Finset.card_erase_add_one hv₀
        change (σ.erase v₀).card = m + 1
        omega
      have hτK : τ ∈ K.faces :=
        K.isRelLowerSet_faces.mem_of_le hσK (Finset.erase_subset v₀ σ)
          (Finset.card_pos.mp (by omega))
      let L := simplexSubcomplex σ
      let B := simplexBoundarySubcomplex σ
      let A := simplexHornSubcomplex σ v₀
      let T := simplexSubcomplex τ
      have hL := isSubcomplex_simplexSubcomplex σ
      have hB := isSubcomplex_simplexBoundarySubcomplex σ
      have hA := isSubcomplex_simplexHornSubcomplex σ v₀
      have hT := isSubcomplex_simplexSubcomplex τ
      have hAB : A ⊆ B := fun ρ hρ ↦ ⟨hρ.1, hρ.2.1⟩
      have hBL : B ⊆ L := fun ρ hρ ↦ ⟨hρ.1, hρ.2.subset⟩
      have hTB : T ⊆ B := fun ρ hρ ↦
        ⟨hρ.1, Finset.ssubset_iff_subset_ne.mpr
          ⟨hρ.2.trans (Finset.erase_subset v₀ σ), fun heq ↦ by
            have := Finset.card_le_card hρ.2; rw [heq] at this; omega⟩⟩
      have hL_sub : L ⊆ K.faces := fun ρ hρ ↦ K.isRelLowerSet_faces.mem_of_le hσK hρ.2 hρ.1
      have hL_fin : L.Finite := σ.powerset.finite_toSet.subset fun ρ hρ ↦
        Finset.mem_powerset.mpr hρ.2
      have hB_sub : B ⊆ K.faces := hBL.trans hL_sub
      have hB_fin : B.Finite := hL_fin.subset hBL
      have hA_sub : A ⊆ K.faces := hAB.trans hB_sub
      have hA_fin : A.Finite := hB_fin.subset hAB
      have hT_sub : T ⊆ K.faces := hTB.trans hB_sub
      have hT_fin : T.Finite := hB_fin.subset hTB
      have hTA_union : T ∪ A = B := by
        ext ρ
        constructor
        · rintro (hρ | hρ)
          · exact hTB hρ
          · exact hAB hρ
        · intro hρ
          by_cases hρτ : ρ = τ
          · exact Or.inl ⟨hρ.1, hρτ.le⟩
          · exact Or.inr ⟨hρ.1, hρ.2, hρτ⟩
      have hTA_inter : T ∩ A = simplexBoundarySubcomplex τ := by
        ext ρ
        constructor
        · rintro ⟨hρT, hρA⟩
          exact ⟨hρT.1, Finset.ssubset_iff_subset_ne.mpr ⟨hρT.2, hρA.2.2⟩⟩
        · intro hρ
          exact ⟨⟨hρ.1, hρ.2.subset⟩,
            ⟨hρ.1, lt_of_lt_of_le hρ.2 (Finset.erase_subset v₀ σ), hρ.2.ne⟩⟩
      have hBA_inter : B ∩ A = A := Set.inter_eq_right.mpr hAB
      -- Step 1: Connecting hom on the simplicial triple `(L, B, A)` is bijective.
      have _ := subsingleton_relSimpCohomology_simplex_horn (σ := σ) hv₀ (by omega) j
      have _ := subsingleton_relSimpCohomology_simplex_horn (σ := σ) hv₀ (by omega) (j + 1)
      have hδSimp_bij : Function.Bijective (relSimpTripleConnectingHom hL hB hA hAB hBL j) := by
        constructor
        · intro x y hxy
          rw [← sub_eq_zero, ← map_sub] at hxy
          rw [← sub_eq_zero]
          obtain ⟨α, hα⟩ := (relSimpTriple_exact_at_BA hL hB hA hAB hBL j (x - y)).mp hxy
          rw [Subsingleton.elim α 0, map_zero] at hα
          exact hα.symm
        · intro γ
          have h0 : relSimpCohomologyIncl hL hA hB hAB (j + 1) γ = 0 := Subsingleton.elim _ _
          exact (relSimpTriple_exact_at_LB hL hB hA hAB hBL j γ).mp h0
      -- Step 2: Connecting hom on the AS triple `(|L|, |B|, |A|)` is bijective.
      have hBclosed : IsClosed (Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)) :=
        (isClosed_polyhedron K hB hB_sub hB_fin).preimage continuous_subtype_val
      have _ := subsingleton_relASCohomology_simplex_horn K hσK hv₀ (by omega) j
      have _ := subsingleton_relASCohomology_simplex_horn K hσK hv₀ (by omega) (j + 1)
      have hδAS_bij : Function.Bijective (relASTripleConnectingHom hBclosed
          (Set.preimage_mono (polyhedron_mono K hAB)) j) := by
        constructor
        · intro x y hxy
          rw [← sub_eq_zero, ← map_sub] at hxy
          rw [← sub_eq_zero]
          obtain ⟨α, hα⟩ := (relASTriple_exact_at_BA hBclosed
            (Set.preimage_mono (polyhedron_mono K hAB)) j (x - y)).mp hxy
          rw [Subsingleton.elim α 0, map_zero] at hα
          exact hα.symm
        · intro γ
          have h0 : relASCohomologyIncl (Set.preimage_mono (polyhedron_mono K hAB)) (j + 1) γ = 0 :=
            Subsingleton.elim _ _
          exact (relASTriple_exact_at_YB hBclosed
            (Set.preimage_mono (polyhedron_mono K hAB)) j γ).mp h0
      -- Step 3: Simplicial and AS excision on `(B, A) = (T ∪ A, A) → (T, ∂T)` + IH on `τ`.
      have hIH := simpToAS_bijective_simplex_boundary K m hτK hτcard j
      have hSimpExc : Function.Bijective (relSimpCohomologyRestrict hB hT
          (isSubcomplex_inter hB hA) hTB j) := by
        have hgen : ∀ (B' A' : Set (Finset V)) (hB' : IsSubcomplex B') (hA' : IsSubcomplex A')
            (hTB' : T ⊆ B'), B' = T ∪ A → A' = A →
            Function.Bijective (relSimpCohomologyRestrict hB' hT hA' hTB' j) := by
          rintro _ _ _ _ _ rfl rfl
          exact relSimpCohomologyRestrict_bijective_of_union hT hA j
        exact hgen B (B ∩ A) hB (isSubcomplex_inter hB hA) hTB hTA_union.symm hBA_inter
      have _ : CompactSpace (polyhedron K B) := isCompact_iff_compactSpace.mp
        (isCompact_polyhedron K hB hB_sub hB_fin)
      have hTclosedB : IsClosed (Subtype.val ⁻¹' polyhedron K T : Set (polyhedron K B)) :=
        (isClosed_polyhedron K hT hT_sub hT_fin).preimage continuous_subtype_val
      have hAclosedB : IsClosed (Subtype.val ⁻¹' polyhedron K (B ∩ A) : Set (polyhedron K B)) := by
        rw [hBA_inter]
        exact (isClosed_polyhedron K hA hA_sub hA_fin).preimage continuous_subtype_val
      have hcovB : (Subtype.val ⁻¹' polyhedron K T : Set (polyhedron K B)) ∪
          (Subtype.val ⁻¹' polyhedron K (B ∩ A)) = univ := by
        ext x; simp only [mem_union, mem_preimage, mem_univ, iff_true]
        rw [hBA_inter]
        have hx : x.1.toRealization.1.support ∈ T ∪ A := hTA_union.symm ▸ x.2
        exact hx
      let eT := polyhedronSubtypeHomeomorph K hTB
      have hASExc1 := relASCohomologyRestrict_bijective_of_union_eq_univ hTclosedB hAclosedB hcovB j
      -- Combine the commutative square: `restrictAS ∘ simpToAS_B = simpToAS_T ∘ restrictSimp`
      let inclTB : C(polyhedron K T, polyhedron K B) :=
        ⟨fun x ↦ ⟨x.1, polyhedron_mono K hTB x.2⟩, continuous_subtype_val.subtype_mk _⟩
      have hinclTB : inclTB '' (Subtype.val ⁻¹' polyhedron K (T ∩ (B ∩ A))) ⊆
          (Subtype.val ⁻¹' polyhedron K (B ∩ A)) := by
        rintro _ ⟨x, hx, rfl⟩; exact hx.2
      have hASExc_bij : Function.Bijective (relASCohomologyMap inclTB hinclTB j) := by
        have heT_sub : (⟨eT, eT.continuous⟩ : C(polyhedron K T, _)) ''
            (Subtype.val ⁻¹' polyhedron K (T ∩ (B ∩ A))) ⊆
            (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K (B ∩ A))) := by
          rintro _ ⟨x, hx, rfl⟩; exact hx.2
        have hfac : relASCohomologyMap inclTB hinclTB j =
            (relASCohomologyMap ⟨eT, eT.continuous⟩ heT_sub j).comp
              (relASCohomologyRestrict (A := Subtype.val ⁻¹' polyhedron K (B ∩ A))
                (B := Subtype.val ⁻¹' polyhedron K T) j) :=
          AddMonoidHom.ext fun α ↦
            (relASCohomologyMap_comp_restrict ⟨eT, eT.continuous⟩ heT_sub inclTB hinclTB
              (fun _ ↦ rfl) j α).symm
        rw [hfac]
        have heImg : eT '' (Subtype.val ⁻¹' polyhedron K (T ∩ (B ∩ A))) =
            (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K (B ∩ A))) := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact hx.2
          · intro hy; exact ⟨⟨y.1.1, y.2⟩, ⟨y.2, hy⟩, rfl⟩
        have h2 := relASCohomologyMap_bijective_of_homeomorph eT heImg j
        exact h2.comp hASExc1
      have hsimpToAS_T_bij : Function.Bijective (simpToAS K hT
          (isSubcomplex_inter hT (isSubcomplex_inter hB hA)) j) := by
        have hEq : T ∩ (B ∩ A) = simplexBoundarySubcomplex τ := by
          rw [hBA_inter]; exact hTA_inter
        have hgen : ∀ (A' : Set (Finset V)) (hA' : IsSubcomplex A'),
            A' = simplexBoundarySubcomplex τ → Function.Bijective (simpToAS K hT hA' j) := by
          rintro _ _ rfl; exact hIH
        exact hgen _ _ hEq
      have hsimpToAS_B_bij : Function.Bijective (simpToAS K hB (isSubcomplex_inter hB hA) j) := by
        have hsq : ∀ α, relASCohomologyMap inclTB hinclTB j
            (simpToAS K hB (isSubcomplex_inter hB hA) j α) =
            simpToAS K hT (isSubcomplex_inter hT (isSubcomplex_inter hB hA)) j
              (relSimpCohomologyRestrict hB hT (isSubcomplex_inter hB hA) hTB j α) :=
          fun α ↦ (simpToAS_restrict K hB hT (isSubcomplex_inter hB hA) hTB j α).symm
        have hcomp_bij : Function.Bijective (fun α ↦ relASCohomologyMap inclTB hinclTB j
            (simpToAS K hB (isSubcomplex_inter hB hA) j α)) := by
          have : (fun α ↦ relASCohomologyMap inclTB hinclTB j
              (simpToAS K hB (isSubcomplex_inter hB hA) j α)) =
              (simpToAS K hT (isSubcomplex_inter hT (isSubcomplex_inter hB hA)) j) ∘
                (relSimpCohomologyRestrict hB hT (isSubcomplex_inter hB hA) hTB j) :=
            funext hsq
          rw [this]; exact hsimpToAS_T_bij.comp hSimpExc
        exact ⟨fun a b h ↦ hcomp_bij.1 (by simp [h]), fun y ↦ by
          obtain ⟨a, ha⟩ := hcomp_bij.2 (relASCohomologyMap inclTB hinclTB j y)
          exact ⟨a, hASExc_bij.1 ha⟩⟩
      -- Step 4: Transfer bijectivity across the connecting hom square to `(L, B)` in `j + 1`.
      let eB := polyhedronSubtypeHomeomorph K hBL
      let eBMap : C((Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)), polyhedron K B) :=
        ⟨eB.symm, eB.symm.continuous⟩
      have heBMap : eBMap '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K A)) ⊆
          (Subtype.val ⁻¹' polyhedron K (B ∩ A)) := by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
      have heB_bij : Function.Bijective (relASCohomologyMap eBMap heBMap j) :=
        relASCohomologyMap_bijective_of_homeomorph eB.symm (by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
          · intro hy; exact ⟨⟨⟨y.1, polyhedron_mono K hBL y.2⟩, y.2⟩, hy.2, rfl⟩) j
      have hcomm : ∀ β, simpToAS K hL hB (j + 1) (relSimpTripleConnectingHom hL hB hA hAB hBL j β) =
          relASTripleConnectingHom hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) j
            (relASCohomologyMap eBMap heBMap j (simpToAS K hB (isSubcomplex_inter hB hA) j β)) :=
        fun β ↦ simpToAS_connectingHom K hL hB hA hAB hBL hB_sub hB_fin j β
      have hRHS_bij : Function.Bijective (fun β ↦
          relASTripleConnectingHom hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) j
            (relASCohomologyMap eBMap heBMap j (simpToAS K hB (isSubcomplex_inter hB hA) j β))) :=
        hδAS_bij.comp (heB_bij.comp hsimpToAS_B_bij)
      constructor
      · intro x y hxy
        obtain ⟨β₁, rfl⟩ := hδSimp_bij.2 x
        obtain ⟨β₂, rfl⟩ := hδSimp_bij.2 y
        rw [hcomm β₁, hcomm β₂] at hxy
        exact congrArg _ (hRHS_bij.1 hxy)
      · intro z
        obtain ⟨β, hβ⟩ := hRHS_bij.2 z
        exact ⟨relSimpTripleConnectingHom hL hB hA hAB hBL j β, (hcomm β).trans hβ⟩

/-- **Finite Simplicial-to-Alexander–Spanier Isomorphism**: for any finite subcomplex pair
`A ⊆ L ⊆ K.faces` and every degree `k : ℕ`, `simpToAS` is an isomorphism. -/
theorem simpToAS_bijective {V : Type u} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Fact K.oneSkeleton.Connected] :
    ∀ (n : ℕ) {L A : Set (Finset V)} (hL : IsSubcomplex L) (hA : IsSubcomplex A),
      A ⊆ L → L ⊆ K.faces → L.Finite →
      (L \ A).ncard = n → ∀ k : ℕ, Function.Bijective (simpToAS K hL hA k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L A hL hA hAL hLK hLfin hncard k
    by_cases hn0 : n = 0
    · subst hn0
      have hdiff_empty : L \ A = ∅ :=
        (Set.ncard_eq_zero (hLfin.subset Set.sdiff_subset)).mp hncard
      have hLA : L = A := Set.Subset.antisymm (Set.sdiff_eq_empty.mp hdiff_empty) hAL
      subst hLA
      have hSimp0 : Subsingleton (RelSimpCohomology hL hL k) := by
        refine subsingleton_iff.mpr fun α β ↦ ?_
        have hz : ∀ γ : RelSimpCohomology hL hL k, γ = 0 := fun γ ↦ by
          obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hL k) γ
          have hc0 : c = 0 := Subtype.ext (by
            ext s
            by_cases hs : Finset.image s Finset.univ ∈ L
            · exact c.1.eq_zero_of_mem hs
            · exact c.1.eq_zero_of_not_mem hs)
          rw [hc0, map_zero]
        rw [hz α, hz β]
      have hAS0 : Subsingleton (RelASCohomology (polyhedron K L)
          (Subtype.val ⁻¹' polyhedron K L) k) := by
        refine subsingleton_iff.mpr fun α β ↦ ?_
        have hz : ∀ γ : RelASCohomology (polyhedron K L)
            (Subtype.val ⁻¹' polyhedron K L) k, γ = 0 := fun γ ↦ by
          obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
            (relASCoboundarySubgroup (polyhedron K L) (Subtype.val ⁻¹' polyhedron K L) k) γ
          have hpre : (Subtype.val ⁻¹' polyhedron K L : Set (polyhedron K L)) = univ :=
            eq_univ_of_forall fun x ↦ x.2
          have hc0 : c.1.1 = 0 := by
            have h := (asRestrict_eq_zero_iff_mem _ k c.1.1).mpr c.1.2
            obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup _ k) c.1.1
            change asCochainMk φ = c.1.1 at hφ
            rw [← hφ, asRestrict_asCochainMk, asCochainMk_eq_zero_iff] at h
            obtain ⟨U, hUo, hUcov, hU0⟩ := h
            rw [← hφ, asCochainMk_eq_zero_iff]
            let e : (Subtype.val ⁻¹' polyhedron K L : Set (polyhedron K L)) ≃ₜ polyhedron K L :=
              { toFun := Subtype.val
                invFun := fun x ↦ ⟨x, x.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                continuous_toFun := continuous_subtype_val
                continuous_invFun := continuous_id.subtype_mk _ }
            refine ⟨(fun W ↦ e.symm ⁻¹' W) '' U, ?_, ?_, ?_⟩
            · rintro _ ⟨W, hW, rfl⟩; exact (hUo W hW).preimage e.symm.continuous
            · refine eq_univ_of_forall fun x ↦ ?_
              obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp (hUcov ▸ mem_univ (e.symm x))
              exact mem_sUnion.mpr ⟨e.symm ⁻¹' W, ⟨W, hW, rfl⟩, hxW⟩
            · rintro _ ⟨W, hW, rfl⟩ t ht
              exact hU0 W hW (e.symm ∘ t) (by rintro _ ⟨i, rfl⟩; exact ht ⟨i, rfl⟩)
          have hc_zero : c = 0 := Subtype.ext (Subtype.ext hc0)
          rw [hc_zero, map_zero]
        rw [hz α, hz β]
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    · -- Pick a maximal-cardinality simplex `σ ∈ L \ A` and set `L' = L \ {σ}`.
      have hne_diff : (L \ A).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (hncard.symm ▸ hn0)
      have hdiff_fin : (L \ A).Finite := hLfin.subset Set.sdiff_subset
      obtain ⟨σ, hσ_mem, hσ_max⟩ :=
        Finset.exists_max_image hdiff_fin.toFinset Finset.card
          (Set.Finite.toFinset_nonempty (s := L \ A) hdiff_fin |>.mpr hne_diff)
      have hσL : σ ∈ L := (hdiff_fin.mem_toFinset.mp hσ_mem).1
      have hσA : σ ∉ A := (hdiff_fin.mem_toFinset.mp hσ_mem).2
      have hσK : σ ∈ K.faces := hLK hσL
      let B : Set (Finset V) := L \ {σ}
      have hB : IsSubcomplex B :=
        ⟨fun _ hρ ↦ hL.nonempty hρ.1, fun {τ ρ} hρ hτρ hτne ↦
          ⟨hL.subset_mem hρ.1 hτρ hτne, fun heq ↦ by
            subst heq
            have hρ_notA : ρ ∉ A := fun hρA ↦ hσA (hA.subset_mem hρA hτρ hτne)
            have hle : ρ.card ≤ τ.card := hσ_max ρ (hdiff_fin.mem_toFinset.mpr ⟨hρ.1, hρ_notA⟩)
            exact hρ.2 (Finset.eq_of_subset_of_card_le hτρ hle).symm⟩⟩
      have hAB : A ⊆ B := fun ρ hρ ↦ ⟨hAL hρ, fun heq ↦ hσA (heq ▸ hρ)⟩
      have hBL : B ⊆ L := Set.sdiff_subset
      have hBK : B ⊆ K.faces := hBL.trans hLK
      have hBfin : B.Finite := hLfin.subset hBL
      have hBdiff : B \ A = (L \ A) \ {σ} := by ext ρ; simp [B]; tauto
      have hBncard : (B \ A).ncard < n := by
        rw [hBdiff, Set.ncard_sdiff_singleton_of_mem (show σ ∈ L \ A from ⟨hσL, hσA⟩), hncard]
        omega
      have hIH_BA : ∀ j, Function.Bijective (simpToAS K hB (isSubcomplex_inter hB hA) j) := by
        have hBA : B ∩ A = A := Set.inter_eq_right.mpr hAB
        intro j
        have hgen : ∀ (A' : Set (Finset V)) (hA' : IsSubcomplex A'),
            A = A' → Function.Bijective (simpToAS K hB hA' j) := by
          rintro _ _ rfl
          exact ih (B \ A).ncard hBncard hB hA hAB hBK hBfin rfl j
        exact hgen _ _ hBA.symm
      -- Excision `(L, B) ≃ (Δ(σ), ∂Δ(σ))` via `L = Δ(σ) ∪ B` and `Δ(σ) ∩ B = ∂Δ(σ)`.
      let S := simplexSubcomplex σ
      have hS := isSubcomplex_simplexSubcomplex σ
      have hSL : S ⊆ L := fun ρ hρ ↦ hL.subset_mem hσL hρ.2 hρ.1
      have hSB_union : S ∪ B = L := by
        ext ρ; constructor
        · rintro (hρ | hρ)
          · exact hSL hρ
          · exact hBL hρ
        · intro hρ
          by_cases heq : ρ = σ
          · exact Or.inl ⟨hL.nonempty hρ, heq.le⟩
          · exact Or.inr ⟨hρ, heq⟩
      have hSB_inter : S ∩ B = simplexBoundarySubcomplex σ := by
        ext ρ; constructor
        · rintro ⟨hρS, hρB⟩
          exact ⟨hρS.1, Finset.ssubset_iff_subset_ne.mpr ⟨hρS.2, hρB.2⟩⟩
        · intro hρ
          exact ⟨⟨hρ.1, hρ.2.subset⟩, ⟨hL.subset_mem hσL hρ.2.subset hρ.1, hρ.2.ne⟩⟩
      have hbij_LB : ∀ j, Function.Bijective (simpToAS K hL hB j) := fun j ↦ by
        have hSimpExc : Function.Bijective (relSimpCohomologyRestrict hL hS hB hSL j) := by
          have hgen : ∀ (L' : Set (Finset V)) (hL' : IsSubcomplex L') (hSL' : S ⊆ L'),
              L' = S ∪ B → Function.Bijective (relSimpCohomologyRestrict hL' hS hB hSL' j) := by
            rintro _ _ _ rfl
            exact relSimpCohomologyRestrict_bijective_of_union hS hB j
          exact hgen L hL hSL hSB_union.symm
        have _ : CompactSpace (polyhedron K L) := isCompact_iff_compactSpace.mp
          (isCompact_polyhedron K hL hLK hLfin)
        have hSclosedL : IsClosed (Subtype.val ⁻¹' polyhedron K S : Set (polyhedron K L)) :=
          (isClosed_polyhedron K hS (hSL.trans hLK) (hLfin.subset hSL)).preimage
            continuous_subtype_val
        have hBclosedL : IsClosed (Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)) :=
          (isClosed_polyhedron K hB hBK hBfin).preimage continuous_subtype_val
        have hcovL : (Subtype.val ⁻¹' polyhedron K S : Set (polyhedron K L)) ∪
            (Subtype.val ⁻¹' polyhedron K B) = univ := by
          ext x; simp only [mem_union, mem_preimage, mem_univ, iff_true]
          exact (Set.ext_iff.mp hSB_union _).mpr x.2
        have hASExc1 := relASCohomologyRestrict_bijective_of_union_eq_univ hSclosedL hBclosedL
          hcovL j
        let eS := polyhedronSubtypeHomeomorph K hSL
        let inclSL : C(polyhedron K S, polyhedron K L) :=
          ⟨fun x ↦ ⟨x.1, polyhedron_mono K hSL x.2⟩, continuous_subtype_val.subtype_mk _⟩
        have hinclSL : inclSL '' (Subtype.val ⁻¹' polyhedron K (S ∩ B)) ⊆
            (Subtype.val ⁻¹' polyhedron K B) := by
          rintro _ ⟨x, hx, rfl⟩; exact hx.2
        have hASExc_bij : Function.Bijective (relASCohomologyMap inclSL hinclSL j) := by
          have heS_sub : (⟨eS, eS.continuous⟩ : C(polyhedron K S, _)) ''
              (Subtype.val ⁻¹' polyhedron K (S ∩ B)) ⊆
              (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K B)) := by
            rintro _ ⟨x, hx, rfl⟩; exact hx.2
          have hfac : relASCohomologyMap inclSL hinclSL j =
              (relASCohomologyMap ⟨eS, eS.continuous⟩ heS_sub j).comp
                (relASCohomologyRestrict (A := Subtype.val ⁻¹' polyhedron K B)
                  (B := Subtype.val ⁻¹' polyhedron K S) j) :=
            AddMonoidHom.ext fun α ↦
              (relASCohomologyMap_comp_restrict ⟨eS, eS.continuous⟩ heS_sub inclSL hinclSL
                (fun _ ↦ rfl) j α).symm
          rw [hfac]
          have heImg : eS '' (Subtype.val ⁻¹' polyhedron K (S ∩ B)) =
              (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K B)) := by
            ext y; constructor
            · rintro ⟨x, hx, rfl⟩; exact hx.2
            · intro hy; exact ⟨⟨y.1.1, y.2⟩, ⟨y.2, hy⟩, rfl⟩
          exact (relASCohomologyMap_bijective_of_homeomorph eS heImg j).comp hASExc1
        have hσcard_pos : ∃ d, σ.card = d + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (hL.nonempty hσL))
        obtain ⟨d, hd⟩ := hσcard_pos
        have hbase : Function.Bijective (simpToAS K hS (isSubcomplex_inter hS hB) j) := by
          have hgen : ∀ (A' : Set (Finset V)) (hA' : IsSubcomplex A'),
              A' = simplexBoundarySubcomplex σ → Function.Bijective (simpToAS K hS hA' j) := by
            rintro _ _ rfl
            exact simpToAS_bijective_simplex_boundary K d hσK hd j
          exact hgen _ _ hSB_inter
        have hsq : ∀ α, relASCohomologyMap inclSL hinclSL j (simpToAS K hL hB j α) =
            simpToAS K hS (isSubcomplex_inter hS hB) j
              (relSimpCohomologyRestrict hL hS hB hSL j α) :=
          fun α ↦ (simpToAS_restrict K hL hS hB hSL j α).symm
        have hcomp_bij : Function.Bijective (fun α ↦ relASCohomologyMap inclSL hinclSL j
            (simpToAS K hL hB j α)) := by
          have : (fun α ↦ relASCohomologyMap inclSL hinclSL j (simpToAS K hL hB j α)) =
              (simpToAS K hS (isSubcomplex_inter hS hB) j) ∘
                (relSimpCohomologyRestrict hL hS hB hSL j) := funext hsq
          rw [this]; exact hbase.comp hSimpExc
        exact ⟨fun a b h ↦ hcomp_bij.1 (by simp [h]), fun y ↦ by
          obtain ⟨a, ha⟩ := hcomp_bij.2 (relASCohomologyMap inclSL hinclSL j y)
          exact ⟨a, hASExc_bij.1 ha⟩⟩
      -- Five lemma on the triple `(L, B, A)`!
      have hBclosed : IsClosed (Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)) :=
        (isClosed_polyhedron K hB hBK hBfin).preimage continuous_subtype_val
      let eB := polyhedronSubtypeHomeomorph K hBL
      let eBMap : C((Subtype.val ⁻¹' polyhedron K B : Set (polyhedron K L)), polyhedron K B) :=
        ⟨eB.symm, eB.symm.continuous⟩
      have heBMap : eBMap '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K A)) ⊆
          (Subtype.val ⁻¹' polyhedron K (B ∩ A)) := by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
      have heB_bij : ∀ j, Function.Bijective (relASCohomologyMap eBMap heBMap j) := fun j ↦
        relASCohomologyMap_bijective_of_homeomorph eB.symm (by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
          · intro hy; exact ⟨⟨⟨y.1, polyhedron_mono K hBL y.2⟩, y.2⟩, hy.2, rfl⟩) j
      have hB_vert : ∀ j, Function.Bijective
          ((relASCohomologyMap eBMap heBMap j).comp
            (simpToAS K hB (isSubcomplex_inter hB hA) j)) :=
        fun j ↦ (heB_bij j).comp (hIH_BA j)
      have hres_comm : ∀ j α,
          (relASCohomologyMap eBMap heBMap j)
            (simpToAS K hB (isSubcomplex_inter hB hA) j
              (relSimpCohomologyRestrict hL hB hA hBL j α)) =
          relASCohomologyRestrict (A := Subtype.val ⁻¹' polyhedron K A)
            (B := Subtype.val ⁻¹' polyhedron K B) j (simpToAS K hL hA j α) := fun j α ↦ by
        rw [simpToAS_restrict K hL hB hA hBL j α]
        have hcomp : ((⟨fun x : polyhedron K B ↦ ⟨x.1, polyhedron_mono K hBL x.2⟩,
            continuous_subtype_val.subtype_mk _⟩ : C(polyhedron K B, polyhedron K L)).comp eBMap) ''
            (Subtype.val ⁻¹' (Subtype.val ⁻¹' polyhedron K A)) ⊆
            (Subtype.val ⁻¹' polyhedron K A) := by
          rintro _ ⟨x, hx, rfl⟩; exact hx
        rw [← PaperLib.relASCohomologyMap_comp _ eBMap _ heBMap hcomp]
        obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective
          (relASCoboundarySubgroup (polyhedron K L) (Subtype.val ⁻¹' polyhedron K A) j)
          (simpToAS K hL hA j α)
        rw [← hc, relASCohomologyRestrict_mk, relASCohomologyMap_mk]
        rfl
      cases k with
      | zero =>
        -- Degree 0: 5-term sequence `0 → H^0(L,B) → H^0(L,A) → H^0(B,A) → H^1(L,B)`
        refine five_lemma_bijective
          (A₁ := PUnit.{u + 1}) (B₁ := PUnit.{u + 1})
          (a₁ := 0) (b₁ := 0) (f₁ := 0)
          (a₂ := relSimpCohomologyIncl hL hA hB hAB 0)
          (a₃ := relSimpCohomologyRestrict hL hB hA hBL 0)
          (a₄ := relSimpTripleConnectingHom hL hB hA hAB hBL 0)
          (b₂ := relASCohomologyIncl (Set.preimage_mono (polyhedron_mono K hAB)) 0)
          (b₃ := relASCohomologyRestrict (A := Subtype.val ⁻¹' polyhedron K A)
            (B := Subtype.val ⁻¹' polyhedron K B) 0)
          (b₄ := relASTripleConnectingHom hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) 0)
          (f₂ := simpToAS K hL hB 0)
          (f₃ := simpToAS K hL hA 0)
          (f₄ := (relASCohomologyMap eBMap heBMap 0).comp
            (simpToAS K hB (isSubcomplex_inter hB hA) 0))
          (f₅ := simpToAS K hL hB 1)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro x
          constructor
          · intro h0
            refine ⟨PUnit.unit, ?_⟩
            obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hB 0) x
            change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hA 0) _ = 0 at h0
            rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
            replace h0 := AddSubgroup.mem_bot.mp h0
            have hc0 : c = 0 := Subtype.ext (by ext s; exact congrArg (fun u ↦ u.1.1 s) h0)
            rw [hc0, map_zero]; rfl
          · rintro ⟨_, rfl⟩; exact map_zero _
        · exact relSimpTriple_exact_at_LA hL hB hA hAB hBL 0
        · exact relSimpTriple_exact_at_BA hL hB hA hAB hBL 0
        · intro x
          constructor
          · intro h0
            refine ⟨PUnit.unit, ?_⟩
            obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
              (relASCoboundarySubgroup (polyhedron K L) (Subtype.val ⁻¹' polyhedron K B) 0) x
            rw [relASCohomologyIncl_mk, QuotientAddGroup.mk'_apply,
              QuotientAddGroup.eq_zero_iff] at h0
            replace h0 := AddSubgroup.mem_bot.mp h0
            have hc0 : c.1.1 = 0 := by
              have h := congrArg (fun u ↦ u.1.1) h0
              simpa [asCochainMap_id] using h
            have hc_zero : c = 0 := Subtype.ext (Subtype.ext hc0)
            rw [hc_zero, map_zero]; rfl
          · rintro ⟨_, rfl⟩; exact map_zero _
        · exact relASTriple_exact_at_YA hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) 0
        · exact relASTriple_exact_at_BA hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) 0
        · intro _; exact map_zero _
        · intro x; exact simpToAS_incl K hL hA hB hAB 0 x
        · intro x; exact hres_comm 0 x
        · intro x; exact simpToAS_connectingHom K hL hB hA hAB hBL hBK hBfin 0 x
        · intro y; exact ⟨PUnit.unit, Subsingleton.elim _ _⟩
        · exact hbij_LB 0
        · exact hB_vert 0
        · exact (hbij_LB 1).1
      | succ m =>
        -- Degree `m + 1`: 5-term exact sequence
        -- `H^m(B, A) → H^{m+1}(L, B) → H^{m+1}(L, A) → H^{m+1}(B, A) → H^{m+2}(L, B)`
        exact five_lemma_bijective
          (a₁ := relSimpTripleConnectingHom hL hB hA hAB hBL m)
          (a₂ := relSimpCohomologyIncl hL hA hB hAB (m + 1))
          (a₃ := relSimpCohomologyRestrict hL hB hA hBL (m + 1))
          (a₄ := relSimpTripleConnectingHom hL hB hA hAB hBL (m + 1))
          (b₁ := relASTripleConnectingHom hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) m)
          (b₂ := relASCohomologyIncl (Set.preimage_mono (polyhedron_mono K hAB)) (m + 1))
          (b₃ := relASCohomologyRestrict (A := Subtype.val ⁻¹' polyhedron K A)
            (B := Subtype.val ⁻¹' polyhedron K B) (m + 1))
          (b₄ := relASTripleConnectingHom hBclosed
            (Set.preimage_mono (polyhedron_mono K hAB)) (m + 1))
          (f₁ := (relASCohomologyMap eBMap heBMap m).comp
            (simpToAS K hB (isSubcomplex_inter hB hA) m))
          (f₂ := simpToAS K hL hB (m + 1))
          (f₃ := simpToAS K hL hA (m + 1))
          (f₄ := (relASCohomologyMap eBMap heBMap (m + 1)).comp
            (simpToAS K hB (isSubcomplex_inter hB hA) (m + 1)))
          (f₅ := simpToAS K hL hB (m + 2))
          (relSimpTriple_exact_at_LB hL hB hA hAB hBL m)
          (relSimpTriple_exact_at_LA hL hB hA hAB hBL (m + 1))
          (relSimpTriple_exact_at_BA hL hB hA hAB hBL (m + 1))
          (relASTriple_exact_at_YB hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) m)
          (relASTriple_exact_at_YA hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) (m + 1))
          (relASTriple_exact_at_BA hBclosed (Set.preimage_mono (polyhedron_mono K hAB)) (m + 1))
          (fun x ↦ simpToAS_connectingHom K hL hB hA hAB hBL hBK hBfin m x)
          (fun x ↦ simpToAS_incl K hL hA hB hAB (m + 1) x)
          (fun x ↦ hres_comm (m + 1) x)
          (fun x ↦ simpToAS_connectingHom K hL hB hA hAB hBL hBK hBfin (m + 1) x)
          (hB_vert m).2 (hbij_LB (m + 1)) (hB_vert (m + 1)) (hbij_LB (m + 2)).1

end FiniteSimpASIsomorphism

end PaperLib
