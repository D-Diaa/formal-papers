module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzBoundary
public import PaperLib.Geometry.Hyperbolic.ClosedManifold
public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.Geometric.HyperbolicOuterAut
public import PaperLib.Topology.GeodesicQuasiIsometry
public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicQuotient

import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzStructure
import PaperLib.Geometry.Metric.GeodesicConvexHull
import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Gromov Boundaries, Quasi-Isometries, and Normalizers of Hyperbolic Uniform Lattices

This module establishes the boundary topology, metric Milnor–Švarc quasi-isometry, and normalizer
rigidity theory for uniform lattices in $O^+(m + 1, 1)$ acting on hyperbolic $(m + 1)$-space
$\mathbb{H}^{m+1}$ (`TauCeti.HypSpace m`), all under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Sphere connectivity and cut-pair freeness**: For any real normed space $E$ of dimension
   $\ge 2$, the complement $\{x, y\}^c$ of any pair of points is connected, hence $E$ has no cut
   pair; for any real inner product space $V$, the unit sphere $S(0, 1) \subset V$ is connected
   when $\dim V \ge 2$, cut-pair-free when $\dim V \ge 3$, and has a cut pair when $\dim V = 2$.
2. **Rough geodesicity and Gromov boundary of hyperboloid space**: Theorems witnessing rough
   geodesicity and rough radial star-geodesicity of `HyperboloidSpace E`, together with
   the canonical homeomorphism `Metric.gromovBoundaryHomeomorphSphere` identifying the sequential
   Gromov boundary of `HyperboloidSpace E` at `origin` with `Metric.sphere (0 : E) 1`
   when $E$ is finite-dimensional, plus sharp boundary witnesses in dimensions $2$ and $3$.
3. **Metric Milnor–Švarc theorem for uniform lattices**: Every uniform lattice
   $\Gamma \le O^+(m + 1, 1)$ is finitely generated and quasi-isometric to $\mathbb{H}^{m+1}$ via
   an explicit finite symmetric generating set, hence word-hyperbolic for all $m \ge 0$ and with a
   connected cut-pair-free Gromov boundary for $m \ge 2$.
4. **Centralizers, normalizers, and dimension-$1$ non-maximality**: Bounded-displacement elements
   of $O^+(V)$ are trivial whenever $\dim V \ge 2$; centralizers of uniform lattices in
   $O^+(m + 1, 1)$ are trivial when $m \ge 1$; normalizers of uniform lattices are discrete uniform
   lattices containing the lattice with finite index when $m \ge 1$; and in dimension $1$
   ($m = 0$) no maximal uniform lattice exists in $O^+(1, 1)$.

## Main declarations

* `TopologicalSpace.{isConnected_compl_pair_normedSpace, not_hasCutPair_normedSpace,`
  `connectedSpace_sphere_of_two_le_finrank, not_hasCutPair_sphere,`
  `hasCutPair_sphere_of_finrank_eq_two}`.
* `Metric.{isRoughlyGeodesicWith_one_hyperboloidSpace, isRoughlyGeodesic_hyperboloidSpace,`
  `isRoughlyGeodesicFromWith_zero_hyperboloidSpace, isRoughlyGeodesicFrom_hyperboloidSpace,`
  `gromovBoundaryHomeomorphSphere, gromovBoundaryHomeomorphSphere_symm_apply,`
  `hasCutPair_gromovBoundary_hypSpace_one,`
  `connectedSpace_and_not_hasCutPair_gromovBoundary_hypSpace_two}`.
* `Group.{isWordHyperbolicGroup_of_isUniformLattice,`
  `hasConnectedCutPairFreeBoundary_of_isUniformLattice}`.
* `TauCeti.OrthochronousLorentz.{eq_one_of_bounded_disp, eq_one_of_commute_isUniformLattice}`.
* `Subgroup.{isUniformLattice_normalizer_of_isUniformLattice,`
  `isUniformLattice_finiteIndex_of_le_discrete,`
  `finiteIndex_subgroupOf_normalizer_of_isUniformLattice,`
  `not_exists_maximal_isUniformLattice_hypVec_zero}`.
-/

public section
open PaperLib.Geometry.Hyperbolic PaperLib.TopologicalSpace PaperLib.Group

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise NNReal ENNReal

/-! ### 1. Sphere Connectivity and Cut-Pair Freeness -/

namespace TopologicalSpace

private lemma add_smul_mem_span_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {e₁ e₂ w : E} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ (ℝ ∙ e₁)) :
    ∀ {k₁ k₂ : ℝ}, e₁ + k₁ • e₂ ∈ (ℝ ∙ w) → e₁ + k₂ • e₂ ∈ (ℝ ∙ w) → k₁ = k₂ := by
  intro k₁ k₂ h₁ h₂
  by_contra hne
  have hsub : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hne
  have he₂w : e₂ ∈ (ℝ ∙ w) := by
    have h := Submodule.smul_mem _ (k₁ - k₂)⁻¹ (Submodule.sub_mem _ h₁ h₂)
    rwa [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hsub, one_smul] at h
  have he₁w : e₁ ∈ (ℝ ∙ w) := by
    have h := Submodule.sub_mem _ h₁ (Submodule.smul_mem _ k₁ he₂w)
    rwa [add_sub_cancel_right] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₁w
  have hc0 : c ≠ 0 := fun h0 ↦ he₁ (by rw [← hc, h0, zero_smul])
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp he₂w
  refine he₂ (Submodule.mem_span_singleton.mpr ⟨d * c⁻¹, ?_⟩)
  rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one, hd]

private lemma exists_nat_avoid_spans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) (s : Finset E) :
    ∃ v : E, ∀ w ∈ s, v ∉ (ℝ ∙ w) := by
  classical
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : E)
  have hex : ∃ e₂ : E, e₂ ∉ (ℝ ∙ e₁) := by
    by_contra hall; push Not at hall
    have h1 : Module.finrank ℝ (ℝ ∙ e₁) = 1 := finrank_span_singleton he₁
    rw [Submodule.eq_top_iff'.mpr hall, finrank_top] at h1; omega
  obtain ⟨e₂, he₂⟩ := hex
  let B (w : E) : Finset ℕ := (Finset.range (s.card + 1)).filter fun k : ℕ ↦
    e₁ + (k : ℝ) • e₂ ∈ (ℝ ∙ w)
  have hle : (s.biUnion B).card ≤ s.card := by
    calc (s.biUnion B).card ≤ ∑ w ∈ s, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ s, 1 := Finset.sum_le_sum fun w _ ↦ Finset.card_le_one.mpr fun k₁ h₁ k₂ h₂ ↦
          Nat.cast_injective (add_smul_mem_span_subsingleton he₁ he₂
            (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
      _ = s.card := by simp
  have hlt : (s.biUnion B).card < (Finset.range (s.card + 1)).card := by
    rw [Finset.card_range]; exact hle.trans_lt (Nat.lt_succ_self s.card)
  obtain ⟨k, hkr, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter, B] at hkr hk
  exact ⟨e₁ + (k : ℝ) • e₂, fun w hw hm ↦ hk ⟨w, hw, hkr, hm⟩⟩

/-- For any real normed space `E` with `2 ≤ Module.finrank ℝ E` and any `x y : E`, the complement
`({x, y}ᶜ : Set E)` is connected (taking `y = x` gives connectedness of `{x}ᶜ`). -/
theorem isConnected_compl_pair_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) (x y : E) : IsConnected ({x, y}ᶜ : Set E) := by
  classical
  have hnonempty : ({x, y}ᶜ : Set E).Nonempty := by
    obtain ⟨v, hv⟩ := exists_nat_avoid_spans hdim {x, y}
    refine ⟨v, fun hm ↦ ?_⟩
    rcases hm with rfl | rfl <;> exact hv _ (by simp) (Submodule.mem_span_singleton_self _)
  refine ⟨hnonempty, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hUo hVo hsub hdisj
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨b, hb_sub, hb_nU⟩ := Set.not_subset.mp hnot.1
  obtain ⟨a, ha_sub, ha_nV⟩ := Set.not_subset.mp hnot.2
  have ha := ha_sub; have hb := hb_sub
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
  obtain ⟨v, hv⟩ := exists_nat_avoid_spans hdim {x - a, y - a, x - b, y - b, a - b}
  let seg (p q : E) (t : ℝ) : E := (1 - t) • p + t • q
  have hseg_avoid : ∀ {z w : E}, z ≠ w → v ∉ (ℝ ∙ (w - z)) → ∀ {r t : ℝ},
      seg z (z + r • v) t ≠ w := fun {z w} hzw hzv {r t} heq ↦ by
    have hzm : (t * r) • v = w - z := by
      have h1 : seg z (z + r • v) t - z = (t * r) • v := by
        simp only [seg, smul_add, sub_smul, one_smul, mul_smul]; abel
      rw [← h1, heq]
    have htr : t * r ≠ 0 := fun h0 ↦ hzw (sub_eq_zero.mp (by rw [← hzm, h0, zero_smul])).symm
    exact hzv (Submodule.mem_span_singleton.mpr ⟨(t * r)⁻¹, by
      rw [← hzm, smul_smul, inv_mul_cancel₀ htr, one_smul]⟩)
  have hmid_uniq : ∀ (w : E) {r₁ r₂ : ℕ},
      (∃ t₁ : ℝ, seg (a + (r₁ : ℝ) • v) (b + (r₁ : ℝ) • v) t₁ = w) →
      (∃ t₂ : ℝ, seg (a + (r₂ : ℝ) • v) (b + (r₂ : ℝ) • v) t₂ = w) →
      r₁ = r₂ := fun w {r₁ r₂} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ ↦ by
    by_contra hne
    have hr_ne : (r₁ : ℝ) - (r₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hlin (r t : ℝ) : seg (a + r • v) (b + r • v) t = seg a b t + r • v := by
      simp only [seg, smul_add, sub_smul, one_smul]; abel
    have h12 : seg a b t₁ + (r₁ : ℝ) • v = seg a b t₂ + (r₂ : ℝ) • v :=
      (hlin _ t₁).symm.trans (h₁.trans h₂.symm) |>.trans (hlin _ t₂)
    have hdiff : ((r₁ : ℝ) - (r₂ : ℝ)) • v = (t₁ - t₂) • (a - b) := by
      calc ((r₁ : ℝ) - (r₂ : ℝ)) • v
          = (seg a b t₁ + (r₁ : ℝ) • v) - (seg a b t₁ + (r₂ : ℝ) • v) := by
            rw [sub_smul]; abel
        _ = (seg a b t₂ + (r₂ : ℝ) • v) - (seg a b t₁ + (r₂ : ℝ) • v) := by rw [h12]
        _ = seg a b t₂ - seg a b t₁ := by abel
        _ = (t₁ - t₂) • (a - b) := by simp only [seg, sub_smul, smul_sub, one_smul]; abel
    exact hv (a - b) (by simp) (Submodule.mem_span_singleton.mpr
      ⟨(t₁ - t₂) * ((r₁ : ℝ) - (r₂ : ℝ))⁻¹, by
        rw [mul_smul, smul_comm, ← hdiff, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]⟩)
  let bad (w : E) : Finset ℕ := (Finset.Icc 1 3).filter fun r : ℕ ↦
    ∃ t : ℝ, seg (a + (r : ℝ) • v) (b + (r : ℝ) • v) t = w
  have hle3 : (bad x ∪ bad y).card < (Finset.Icc 1 3).card := by
    have hcard (w : E) : (bad w).card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
      hmid_uniq w (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
    have hc : (Finset.Icc 1 3).card = 3 := by decide
    exact (Finset.card_union_le _ _).trans_lt (by have := hcard x; have := hcard y; omega)
  obtain ⟨r0, hr0_icc, hr0⟩ := Finset.exists_mem_notMem_of_card_lt_card hle3
  let R : ℝ := r0
  let C₁ : Set E := seg a (a + R • v) '' Set.Icc (0 : ℝ) 1
  let C₂ : Set E := seg (a + R • v) (b + R • v) '' Set.Icc (0 : ℝ) 1
  let C₃ : Set E := seg b (b + R • v) '' Set.Icc (0 : ℝ) 1
  have hseg_sub : ∀ {z : E}, z ≠ x → z ≠ y → v ∉ (ℝ ∙ (x - z)) → v ∉ (ℝ ∙ (y - z)) →
      seg z (z + R • v) '' Set.Icc (0 : ℝ) 1 ⊆ {x, y}ᶜ := by
    rintro z hzx hzy hvx hvy _ ⟨t, _, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hseg_avoid hzx hvx, hseg_avoid hzy hvy⟩
  have hC₁ : C₁ ⊆ {x, y}ᶜ := hseg_sub ha.1 ha.2 (hv _ (by simp)) (hv _ (by simp))
  have hC₃ : C₃ ⊆ {x, y}ᶜ := hseg_sub hb.1 hb.2 (hv _ (by simp)) (hv _ (by simp))
  have hC₂ : C₂ ⊆ {x, y}ᶜ := by
    rintro _ ⟨t, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_filter, bad, not_or] at hr0
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun hx ↦ hr0.1 ⟨hr0_icc, t, hx⟩, fun hy ↦ hr0.2 ⟨hr0_icc, t, hy⟩⟩
  have hseg (p q : E) : IsPreconnected (seg p q '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc (zero_le_one' ℝ)).isPreconnected.image _
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
  have hC₁₂ : IsPreconnected (C₁ ∪ C₂) :=
    IsPreconnected.union (a + R • v) (s := C₁) (t := C₂)
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg]⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩
      (hseg _ _) (hseg _ _)
  have hC_conn : IsPreconnected ((C₁ ∪ C₂) ∪ C₃) :=
    IsPreconnected.union (b + R • v) (s := C₁ ∪ C₂) (t := C₃)
      (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg]⟩)
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg]⟩ hC₁₂ (hseg _ _)
  have hC_sub : (C₁ ∪ C₂) ∪ C₃ ⊆ {x, y}ᶜ := Set.union_subset (Set.union_subset hC₁ hC₂) hC₃
  have hdisj_C : ((C₁ ∪ C₂) ∪ C₃) ∩ (U ∩ V) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzC, hzUV⟩ ↦ hdisj.subset ⟨hC_sub hzC, hzUV⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hC_conn U V hUo hVo (hC_sub.trans hsub) hdisj_C
      with hU | hV
  · exact hb_nU (hU (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩))
  · exact ha_nV (hV (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩)))

/-- Every real normed space of dimension at least `2` has no cut pair. -/
theorem not_hasCutPair_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) : ¬ HasCutPair E := by
  rw [hasCutPair_iff]; rintro ⟨x, y, _, hnot⟩
  exact hnot (isConnected_compl_pair_normedSpace hdim x y)

/-- For any real inner product space `V` with `2 ≤ Module.finrank ℝ V`, the unit sphere
`Metric.sphere (0 : V) 1` is connected. -/
theorem connectedSpace_sphere_of_two_le_finrank {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : 2 ≤ Module.finrank ℝ V) :
    ConnectedSpace (Metric.sphere (0 : V) 1) := by
  have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hrank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast (by omega : 1 < Module.finrank ℝ V)
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere hrank (0 : V) zero_le_one)

/-- For any real inner product space `V` with `3 ≤ Module.finrank ℝ V`, the unit sphere
`Metric.sphere (0 : V) 1` has no cut pair. -/
theorem not_hasCutPair_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 3 ≤ Module.finrank ℝ V) : ¬ HasCutPair (Metric.sphere (0 : V) 1) := by
  rw [hasCutPair_iff]
  rintro ⟨x, y, hxy, hnot⟩
  have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let n : ℕ := Module.finrank ℝ V - 1
  have _ : Fact (Module.finrank ℝ V = n + 1) := ⟨by omega⟩
  let e := stereographic' n x
  have h_euc : IsConnected ({e y}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    have hdim_euc : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]; omega
    simpa only [Set.pair_eq_singleton] using
      isConnected_compl_pair_normedSpace hdim_euc (e y) (e y)
  have himg : e.symm '' ({e y}ᶜ : Set (EuclideanSpace ℝ (Fin n))) =
      ({x, y}ᶜ : Set (Metric.sphere (0 : V) 1)) := by
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff, not_or]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw_t : w ∈ e.target := by rw [stereographic'_target]; trivial
      have hz_s := e.map_target hw_t; rw [stereographic'_source] at hz_s
      exact ⟨hz_s, fun hzy ↦ hw (by rw [← hzy, e.right_inv hw_t])⟩
    · rintro ⟨hzx, hzy⟩
      have hz_s : z ∈ e.source := by rw [stereographic'_source]; exact hzx
      have hy_s : y ∈ e.source := by rw [stereographic'_source]; exact hxy.symm
      exact ⟨e z, fun heq ↦ hzy (by rw [← e.left_inv hz_s, heq, e.left_inv hy_s]), e.left_inv hz_s⟩
  exact hnot (himg ▸ h_euc.image e.symm
    (e.continuousOn_invFun.mono (by rw [stereographic'_target]; exact Set.subset_univ _)))

/-- Sharpness witness: when `Module.finrank ℝ V = 2`, the unit circle `Metric.sphere (0 : V) 1`
has a cut pair. -/
theorem hasCutPair_sphere_of_finrank_eq_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2) :
    HasCutPair (Metric.sphere (0 : V) 1) := by
  have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let x : Metric.sphere (0 : V) 1 := ⟨b 0, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  let y : Metric.sphere (0 : V) 1 := -x
  have hxy : x ≠ y := fun h ↦ by
    have h2 : (2 : ℝ) • (x : V) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (congrArg Subtype.val h)
    have hnorm : ‖(x : V)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [hasCutPair_iff]
  refine ⟨x, y, hxy, fun hconn ↦ ?_⟩
  let f : Metric.sphere (0 : V) 1 → ℝ := fun z ↦ ⟪b 1, (z : V)⟫_ℝ
  have hf : Continuous f := continuous_const.inner continuous_subtype_val
  let U : Set (Metric.sphere (0 : V) 1) := f ⁻¹' Set.Ioi 0
  let W : Set (Metric.sphere (0 : V) 1) := f ⁻¹' Set.Iio 0
  have hsub : ({x, y}ᶜ : Set (Metric.sphere (0 : V) 1)) ⊆ U ∪ W := fun z hz ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    have hne0 : f z ≠ 0 := fun hfz ↦ by
      have hsq : ∑ i : Fin 2, ⟪b i, (z : V)⟫_ℝ ^ 2 = ‖(z : V)‖ ^ 2 :=
        b.sum_sq_inner_right (z : V)
      rw [Fin.sum_univ_two, show ⟪b 1, (z : V)⟫_ℝ = 0 from hfz,
        mem_sphere_zero_iff_norm.mp z.2] at hsq
      rcases sq_eq_one_iff.mp (by linarith : ⟪b 0, (z : V)⟫_ℝ ^ 2 = 1) with hc | hc
      · refine hz.1 (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))))
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp z.2, b.orthonormal.1 0,
          real_inner_comm, hc]; ring
      · refine hz.2 (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))))
        have hy_val : (y : V) = -(b 0) := rfl
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp z.2, hy_val, norm_neg,
          b.orthonormal.1 0, inner_neg_right, real_inner_comm, hc]; ring
    exact lt_or_gt_of_ne hne0 |>.elim Or.inr Or.inl
  let p₁ : Metric.sphere (0 : V) 1 := ⟨b 1, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 1)⟩
  let p₂ : Metric.sphere (0 : V) 1 := -p₁
  have hp_mem : ∀ p : Metric.sphere (0 : V) 1, ⟪b 0, (p : V)⟫_ℝ = 0 →
      p ∈ ({x, y}ᶜ : Set (Metric.sphere (0 : V) 1)) := fun p hp ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> rintro rfl <;> simp [x, y, b.orthonormal.1 0] at hp
  have hp₁ : p₁ ∈ ({x, y}ᶜ : Set (Metric.sphere (0 : V) 1)) :=
    hp_mem p₁ (b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1))
  have hp₂ : p₂ ∈ ({x, y}ᶜ : Set (Metric.sphere (0 : V) 1)) :=
    hp_mem p₂ (by simp [p₂, p₁, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)])
  have hp₁U : p₁ ∈ U := by
    change 0 < ⟪b 1, b 1⟫_ℝ; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1]; norm_num
  have hp₂W : p₂ ∈ W := by
    change ⟪b 1, -b 1⟫_ℝ < 0; rw [inner_neg_right, real_inner_self_eq_norm_sq, b.orthonormal.1 1]
    norm_num
  obtain ⟨w, _, hwU, hwW⟩ := hconn.isPreconnected U W (isOpen_Ioi.preimage hf)
    (isOpen_Iio.preimage hf) hsub ⟨p₁, hp₁, hp₁U⟩ ⟨p₂, hp₂, hp₂W⟩
  exact absurd hwU (not_lt_of_ge (le_of_lt hwW))

end TopologicalSpace

/-! ### 2. Rough Geodesicity and Gromov Boundary of `HyperboloidSpace E` -/

namespace Metric

/-- `HyperboloidSpace E` is `1`-roughly geodesic. -/
theorem isRoughlyGeodesicWith_one_hyperboloidSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsRoughlyGeodesicWith 1 (HyperboloidSpace E) :=
  TauCeti.IsGeodesicSpace.isRoughlyGeodesicWith_one

/-- `HyperboloidSpace E` is roughly geodesic. -/
theorem isRoughlyGeodesic_hyperboloidSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsRoughlyGeodesic (HyperboloidSpace E) :=
  TauCeti.IsGeodesicSpace.toIsRoughlyGeodesic

/-- `HyperboloidSpace E` is `0`-roughly star-geodesic from any basepoint `o`. -/
theorem isRoughlyGeodesicFromWith_zero_hyperboloidSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (o : HyperboloidSpace E) :
    IsRoughlyGeodesicFromWith o 0 :=
  IsRoughlyGeodesicFromWith.of_between le_rfl fun x r hr hrx ↦ by
    by_cases hox : o = x
    · subst hox; rw [dist_self] at hrx
      have hr0 : r = 0 := le_antisymm hrx hr
      subst hr0; exact ⟨o, by simp, by simp, by simp⟩
    · obtain ⟨γ, hdist, h0, hdx⟩ :=
        (hasGeodesicRayExtension_iff.mp (hasGeodesicRayExtension_hyperboloidSpace E)) hox
      have hd1 : dist o (γ r) = r := by
        rw [← h0, hdist 0 r le_rfl hr, zero_sub, abs_neg, abs_of_nonneg hr]
      have hd2 : dist (γ r) x = dist o x - r := by
        nth_rw 1 [← hdx]
        rw [hdist r (dist o x) hr dist_nonneg, abs_of_nonpos (sub_nonpos.mpr hrx)]; ring
      exact ⟨γ r, by linarith, by linarith, by linarith⟩

/-- `HyperboloidSpace E` is roughly star-geodesic from any basepoint `o`. -/
theorem isRoughlyGeodesicFrom_hyperboloidSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (o : HyperboloidSpace E) :
    IsRoughlyGeodesicFrom o :=
  ⟨0, isRoughlyGeodesicFromWith_zero_hyperboloidSpace E o⟩

section HyperboloidBoundary

private lemma two_mul_cosh_dist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : HyperboloidSpace E) {θp θq : Metric.sphere (0 : E) 1}
    (hp : (p.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin p) • (θp : E))
    (hq : (q.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin q) • (θq : E)) :
    2 * Real.cosh (dist p q) =
      2 * Real.cosh (dist HyperboloidSpace.origin p -
        dist HyperboloidSpace.origin q) +
      Real.sinh (dist HyperboloidSpace.origin p) *
        Real.sinh (dist HyperboloidSpace.origin q) * ‖(θp : E) - (θq : E)‖ ^ 2 := by
  have h1 := (HyperboloidSpace.cosh_dist_origin_left p).symm
  have h2 := (HyperboloidSpace.cosh_dist_origin_left q).symm
  have hnorm : ‖(θp : E) - (θq : E)‖ ^ 2 = 2 - 2 * ⟪(θp : E), (θq : E)⟫_ℝ := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp θp.2, mem_sphere_zero_iff_norm.mp θq.2]
    ring
  rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply, h1, h2, hp, hq,
    inner_smul_left, inner_smul_right, Real.cosh_sub, hnorm]
  simp only [conj_trivial]; ring

private lemma cosh_le_exp_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma norm_sq_sphere_le_of_dist_ge_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q : HyperboloidSpace E}
    {θp θq : Metric.sphere (0 : E) 1}
    (hp : (p.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin p) • (θp : E))
    (hq : (q.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin q) • (θq : E))
    (hrp : 1 ≤ dist HyperboloidSpace.origin p)
    (hrq : 1 ≤ dist HyperboloidSpace.origin q) :
    ‖(θp : E) - (θq : E)‖ ^ 2 ≤
      32 * Real.exp (-2 * gromovProduct HyperboloidSpace.origin p q) := by
  set rp := dist HyperboloidSpace.origin p
  set rq := dist HyperboloidSpace.origin q
  have hid := two_mul_cosh_dist_eq p q hp hq
  have h_cosh_pos : 0 ≤ 2 * Real.cosh (rp - rq) := by positivity
  have h_lhs : 2 * Real.cosh (dist p q) ≤ 2 * Real.exp (dist p q) := by
    linarith [cosh_le_exp_nonneg (dist_nonneg (x := p) (y := q))]
  have h_sinh : ∀ {x : ℝ}, 1 ≤ x → Real.exp x / 4 ≤ Real.sinh x := fun {x} hx ↦ by
    rw [Real.sinh_eq]
    have hexp : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hneg : Real.exp (-x) ≤ 1 := by
      rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h_prod : Real.exp (rp + rq) / 16 ≤ Real.sinh rp * Real.sinh rq := by
    rw [Real.exp_add]; nlinarith [h_sinh hrp, h_sinh hrq, Real.exp_pos rp, Real.exp_pos rq]
  have h_mul := mul_le_mul_of_nonneg_right h_prod (sq_nonneg ‖(θp : E) - (θq : E)‖)
  have h_ineq : Real.exp (rp + rq) * ‖(θp : E) - (θq : E)‖ ^ 2 ≤ 32 * Real.exp (dist p q) := by
    linarith
  have hexp_pos : 0 < Real.exp (rp + rq) := Real.exp_pos _
  have hgp : dist p q - (rp + rq) =
      -2 * gromovProduct HyperboloidSpace.origin p q := by rw [gromovProduct_eq]; ring
  calc ‖(θp : E) - (θq : E)‖ ^ 2
      = (Real.exp (rp + rq))⁻¹ * (Real.exp (rp + rq) * ‖(θp : E) - (θq : E)‖ ^ 2) := by
        field_simp [hexp_pos.ne']
    _ ≤ (Real.exp (rp + rq))⁻¹ * (32 * Real.exp (dist p q)) :=
        mul_le_mul_of_nonneg_left h_ineq (by positivity)
    _ = 32 * Real.exp (-2 * gromovProduct HyperboloidSpace.origin p q) := by
        rw [← Real.exp_neg, ← hgp, sub_eq_add_neg, Real.exp_add]; ring

private lemma exp_neg_two_gromovProduct_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q : HyperboloidSpace E}
    {θp θq : Metric.sphere (0 : E) 1}
    (hp : (p.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin p) • (θp : E))
    (hq : (q.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin q) • (θq : E)) :
    Real.exp (-2 * gromovProduct HyperboloidSpace.origin p q) ≤
      2 * Real.exp (-2 * min (dist HyperboloidSpace.origin p)
        (dist HyperboloidSpace.origin q)) +
      (1 / 4) * ‖(θp : E) - (θq : E)‖ ^ 2 := by
  set rp := dist HyperboloidSpace.origin p
  set rq := dist HyperboloidSpace.origin q
  have hid := two_mul_cosh_dist_eq p q hp hq
  have h_lhs : Real.exp (dist p q) ≤ 2 * Real.cosh (dist p q) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-dist p q)]
  have h_sp : Real.sinh rp ≤ Real.exp rp / 2 := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-rp)]
  have h_sq : Real.sinh rq ≤ Real.exp rq / 2 := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-rq)]
  have h_prod : Real.sinh rp * Real.sinh rq ≤ Real.exp (rp + rq) / 4 := by
    have : 0 ≤ Real.sinh rp := Real.sinh_nonneg_iff.mpr dist_nonneg
    have : 0 ≤ Real.sinh rq := Real.sinh_nonneg_iff.mpr dist_nonneg
    rw [Real.exp_add]; nlinarith
  have h_mul := mul_le_mul_of_nonneg_right h_prod (sq_nonneg ‖(θp : E) - (θq : E)‖)
  have h_cosh_sub : 2 * Real.cosh (rp - rq) ≤ 2 * Real.exp (rp + rq - 2 * min rp rq) := by
    have h1 := cosh_le_exp_nonneg (abs_nonneg (rp - rq))
    have h2 : |rp - rq| = rp + rq - 2 * min rp rq := by
      rcases le_total rp rq with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
    rw [← Real.cosh_abs (rp - rq), h2]; rw [h2] at h1; linarith
  have h_tot : Real.exp (dist p q) ≤ 2 * Real.exp (rp + rq - 2 * min rp rq) +
      Real.exp (rp + rq) * ((1 / 4) * ‖(θp : E) - (θq : E)‖ ^ 2) := by linarith
  have hgp : dist p q - (rp + rq) =
      -2 * gromovProduct HyperboloidSpace.origin p q := by rw [gromovProduct_eq]; ring
  calc Real.exp (-2 * gromovProduct HyperboloidSpace.origin p q)
      = Real.exp (dist p q) * Real.exp (-(rp + rq)) := by
        rw [← hgp, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ (2 * Real.exp (rp + rq - 2 * min rp rq) +
          Real.exp (rp + rq) * ((1 / 4) * ‖(θp : E) - (θq : E)‖ ^ 2)) *
            Real.exp (-(rp + rq)) := mul_le_mul_of_nonneg_right h_tot (Real.exp_pos _).le
    _ = 2 * (Real.exp (rp + rq - 2 * min rp rq) * Real.exp (-(rp + rq))) +
          (Real.exp (rp + rq) * Real.exp (-(rp + rq))) *
            ((1 / 4) * ‖(θp : E) - (θq : E)‖ ^ 2) := by ring
    _ = 2 * Real.exp (-2 * min rp rq) + (1 / 4) * ‖(θp : E) - (θq : E)‖ ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        congr 3; ring

private lemma le_gromovProduct_of_sphere_close {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q : HyperboloidSpace E}
    {θp θq : Metric.sphere (0 : E) 1}
    (hp : (p.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin p) • (θp : E))
    (hq : (q.toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin q) • (θq : E))
    {M : ℝ} (hrp : -Real.log (Real.exp (-2 * M) / 4) / 2 ≤ dist HyperboloidSpace.origin p)
    (hrq : -Real.log (Real.exp (-2 * M) / 4) / 2 ≤ dist HyperboloidSpace.origin q)
    (hθ : ‖(θp : E) - (θq : E)‖ < Real.sqrt (Real.exp (-2 * M))) :
    M ≤ gromovProduct HyperboloidSpace.origin p q := by
  have hE_pos : 0 < Real.exp (-2 * M) := Real.exp_pos _
  have hexp := exp_neg_two_gromovProduct_le hp hq
  have hmin := le_min hrp hrq
  have hterm1 : 2 * Real.exp (-2 * min (dist HyperboloidSpace.origin p)
      (dist HyperboloidSpace.origin q)) ≤ Real.exp (-2 * M) / 2 := by
    calc 2 * Real.exp (-2 * min (dist HyperboloidSpace.origin p)
            (dist HyperboloidSpace.origin q))
        ≤ 2 * Real.exp (Real.log (Real.exp (-2 * M) / 4)) := by gcongr; linarith
      _ = Real.exp (-2 * M) / 2 := by rw [Real.exp_log (by positivity)]; ring
  have hsq : ‖(θp : E) - (θq : E)‖ ^ 2 ≤ Real.exp (-2 * M) := by
    nlinarith [Real.mul_self_sqrt hE_pos.le, Real.sqrt_nonneg (Real.exp (-2 * M)),
      norm_nonneg ((θp : E) - (θq : E))]
  linarith [Real.exp_le_exp.mp (by linarith :
    Real.exp (-2 * gromovProduct HyperboloidSpace.origin p q) ≤ Real.exp (-2 * M))]

private lemma exists_sphere_eq_sinh_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : HyperboloidSpace E) (hp : p ≠ HyperboloidSpace.origin) :
    ∃ θ : Metric.sphere (0 : E) 1,
      (p.toHyperboloid : ℝ × E).2 =
        Real.sinh (dist HyperboloidSpace.origin p) • (θ : E) := by
  have hr_pos : 0 < dist HyperboloidSpace.origin p := dist_pos.mpr hp.symm
  have hsh_pos : 0 < Real.sinh (dist HyperboloidSpace.origin p) :=
    Real.sinh_pos_iff.mpr hr_pos
  have hsq : ‖(p.toHyperboloid : ℝ × E).2‖ ^ 2 =
      Real.sinh (dist HyperboloidSpace.origin p) ^ 2 := by
    have h1 := p.time_sq
    rw [← HyperboloidSpace.cosh_dist_origin_left p] at h1
    linarith [Real.cosh_sq_sub_sinh_sq (dist HyperboloidSpace.origin p)]
  have hnorm : ‖(p.toHyperboloid : ℝ × E).2‖ =
      Real.sinh (dist HyperboloidSpace.origin p) := by
    nlinarith [norm_nonneg (p.toHyperboloid : ℝ × E).2]
  have hx_ne : (p.toHyperboloid : ℝ × E).2 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm; exact hsh_pos.ne' hnorm.symm
  refine ⟨⟨‖(p.toHyperboloid : ℝ × E).2‖⁻¹ • (p.toHyperboloid : ℝ × E).2,
    mem_sphere_zero_iff_norm.mpr (TauCeti.unit_smul_norm hx_ne)⟩, ?_⟩
  change (p.toHyperboloid : ℝ × E).2 = Real.sinh _ • (‖(p.toHyperboloid : ℝ × E).2‖⁻¹ •
    (p.toHyperboloid : ℝ × E).2)
  rw [← hnorm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_smul]

private noncomputable def hyperboloidRay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : Metric.sphere (0 : E) 1) (n : ℕ) : HyperboloidSpace E :=
  HyperboloidSpace.geodesicLine HyperboloidSpace.origin
    ⟨((0 : ℝ), (θ : E)), by simp [TauCeti.Hyperboloid.mem_tangent,
      HyperboloidSpace.val_origin]⟩
    (by simp [TauCeti.lorentzForm_apply, mem_sphere_zero_iff_norm.mp θ.2])
    (n : ℝ)

private lemma dist_origin_hyperboloidRay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : Metric.sphere (0 : E) 1) (n : ℕ) :
    dist HyperboloidSpace.origin (hyperboloidRay θ n) = n := by
  have hz := HyperboloidSpace.geodesicLine_zero
    (HyperboloidSpace.origin : HyperboloidSpace E)
    ⟨((0 : ℝ), (θ : E)), by simp [TauCeti.Hyperboloid.mem_tangent,
      HyperboloidSpace.val_origin]⟩
    (by simp [TauCeti.lorentzForm_apply, mem_sphere_zero_iff_norm.mp θ.2])
  change dist HyperboloidSpace.origin
    (HyperboloidSpace.geodesicLine _ _ _ (n : ℝ)) = n
  nth_rw 1 [← hz]
  rw [HyperboloidSpace.dist_geodesicLine, zero_sub, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg n)]

private lemma snd_hyperboloidRay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : Metric.sphere (0 : E) 1) (n : ℕ) :
    ((hyperboloidRay θ n).toHyperboloid : ℝ × E).2 =
      Real.sinh (dist HyperboloidSpace.origin (hyperboloidRay θ n)) • (θ : E) := by
  rw [dist_origin_hyperboloidRay θ n, hyperboloidRay,
    HyperboloidSpace.val_geodesicLine, HyperboloidSpace.val_origin]; simp

private lemma isGromovSeq_hyperboloidRay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : Metric.sphere (0 : E) 1) :
    IsGromovSeq (HyperboloidSpace.origin : HyperboloidSpace E)
      (hyperboloidRay θ) := fun M ↦ by
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hd : dist (hyperboloidRay θ m) (hyperboloidRay θ n) = |(m : ℝ) - n| :=
    HyperboloidSpace.dist_geodesicLine _ _ _ m n
  have hgp : gromovProduct HyperboloidSpace.origin (hyperboloidRay θ m)
      (hyperboloidRay θ n) = min (m : ℝ) (n : ℝ) := by
    rw [gromovProduct_eq, dist_origin_hyperboloidRay, dist_origin_hyperboloidRay, hd]
    rcases le_total (m : ℝ) n with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  rw [hgp]; exact le_min (hN.trans (Nat.cast_le.mpr hm)) (hN.trans (Nat.cast_le.mpr hn))

private lemma bijective_hyperboloidRayBoundary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Function.Bijective (fun θ : Metric.sphere (0 : E) 1 ↦
      GromovBoundary.mk (hyperboloidRay θ) (isGromovSeq_hyperboloidRay θ)) := by
  classical
  constructor
  · intro θ₁ θ₂ heq
    have heqv := (GromovBoundary.mk_eq_mk_iff _ _).mp heq
    have hnorm0 : ‖(θ₁ : E) - (θ₂ : E)‖ ^ 2 = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (sq_nonneg _)
      obtain ⟨N, hN⟩ := heqv (max 1 (-Real.log (ε / 32) / 2))
      let m := max N 1
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N 1
      have hgp := hN m (le_max_left N 1) m (le_max_left N 1)
      have hle := norm_sq_sphere_le_of_dist_ge_one (snd_hyperboloidRay θ₁ m)
        (snd_hyperboloidRay θ₂ m) (by rw [dist_origin_hyperboloidRay]; exact hm1)
        (by rw [dist_origin_hyperboloidRay]; exact hm1)
      have hexp : Real.exp (-2 * gromovProduct HyperboloidSpace.origin (hyperboloidRay θ₁ m)
          (hyperboloidRay θ₂ m)) ≤ ε / 32 := by
        calc Real.exp (-2 * gromovProduct HyperboloidSpace.origin (hyperboloidRay θ₁ m)
                (hyperboloidRay θ₂ m))
            ≤ Real.exp (Real.log (ε / 32)) :=
              Real.exp_le_exp.mpr (by linarith [(le_max_right _ _).trans hgp])
          _ = ε / 32 := Real.exp_log (by positivity)
      linarith
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)))
  · intro ξ
    obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
    have hdist_lim : Tendsto (fun n ↦ dist HyperboloidSpace.origin (u n)) atTop atTop :=
      hu.tendsto_dist_atTop
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hdist_lim 1
    have hne : ∀ n ≥ N₁, u n ≠ HyperboloidSpace.origin := fun n hn h0 ↦ by
      have := hN₁ n hn; rw [h0, dist_self] at this; norm_num at this
    let θ₀ : Metric.sphere (0 : E) 1 :=
      Classical.choose (exists_sphere_eq_sinh_smul (u N₁) (hne N₁ le_rfl))
    let θseq : ℕ → Metric.sphere (0 : E) 1 := fun n ↦
      if h : n ≥ N₁ then Classical.choose (exists_sphere_eq_sinh_smul (u n) (hne n h)) else θ₀
    have hθ_spec : ∀ n ≥ N₁, ((u n).toHyperboloid : ℝ × E).2 =
        Real.sinh (dist HyperboloidSpace.origin (u n)) • (θseq n : E) := fun n hn ↦ by
      simp only [θseq, hn, ↓reduceDIte]
      exact Classical.choose_spec (exists_sphere_eq_sinh_smul (u n) (hne n hn))
    obtain ⟨θ, hθ_mem, φ, hφ, hlim⟩ :=
      (isCompact_sphere (0 : E) 1).isSeqCompact (fun n ↦ (θseq n).2)
    let θ_s : Metric.sphere (0 : E) 1 := ⟨θ, hθ_mem⟩
    refine ⟨θ_s, (GromovBoundary.mk_eq_mk_iff _ _).2 (GromovSeqEquiv.symm fun M ↦ ?_)⟩
    obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith
      (X := HyperboloidSpace E)
    let M' : ℝ := M + δ + 1
    obtain ⟨N_u, hN_u⟩ := hu M'
    obtain ⟨N_r, hN_r⟩ := exists_nat_ge (-Real.log (Real.exp (-2 * M') / 4) / 2)
    obtain ⟨K₁, hK₁⟩ := (tendsto_atTop_atTop.mp (hdist_lim.comp hφ.tendsto_atTop)) (N_r : ℝ)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hφ.tendsto_atTop (eventually_ge_atTop (max N₁ N_u)))
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp <|
      ((Metric.tendsto_nhds.mp hlim) (Real.sqrt (Real.exp (-2 * M')))
        (Real.sqrt_pos.mpr (Real.exp_pos _)))
    let K := max K₁ (max K₂ K₃)
    have hK_idx : max N₁ N_u ≤ φ K := hK₂ K ((le_max_left _ _).trans (le_max_right _ _))
    refine ⟨max N_u N_r, fun m hm n hn ↦ ?_⟩
    have h1 : M' ≤ gromovProduct HyperboloidSpace.origin (u m) (u (φ K)) :=
      hN_u m ((le_max_left _ _).trans hm) (φ K) ((le_max_right _ _).trans hK_idx)
    have h2 : M' ≤ gromovProduct HyperboloidSpace.origin (u (φ K))
        (hyperboloidRay θ_s n) := by
      refine le_gromovProduct_of_sphere_close
        (hθ_spec (φ K) ((le_max_left _ _).trans hK_idx)) (snd_hyperboloidRay θ_s n)
        (hN_r.trans (hK₁ K (le_max_left _ _))) ?_ ?_
      · rw [dist_origin_hyperboloidRay]
        exact hN_r.trans (by exact_mod_cast (le_max_right N_u N_r).trans hn)
      · have hk := hK₃ K ((le_max_right _ _).trans (le_max_right _ _))
        rwa [Function.comp_apply, dist_eq_norm] at hk
    have htri := hδ.le_gromovProduct HyperboloidSpace.origin (u m) (u (φ K))
      (hyperboloidRay θ_s n)
    change M ≤ gromovProduct HyperboloidSpace.origin (u m) (hyperboloidRay θ_s n)
    linarith [le_min h1 h2]

private lemma continuous_hyperboloidRayBoundary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun θ : Metric.sphere (0 : E) 1 ↦
      GromovBoundary.mk (hyperboloidRay θ) (isGromovSeq_hyperboloidRay θ)) := by
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦ tendsto_gromovBoundary_iff.mpr ?_
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro r
  have hE_pos : 0 < Real.exp (-2 * ((r : ℝ) + 1)) := Real.exp_pos _
  obtain ⟨N, hN⟩ := exists_nat_ge (-Real.log (Real.exp (-2 * ((r : ℝ) + 1)) / 4) / 2)
  filter_upwards [Metric.ball_mem_nhds θ₀ (Real.sqrt_pos.mpr hE_pos)] with θ hθ
  have hθ_norm : ‖(θ : E) - (θ₀ : E)‖ < Real.sqrt (Real.exp (-2 * ((r : ℝ) + 1))) := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hθ
  have hgp_all : ∀ m ≥ N, ∀ n ≥ N, (r : ℝ) + 1 ≤ gromovProduct HyperboloidSpace.origin
      (hyperboloidRay θ m) (hyperboloidRay θ₀ n) := fun m hm n hn ↦
    le_gromovProduct_of_sphere_close (snd_hyperboloidRay θ m) (snd_hyperboloidRay θ₀ n)
      (by rw [dist_origin_hyperboloidRay]; exact hN.trans (by exact_mod_cast hm))
      (by rw [dist_origin_hyperboloidRay]; exact hN.trans (by exact_mod_cast hn)) hθ_norm
  have hlt : (r : ℝ≥0∞) < ENNReal.ofReal ((r : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  refine lt_of_lt_of_le hlt (le_trans ?_ (seqPairLiminf_le_boundaryGromovProduct _ _))
  exact le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦ ENNReal.ofReal_le_ofReal (hgp_all m hm n hn)⟩

/-- For every finite-dimensional real inner product space `E`, the sequential Gromov boundary of
`HyperboloidSpace E` at `HyperboloidSpace.origin` is canonically homeomorphic
to the unit sphere `Metric.sphere (0 : E) 1`. -/
noncomputable def gromovBoundaryHomeomorphSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    GromovBoundary (HyperboloidSpace.origin : HyperboloidSpace E) ≃ₜ
      Metric.sphere (0 : E) 1 :=
  let _ : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let e : Metric.sphere (0 : E) 1 ≃
      GromovBoundary (HyperboloidSpace.origin : HyperboloidSpace E) :=
    Equiv.ofBijective _ bijective_hyperboloidRayBoundary
  { toFun := e.symm
    invFun := fun θ ↦ GromovBoundary.mk (hyperboloidRay θ) (isGromovSeq_hyperboloidRay θ)
    left_inv := e.right_inv
    right_inv := e.left_inv
    continuous_toFun := continuous_hyperboloidRayBoundary.continuous_symm_of_equiv_compact_to_t2
    continuous_invFun := continuous_hyperboloidRayBoundary }

@[simp]
theorem gromovBoundaryHomeomorphSphere_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (θ : Metric.sphere (0 : E) 1) :
    (gromovBoundaryHomeomorphSphere (E := E)).symm θ =
      GromovBoundary.mk
        (fun n : ℕ ↦ HyperboloidSpace.geodesicLine
          (HyperboloidSpace.origin : HyperboloidSpace E)
          ⟨((0 : ℝ), (θ : E)), by simp [TauCeti.Hyperboloid.mem_tangent,
            HyperboloidSpace.val_origin]⟩
          (by simp [TauCeti.lorentzForm_apply, mem_sphere_zero_iff_norm.mp θ.2])
          (n : ℝ))
        (by
          let o : HyperboloidSpace E := HyperboloidSpace.origin
          let v : TauCeti.Hyperboloid.tangent o.toHyperboloid :=
            ⟨((0 : ℝ), (θ : E)), by simp [TauCeti.Hyperboloid.mem_tangent,
              HyperboloidSpace.val_origin, o]⟩
          have hv : TauCeti.lorentzForm (v : ℝ × E) v = 1 := by
            simp [v, TauCeti.lorentzForm_apply, mem_sphere_zero_iff_norm.mp θ.2]
          have hd (k : ℕ) : dist o (o.geodesicLine v hv (k : ℝ)) = k := by
            nth_rw 1 [← HyperboloidSpace.geodesicLine_zero o v hv]
            rw [HyperboloidSpace.dist_geodesicLine, zero_sub, abs_neg,
              abs_of_nonneg (Nat.cast_nonneg k)]
          intro M; obtain ⟨N, hN⟩ := exists_nat_ge M
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          rw [gromovProduct_eq, hd m, hd n, HyperboloidSpace.dist_geodesicLine]
          have hm' : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
          have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
          rcases le_total (m : ℝ) n with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) := by rfl

/-- Sharpness witness: the Gromov boundary of $\mathbb{H}^2$ (`TauCeti.HypSpace 1`) is
homeomorphic to $S^1$ and has a cut pair. -/
theorem hasCutPair_gromovBoundary_hypSpace_one :
    PaperLib.TopologicalSpace.HasCutPair
      (GromovBoundary (HyperboloidSpace.origin : TauCeti.HypSpace 1)) := by
  rw [(PaperLib.Homeomorph.hasCutPair_iff (gromovBoundaryHomeomorphSphere (E := TauCeti.HypVec 1)))]
  exact TopologicalSpace.hasCutPair_sphere_of_finrank_eq_two (TauCeti.finrank_hypVec 1)

/-- Base case: the Gromov boundary of $\mathbb{H}^3$ (`TauCeti.HypSpace 2`) is homeomorphic to
$S^2$, hence connected and cut-pair-free. -/
theorem connectedSpace_and_not_hasCutPair_gromovBoundary_hypSpace_two :
    ConnectedSpace (GromovBoundary (HyperboloidSpace.origin : TauCeti.HypSpace 2)) ∧
      ¬ PaperLib.TopologicalSpace.HasCutPair
        (GromovBoundary (HyperboloidSpace.origin : TauCeti.HypSpace 2)) := by
  have e := gromovBoundaryHomeomorphSphere (E := TauCeti.HypVec 2)
  rw [e.connectedSpace_iff, (PaperLib.Homeomorph.hasCutPair_iff e)]
  exact ⟨TopologicalSpace.connectedSpace_sphere_of_two_le_finrank
    (by rw [TauCeti.finrank_hypVec]; omega),
    TopologicalSpace.not_hasCutPair_sphere (by rw [TauCeti.finrank_hypVec])⟩

end HyperboloidBoundary

end Metric

/-! ### 3. Metric Milnor–Švarc Theorem for Uniform Lattices in $O^+(m + 1, 1)$ -/

section UniformLatticeGeometry

private lemma finite_disp_origin_le {m : ℕ}
    (Γ : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m)))
    [DiscreteTopology Γ] (R : ℝ) :
    {γ : Γ | dist (HyperboloidSpace.origin : TauCeti.HypSpace m)
      (γ.1 • HyperboloidSpace.origin) ≤ R}.Finite := by
  let o : TauCeti.HypSpace m := HyperboloidSpace.origin
  have hb₀ : TauCeti.cayleyToHyperboloid
      (TauCeti.upperHalfSpaceBasePoint (E := EuclideanSpace ℝ (Fin m))) = o.toHyperboloid :=
    Subtype.ext <| by
      rw [TauCeti.cayleyToHyperboloid_basePoint, HyperboloidSpace.val_origin]
  let K₀ : Set (TauCeti.OrthochronousLorentz (TauCeti.HypVec m)) :=
    (TauCeti.lorentzBaseStabilizer (TauCeti.HypVec m) : Set _)
  let A_R : Set (TauCeti.OrthochronousLorentz (TauCeti.HypVec m)) :=
    (TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin m))) '' Set.Icc 0 (max R 0)
  let K_cartan := (fun p : (_ × _) × _ ↦ p.1.1 * p.1.2 * p.2) '' ((K₀ ×ˢ A_R) ×ˢ K₀)
  have hK_cartan : IsCompact K_cartan :=
    ((TauCeti.isCompact_lorentzBaseStabilizer.prod
      (isCompact_Icc.image TauCeti.continuous_lorentzBoost)).prod
      TauCeti.isCompact_lorentzBaseStabilizer).image
      ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst) |>.mul
        continuous_snd)
  have hfin := TauCeti.finite_inter_of_isCompact_discrete Γ hK_cartan
  have hsub : {γ : Γ | dist o (γ.1 • o) ≤ R} ⊆
      (Subtype.val : Γ → _) ⁻¹' (K_cartan ∩ (Γ : Set _)) := by
    intro γ hγ; refine ⟨?_, γ.2⟩
    obtain ⟨k₁, k₂, t, ht0, ht_dist, hdecomp⟩ := TauCeti.exists_cartan_decomp γ.1
    have ht_eq : t = dist o (γ.1 • o) := by
      rw [ht_dist, HyperboloidSpace.dist_eq, hb₀,
        TauCeti.HyperboloidSpace.toHyperboloid_smul]
    have hγ' : t ≤ R := ht_eq ▸ hγ
    exact ⟨((k₁.1, TauCeti.lorentzBoost t), k₂.1),
      ⟨⟨k₁.2, t, ⟨ht0, hγ'.trans (le_max_left R 0)⟩, rfl⟩, k₂.2⟩, hdecomp.symm⟩
  exact (hfin.preimage Subtype.val_injective.injOn).subset hsub

private lemma exists_covering_radius_of_isCocompact {m : ℕ}
    (Γ : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m)))
    [Γ.IsCocompact] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : TauCeti.HypSpace m,
      ∃ γ : Γ, dist p (γ.1 • HyperboloidSpace.origin) ≤ R := by
  let o : TauCeti.HypSpace m := HyperboloidSpace.origin
  obtain ⟨K, hK, hcov⟩ := Subgroup.IsCocompact.exists_isCompact_coe_mul_eq_univ Γ
  let f : TauCeti.OrthochronousLorentz (TauCeti.HypVec m) → ℝ := fun g ↦ (g (1, 0)).1
  have hf : Continuous f := continuous_fst.comp
    ((ContinuousLinearMap.apply ℝ (ℝ × TauCeti.HypVec m) (1, 0)).continuous.comp
      TauCeti.OrthochronousLorentz.continuous_toCLM)
  obtain ⟨C, hC⟩ := (hK.image hf).bddAbove
  let R : ℝ := Real.arcosh (max C 1)
  refine ⟨R, Real.arcosh_nonneg (le_max_right C 1), fun p ↦ ?_⟩
  let q := TauCeti.hyperboloidToUpperHalfSpace p.toHyperboloid
  let g := (TauCeti.upperHalfSpaceIwasawaSection q).1
  have hg_smul : g • o = p := HyperboloidSpace.ext <| by
    have hbase : TauCeti.cayleyToHyperboloid
        (TauCeti.upperHalfSpaceBasePoint (E := EuclideanSpace ℝ (Fin m))) = o.toHyperboloid :=
      Subtype.ext <| by
        rw [TauCeti.cayleyToHyperboloid_basePoint, HyperboloidSpace.val_origin]
    rw [TauCeti.HyperboloidSpace.toHyperboloid_smul, ← hbase,
      TauCeti.upperHalfSpaceIwasawaSection_smul_base q, TauCeti.cayley_hyperboloidToUpperHalfSpace]
  have hg_mem : g ∈ (Γ : Set (TauCeti.OrthochronousLorentz (TauCeti.HypVec m))) * K := by
    rw [hcov]; trivial
  obtain ⟨γ, hγ, k, hk, hgk⟩ := Set.mem_mul.mp hg_mem
  refine ⟨⟨γ, hγ⟩, ?_⟩
  rw [← hg_smul, ← hgk, mul_smul, dist_smul]
  have hk_cosh : Real.cosh (dist (k • o) o) ≤ Real.cosh R := by
    rw [dist_comm, HyperboloidSpace.cosh_dist_origin_left,
      TauCeti.HyperboloidSpace.toHyperboloid_smul,
      TauCeti.OrthochronousLorentz.coe_smul_hyperboloid,
      HyperboloidSpace.val_origin, Real.cosh_arcosh (le_max_right C 1)]
    exact (hC ⟨k, hk, rfl⟩).trans (le_max_left C 1)
  have hk_abs := Real.cosh_le_cosh.mp hk_cosh
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg (le_max_right C 1))] at hk_abs

end UniformLatticeGeometry

namespace Group

private lemma exists_milnorSvarc_quasiIsometry {m : ℕ}
    (Γ : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m)))
    [Γ.IsUniformLattice] :
    ∃ (S : Set Γ) (hS : IsFiniteSymmGenSet S) (L C : ℝ),
      @Metric.IsQuasiIsometry Γ (TauCeti.HypSpace m)
        hS.wordMetricSpace.toPseudoMetricSpace inferInstance L C
        (fun γ : Γ ↦ γ.1 • (HyperboloidSpace.origin : TauCeti.HypSpace m)) := by
  classical
  let o : TauCeti.HypSpace m := HyperboloidSpace.origin
  obtain ⟨R, hR, hcov⟩ := exists_covering_radius_of_isCocompact Γ
  let S : Set Γ := {γ : Γ | dist o (γ.1 • o) ≤ 2 * R + 1}
  have hS_fin : S.Finite := finite_disp_origin_le Γ (2 * R + 1)
  have hS_one : (1 : Γ) ∈ S := by
    change dist o ((1 : TauCeti.OrthochronousLorentz (TauCeti.HypVec m)) • o) ≤ 2 * R + 1
    rw [one_smul, dist_self]; linarith
  have hS_inv : S⁻¹ = S := by
    ext γ; simp only [Set.mem_inv, Set.mem_ofPred_eq, S]
    change dist o (γ.1⁻¹ • o) ≤ _ ↔ dist o (γ.1 • o) ≤ _
    rw [← dist_smul γ.1 o (γ.1⁻¹ • o), smul_inv_smul, dist_comm]
  have hdecomp : ∀ γ : Γ, ∃ n : ℕ, (n : ℝ) ≤ dist o (γ.1 • o) + 1 ∧ γ ∈ cayleyBall S n := by
    intro γ; set D : ℝ := dist o (γ.1 • o)
    by_cases hD0 : D = 0
    · refine ⟨1, by simp [hD0], ?_⟩
      rw [cayleyBall_one]; change D ≤ 2 * R + 1; linarith
    · have hD_pos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
      have hne : o ≠ γ.1 • o := fun h ↦ hD0 (by simp [D, ← h])
      obtain ⟨α, hα_dist, hα0, hαD⟩ := (Metric.hasGeodesicRayExtension_iff.mp
        (Metric.hasGeodesicRayExtension_hyperboloidSpace (TauCeti.HypVec m))) hne
      let N : ℕ := Nat.ceil D
      have hN_pos : 0 < N := Nat.ceil_pos.mpr hD_pos
      let p (k : ℕ) : TauCeti.HypSpace m := α ((k : ℝ) * (D / (N : ℝ)))
      let g_pts (k : ℕ) : Γ :=
        if k = 0 then 1 else if k = N then γ else Classical.choose (hcov (p k))
      have hg_cov : ∀ k ≤ N, dist (p k) ((g_pts k).1 • o) ≤ R := fun k _ ↦ by
        by_cases hk0 : k = 0
        · simp [g_pts, hk0, p, hα0, hR]
        · by_cases hkN : k = N
          · simp only [g_pts, hkN, hN_pos.ne', ↓reduceIte, p]
            rw [mul_comm (N : ℝ), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne'),
              hαD, dist_self]; exact hR
          · simp only [g_pts, hk0, ↓reduceIte, hkN]; exact Classical.choose_spec (hcov (p k))
      let step (k : ℕ) : Γ := (g_pts k)⁻¹ * g_pts (k + 1)
      have hstep_mem : ∀ k < N, step k ∈ S := fun k hk ↦ by
        change dist o ((step k).1 • o) ≤ 2 * R + 1
        have hstep_dist : dist o ((step k).1 • o) =
            dist ((g_pts k).1 • o) ((g_pts (k + 1)).1 • o) := by
          change dist o (((g_pts k).1⁻¹ * (g_pts (k + 1)).1) • o) = _
          rw [mul_smul, ← dist_smul (g_pts k).1 o _, smul_inv_smul]
        have hp_dist : dist (p k) (p (k + 1)) ≤ 1 := by
          rw [hα_dist _ _ (by positivity) (by positivity),
            show (k : ℝ) * (D / N) - ((k + 1 : ℕ) : ℝ) * (D / N) = -(D / N) by push_cast; ring,
            abs_neg, abs_of_nonneg (by positivity)]
          exact (div_le_one (by exact_mod_cast hN_pos)).mpr (Nat.le_ceil D)
        have hd1 := hg_cov k hk.le; rw [dist_comm] at hd1
        linarith [dist_triangle ((g_pts k).1 • o) (p k) ((g_pts (k + 1)).1 • o),
          dist_triangle (p k) (p (k + 1)) ((g_pts (k + 1)).1 • o), hg_cov (k + 1) hk]
      let g_prod : ℕ → Γ := Nat.rec 1 fun k acc ↦ acc * step k
      have hprod_ball : ∀ j ≤ N, g_prod j = g_pts j ∧ g_prod j ∈ cayleyBall S j := fun j ↦ by
        induction j with
        | zero =>
          intro _
          have hz : g_prod 0 = 1 := by dsimp only [g_prod]; rfl
          exact ⟨by simp only [hz, g_pts, ↓reduceIte], by rw [hz]; simp [cayleyBall_zero]⟩
        | succ j ih =>
          intro hj; obtain ⟨ih_eq, ih_ball⟩ := ih (Nat.le_of_succ_le hj)
          refine ⟨by simp [g_prod, ih_eq, step], ?_⟩
          rw [cayleyBall_succ]; exact ⟨g_prod j, ih_ball, step j, hstep_mem j hj, rfl⟩
      obtain ⟨h_eq, h_ball⟩ := hprod_ball N le_rfl
      have hγ_eq : g_prod N = γ := by rw [h_eq]; simp [g_pts, hN_pos.ne']
      exact ⟨N, (Nat.ceil_lt_add_one hD_pos.le).le, hγ_eq ▸ h_ball⟩
  have hS_gen : Subgroup.closure S = ⊤ := Subgroup.ext fun γ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    obtain ⟨n, _, hn⟩ := hdecomp γ
    have hsub (k : ℕ) : cayleyBall S k ⊆ (Subgroup.closure S : Set Γ) := by
      induction k with
      | zero => rw [cayleyBall_zero]; rintro x rfl; exact (Subgroup.closure S).one_mem
      | succ k ih =>
        rw [cayleyBall_succ]; rintro _ ⟨u, hu, s, hs, rfl⟩
        exact (Subgroup.closure S).mul_mem (ih hu) (Subgroup.subset_closure hs)
    exact hsub n hn⟩
  have hS : IsFiniteSymmGenSet S := ⟨hS_fin, hS_one, hS_inv, hS_gen⟩
  have hupper_dist : ∀ (n : ℕ) (γ : Γ), γ ∈ cayleyBall S n →
      dist o (γ.1 • o) ≤ (n : ℝ) * (2 * R + 1) := fun n ↦ by
    induction n with
    | zero => intro γ hγ; rw [cayleyBall_zero, Set.mem_singleton_iff] at hγ; subst hγ; simp
    | succ n ih =>
      intro γ hγ; rw [cayleyBall_succ] at hγ; obtain ⟨u, hu, s, hs, rfl⟩ := hγ
      have hmul_eq : (u * s).1 • o = u.1 • (s.1 • o) := mul_smul u.1 s.1 o
      have hd2 : dist (u.1 • o) (u.1 • (s.1 • o)) ≤ 2 * R + 1 := by rw [dist_smul]; exact hs
      rw [hmul_eq]; push_cast
      linarith [dist_triangle o (u.1 • o) (u.1 • (s.1 • o)), ih u hu]
  let L : ℝ := 2 * R + 1
  let C : ℝ := R + 1
  have hL1 : 1 ≤ L := by linarith
  refine ⟨S, hS, L, C, ⟨⟨hL1, by linarith, fun γ₁ γ₂ ↦ ?_⟩, fun p ↦ ?_⟩⟩
  · let γ : Γ := γ₁⁻¹ * γ₂
    have hword : @dist Γ hS.wordMetricSpace.toDist γ₁ γ₂ = (cayleyWordLength S γ : ℝ) := by
      rw [hS.wordMetricSpace_dist, cayleyWordDist_def]
    have hhyp : dist (γ₁.1 • o) (γ₂.1 • o) = dist o (γ.1 • o) := by
      change _ = dist o ((γ₁.1⁻¹ * γ₂.1) • o)
      rw [mul_smul, ← dist_smul γ₁.1⁻¹ (γ₁.1 • o) (γ₂.1 • o), inv_smul_smul]
    rw [hword, hhyp]
    have h_ub := hupper_dist (cayleyWordLength S γ) γ (hS.mem_cayleyBall_cayleyWordLength γ)
    obtain ⟨n, hn_le, hn_ball⟩ := hdecomp γ
    have hlen_le := (Nat.cast_le.mpr (cayleyWordLength_le_of_mem hn_ball)).trans hn_le
    have h1 := mul_le_mul_of_nonneg_left hlen_le (inv_nonneg.mpr (by linarith : 0 ≤ L))
    have hLinv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
    have h2 : L⁻¹ * dist o (γ.1 • o) ≤ dist o (γ.1 • o) := by
      nlinarith [dist_nonneg (x := o) (y := γ.1 • o)]
    refine ⟨?_, by dsimp [L, C] at *; linarith⟩
    calc L⁻¹ * (cayleyWordLength S γ : ℝ) - C ≤ L⁻¹ * dist o (γ.1 • o) + L⁻¹ - C := by linarith
      _ ≤ dist o (γ.1 • o) + 1 - 1 := by dsimp [C]; linarith
      _ = dist o (γ.1 • o) := by ring
  · obtain ⟨γ, hγ⟩ := hcov p; exact ⟨γ, by rw [dist_comm]; dsimp [C]; linarith⟩

/-- **Metric Milnor–Švarc theorem for hyperbolic uniform lattices**: every uniform lattice
$\Gamma \le O^+(m + 1, 1)$ is finitely generated and word-hyperbolic. -/
theorem isWordHyperbolicGroup_of_isUniformLattice {m : ℕ}
    (Γ : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m))) [Γ.IsUniformLattice] :
    TauCeti.IsWordHyperbolicGroup Γ := by
  obtain ⟨S, hS, L, C, hqi⟩ := exists_milnorSvarc_quasiIsometry Γ
  let _ : PseudoMetricSpace Γ := hS.wordMetricSpace.toPseudoMetricSpace
  exact TauCeti.isWordHyperbolicGroup_of_isQuasiIsometricEmbedding hS hqi.isQuasiIsometricEmbedding

/-- For every $m \ge 2$, every uniform lattice $\Gamma \le O^+(m + 1, 1)$ has a connected
cut-pair-free Gromov boundary. -/
theorem hasConnectedCutPairFreeBoundary_of_isUniformLattice {m : ℕ} (hm : 2 ≤ m)
    (Γ : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m))) [Γ.IsUniformLattice] :
    HasConnectedCutPairFreeBoundary Γ := by
  obtain ⟨S, hS, L, C, hqi⟩ := exists_milnorSvarc_quasiIsometry Γ
  let _ : PseudoMetricSpace Γ := hS.wordMetricSpace.toPseudoMetricSpace
  let _ : Metric.IsRoughlyGeodesic Γ := hS.isRoughlyGeodesic
  let _ : Metric.IsRoughlyGeodesic (TauCeti.HypSpace m) :=
    Metric.isRoughlyGeodesic_hyperboloidSpace (TauCeti.HypVec m)
  have hhyp : Metric.IsGromovHyperbolic Γ :=
    hqi.isQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic
  let _ : Metric.IsGromovHyperbolic Γ := hhyp
  let e := (Metric.gromovBoundaryHomeomorph hqi (1 : Γ)
      (HyperboloidSpace.origin : TauCeti.HypSpace m)).trans
    (Metric.gromovBoundaryHomeomorphSphere (E := TauCeti.HypVec m))
  refine hasConnectedCutPairFreeBoundary_iff.mpr ⟨S, hS, hhyp, ?_, ?_⟩
  · rw [e.connectedSpace_iff]
    exact TopologicalSpace.connectedSpace_sphere_of_two_le_finrank
      (by rw [TauCeti.finrank_hypVec]; omega)
  · rw [(PaperLib.Homeomorph.hasCutPair_iff e)]
    exact TopologicalSpace.not_hasCutPair_sphere (by rw [TauCeti.finrank_hypVec]; omega)

end Group

/-! ### 4. Bounded Displacement, Centralizers, Normalizers, and Dimension-1 Non-Maximality -/

namespace TauCeti.OrthochronousLorentz

/-- If `2 ≤ Module.finrank ℝ V`, any element of `O⁺(V)` with uniformly bounded displacement on
`HyperboloidSpace V` is the identity `1`. -/
theorem eq_one_of_bounded_disp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V) {g : OrthochronousLorentz V}
    (hbdd : ∃ B : ℝ, ∀ p : HyperboloidSpace V, dist p (g • p) ≤ B) : g = 1 := by
  obtain ⟨B, hB⟩ := hbdd
  refine eq_one_of_smul_sphere_eq hdim fun θ ↦ ?_
  let vθ : Hyperboloid.tangent (HyperboloidSpace.origin : HyperboloidSpace V).toHyperboloid :=
    ⟨((0 : ℝ), (θ : V)), by simp [Hyperboloid.mem_tangent, HyperboloidSpace.val_origin]⟩
  have hvθ : lorentzForm (vθ : ℝ × V) vθ = 1 := by
    simp [vθ, lorentzForm_apply, mem_sphere_zero_iff_norm.mp θ.2]
  let p : ℝ → HyperboloidSpace V := HyperboloidSpace.geodesicLine HyperboloidSpace.origin vθ hvθ
  let u : ℝ × V := (1, (θ : V))
  let w : ℝ × V := (1, -(θ : V))
  have hp_decomp (t : ℝ) : ((p t).toHyperboloid : ℝ × V) =
      (Real.exp t / 2) • u + (Real.exp (-t) / 2) • w := by
    rw [HyperboloidSpace.val_geodesicLine, HyperboloidSpace.val_origin]
    ext
    · simp [u, w, vθ, Real.cosh_eq]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, vθ, u, w, Real.sinh_eq]
      rw [smul_zero, zero_add, smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
  have hc := g.lightlike_time_pos θ
  have hgu : g u = (g u).1 • ((1 : ℝ), ((g • θ : Metric.sphere (0 : V) 1) : V)) := by
    change g (1, (θ : V)) = (g (1, (θ : V))).1 • ((1 : ℝ), ((g • θ : Metric.sphere (0 : V) 1) : V))
    rw [g.lightlike_smul_sphere θ, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hlu : lorentzForm u (g u) =
      (g u).1 * (⟪(θ : V), ((g • θ : Metric.sphere (0 : V) 1) : V)⟫_ℝ - 1) := by
    nth_rw 1 [hgu]; rw [map_smul, smul_eq_mul, lorentzForm_apply, one_mul]
  have hneg_nonneg : 0 ≤ -lorentzForm u (g u) := by
    have hcs := real_inner_le_norm (θ : V) ((g • θ : Metric.sphere (0 : V) 1) : V)
    rw [mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp (g • θ).2, mul_one] at hcs
    rw [hlu]; nlinarith
  have hneg_le_zero : -lorentzForm u (g u) ≤ 0 := by
    by_contra hpos; push Not at hpos
    set ε : ℝ := -lorentzForm u (g u)
    set M₀ : ℝ := Real.cosh (max B 0)
    set c₁ : ℝ := |lorentzForm u (g w) + lorentzForm w (g u)| / 4
    set c₂ : ℝ := |lorentzForm w (g w)| / 4
    let K : ℝ := 4 * (M₀ + c₁ + c₂ + 1) / ε
    have hK_pos : 0 < K := by positivity
    let t : ℝ := max 0 (Real.log K / 2)
    have hexp2t : K ≤ Real.exp (2 * t) := by
      calc K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
        _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr
            (by linarith [le_max_right (0 : ℝ) (Real.log K / 2)])
    have hcosh_le : Real.cosh (dist (p t) (g • p t)) ≤ M₀ := by
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (le_max_right B 0)]
      exact (hB (p t)).trans (le_max_left B 0)
    have hval_eq : Real.cosh (dist (p t) (g • p t)) = (Real.exp t / 2) ^ 2 * ε -
        (Real.exp t / 2) * (Real.exp (-t) / 2) * (lorentzForm u (g w) + lorentzForm w (g u)) -
        (Real.exp (-t) / 2) ^ 2 * lorentzForm w (g w) := by
      rw [HyperboloidSpace.cosh_dist, TauCeti.HyperboloidSpace.toHyperboloid_smul,
        coe_smul_hyperboloid,
        hp_decomp t, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul]
      simp only [add_apply, smul_apply, smul_eq_mul, ε]; ring
    have hexp_sq : (Real.exp t / 2) ^ 2 = Real.exp (2 * t) / 4 := by
      rw [div_pow, show 2 * t = t + t by ring, Real.exp_add]; ring
    have hexp_prod : (Real.exp t / 2) * (Real.exp (-t) / 2) = 1 / 4 := by
      have h1 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [show (Real.exp t / 2) * (Real.exp (-t) / 2) = (Real.exp t * Real.exp (-t)) / 4
        by ring]
    have hexp_neg_sq : (Real.exp (-t) / 2) ^ 2 ≤ 1 / 4 := by
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr
        (by linarith [le_max_left (0 : ℝ) (Real.log K / 2)])
      nlinarith [Real.exp_pos (-t)]
    have hterm1 : (Real.exp t / 2) * (Real.exp (-t) / 2) *
        (lorentzForm u (g w) + lorentzForm w (g u)) ≤ c₁ := by
      rw [hexp_prod]; simp only [c₁]
      nlinarith [le_abs_self (lorentzForm u (g w) + lorentzForm w (g u))]
    have hterm2 : (Real.exp (-t) / 2) ^ 2 * lorentzForm w (g w) ≤ c₂ := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self (lorentzForm w (g w)))
        (sq_nonneg (Real.exp (-t) / 2))
      have h2 := mul_le_mul_of_nonneg_right hexp_neg_sq (abs_nonneg (lorentzForm w (g w)))
      simp only [c₂]; linarith
    have h1 : 4 * (M₀ + c₁ + c₂ + 1) ≤ Real.exp (2 * t) * ε := by
      calc 4 * (M₀ + c₁ + c₂ + 1) = K * ε := by simp only [K]; field_simp [hpos.ne']
        _ ≤ Real.exp (2 * t) * ε := mul_le_mul_of_nonneg_right hexp2t hpos.le
    rw [hexp_sq] at hval_eq; linarith [hval_eq]
  have hinner1 : ⟪((g • θ : Metric.sphere (0 : V) 1) : V), (θ : V)⟫_ℝ = 1 := by
    have hzero : lorentzForm u (g u) = 0 := by linarith
    rw [hlu] at hzero
    rw [real_inner_comm]; linarith [(mul_eq_zero.mp hzero).resolve_left hc.ne']
  refine Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)))
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (g • θ).2,
    mem_sphere_zero_iff_norm.mp θ.2, hinner1]; ring

/-- For `1 ≤ m`, any element of `O⁺(HypVec m)` commuting with every element of a uniform lattice
`K ≤ O⁺(HypVec m)` is equal to `1`. -/
theorem eq_one_of_commute_isUniformLattice {m : ℕ} (hm : 1 ≤ m)
    (K : Subgroup (OrthochronousLorentz (HypVec m))) [K.IsUniformLattice]
    {h : OrthochronousLorentz (HypVec m)} (hcomm : ∀ k ∈ K, h * k = k * h) : h = 1 := by
  let o : HypSpace m := HyperboloidSpace.origin
  obtain ⟨R, _, hcov⟩ := exists_covering_radius_of_isCocompact K
  refine eq_one_of_bounded_disp (by rw [finrank_hypVec]; omega) ⟨2 * R + dist o (h • o), fun p ↦ ?_⟩
  obtain ⟨k, hk⟩ := hcov p
  have hd2 : dist (k.1 • o) (h • (k.1 • o)) = dist o (h • o) := by
    rw [← mul_smul, hcomm k.1 k.2, mul_smul, dist_smul]
  have hd3 : dist (h • (k.1 • o)) (h • p) ≤ R := by rw [dist_smul, dist_comm]; exact hk
  linarith [dist_triangle p (k.1 • o) (h • p), dist_triangle (k.1 • o) (h • (k.1 • o)) (h • p)]

end TauCeti.OrthochronousLorentz

/-! ### 5. Normalizers, Finite-Index Containment, and Dimension-1 Non-Maximality -/

namespace Subgroup

/-- For `1 ≤ m`, the normalizer of any uniform lattice `K ≤ O⁺(HypVec m)` is itself a uniform
lattice in `O⁺(HypVec m)`. -/
theorem isUniformLattice_normalizer_of_isUniformLattice {m : ℕ} (hm : 1 ≤ m)
    (K : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m))) [K.IsUniformLattice] :
    (normalizer (K : Set (TauCeti.OrthochronousLorentz (TauCeti.HypVec m)))).IsUniformLattice := by
  classical
  let G := TauCeti.OrthochronousLorentz (TauCeti.HypVec m)
  let N := normalizer (K : Set G)
  have hcoc : N.IsCocompact := IsCocompact.mono (le_normalizer (H := K))
  obtain ⟨S_fg, hS_gen, hS_fin⟩ := Group.fg_iff.mp
    (Group.isWordHyperbolicGroup_of_isUniformLattice K).1
  have hopen_sing (s : K) : ∃ V : Set G, IsOpen V ∧ (Subtype.val : K → _) ⁻¹' V = ({s} : Set K) :=
    isOpen_induced_iff.mp (isOpen_discrete ({s} : Set K))
  let V (s : K) : Set G := Classical.choose (hopen_sing s)
  have hV_open (s : K) : IsOpen (V s) := (Classical.choose_spec (hopen_sing s)).1
  have hV_pre (s : K) : (Subtype.val : K → _) ⁻¹' (V s) = ({s} : Set K) :=
    (Classical.choose_spec (hopen_sing s)).2
  let U : Set G := ⋂ s ∈ S_fg, (fun h : G ↦ h * s.1 * h⁻¹) ⁻¹' V s
  have hU_open : IsOpen U := hS_fin.isOpen_biInter fun s _ ↦
    (hV_open s).preimage ((continuous_id.mul continuous_const).mul continuous_inv)
  have hpre_one : (Subtype.val : N → G) ⁻¹' U = ({1} : Set N) := by
    ext h; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff, U]
    constructor
    · intro hh
      refine Subtype.ext (TauCeti.OrthochronousLorentz.eq_one_of_commute_isUniformLattice hm K ?_)
      have hgen (x : K) : h.1 * x.1 = x.1 * h.1 := by
        refine closure_induction (p := fun x _ ↦ h.1 * x.1 = x.1 * h.1) ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            change h.1 * (a.1 * b.1) = a.1 * b.1 * h.1
            rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc])
          (fun a _ ha ↦ by
            change h.1 * a.1⁻¹ = a.1⁻¹ * h.1
            calc h.1 * a.1⁻¹ = a.1⁻¹ * (a.1 * h.1) * a.1⁻¹ := by group
              _ = a.1⁻¹ * (h.1 * a.1) * a.1⁻¹ := by rw [← ha]
              _ = a.1⁻¹ * h.1 := by group)
          (hS_gen.symm ▸ mem_top x)
        intro s hs
        have hconj_V : (⟨h.1 * s.1 * h.1⁻¹, (mem_normalizer_iff.mp h.2 s.1).mp s.2⟩ : K) ∈
            (Subtype.val : K → G) ⁻¹' (V s) := hh s hs
        rw [hV_pre s, Set.mem_singleton_iff] at hconj_V
        have hconj_eq : h.1 * s.1 * h.1⁻¹ = s.1 := congrArg Subtype.val hconj_V
        calc h.1 * s.1 = (h.1 * s.1 * h.1⁻¹) * h.1 := by group
          _ = s.1 * h.1 := by rw [hconj_eq]
      exact fun k hk ↦ hgen ⟨k, hk⟩
    · rintro rfl s _
      change 1 * s.1 * 1⁻¹ ∈ V s
      rw [one_mul, inv_one, mul_one]
      have hs : s ∈ (Subtype.val : K → G) ⁻¹' (V s) := by rw [hV_pre s]; rfl
      exact hs
  have hdisc : DiscreteTopology N := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have h1 : IsOpen ({1} : Set N) := hpre_one ▸ hU_open.preimage continuous_subtype_val
    have hx : ({x} : Set N) = (fun y : N ↦ x⁻¹ * y) ⁻¹' {1} := by ext y; simp [eq_comm]
    exact hx ▸ h1.preimage (continuous_const.mul continuous_id)
  exact (isUniformLattice_iff_isCocompact N).mpr ⟨hdisc, hcoc⟩

/-- If `K ≤ L` in `O⁺(HypVec m)` with `K` cocompact (in particular a uniform lattice) and `L`
discrete, then `K.subgroupOf L` has finite index in `L`. -/
theorem isUniformLattice_finiteIndex_of_le_discrete {m : ℕ}
    {K L : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m))}
    (hKL : K ≤ L) [K.IsCocompact] [DiscreteTopology L] :
    (K.subgroupOf L).FiniteIndex := by
  let o : TauCeti.HypSpace m := HyperboloidSpace.origin
  obtain ⟨R, _, hcov⟩ := exists_covering_radius_of_isCocompact K
  let F : Set L := {r : L | dist o (r.1 • o) ≤ R}
  have hF_fin : F.Finite := finite_disp_origin_le L R
  have hsurj : (QuotientGroup.mk : L → L ⧸ K.subgroupOf L) '' F = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    let l : L := Quotient.out q
    obtain ⟨k, hk⟩ := hcov (l.1⁻¹ • o)
    refine ⟨l * ⟨k.1, hKL k.2⟩, ?_, ?_⟩
    · change dist o ((l * ⟨k.1, hKL k.2⟩).1 • o) ≤ R
      have hr : (l * ⟨k.1, hKL k.2⟩).1 • o = l.1 • (k.1 • o) := mul_smul l.1 k.1 o
      rwa [hr, ← dist_smul l.1⁻¹ o (l.1 • (k.1 • o)), inv_smul_smul]
    · have hq : QuotientGroup.mk (s := K.subgroupOf L) (l * ⟨k.1, hKL k.2⟩) =
          QuotientGroup.mk l := by
        rw [QuotientGroup.eq]
        change (l * ⟨k.1, hKL k.2⟩)⁻¹ * l ∈ K.subgroupOf L
        have heq : (l * ⟨k.1, hKL k.2⟩)⁻¹ * l = ⟨k.1⁻¹, hKL (K.inv_mem k.2)⟩ :=
          Subtype.ext (by simp [mul_inv_rev, mul_assoc])
        rw [heq]; exact K.inv_mem k.2
      rw [hq]; exact QuotientGroup.out_eq' q
  have _ : Finite (L ⧸ K.subgroupOf L) := Set.finite_univ_iff.mp (hsurj ▸ hF_fin.image _)
  exact finiteIndex_of_finite_quotient

/-- For `1 ≤ m`, every uniform lattice `K ≤ O⁺(HypVec m)` has finite index in its normalizer. -/
theorem finiteIndex_subgroupOf_normalizer_of_isUniformLattice {m : ℕ} (hm : 1 ≤ m)
    (K : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec m))) [K.IsUniformLattice] :
    (K.subgroupOf
      (normalizer (K : Set (TauCeti.OrthochronousLorentz (TauCeti.HypVec m))))).FiniteIndex := by
  have _ :
      (normalizer (K : Set (TauCeti.OrthochronousLorentz (TauCeti.HypVec m)))).IsUniformLattice :=
    isUniformLattice_normalizer_of_isUniformLattice hm K
  exact isUniformLattice_finiteIndex_of_le_discrete le_normalizer

private lemma detHom_lorentzUnitInversion_hypVec_zero :
    (TauCeti.OrthochronousLorentz.detHom
      (TauCeti.lorentzUnitInversion (E := EuclideanSpace ℝ (Fin 0))) : ℝ) = -1 := by
  rw [TauCeti.OrthochronousLorentz.detHom_apply_val]
  let e₀ : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × TauCeti.HypVec 0 :=
    { toFun := fun f ↦ (f 0, WithLp.toLp 2 (0, f 1))
      map_add' := fun _ _ ↦ Prod.ext rfl
        ((WithLp.ext_iff 2).mpr (Prod.ext (Subsingleton.elim _ _) rfl))
      map_smul' := fun _ _ ↦ Prod.ext rfl
        ((WithLp.ext_iff 2).mpr (Prod.ext (Subsingleton.elim _ _) rfl))
      invFun := fun v i ↦ if i = 0 then v.1 else v.2.snd
      left_inv := fun f ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ Prod.ext rfl
        ((WithLp.ext_iff 2).mpr (Prod.ext (Subsingleton.elim _ _) rfl)) }
  let b := (Pi.basisFun ℝ (Fin 2)).map e₀
  let T := (TauCeti.lorentzUnitInversion (E := EuclideanSpace ℝ (Fin 0))).toCLM.toLinearMap
  have hb0 : b 0 = (1, 0) := by
    simp only [b, e₀, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.coe_mk]
    exact Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext (Subsingleton.elim _ _) (by simp)))
  have hT0 : T (b 0) = b 0 := by
    change TauCeti.lorentzUnitInversion (b 0) = b 0
    rw [hb0, TauCeti.lorentzUnitInversion_apply]; simp
  have hT1 : T (b 1) = -b 1 := by
    change TauCeti.lorentzUnitInversion (b 1) = -b 1
    rw [show b 1 = (0, WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))) by simp [b, e₀],
      TauCeti.lorentzUnitInversion_apply]
    exact Prod.ext (by simp) ((WithLp.ext_iff 2).mpr (Prod.ext (Subsingleton.elim _ _) (by simp)))
  rw [← LinearMap.det_toMatrix b T]
  have hmat : LinearMap.toMatrix b b T = Matrix.of ![![(1 : ℝ), 0], ![0, -1]] := by
    ext i j; rw [LinearMap.toMatrix_apply]
    fin_cases j
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hT0, b.repr_self]; fin_cases i <;> simp
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hT1, map_neg, b.repr_self]
      fin_cases i <;> simp
  rw [hmat, Matrix.det_fin_two]; norm_num

private lemma eq_lorentzBoost_of_mem_SO_hypVec_zero
    {g : TauCeti.OrthochronousLorentz (TauCeti.HypVec 0)}
    (hg : g ∈ TauCeti.specialOrthochronousLorentzSubgroup (TauCeti.HypVec 0)) :
    ∃ t : ℝ, g = TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t := by
  obtain ⟨⟨x, t, k⟩, hdecomp, _⟩ := TauCeti.existsUnique_iwasawa_decomp ⟨g, hg⟩
  have hx : x = 0 := Subsingleton.elim x 0
  let R := TauCeti.lorentzBaseStabilizerToLinearIsometryEquiv
    ⟨k.1.1, TauCeti.mem_lorentzBaseStabilizer_iff.mpr
      ((TauCeti.mem_specialLorentzBaseStabilizer_iff).mp k.2)⟩
  have hR_eq : TauCeti.lorentzOfLinearIsometryEquiv R = k.1.1 :=
    TauCeti.lorentzOfLinearIsometryEquiv_lorentzBaseStabilizerToLinearIsometryEquiv _
  have hR_det : R.toLinearMap.det = 1 := by
    rw [← TauCeti.detHom_lorentzOfLinearIsometryEquiv R, hR_eq,
      TauCeti.mem_specialOrthochronousLorentzSubgroup.mp k.1.2]
  let u₀ : TauCeti.HypVec 0 := WithLp.toLp 2 (0, 1)
  have hu₀_sq : ‖u₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp [u₀]
  have hw_eq (w : TauCeti.HypVec 0) : w = w.snd • u₀ :=
    (WithLp.ext_iff 2).mpr (Prod.ext (Subsingleton.elim _ _) (by simp [u₀]))
  let c : ℝ := (R u₀).snd
  have hc_abs : c ^ 2 = 1 := by
    have hsq : ‖R u₀‖ ^ 2 = c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp [c, Subsingleton.elim (R u₀).fst 0]
    rw [R.norm_map, hu₀_sq] at hsq; exact hsq.symm
  have hk_one : k.1.1 = 1 := by
    rcases sq_eq_one_iff.mp hc_abs with hc1 | hc1
    · have hR_id : R = LinearIsometryEquiv.refl ℝ (TauCeti.HypVec 0) := by
        ext w; rw [hw_eq w, R.map_smul, hw_eq (R u₀)]; simp [c, hc1]
      rw [← hR_eq, hR_id]
      exact TauCeti.OrthochronousLorentz.ext fun v ↦ by
        simp [TauCeti.lorentzOfLinearIsometryEquiv_apply]
    · have hR_neg : R.toLinearMap = (-1 : ℝ) • LinearMap.id := by
        ext w; simp only [neg_smul, one_smul]; change R w = -w
        rw [hw_eq w, R.map_smul, hw_eq (R u₀)]; simp [c, hc1, smul_neg]
      have hdet_neg : R.toLinearMap.det = -1 := by
        rw [hR_neg, LinearMap.det_smul, LinearMap.det_id, TauCeti.finrank_hypVec 0]; norm_num
      linarith
  have hg_eq : g = (TauCeti.lorentzUpperHorocycleSO x).1 * (TauCeti.lorentzBoostSO t).1 * k.1.1 :=
    congrArg Subtype.val hdecomp
  rw [hx, TauCeti.coe_lorentzUpperHorocycleSO, TauCeti.lorentzUpperHorocycle_zero, one_mul,
    TauCeti.coe_lorentzBoostSO, hk_one, mul_one] at hg_eq
  exact ⟨t, hg_eq⟩

private lemma discrete_nontrivial_addSubgroup_real_eq_zmultiples {A : AddSubgroup ℝ}
    (hne : A ≠ ⊥) [DiscreteTopology A] : ∃ L : ℝ, 0 < L ∧ A = AddSubgroup.zmultiples L := by
  let Spos : Set ℝ := {t : ℝ | 0 < t ∧ t ∈ A}
  have hbdd : BddBelow Spos := ⟨0, fun _ h ↦ h.1.le⟩
  have hSpos_ne : Spos.Nonempty := by
    have hex : ∃ t ∈ A, t ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (eq_bot_iff.mpr fun t ht ↦ by rw [AddSubgroup.mem_bot]; exact hall t ht)
    obtain ⟨t, htA, ht0⟩ := hex
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · exact ⟨-t, neg_pos.mpr hlt, A.neg_mem htA⟩
    · exact ⟨t, hgt, htA⟩
  let L : ℝ := sInf Spos
  obtain ⟨V, hVo, hV_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(0 : A)} : Set A))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo 0
    (show (0 : A) ∈ (Subtype.val : A → ℝ) ⁻¹' V by rw [hV_pre]; rfl)
  have hL_pos : 0 < L := lt_of_lt_of_le hε <| le_csInf hSpos_ne fun t ht ↦ by
    by_contra hlt
    have htV : t ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact not_le.mp hlt)
    have h0 : (⟨t, ht.2⟩ : A) = 0 := by rw [← Set.mem_singleton_iff, ← hV_pre]; exact htV
    exact ht.1.ne' (congrArg Subtype.val h0)
  have hL_mem : L ∈ A := by
    by_contra hL_nmem
    have hlt_all : ∀ t ∈ Spos, L < t := fun t ht ↦
      lt_of_le_of_ne (csInf_le hbdd ht) fun heq ↦ hL_nmem (heq ▸ ht.2)
    obtain ⟨t₁, ht₁, _⟩ := (csInf_lt_iff hbdd hSpos_ne).mp (show L < L + L / 2 by linarith)
    obtain ⟨t₂, ht₂, ht₂_lt⟩ := (csInf_lt_iff hbdd hSpos_ne).mp (hlt_all t₁ ht₁)
    have ht₂_ge : L ≤ t₂ := csInf_le hbdd ht₂
    have hle := csInf_le hbdd (show t₁ - t₂ ∈ Spos from ⟨sub_pos.mpr ht₂_lt, A.sub_mem ht₁.2 ht₂.2⟩)
    change L ≤ t₁ - t₂ at hle; linarith
  refine ⟨L, hL_pos, le_antisymm (fun t ht ↦ ?_) (AddSubgroup.zmultiples_le.mpr hL_mem)⟩
  let k : ℤ := Int.floor (t / L)
  have hr_nn : 0 ≤ t - (k : ℝ) * L := by linarith [(le_div_iff₀ hL_pos).mp (Int.floor_le (t / L))]
  have hr_lt : t - (k : ℝ) * L < L := by
    linarith [(div_lt_iff₀ hL_pos).mp (Int.lt_floor_add_one (t / L))]
  have hr_zero : t - (k : ℝ) * L = 0 := by
    by_contra hne0
    have hkL : (k : ℝ) * L ∈ A := by rw [← zsmul_eq_mul]; exact A.zsmul_mem hL_mem k
    have hle := csInf_le hbdd
      (show t - (k : ℝ) * L ∈ Spos from ⟨lt_of_le_of_ne hr_nn (Ne.symm hne0), A.sub_mem ht hkL⟩)
    change L ≤ t - (k : ℝ) * L at hle; linarith
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [zsmul_eq_mul]; linarith⟩

/-- There exists no maximal uniform lattice in $O^+(\text{HypVec } 0) = O^+(1, 1)$: every
uniform lattice $\Gamma \le O^+(1, 1)$ is strictly contained in a larger uniform lattice
$\Gamma' > \Gamma$ (obtained by adjoining the half-period translation boost). -/
theorem not_exists_maximal_isUniformLattice_hypVec_zero :
    ¬ ∃ Γ : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec 0)),
      Γ.IsUniformLattice ∧
      ∀ Λ : Subgroup (TauCeti.OrthochronousLorentz (TauCeti.HypVec 0)),
        Λ.IsUniformLattice → Γ ≤ Λ → Λ = Γ := by
  classical
  rintro ⟨Γ, hΓ_lat, hmax⟩
  let G := TauCeti.OrthochronousLorentz (TauCeti.HypVec 0)
  let Γ₀ : Subgroup G := Γ ⊓ TauCeti.specialOrthochronousLorentzSubgroup (TauCeti.HypVec 0)
  have hΓ₀_le : Γ₀ ≤ Γ := inf_le_left
  have hΓ₀_finIdx : (Γ₀.subgroupOf Γ).FiniteIndex := by
    let φ : Γ →* ℝˣ := TauCeti.OrthochronousLorentz.detHom.comp Γ.subtype
    have hker : φ.ker = Γ₀.subgroupOf Γ := by
      ext ⟨x, hx⟩; simp only [MonoidHom.mem_ker, mem_subgroupOf]
      change TauCeti.OrthochronousLorentz.detHom x = 1 ↔
        x ∈ Γ ⊓ TauCeti.specialOrthochronousLorentzSubgroup (TauCeti.HypVec 0)
      rw [mem_inf, TauCeti.mem_specialOrthochronousLorentzSubgroup]
      exact ⟨fun h ↦ ⟨hx, congrArg Units.val h⟩, fun h ↦ Units.ext h.2⟩
    have hfin_rng : Finite φ.range := Set.Finite.to_subtype <|
      (Set.toFinite ({1, -1} : Set ℝˣ)).subset <| by
        rintro _ ⟨⟨x, _⟩, rfl⟩
        rcases TauCeti.OrthochronousLorentz.det_eq_one_or_neg_one x with h | h
        · left; exact Units.ext h
        · right; exact Units.ext h
    have _ : Finite (Γ ⧸ φ.ker) :=
      Equiv.finite_iff (QuotientGroup.quotientKerEquivRange φ) |>.mpr hfin_rng
    rw [← hker]; exact finiteIndex_of_finite_quotient
  have hΓ₀_rel : Γ₀.IsFiniteRelIndex Γ := isFiniteRelIndex_iff_finiteIndex.mpr hΓ₀_finIdx
  have hΓ₀_lat : Γ₀.IsUniformLattice := (isUniformLattice_iff_of_isFiniteRelIndex hΓ₀_le).mpr hΓ_lat
  let A : AddSubgroup ℝ :=
    { carrier := {t : ℝ | TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t ∈ Γ₀}
      zero_mem' := by simp [TauCeti.lorentzBoost_zero]
      add_mem' := fun ha hb ↦ by
        change TauCeti.lorentzBoost (_ + _) ∈ Γ₀
        rw [TauCeti.lorentzBoost_add]; exact Γ₀.mul_mem ha hb
      neg_mem' := fun ha ↦ by
        change TauCeti.lorentzBoost (-_) ∈ Γ₀
        rw [← TauCeti.lorentzBoost_inv]; exact Γ₀.inv_mem ha }
  have hA_ne_bot : A ≠ ⊥ := fun hbot ↦ by
    have hΓ₀_bot : Γ₀ = ⊥ := eq_bot_iff.mpr fun g hg ↦ by
      obtain ⟨t, rfl⟩ := eq_lorentzBoost_of_mem_SO_hypVec_zero hg.2
      have ht : t ∈ A := hg
      rw [hbot, AddSubgroup.mem_bot] at ht; rw [ht, TauCeti.lorentzBoost_zero]; rfl
    have _ : CompactSpace G := isUniformLattice_bot_iff.mp (hΓ₀_bot ▸ hΓ₀_lat)
    let f : G → ℝ := fun g ↦ (g (1, 0)).1
    have hf : Continuous f := continuous_fst.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × TauCeti.HypVec 0) (1, 0)).continuous.comp
        TauCeti.OrthochronousLorentz.continuous_toCLM)
    obtain ⟨B, hB⟩ := (isCompact_range hf).bddAbove
    have hle := hB ⟨TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (2 * |B| + 2), rfl⟩
    have hval : f (TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (2 * |B| + 2)) =
        Real.cosh (2 * |B| + 2) := by simp [f, TauCeti.lorentzBoost_apply_base]
    rw [hval, Real.cosh_eq] at hle
    linarith [Real.add_one_le_exp (2 * |B| + 2), Real.exp_pos (-(2 * |B| + 2)), le_abs_self B]
  have hA_disc : DiscreteTopology A := by
    have _ : DiscreteTopology Γ₀ := hΓ₀_lat.discreteTopology
    let ι : A → Γ₀ := fun t ↦ ⟨TauCeti.lorentzBoost t.1, t.2⟩
    have hι_cont : Continuous ι := Continuous.subtype_mk
      (TauCeti.continuous_lorentzBoost.comp continuous_subtype_val) _
    have hι_inj : Function.Injective ι := fun x y hxy ↦ by
      have h1 := congrArg (fun g : G ↦ (g (1, 0)).2.snd) (congrArg Subtype.val hxy)
      change (TauCeti.lorentzBoost x.1 (1, 0)).2.snd = (TauCeti.lorentzBoost y.1 (1, 0)).2.snd at h1
      rw [TauCeti.lorentzBoost_apply_base, TauCeti.lorentzBoost_apply_base,
        WithLp.toLp_snd, WithLp.toLp_snd] at h1
      exact Subtype.ext (Real.sinh_injective h1)
    exact discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
      have heq : ({a} : Set A) = ι ⁻¹' {ι a} := by ext x; simp [hι_inj.eq_iff]
      exact heq ▸ (isOpen_discrete ({ι a} : Set Γ₀)).preimage hι_cont
  obtain ⟨L, hL_pos, hA_eq⟩ := discrete_nontrivial_addSubgroup_real_eq_zmultiples hA_ne_bot
  let a : G := TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (L / 2)
  have ha_sq : a * a = TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) L := by
    dsimp [a]; rw [← TauCeti.lorentzBoost_add, add_halves]
  have ha_sq_mem : a * a ∈ Γ := hΓ₀_le <| by
    rw [ha_sq]; change L ∈ A; rw [hA_eq]; exact AddSubgroup.mem_zmultiples L
  have hconj_inv : (TauCeti.lorentzUnitInversion (E := EuclideanSpace ℝ (Fin 0))) *
      TauCeti.lorentzBoost (L / 2) * TauCeti.lorentzUnitInversion =
      TauCeti.lorentzBoost (-(L / 2)) := by
    simp only [TauCeti.lorentzBoost_eq_similarity,
      TauCeti.lorentzUnitInversion_conj_similarity_zero, ← Real.exp_neg]
  have ha_conj_mem : ∀ γ ∈ Γ, a * γ * a⁻¹ ∈ Γ := fun γ hγ ↦ by
    rcases TauCeti.OrthochronousLorentz.det_eq_one_or_neg_one γ with hd | hd
    · obtain ⟨t, rfl⟩ := eq_lorentzBoost_of_mem_SO_hypVec_zero
        (TauCeti.mem_specialOrthochronousLorentzSubgroup.mpr hd)
      have hcomm : a * TauCeti.lorentzBoost t * a⁻¹ = TauCeti.lorentzBoost t := by
        dsimp [a]
        rw [TauCeti.lorentzBoost_inv, ← TauCeti.lorentzBoost_add, ← TauCeti.lorentzBoost_add]
        congr 1; ring
      rwa [hcomm]
    · have hmem : γ * TauCeti.lorentzUnitInversion ∈
          TauCeti.specialOrthochronousLorentzSubgroup (TauCeti.HypVec 0) := by
        rw [TauCeti.mem_specialOrthochronousLorentzSubgroup, map_mul, Units.val_mul, hd,
          detHom_lorentzUnitInversion_hypVec_zero]; norm_num
      obtain ⟨t, ht⟩ := eq_lorentzBoost_of_mem_SO_hypVec_zero hmem
      have hγ_eq : γ = TauCeti.lorentzBoost t * TauCeti.lorentzUnitInversion := by
        calc γ = γ * TauCeti.lorentzUnitInversion * TauCeti.lorentzUnitInversion := by
              rw [mul_assoc, TauCeti.lorentzUnitInversion_mul_self, mul_one]
          _ = TauCeti.lorentzBoost t * TauCeti.lorentzUnitInversion := by rw [ht]
      have hba : TauCeti.lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) t * a =
          a * TauCeti.lorentzBoost t := by
        dsimp [a]; rw [← TauCeti.lorentzBoost_add, ← TauCeti.lorentzBoost_add, add_comm]
      have hmul : a * γ * a⁻¹ = (a * a) * γ := by
        rw [hγ_eq, show a⁻¹ = TauCeti.lorentzBoost (-(L / 2)) from TauCeti.lorentzBoost_inv _,
          ← hconj_inv]
        calc a * (TauCeti.lorentzBoost t * TauCeti.lorentzUnitInversion) *
              (TauCeti.lorentzUnitInversion * a * TauCeti.lorentzUnitInversion)
            = a * TauCeti.lorentzBoost t *
                (TauCeti.lorentzUnitInversion * TauCeti.lorentzUnitInversion) *
                a * TauCeti.lorentzUnitInversion := by group
          _ = a * (TauCeti.lorentzBoost t * a) * TauCeti.lorentzUnitInversion := by
              rw [TauCeti.lorentzUnitInversion_mul_self, mul_one]; group
          _ = (a * a) * (TauCeti.lorentzBoost t * TauCeti.lorentzUnitInversion) := by
              rw [hba]; group
      rw [hmul]; exact Γ.mul_mem ha_sq_mem hγ
  have ha_inv_conj_mem (γ : G) (hγ : γ ∈ Γ) : a⁻¹ * γ * a ∈ Γ := by
    have heq : a⁻¹ * γ * a = (a * a)⁻¹ * (a * γ * a⁻¹) * (a * a) := by group
    exact heq ▸ Γ.mul_mem (Γ.mul_mem (Γ.inv_mem ha_sq_mem) (ha_conj_mem γ hγ)) ha_sq_mem
  have ha_not_mem : a ∉ Γ := fun ha ↦ by
    have ht_A : L / 2 ∈ A := ⟨ha, TauCeti.lorentzBoost_mem_SO _⟩
    rw [hA_eq, AddSubgroup.mem_zmultiples_iff] at ht_A
    obtain ⟨k, hk⟩ := ht_A; rw [zsmul_eq_mul] at hk
    have h2k : (2 * k : ℤ) = 1 :=
      Int.cast_injective ((mul_left_inj' hL_pos.ne').mp (by push_cast; linarith))
    omega
  let Γ' : Subgroup G :=
    { carrier := {g : G | g ∈ Γ ∨ ∃ γ ∈ Γ, g = a * γ}
      one_mem' := Or.inl Γ.one_mem
      mul_mem' := by
        rintro x y (hx | ⟨γ₁, hγ₁, rfl⟩) (hy | ⟨γ₂, hγ₂, rfl⟩)
        · exact Or.inl (Γ.mul_mem hx hy)
        · exact Or.inr ⟨(a⁻¹ * x * a) * γ₂, Γ.mul_mem (ha_inv_conj_mem x hx) hγ₂, by group⟩
        · exact Or.inr ⟨γ₁ * y, Γ.mul_mem hγ₁ hy, by group⟩
        · have h_eq : (a * γ₁) * (a * γ₂) = (a * a) * ((a⁻¹ * γ₁ * a) * γ₂) := by group
          exact Or.inl (h_eq ▸ Γ.mul_mem ha_sq_mem (Γ.mul_mem (ha_inv_conj_mem γ₁ hγ₁) hγ₂))
      inv_mem' := by
        rintro x (hx | ⟨γ, hγ, rfl⟩)
        · exact Or.inl (Γ.inv_mem hx)
        · exact Or.inr ⟨(a⁻¹ * γ⁻¹ * a) * (a * a)⁻¹,
            Γ.mul_mem (ha_inv_conj_mem γ⁻¹ (Γ.inv_mem hγ)) (Γ.inv_mem ha_sq_mem), by group⟩ }
  have hle : Γ ≤ Γ' := fun γ hγ ↦ Or.inl hγ
  have ha_mem : a ∈ Γ' := Or.inr ⟨1, Γ.one_mem, by simp⟩
  have _ : Finite (Γ' ⧸ Γ.subgroupOf Γ') := by
    have hsurj : Function.Surjective (fun b : Bool ↦
        if b then (QuotientGroup.mk ⟨a, ha_mem⟩ : Γ' ⧸ Γ.subgroupOf Γ')
        else (QuotientGroup.mk 1 : Γ' ⧸ Γ.subgroupOf Γ')) := fun q ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep q
      rcases hx with hx | ⟨γ, hγ, rfl⟩
      · refine ⟨false, ?_⟩
        symm; simp only [Bool.false_eq_true, ↓reduceIte, QuotientGroup.eq, mul_one]
        exact Γ.inv_mem hx
      · refine ⟨true, ?_⟩
        simp only [↓reduceIte, QuotientGroup.eq]
        change a⁻¹ * (a * γ) ∈ Γ; simpa using hγ
    exact Finite.of_surjective _ hsurj
  have hrel : Γ.IsFiniteRelIndex Γ' :=
    isFiniteRelIndex_iff_finiteIndex.mpr finiteIndex_of_finite_quotient
  exact ha_not_mem (hmax Γ' ((isUniformLattice_iff_of_isFiniteRelIndex hle).mp hΓ_lat) hle ▸ ha_mem)

end Subgroup
