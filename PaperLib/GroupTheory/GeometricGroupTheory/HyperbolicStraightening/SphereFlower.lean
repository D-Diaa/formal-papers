module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing
public import PaperLib.GroupTheory.GeometricGroupTheory.HyperbolicStraightening.ChainContraction
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic

/-!
# Concentric Sphere Flowers, Geodesic Pinching, and Stage-1 Busemann Contraction

This module develops combinatorial concentric-sphere flowers and inward Markov contractions on
locally finite connected Gromov hyperbolic simple graphs `X : SimpleGraph V`. Starting from a
unified positive integer hyperbolicity constant `δ ≥ 1` witnessing both Gromov four-point
hyperbolicity of `X.WithGraphDist` and combinatorial `δ`-Rips slimness of geodesic triangles
(`SimpleGraph.exists_rips_and_gromov_nat`), we prove:

1. **Closed vertex balls and quasi-transitive volume bounds (`SimpleGraph.closedVertBall`,
   `SimpleGraph.exists_card_closedVertBall_le_of_isQuasiTransitive`)**: finite closed metric balls
   in `V`, automorphism equivariance, and uniform cardinality bounds under `X.IsQuasiTransitive`.
2. **Symmetric tripod centers and concentric geodesic pinching
   (`SimpleGraph.IsRipsHyperbolicWith.exists_tripod_center`,
   `SimpleGraph.dist_sphereSlice_le_four_mul`)**: existence of a symmetric `2δ`-center `m` for any
   vertex triple `(a, b, c)`, and `4δ`-pinching on `SimpleGraph.sphereSlice X r u ·` whenever the
   integer Gromov product at `u` is at least `r`.
3. **Stage-1 sphere flowers and inward flow (`SimpleGraph.sphereFlower`,
   `SimpleGraph.sphereFlow`)**: `Aut(X)`-equivariant rational probability $0$-chains on
   `S(u, k_stop * (30 * δ))` staying within `8δ` of `[u, a]` and satisfying exponential
   left-basepoint contraction
   `zeroChainL1Norm (sphereFlow X δ k_stop u a - sphereFlow X δ k_stop u c) ≤
   2 * (1 - (M₁ : ℝ)⁻¹) ^ (M - 1 - k_stop)` whenever `2 * M * (30 * δ) + X.dist a c ≤
   X.dist u a + X.dist u c` (`SimpleGraph.zeroChainL1Norm_sphereFlow_sub_le`).

## Main declarations

- `SimpleGraph.exists_rips_and_gromov_nat`, `SimpleGraph.nat_gromov_four_point`,
  `SimpleGraph.IsRipsHyperbolicWith.exists_tripod_center`: unified integer Gromov/Rips
  hyperbolicity, integer Gromov-product ultrametric inequality, and symmetric tripod centers.
- `SimpleGraph.closedVertBall`, `SimpleGraph.mem_closedVertBall_iff`,
  `SimpleGraph.Iso.map_closedVertBall`,
  `SimpleGraph.exists_card_closedVertBall_le_of_isQuasiTransitive`: finite vertex balls and
  quasi-transitive cardinality bounds.
- `SimpleGraph.sphereSlice`, `SimpleGraph.sphereFlower`, `SimpleGraph.dist_sphereSlice_le_four_mul`,
  `SimpleGraph.sphereFlower_nonempty`, `SimpleGraph.card_sphereFlower_le`: geodesic sphere slices,
  `4δ`-thickened sphere flowers, pinching, and uniform cardinality bounds.
- `SimpleGraph.sphereFlow`, `SimpleGraph.sphereFlow_nonneg`,
  `SimpleGraph.zeroChainAugmentation_sphereFlow`, `SimpleGraph.zeroChainL1Norm_sphereFlow`,
  `SimpleGraph.Iso.mapZeroChain_sphereFlow`, `SimpleGraph.mem_support_sphereFlow_dist_and_slice`,
  `SimpleGraph.zeroChainL1Norm_sphereFlow_sub_le`: Stage-1 inward Markov flow and exponential
  contraction in the far basepoint.
-/

public section

namespace SimpleGraph

/-! ### 1. Unified Integer Hyperbolicity, Vertex Balls, and Symmetric Tripod Centers -/

section HyperbolicFoundations

variable {V : Type*}

/-- On any connected simple graph `X` whose `WithGraphDist` metric space is Gromov hyperbolic,
there exists a positive integer `δ : ℕ` (`1 ≤ δ`) simultaneously witnessing
`Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist` and `X.IsRipsHyperbolicWith δ`. -/
theorem exists_rips_and_gromov_nat (X : SimpleGraph V) [hconn : Fact X.Connected]
    [Metric.IsGromovHyperbolic X.WithGraphDist] :
    ∃ δ : ℕ, 1 ≤ δ ∧
      Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist ∧
      X.IsRipsHyperbolicWith δ := by
  obtain ⟨δ₀, hδ₀⟩ := (Metric.isGromovHyperbolic_iff X.WithGraphDist).mp inferInstance
  let MS : MetricSpace V := hconn.out.metricSpace
  have hiso : @Isometry V X.WithGraphDist MS.toPseudoEMetricSpace
      instMetricSpaceWithGraphDist.toPseudoEMetricSpace WithGraphDist.ofVert :=
    @Isometry.of_dist_eq V X.WithGraphDist MS.toPseudoMetricSpace
      instMetricSpaceWithGraphDist.toPseudoMetricSpace WithGraphDist.ofVert fun u v ↦ by
      rw [dist_withGraphDist, realDist_def, hconn.out.metricSpace_dist_eq]
  have hGromV : @Metric.IsGromovHyperbolicWith δ₀ V MS.toPseudoMetricSpace :=
    @Isometry.isGromovHyperbolicWith δ₀ V X.WithGraphDist MS.toPseudoMetricSpace
      instMetricSpaceWithGraphDist.toPseudoMetricSpace WithGraphDist.ofVert hiso hδ₀
  have hRips₀ : X.IsRipsHyperbolicWith ⌊4 * δ₀⌋₊ :=
    hconn.out.isRipsHyperbolicWith_of_isGromovHyperbolicWith hGromV
  let δ : ℕ := max (⌈δ₀⌉₊ + 1) ⌊4 * δ₀⌋₊
  have h1 : 1 ≤ δ := Nat.le_trans (Nat.le_add_left 1 ⌈δ₀⌉₊) (le_max_left _ _)
  have hδ_ge : δ₀ ≤ (δ : ℝ) :=
    (Nat.le_ceil δ₀).trans (Nat.cast_le.mpr
      ((Nat.le_succ ⌈δ₀⌉₊).trans (le_max_left _ _)))
  exact ⟨δ, h1, hδ₀.mono hδ_ge, hRips₀.mono (le_max_right _ _)⟩

/-- Integer Gromov-product ultrametric inequality on `X.dist`: if `X.WithGraphDist` is `δ`-Gromov
hyperbolic (`δ : ℕ`), `2 * K + X.dist x y ≤ X.dist u x + X.dist u y`, and
`2 * K + X.dist y z ≤ X.dist u y + X.dist u z`, then
`2 * K + X.dist x z ≤ X.dist u x + X.dist u z + 2 * δ`. -/
theorem nat_gromov_four_point {X : SimpleGraph V} [Fact X.Connected] {δ : ℕ}
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {u x y z : V} {K : ℕ}
    (hxy : 2 * K + X.dist x y ≤ X.dist u x + X.dist u y)
    (hyz : 2 * K + X.dist y z ≤ X.dist u y + X.dist u z) :
    2 * K + X.dist x z ≤ X.dist u x + X.dist u z + 2 * δ := by
  have hxy_r : 2 * (K : ℝ) + (X.dist x y : ℝ) ≤ (X.dist u x : ℝ) + (X.dist u y : ℝ) := by
    exact_mod_cast hxy
  have hyz_r : 2 * (K : ℝ) + (X.dist y z : ℝ) ≤ (X.dist u y : ℝ) + (X.dist u z : ℝ) := by
    exact_mod_cast hyz
  have hgp_xy := Metric.gromovProduct_eq (X := X.WithGraphDist) (.ofVert u) (.ofVert x) (.ofVert y)
  have hgp_yz := Metric.gromovProduct_eq (X := X.WithGraphDist) (.ofVert u) (.ofVert y) (.ofVert z)
  have hgp_xz := Metric.gromovProduct_eq (X := X.WithGraphDist) (.ofVert u) (.ofVert x) (.ofVert z)
  simp only [dist_withGraphDist, realDist_def] at hgp_xy hgp_yz hgp_xz
  have hstep := hGrom.le_gromovProduct (.ofVert u) (.ofVert x) (.ofVert y) (.ofVert z)
  have hmin : (K : ℝ) ≤ min (Metric.gromovProduct (X := X.WithGraphDist) (.ofVert u) (.ofVert x)
      (.ofVert y))
      (Metric.gromovProduct (X := X.WithGraphDist) (.ofVert u) (.ofVert y) (.ofVert z)) :=
    le_min (by linarith) (by linarith)
  have hreal : 2 * (K : ℝ) + (X.dist x z : ℝ) ≤
      (X.dist u x : ℝ) + (X.dist u z : ℝ) + 2 * (δ : ℝ) := by
    linarith
  exact_mod_cast hreal

private lemma exists_transition_index {P : ℕ → Prop} :
    ∀ {n : ℕ}, P 0 → ¬ P n → ∃ i < n, P i ∧ ¬ P (i + 1)
  | 0, h0, hn => (hn h0).elim
  | n + 1, h0, hn1 => by
    by_cases hn : P n
    · exact ⟨n, Nat.lt_succ_self n, hn, hn1⟩
    · obtain ⟨i, hi, hpi, hpi1⟩ := exists_transition_index h0 hn
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi, hpi1⟩

/-- **Symmetric Tripod Center Lemma**: in a `δ`-Rips hyperbolic graph (`1 ≤ δ`), every triple of
vertices `(a, b, c)` admits a vertex `m : V` lying within distance `2 * δ` of each of the three
geodesic intervals `[a, c]`, `[a, b]`, and `[b, c]`, and satisfying the three approximate tree
equalities `X.dist x m + X.dist m y ≤ X.dist x y + 4 * δ` for `(x, y) ∈ {(a, b), (b, c), (c, a)}`.
-/
theorem IsRipsHyperbolicWith.exists_tripod_center {X : SimpleGraph V} {δ : ℕ}
    (hrips : X.IsRipsHyperbolicWith δ) (hδ : 1 ≤ δ) (a b c : V) :
    ∃ m : V,
      (∃ p ∈ X.geodesicInterval a c, X.dist m p ≤ 2 * δ) ∧
      (∃ p ∈ X.geodesicInterval a b, X.dist m p ≤ 2 * δ) ∧
      (∃ p ∈ X.geodesicInterval b c, X.dist m p ≤ 2 * δ) ∧
      X.dist a m + X.dist m b ≤ X.dist a b + 4 * δ ∧
      X.dist b m + X.dist m c ≤ X.dist b c + 4 * δ ∧
      X.dist c m + X.dist m a ≤ X.dist c a + 4 * δ := by
  classical
  have hconn : X.Connected := hrips.connected
  let γac := hconn.geodesicWalk a c
  let γab := hconn.geodesicWalk a b
  let γbc := hconn.geodesicWalk b c
  have hac_geo : γac.IsGeodesic := hconn.isGeodesic_geodesicWalk a c
  have hab_geo : γab.IsGeodesic := hconn.isGeodesic_geodesicWalk a b
  have hbc_geo : γbc.IsGeodesic := hconn.isGeodesic_geodesicWalk b c
  let P : ℕ → Prop := fun i ↦ ∃ u ∈ γab.support, X.dist (γac.getVert i) u ≤ δ
  have hP0 : P 0 := ⟨a, γab.start_mem_support, by simp⟩
  have hintervals : ∃ m : V,
      (∃ p ∈ X.geodesicInterval a c, X.dist m p ≤ 2 * δ) ∧
      (∃ p ∈ X.geodesicInterval a b, X.dist m p ≤ 2 * δ) ∧
      (∃ p ∈ X.geodesicInterval b c, X.dist m p ≤ 2 * δ) := by
    by_cases hPlen : P γac.length
    · obtain ⟨u, hu, hdu⟩ := hPlen
      rw [Walk.getVert_length] at hdu
      refine ⟨c, ⟨c, X.right_mem_geodesicInterval a c, by simp⟩,
        ⟨u, mem_geodesicInterval_of_mem_support_of_length_eq_dist
          (hconn.geodesicWalk_length a b) hu, by omega⟩,
        ⟨c, X.right_mem_geodesicInterval b c, by simp⟩⟩
    · obtain ⟨i, hi_lt, hPi, hnotPi1⟩ := exists_transition_index hP0 hPlen
      let m := γac.getVert i
      obtain ⟨u, hu, hdu⟩ := hPi
      have hm_ac : m ∈ X.geodesicInterval a c :=
        mem_geodesicInterval_of_mem_support_of_length_eq_dist
          (hconn.geodesicWalk_length a c) (γac.getVert_mem_support i)
      obtain ⟨v, hv_or, hdv⟩ := hrips.2 hac_geo hab_geo (hconn.isGeodesic_geodesicWalk b c)
        (γac.getVert (i + 1)) (γac.getVert_mem_support (i + 1))
      rcases hv_or with hv_ab | hv_bc
      · exact (hnotPi1 ⟨v, hv_ab, hdv⟩).elim
      · have hadj : X.Adj m (γac.getVert (i + 1)) := γac.adj_getVert_succ hi_lt
        have hmu : X.dist m u ≤ δ := hdu
        have hdmv : X.dist m v ≤ 2 * δ := by
          have htri := hconn.dist_triangle (u := m) (v := γac.getVert (i + 1)) (w := v)
          rw [dist_eq_one_iff_adj.mpr hadj] at htri
          omega
        refine ⟨m, ⟨m, hm_ac, by simp⟩,
          ⟨u, mem_geodesicInterval_of_mem_support_of_length_eq_dist
            (hconn.geodesicWalk_length a b) hu, by omega⟩,
          ⟨v, mem_geodesicInterval_of_mem_support_of_length_eq_dist
            (hconn.geodesicWalk_length b c) hv_bc, hdmv⟩⟩
  obtain ⟨m, ⟨pac, hpac, hdac⟩, ⟨pab, hpab, hdab⟩, ⟨pbc, hpbc, hdbc⟩⟩ := hintervals
  have hsum_ab : X.dist a m + X.dist m b ≤ X.dist a b + 4 * δ := by
    have h1 := hconn.dist_triangle (u := a) (v := pab) (w := m)
    have h2 := hconn.dist_triangle (u := m) (v := pab) (w := b)
    rw [SimpleGraph.dist_comm (u := pab) (v := m)] at h1
    have hp := (X.mem_geodesicInterval_iff).mp hpab
    omega
  have hsum_bc : X.dist b m + X.dist m c ≤ X.dist b c + 4 * δ := by
    have h1 := hconn.dist_triangle (u := b) (v := pbc) (w := m)
    have h2 := hconn.dist_triangle (u := m) (v := pbc) (w := c)
    rw [SimpleGraph.dist_comm (u := pbc) (v := m)] at h1
    have hp := (X.mem_geodesicInterval_iff).mp hpbc
    omega
  have hsum_ca : X.dist c m + X.dist m a ≤ X.dist c a + 4 * δ := by
    have h1 := hconn.dist_triangle (u := a) (v := pac) (w := m)
    have h2 := hconn.dist_triangle (u := m) (v := pac) (w := c)
    rw [SimpleGraph.dist_comm (u := pac) (v := m)] at h1
    rw [SimpleGraph.dist_comm (u := c) (v := m), SimpleGraph.dist_comm (u := m) (v := a),
      SimpleGraph.dist_comm (u := c) (v := a)]
    have hp := (X.mem_geodesicInterval_iff).mp hpac
    omega
  exact ⟨m, ⟨pac, hpac, hdac⟩, ⟨pab, hpab, hdab⟩, ⟨pbc, hpbc, hdbc⟩, hsum_ab, hsum_bc, hsum_ca⟩

/-- Finite closed vertex ball `{ v : V | X.dist x v ≤ r }` on a locally finite connected graph `X`.
-/
noncomputable def closedVertBall (X : SimpleGraph V) [LocallyFinite X] [hconn : Fact X.Connected]
    (r : ℕ) (x : V) : Finset V :=
  (hconn.out.finite_dist_le x r).toFinset

lemma closedVertBall_def (X : SimpleGraph V) [LocallyFinite X] [hconn : Fact X.Connected]
    (r : ℕ) (x : V) :
    closedVertBall X r x = (hconn.out.finite_dist_le x r).toFinset := by rfl

@[simp] theorem mem_closedVertBall_iff {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {r : ℕ} {x v : V} :
    v ∈ closedVertBall X r x ↔ X.dist x v ≤ r := by
  rw [closedVertBall_def, Set.Finite.mem_toFinset]
  rfl

/-- Every vertex belongs to its own closed vertex ball `closedVertBall X r x`. -/
theorem self_mem_closedVertBall (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (r : ℕ) (x : V) :
    x ∈ closedVertBall X r x := by
  rw [mem_closedVertBall_iff, SimpleGraph.dist_self]
  exact Nat.zero_le r

/-- Every closed vertex ball `closedVertBall X r x` is nonempty. -/
theorem closedVertBall_nonempty (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (r : ℕ) (x : V) :
    (closedVertBall X r x).Nonempty :=
  ⟨x, self_mem_closedVertBall X r x⟩

/-- Graph automorphisms preserve `closedVertBall X r` via `Finset.map`. -/
theorem Iso.map_closedVertBall {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    (f : X ≃g X) (r : ℕ) (x : V) :
    (closedVertBall X r x).map f.toEquiv.toEmbedding = closedVertBall X r (f x) := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_closedVertBall_iff]
  refine ⟨?_, fun hw ↦ ⟨f.symm w, ?_, f.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    change X.dist (f x) (f v) ≤ r
    rwa [f.dist_eq]
  · have h := f.symm.dist_eq (f x) w
    rw [f.symm_apply_apply] at h
    omega

/-- On a locally finite connected quasi-transitive graph `X`, closed vertex balls of any fixed
radius `r` have uniformly bounded positive cardinality. -/
theorem exists_card_closedVertBall_le_of_isQuasiTransitive (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] (hqt : X.IsQuasiTransitive) (r : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x : V, (closedVertBall X r x).card ≤ M := by
  classical
  let Q := MulAction.orbitRel.Quotient (X ≃g X) V
  have hfinQ : Finite Q := hqt
  let _ : Fintype Q := Fintype.ofFinite Q
  let M : ℕ := max 1 (Finset.univ.sup fun q : Q ↦ (closedVertBall X r q.out).card)
  refine ⟨M, le_max_left _ _, fun x ↦ ?_⟩
  let qx : Q := Quotient.mk _ x
  obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq qx)
  have hfx : f x = qx.out := hf
  have hcard : (closedVertBall X r x).card = (closedVertBall X r qx.out).card := by
    rw [← hfx, ← Iso.map_closedVertBall f r x, Finset.card_map]
  rw [hcard]
  exact (Finset.le_sup (f := fun q : Q ↦ (closedVertBall X r q.out).card)
    (Finset.mem_univ qx)).trans (le_max_right _ _)

end HyperbolicFoundations

/-! ### 2. Geodesic Sphere Slices, Pinching, and Stage-1 Sphere Flowers -/

section SphereFlowers

variable {V : Type*}

/-- Geodesic sphere slice `[u, z] ∩ S(u, r)` as a `Finset V`. -/
noncomputable def sphereSlice (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (r : ℕ) (u z : V) : Finset V := by
  classical
  exact (closedVertBall X r u).filter fun p ↦ X.dist u p = r ∧ p ∈ X.geodesicInterval u z

@[simp] theorem mem_sphereSlice_iff {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {r : ℕ} {u z p : V} :
    p ∈ sphereSlice X r u z ↔ X.dist u p = r ∧ p ∈ X.geodesicInterval u z := by
  unfold sphereSlice
  simp only [Finset.mem_filter, mem_closedVertBall_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.le, h⟩⟩

/-- When `r ≤ X.dist u z`, `sphereSlice X r u z` is nonempty. -/
theorem sphereSlice_nonempty (X : SimpleGraph V) [LocallyFinite X] [hconn : Fact X.Connected]
    {r : ℕ} {u z : V} (hr : r ≤ X.dist u z) :
    (sphereSlice X r u z).Nonempty := by
  let γ := hconn.out.geodesicWalk u z
  have hr_len : r ≤ γ.length := by
    rwa [hconn.out.geodesicWalk_length]
  refine ⟨γ.getVert r, mem_sphereSlice_iff.mpr ⟨?_, ?_⟩⟩
  · simpa using (hconn.out.isGeodesic_geodesicWalk u z).dist_getVert (Nat.zero_le r) hr_len
  · exact mem_geodesicInterval_of_mem_support_of_length_eq_dist
      (hconn.out.geodesicWalk_length u z) (γ.getVert_mem_support r)

/-- Automorphism equivariance of `SimpleGraph.sphereSlice`. -/
theorem Iso.map_sphereSlice {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    (f : X ≃g X) (r : ℕ) (u z : V) :
    (sphereSlice X r u z).map f.toEquiv.toEmbedding = sphereSlice X r (f u) (f z) := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_sphereSlice_iff, mem_geodesicInterval_iff]
  refine ⟨?_, fun ⟨hd, hgeo⟩ ↦ ⟨f.symm w, ⟨?_, ?_⟩, f.apply_symm_apply w⟩⟩
  · rintro ⟨p, ⟨hd, hgeo⟩, rfl⟩
    change X.dist (f u) (f p) = r ∧ X.dist (f u) (f p) + X.dist (f p) (f z) = X.dist (f u) (f z)
    rw [f.dist_eq, f.dist_eq, f.dist_eq]
    exact ⟨hd, hgeo⟩
  · have h := f.symm.dist_eq (f u) w
    rw [f.symm_apply_apply] at h
    omega
  · have h1 := f.symm.dist_eq (f u) w
    have h2 := f.symm.dist_eq w (f z)
    have h3 := f.symm.dist_eq (f u) (f z)
    rw [f.symm_apply_apply] at h1 h3
    rw [f.symm_apply_apply] at h2 h3
    omega

/-- **Concentric Geodesic Pinching Lemma**: if `X.WithGraphDist` is `δ`-Gromov hyperbolic and
`2 * r + X.dist z₁ z₂ ≤ X.dist u z₁ + X.dist u z₂`, then any `p₁ ∈ sphereSlice X r u z₁` and
`p₂ ∈ sphereSlice X r u z₂` satisfy `X.dist p₁ p₂ ≤ 4 * δ`. -/
theorem dist_sphereSlice_le_four_mul {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ r : ℕ}
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {u z₁ z₂ p₁ p₂ : V} (hp₁ : p₁ ∈ sphereSlice X r u z₁) (hp₂ : p₂ ∈ sphereSlice X r u z₂)
    (hz : 2 * r + X.dist z₁ z₂ ≤ X.dist u z₁ + X.dist u z₂) :
    X.dist p₁ p₂ ≤ 4 * δ := by
  obtain ⟨hd₁, hgeo₁⟩ := mem_sphereSlice_iff.mp hp₁
  obtain ⟨hd₂, hgeo₂⟩ := mem_sphereSlice_iff.mp hp₂
  rw [X.mem_geodesicInterval_iff] at hgeo₁ hgeo₂
  by_cases hδr : δ ≤ r
  · have hstep₁ := nat_gromov_four_point hGrom (u := u) (x := p₁) (y := z₁) (z := z₂) (K := r)
      (by omega) hz
    have hstep₂ := nat_gromov_four_point hGrom (u := u) (x := p₁) (y := z₂) (z := p₂)
      (K := r - δ) (by omega)
      (by
        rw [SimpleGraph.dist_comm (u := z₂) (v := p₂)]
        omega)
    omega
  · have htri := hconn.out.dist_triangle (u := p₁) (v := u) (w := p₂)
    rw [SimpleGraph.dist_comm (u := p₁) (v := u)] at htri
    omega

/-- Stage-1 concentric sphere flower `sphereFlower X δ r u z`: all vertices `w ∈ S(u, r)` lying
within graph distance `4 * δ` of `sphereSlice X r u z`. -/
noncomputable def sphereFlower (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ r : ℕ) (u z : V) : Finset V := by
  classical
  exact (closedVertBall X r u).filter fun w ↦
    X.dist u w = r ∧ ∃ p ∈ sphereSlice X r u z, X.dist p w ≤ 4 * δ

@[simp] theorem mem_sphereFlower_iff {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ r : ℕ} {u z w : V} :
    w ∈ sphereFlower X δ r u z ↔
      X.dist u w = r ∧ ∃ p ∈ sphereSlice X r u z, X.dist p w ≤ 4 * δ := by
  unfold sphereFlower
  simp only [Finset.mem_filter, mem_closedVertBall_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.le, h⟩⟩

/-- Every vertex in `sphereSlice X r u z` belongs to `sphereFlower X δ r u z`. -/
theorem subset_sphereFlower_of_sphereSlice (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] (δ r : ℕ) (u z : V) :
    sphereSlice X r u z ⊆ sphereFlower X δ r u z := fun p hp ↦
  mem_sphereFlower_iff.mpr ⟨(mem_sphereSlice_iff.mp hp).1, p, hp, by simp⟩

/-- When `r ≤ X.dist u z`, `sphereFlower X δ r u z` is nonempty. -/
theorem sphereFlower_nonempty (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) {r : ℕ} {u z : V} (hr : r ≤ X.dist u z) :
    (sphereFlower X δ r u z).Nonempty :=
  (sphereSlice_nonempty X hr).mono (subset_sphereFlower_of_sphereSlice X δ r u z)

/-- Automorphism equivariance of `SimpleGraph.sphereFlower`. -/
theorem Iso.map_sphereFlower {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    (f : X ≃g X) (δ r : ℕ) (u z : V) :
    (sphereFlower X δ r u z).map f.toEquiv.toEmbedding = sphereFlower X δ r (f u) (f z) := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_sphereFlower_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, ⟨hdv, p, hp, hdpv⟩, rfl⟩
    refine ⟨by simpa [f.dist_eq] using hdv, f p, ?_, by simpa [f.dist_eq] using hdpv⟩
    rw [← Iso.map_sphereSlice f r u z]
    exact Finset.mem_map.mpr ⟨p, hp, rfl⟩
  · rintro ⟨hdw, p', hp', hdp'w⟩
    rw [← Iso.map_sphereSlice f r u z, Finset.mem_map] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    refine ⟨f.symm w, ⟨?_, p, hp, ?_⟩, f.apply_symm_apply w⟩
    · have h := f.symm.dist_eq (f u) w
      rw [f.symm_apply_apply] at h
      omega
    · have h := f.symm.dist_eq (f p) w
      rw [f.symm_apply_apply] at h
      change X.dist (f p) w ≤ 4 * δ at hdp'w
      change X.dist p (f.symm w) ≤ 4 * δ
      omega

/-- Every `w ∈ sphereFlower X δ r u z` lies within `8 * δ` of every `p₀ ∈ sphereSlice X r u z`. -/
theorem dist_le_eight_mul_of_mem_sphereFlower {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ r : ℕ}
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {u z p₀ w : V} (hp₀ : p₀ ∈ sphereSlice X r u z) (hw : w ∈ sphereFlower X δ r u z) :
    X.dist p₀ w ≤ 8 * δ := by
  obtain ⟨-, p, hp, hdpw⟩ := mem_sphereFlower_iff.mp hw
  have hru : r ≤ X.dist u z := by
    obtain ⟨hd₀, hgeo₀⟩ := mem_sphereSlice_iff.mp hp₀
    rw [X.mem_geodesicInterval_iff] at hgeo₀
    omega
  have hdpp₀ : X.dist p₀ p ≤ 4 * δ :=
    dist_sphereSlice_le_four_mul hGrom hp₀ hp (by
      rw [SimpleGraph.dist_self]
      omega)
  have htri := hconn.out.dist_triangle (u := p₀) (v := p) (w := w)
  omega

/-- Uniform cardinality bound `(sphereFlower X δ r u z).card ≤ M₁` from a bound `M₁` on balls of
radius `8 * δ`. -/
theorem card_sphereFlower_le {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected] {δ r M₁ : ℕ}
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hM₁ : ∀ x : V, (closedVertBall X (8 * δ) x).card ≤ M₁) (u z : V) :
    (sphereFlower X δ r u z).card ≤ M₁ := by
  by_cases hne : (sphereSlice X r u z).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hsub : sphereFlower X δ r u z ⊆ closedVertBall X (8 * δ) p₀ := fun w hw ↦
      mem_closedVertBall_iff.mpr (dist_le_eight_mul_of_mem_sphereFlower hGrom hp₀ hw)
    exact (Finset.card_le_card hsub).trans (hM₁ p₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hempty : sphereFlower X δ r u z = ∅ := by
      ext w
      simp [hne]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le M₁

end SphereFlowers

/-! ### 3. Stage-1 Inward Sphere Flow and Exponential Left-Basepoint Stability -/

section SphereFlow

variable {V : Type*}

private noncomputable def sphereStepKernel (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] (δ k : ℕ) (u : V) : V → (V →₀ ℚ) :=
  fun z ↦ unifZeroChain (sphereFlower X δ ((k - 1) * (30 * δ)) u z)

private noncomputable def sphereRunFrom (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ k_stop : ℕ) (u : V) : ℕ → (V →₀ ℚ) → (V →₀ ℚ)
  | 0, μ => μ
  | m + 1, μ =>
    sphereRunFrom X δ k_stop u m (pushZeroChain (sphereStepKernel X δ (k_stop + m + 1) u) μ)

private lemma sphereRunFrom_sub (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ k_stop : ℕ) (u : V) :
    ∀ (m : ℕ) (μ₁ μ₂ : V →₀ ℚ),
      sphereRunFrom X δ k_stop u m (μ₁ - μ₂) =
        sphereRunFrom X δ k_stop u m μ₁ - sphereRunFrom X δ k_stop u m μ₂
  | 0, _, _ => rfl
  | m + 1, μ₁, μ₂ => by
    simp only [sphereRunFrom, map_sub]
    exact sphereRunFrom_sub X δ k_stop u m _ _

private lemma sphereRunFrom_add_steps (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ k_stop : ℕ) (u : V) (m₁ : ℕ) :
    ∀ (m₂ : ℕ) (μ : V →₀ ℚ),
      sphereRunFrom X δ k_stop u (m₁ + m₂) μ =
        sphereRunFrom X δ k_stop u m₁ (sphereRunFrom X δ (k_stop + m₁) u m₂ μ)
  | 0, μ => by simp [sphereRunFrom]
  | m₂ + 1, μ => by
    have hidx : k_stop + (m₁ + m₂) + 1 = (k_stop + m₁) + m₂ + 1 := by omega
    rw [Nat.add_succ, sphereRunFrom, hidx, sphereRunFrom_add_steps X δ k_stop u m₁ m₂]
    rfl

private lemma mapZeroChain_sphereRunFrom {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    (f : X ≃g X) (δ k_stop : ℕ) (u : V) :
    ∀ (m : ℕ) (μ : V →₀ ℚ),
      f.mapZeroChain (sphereRunFrom X δ k_stop u m μ) =
        sphereRunFrom X δ k_stop (f u) m (f.mapZeroChain μ)
  | 0, _ => rfl
  | m + 1, μ => by
    simp only [sphereRunFrom]
    rw [mapZeroChain_sphereRunFrom f δ k_stop u m]
    congr 1
    refine Iso.mapZeroChain_pushZeroChain f f (sphereStepKernel X δ (k_stop + m + 1) u)
      (sphereStepKernel X δ (k_stop + m + 1) (f u)) μ fun z _ ↦ ?_
    dsimp only [sphereStepKernel]
    rw [Iso.mapZeroChain_unifZeroChain, Iso.map_sphereFlower]

private lemma sphereStep_tube_invariant {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {k : ℕ} (hk : 1 ≤ k) {u a : V} (ha : k * (30 * δ) ≤ X.dist u a)
    {μ : V →₀ ℚ}
    (hsupp : ∀ z ∈ μ.support, X.dist u z = k * (30 * δ) ∧
      ∀ q ∈ sphereSlice X (k * (30 * δ)) u a, X.dist q z ≤ 8 * δ) :
    let μ' := pushZeroChain (sphereStepKernel X δ k u) μ
    (∀ z ∈ μ.support, 0 ≤ μ z) →
      (∀ w : V, 0 ≤ μ' w) ∧
      zeroChainAugmentation μ' = zeroChainAugmentation μ ∧
      ∀ w ∈ μ'.support, X.dist u w = (k - 1) * (30 * δ) ∧
        ∀ q' ∈ sphereSlice X ((k - 1) * (30 * δ)) u a, X.dist q' w ≤ 8 * δ := by
  intro μ' hμ_nn
  have hkmul : k * (30 * δ) = (k - 1) * (30 * δ) + 30 * δ := by
    calc k * (30 * δ) = (k - 1 + 1) * (30 * δ) := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) * (30 * δ) + 30 * δ := Nat.succ_mul (k - 1) (30 * δ)
  have hfl_ne : ∀ z ∈ μ.support, (sphereFlower X δ ((k - 1) * (30 * δ)) u z).Nonempty := by
    intro z hz
    have hdz := (hsupp z hz).1
    exact sphereFlower_nonempty X δ (by omega)
  have hnn : ∀ w : V, 0 ≤ μ' w :=
    pushZeroChain_nonneg hμ_nn (fun z _ w ↦ unifZeroChain_nonneg _ w)
  have haug : zeroChainAugmentation μ' = zeroChainAugmentation μ :=
    zeroChainAugmentation_pushZeroChain fun z hz ↦
      zeroChainAugmentation_unifZeroChain (hfl_ne z hz)
  refine ⟨hnn, haug, fun w hw ↦ ?_⟩
  obtain ⟨z, hz_mem, hw_fl⟩ := mem_support_pushZeroChain_imp hw
  have hw_mem : w ∈ sphereFlower X δ ((k - 1) * (30 * δ)) u z :=
    support_unifZeroChain_subset _ hw_fl
  obtain ⟨hdw, p, hp, hdpw⟩ := mem_sphereFlower_iff.mp hw_mem
  obtain ⟨hdz, hqz⟩ := hsupp z hz_mem
  refine ⟨hdw, fun q' hq' ↦ ?_⟩
  obtain ⟨qk, hqk⟩ := sphereSlice_nonempty X ha
  have hqk_z : X.dist qk z ≤ 8 * δ := hqz qk hqk
  obtain ⟨hd_uqk, hgeo_qk⟩ := mem_sphereSlice_iff.mp hqk
  rw [X.mem_geodesicInterval_iff] at hgeo_qk
  have hd_az : X.dist a z ≤ X.dist u a - k * (30 * δ) + 8 * δ := by
    have htri := hconn.out.dist_triangle (u := a) (v := qk) (w := z)
    rw [SimpleGraph.dist_comm (u := a) (v := qk)] at htri
    omega
  have hqp : X.dist q' p ≤ 4 * δ :=
    dist_sphereSlice_le_four_mul hGrom hq' hp (by omega)
  have htri_qw := hconn.out.dist_triangle (u := q') (v := p) (w := w)
  omega

private lemma sphereRunFrom_tube_invariant {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (k_stop : ℕ) (u a : V) :
    ∀ (m : ℕ) (μ : V →₀ ℚ),
      (k_stop + m) * (30 * δ) ≤ X.dist u a →
      (∀ z : V, 0 ≤ μ z) →
      (∀ z ∈ μ.support, X.dist u z = (k_stop + m) * (30 * δ) ∧
        ∀ q ∈ sphereSlice X ((k_stop + m) * (30 * δ)) u a, X.dist q z ≤ 8 * δ) →
      let ν := sphereRunFrom X δ k_stop u m μ
      (∀ w : V, 0 ≤ ν w) ∧
      zeroChainAugmentation ν = zeroChainAugmentation μ ∧
      ∀ w ∈ ν.support, X.dist u w = k_stop * (30 * δ) ∧
        ∀ q' ∈ sphereSlice X (k_stop * (30 * δ)) u a, X.dist q' w ≤ 8 * δ
  | 0, μ, _, hnn, hsupp => ⟨hnn, rfl, hsupp⟩
  | m + 1, μ, ha, hnn, hsupp => by
    simp only [sphereRunFrom]
    have hmul_step : (k_stop + (m + 1)) * (30 * δ) = (k_stop + m) * (30 * δ) + 30 * δ := by
      rw [← Nat.add_assoc, Nat.succ_mul]
    have hstep := sphereStep_tube_invariant hδ hGrom (k := k_stop + m + 1) (by omega)
      (by rwa [← Nat.add_assoc] at ha)
      (by rwa [← Nat.add_assoc] at hsupp)
      (fun z _ ↦ hnn z)
    obtain ⟨hnn', haug', hsupp'⟩ := hstep
    have hsub_eq : k_stop + m + 1 - 1 = k_stop + m := by omega
    rw [hsub_eq] at hsupp'
    have ih := sphereRunFrom_tube_invariant hδ hGrom k_stop u a m
      (pushZeroChain (sphereStepKernel X δ (k_stop + m + 1) u) μ) (by omega) hnn' hsupp'
    exact ⟨ih.1, ih.2.1.trans haug', ih.2.2⟩

private lemma sphereRunFrom_contract_diam {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ M₁ : ℕ} (hδ : 1 ≤ δ) (hM₁_pos : 1 ≤ M₁)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hM₁ : ∀ x : V, (closedVertBall X (8 * δ) x).card ≤ M₁)
    (k_stop : ℕ) (u : V) :
    ∀ (m : ℕ) (μ : V →₀ ℚ),
      zeroChainAugmentation μ = 0 →
      (∀ z ∈ μ.support, X.dist u z = (k_stop + m) * (30 * δ)) →
      (∀ z₁ ∈ μ.support, ∀ z₂ ∈ μ.support, X.dist z₁ z₂ ≤ 20 * δ) →
      zeroChainL1Norm (sphereRunFrom X δ k_stop u m μ) ≤
        (1 - (M₁ : ℝ)⁻¹) ^ m * zeroChainL1Norm μ
  | 0, μ, _, _, _ => by
    simp [sphereRunFrom]
  | m + 1, μ, haug, hdist, hdiam => by
    simp only [sphereRunFrom]
    by_cases hne : μ.support.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      let r : ℕ := (k_stop + m) * (30 * δ)
      have hr_succ : (k_stop + m + 1) * (30 * δ) = r + 30 * δ := Nat.succ_mul (k_stop + m) (30 * δ)
      have hr_succ' : (k_stop + (m + 1)) * (30 * δ) = r + 30 * δ := by
        rw [← Nat.add_assoc]
        exact hr_succ
      have hz₀_dist : X.dist u z₀ = r + 30 * δ := (hdist z₀ hz₀).trans hr_succ'
      obtain ⟨p₀, hp₀⟩ := sphereSlice_nonempty X (r := r) (u := u) (z := z₀) (by omega)
      let K := sphereStepKernel X δ (k_stop + m + 1) u
      have hr_eq : (k_stop + m + 1 - 1) * (30 * δ) = r := by
        have h1 : k_stop + m + 1 - 1 = k_stop + m := by omega
        rw [h1]
      have hK_aug : ∀ z ∈ μ.support, zeroChainAugmentation (K z) = 1 := fun z hz ↦ by
        dsimp only [K, sphereStepKernel]
        rw [hr_eq]
        have hdz := hdist z hz
        exact zeroChainAugmentation_unifZeroChain (sphereFlower_nonempty X δ (by omega))
      have hK_doeb : ∀ z ∈ μ.support, (M₁ : ℚ)⁻¹ ≤ K z p₀ := fun z hz ↦ by
        dsimp only [K, sphereStepKernel]
        rw [hr_eq]
        have hdz := hdist z hz
        have hdz₀z := hdiam z₀ hz₀ z hz
        obtain ⟨pz, hpz⟩ := sphereSlice_nonempty X (r := r) (u := u) (z := z) (by omega)
        have hp₀_pz : X.dist p₀ pz ≤ 4 * δ :=
          dist_sphereSlice_le_four_mul hGrom hp₀ hpz (by omega)
        have hp₀_mem : p₀ ∈ sphereFlower X δ r u z :=
          mem_sphereFlower_iff.mpr ⟨(mem_sphereSlice_iff.mp hp₀).1, pz, hpz, by
            rw [SimpleGraph.dist_comm]
            exact hp₀_pz⟩
        exact inv_le_unifZeroChain_of_mem hp₀_mem (card_sphereFlower_le hGrom hM₁ u z)
      have h1step := zeroChainL1Norm_pushZeroChain_le_one_sub haug
        (fun _ _ w ↦ unifZeroChain_nonneg _ w) hK_aug hK_doeb
      rw [Rat.cast_inv, Rat.cast_natCast] at h1step
      let μ' := pushZeroChain K μ
      have haug' : zeroChainAugmentation μ' = 0 := by
        rw [zeroChainAugmentation_pushZeroChain hK_aug, haug]
      have hdist' : ∀ w ∈ μ'.support, X.dist u w = r := fun w hw ↦ by
        obtain ⟨z, _, hw_fl⟩ := mem_support_pushZeroChain_imp hw
        dsimp only [K, sphereStepKernel] at hw_fl
        rw [hr_eq] at hw_fl
        exact (mem_sphereFlower_iff.mp (support_unifZeroChain_subset _ hw_fl)).1
      have hdiam' : ∀ w₁ ∈ μ'.support, ∀ w₂ ∈ μ'.support, X.dist w₁ w₂ ≤ 20 * δ := by
        intro w₁ hw₁ w₂ hw₂
        obtain ⟨z₁, hz₁, hw₁_fl⟩ := mem_support_pushZeroChain_imp hw₁
        obtain ⟨z₂, hz₂, hw₂_fl⟩ := mem_support_pushZeroChain_imp hw₂
        dsimp only [K, sphereStepKernel] at hw₁_fl hw₂_fl
        rw [hr_eq] at hw₁_fl hw₂_fl
        obtain ⟨-, p₁, hp₁, hdp₁⟩ := mem_sphereFlower_iff.mp (support_unifZeroChain_subset _ hw₁_fl)
        obtain ⟨-, p₂, hp₂, hdp₂⟩ := mem_sphereFlower_iff.mp (support_unifZeroChain_subset _ hw₂_fl)
        have hdz₁ := hdist z₁ hz₁
        have hdz₂ := hdist z₂ hz₂
        have hdz₁₂ := hdiam z₁ hz₁ z₂ hz₂
        have hdp₁₂ : X.dist p₁ p₂ ≤ 4 * δ :=
          dist_sphereSlice_le_four_mul hGrom hp₁ hp₂ (by omega)
        have htri₁ := hconn.out.dist_triangle (u := w₁) (v := p₁) (w := w₂)
        have htri₂ := hconn.out.dist_triangle (u := p₁) (v := p₂) (w := w₂)
        rw [SimpleGraph.dist_comm (u := w₁) (v := p₁)] at htri₁
        omega
      have ih := sphereRunFrom_contract_diam hδ hM₁_pos hGrom hM₁ k_stop u m μ' haug' hdist' hdiam'
      have hbase_nn : 0 ≤ 1 - (M₁ : ℝ)⁻¹ := by
        have hinv_le : (M₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM₁_pos)
        linarith
      calc zeroChainL1Norm (sphereRunFrom X δ k_stop u m μ')
        _ ≤ (1 - (M₁ : ℝ)⁻¹) ^ m * zeroChainL1Norm μ' := ih
        _ ≤ (1 - (M₁ : ℝ)⁻¹) ^ m * ((1 - (M₁ : ℝ)⁻¹) * zeroChainL1Norm μ) :=
            mul_le_mul_of_nonneg_left h1step (pow_nonneg hbase_nn m)
        _ = (1 - (M₁ : ℝ)⁻¹) ^ (m + 1) * zeroChainL1Norm μ := by
            rw [pow_succ]
            ring
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      subst hne
      have hzero : ∀ k : ℕ, sphereRunFrom X δ k_stop u k 0 = 0 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          simp [sphereRunFrom, ih]
      simp [hzero]

/-- **Stage-1 Concentric Sphere Flow** `sphereFlow X δ k_stop u a`: starts at the uniform
distribution on `sphereFlower X δ (k₀ * (30 * δ)) u a` (`k₀ = X.dist u a / (30 * δ)`) and steps
inward across concentric spheres around `u` down to shell `k_stop`. -/
noncomputable def sphereFlow (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ k_stop : ℕ) (u a : V) : V →₀ ℚ :=
  let k₀ : ℕ := X.dist u a / (30 * δ)
  sphereRunFrom X δ k_stop u (k₀ - k_stop)
    (unifZeroChain (sphereFlower X δ (k₀ * (30 * δ)) u a))

private lemma sphereFlow_def (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ k_stop : ℕ) (u a : V) :
    sphereFlow X δ k_stop u a =
      let k₀ : ℕ := X.dist u a / (30 * δ)
      sphereRunFrom X δ k_stop u (k₀ - k_stop)
        (unifZeroChain (sphereFlower X δ (k₀ * (30 * δ)) u a)) := rfl

private lemma sphereFlow_core_props {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {k_stop : ℕ} {u a : V} (ha : k_stop * (30 * δ) ≤ X.dist u a) :
    (∀ w : V, 0 ≤ sphereFlow X δ k_stop u a w) ∧
    zeroChainAugmentation (sphereFlow X δ k_stop u a) = 1 ∧
    ∀ w ∈ (sphereFlow X δ k_stop u a).support,
      X.dist u w = k_stop * (30 * δ) ∧
        ∀ q ∈ sphereSlice X (k_stop * (30 * δ)) u a, X.dist q w ≤ 8 * δ := by
  rw [sphereFlow_def]
  dsimp only
  let k₀ : ℕ := X.dist u a / (30 * δ)
  have hpos : 0 < 30 * δ := by omega
  have hk_le : k_stop ≤ k₀ := (Nat.le_div_iff_mul_le hpos).mpr ha
  have hk₀_mul : k₀ * (30 * δ) ≤ X.dist u a := Nat.div_mul_le_self (X.dist u a) (30 * δ)
  have hadd : k_stop + (k₀ - k_stop) = k₀ := Nat.add_sub_of_le hk_le
  let μ₀ := unifZeroChain (sphereFlower X δ (k₀ * (30 * δ)) u a)
  have hfl_ne : (sphereFlower X δ (k₀ * (30 * δ)) u a).Nonempty :=
    sphereFlower_nonempty X δ hk₀_mul
  have haug₀ : zeroChainAugmentation μ₀ = 1 := zeroChainAugmentation_unifZeroChain hfl_ne
  have hsupp₀ : ∀ z ∈ μ₀.support,
      X.dist u z = (k_stop + (k₀ - k_stop)) * (30 * δ) ∧
        ∀ q ∈ sphereSlice X ((k_stop + (k₀ - k_stop)) * (30 * δ)) u a, X.dist q z ≤ 8 * δ := by
    rw [hadd]
    intro z hz
    have hz_fl := support_unifZeroChain_subset _ hz
    exact ⟨(mem_sphereFlower_iff.mp hz_fl).1,
      fun q hq ↦ dist_le_eight_mul_of_mem_sphereFlower hGrom hq hz_fl⟩
  obtain ⟨hnn, haug, hsupp⟩ := sphereRunFrom_tube_invariant hδ hGrom k_stop u a (k₀ - k_stop) μ₀
    (by
      rw [hadd]
      exact hk₀_mul) (unifZeroChain_nonneg _) hsupp₀
  exact ⟨hnn, haug.trans haug₀, hsupp⟩

/-- Nonnegativity of `sphereFlow X δ k_stop u a`. -/
theorem sphereFlow_nonneg {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {k_stop : ℕ} {u a : V} (ha : k_stop * (30 * δ) ≤ X.dist u a) (w : V) :
    0 ≤ sphereFlow X δ k_stop u a w :=
  (sphereFlow_core_props hδ hGrom ha).1 w

/-- Unit augmentation of `sphereFlow X δ k_stop u a` when `k_stop * (30 * δ) ≤ X.dist u a`. -/
theorem zeroChainAugmentation_sphereFlow {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {k_stop : ℕ} {u a : V} (ha : k_stop * (30 * δ) ≤ X.dist u a) :
    zeroChainAugmentation (sphereFlow X δ k_stop u a) = 1 :=
  (sphereFlow_core_props hδ hGrom ha).2.1

/-- Unit $\ell^1$ norm of `sphereFlow X δ k_stop u a` when `k_stop * (30 * δ) ≤ X.dist u a`. -/
theorem zeroChainL1Norm_sphereFlow {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {k_stop : ℕ} {u a : V} (ha : k_stop * (30 * δ) ≤ X.dist u a) :
    zeroChainL1Norm (sphereFlow X δ k_stop u a) = 1 := by
  rw [zeroChainL1Norm_eq_augmentation_of_nonneg (sphereFlow_nonneg hδ hGrom ha),
    zeroChainAugmentation_sphereFlow hδ hGrom ha, Rat.cast_one]

/-- Support geometry of `sphereFlow X δ k_stop u a`: every `w ∈ support` lies at distance
`k_stop * (30 * δ)` from `u` and within `8 * δ` of `sphereSlice X (k_stop * (30 * δ)) u a`. -/
theorem mem_support_sphereFlow_dist_and_slice {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {k_stop : ℕ} {u a w : V} (ha : k_stop * (30 * δ) ≤ X.dist u a)
    (hw : w ∈ (sphereFlow X δ k_stop u a).support) :
    X.dist u w = k_stop * (30 * δ) ∧
      ∀ q ∈ sphereSlice X (k_stop * (30 * δ)) u a, X.dist q w ≤ 8 * δ :=
  (sphereFlow_core_props hδ hGrom ha).2.2 w hw

/-- Automorphism equivariance of `SimpleGraph.sphereFlow`. -/
theorem Iso.mapZeroChain_sphereFlow {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    (f : X ≃g X) (δ k_stop : ℕ) (u a : V) :
    f.mapZeroChain (sphereFlow X δ k_stop u a) = sphereFlow X δ k_stop (f u) (f a) := by
  rw [sphereFlow_def, sphereFlow_def]
  dsimp only
  rw [f.dist_eq u a, mapZeroChain_sphereRunFrom, Iso.mapZeroChain_unifZeroChain,
    Iso.map_sphereFlower]

/-- **Stage-1 Exponential Left-Basepoint Contraction**: if `k_stop + 1 ≤ M`,
`M * (30 * δ) ≤ X.dist u a`, `M * (30 * δ) ≤ X.dist u c`, and
`2 * (M * (30 * δ)) + X.dist a c ≤ X.dist u a + X.dist u c`, then
`zeroChainL1Norm (sphereFlow X δ k_stop u a - sphereFlow X δ k_stop u c) ≤
2 * (1 - (M₁ : ℝ)⁻¹) ^ (M - 1 - k_stop)`. -/
theorem zeroChainL1Norm_sphereFlow_sub_le {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ M₁ : ℕ} (hδ : 1 ≤ δ) (hM₁_pos : 1 ≤ M₁)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hM₁ : ∀ x : V, (closedVertBall X (8 * δ) x).card ≤ M₁)
    {k_stop M : ℕ} (hkM : k_stop + 1 ≤ M) {u a c : V}
    (hua : M * (30 * δ) ≤ X.dist u a) (huc : M * (30 * δ) ≤ X.dist u c)
    (hgp : 2 * (M * (30 * δ)) + X.dist a c ≤ X.dist u a + X.dist u c) :
    zeroChainL1Norm (sphereFlow X δ k_stop u a - sphereFlow X δ k_stop u c) ≤
      2 * (1 - (M₁ : ℝ)⁻¹) ^ (M - 1 - k_stop) := by
  classical
  let k_mid : ℕ := M - 1
  let m₁ : ℕ := k_mid - k_stop
  have hpos : 0 < 30 * δ := by omega
  have hk_mid_eq : k_stop + m₁ = k_mid := by omega
  have hmid_le_M : k_mid ≤ M := Nat.sub_le M 1
  have hua_mid : k_mid * (30 * δ) ≤ X.dist u a :=
    (Nat.mul_le_mul_right (30 * δ) hmid_le_M).trans hua
  have huc_mid : k_mid * (30 * δ) ≤ X.dist u c :=
    (Nat.mul_le_mul_right (30 * δ) hmid_le_M).trans huc
  have hsplit_a : sphereFlow X δ k_stop u a =
      sphereRunFrom X δ k_stop u m₁ (sphereFlow X δ k_mid u a) := by
    rw [sphereFlow_def, sphereFlow_def]
    dsimp only
    have hk_le : k_mid ≤ X.dist u a / (30 * δ) := (Nat.le_div_iff_mul_le hpos).mpr hua_mid
    have hsum : X.dist u a / (30 * δ) - k_stop = m₁ + (X.dist u a / (30 * δ) - k_mid) := by omega
    rw [hsum, sphereRunFrom_add_steps, hk_mid_eq]
  have hsplit_c : sphereFlow X δ k_stop u c =
      sphereRunFrom X δ k_stop u m₁ (sphereFlow X δ k_mid u c) := by
    rw [sphereFlow_def, sphereFlow_def]
    dsimp only
    have hk_le : k_mid ≤ X.dist u c / (30 * δ) := (Nat.le_div_iff_mul_le hpos).mpr huc_mid
    have hsum : X.dist u c / (30 * δ) - k_stop = m₁ + (X.dist u c / (30 * δ) - k_mid) := by omega
    rw [hsum, sphereRunFrom_add_steps, hk_mid_eq]
  rw [hsplit_a, hsplit_c, ← sphereRunFrom_sub]
  let ν := sphereFlow X δ k_mid u a - sphereFlow X δ k_mid u c
  have haug_ν : zeroChainAugmentation ν = 0 := by
    dsimp only [ν]
    rw [map_sub, zeroChainAugmentation_sphereFlow hδ hGrom hua_mid,
      zeroChainAugmentation_sphereFlow hδ hGrom huc_mid, sub_self]
  obtain ⟨qa, hqa⟩ := sphereSlice_nonempty X hua_mid
  obtain ⟨qc, hqc⟩ := sphereSlice_nonempty X huc_mid
  have hd_qac : X.dist qa qc ≤ 4 * δ :=
    dist_sphereSlice_le_four_mul hGrom hqa hqc (by
      have hle : 2 * (k_mid * (30 * δ)) ≤ 2 * (M * (30 * δ)) := by
        have := Nat.mul_le_mul_right (30 * δ) hmid_le_M
        omega
      omega)
  have hsupp_ν : ∀ z ∈ ν.support,
      X.dist u z = (k_stop + m₁) * (30 * δ) ∧
        (X.dist qa z ≤ 8 * δ ∨ X.dist qc z ≤ 8 * δ) := by
    intro z hz
    rw [hk_mid_eq]
    rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hza | hzc
    · obtain ⟨hd, hq⟩ := mem_support_sphereFlow_dist_and_slice hδ hGrom hua_mid hza
      exact ⟨hd, Or.inl (hq qa hqa)⟩
    · obtain ⟨hd, hq⟩ := mem_support_sphereFlow_dist_and_slice hδ hGrom huc_mid hzc
      exact ⟨hd, Or.inr (hq qc hqc)⟩
  have hdiam_ν : ∀ z₁ ∈ ν.support, ∀ z₂ ∈ ν.support, X.dist z₁ z₂ ≤ 20 * δ := by
    intro z₁ hz₁ z₂ hz₂
    rcases (hsupp_ν z₁ hz₁).2 with h1 | h1
    · rcases (hsupp_ν z₂ hz₂).2 with h2 | h2
      · have htri := hconn.out.dist_triangle (u := z₁) (v := qa) (w := z₂)
        rw [SimpleGraph.dist_comm (u := z₁) (v := qa)] at htri
        omega
      · have ht1 := hconn.out.dist_triangle (u := z₁) (v := qa) (w := z₂)
        have ht2 := hconn.out.dist_triangle (u := qa) (v := qc) (w := z₂)
        rw [SimpleGraph.dist_comm (u := z₁) (v := qa)] at ht1
        omega
    · rcases (hsupp_ν z₂ hz₂).2 with h2 | h2
      · have ht1 := hconn.out.dist_triangle (u := z₁) (v := qc) (w := z₂)
        have ht2 := hconn.out.dist_triangle (u := qc) (v := qa) (w := z₂)
        rw [SimpleGraph.dist_comm (u := z₁) (v := qc)] at ht1
        rw [SimpleGraph.dist_comm (u := qc) (v := qa)] at ht2
        omega
      · have htri := hconn.out.dist_triangle (u := z₁) (v := qc) (w := z₂)
        rw [SimpleGraph.dist_comm (u := z₁) (v := qc)] at htri
        omega
  have hcontr := sphereRunFrom_contract_diam hδ hM₁_pos hGrom hM₁ k_stop u m₁ ν haug_ν
    (fun z hz ↦ (hsupp_ν z hz).1) hdiam_ν
  have hnorm_ν : zeroChainL1Norm ν ≤ 2 := by
    dsimp only [ν]
    have hle := zeroChainL1Norm_sub_le (sphereFlow X δ k_mid u a) (sphereFlow X δ k_mid u c)
    rw [zeroChainL1Norm_sphereFlow hδ hGrom hua_mid,
      zeroChainL1Norm_sphereFlow hδ hGrom huc_mid] at hle
    linarith
  have hbase_nn : 0 ≤ (1 - (M₁ : ℝ)⁻¹) ^ m₁ :=
    pow_nonneg (by
      have hinv : (M₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM₁_pos)
      linarith) m₁
  calc zeroChainL1Norm (sphereRunFrom X δ k_stop u m₁ ν)
    _ ≤ (1 - (M₁ : ℝ)⁻¹) ^ m₁ * zeroChainL1Norm ν := hcontr
    _ ≤ (1 - (M₁ : ℝ)⁻¹) ^ m₁ * 2 := mul_le_mul_of_nonneg_left hnorm_ν hbase_nn
    _ = 2 * (1 - (M₁ : ℝ)⁻¹) ^ (M - 1 - k_stop) := by
        dsimp only [m₁, k_mid]
        ring

end SphereFlow

end SimpleGraph
