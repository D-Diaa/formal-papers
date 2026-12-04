module

public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median
public import PaperLib.Order.Betweenness.MedianAlgebra.Metric
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Metric Completion, Interval Compactness, and Roller Compactification

Roller compactification theory for finite-rank median metric spaces and combinatorial CAT(0)
square complexes inside `namespace PaperLib`, extending
`PaperLib.Order.Betweenness.MedianAlgebra.Metric`,
`PaperLib.Order.Betweenness.MedianAlgebra.Topological`, and
`PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median`:

1. **Metric completion of median metric spaces**: Extension of the uniformly continuous ternary
   median to `UniformSpace.Completion X` via
   `Completion.cPkg.prod (Completion.cPkg.prod Completion.cPkg)`, yielding
   `PaperLib.UniformSpace.Completion.instMedianAlgebra`,
   `PaperLib.UniformSpace.Completion.median_coe`,
   `PaperLib.UniformSpace.Completion.continuousMedian`,
   `PaperLib.UniformSpace.Completion.instIsMedianMetricSpace`, and rank preservation
   `PaperLib.MedianAlgebra.HasFiniteMedianRank.completion`.
2. **Compactness of intervals and Roller compactification**: Tychonoff `l¹` interval isometry
   `PaperLib.MedianAlgebra.exists_isometry_interval_piLp_one`, compactness of intervals in complete
   finite-rank median metric spaces (`PaperLib.MedianAlgebra.isCompact_interval_of_completeSpace`),
   the continuous injective embedding `PaperLib.MedianAlgebra.rollerEmbed` /
   `PaperLib.MedianAlgebra.rollerEmbedContinuousHom`, and
   `PaperLib.MedianAlgebra.RollerCompactification` with `IsMedianSubalgebra`, `IsClosed`,
   `LocallyOpenConvexMedian`, `CompactSpace`, `T2Space`, `ContinuousMedian`,
   `SecondCountableTopology`, and `IsSclocc`.
3. **Roller compactification of CAT(0) square complexes**: Canonical median algebra structure
   `PaperLib.SquareComplex.medianAlgebra` on the vertex type `V`, injective homomorphism
   `PaperLib.SquareComplex.hyperplaneEmbedMedianHom`,
   `PaperLib.SquareComplex.RollerCompactification`, `IsMedianSubalgebra`, `IsClosed`,
   `CompactSpace`, `T2Space`, `ContinuousMedian`, `LocallyOpenConvexMedian`, hyperplane
   countability `PaperLib.SquareComplex.countable_hyperplane`, and
   `PaperLib.SquareComplex.isSclocc_rollerCompactification`.

## Main declarations

- `PaperLib.UniformSpace.Completion.instMedianAlgebra`,
  `PaperLib.UniformSpace.Completion.median_coe`,
  `PaperLib.UniformSpace.Completion.continuousMedian`,
  `PaperLib.UniformSpace.Completion.instIsMedianMetricSpace`,
  `PaperLib.MedianAlgebra.HasFiniteMedianRank.completion`
- `PaperLib.MedianAlgebra.exists_isometry_interval_piLp_one`,
  `PaperLib.MedianAlgebra.isCompact_interval_of_completeSpace`,
  `PaperLib.MedianAlgebra.rollerEmbed`, `PaperLib.MedianAlgebra.rollerEmbed_injective`,
  `PaperLib.MedianAlgebra.rollerEmbedContinuousHom`,
  `PaperLib.MedianAlgebra.rollerEmbedContinuousHom_injective`,
  `PaperLib.MedianAlgebra.RollerCompactification`,
  `PaperLib.MedianAlgebra.isMedianSubalgebra_rollerCompactification`,
  `PaperLib.MedianAlgebra.isClosed_rollerCompactification`,
  `PaperLib.MedianAlgebra.continuousMedian_rollerCompactification`,
  `PaperLib.MedianAlgebra.t2Space_rollerCompactification`,
  `PaperLib.MedianAlgebra.compactSpace_rollerCompactification`,
  `PaperLib.MedianAlgebra.locallyOpenConvexMedian_rollerCompactification`,
  `PaperLib.MedianAlgebra.secondCountableTopology_rollerCompactification`,
  `PaperLib.MedianAlgebra.isSclocc_rollerCompactification`
- `PaperLib.SquareComplex.medianAlgebra`, `PaperLib.SquareComplex.hyperplaneEmbedMedianHom`,
  `PaperLib.SquareComplex.hyperplaneEmbedMedianHom_injective`,
  `PaperLib.SquareComplex.RollerCompactification`,
  `PaperLib.SquareComplex.isMedianSubalgebra_rollerCompactification`,
  `PaperLib.SquareComplex.isClosed_rollerCompactification`,
  `PaperLib.SquareComplex.compactSpace_rollerCompactification`,
  `PaperLib.SquareComplex.t2Space_rollerCompactification`,
  `PaperLib.SquareComplex.continuousMedian_rollerCompactification`,
  `PaperLib.SquareComplex.locallyOpenConvexMedian_rollerCompactification`,
  `PaperLib.SquareComplex.countable_hyperplane`,
  `PaperLib.SquareComplex.isSclocc_rollerCompactification`
- `PaperLib.nat_isMedianMetricSpace`
-/

public section

namespace PaperLib

open scoped NNReal ENNReal Topology

/-! ### Metric completion of median metric spaces -/

namespace UniformSpace.Completion

section CompletionMedian

open _root_.UniformSpace.Completion

variable {X : Type*} [MedianAlgebra X] [MetricSpace X]
  [MedianAlgebra.IsMedianMetricSpace X]

/-- Canonical `MedianAlgebra` structure on the metric completion `UniformSpace.Completion X` of
a median metric space, obtained by extending the uniformly continuous ternary `median`. -/
noncomputable instance instMedianAlgebra :
    MedianAlgebra (_root_.UniformSpace.Completion X) where
  median x y z :=
    (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend
      (fun p : X × X × X ↦
        ((median p.1 p.2.1 p.2.2 : X) : _root_.UniformSpace.Completion X)) (x, y, z)
  median_comm_right x y z := by
    let UC := _root_.UniformSpace.Completion X
    let m (a b c : UC) : UC :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend
        (fun p : X × X × X ↦ ((median p.1 p.2.1 p.2.2 : X) : UC)) (a, b, c)
    have hcont : Continuous (fun p : UC × UC × UC ↦ m p.1 p.2.1 p.2.2) :=
      @AbstractCompletion.continuous_extend (X × X × X) _
        (cPkg.prod (cPkg.prod (cPkg (α := X)))) UC _ _ _
    have hcoe (a b c : X) : m a b c = ((median a b c : X) : UC) :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend_coe
        ((uniformContinuous_coe X).comp MedianAlgebra.uniformContinuous_median) (a, b, c)
    refine induction_on₃ x y z ?_ fun a b c ↦ by
      change m a b c = m a c b
      rw [hcoe, hcoe, MedianAlgebra.median_comm_right]
    exact isClosed_eq
      (hcont.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))))
      (hcont.comp (continuous_fst.prodMk
        ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))))
  median_comm_left x y z := by
    let UC := _root_.UniformSpace.Completion X
    let m (a b c : UC) : UC :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend
        (fun p : X × X × X ↦ ((median p.1 p.2.1 p.2.2 : X) : UC)) (a, b, c)
    have hcont : Continuous (fun p : UC × UC × UC ↦ m p.1 p.2.1 p.2.2) :=
      @AbstractCompletion.continuous_extend (X × X × X) _
        (cPkg.prod (cPkg.prod (cPkg (α := X)))) UC _ _ _
    have hcoe (a b c : X) : m a b c = ((median a b c : X) : UC) :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend_coe
        ((uniformContinuous_coe X).comp MedianAlgebra.uniformContinuous_median) (a, b, c)
    refine induction_on₃ x y z ?_ fun a b c ↦ by
      change m a b c = m b a c
      rw [hcoe, hcoe, MedianAlgebra.median_comm_left]
    exact isClosed_eq
      (hcont.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))))
      (hcont.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  median_self_left x y := by
    let UC := _root_.UniformSpace.Completion X
    let m (a b c : UC) : UC :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend
        (fun p : X × X × X ↦ ((median p.1 p.2.1 p.2.2 : X) : UC)) (a, b, c)
    have hcont : Continuous (fun p : UC × UC × UC ↦ m p.1 p.2.1 p.2.2) :=
      @AbstractCompletion.continuous_extend (X × X × X) _
        (cPkg.prod (cPkg.prod (cPkg (α := X)))) UC _ _ _
    have hcoe (a b c : X) : m a b c = ((median a b c : X) : UC) :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend_coe
        ((uniformContinuous_coe X).comp MedianAlgebra.uniformContinuous_median) (a, b, c)
    refine induction_on₂ x y ?_ fun a b ↦ by
      change m a a b = a
      rw [hcoe, MedianAlgebra.median_self_left]
    exact isClosed_eq
      (hcont.comp (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)))
      continuous_fst
  median_distrib x y z u v := by
    let UC := _root_.UniformSpace.Completion X
    let m (a b c : UC) : UC :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend
        (fun p : X × X × X ↦ ((median p.1 p.2.1 p.2.2 : X) : UC)) (a, b, c)
    have hcont : Continuous (fun p : UC × UC × UC ↦ m p.1 p.2.1 p.2.2) :=
      @AbstractCompletion.continuous_extend (X × X × X) _
        (cPkg.prod (cPkg.prod (cPkg (α := X)))) UC _ _ _
    have hmc {a b c : UC → UC}
        (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
        Continuous (fun t ↦ m (a t) (b t) (c t)) :=
      hcont.comp (ha.prodMk (hb.prodMk hc))
    have hcoe (a b c : X) : m a b c = ((median a b c : X) : UC) :=
      (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend_coe
        ((uniformContinuous_coe X).comp MedianAlgebra.uniformContinuous_median) (a, b, c)
    have h5 (a b c d : X) (e : UC) :
        m (m a b c) d e = m a (m b d e) (m c d e) :=
      induction_on e (isClosed_eq
        (hmc continuous_const continuous_const continuous_id)
        (hmc continuous_const (hmc continuous_const continuous_const continuous_id)
          (hmc continuous_const continuous_const continuous_id)))
        fun e ↦ by simp only [hcoe, MedianAlgebra.median_distrib]
    have h4 (a b c : X) (d e : UC) :
        m (m a b c) d e = m a (m b d e) (m c d e) :=
      induction_on d (isClosed_eq
        (hmc continuous_const continuous_id continuous_const)
        (hmc continuous_const (hmc continuous_const continuous_id continuous_const)
          (hmc continuous_const continuous_id continuous_const)))
        fun d ↦ h5 a b c d e
    have h3 (a b : X) (c d e : UC) :
        m (m a b c) d e = m a (m b d e) (m c d e) :=
      induction_on c (isClosed_eq
        (hmc (hmc continuous_const continuous_const continuous_id)
          continuous_const continuous_const)
        (hmc continuous_const continuous_const
          (hmc continuous_id continuous_const continuous_const)))
        fun c ↦ h4 a b c d e
    have h2 (a : X) (b c d e : UC) :
        m (m a b c) d e = m a (m b d e) (m c d e) :=
      induction_on b (isClosed_eq
        (hmc (hmc continuous_const continuous_id continuous_const)
          continuous_const continuous_const)
        (hmc continuous_const (hmc continuous_id continuous_const continuous_const)
          continuous_const))
        fun b ↦ h3 a b c d e
    refine induction_on x (isClosed_eq
      (hmc (hmc continuous_id continuous_const continuous_const)
        continuous_const continuous_const)
      (hmc continuous_id continuous_const continuous_const)) fun a ↦ h2 a y z u v

/-- Coercion from a median metric space `X` into `UniformSpace.Completion X` commutes with
`median`. -/
@[simp, grind =]
theorem median_coe (x y z : X) :
    median (x : _root_.UniformSpace.Completion X) (y : _root_.UniformSpace.Completion X)
        (z : _root_.UniformSpace.Completion X) =
      ((median x y z : X) : _root_.UniformSpace.Completion X) :=
  (cPkg.prod (cPkg.prod (cPkg (α := X)))).extend_coe
    ((uniformContinuous_coe X).comp MedianAlgebra.uniformContinuous_median) (x, y, z)

/-- The metric completion of a median metric space carries a continuous median operation. -/
instance continuousMedian :
    MedianAlgebra.ContinuousMedian (_root_.UniformSpace.Completion X) :=
  ⟨@AbstractCompletion.continuous_extend (X × X × X) _
    (cPkg.prod (cPkg.prod (cPkg (α := X))))
    (_root_.UniformSpace.Completion X) _ _ _⟩

/-- The metric completion of a median metric space is a median metric space. -/
instance instIsMedianMetricSpace :
    MedianAlgebra.IsMedianMetricSpace (_root_.UniformSpace.Completion X) where
  dist_eq_add_median x y z := by
    let UC := _root_.UniformSpace.Completion X
    refine induction_on₃ x y z ?_ fun a b c ↦ by
      simp only [median_coe, _root_.UniformSpace.Completion.dist_eq]
      exact MedianAlgebra.dist_eq_add_median_left a b c
    have hfst : Continuous (fun p : UC × UC × UC ↦ p.1) := continuous_fst
    have hsnd : Continuous (fun p : UC × UC × UC ↦ p.2.1) := continuous_fst.comp continuous_snd
    have hthd : Continuous (fun p : UC × UC × UC ↦ p.2.2) := continuous_snd.comp continuous_snd
    have hmed : Continuous (fun p : UC × UC × UC ↦ median p.1 p.2.1 p.2.2) :=
      Continuous.median hfst hsnd hthd
    exact isClosed_eq (_root_.UniformSpace.Completion.continuous_dist hfst hsnd)
      ((_root_.UniformSpace.Completion.continuous_dist hfst hmed).add
        (_root_.UniformSpace.Completion.continuous_dist hmed hsnd))

end CompletionMedian

end UniformSpace.Completion

namespace MedianAlgebra

section CompletionRank

private lemma real_abs_median_sub_eq_min {a b c d : ℝ}
    (ha : a ∈ @interval ℝ DistribLattice.toMedianAlgebra c d)
    (hb : b ∈ @interval ℝ DistribLattice.toMedianAlgebra c d) :
    |@median ℝ DistribLattice.toMedianAlgebra a b c - c| = min |a - c| |b - c| := by
  rw [@DistribLattice.interval_eq_Icc ℝ _ c d, Set.mem_Icc] at ha hb
  rw [@DistribLattice.toMedianAlgebra_median ℝ _]
  rcases le_total c d with hcd | hdc <;> rcases le_total a b with hab | hba
  · rw [inf_eq_left.mpr hcd, sup_eq_right.mpr hcd] at ha hb
    simp [inf_eq_left.mpr hab, inf_eq_right.mpr hb.1, inf_eq_left.mpr ha.1,
      sup_eq_left.mpr ha.1, abs_of_nonneg (sub_nonneg.mpr ha.1),
      abs_of_nonneg (sub_nonneg.mpr hb.1), min_eq_left (sub_le_sub_right hab c)]
  · rw [inf_eq_left.mpr hcd, sup_eq_right.mpr hcd] at ha hb
    simp [inf_eq_right.mpr hba, inf_eq_right.mpr hb.1, inf_eq_left.mpr ha.1,
      sup_eq_left.mpr hb.1, abs_of_nonneg (sub_nonneg.mpr ha.1),
      abs_of_nonneg (sub_nonneg.mpr hb.1), min_eq_right (sub_le_sub_right hba c)]
  · rw [inf_eq_right.mpr hdc, sup_eq_left.mpr hdc] at ha hb
    simp [inf_eq_left.mpr hab, inf_eq_left.mpr hb.2, inf_eq_right.mpr ha.2,
      sup_eq_right.mpr hab, sup_eq_left.mpr hab, abs_of_nonpos (sub_nonpos.mpr ha.2),
      abs_of_nonpos (sub_nonpos.mpr hb.2), min_eq_right (by linarith : c - b ≤ c - a)]
  · rw [inf_eq_right.mpr hdc, sup_eq_left.mpr hdc] at ha hb
    simp [inf_eq_right.mpr hba, inf_eq_left.mpr hb.2, inf_eq_right.mpr ha.2,
      sup_eq_right.mpr hba, abs_of_nonpos (sub_nonpos.mpr ha.2),
      abs_of_nonpos (sub_nonpos.mpr hb.2), min_eq_left (by linarith : c - a ≤ c - b)]

private lemma exists_coe_dist_lt {X : Type*} [MetricSpace X] (w : UniformSpace.Completion X)
    {ε : ℝ} (hε : 0 < ε) : ∃ x : X, dist (x : UniformSpace.Completion X) w < ε := by
  have hw : w ∈ _root_.closure (Set.range ((↑) : X → UniformSpace.Completion X)) := by
    rw [UniformSpace.Completion.denseRange_coe.closure_range]; exact Set.mem_univ w
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hw ε hε
  exact ⟨x, by simpa [dist_comm] using hx⟩

/-- Finite median rank is preserved by metric completion: if `X` has median rank at most `r`,
so does `UniformSpace.Completion X`. -/
theorem HasFiniteMedianRank.completion {X : Type*} [MedianAlgebra X] [MetricSpace X]
    [IsMedianMetricSpace X] {r : ℕ} (hr : HasFiniteMedianRank X r) :
    HasFiniteMedianRank (UniformSpace.Completion X) r := by
  classical
  intro f hf
  let z₀ : Fin (r + 1) → Bool := fun _ ↦ false
  let z₁ : Fin (r + 1) → Bool := fun _ ↦ true
  let e : Fin (r + 1) → (Fin (r + 1) → Bool) := fun k j ↦ decide (j = k)
  have he_ne (k : Fin (r + 1)) : e k ≠ z₀ := fun h ↦ by
    simpa [e, z₀] using congrFun h k
  have he_mem (k : Fin (r + 1)) : f (e k) ∈ interval (f z₀) (f z₁) :=
    f.mapsTo_interval z₀ z₁ (mem_interval_iff.mpr (by ext j; simp [z₀, z₁]))
  have he_pair {k l : Fin (r + 1)} (hkl : k ≠ l) : median (e k) (e l) z₀ = z₀ := by
    ext j; simp only [Pi.median_apply, e, z₀]
    by_cases hjk : j = k
    · subst hjk; simp [hkl]
    · simp [hjk]
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (r + 1) ↦ dist (f (e k)) (f z₀))
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ dist_pos.mpr (hf.ne (he_ne k))
  let η : ℝ := δ / (8 * (r : ℝ) + 5)
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨b', hb'⟩ := exists_coe_dist_lt (f z₀) hη
  obtain ⟨d', hd'⟩ := exists_coe_dist_lt (f z₁) hη
  choose x hx using fun k : Fin (r + 1) ↦ exists_coe_dist_lt (f (e k)) hη
  let y : Fin (r + 1) → X := fun k ↦ median b' d' (x k)
  have hy_close (k : Fin (r + 1)) : dist (y k : UniformSpace.Completion X) (f (e k)) < 3 * η := by
    have hfe : median (f z₀) (f z₁) (f (e k)) = f (e k) := mem_interval_iff.mp (he_mem k)
    have hle : dist (y k : UniformSpace.Completion X) (f (e k)) ≤
        dist (b' : UniformSpace.Completion X) (f z₀) +
          dist (d' : UniformSpace.Completion X) (f z₁) +
          dist (x k : UniformSpace.Completion X) (f (e k)) := by
      simpa only [y, UniformSpace.Completion.median_coe, hfe] using
        dist_median_le_sum (b' : UniformSpace.Completion X) d' (x k) (f z₀) (f z₁) (f (e k))
    linarith [hx k]
  have hy_pair {k l : Fin (r + 1)} (hkl : k ≠ l) : dist (median (y k) (y l) b') b' < 8 * η := by
    have hmed0 : median (f (e k)) (f (e l)) (f z₀) = f z₀ := by
      rw [← f.map_median, he_pair hkl]
    have hle1 : dist (median (y k) (y l) b' : UniformSpace.Completion X) (f z₀) ≤
        dist (y k : UniformSpace.Completion X) (f (e k)) +
          dist (y l : UniformSpace.Completion X) (f (e l)) +
          dist (b' : UniformSpace.Completion X) (f z₀) := by
      simpa only [UniformSpace.Completion.median_coe, hmed0] using
        dist_median_le_sum (y k : UniformSpace.Completion X) (y l) b' (f (e k)) (f (e l)) (f z₀)
    have htri : dist ((median (y k) (y l) b' : X) : UniformSpace.Completion X)
        (b' : UniformSpace.Completion X) ≤
        dist (median (y k : UniformSpace.Completion X) (y l) b') (f z₀) +
          dist (f z₀) (b' : UniformSpace.Completion X) := by
      rw [← UniformSpace.Completion.median_coe]
      exact dist_triangle _ _ _
    rw [UniformSpace.Completion.dist_eq,
      dist_comm (f z₀) (b' : UniformSpace.Completion X)] at htri
    linarith [hy_close k, hy_close l]
  let S : Finset X := Finset.univ.image y
  have hS : (S : Set X) ⊆ interval b' d' := fun z hz ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact median_mem_interval b' d' (x k)
  obtain ⟨φ, -, hφ_dist⟩ := exists_l1_isometry_finite_subset_interval hr S hS
  let F := medianClosure (insert b' (insert d' (S : Set X)))
  let _ : IsMedianSubalgebra F := isMedianSubalgebra_medianClosure _
  let bF : F := ⟨b', subset_medianClosure _ (Set.mem_insert b' _)⟩
  let dF : F := ⟨d', subset_medianClosure _ (Set.mem_insert_of_mem b' (Set.mem_insert d' _))⟩
  let yF (k : Fin (r + 1)) : F := ⟨y k, subset_medianClosure _ (Set.mem_insert_of_mem b'
    (Set.mem_insert_of_mem d'
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem y (Finset.mem_univ k)))))⟩
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  have hyF_mem (i : Fin r) (k : Fin (r + 1)) :
      φ i (yF k) ∈ @interval ℝ DistribLattice.toMedianAlgebra (φ i bF) (φ i dF) := by
    have h1 : median bF dF (yF k) = yF k := Subtype.ext (median_mem_interval b' d' (x k))
    have h2 := congrArg (φ i) h1
    rw [(φ i).map_median] at h2
    exact h2
  have hbad_card (i : Fin r) :
      (Finset.univ.filter fun k : Fin (r + 1) ↦ 8 * η ≤ |φ i (yF k) - φ i bF|).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k hk l hl ↦ ?_
    by_contra hkl
    have h1 := (Finset.mem_filter.mp hk).2
    have h2 := (Finset.mem_filter.mp hl).2
    have hmin_ge : 8 * η ≤ min |φ i (yF k) - φ i bF| |φ i (yF l) - φ i bF| := le_min h1 h2
    have hterm : min |φ i (yF k) - φ i bF| |φ i (yF l) - φ i bF| =
        |φ i (median (yF k) (yF l) bF) - φ i bF| := by
      rw [(φ i).map_median]
      exact (real_abs_median_sub_eq_min (hyF_mem i k) (hyF_mem i l)).symm
    have hle_sum : |φ i (median (yF k) (yF l) bF) - φ i bF| ≤
        ∑ j : Fin r, |φ j (median (yF k) (yF l) bF) - φ j bF| :=
      Finset.single_le_sum (f := fun j : Fin r ↦ |φ j (median (yF k) (yF l) bF) - φ j bF|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hdist_eq : ∑ j : Fin r, |φ j (median (yF k) (yF l) bF) - φ j bF| =
        dist (median (y k) (y l) b') b' := (hφ_dist (median (yF k) (yF l) bF) bF).symm
    linarith [hy_pair hkl]
  let badAll : Finset (Fin (r + 1)) :=
    Finset.univ.biUnion fun i : Fin r ↦
      Finset.univ.filter fun k : Fin (r + 1) ↦ 8 * η ≤ |φ i (yF k) - φ i bF|
  have hcard_lt : badAll.card < Fintype.card (Fin (r + 1)) := by
    calc badAll.card
        ≤ ∑ i : Fin r, (Finset.univ.filter fun k : Fin (r + 1) ↦
            8 * η ≤ |φ i (yF k) - φ i bF|).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ hbad_card i
      _ = r := by simp
      _ < Fintype.card (Fin (r + 1)) := by simp
  obtain ⟨k, hk_not⟩ : ∃ k : Fin (r + 1), k ∉ badAll := by
    by_contra hall; push Not at hall
    have heq : badAll = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hcard_lt
    exact (lt_irrefl _) hcard_lt
  have hk_coord (i : Fin r) : |φ i (yF k) - φ i bF| < 8 * η := by
    by_contra hge; push Not at hge
    exact hk_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hge⟩⟩)
  have hyk_le : dist (y k) b' ≤ (r : ℝ) * (8 * η) := by
    rw [show dist (y k) b' = ∑ i : Fin r, |φ i (yF k) - φ i bF| from hφ_dist (yF k) bF]
    calc ∑ i : Fin r, |φ i (yF k) - φ i bF|
        ≤ ∑ _ : Fin r, (8 * η) := Finset.sum_le_sum fun i _ ↦ (hk_coord i).le
      _ = (r : ℝ) * (8 * η) := by simp
  have hδ_le : δ ≤ dist (f (e k)) (f z₀) := Finset.inf'_le _ (Finset.mem_univ k)
  have htri1 : dist (f (e k)) (f z₀) ≤
      dist (f (e k)) (y k : UniformSpace.Completion X) +
        dist (y k : UniformSpace.Completion X) (b' : UniformSpace.Completion X) +
        dist (b' : UniformSpace.Completion X) (f z₀) := by
    calc dist (f (e k)) (f z₀)
        ≤ dist (f (e k)) (y k : UniformSpace.Completion X) +
            dist (y k : UniformSpace.Completion X) (f z₀) := dist_triangle _ _ _
      _ ≤ dist (f (e k)) (y k : UniformSpace.Completion X) +
            (dist (y k : UniformSpace.Completion X) (b' : UniformSpace.Completion X) +
              dist (b' : UniformSpace.Completion X) (f z₀)) := by
          gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  rw [UniformSpace.Completion.dist_eq,
    dist_comm (f (e k)) (y k : UniformSpace.Completion X)] at htri1
  have hsum_lt : (r : ℝ) * (8 * η) + 4 * η < δ := by
    have hmul : (8 * (r : ℝ) + 5) * η = δ := by dsimp only [η]; field_simp
    linarith
  linarith [hy_close k]

end CompletionRank

/-! ### Compactness of intervals and Roller compactification -/

section IntervalCompactnessAndRoller

/-- **Tychonoff `l¹` interval embedding**: every interval `interval a b` in a finite-rank median
metric space embeds isometrically via a `MedianHom` into the box
`{v | ∀ i, v i ∈ Set.Icc 0 (dist a b)}` inside `PiLp 1 (fun _ : Fin r ↦ ℝ)`. -/
theorem exists_isometry_interval_piLp_one {X : Type*} [MedianAlgebra X] [MetricSpace X]
    [IsMedianMetricSpace X] {r : ℕ} (hr : HasFiniteMedianRank X r) (a b : X) :
    let _ := @DistribLattice.toMedianAlgebra ℝ _
    ∃ φ : MedianHom (interval a b) (PiLp 1 (fun _ : Fin r ↦ ℝ)),
      Isometry φ ∧ ∀ u : interval a b, ∀ i : Fin r, φ u i ∈ Set.Icc 0 (dist a b) := by
  classical
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  let I := interval a b
  let K : Set ℝ := Set.Icc 0 (dist a b)
  have hK : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let P := Fin r → I → K
  have hP : CompactSpace P := Pi.compactSpace
  let C (S : Finset I) : Set P :=
    { g : P |
      (∀ i : Fin r, ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
        (g i (median u v w) : ℝ) = median (g i u : ℝ) (g i v : ℝ) (g i w : ℝ)) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∑ i : Fin r, |(g i u : ℝ) - (g i v : ℝ)| = dist u.1 v.1) }
  have hC_closed (S : Finset I) : IsClosed (C S) := by
    have heval (i : Fin r) (z : I) : Continuous (fun g : P ↦ (g i z : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply z).comp (continuous_apply i))
    have h1 : IsClosed { g : P | ∀ i : Fin r, ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
        (g i (median u v w) : ℝ) = median (g i u : ℝ) (g i v : ℝ) (g i w : ℝ) } := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦
        isClosed_biInter fun w _ ↦ isClosed_eq (heval i (median u v w)) ?_
      let _ := continuousMedian_of_orderTopology ℝ
      exact Continuous.median (heval i u) (heval i v) (heval i w)
    have h2 : IsClosed { g : P | ∀ u ∈ S, ∀ v ∈ S,
        ∑ i : Fin r, |(g i u : ℝ) - (g i v : ℝ)| = dist u.1 v.1 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦
        isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hC_ne (S : Finset I) : (C S).Nonempty := by
    let SX : Finset X := S.image Subtype.val
    have hSX : (SX : Set X) ⊆ interval a b := fun z hz ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact u.2
    obtain ⟨f, hf_bd, hf_dist⟩ := exists_l1_isometry_finite_subset_interval hr SX hSX
    let F := medianClosure (insert a (insert b (SX : Set X)))
    let _ : IsMedianSubalgebra F := isMedianSubalgebra_medianClosure _
    let zeroK : K := ⟨0, le_rfl, dist_nonneg⟩
    let g : P := fun i u ↦ if hu : u.1 ∈ F then ⟨f i ⟨u.1, hu⟩, hf_bd i ⟨u.1, hu⟩⟩ else zeroK
    have hu_mem {u : I} (hu : u ∈ S) : u.1 ∈ F :=
      subset_medianClosure _ (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hu))))
    refine ⟨g, fun i u hu v hv w hw ↦ ?_, fun u hu v hv ↦ ?_⟩
    · have huF := hu_mem hu; have hvF := hu_mem hv; have hwF := hu_mem hw
      have hmF : (median u v w).1 ∈ F := IsMedianSubalgebra.median_mem huF hvF hwF
      simp only [g, dite_eq_left hmF, dite_eq_left huF, dite_eq_left hvF, dite_eq_left hwF]
      exact (f i).map_median ⟨u.1, huF⟩ ⟨v.1, hvF⟩ ⟨w.1, hwF⟩
    · have huF := hu_mem hu; have hvF := hu_mem hv
      simp only [g, dite_eq_left huF, dite_eq_left hvF]
      exact (hf_dist ⟨u.1, huF⟩ ⟨v.1, hvF⟩).symm
  have hfin : ∀ t : Finset (Finset I), (Set.univ ∩ ⋂ S ∈ t, C S).Nonempty := fun t ↦ by
    obtain ⟨g, hg⟩ := hC_ne (t.biUnion id)
    refine ⟨g, trivial, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
    have hsub : S ⊆ t.biUnion id := Finset.subset_biUnion_of_mem id hS
    exact ⟨fun i u hu v hv w hw ↦ hg.1 i u (hsub hu) v (hsub hv) w (hsub hw),
      fun u hu v hv ↦ hg.2 u (hsub hu) v (hsub hv)⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.inter_iInter_nonempty C hC_closed hfin
  have hg_mem (S : Finset I) := Set.mem_iInter.mp hg S
  refine ⟨⟨fun u ↦ WithLp.toLp 1 (fun i ↦ (g i u : ℝ)), fun u v w ↦ ?_⟩,
    Isometry.of_dist_eq fun u v ↦ ?_, fun u i ↦ (g i u).2⟩
  · apply (WithLp.equiv 1 (Fin r → ℝ)).injective
    ext i
    exact (hg_mem {u, v, w}).1 i u (by simp) v (by simp) w (by simp)
  · have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    rw [PiLp.dist_eq_sum hp]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.dist_eq, Subtype.dist_eq]
    exact (hg_mem {u, v}).2 u (by simp) v (by simp)

/-- **Interval compactness**: every median interval in a complete finite-rank median metric space
is compact. -/
theorem isCompact_interval_of_completeSpace {Y : Type*} [MedianAlgebra Y] [MetricSpace Y]
    [IsMedianMetricSpace Y] [CompleteSpace Y] {r : ℕ} (hr : HasFiniteMedianRank Y r)
    (a b : Y) : IsCompact (interval a b) := by
  obtain ⟨φ, hφ_iso, hφ_bd⟩ := exists_isometry_interval_piLp_one hr a b
  have hclosed : IsClosed (interval a b) :=
    let _ := continuousMedian_of_isMedianMetricSpace (X := Y)
    isClosed_interval a b
  have hcomp_I : CompleteSpace (interval a b) :=
    completeSpace_coe_iff_isComplete.mpr hclosed.isComplete
  have hrange_closed : IsClosed (Set.range φ) := hφ_iso.isUniformInducing.isComplete_range.isClosed
  let B : Set (Fin r → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc 0 (dist a b))
  have hB_cpt : IsCompact (WithLp.toLp 1 '' B) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 1 (fun _ : Fin r ↦ ℝ))
  have hsub : Set.range φ ⊆ WithLp.toLp 1 '' B := by
    rintro _ ⟨u, rfl⟩
    exact ⟨fun i ↦ φ u i, fun i _ ↦ hφ_bd u i, rfl⟩
  have hrange_cpt : IsCompact (Set.range φ) := hB_cpt.of_isClosed_subset hrange_closed hsub
  have huniv_cpt : IsCompact (Set.univ : Set (interval a b)) := by
    rw [hφ_iso.isEmbedding.isInducing.isCompact_iff, Set.image_univ]
    exact hrange_cpt
  exact isCompact_iff_compactSpace.mpr ⟨huniv_cpt⟩

section RollerConstruction

variable (X : Type*) [MedianAlgebra X] [MetricSpace X] [IsMedianMetricSpace X]

/-- Canonical Roller embedding of a median metric space `X` into the product of all median
intervals in its metric completion `UniformSpace.Completion X`, given by
`x ↦ (p ↦ median p.1 p.2 (x : Completion X))`. -/
@[expose] noncomputable def rollerEmbed :
    MedianHom X
      (∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2) where
  toFun x p := ⟨median p.1 p.2 (x : UniformSpace.Completion X), median_mem_interval p.1 p.2 x⟩
  map_median' x y z := by
    ext p
    rw [Pi.median_apply]
    simp only [Subtype.coe_median]
    rw [← UniformSpace.Completion.median_coe]
    exact median_distrib_three p.1 p.2 x y z

lemma rollerEmbed_def :
    ⇑(rollerEmbed X) = fun x p ↦
      ⟨median p.1 p.2 (x : UniformSpace.Completion X), median_mem_interval p.1 p.2 x⟩ := rfl

@[simp, grind =]
lemma rollerEmbed_apply (x : X) (p : UniformSpace.Completion X × UniformSpace.Completion X) :
    rollerEmbed X x p =
      ⟨median p.1 p.2 (x : UniformSpace.Completion X), median_mem_interval p.1 p.2 x⟩ := rfl

/-- The canonical Roller embedding `rollerEmbed X` is injective. -/
theorem rollerEmbed_injective : Function.Injective (rollerEmbed X) := fun x y heq ↦ by
  have h := congrArg Subtype.val
    (congrFun heq ((x : UniformSpace.Completion X), (y : UniformSpace.Completion X)))
  simp only [rollerEmbed_apply, median_self_mid, median_self_right] at h
  exact UniformSpace.Completion.coe_injective _ h

/-- Continuous median homomorphism underlying `rollerEmbed X`. -/
@[expose] noncomputable def rollerEmbedContinuousHom :
    ContinuousMedianHom X
      (∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2) where
  toMedianHom := rollerEmbed X
  continuous_toFun := continuous_pi fun p ↦ Continuous.subtype_mk
    ((continuous_median_right p.1 p.2).comp (UniformSpace.Completion.continuous_coe X)) _

lemma rollerEmbedContinuousHom_def :
    ⇑(rollerEmbedContinuousHom X) = rollerEmbed X := rfl

@[simp, grind =]
lemma rollerEmbedContinuousHom_apply (x : X) :
    rollerEmbedContinuousHom X x = rollerEmbed X x := rfl

/-- `rollerEmbedContinuousHom X` is injective. -/
theorem rollerEmbedContinuousHom_injective :
    Function.Injective (rollerEmbedContinuousHom X) :=
  rollerEmbed_injective X

/-- The **Roller compactification** of a median metric space `X`, defined as the closure of the
image of `rollerEmbed X` in the product of all intervals of `UniformSpace.Completion X`. -/
@[expose] noncomputable def RollerCompactification :
    Set (∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2) :=
  _root_.closure (Set.range (rollerEmbed X))

lemma rollerCompactification_def :
    RollerCompactification X = _root_.closure (Set.range (rollerEmbed X)) := rfl

@[simp, grind =]
lemma mem_rollerCompactification_iff
    {u : ∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2} :
    u ∈ RollerCompactification X ↔ u ∈ _root_.closure (Set.range (rollerEmbed X)) := Iff.rfl

/-- `RollerCompactification X` is a median subalgebra of the product of completion intervals. -/
instance isMedianSubalgebra_rollerCompactification :
    IsMedianSubalgebra (RollerCompactification X) :=
  (IsMedianSubalgebra.range (rollerEmbed X)).closure

/-- `RollerCompactification X` is closed in the product of completion intervals. -/
theorem isClosed_rollerCompactification : IsClosed (RollerCompactification X) :=
  isClosed_closure

/-- `RollerCompactification X` carries a continuous median operation. -/
theorem continuousMedian_rollerCompactification :
    ContinuousMedian (RollerCompactification X) :=
  inferInstance

/-- `RollerCompactification X` is Hausdorff. -/
theorem t2Space_rollerCompactification : T2Space (RollerCompactification X) :=
  inferInstance

/-- For a finite-rank median metric space `X`, `RollerCompactification X` is compact. -/
theorem compactSpace_rollerCompactification {r : ℕ} (hr : HasFiniteMedianRank X r) :
    CompactSpace (RollerCompactification X) := by
  have hcpt : ∀ p : UniformSpace.Completion X × UniformSpace.Completion X,
      CompactSpace (interval p.1 p.2) := fun p ↦
    isCompact_iff_compactSpace.mp (isCompact_interval_of_completeSpace hr.completion p.1 p.2)
  have hprod : CompactSpace
      (∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2) :=
    Pi.compactSpace
  exact isCompact_iff_compactSpace.mp (isClosed_rollerCompactification X).isCompact

/-- For a finite-rank median metric space `X`, `RollerCompactification X` is locally
open-convex. -/
theorem locallyOpenConvexMedian_rollerCompactification {r : ℕ} (hr : HasFiniteMedianRank X r) :
    LocallyOpenConvexMedian (RollerCompactification X) := by
  have hloc : ∀ p : UniformSpace.Completion X × UniformSpace.Completion X,
      LocallyOpenConvexMedian (interval p.1 p.2) := fun p ↦
    locallyOpenConvexMedian_interval_of_hasFiniteMedianRank hr.completion p.1 p.2
  have hprod : LocallyOpenConvexMedian
      (∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2) :=
    Pi.instLocallyOpenConvexMedian
  exact Subtype.instLocallyOpenConvexMedian (RollerCompactification X)

private lemma rollerCompactification_coord_lipschitz
    {u : ∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2}
    (hu : u ∈ RollerCompactification X)
    (a₁ b₁ a₂ b₂ : UniformSpace.Completion X) :
    dist (u (a₁, b₁) : UniformSpace.Completion X) (u (a₂, b₂) : UniformSpace.Completion X) ≤
      dist a₁ a₂ + dist b₁ b₂ := by
  let S : Set (∀ p : UniformSpace.Completion X × UniformSpace.Completion X, interval p.1 p.2) :=
    { f | dist (f (a₁, b₁) : UniformSpace.Completion X)
        (f (a₂, b₂) : UniformSpace.Completion X) ≤ dist a₁ a₂ + dist b₁ b₂ }
  have hS_closed : IsClosed S := by
    have hcont (p : UniformSpace.Completion X × UniformSpace.Completion X) :
        Continuous (fun f : ∀ q : UniformSpace.Completion X × UniformSpace.Completion X,
          interval q.1 q.2 ↦ (f p : UniformSpace.Completion X)) :=
      continuous_subtype_val.comp (continuous_apply p)
    exact isClosed_le ((hcont (a₁, b₁)).dist (hcont (a₂, b₂))) continuous_const
  have hS_range : Set.range (rollerEmbed X) ⊆ S := by
    rintro _ ⟨x, rfl⟩
    have h := dist_median_le_sum a₁ b₁ (x : UniformSpace.Completion X) a₂ b₂ x
    rw [dist_self, add_zero] at h
    exact h
  exact closure_minimal hS_range hS_closed hu

/-- If `X` is a second-countable finite-rank median metric space, then `RollerCompactification X`
is second countable. -/
theorem secondCountableTopology_rollerCompactification {r : ℕ} (hr : HasFiniteMedianRank X r)
    [SecondCountableTopology X] :
    SecondCountableTopology (RollerCompactification X) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have hD_cnt : Countable D := hDc.to_subtype
  have hDD_cnt : Countable (D × D) := inferInstance
  let C := ∀ q : D × D,
    interval (q.1.1 : UniformSpace.Completion X) (q.2.1 : UniformSpace.Completion X)
  let res : RollerCompactification X → C := fun u q ↦ u.1 ((q.1.1 : UniformSpace.Completion X),
    (q.2.1 : UniformSpace.Completion X))
  have hres_cont : Continuous res :=
    continuous_pi fun q ↦ (continuous_apply ((q.1.1 : UniformSpace.Completion X),
      (q.2.1 : UniformSpace.Completion X))).comp continuous_subtype_val
  have hdense_D : ∀ w : UniformSpace.Completion X, ∀ ε > 0,
      ∃ d ∈ D, dist w (d : UniformSpace.Completion X) < ε := fun w ε hε ↦ by
    obtain ⟨x, hx⟩ := exists_coe_dist_lt w (half_pos hε)
    have hx_cl : x ∈ _root_.closure D := hDd.closure_eq ▸ Set.mem_univ x
    obtain ⟨d, hdD, hxd⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
    refine ⟨d, hdD, (dist_triangle w (x : UniformSpace.Completion X) d).trans_lt ?_⟩
    rw [UniformSpace.Completion.dist_eq, dist_comm w (x : UniformSpace.Completion X)]
    linarith
  have hres_inj : Function.Injective res := fun u₁ u₂ heq ↦ by
    refine Subtype.ext (funext fun p ↦ Subtype.ext ?_)
    rcases p with ⟨a, b⟩
    rw [← dist_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
    rw [zero_add]
    obtain ⟨d₁, hd₁, ha⟩ := hdense_D a (ε / 4) (by linarith)
    obtain ⟨d₂, hd₂, hb⟩ := hdense_D b (ε / 4) (by linarith)
    let q : D × D := (⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩)
    have hq_eq : (u₁.1 ((d₁ : UniformSpace.Completion X), d₂) : UniformSpace.Completion X) =
        (u₂.1 ((d₁ : UniformSpace.Completion X), d₂) : UniformSpace.Completion X) :=
      congrArg Subtype.val (congrFun heq q)
    have h1 := rollerCompactification_coord_lipschitz X u₁.2 a b d₁ d₂
    have h2 := rollerCompactification_coord_lipschitz X u₂.2 d₁ d₂ a b
    rw [dist_comm (d₁ : UniformSpace.Completion X) a,
      dist_comm (d₂ : UniformSpace.Completion X) b] at h2
    have hle : dist (u₁.1 (a, b) : UniformSpace.Completion X)
        (u₂.1 (a, b) : UniformSpace.Completion X) ≤ ε := by
      calc dist (u₁.1 (a, b) : UniformSpace.Completion X)
            (u₂.1 (a, b) : UniformSpace.Completion X)
          ≤ dist (u₁.1 (a, b) : UniformSpace.Completion X)
              (u₁.1 (d₁, d₂) : UniformSpace.Completion X) +
              dist (u₁.1 (d₁, d₂) : UniformSpace.Completion X)
              (u₂.1 (a, b) : UniformSpace.Completion X) := dist_triangle _ _ _
        _ ≤ (dist a ↑d₁ + dist b ↑d₂) + (dist a ↑d₁ + dist b ↑d₂) := by
            refine add_le_add h1 ?_
            rw [hq_eq]
            exact h2
        _ ≤ ε := by linarith
    exact hle
  have hcpt : CompactSpace (RollerCompactification X) := compactSpace_rollerCompactification X hr
  have h2nd_C : SecondCountableTopology C := by
    have : SecondCountableTopology (UniformSpace.Completion X) :=
      UniformSpace.secondCountable_of_separable (UniformSpace.Completion X)
    exact inferInstance
  exact (hres_cont.isClosedEmbedding hres_inj).isEmbedding.secondCountableTopology

/-- **Fioravanti's theorem**: the Roller compactification of any second-countable finite-rank
median metric space is a sclocc topological median algebra. -/
theorem isSclocc_rollerCompactification {r : ℕ} (hr : HasFiniteMedianRank X r)
    [SecondCountableTopology X] :
    IsSclocc (RollerCompactification X) :=
  ⟨continuousMedian_rollerCompactification X, locallyOpenConvexMedian_rollerCompactification X hr,
    compactSpace_rollerCompactification X hr, t2Space_rollerCompactification X,
    secondCountableTopology_rollerCompactification X hr⟩

end RollerConstruction

end IntervalCompactnessAndRoller

end MedianAlgebra

/-! ### Roller compactification of CAT(0) square complexes -/

namespace SquareComplex

section SquareComplexRoller

/-- Canonical `MedianAlgebra` structure on the vertex type `V` of a combinatorial CAT(0) square
complex, whose ternary `median` agrees with
`(isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median`.
Registered as `@[instance_reducible] def` so `V` carries no accidental global instance. -/
@[expose, instance_reducible]
noncomputable def medianAlgebra {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube) :
    MedianAlgebra V where
  median := (isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median
  median_comm_right := (isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median_comm_right
  median_comm_left := (isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median_comm_left
  median_self_left := (isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median_self_left
  median_distrib x y z u v := by
    obtain ⟨v₀⟩ := hSC.1.nonempty
    apply hyperplaneEmbed_injective hSC hEmb hNoSh hCube v₀
    have hmed (a b c : V) :
        X.hyperplaneEmbed v₀ ((isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median a b c) =
          MedianAlgebra.median (X.hyperplaneEmbed v₀ a) (X.hyperplaneEmbed v₀ b)
            (X.hyperplaneEmbed v₀ c) := by
      rw [hyperplaneEmbed_median hSC hEmb hNoSh hCube v₀ a b c]
      ext H
      rw [_root_.Subcube.median_apply, _root_.Bool.median3_def, Pi.median_apply,
        Bool.median_eq_or_and]
    simp only [hmed]
    exact MedianAlgebra.median_distrib _ _ _ _ _

lemma medianAlgebra_median {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (x y z : V) :
    @MedianAlgebra.median V (medianAlgebra hSC hEmb hNoSh hCube) x y z =
      (isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median x y z := rfl

/-- The hyperplane parity embedding `X.hyperplaneEmbed v₀` promoted to a `MedianHom` into the
Boolean cube `X.Hyperplane → Bool`. -/
@[expose] noncomputable def hyperplaneEmbedMedianHom {V E : Type*}
    {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube) (v₀ : V) :
    @MedianHom V (X.Hyperplane → Bool) (medianAlgebra hSC hEmb hNoSh hCube)
      Pi.instMedianAlgebra :=
  @MedianHom.mk V (X.Hyperplane → Bool) (medianAlgebra hSC hEmb hNoSh hCube) Pi.instMedianAlgebra
    (X.hyperplaneEmbed v₀) fun x y z ↦ by
      rw [medianAlgebra_median, hyperplaneEmbed_median hSC hEmb hNoSh hCube v₀ x y z]
      ext H
      rw [_root_.Subcube.median_apply, _root_.Bool.median3_def, Pi.median_apply,
        Bool.median_eq_or_and]

lemma hyperplaneEmbedMedianHom_def {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube) (v₀ : V) :
    ⇑(hyperplaneEmbedMedianHom hSC hEmb hNoSh hCube v₀) = X.hyperplaneEmbed v₀ := rfl

@[simp, grind =]
lemma hyperplaneEmbedMedianHom_apply {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube) (v₀ v : V) :
    hyperplaneEmbedMedianHom hSC hEmb hNoSh hCube v₀ v = X.hyperplaneEmbed v₀ v := rfl

/-- `SquareComplex.hyperplaneEmbedMedianHom` is injective. -/
theorem hyperplaneEmbedMedianHom_injective {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube) (v₀ : V) :
    Function.Injective (hyperplaneEmbedMedianHom hSC hEmb hNoSh hCube v₀) :=
  hyperplaneEmbed_injective hSC hEmb hNoSh hCube v₀

/-- The **Roller compactification** of a combinatorial CAT(0) square complex `X`, defined as the
closure of `Set.range (X.hyperplaneEmbed v₀)` inside the Boolean cube `X.Hyperplane → Bool`. -/
@[expose] noncomputable def RollerCompactification {V E : Type*}
    {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) : Set (X.Hyperplane → Bool) :=
  _root_.closure (Set.range (hyperplaneEmbedMedianHom hSC hEmb hNoSh hCube v₀))

lemma rollerCompactification_def {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) :
    RollerCompactification hSC hEmb hNoSh hCube v₀ =
      _root_.closure (Set.range (X.hyperplaneEmbed v₀)) := rfl

@[simp, grind =]
lemma mem_rollerCompactification_iff {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) {u : X.Hyperplane → Bool} :
    u ∈ RollerCompactification hSC hEmb hNoSh hCube v₀ ↔
      u ∈ _root_.closure (Set.range (X.hyperplaneEmbed v₀)) := Iff.rfl

/-- The Roller compactification of a CAT(0) square complex is a median subalgebra of
`X.Hyperplane → Bool`. -/
instance isMedianSubalgebra_rollerCompactification {V E : Type*}
    {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) :
    IsMedianSubalgebra (RollerCompactification hSC hEmb hNoSh hCube v₀) :=
  let _ := medianAlgebra hSC hEmb hNoSh hCube
  (IsMedianSubalgebra.range (hyperplaneEmbedMedianHom hSC hEmb hNoSh hCube v₀)).closure

/-- `SquareComplex.RollerCompactification` is closed in `X.Hyperplane → Bool`. -/
theorem isClosed_rollerCompactification {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) :
    IsClosed (RollerCompactification hSC hEmb hNoSh hCube v₀) :=
  isClosed_closure

/-- `SquareComplex.RollerCompactification` is compact for any (possibly uncountable) vertex type
`V`. -/
theorem compactSpace_rollerCompactification {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) :
    CompactSpace (RollerCompactification hSC hEmb hNoSh hCube v₀) :=
  isCompact_iff_compactSpace.mp (isClosed_rollerCompactification hSC hEmb hNoSh hCube v₀).isCompact

/-- `SquareComplex.RollerCompactification` is Hausdorff. -/
theorem t2Space_rollerCompactification {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) :
    T2Space (RollerCompactification hSC hEmb hNoSh hCube v₀) :=
  inferInstance

/-- `SquareComplex.RollerCompactification` carries a continuous median operation. -/
theorem continuousMedian_rollerCompactification {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) :
    MedianAlgebra.ContinuousMedian (RollerCompactification hSC hEmb hNoSh hCube v₀) :=
  inferInstance

/-- `SquareComplex.RollerCompactification` is locally open-convex for any vertex type `V`. -/
theorem locallyOpenConvexMedian_rollerCompactification {V E : Type*}
    {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) :
    MedianAlgebra.LocallyOpenConvexMedian (RollerCompactification hSC hEmb hNoSh hCube v₀) :=
  inferInstance

/-- A square complex on a countable vertex type has countably many hyperplanes. -/
theorem countable_hyperplane {V E : Type*} (X : PaperLib.SquareComplex V E) [Countable V] :
    Countable X.Hyperplane := by
  have hE : Countable E :=
    Function.Injective.countable (f := fun e : E ↦ (X.src e, X.tgt e))
      fun _ _ h ↦ X.eq_of_src_tgt (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Function.Surjective.countable (f := X.hyperplaneOf) Quot.mk_surjective

/-- The Roller compactification of a CAT(0) square complex with countably many vertices is a
sclocc topological median algebra. -/
theorem isSclocc_rollerCompactification {V E : Type*} {X : PaperLib.SquareComplex V E}
    (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) [Countable V] :
    MedianAlgebra.IsSclocc (RollerCompactification hSC hEmb hNoSh hCube v₀) := by
  have _ : Countable X.Hyperplane := countable_hyperplane X
  exact (MedianAlgebra.isSclocc_pi_bool X.Hyperplane).closedSubalgebra
    (RollerCompactification hSC hEmb hNoSh hCube v₀)
    (isClosed_rollerCompactification hSC hEmb hNoSh hCube v₀)

end SquareComplexRoller

end SquareComplex

/-! ### Nontrivial and boundary witnesses -/

section Witnesses

/-- Positive witness: `RollerCompactification (PiLp 1 (fun _ : Fin 2 ↦ ℝ))` is `IsSclocc`,
nonempty, and nontrivial. -/
private theorem piLp_one_fin_two_roller_witness :
    let _ := @DistribLattice.toMedianAlgebra (PiLp 1 (fun _ : Fin 2 ↦ ℝ))
      (WithLp.equiv 1 (Fin 2 → ℝ)).distribLattice
    let _ := MedianAlgebra.piLp_one_real_isMedianMetricSpace 2
    MedianAlgebra.IsSclocc (MedianAlgebra.RollerCompactification (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) ∧
      Nonempty (MedianAlgebra.RollerCompactification (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) ∧
      Nontrivial (MedianAlgebra.RollerCompactification (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) := by
  let _ := @DistribLattice.toMedianAlgebra (PiLp 1 (fun _ : Fin 2 ↦ ℝ))
    (WithLp.equiv 1 (Fin 2 → ℝ)).distribLattice
  let _ := MedianAlgebra.piLp_one_real_isMedianMetricSpace 2
  let x₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 (fun _ ↦ 0)
  let x₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 (fun _ ↦ 1)
  have hxne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
    simp [x₀, x₁] at h0
  let u₀ : MedianAlgebra.RollerCompactification (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    ⟨MedianAlgebra.rollerEmbed _ x₀, subset_closure ⟨x₀, rfl⟩⟩
  let u₁ : MedianAlgebra.RollerCompactification (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    ⟨MedianAlgebra.rollerEmbed _ x₁, subset_closure ⟨x₁, rfl⟩⟩
  have hune : u₀ ≠ u₁ := fun h ↦ hxne
    (MedianAlgebra.rollerEmbed_injective _ (congrArg Subtype.val h))
  exact ⟨MedianAlgebra.isSclocc_rollerCompactification _
      (MedianAlgebra.piLp_one_real_hasFiniteMedianRank 2), ⟨u₀⟩, ⟨u₀, u₁, hune⟩⟩

/-- Positive witness: `SquareComplex.RollerCompactification` of `cubeSquareComplex 3` based at
`fun _ ↦ false` is `IsSclocc` and `Nontrivial`. -/
private theorem cubeSquareComplex_three_roller_witness :
    let hc := PaperLib.SquareComplex.isCATZero_cubeSquareComplex 3
    let v₀ : { x : Fin 3 → Bool // x ∈ (Set.univ : Set (Fin 3 → Bool)) } :=
      ⟨fun _ ↦ false, trivial⟩
    MedianAlgebra.IsSclocc
        (SquareComplex.RollerCompactification hc.1 hc.2 hc.3 hc.4 v₀) ∧
      Nontrivial (SquareComplex.RollerCompactification hc.1 hc.2 hc.3 hc.4 v₀) := by
  let hc := PaperLib.SquareComplex.isCATZero_cubeSquareComplex 3
  let v₀ : { x : Fin 3 → Bool // x ∈ (Set.univ : Set (Fin 3 → Bool)) } :=
    ⟨fun _ ↦ false, trivial⟩
  let v₁ : { x : Fin 3 → Bool // x ∈ (Set.univ : Set (Fin 3 → Bool)) } :=
    ⟨fun _ ↦ true, trivial⟩
  have hvne : v₀ ≠ v₁ := fun h ↦ Bool.false_ne_true
    (congrFun (congrArg Subtype.val h) 0)
  let u₀ : SquareComplex.RollerCompactification hc.1 hc.2 hc.3 hc.4 v₀ :=
    ⟨(PaperLib.SquareComplex.cubeSquareComplex 3).hyperplaneEmbed v₀ v₀,
      subset_closure ⟨v₀, rfl⟩⟩
  let u₁ : SquareComplex.RollerCompactification hc.1 hc.2 hc.3 hc.4 v₀ :=
    ⟨(PaperLib.SquareComplex.cubeSquareComplex 3).hyperplaneEmbed v₀ v₁,
      subset_closure ⟨v₁, rfl⟩⟩
  have hune : u₀ ≠ u₁ := fun h ↦ hvne
    (PaperLib.SquareComplex.hyperplaneEmbed_injective hc.1 hc.2 hc.3 hc.4 v₀
      (congrArg Subtype.val h))
  exact ⟨SquareComplex.isSclocc_rollerCompactification hc.1 hc.2 hc.3 hc.4 v₀, ⟨u₀, u₁, hune⟩⟩

/-- `ℕ` with `DistribLattice.toMedianAlgebra` and the standard `Real.dist` metric is a median
metric space. -/
theorem nat_isMedianMetricSpace :
    @MedianAlgebra.IsMedianMetricSpace ℕ DistribLattice.toMedianAlgebra _ :=
  let _ := @DistribLattice.toMedianAlgebra ℕ _
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  ⟨fun x y z ↦ by
    have h := @MedianAlgebra.IsMedianMetricSpace.dist_eq_add_median ℝ
      DistribLattice.toMedianAlgebra _ MedianAlgebra.real_isMedianMetricSpace
      (x : ℝ) (y : ℝ) (z : ℝ)
    have hcast : ((@MedianAlgebra.median ℕ DistribLattice.toMedianAlgebra x y z : ℕ) : ℝ) =
        @MedianAlgebra.median ℝ DistribLattice.toMedianAlgebra (x : ℝ) (y : ℝ) (z : ℝ) := by
      simp only [DistribLattice.toMedianAlgebra_median, Nat.cast_max, Nat.cast_min]
    simpa only [Nat.dist_eq, ← Real.dist_eq, hcast] using h⟩

/-- Boundary contrast witness: `ℕ` has finite median rank `1`, is a second-countable median metric
space, and is not compact, whereas `RollerCompactification ℕ` is `IsSclocc`. -/
private theorem nat_roller_contrast_witness :
    let _ := @DistribLattice.toMedianAlgebra ℕ _
    let _ := nat_isMedianMetricSpace
    MedianAlgebra.HasFiniteMedianRank ℕ 1 ∧
      SecondCountableTopology ℕ ∧
      ¬ CompactSpace ℕ ∧
      MedianAlgebra.IsSclocc (MedianAlgebra.RollerCompactification ℕ) := by
  let _ := @DistribLattice.toMedianAlgebra ℕ _
  let _ := nat_isMedianMetricSpace
  have hrank : MedianAlgebra.HasFiniteMedianRank ℕ 1 :=
    MedianAlgebra.hasFiniteMedianRank_one_of_linearOrder ℕ
  have hncpt : ¬ CompactSpace ℕ := fun h ↦
    Set.infinite_univ (α := ℕ) ((@isCompact_univ ℕ _ h).finite_of_discrete)
  exact ⟨hrank, inferInstance, hncpt, MedianAlgebra.isSclocc_rollerCompactification ℕ hrank⟩

end Witnesses

end PaperLib

end
