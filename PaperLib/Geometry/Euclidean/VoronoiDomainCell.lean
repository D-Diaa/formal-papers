module

public import PaperLib.Geometry.Euclidean.PowerDiagram

/-!
# Domain-Restricted Lexicographic Voronoi Cells and Open-Segment Interiority

Domain-restricted lexicographic Voronoi tessellations `Metric.domainVoronoiCell Ω s i` on general
pseudometric spaces and real inner product spaces under standard Lean axioms:

* **Pseudometric partition & infimal distance**: `Metric.domainVoronoiCell` defined as
  `Ω ∩ Metric.lexLaguerreCell s 0 i`, with `_def` / `@[simp, grind =]` membership characterizations,
  pairwise disjointness, partition of `Ω` for `N ≥ 1`, Borel measurability, pointwise squared
  distance optimality, and index-swapping identification with closed Voronoi domain cells
  `Ω ∩ Metric.powerCell s 0 i`.
* **Inner-product convexity & open-segment separation**: strict Voronoi separation along open
  segments `EuclideanGeometry.dist_lt_of_mem_openSegment_voronoi`, bisector half-space
  representation `Metric.domainVoronoiCell_eq_inter_bisectorHalfSpace`, convexity
  `Metric.convex_domainVoronoiCell`, and open-segment interiority
  `Metric.openSegment_subset_interior_domainVoronoiCell`.
* **Concrete one-dimensional interval cells**: exact midpoint characterization on `Set.Ioo 0 2`.

## Main declarations

* `Metric.domainVoronoiCell`, `Metric.domainVoronoiCell_def`, `Metric.mem_domainVoronoiCell_iff`,
  `Metric.mem_domainVoronoiCell_dist_iff`
* `Metric.domainVoronoiCell_subset_domain`, `Metric.domainVoronoiCell_subset_voronoiCell`,
  `Metric.pairwise_disjoint_domainVoronoiCell`, `Metric.iUnion_domainVoronoiCell`,
  `Metric.measurableSet_domainVoronoiCell`, `Metric.dist_sq_eq_inf_of_mem_domainVoronoiCell`
* `Metric.domainVoronoiCell_zero_eq_inter_powerCell`,
  `Metric.domainVoronoiCell_swap_zero_eq_inter_powerCell`
* `EuclideanGeometry.dist_lt_of_mem_openSegment_voronoi`,
  `Metric.domainVoronoiCell_eq_inter_bisectorHalfSpace`, `Metric.convex_domainVoronoiCell`,
  `Metric.openSegment_subset_interior_domainVoronoiCell`
* `Metric.domainVoronoiCell_real_Ioo_of_midpoint`, `Metric.domainVoronoiCell_real_Ioo_zero_two`
-/

public section

open Function Set
open scoped InnerProductSpace

namespace EuclideanGeometry

/-- In any real inner product space `E`, if `‖x_star - x‖ ≤ ‖x_star - y‖`, `y ≠ x`, and
`t ∈ (0, 1)`, then `p = (1 - t) • x + t • x_star` satisfies `‖p - x‖ < ‖p - y‖`. -/
theorem dist_lt_of_mem_openSegment_voronoi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x x_star y : E} {t : ℝ}
    (hle : ‖x_star - x‖ ≤ ‖x_star - y‖) (hyx : y ≠ x) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖((1 - t) • x + t • x_star) - x‖ < ‖((1 - t) • x + t • x_star) - y‖ := by
  set p : E := (1 - t) • x + t • x_star
  have hpx : p - x = t • (x_star - x) := by simp only [p]; module
  have hpy : p - y = (1 - t) • (x - y) + t • (x_star - y) := by simp only [p]; module
  have hxy_sub : x_star - x = (x_star - y) - (x - y) := by module
  have hnorm_sub : ‖x_star - x‖ ^ 2 =
      ‖x_star - y‖ ^ 2 - 2 * ⟪x_star - y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [hxy_sub, norm_sub_sq_real]
  have hinner : 2 * ⟪x - y, x_star - y⟫_ℝ =
      ‖x_star - y‖ ^ 2 + ‖x - y‖ ^ 2 - ‖x_star - x‖ ^ 2 := by
    rw [real_inner_comm]; linarith
  have hpx_sq : ‖p - x‖ ^ 2 = t ^ 2 * ‖x_star - x‖ ^ 2 := by
    rw [hpx, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
  have hpy_sq : ‖p - y‖ ^ 2 =
      (1 - t) ^ 2 * ‖x - y‖ ^ 2 + (1 - t) * t * (2 * ⟪x - y, x_star - y⟫_ℝ) +
        t ^ 2 * ‖x_star - y‖ ^ 2 := by
    rw [hpy, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
      Real.norm_of_nonneg ht.1.le, real_inner_smul_left, real_inner_smul_right]
    ring
  have hdiff_sq : ‖p - y‖ ^ 2 - ‖p - x‖ ^ 2 =
      (1 - t) * ‖x - y‖ ^ 2 + t * (‖x_star - y‖ ^ 2 - ‖x_star - x‖ ^ 2) := by
    rw [hpy_sq, hpx_sq, hinner]; ring
  have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm))
  have hterm1 : 0 < (1 - t) * ‖x - y‖ ^ 2 := mul_pos (by linarith [ht.2]) hxy_pos
  have hterm2 : 0 ≤ t * (‖x_star - y‖ ^ 2 - ‖x_star - x‖ ^ 2) :=
    mul_nonneg ht.1.le (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2))
  have hlt_sq : ‖p - x‖ ^ 2 < ‖p - y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (p - x), norm_nonneg (p - y)]

end EuclideanGeometry

namespace Metric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The domain-restricted lexicographic Voronoi cell $\Omega \cap T^{\mathrm{Lag}}_i(s, 0)$ of
index $i \in \mathrm{Fin}\,N$ for a domain $\Omega \subseteq X$ and site tuple
$s : \mathrm{Fin}\,N \to X$. -/
def domainVoronoiCell (Ω : Set X) {N : ℕ} (s : Fin N → X) (i : Fin N) : Set X :=
  Ω ∩ lexLaguerreCell s 0 i

/-- Definitional unfolding of `Metric.domainVoronoiCell`. -/
lemma domainVoronoiCell_def (Ω : Set X) {N : ℕ} (s : Fin N → X) (i : Fin N) :
    domainVoronoiCell Ω s i = Ω ∩ lexLaguerreCell s 0 i := by rfl

/-- Membership characterization of `Metric.domainVoronoiCell` in terms of `lexLaguerreCell`. -/
@[simp, grind =]
lemma mem_domainVoronoiCell_iff {Ω : Set X} {N : ℕ} {s : Fin N → X} {i : Fin N} {q : X} :
    q ∈ domainVoronoiCell Ω s i ↔ q ∈ Ω ∧ q ∈ lexLaguerreCell s 0 i := by exact Iff.rfl

/-- Distance-inequality membership characterization for `Metric.domainVoronoiCell`. -/
theorem mem_domainVoronoiCell_dist_iff {Ω : Set X} {N : ℕ} {s : Fin N → X} {i : Fin N} {q : X} :
    q ∈ domainVoronoiCell Ω s i ↔
      q ∈ Ω ∧ (∀ j : Fin N, dist q (s i) ≤ dist q (s j)) ∧
        (∀ j : Fin N, j < i → dist q (s i) < dist q (s j)) := by
  rw [domainVoronoiCell_def, Set.mem_inter_iff, mem_lexLaguerreCell_iff]
  simp only [mem_powerCell_iff, Pi.zero_apply, laguerrePower_zero,
    sq_le_sq₀ dist_nonneg dist_nonneg, not_forall, not_le]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hle, hlt⟩ ↦ ⟨hle, fun j hj ↦ ?_⟩,
    fun ⟨hle, hlt⟩ ↦ ⟨hle, fun j hj ↦ ⟨i, hlt j hj⟩⟩⟩
  obtain ⟨k, hk⟩ := hlt j hj
  exact (hle k).trans_lt hk

/-- Every domain-restricted Voronoi cell is a subset of the underlying domain `Ω`. -/
lemma domainVoronoiCell_subset_domain (Ω : Set X) {N : ℕ} (s : Fin N → X) (i : Fin N) :
    domainVoronoiCell Ω s i ⊆ Ω := by exact Set.inter_subset_left

/-- Every domain-restricted Voronoi cell is contained in the unweighted closed Voronoi cell of
`s i` relative to `Set.range s`. -/
lemma domainVoronoiCell_subset_voronoiCell (Ω : Set X) {N : ℕ} (s : Fin N → X) (i : Fin N) :
    domainVoronoiCell Ω s i ⊆ voronoiCell (Set.range s) (s i) := by
  rw [← powerCell_zero_eq_voronoiCell]
  exact Set.inter_subset_right.trans (lexLaguerreCell_subset_powerCell s 0 i)

/-- Domain-restricted lexicographic Voronoi cells of distinct indices are pairwise disjoint. -/
theorem pairwise_disjoint_domainVoronoiCell (Ω : Set X) {N : ℕ} (s : Fin N → X) :
    Pairwise (Disjoint on domainVoronoiCell Ω s) := by
  intro _ _ hij
  exact (pairwise_disjoint_lexLaguerreCell s 0 hij).mono Set.inter_subset_right
    Set.inter_subset_right

/-- For $N \ge 1$, the domain-restricted lexicographic Voronoi cells partition `Ω`. -/
theorem iUnion_domainVoronoiCell (Ω : Set X) {N : ℕ} [NeZero N] (s : Fin N → X) :
    ⋃ i : Fin N, domainVoronoiCell Ω s i = Ω := by
  simp_rw [domainVoronoiCell_def, ← Set.inter_iUnion, iUnion_lexLaguerreCell s 0, Set.inter_univ]

/-- Every domain-restricted lexicographic Voronoi cell is measurable when open sets and `Ω` are
measurable. -/
theorem measurableSet_domainVoronoiCell [MeasurableSpace X] [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) {N : ℕ} (s : Fin N → X) (i : Fin N) :
    MeasurableSet (domainVoronoiCell Ω s i) := by
  exact hΩ.inter (measurableSet_lexLaguerreCell s 0 i)

/-- On `domainVoronoiCell Ω s i` with $N \ge 1$, the squared distance to `s i` equals the
pointwise minimum of the squared distances across all sites in `Fin N`. -/
theorem dist_sq_eq_inf_of_mem_domainVoronoiCell {Ω : Set X} {N : ℕ} [NeZero N]
    {s : Fin N → X} {i : Fin N} {q : X} (hq : q ∈ domainVoronoiCell Ω s i) :
    dist q (s i) ^ 2 =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ dist q (s j) ^ 2) := by
  simpa only [Pi.zero_apply, laguerrePower_zero] using
    laguerrePower_eq_inf_of_mem_lexLaguerreCell (w := (0 : Fin N → ℝ)) hq.2

/-- At index `0`, `domainVoronoiCell Ω s ⟨0, hN⟩` coincides with the closed Voronoi domain cell
`Ω ∩ powerCell s 0 ⟨0, hN⟩`. -/
theorem domainVoronoiCell_zero_eq_inter_powerCell (Ω : Set X) {N : ℕ} [NeZero N]
    (s : Fin N → X) :
    domainVoronoiCell Ω s ⟨0, NeZero.pos N⟩ = Ω ∩ powerCell s 0 ⟨0, NeZero.pos N⟩ := by
  ext q
  simp only [mem_domainVoronoiCell_dist_iff, Set.mem_inter_iff, mem_powerCell_iff, Pi.zero_apply,
    laguerrePower_zero, sq_le_sq₀ dist_nonneg dist_nonneg]
  exact ⟨fun ⟨hΩ, hle, _⟩ ↦ ⟨hΩ, hle⟩,
    fun ⟨hΩ, hle⟩ ↦ ⟨hΩ, hle, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim⟩⟩

/-- Swapping index `0` with `i` identifies the closed Voronoi domain cell `Ω ∩ powerCell s 0 i`
with `domainVoronoiCell Ω (s ∘ Equiv.swap ⟨0, NeZero.pos N⟩ i) ⟨0, NeZero.pos N⟩`. -/
theorem domainVoronoiCell_swap_zero_eq_inter_powerCell (Ω : Set X) {N : ℕ} [NeZero N]
    (s : Fin N → X) (i : Fin N) :
    domainVoronoiCell Ω (s ∘ Equiv.swap ⟨0, NeZero.pos N⟩ i) ⟨0, NeZero.pos N⟩ =
      Ω ∩ powerCell s 0 i := by
  rw [domainVoronoiCell_zero_eq_inter_powerCell]
  ext q
  simp only [Set.mem_inter_iff, mem_powerCell_iff, Function.comp_apply, Equiv.swap_apply_left,
    Pi.zero_apply, laguerrePower_zero]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j ↦ h _⟩
  simpa only [Equiv.swap_apply_self] using h (Equiv.swap ⟨0, NeZero.pos N⟩ i j)

end PseudoMetric

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Half-space intersection representation of `Metric.domainVoronoiCell` in a real inner product
space. -/
theorem domainVoronoiCell_eq_inter_bisectorHalfSpace (Ω : Set V) {N : ℕ}
    (s : Fin N → V) (i : Fin N) :
    domainVoronoiCell Ω s i =
      Ω ∩ (⋂ j : Fin N, bisectorHalfSpace (s i) (s j)) ∩
        (⋂ (j : Fin N) (_ : j < i), openBisectorHalfSpace (s i) (s j)) := by
  ext p
  simp only [mem_domainVoronoiCell_dist_iff, Set.mem_inter_iff, Set.mem_iInter,
    dist_le_dist_iff_mem_bisectorHalfSpace, dist_lt_dist_iff_mem_openBisectorHalfSpace]
  tauto

/-- If `Ω` is convex in a real inner product space, then `Metric.domainVoronoiCell Ω s i` is
convex. -/
theorem convex_domainVoronoiCell {Ω : Set V} (hΩ : Convex ℝ Ω) {N : ℕ}
    (s : Fin N → V) (i : Fin N) :
    Convex ℝ (domainVoronoiCell Ω s i) := by
  rw [domainVoronoiCell_eq_inter_bisectorHalfSpace]
  exact (hΩ.inter (convex_iInter fun j ↦ convex_bisectorHalfSpace (s i) (s j))).inter
    (convex_iInter₂ fun j _ ↦ convex_openBisectorHalfSpace (s i) (s j))

/-- Every point `(1 - t) • x + t • x_star` (`t ∈ (0, 1)`) on the open segment between `x = s i`
and `x_star` lies in `interior (domainVoronoiCell Ω s i)` when `Ω` is open and convex and `x_star`
minimizes distance to `s` (strictly for indices `< i`). -/
theorem openSegment_subset_interior_domainVoronoiCell {Ω : Set V}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {x x_star : V} (hx : x ∈ Ω) (hx_star : x_star ∈ Ω)
    {N : ℕ} {s : Fin N → V} {i : Fin N} (hsi : s i = x)
    (hle : ∀ j : Fin N, dist x_star x ≤ dist x_star (s j))
    (hlt : ∀ j : Fin N, j < i → dist x_star x < dist x_star (s j))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) • x + t • x_star ∈ interior (domainVoronoiCell Ω s i) := by
  classical
  set p : V := (1 - t) • x + t • x_star
  let half : Fin N → Set V := fun j ↦
    if s j = x then Set.univ else openBisectorHalfSpace x (s j)
  let U : Set V := Ω ∩ ⋂ j : Fin N, half j
  have hU_open : IsOpen U := by
    refine hΩ_open.inter (isOpen_iInter_of_finite fun j ↦ ?_)
    by_cases hj : s j = x
    · simp [half, hj, isOpen_univ]
    · simp [half, hj, isOpen_openBisectorHalfSpace]
  have hp_mem_U : p ∈ U := by
    refine ⟨hΩ_conv hx hx_star (by linarith [ht.2]) ht.1.le (by ring),
      Set.mem_iInter.mpr fun j ↦ ?_⟩
    by_cases hj : s j = x
    · simp [half, hj]
    · simp only [half, hj, ↓reduceIte, ← dist_lt_dist_iff_mem_openBisectorHalfSpace, dist_eq_norm]
      exact EuclideanGeometry.dist_lt_of_mem_openSegment_voronoi
        (by simpa only [dist_eq_norm] using hle j) hj ht
  have hU_sub : U ⊆ domainVoronoiCell Ω s i := by
    intro q ⟨hqΩ, hq_inter⟩
    rw [Set.mem_iInter] at hq_inter
    rw [mem_domainVoronoiCell_dist_iff, hsi]
    refine ⟨hqΩ, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hsj : s j = x
      · rw [hsj]
      · have hqj := hq_inter j
        simp only [half, hsj, ↓reduceIte, ← dist_lt_dist_iff_mem_openBisectorHalfSpace] at hqj
        exact hqj.le
    · have hsj_ne : s j ≠ x := fun heq ↦ lt_irrefl _ (heq ▸ hlt j hj)
      have hqj := hq_inter j
      simp only [half, hsj_ne, ↓reduceIte, ← dist_lt_dist_iff_mem_openBisectorHalfSpace] at hqj
      exact hqj
  exact interior_maximal hU_sub hU_open hp_mem_U

end InnerProduct

section RealWitness

/-- Exact domain-restricted Voronoi cells on `(0, 2)` for a two-site configuration `![a, b]` with
`a < b` and midpoint `m ∈ (0, 2)`. -/
theorem domainVoronoiCell_real_Ioo_of_midpoint {a b m : ℝ} (hab : a < b)
    (hmid : (a + b) / 2 = m) (hm0 : 0 < m) (hm2 : m < 2) :
    domainVoronoiCell (Set.Ioo (0 : ℝ) 2) ![a, b] 0 = Set.Ioc 0 m ∧
      domainVoronoiCell (Set.Ioo (0 : ℝ) 2) ![a, b] 1 = Set.Ioo m 2 := by
  have h0 : powerCell ![a, b] 0 0 = Set.Iic m := by
    ext q
    simp only [mem_powerCell_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.zero_apply, laguerrePower_zero, Real.dist_eq, Set.mem_Iic]
    exact ⟨fun ⟨_, h⟩ ↦ by nlinarith [sq_abs (q - a), sq_abs (q - b)],
      fun hq ↦ ⟨le_rfl, by nlinarith [sq_abs (q - a), sq_abs (q - b)]⟩⟩
  have h1 : powerCell ![a, b] 0 1 = Set.Ici m := by
    ext q
    simp only [mem_powerCell_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.zero_apply, laguerrePower_zero, Real.dist_eq, Set.mem_Ici]
    exact ⟨fun ⟨h, _⟩ ↦ by nlinarith [sq_abs (q - a), sq_abs (q - b)],
      fun hq ↦ ⟨by nlinarith [sq_abs (q - a), sq_abs (q - b)], le_rfl⟩⟩
  constructor
  · ext q
    simp only [domainVoronoiCell_def, lexLaguerreCell_def, Set.mem_inter_iff, Set.mem_Ioo,
      Set.mem_sdiff, h0, Set.mem_Iic, Set.mem_iUnion, Fin.not_lt_zero, Set.mem_Ioc]
    exact ⟨fun ⟨⟨hq0, _⟩, hqm, _⟩ ↦ ⟨hq0, hqm⟩,
      fun ⟨hq0, hqm⟩ ↦ ⟨⟨hq0, hqm.trans_lt hm2⟩, hqm, fun ⟨_, hj, _⟩ ↦ hj.elim⟩⟩
  · ext q
    have hlt : ∀ j : Fin 2, j < 1 ↔ j = 0 := by decide
    simp only [domainVoronoiCell_def, lexLaguerreCell_def, Set.mem_inter_iff, Set.mem_Ioo,
      Set.mem_sdiff, h1, Set.mem_Ici, Set.mem_iUnion, hlt, exists_prop, exists_eq_left, h0,
      Set.mem_Iic, not_le]
    exact ⟨fun ⟨⟨_, hq2⟩, _, hqm⟩ ↦ ⟨hqm, hq2⟩,
      fun ⟨hqm, hq2⟩ ↦ ⟨⟨hm0.trans hqm, hq2⟩, hqm.le, hqm⟩⟩

/-- Explicit domain-restricted Voronoi cells on `(0, 2)` for `s = ![1/2, 3/2]`. -/
theorem domainVoronoiCell_real_Ioo_zero_two :
    domainVoronoiCell (Set.Ioo (0 : ℝ) 2) ![(1 / 2 : ℝ), 3 / 2] 0 = Set.Ioc 0 1 ∧
      domainVoronoiCell (Set.Ioo (0 : ℝ) 2) ![(1 / 2 : ℝ), 3 / 2] 1 = Set.Ioo 1 2 :=
  domainVoronoiCell_real_Ioo_of_midpoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end RealWitness

end Metric

end
