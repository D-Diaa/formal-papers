module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace
public import PaperLib.Topology.Manifold.TorunczykCharacterization
import PaperLib.Topology.InfiniteDimensionalManifolds.GroupDiscreteCells
import Mathlib.Topology.Algebra.Monoid

/-!
# Discrete Cells for Non-Locally-Compact Closed Convex Subsets of Fréchet Spaces

This module establishes the Fréchet-space seminorm metric infrastructure, the
Dobrowolski–Toruńczyk discrete-cells property for non-locally-compact closed convex subsets of
Fréchet spaces, and the extraction of compact infinite-dimensional convex cores from locally
compact convex sets.

## Main Results

- `exists_countable_seminormFamily`: every Fréchet space admits a countable family of continuous
  seminorms generating its topology.
- `frechetMetricSpace`: the translation-invariant metric
  $d(x, y) = \sum_{k=0}^\infty 2^{-k} \min(1, p_k(x - y))$ induces the Fréchet topology and is
  complete (`completeSpace_frechetMetricSpace`).
- `hasTorunczykDiscreteCellsProperty_of_closed_convex`: every non-locally-compact closed convex
  subset of a Fréchet space satisfies Toruńczyk's discrete-cells property.
- `exists_compact_convex_not_finite_of_locallyCompact`: every locally compact convex subset with
  infinite-dimensional affine vector span contains a compact convex subset with
  infinite-dimensional affine vector span.

## References

- T. Dobrowolski and H. Toruńczyk, "Separable complete ANRs admitting a group structure are
  Hilbert manifolds", *Topology and its Applications* **12** (1981), no. 3, 229–235,
  Theorem 1. DOI: `10.1016/0166-8641(81)90001-8`.
- D. Curtis, T. Dobrowolski, and J. Mogilski, "Some applications of the topological
  characterizations of the sigma-compact spaces $\ell_2^f$ and $\Sigma$", *Transactions of the
  American Mathematical Society* **284** (1984), no. 2, 837–846, §2–§3.
  DOI: `10.1090/S0002-9947-1984-0743748-7`.
-/

open Filter Set Topology TopologicalSpace

universe u

namespace PaperLib.Topology.InfiniteDimensionalManifolds

public section

/-! ### 1. Countable Seminorm Family and Complete Translation-Invariant Fréchet Metric -/

/-- Every completely metrizable locally convex real topological vector space (Fréchet space)
admits a countable family of continuous seminorms generating its topology. -/
theorem exists_countable_seminormFamily (E : Type u) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [IsCompletelyMetrizableSpace E] :
    ∃ p : ℕ → Seminorm ℝ E, WithSeminorms p := by
  have _ : FirstCountableTopology E := inferInstance
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 (0 : E))
  have hpick : ∀ k : ℕ, ∃ s : AbsConvexOpenSets ℝ E, (s : Set E) ⊆ B k := fun k ↦ by
    obtain ⟨U, hU, hUB⟩ :=
      (nhds_hasBasis_absConvex_open ℝ E).mem_iff.mp (hB.toHasBasis.mem_of_mem (i := k) trivial)
    exact ⟨⟨U, hU⟩, hUB⟩
  choose s hs using hpick
  let p : ℕ → Seminorm ℝ E := fun k ↦ gaugeSeminormFamily ℝ E (s k)
  refine ⟨p, ?_⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun k ↦ ?_
    have hcont : Continuous (p k) :=
      (with_gaugeSeminormFamily (𝕜 := ℝ) (E := E)).continuous_seminorm (s k)
    have hmap : Tendsto (p k) (𝓝 (0 : E)) (𝓝 0) := by
      simpa [map_zero] using hcont.tendsto (0 : E)
    exact hmap.le_comap
  · intro U hU
    obtain ⟨k, -, hkU⟩ := hB.toHasBasis.mem_iff.mp hU
    refine Filter.mem_iInf_of_mem k ⟨Metric.ball (0 : ℝ) 1, Metric.ball_mem_nhds 0 zero_lt_one, ?_⟩
    intro x hx
    have hlt : p k x < 1 := by
      have h1 : |p k x| < 1 := by simpa [Real.dist_eq] using hx
      exact (le_abs_self _).trans_lt h1
    have hball : x ∈ (p k).ball 0 1 := by simpa [Seminorm.mem_ball_zero] using hlt
    rw [show (p k).ball 0 1 = (s k : Set E) from gaugeSeminormFamily_ball (s k)] at hball
    exact hkU (hs k hball)

/-- The canonical bounded Fréchet metric induced by a countable seminorm family `p`. -/
noncomputable def frechetDist {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y : E) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k * min 1 (p k (x - y))

private lemma summable_frechetDist_term {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y : E) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * min 1 (p k (x - y)) :=
  (summable_geometric_two).of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p k) _)))
    (fun k ↦ by
      have h1 : (1 / 2 : ℝ) ^ k * min 1 (p k (x - y)) ≤ (1 / 2 : ℝ) ^ k * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      exact h1.trans_eq (mul_one _))

theorem frechetDist_nonneg {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y : E) : 0 ≤ frechetDist p x y :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg _ _))

theorem frechetDist_self {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x : E) : frechetDist p x x = 0 := by
  simp [frechetDist, map_zero]

theorem frechetDist_comm {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y : E) : frechetDist p x y = frechetDist p y x := by
  refine tsum_congr fun k ↦ ?_
  rw [← neg_sub y x, map_neg_eq_map]

theorem frechetDist_triangle {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y z : E) :
    frechetDist p x z ≤ frechetDist p x y + frechetDist p y z := by
  unfold frechetDist
  rw [← (summable_frechetDist_term p x y).tsum_add (summable_frechetDist_term p y z)]
  refine (summable_frechetDist_term p x z).tsum_le_tsum (fun k ↦ ?_)
    ((summable_frechetDist_term p x y).add (summable_frechetDist_term p y z))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : p k (x - z) ≤ p k (x - y) + p k (y - z) := by
    have : x - z = (x - y) + (y - z) := by abel
    rw [this]; exact map_add_le_add (p k) _ _
  have h1 : 0 ≤ p k (x - y) := apply_nonneg (p k) _
  have h2 : 0 ≤ p k (y - z) := apply_nonneg (p k) _
  rcases min_cases (1 : ℝ) (p k (x - y)) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
    rcases min_cases (1 : ℝ) (p k (y - z)) with ⟨hm2, _⟩ | ⟨hm2, _⟩ <;>
    rw [hm1, hm2]
  · exact (min_le_left _ _).trans (by norm_num)
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans hsub

theorem frechetDist_add_right {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y z : E) : frechetDist p (x + z) (y + z) = frechetDist p x y := by
  simp [frechetDist, add_sub_add_right_eq_sub]

theorem frechetDist_sub_eq {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y : E) : frechetDist p x y = frechetDist p 0 (x - y) := by
  rw [frechetDist_comm p 0 (x - y)]; simp [frechetDist]

theorem frechetDist_smul_le {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (v : E) :
    frechetDist p 0 (a • v) ≤ frechetDist p 0 v := by
  unfold frechetDist
  refine (summable_frechetDist_term p 0 (a • v)).tsum_le_tsum (fun k ↦ ?_)
    (summable_frechetDist_term p 0 v)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [zero_sub, zero_sub, map_neg_eq_map, map_neg_eq_map, map_smul_eq_mul,
    Real.norm_of_nonneg ha0]
  exact min_le_min_left 1 (mul_le_of_le_one_left (apply_nonneg _ _) ha1)

theorem frechetDist_smul_ge {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (v : E) :
    a * frechetDist p 0 v ≤ frechetDist p 0 (a • v) := by
  unfold frechetDist
  rw [← tsum_mul_left]
  refine ((summable_frechetDist_term p 0 v).mul_left a).tsum_le_tsum (fun k ↦ ?_)
    (summable_frechetDist_term p 0 (a • v))
  have hrew : a * ((1 / 2 : ℝ) ^ k * min 1 (p k (0 - v))) =
      (1 / 2 : ℝ) ^ k * (a * min 1 (p k (0 - v))) := by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [zero_sub, zero_sub, map_neg_eq_map, map_neg_eq_map, map_smul_eq_mul,
    Real.norm_of_nonneg ha0]
  exact le_min ((mul_le_of_le_one_right ha0 (min_le_left _ _)).trans ha1)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha0)

theorem frechetDist_smul_le_two {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (v : E) :
    frechetDist p 0 (a • v) ≤ 2 * frechetDist p 0 v := by
  have h1 : a • v = (a / 2) • (v + v) := by rw [← two_smul ℝ v, smul_smul]; ring_nf
  rw [h1]
  calc frechetDist p 0 ((a / 2) • (v + v))
      ≤ frechetDist p 0 (v + v) := frechetDist_smul_le p (by linarith) (by linarith) (v + v)
    _ ≤ frechetDist p 0 v + frechetDist p v (v + v) := frechetDist_triangle p 0 v (v + v)
    _ = 2 * frechetDist p 0 v := by
        have hv : frechetDist p v (v + v) = frechetDist p 0 v := by
          simpa using frechetDist_add_right p 0 v v
        linarith

private lemma frechetDist_term_le {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y : E) (k : ℕ) :
    (1 / 2 : ℝ) ^ k * min 1 (p k (x - y)) ≤ frechetDist p x y :=
  (summable_frechetDist_term p x y).le_tsum k fun _ _ ↦
    mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg _ _))

/-- Tail upper bound for the Fréchet metric `frechetDist p` after the first `N` seminorms. -/
theorem frechetDist_le_range_add_tail {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → Seminorm ℝ E) (x y : E) (N : ℕ) :
    frechetDist p x y ≤
      (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * min 1 (p k (x - y))) +
        2 * (1 / 2 : ℝ) ^ N := by
  have hsplit := (summable_frechetDist_term p x y).sum_add_tsum_nat_add N
  unfold frechetDist
  rw [← hsplit]
  gcongr
  have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + N) :=
    (summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ N)).congr fun j ↦ (pow_add _ j N).symm
  have hle : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N) * min 1 (p (j + N) (x - y)) ≤
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N) :=
    ((summable_frechetDist_term p x y).comp_injective (add_left_injective N)).tsum_le_tsum
      (fun j ↦ by
        have := mul_le_mul_of_nonneg_left (min_le_left 1 (p (j + N) (x - y)))
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + N))
        exact this.trans_eq (mul_one _)) hgeom
  have htsum : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N) = 2 * (1 / 2 : ℝ) ^ N := by
    have hrew : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + N)) =
        fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ N := funext fun j ↦ pow_add _ j N
    rw [hrew, tsum_mul_right, tsum_geometric_two]
  exact hle.trans_eq htsum

/-- Definiteness of `frechetDist p` for a topology-generating seminorm family on a $T_0$ TVS. -/
theorem frechetDist_eq_zero_of_withSeminorms {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T0Space E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) {x y : E} (hxy : frechetDist p x y = 0) :
    x = y := by
  have hall : ∀ k, p k (x - y) = 0 := fun k ↦ by
    have hterm := frechetDist_term_le p x y k
    rw [hxy] at hterm
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hmin0 : min 1 (p k (x - y)) ≤ 0 := nonpos_of_mul_nonpos_right hterm hpos
    have hnn : 0 ≤ p k (x - y) := apply_nonneg _ _
    rcases min_cases (1 : ℝ) (p k (x - y)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have hmem : ∀ U ∈ 𝓝 (0 : E), x - y ∈ U := fun U hU ↦ by
    rw [hp.hasBasis_zero_ball.mem_iff] at hU
    obtain ⟨⟨s, r⟩, hr, hsU⟩ := hU
    refine hsU ?_
    rw [Seminorm.mem_ball_zero]
    have hsup0 : (s.sup p) (x - y) = 0 := le_antisymm
      (Seminorm.finset_sup_apply_le le_rfl fun k _ ↦ le_of_eq (hall k)) (apply_nonneg _ _)
    linarith
  have h0 : x - y = 0 := by
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, h0V, hdisj⟩ := t2_separation hne
    exact Set.disjoint_left.mp hdisj hxU (hmem V (hV.mem_nhds h0V))
  exact sub_eq_zero.mp h0

/-- Openness characterization of `frechetDist p` for a topology-generating seminorm family. -/
theorem isOpen_iff_frechetDist {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) (U : Set E) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, frechetDist p x y < ε → y ∈ U := by
  constructor
  · intro hU x hx
    have hnhds : (fun v ↦ x + v) ⁻¹' U ∈ 𝓝 (0 : E) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hU.mem_nhds hx)
    rw [hp.hasBasis_zero_ball.mem_iff] at hnhds
    obtain ⟨⟨s, r⟩, hr, hsU⟩ := hnhds
    let M : ℕ := s.sup id + 1
    let ε : ℝ := (1 / 2 : ℝ) ^ M * min 1 r
    refine ⟨ε, by positivity, fun y hy ↦ ?_⟩
    have hyx : (s.sup p) (y - x) < r := by
      refine Seminorm.finset_sup_apply_lt hr fun k hk ↦ ?_
      have hkM : k < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      have hpow : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkM.le
      have hterm : (1 / 2 : ℝ) ^ k * min 1 (p k (y - x)) < (1 / 2 : ℝ) ^ M * min 1 r :=
        lt_of_le_of_lt (frechetDist_term_le p y x k) (by rwa [frechetDist_comm])
      have hmin_lt : min 1 (p k (y - x)) < min 1 r := by
        have h1 : (1 / 2 : ℝ) ^ k * min 1 (p k (y - x)) < (1 / 2 : ℝ) ^ k * min 1 r :=
          lt_of_lt_of_le hterm (mul_le_mul_of_nonneg_right hpow (le_min zero_le_one hr.le))
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      rcases min_cases (1 : ℝ) (p k (y - x)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · linarith [min_le_left (1 : ℝ) r]
      · linarith [min_le_right (1 : ℝ) r]
    have hmem : y - x ∈ (fun v ↦ x + v) ⁻¹' U := hsU (by simpa [Seminorm.mem_ball_zero] using hyx)
    simpa [add_sub_cancel] using hmem
  · intro hopen
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := hopen x hx
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let r : ℝ := ε / 4
    have hr : 0 < r := by positivity
    have hball_nhds : ((Finset.range N).sup p).ball 0 r ∈ 𝓝 (0 : E) :=
      hp.hasBasis_zero_ball.mem_of_mem (i := (Finset.range N, r)) hr
    have hshift : (fun y ↦ y - x) ⁻¹' ((Finset.range N).sup p).ball 0 r ∈ 𝓝 x :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using hball_nhds)
    refine Filter.mem_of_superset hshift fun y hy ↦ hεU y ?_
    have hsup : ((Finset.range N).sup p) (y - x) < r := by
      simpa [Seminorm.mem_ball_zero] using hy
    have hle := frechetDist_le_range_add_tail p y x N
    have hsum_le : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * min 1 (p k (y - x)) ≤ 2 * r := by
      calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * min 1 (p k (y - x))
          ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * r := Finset.sum_le_sum fun k hk ↦ by
            have hpk : p k (y - x) < r :=
              lt_of_le_of_lt (Seminorm.le_def.mp (Finset.le_sup hk) _) hsup
            exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hpk.le) (by positivity)
        _ = (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) * r := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * r := mul_le_mul_of_nonneg_right
            ((summable_geometric_two.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
              tsum_geometric_two) hr.le
    rw [frechetDist_comm]; dsimp only [r] at hsum_le; linarith

/-- The `MetricSpace` structure on `E` induced by `frechetDist p`, sharing the exact original
topology `tE`. -/
@[expose, instance_reducible]
noncomputable def frechetMetricSpace {E : Type u} [AddCommGroup E] [Module ℝ E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [T0Space E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) : MetricSpace E :=
  MetricSpace.ofDistTopology (frechetDist p) (frechetDist_self p) (frechetDist_comm p)
    (frechetDist_triangle p) (isOpen_iff_frechetDist hp)
    (fun _ _ h ↦ frechetDist_eq_zero_of_withSeminorms hp h)

theorem frechetMetricSpace_dist {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T0Space E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) (x y : E) :
    @dist E (frechetMetricSpace hp).toDist x y = frechetDist p x y := rfl

/-- The translation-invariant Fréchet metric `frechetMetricSpace hp` is complete whenever `E` is
completely metrizable. -/
theorem completeSpace_frechetMetricSpace {E : Type u} [AddCommGroup E] [Module ℝ E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [IsCompletelyMetrizableSpace E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) :
    @CompleteSpace E (frechetMetricSpace hp).toUniformSpace := by
  let _ : MetricSpace E := frechetMetricSpace hp
  let eM : Multiplicative E ≃ₜ E :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  have _ : IsCompletelyMetrizableSpace (Multiplicative E) :=
    eM.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hRaikov : TopologicalGroup.IsRaikovComplete (Multiplicative E) :=
    TopologicalSpace.isRaikovComplete_of_isCompletelyMetrizableSpace (Multiplicative E)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let v : ℕ → Multiplicative E := fun n ↦ Multiplicative.ofAdd (u n)
  let _ : UniformSpace (Multiplicative E) :=
    IsTopologicalGroup.twoSidedUniformSpace (Multiplicative E)
  have _ : CompleteSpace (Multiplicative E) := hRaikov.completeSpace_twoSided
  have hv_cauchy : CauchySeq v := by
    rw [cauchySeq_iff]
    intro s hs
    rw [IsTopologicalGroup.mem_uniformity_twoSided_iff] at hs
    obtain ⟨V, hV, hVs⟩ := hs
    have hV0 : Multiplicative.toAdd '' V ∈ 𝓝 (0 : E) := by
      have : Multiplicative.ofAdd ⁻¹' V ∈ 𝓝 (0 : E) :=
        eM.symm.continuous.continuousAt.preimage_mem_nhds hV
      exact Filter.mem_of_superset this fun x hx ↦ ⟨Multiplicative.ofAdd x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV0
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff1 : u n - u m ∈ Multiplicative.toAdd '' V := hball (by
      rw [Metric.mem_ball, frechetMetricSpace_dist, frechetDist_comm, ← frechetDist_sub_eq,
        frechetDist_comm]
      exact hN m hm n hn)
    have h1 : (v m)⁻¹ * v n ∈ V := by
      obtain ⟨w, hwV, hw⟩ := hdiff1
      have : Multiplicative.ofAdd (u n - u m) = (v m)⁻¹ * v n := by
        simp [v, sub_eq_neg_add, ofAdd_add, ofAdd_neg]
      rwa [← this, ← hw]
    have h2 : v n * (v m)⁻¹ ∈ V := by
      obtain ⟨w, hwV, hw⟩ := hdiff1
      have : Multiplicative.ofAdd (u n - u m) = v n * (v m)⁻¹ := by
        simp [v, sub_eq_add_neg, ofAdd_add, ofAdd_neg]
      rwa [← this, ← hw]
    exact hVs ⟨h1, h2⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  exact ⟨Multiplicative.toAdd y, (eM.continuous.tendsto y).comp hy⟩

/-! ### 2. Separated Tower and Convex Dyadic Curve Avoiding Compact Sets -/

private lemma exists_separated_seq_of_not_totallyBounded {X : Type u} [MetricSpace X]
    {W : Set X} (hnotTB : ¬ TotallyBounded W) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : ℕ → X, (∀ k, b k ∈ W) ∧ ∀ i j, i ≠ j → δ ≤ dist (b i) (b j) := by
  classical
  rw [Metric.totallyBounded_iff] at hnotTB
  push Not at hnotTB
  obtain ⟨δ, hδ, hno⟩ := hnotTB
  have hstep : ∀ (s : Finset X), ∃ x ∈ W, ∀ y ∈ s, δ ≤ dist x y := fun s ↦ by
    have hnot : ¬ W ⊆ ⋃ y ∈ (s : Set X), Metric.ball y δ := hno s s.finite_toSet
    rw [Set.not_subset] at hnot
    obtain ⟨x, hxW, hxnot⟩ := hnot
    refine ⟨x, hxW, fun y hy ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hxnot (Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr hlt⟩)
  let seq : (n : ℕ) → { f : Fin n → X // (∀ i, f i ∈ W) ∧ ∀ i j, i ≠ j → δ ≤ dist (f i) (f j) } :=
    Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩ fun n prev ↦
      let s : Finset X := Finset.univ.image prev.1
      let hx := hstep s
      ⟨Fin.snoc prev.1 hx.choose,
        fun i ↦ Fin.lastCases (by simpa using hx.choose_spec.1)
          (fun j ↦ by simpa using prev.2.1 j) i,
        fun i j hij ↦ by
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact absurd rfl hij
            | cast j' =>
              have hmem : prev.1 j' ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ j')
              simpa [Fin.snoc_last, Fin.snoc_castSucc] using hx.choose_spec.2 (prev.1 j') hmem
          | cast i' =>
            induction j using Fin.lastCases with
            | last =>
              have hmem : prev.1 i' ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i')
              simpa [Fin.snoc_last, Fin.snoc_castSucc, dist_comm] using
                hx.choose_spec.2 (prev.1 i') hmem
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact prev.2.2 i' j' (fun h ↦ hij (congrArg Fin.castSucc h))⟩
  have hcompat : ∀ n (i : Fin n), (seq (n + 1)).1 i.castSucc = (seq n).1 i :=
    fun n i ↦ by simp [seq, Fin.snoc_castSucc]
  have hle : ∀ {m n} (hmn : m ≤ n) (i : Fin m),
      (seq n).1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (seq m).1 i := fun {m n} hmn ↦ by
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih => intro i; exact (hcompat k ⟨i.1, lt_of_lt_of_le i.2 hmk⟩).trans (ih i)
  refine ⟨δ, hδ, fun k ↦ (seq (k + 1)).1 (Fin.last k), fun k ↦ (seq (k + 1)).2.1 (Fin.last k),
    fun i j hij ↦ ?_⟩
  wlog hlt : i < j generalizing i j
  · rw [dist_comm]
    exact this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hi_eq : (seq (j + 1)).1 ⟨i, Nat.lt_succ_of_lt hlt⟩ = (seq (i + 1)).1 (Fin.last i) :=
    hle (Nat.succ_le_succ hlt.le) (Fin.last i)
  dsimp only
  rw [← hi_eq]
  exact (seq (j + 1)).2.2 ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j) (Fin.ne_of_lt hlt)

private lemma exists_index_forall_le_dist_of_isCompact {X : Type u} [MetricSpace X]
    {δ : ℝ} (hδ : 0 < δ) {b : ℕ → X} (hsep : ∀ i j, i ≠ j → δ ≤ dist (b i) (b j))
    {K : Set X} (hK : IsCompact K) :
    ∃ k : ℕ, ∀ w ∈ K, δ / 4 ≤ dist (b k) w := by
  by_contra! hbad
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun w : K ↦ Metric.ball w.1 (δ / 4))
    (fun _ ↦ Metric.isOpen_ball)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (by positivity)⟩)
  have hmap : ∀ k : ℕ, ∃ y ∈ s, dist (b k) y.1 < δ / 2 := fun k ↦ by
    obtain ⟨w, hwK, hwk⟩ := hbad k
    obtain ⟨y, hys, hwy⟩ := Set.mem_iUnion₂.mp (hs hwK)
    exact ⟨y, hys, lt_of_le_of_lt (dist_triangle (b k) w y.1)
      (by linarith [Metric.mem_ball.mp hwy])⟩
  choose f hf_mem hf_dist using hmap
  obtain ⟨i, j, hij, hfeq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨f k, hf_mem k⟩ : ↥(s : Set K)))
  have h1 := hf_dist i
  have h2 := hf_dist j
  have hfeq' : f i = f j := congrArg Subtype.val hfeq
  rw [hfeq'] at h1
  have htri := dist_triangle (b i) (f j).1 (b j)
  rw [dist_comm (f j).1 (b j)] at htri
  linarith [hsep i j hij]

private noncomputable def dyadicIdx (t : Set.Ioc (0 : ℝ) 1) : ℕ :=
  Nat.find (exists_pow_lt_of_lt_one t.2.1 (by norm_num : (2⁻¹ : ℝ) < 1)) - 1

private lemma dyadicIdx_spec (t : Set.Ioc (0 : ℝ) 1) :
    (2⁻¹ : ℝ) ^ (dyadicIdx t + 1) < t.1 ∧ t.1 ≤ (2⁻¹ : ℝ) ^ (dyadicIdx t) := by
  have hex := exists_pow_lt_of_lt_one t.2.1 (by norm_num : (2⁻¹ : ℝ) < 1)
  let m := Nat.find hex
  have hm : (2⁻¹ : ℝ) ^ m < t.1 := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    linarith [t.2.2]
  have hadd : dyadicIdx t + 1 = m := Nat.sub_add_cancel hm_pos
  refine ⟨by rwa [hadd], ?_⟩
  have hmin := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
  exact not_lt.mp hmin

private lemma dyadicIdx_eq_of_mem {j : ℕ} {t : Set.Ioc (0 : ℝ) 1}
    (hlo : (2⁻¹ : ℝ) ^ (j + 1) < t.1) (hhi : t.1 ≤ (2⁻¹ : ℝ) ^ j) : dyadicIdx t = j := by
  obtain ⟨hlo', hhi'⟩ := dyadicIdx_spec t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (dyadicIdx t + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
    linarith
  · have hle : (2⁻¹ : ℝ) ^ (dyadicIdx t) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
    linarith

private lemma dyadicIdx_pow_half (j : ℕ) :
    dyadicIdx ⟨(2⁻¹ : ℝ) ^ (j + 1), pow_pos (by norm_num) _,
      pow_le_one₀ (by norm_num) (by norm_num)⟩ = j + 1 :=
  dyadicIdx_eq_of_mem
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (j + 1))) le_rfl

private lemma glue_dyadic_paths {X : Type u} [TopologicalSpace X]
    (P : ℕ → Set.Icc (0 : ℝ) 1 → X) (hP_cont : ∀ j, Continuous (P j))
    (hP_match : ∀ j, P (j + 1) 1 = P j 0) :
    ∃ γ : Set.Ioc (0 : ℝ) 1 → X, Continuous γ ∧
      ∀ (j : ℕ) (t : Set.Ioc (0 : ℝ) 1),
        (2⁻¹ : ℝ) ^ (j + 1) ≤ t.1 → t.1 ≤ (2⁻¹ : ℝ) ^ j →
          ∃ u : Set.Icc (0 : ℝ) 1, γ t = P j u := by
  let param : ℕ → Set.Ioc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun j t ↦
    Set.projIcc (0 : ℝ) 1 zero_le_one ((2 : ℝ) ^ (j + 1) * t.1 - 1)
  have hparam_cont : ∀ j, Continuous (param j) := fun j ↦
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  let γ : Set.Ioc (0 : ℝ) 1 → X := fun t ↦ P (dyadicIdx t) (param (dyadicIdx t) t)
  have hγ_eq : ∀ (j : ℕ) (t : Set.Ioc (0 : ℝ) 1),
      (2⁻¹ : ℝ) ^ (j + 1) ≤ t.1 → t.1 ≤ (2⁻¹ : ℝ) ^ j → γ t = P j (param j t) := by
    intro j t hlo hhi
    rcases lt_or_eq_of_le hlo with hlt | heq
    · simp [γ, dyadicIdx_eq_of_mem hlt hhi]
    · have ht_eq : t = ⟨(2⁻¹ : ℝ) ^ (j + 1), pow_pos (by norm_num) _,
          pow_le_one₀ (by norm_num) (by norm_num)⟩ := Subtype.ext heq.symm
      have hidx : dyadicIdx t = j + 1 := by rw [ht_eq]; exact dyadicIdx_pow_half j
      have hmul1 : (2 : ℝ) ^ (j + 1 + 1) * t.1 - 1 = 1 := by
        rw [← heq, pow_succ, inv_pow]; field_simp; ring
      have hmul0 : (2 : ℝ) ^ (j + 1) * t.1 - 1 = 0 := by
        rw [← heq, inv_pow]; field_simp; ring
      have hp1 : param (j + 1) t = 1 := by ext; simp [param, hmul1]
      have hp0 : param j t = 0 := by ext; simp [param, hmul0]
      simp only [γ, hidx, hp1, hp0, hP_match]
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one t₀.2.1 (by norm_num : (2⁻¹ : ℝ) < 1)
    let U : Set (Set.Ioc (0 : ℝ) 1) := { t | (2⁻¹ : ℝ) ^ (J + 1) < t.1 }
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
    have ht₀_U : t₀ ∈ U := lt_trans
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self J)) hJ
    let F : ℕ → Set (Set.Ioc (0 : ℝ) 1) :=
      fun j ↦ { t | (2⁻¹ : ℝ) ^ (j + 1) ≤ t.1 ∧ t.1 ≤ (2⁻¹ : ℝ) ^ j }
    have hF_cl : ∀ j, IsClosed (F j) := fun j ↦
      (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    have hF_cont : ∀ j, ContinuousOn γ (F j) := fun j ↦
      ((hP_cont j).comp (hparam_cont j)).continuousOn.congr fun t ht ↦ hγ_eq j t ht.1 ht.2
    have hU_sub : U ⊆ ⋃ j ∈ Finset.range (J + 1), F j := by
      intro t ht
      obtain ⟨hlo, hhi⟩ := dyadicIdx_spec t
      have hidx_lt : dyadicIdx t < J + 1 := by
        by_contra hge; push Not at hge
        have hpow : (2⁻¹ : ℝ) ^ (dyadicIdx t) ≤ (2⁻¹ : ℝ) ^ (J + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        have htU : (2⁻¹ : ℝ) ^ (J + 1) < t.1 := ht
        linarith
      exact Set.mem_iUnion₂.mpr ⟨dyadicIdx t, Finset.mem_range.mpr hidx_lt, hlo.le, hhi⟩
    have hcont_union : ContinuousOn γ (⋃ j ∈ Finset.range (J + 1), F j) := by
      have haux : ∀ n : ℕ, ContinuousOn γ (⋃ j ∈ Finset.range n, F j) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.range_add_one, Finset.set_biUnion_insert]
          exact (hF_cont n).union_of_isClosed ih (hF_cl n)
            ((Finset.finite_toSet _).isClosed_biUnion fun j _ ↦ hF_cl j)
      exact haux (J + 1)
    exact (hcont_union.mono hU_sub).continuousAt (hU_open.mem_nhds ht₀_U)
  exact ⟨γ, hγ_cont, fun j t hlo hhi ↦ ⟨param j t, hγ_eq j t hlo hhi⟩⟩

private noncomputable def convexTwoSeg {E : Type u} [AddCommGroup E] [Module ℝ E]
    (x y : E) (u : Set.Icc (0 : ℝ) 1) : E :=
  if u.1 ≤ 1 / 2 then u.1 • x + (1 / 2 : ℝ) • y
  else (1 / 2 : ℝ) • x + (1 - u.1) • y

private lemma continuous_convexTwoSeg {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (x y : E) :
    Continuous (convexTwoSeg x y) := by
  let S₁ : Set (Set.Icc (0 : ℝ) 1) := { u | u.1 ≤ 1 / 2 }
  let S₂ : Set (Set.Icc (0 : ℝ) 1) := { u | 1 / 2 ≤ u.1 }
  have hc1 : Continuous (fun u : Set.Icc (0 : ℝ) 1 ↦ u.1 • x + (1 / 2 : ℝ) • y) :=
    (continuous_subtype_val.smul continuous_const).add continuous_const
  have hc2 : Continuous (fun u : Set.Icc (0 : ℝ) 1 ↦ (1 / 2 : ℝ) • x + (1 - u.1) • y) :=
    continuous_const.add ((continuous_const.sub continuous_subtype_val).smul continuous_const)
  have h1 : ContinuousOn (convexTwoSeg x y) S₁ :=
    hc1.continuousOn.congr fun u hu ↦ by
      dsimp only [convexTwoSeg]
      split_ifs with hle
      · rfl
      · exact absurd hu hle
  have h2 : ContinuousOn (convexTwoSeg x y) S₂ :=
    hc2.continuousOn.congr fun u hu ↦ by
      dsimp only [convexTwoSeg]
      split_ifs with hle
      · have heq : u.1 = 1 / 2 := le_antisymm hle hu
        rw [heq]; norm_num
      · rfl
  have hU : S₁ ∪ S₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun u ↦ le_total u.1 (1 / 2)
  rw [← continuousOn_univ, ← hU]
  exact h1.union_of_isClosed h2 (isClosed_le continuous_subtype_val continuous_const)
    (isClosed_le continuous_const continuous_subtype_val)

private lemma convexTwoSeg_mem {E : Type u} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD_conv : Convex ℝ D) (h0 : (0 : E) ∈ D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (u : Set.Icc (0 : ℝ) 1) :
    convexTwoSeg x y u ∈ D := by
  dsimp only [convexTwoSeg]
  split_ifs with hle
  · have h1 : (2 * u.1) • x + (1 - 2 * u.1) • (0 : E) ∈ D :=
      hD_conv hx h0 (by linarith [u.2.1]) (by linarith) (by ring)
    have h1' : (2 * u.1) • x ∈ D := by simpa using h1
    have h2 : (1 / 2 : ℝ) • ((2 * u.1) • x) + (1 / 2 : ℝ) • y ∈ D :=
      hD_conv h1' hy (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • ((2 * u.1) • x) + (1 / 2 : ℝ) • y = u.1 • x + (1 / 2 : ℝ) • y := by
      rw [smul_smul]; ring_nf
    rwa [← heq]
  · have h1 : (2 * (1 - u.1)) • y + (1 - 2 * (1 - u.1)) • (0 : E) ∈ D :=
      hD_conv hy h0 (by linarith [u.2.2]) (by linarith) (by ring)
    have h1' : (2 * (1 - u.1)) • y ∈ D := by simpa using h1
    have h2 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 * (1 - u.1)) • y) ∈ D :=
      hD_conv hx h1' (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 * (1 - u.1)) • y) =
        (1 / 2 : ℝ) • x + (1 - u.1) • y := by
      rw [smul_smul]; ring_nf
    rwa [← heq]

private lemma exists_convex_curve_avoiding_isCompact {E : Type u} [AddCommGroup E] [Module ℝ E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsCompletelyMetrizableSpace E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p)
    {D : Set E} (hD_cl : IsClosed D) (hD_conv : Convex ℝ D) (h0 : (0 : E) ∈ D)
    (h0_notLC : ∀ K ∈ 𝓝 (⟨0, h0⟩ : ↥D), ¬ IsCompact K) :
    let _ : MetricSpace E := frechetMetricSpace hp
    ∃ η : ℕ → ℝ, (∀ j, 0 < η j) ∧
      ∀ K : Set E, IsCompact K →
        ∃ γ : Set.Ioc (0 : ℝ) 1 → E, Continuous γ ∧
          (∀ t, γ t ∈ D) ∧
          ∀ (j : ℕ) (t : Set.Ioc (0 : ℝ) 1),
            (2⁻¹ : ℝ) ^ (j + 1) ≤ t.1 → t.1 ≤ (2⁻¹ : ℝ) ^ j →
              dist (0 : E) (γ t) < (2⁻¹ : ℝ) ^ (j + 2) ∧
                ∀ e ∈ K, η j ≤ dist (t.1 • γ t) e := by
  let _ : MetricSpace E := frechetMetricSpace hp
  have _ : CompleteSpace E := completeSpace_frechetMetricSpace hp
  have hnotTB : ∀ ρ : ℝ, 0 < ρ → ¬ TotallyBounded (D ∩ Metric.ball (0 : E) ρ) := by
    intro ρ hρ hTB
    have hcl_comp : IsCompact (closure (D ∩ Metric.ball (0 : E) ρ)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨hTB.closure, isClosed_closure.isComplete⟩
    have hcl_sub : closure (D ∩ Metric.ball (0 : E) ρ) ⊆ D :=
      (closure_mono Set.inter_subset_left).trans hD_cl.closure_eq.subset
    let K : Set ↥D := Subtype.val ⁻¹' closure (D ∩ Metric.ball (0 : E) ρ)
    have hK_comp : IsCompact K := by
      rw [Topology.IsInducing.isCompact_iff Topology.IsInducing.subtypeVal]
      have himg : Subtype.val '' K = closure (D ∩ Metric.ball (0 : E) ρ) :=
        Set.image_preimage_eq_iff.mpr (by simpa using hcl_sub)
      rwa [himg]
    have hK_nhds : K ∈ 𝓝 (⟨0, h0⟩ : ↥D) := by
      have hopen : IsOpen (Subtype.val ⁻¹' Metric.ball (0 : E) ρ : Set ↥D) :=
        Metric.isOpen_ball.preimage continuous_subtype_val
      have hmem : (⟨0, h0⟩ : ↥D) ∈ Subtype.val ⁻¹' Metric.ball (0 : E) ρ :=
        Metric.mem_ball_self hρ
      refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun y hy ↦ subset_closure ⟨y.2, hy⟩
    exact h0_notLC K hK_nhds hK_comp
  let tower : (j : ℕ) → { d : ℝ × (ℕ → E) // 0 < d.1 ∧
      (∀ m, d.2 m ∈ D ∧ dist (0 : E) (d.2 m) < (2⁻¹ : ℝ) ^ (j + 3)) ∧
      (∀ m n, m ≠ n → d.1 ≤ dist (d.2 m) (d.2 n)) } :=
    Nat.rec
      (let h := exists_separated_seq_of_not_totallyBounded (hnotTB ((2⁻¹ : ℝ) ^ 3) (by positivity))
       let δ := h.choose
       let b := h.choose_spec.2.choose
       ⟨(δ, b), h.choose_spec.1,
         fun m ↦ ⟨(h.choose_spec.2.choose_spec.1 m).1, by
           have := (h.choose_spec.2.choose_spec.1 m).2
           rwa [Metric.mem_ball, dist_comm] at this⟩,
         h.choose_spec.2.choose_spec.2⟩)
      (fun j prev ↦
        let ρ : ℝ := min ((2⁻¹ : ℝ) ^ (j + 4)) ((2⁻¹ : ℝ) ^ (j + 5) * prev.1.1)
        have hρ : 0 < ρ := lt_min (by positivity) (mul_pos (by positivity) prev.2.1)
        let h := exists_separated_seq_of_not_totallyBounded (hnotTB ρ hρ)
        let δ := h.choose
        let b := h.choose_spec.2.choose
        ⟨(δ, b), h.choose_spec.1,
          fun m ↦ ⟨(h.choose_spec.2.choose_spec.1 m).1, by
            have := (h.choose_spec.2.choose_spec.1 m).2
            rw [Metric.mem_ball, dist_comm] at this
            exact lt_of_lt_of_le this (min_le_left _ _)⟩,
          h.choose_spec.2.choose_spec.2⟩)
  let δ : ℕ → ℝ := fun j ↦ (tower j).1.1
  let b : ℕ → ℕ → E := fun j ↦ (tower j).1.2
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ (tower j).2.1
  have hb_mem : ∀ j m, b j m ∈ D := fun j m ↦ ((tower j).2.2.1 m).1
  have hb_ball : ∀ j m, dist (0 : E) (b j m) < (2⁻¹ : ℝ) ^ (j + 3) := fun j m ↦
    ((tower j).2.2.1 m).2
  have hb_sep : ∀ j m n, m ≠ n → δ j ≤ dist (b j m) (b j n) := fun j ↦ (tower j).2.2.2
  have hb_succ_delta : ∀ j m, dist (0 : E) (b (j + 1) m) < (2⁻¹ : ℝ) ^ (j + 5) * δ j := fun j m ↦ by
    let ρ : ℝ := min ((2⁻¹ : ℝ) ^ (j + 4)) ((2⁻¹ : ℝ) ^ (j + 5) * δ j)
    have hρ : 0 < ρ := lt_min (by positivity) (mul_pos (by positivity) (hδ_pos j))
    have hmem :=
      ((exists_separated_seq_of_not_totallyBounded (hnotTB ρ hρ)).choose_spec.2.choose_spec.1 m).2
    rw [Metric.mem_ball, dist_comm] at hmem
    exact lt_of_lt_of_le hmem (min_le_right _ _)
  let η : ℕ → ℝ := fun j ↦ min ((2⁻¹ : ℝ) ^ (j + 5) * δ j) ((2⁻¹ : ℝ) ^ (j + 4) * δ (j + 1))
  have hη_pos : ∀ j, 0 < η j := fun j ↦
    lt_min (mul_pos (by positivity) (hδ_pos j)) (mul_pos (by positivity) (hδ_pos (j + 1)))
  refine ⟨η, hη_pos, fun K hK ↦ ?_⟩
  let I : ℕ → Set ℝ := fun j ↦ Set.Icc ((2⁻¹ : ℝ) ^ (j + 1)) ((2⁻¹ : ℝ) ^ j)
  have hI_comp : ∀ j, IsCompact (I j) := fun _ ↦ isCompact_Icc
  let A : ℕ → Set E := fun j ↦ (fun p : ℝ × E ↦ (2 / p.1) • p.2) '' (I j ×ˢ K)
  have hA_comp : ∀ j, IsCompact (A j) := fun j ↦ by
    refine ((hI_comp j).prod hK).image_of_continuousOn ?_
    refine ContinuousOn.smul (continuousOn_const.div continuousOn_fst ?_) continuousOn_snd
    rintro ⟨t, _⟩ ⟨ht, _⟩
    exact ne_of_gt (lt_of_lt_of_le (by positivity) ht.1)
  let B : ℕ → E → Set E := fun j x ↦
    (fun q : (ℝ × ℝ) × E ↦ (2 / q.1.1) • (q.2 - (q.1.1 * q.1.2) • x)) ''
      ((I j ×ˢ Set.Icc (0 : ℝ) (1 / 2)) ×ˢ K)
  have hB_comp : ∀ j x, IsCompact (B j x) := fun j x ↦ by
    refine (((hI_comp j).prod isCompact_Icc).prod hK).image_of_continuousOn ?_
    have hq11 : Continuous (fun q : (ℝ × ℝ) × E ↦ q.1.1) := continuous_fst.comp continuous_fst
    have hq12 : Continuous (fun q : (ℝ × ℝ) × E ↦ q.1.2) := continuous_snd.comp continuous_fst
    refine ContinuousOn.smul (continuousOn_const.div hq11.continuousOn ?_)
      (continuous_snd.sub ((hq11.mul hq12).smul continuous_const)).continuousOn
    rintro ⟨⟨t, _⟩, _⟩ ⟨⟨ht, _⟩, _⟩
    exact ne_of_gt (lt_of_lt_of_le (by positivity) ht.1)
  let pick : (j : ℕ) → { m : ℕ // ∀ w ∈ A j, δ j / 4 ≤ dist (b j m) w } :=
    Nat.rec
      (let h := exists_index_forall_le_dist_of_isCompact (hδ_pos 0) (hb_sep 0) (hA_comp 0)
       ⟨h.choose, h.choose_spec⟩)
      (fun j prev ↦
        let h := exists_index_forall_le_dist_of_isCompact (hδ_pos (j + 1)) (hb_sep (j + 1))
          ((hA_comp (j + 1)).union (hB_comp j (b j prev.1)))
        ⟨h.choose, fun w hw ↦ h.choose_spec w (Or.inl hw)⟩)
  let x : ℕ → E := fun j ↦ b j (pick j).1
  have hx_A : ∀ j, ∀ w ∈ A j, δ j / 4 ≤ dist (x j) w := fun j ↦ (pick j).2
  have hx_B : ∀ j, ∀ w ∈ B j (x j), δ (j + 1) / 4 ≤ dist (x (j + 1)) w := fun j w hw ↦
    (exists_index_forall_le_dist_of_isCompact (hδ_pos (j + 1)) (hb_sep (j + 1))
      ((hA_comp (j + 1)).union (hB_comp j (x j)))).choose_spec w (Or.inr hw)
  let P : ℕ → Set.Icc (0 : ℝ) 1 → E := fun j ↦ convexTwoSeg (x j) (x (j + 1))
  have hP_match : ∀ j, P (j + 1) 1 = P j 0 := fun j ↦ by
    dsimp only [P, convexTwoSeg]
    split_ifs with h1 h2 h3
    · norm_num at h1
    · norm_num at h1
    · simp
    · norm_num at h3
  obtain ⟨γ, hγ_cont, hγ_val⟩ := glue_dyadic_paths P (fun j ↦ continuous_convexTwoSeg _ _) hP_match
  refine ⟨γ, hγ_cont, fun t ↦ ?_, fun j t hlo hhi ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := dyadicIdx_spec t
    obtain ⟨u, hu⟩ := hγ_val (dyadicIdx t) t hlo.le hhi
    rw [hu]
    exact convexTwoSeg_mem hD_conv h0 (hb_mem _ _) (hb_mem _ _) u
  · obtain ⟨u, hu⟩ := hγ_val j t hlo hhi
    rw [hu]
    have hpow : (2⁻¹ : ℝ) ^ (j + 3) + (2⁻¹ : ℝ) ^ (j + 3) = (2⁻¹ : ℝ) ^ (j + 2) := by
      rw [pow_succ]; ring
    have hsmall : dist (0 : E) (P j u) < (2⁻¹ : ℝ) ^ (j + 2) := by
      dsimp only [P, convexTwoSeg]
      have hx1 : frechetDist p 0 (x j) < (2⁻¹ : ℝ) ^ (j + 3) := hb_ball j _
      have hx2 : frechetDist p 0 (x (j + 1)) < (2⁻¹ : ℝ) ^ (j + 3) :=
        lt_of_lt_of_le (hb_ball (j + 1) _)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
      split_ifs with hle
      · calc dist (0 : E) (u.1 • x j + (1 / 2 : ℝ) • x (j + 1))
            ≤ dist (0 : E) (u.1 • x j) +
                dist (u.1 • x j) (u.1 • x j + (1 / 2 : ℝ) • x (j + 1)) :=
              dist_triangle _ _ _
          _ = frechetDist p 0 (u.1 • x j) + frechetDist p 0 ((1 / 2 : ℝ) • x (j + 1)) := by
              rw [frechetMetricSpace_dist, frechetMetricSpace_dist,
                ← frechetDist_add_right p 0 ((1 / 2 : ℝ) • x (j + 1)) (u.1 • x j),
                zero_add, add_comm ((1 / 2 : ℝ) • x (j + 1))]
          _ ≤ frechetDist p 0 (x j) + frechetDist p 0 (x (j + 1)) :=
              add_le_add (frechetDist_smul_le p u.2.1 u.2.2 _)
                (frechetDist_smul_le p (by norm_num) (by norm_num) _)
          _ < (2⁻¹ : ℝ) ^ (j + 2) := by linarith
      · calc dist (0 : E) ((1 / 2 : ℝ) • x j + (1 - u.1) • x (j + 1))
            ≤ dist (0 : E) ((1 / 2 : ℝ) • x j) +
                dist ((1 / 2 : ℝ) • x j) ((1 / 2 : ℝ) • x j + (1 - u.1) • x (j + 1)) :=
              dist_triangle _ _ _
          _ = frechetDist p 0 ((1 / 2 : ℝ) • x j) + frechetDist p 0 ((1 - u.1) • x (j + 1)) := by
              rw [frechetMetricSpace_dist, frechetMetricSpace_dist,
                ← frechetDist_add_right p 0 ((1 - u.1) • x (j + 1)) ((1 / 2 : ℝ) • x j),
                zero_add, add_comm ((1 - u.1) • x (j + 1))]
          _ ≤ frechetDist p 0 (x j) + frechetDist p 0 (x (j + 1)) :=
              add_le_add (frechetDist_smul_le p (by norm_num) (by norm_num) _)
                (frechetDist_smul_le p (by linarith [u.2.2]) (by linarith [u.2.1]) _)
          _ < (2⁻¹ : ℝ) ^ (j + 2) := by linarith
    refine ⟨hsmall, fun e he ↦ ?_⟩
    have ht_pos : 0 < t.1 := t.2.1
    have ht_half_le : t.1 / 2 ≤ 1 := by linarith [t.2.2]
    dsimp only [P, convexTwoSeg]
    split_ifs with hle
    · have hw : (2 / t.1) • (e - (t.1 * u.1) • x j) ∈ B j (x j) :=
        ⟨((t.1, u.1), e), ⟨⟨⟨hlo, hhi⟩, ⟨u.2.1, hle⟩⟩, he⟩, rfl⟩
      have hfar : δ (j + 1) / 4 ≤ dist (x (j + 1)) ((2 / t.1) • (e - (t.1 * u.1) • x j)) :=
        hx_B j _ hw
      have hrew : t.1 • (u.1 • x j + (1 / 2 : ℝ) • x (j + 1)) - e =
          (t.1 / 2) • (x (j + 1) - (2 / t.1) • (e - (t.1 * u.1) • x j)) := by
        rw [smul_add, smul_smul, smul_smul, smul_sub, smul_smul,
          show (t.1 / 2) * (2 / t.1) = 1 by field_simp, one_smul,
          show t.1 * (1 / 2 : ℝ) = t.1 / 2 by ring]
        abel
      have hge := frechetDist_smul_ge p (by positivity : 0 ≤ t.1 / 2) ht_half_le
        (x (j + 1) - (2 / t.1) • (e - (t.1 * u.1) • x j))
      have hd_eq : dist (t.1 • (u.1 • x j + (1 / 2 : ℝ) • x (j + 1))) e =
          frechetDist p 0 ((t.1 / 2) • (x (j + 1) - (2 / t.1) • (e - (t.1 * u.1) • x j))) := by
        conv_lhs => rw [frechetMetricSpace_dist, frechetDist_sub_eq, hrew]
      have hd_base : frechetDist p 0 (x (j + 1) - (2 / t.1) • (e - (t.1 * u.1) • x j)) =
          dist (x (j + 1)) ((2 / t.1) • (e - (t.1 * u.1) • x j)) := by
        conv_rhs => rw [frechetMetricSpace_dist, frechetDist_sub_eq]
      rw [hd_eq]; rw [hd_base] at hge
      have hlow : (2⁻¹ : ℝ) ^ (j + 4) * δ (j + 1) ≤ (t.1 / 2) * (δ (j + 1) / 4) := by
        have hpow4 : (2⁻¹ : ℝ) ^ (j + 4) = ((2⁻¹ : ℝ) ^ (j + 1) / 2) * (1 / 4) := by
          rw [pow_add]; norm_num; ring
        rw [hpow4]
        have hδp : 0 ≤ δ (j + 1) := (hδ_pos (j + 1)).le
        nlinarith
      exact (min_le_right _ _).trans
        (hlow.trans ((mul_le_mul_of_nonneg_left hfar (by positivity)).trans hge))
    · have hw : (2 / t.1) • e ∈ A j := ⟨(t.1, e), ⟨⟨hlo, hhi⟩, he⟩, rfl⟩
      have hfar : δ j / 4 ≤ dist (x j) ((2 / t.1) • e) := hx_A j _ hw
      have hrew1 : (t.1 / 2) • x j - e = (t.1 / 2) • (x j - (2 / t.1) • e) := by
        rw [smul_sub, smul_smul]
        have hmul : (t.1 / 2) * (2 / t.1) = 1 := by field_simp
        rw [hmul, one_smul]
      have hge := frechetDist_smul_ge p (by positivity : 0 ≤ t.1 / 2) ht_half_le
        (x j - (2 / t.1) • e)
      have hmain : (2⁻¹ : ℝ) ^ (j + 4) * δ j ≤ dist ((t.1 / 2) • x j) e := by
        rw [frechetMetricSpace_dist, frechetDist_sub_eq, hrew1]
        have hd_base : frechetDist p 0 (x j - (2 / t.1) • e) = dist (x j) ((2 / t.1) • e) := by
          conv_rhs => rw [frechetMetricSpace_dist, frechetDist_sub_eq]
        rw [hd_base] at hge
        have hpow4 : (2⁻¹ : ℝ) ^ (j + 4) = ((2⁻¹ : ℝ) ^ (j + 1) / 2) * (1 / 4) := by
          rw [pow_add]; norm_num; ring
        have hlow : (2⁻¹ : ℝ) ^ (j + 4) * δ j ≤ (t.1 / 2) * (δ j / 4) := by
          rw [hpow4]; have := (hδ_pos j).le; nlinarith
        exact hlow.trans ((mul_le_mul_of_nonneg_left hfar (by positivity)).trans hge)
      have hpert : dist (t.1 • ((1 / 2 : ℝ) • x j + (1 - u.1) • x (j + 1))) ((t.1 / 2) • x j) <
          (2⁻¹ : ℝ) ^ (j + 5) * δ j := by
        have hdiff : t.1 • ((1 / 2 : ℝ) • x j + (1 - u.1) • x (j + 1)) - (t.1 / 2) • x j =
            (t.1 * (1 - u.1)) • x (j + 1) := by
          rw [smul_add, smul_smul, smul_smul]; ring_nf; abel
        rw [frechetMetricSpace_dist, frechetDist_sub_eq, hdiff]
        have hc0 : 0 ≤ t.1 * (1 - u.1) := mul_nonneg ht_pos.le (by linarith [u.2.2])
        have hc1 : t.1 * (1 - u.1) ≤ 1 := by nlinarith [t.2.1, t.2.2, u.2.1, u.2.2]
        exact (frechetDist_smul_le p hc0 hc1 _).trans_lt (hb_succ_delta j _)
      have htri := dist_triangle ((t.1 / 2) • x j)
        (t.1 • ((1 / 2 : ℝ) • x j + (1 - u.1) • x (j + 1))) e
      rw [dist_comm ((t.1 / 2) • x j) (t.1 • _)] at htri
      have hpow5 : (2⁻¹ : ℝ) ^ (j + 4) * δ j - (2⁻¹ : ℝ) ^ (j + 5) * δ j =
          (2⁻¹ : ℝ) ^ (j + 5) * δ j := by
        rw [show j + 5 = (j + 4) + 1 by omega, pow_succ]; ring
      exact (min_le_left _ _).trans (by linarith)

/-! ### 3. Lipschitz Cover Radius, Continuous Scale, and Discrete-Cells Theorem -/

private lemma exists_lipschitz_cover_radius {X : Type u} [MetricSpace X] [Nonempty X]
    {𝒰 : Set (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ) :
    ∃ r : X → ℝ, (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1 / 2) ∧
      (∀ x y, |r x - r y| ≤ (1 / 2) * dist x y) ∧
      ∀ x, ∃ U ∈ 𝒰, Metric.ball x (r x) ⊆ U := by
  classical
  let φ : Set X → X → ℝ := fun U x ↦
    if U = Set.univ then 1 else min 1 (Metric.infDist x Uᶜ)
  have hφ_le_one : ∀ U x, φ U x ≤ 1 := fun U x ↦ by
    by_cases hU : U = Set.univ <;> simp [φ, hU]
  have hφ_lip : ∀ U x y, φ U x ≤ φ U y + dist x y := fun U x y ↦ by
    dsimp only [φ]
    split_ifs with hU
    · linarith [dist_nonneg (x := x) (y := y)]
    · have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)
      rcases min_cases (1 : ℝ) (Metric.infDist y Uᶜ) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
      · exact (min_le_right _ _).trans htri
  have hφ_pos : ∀ U ∈ 𝒰, ∀ x ∈ U, 0 < φ U x := fun U hU x hx ↦ by
    dsimp only [φ]
    split_ifs with hUuniv
    · exact zero_lt_one
    · refine lt_min zero_lt_one ?_
      have hne : Uᶜ.Nonempty := by rw [Set.nonempty_compl]; exact hUuniv
      rw [← (h𝒰_open U hU).isClosed_compl.notMem_iff_infDist_pos hne]
      exact fun hxc ↦ hxc hx
  have hφ_ball : ∀ U ∈ 𝒰, ∀ x y, dist x y < φ U x → y ∈ U := fun U _ x y hlt ↦ by
    dsimp only [φ] at hlt
    split_ifs at hlt with hUuniv
    · simp [hUuniv]
    · by_contra hy
      have hyc : y ∈ Uᶜ := hy
      linarith [Metric.infDist_le_dist_of_mem (s := Uᶜ) (x := x) hyc,
        lt_of_lt_of_le hlt (min_le_right 1 (Metric.infDist x Uᶜ))]
  have h𝒰_ne : 𝒰.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨U, hU, -⟩ := Set.mem_sUnion.mp (h𝒰_cover ▸ Set.mem_univ x₀)
    exact ⟨U, hU⟩
  let S : X → ℝ := fun x ↦ sSup ((fun U ↦ φ U x) '' 𝒰)
  have hS_bdd : ∀ x, BddAbove ((fun U ↦ φ U x) '' 𝒰) := fun x ↦
    ⟨1, by rintro _ ⟨U, -, rfl⟩; exact hφ_le_one U x⟩
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰_cover ▸ Set.mem_univ x)
    exact lt_of_lt_of_le (hφ_pos U hU x hxU) (le_csSup (hS_bdd x) ⟨U, hU, rfl⟩)
  have hS_le_one : ∀ x, S x ≤ 1 := fun x ↦
    csSup_le (h𝒰_ne.image _) (by rintro _ ⟨U, -, rfl⟩; exact hφ_le_one U x)
  have hS_lip : ∀ x y, S x ≤ S y + dist x y := fun x y ↦
    csSup_le (h𝒰_ne.image _) (by
      rintro _ ⟨U, hU, rfl⟩
      linarith [hφ_lip U x y, le_csSup (hS_bdd y) ⟨U, hU, rfl⟩])
  let r : X → ℝ := fun x ↦ S x / 2
  refine ⟨r, fun x ↦ half_pos (hS_pos x), fun x ↦ by dsimp [r]; linarith [hS_le_one x],
    fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_le]
    have h1 := hS_lip x y; have h2 := hS_lip y x; rw [dist_comm] at h2
    constructor <;> dsimp [r] <;> linarith
  · obtain ⟨_, ⟨U, hU, rfl⟩, hUgt⟩ :=
      (lt_csSup_iff (hS_bdd x) (h𝒰_ne.image _)).mp (half_lt_self (hS_pos x))
    refine ⟨U, hU, fun y hy ↦ ?_⟩
    have hdist : dist x y < r x := by simpa [Metric.mem_ball, dist_comm] using hy
    exact hφ_ball U hU x y (hdist.trans hUgt)

private lemma exists_continuous_scale_of_radius {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T0Space E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) {D : Set E}
    {r : ↥D → ℝ} (hr_cont : Continuous r) (hr_pos : ∀ x, 0 < r x) (hr_le : ∀ x, r x ≤ 1 / 2) :
    let _ : MetricSpace E := frechetMetricSpace hp
    ∃ α : ↥D → ℝ, Continuous α ∧ (∀ x, 0 < α x) ∧ (∀ x, α x ≤ r x / 32) ∧
      ∀ x : ↥D, frechetDist p 0 (α x • x.1) < r x / 4 := by
  let _ : MetricSpace E := frechetMetricSpace hp
  let term : ℕ → ↥D → ℝ := fun k x ↦ max 0 ((1 / 2 : ℝ) ^ k - r x / 64) * p k x.1
  have hterm_zero : ∀ x : ↥D, ∀ N : ℕ, (1 / 2 : ℝ) ^ N ≤ r x / 64 →
      ∀ k ≥ N, term k x = 0 := fun x N hN k hk ↦ by
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hle : (1 / 2 : ℝ) ^ k - r x / 64 ≤ 0 := by linarith
    simp only [term, max_eq_left hle, zero_mul]
  let M : ↥D → ℝ := fun x ↦ 1 + ∑' k : ℕ, term k x
  have hM_ge_one : ∀ x, 1 ≤ M x := fun x ↦ by
    have hnn : 0 ≤ ∑' k : ℕ, term k x :=
      tsum_nonneg fun k ↦ mul_nonneg (le_max_left _ _) (apply_nonneg _ _)
    linarith
  have hM_cont : Continuous M := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let U : Set ↥D := { x | r x₀ / 2 < r x }
    have hU_open : IsOpen U := isOpen_lt continuous_const hr_cont
    have hx₀_U : x₀ ∈ U := half_lt_self (hr_pos x₀)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < r x₀ / 128 by linarith [hr_pos x₀])
      (by norm_num : (1 / 2 : ℝ) < 1)
    have heq_on : Set.EqOn M (fun x ↦ 1 + ∑ k ∈ Finset.range N, term k x) U := fun x hx ↦ by
      dsimp only [M]
      congr 1
      refine tsum_eq_sum fun k hk ↦ hterm_zero x N ?_ k (not_lt.mp (by simpa using hk))
      have : r x₀ / 2 < r x := hx
      linarith
    have hfin_cont : Continuous (fun x : ↥D ↦ 1 + ∑ k ∈ Finset.range N, term k x) :=
      continuous_const.add (continuous_finsetSum _ fun k _ ↦
        (continuous_const.max (continuous_const.sub (hr_cont.div_const 64))).mul
          ((hp.continuous_seminorm k).comp continuous_subtype_val))
    exact (hfin_cont.continuousOn.congr (fun x hx ↦ heq_on hx)).continuousAt
      (hU_open.mem_nhds hx₀_U)
  let α : ↥D → ℝ := fun x ↦ r x / (32 * M x)
  have hα_cont : Continuous α :=
    hr_cont.div (continuous_const.mul hM_cont) fun x ↦ by linarith [hM_ge_one x]
  have hα_pos : ∀ x, 0 < α x := fun x ↦ div_pos (hr_pos x) (by linarith [hM_ge_one x])
  have hα_le : ∀ x, α x ≤ r x / 32 := fun x ↦ by
    dsimp only [α]
    rw [div_le_div_iff₀ (by linarith [hM_ge_one x]) (by norm_num)]
    nlinarith [hr_pos x, hM_ge_one x]
  refine ⟨α, hα_cont, hα_pos, hα_le, fun x ↦ ?_⟩
  have hex : ∃ N : ℕ, (1 / 2 : ℝ) ^ N ≤ r x / 32 := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < r x / 32 by linarith [hr_pos x])
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨N, hN.le⟩
  classical
  let N : ℕ := Nat.find hex
  have hN_le : (1 / 2 : ℝ) ^ N ≤ r x / 32 := Nat.find_spec hex
  have hN_min : ∀ k < N, r x / 32 < (1 / 2 : ℝ) ^ k := fun k hk ↦ not_le.mp (Nat.find_min hex hk)
  have htail := frechetDist_le_range_add_tail p 0 (α x • x.1) N
  have hterm_summ : Summable fun k : ℕ ↦ term k x := by
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show 0 < r x / 64 by linarith [hr_pos x])
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact summable_of_ne_finset_zero (s := Finset.range N₀) fun k hk ↦
      hterm_zero x N₀ hN₀.le k (not_lt.mp (by simpa using hk))
  have hsum_le : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * min 1 (p k (0 - α x • x.1)) ≤
      2 * α x * (∑ k ∈ Finset.range N, term k x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_gt : r x / 32 < (1 / 2 : ℝ) ^ k := hN_min k (Finset.mem_range.mp hk)
    have hcoeff : (1 / 2 : ℝ) ^ k ≤ 2 * max 0 ((1 / 2 : ℝ) ^ k - r x / 64) := by
      have hpos : (1 / 2 : ℝ) ^ k / 2 ≤ (1 / 2 : ℝ) ^ k - r x / 64 := by linarith
      have hmax : (1 / 2 : ℝ) ^ k - r x / 64 ≤ max 0 ((1 / 2 : ℝ) ^ k - r x / 64) :=
        le_max_right _ _
      linarith
    have hpk : min 1 (p k (0 - α x • x.1)) ≤ α x * p k x.1 := by
      rw [zero_sub, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (hα_pos x).le]
      exact min_le_right _ _
    calc (1 / 2 : ℝ) ^ k * min 1 (p k (0 - α x • x.1))
        ≤ (1 / 2 : ℝ) ^ k * (α x * p k x.1) := mul_le_mul_of_nonneg_left hpk (by positivity)
      _ ≤ (2 * max 0 ((1 / 2 : ℝ) ^ k - r x / 64)) * (α x * p k x.1) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (hα_pos x).le (apply_nonneg _ _))
      _ = 2 * α x * term k x := by dsimp [term]; ring
  have hpart_le : ∑ k ∈ Finset.range N, term k x ≤ M x := by
    have h1 := hterm_summ.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (le_max_left _ _) (apply_nonneg _ _)
    dsimp only [M]; linarith
  have h2αM : 2 * α x * M x = r x / 16 := by
    dsimp only [α]
    have hMpos : M x ≠ 0 := by linarith [hM_ge_one x]
    field_simp; ring
  have hmain : 2 * α x * (∑ k ∈ Finset.range N, term k x) ≤ r x / 16 := by
    calc 2 * α x * (∑ k ∈ Finset.range N, term k x)
        ≤ 2 * α x * M x := mul_le_mul_of_nonneg_left hpart_le (by linarith [hα_pos x])
      _ = r x / 16 := h2αM
  have hr_pos' := hr_pos x
  have _ := hr_le x
  linarith

/-! ### 4. Main Discrete-Cells Theorem and Compact Infinite-Dimensional Core -/

private lemma hasTorunczykDiscreteCellsProperty_of_closed_convex_zero
    {E : Type u} [AddCommGroup E] [Module ℝ E] [tE : TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    {D : Set E} (hD_cl : IsClosed D) (hD_conv : Convex ℝ D) (h0 : (0 : E) ∈ D)
    (h0_notLC : ∀ K ∈ 𝓝 (⟨0, h0⟩ : ↥D), ¬ IsCompact K) :
    HasTorunczykDiscreteCellsProperty ↥D := by
  obtain ⟨p, hp⟩ := exists_countable_seminormFamily E
  let _ : MetricSpace E := frechetMetricSpace hp
  have _ : Nonempty ↥D := ⟨⟨0, h0⟩⟩
  obtain ⟨η, hη_pos, hcurve⟩ := exists_convex_curve_avoiding_isCompact hp hD_cl hD_conv h0 h0_notLC
  intro 𝒰 h𝒰_open h𝒰_cover f hf
  obtain ⟨r, hr_pos, hr_le, hr_lip, hr_ball⟩ := exists_lipschitz_cover_radius h𝒰_open h𝒰_cover
  have hr_cont : Continuous r := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨2 * ε, by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]; linarith [hr_lip y x]
  obtain ⟨α, hα_cont, hα_pos, hα_le, hα_smul⟩ :=
    exists_continuous_scale_of_radius hp hr_cont hr_pos hr_le
  have hα_le_quarter : ∀ x : ↥D, α x ≤ 1 / 4 := fun x ↦ by linarith [hα_le x, hr_le x]
  have hα_mem_Ioc : ∀ x : ↥D, α x ∈ Set.Ioc (0 : ℝ) 1 := fun x ↦
    ⟨hα_pos x, by linarith [hα_le_quarter x]⟩
  let step : (n : ℕ) →
      { g : Fin n → HilbertCube → ↥D //
        (∀ i, Continuous (g i)) ∧
        (∀ (i : Fin n) (z : HilbertCube), dist (f i.1 z) (g i z) < r (f i.1 z)) ∧
        (∀ (i : Fin n) (z : HilbertCube),
          ∃ w ∈ D, (g i z).1 = (1 - α (f i.1 z)) • (f i.1 z).1 + α (f i.1 z) • w ∧
            frechetDist p 0 w < α (f i.1 z) / 2) ∧
        (∀ (i j : Fin n), i < j → ∀ (k : ℕ) (z w : HilbertCube),
          (2⁻¹ : ℝ) ^ (k + 1) ≤ α (f j.1 z) → α (f j.1 z) ≤ (2⁻¹ : ℝ) ^ k →
            η k ≤ dist (g j z) (g i w)) } :=
    Nat.rec
      ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
      fun n prev ↦
        let prevUnion : Set E := ⋃ i : Fin n, Subtype.val '' Set.range (prev.1 i)
        have hprev_comp : IsCompact prevUnion :=
          isCompact_iUnion fun i ↦ (isCompact_range (prev.2.1 i)).image continuous_subtype_val
        let fnImg : Set E := Subtype.val '' Set.range (f n)
        have hfn_comp : IsCompact fnImg := (isCompact_range (hf n)).image continuous_subtype_val
        let En : Set E :=
          (fun q : (ℝ × E) × E ↦ q.2 - (1 - q.1.1) • q.1.2) ''
            ((Set.Icc (0 : ℝ) 1 ×ˢ fnImg) ×ˢ prevUnion)
        have hEn_comp : IsCompact En :=
          ((isCompact_Icc.prod hfn_comp).prod hprev_comp).image
            (continuous_snd.sub ((continuous_const.sub (continuous_fst.comp continuous_fst)).smul
              (continuous_snd.comp continuous_fst)))
        let hc := hcurve En hEn_comp
        let γ := hc.choose
        let hγ_cont : Continuous γ := hc.choose_spec.1
        let hγ_mem : ∀ t, γ t ∈ D := hc.choose_spec.2.1
        let hγ_spec := hc.choose_spec.2.2
        let gn_val : HilbertCube → E := fun z ↦
          (1 - α (f n z)) • (f n z).1 + α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩
        have hgn_mem : ∀ z, gn_val z ∈ D := fun z ↦
          hD_conv (f n z).2 (hγ_mem _) (by linarith [hα_le_quarter (f n z)])
            (hα_pos _).le (by ring)
        let gn : HilbertCube → ↥D := fun z ↦ ⟨gn_val z, hgn_mem z⟩
        have hgn_cont : Continuous gn := by
          refine Continuous.subtype_mk ?_ hgn_mem
          exact ((continuous_const.sub (hα_cont.comp (hf n))).smul
            (continuous_subtype_val.comp (hf n))).add
            ((hα_cont.comp (hf n)).smul (hγ_cont.comp ((hα_cont.comp (hf n)).subtype_mk _)))
        have hgn_w : ∀ z, frechetDist p 0 (γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩) < α (f n z) / 2 :=
          fun z ↦ by
            let t : Set.Ioc (0 : ℝ) 1 := ⟨α (f n z), hα_mem_Ioc (f n z)⟩
            obtain ⟨hlo, hhi⟩ := dyadicIdx_spec t
            have h1 := (hγ_spec (dyadicIdx t) t hlo.le hhi).1
            have hpow : (2⁻¹ : ℝ) ^ (dyadicIdx t + 2) = (2⁻¹ : ℝ) ^ (dyadicIdx t + 1) / 2 := by
              rw [pow_succ]; ring
            change frechetDist p 0 (γ t) < t.1 / 2
            change frechetDist p 0 (γ t) < (2⁻¹ : ℝ) ^ (dyadicIdx t + 2) at h1
            linarith
        have hgn_close : ∀ z, dist (f n z) (gn z) < r (f n z) := fun z ↦ by
          change frechetDist p (f n z).1 (gn_val z) < r (f n z)
          have hdiff : gn_val z - (f n z).1 =
              α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩ - α (f n z) • (f n z).1 := by
            dsimp only [gn_val]; rw [sub_smul, one_smul]; abel
          rw [frechetDist_comm, frechetDist_sub_eq, hdiff]
          have htri : frechetDist p 0
              (α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩ - α (f n z) • (f n z).1) ≤
              frechetDist p 0 (α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩) +
                frechetDist p 0 (α (f n z) • (f n z).1) := by
            have h1 := frechetDist_triangle p 0
              (α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩)
              (α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩ - α (f n z) • (f n z).1)
            have h2 : frechetDist p (α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩)
                (α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩ - α (f n z) • (f n z).1) =
                frechetDist p 0 (α (f n z) • (f n z).1) := by
              rw [frechetDist_sub_eq, sub_sub_cancel]
            linarith
          have hsmul1 : frechetDist p 0
              (α (f n z) • γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩) ≤
              frechetDist p 0 (γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩) :=
            frechetDist_smul_le p (hα_pos _).le (by linarith [hα_le_quarter (f n z)]) _
          have hsmul2 := hα_smul (f n z)
          have hw := hgn_w z
          have hαle := hα_le (f n z)
          linarith [hr_pos (f n z)]
        have hgn_sep : ∀ (i : Fin n) (k : ℕ) (z w : HilbertCube),
            (2⁻¹ : ℝ) ^ (k + 1) ≤ α (f n z) → α (f n z) ≤ (2⁻¹ : ℝ) ^ k →
              η k ≤ dist (gn z) (prev.1 i w) := fun i k z w hlo hhi ↦ by
          let t : Set.Ioc (0 : ℝ) 1 := ⟨α (f n z), hα_mem_Ioc (f n z)⟩
          have hmem : (prev.1 i w).1 - (1 - α (f n z)) • (f n z).1 ∈ En :=
            ⟨((α (f n z), (f n z).1), (prev.1 i w).1),
              ⟨⟨⟨(hα_pos _).le, by linarith [hα_le_quarter (f n z)]⟩, ⟨f n z, ⟨z, rfl⟩, rfl⟩⟩,
                Set.mem_iUnion.mpr ⟨i, ⟨prev.1 i w, ⟨w, rfl⟩, rfl⟩⟩⟩, rfl⟩
          have hsep := (hγ_spec k t hlo hhi).2 _ hmem
          have heq : dist (gn z) (prev.1 i w) =
              dist (t.1 • γ t) ((prev.1 i w).1 - (1 - α (f n z)) • (f n z).1) := by
            change frechetDist p (gn_val z) (prev.1 i w).1 =
              frechetDist p (t.1 • γ t) ((prev.1 i w).1 - (1 - α (f n z)) • (f n z).1)
            rw [frechetDist_sub_eq p (gn_val z), frechetDist_sub_eq p (t.1 • γ t)]
            have hsub : gn_val z - (prev.1 i w).1 =
                t.1 • γ t - ((prev.1 i w).1 - (1 - α (f n z)) • (f n z).1) := by
              dsimp only [gn_val, t]; abel
            rw [hsub]
          rwa [heq]
        ⟨Fin.snoc prev.1 gn,
          fun i ↦ Fin.lastCases (by simpa using hgn_cont) (fun j ↦ by simpa using prev.2.1 j) i,
          fun i z ↦ Fin.lastCases (by simpa using hgn_close z)
            (fun j ↦ by simpa using prev.2.2.1 j z) i,
          fun i z ↦ Fin.lastCases
            (by simpa using (show ∃ w ∈ D, gn_val z =
                (1 - α (f n z)) • (f n z).1 + α (f n z) • w ∧ frechetDist p 0 w < α (f n z) / 2
              from ⟨γ ⟨α (f n z), hα_mem_Ioc (f n z)⟩, hγ_mem _, rfl, hgn_w z⟩))
            (fun j ↦ by simpa using prev.2.2.2.1 j z) i,
          fun i j hij k z w hlo hhi ↦ by
            induction j using Fin.lastCases with
            | last =>
              induction i using Fin.lastCases with
              | last => exact absurd hij (lt_irrefl _)
              | cast i' => simpa using hgn_sep i' k z w hlo hhi
            | cast j' =>
              induction i using Fin.lastCases with
              | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
              | cast i' =>
                simp only [Fin.snoc_castSucc]
                exact prev.2.2.2.2 i' j' hij k z w hlo hhi⟩
  have hstep_compat : ∀ (n : ℕ) (i : Fin n), (step (n + 1)).1 i.castSucc = (step n).1 i :=
    fun n i ↦ by simp [step, Fin.snoc_castSucc]
  have hstep_le : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (step n).1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (step m).1 i := fun {m n} hmn ↦ by
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih => intro i; exact (hstep_compat k ⟨i.1, lt_of_lt_of_le i.2 hmk⟩).trans (ih i)
  let g : ℕ → HilbertCube → ↥D := fun n ↦ (step (n + 1)).1 (Fin.last n)
  have hg_close : ∀ n z, dist (f n z) (g n z) < r (f n z) := fun n z ↦
    (step (n + 1)).2.2.1 (Fin.last n) z
  have hg_form : ∀ n z, ∃ w ∈ D, (g n z).1 = (1 - α (f n z)) • (f n z).1 + α (f n z) • w ∧
      frechetDist p 0 w < α (f n z) / 2 := fun n z ↦ (step (n + 1)).2.2.2.1 (Fin.last n) z
  have hg_sep : ∀ {m n : ℕ}, m < n → ∀ (k : ℕ) (z w : HilbertCube),
      (2⁻¹ : ℝ) ^ (k + 1) ≤ α (f n z) → α (f n z) ≤ (2⁻¹ : ℝ) ^ k →
        η k ≤ dist (g n z) (g m w) := fun {m n} hmn k z w hlo hhi ↦ by
    have hm_eq : (step (n + 1)).1 ⟨m, Nat.lt_succ_of_lt hmn⟩ = g m :=
      hstep_le (Nat.succ_le_succ hmn.le) (Fin.last m)
    rw [← hm_eq]
    exact (step (n + 1)).2.2.2.2 ⟨m, Nat.lt_succ_of_lt hmn⟩ (Fin.last n) hmn k z w hlo hhi
  refine ⟨g, fun n ↦ (step (n + 1)).2.1 (Fin.last n), fun n z ↦ ?_, ?_⟩
  · obtain ⟨U, hU, hball⟩ := hr_ball (f n z)
    refine ⟨U, hU, hball (Metric.mem_ball_self (hr_pos _)), hball ?_⟩
    rw [Metric.mem_ball, dist_comm]; exact hg_close n z
  · intro p₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hα_cont.continuousAt (x := p₀))
      (α p₀ / 2) (half_pos (hα_pos p₀))
    have hsmul_cont : Continuous (fun a : ℝ ↦ a • p₀.1) := continuous_id.smul continuous_const
    obtain ⟨a₁, ha₁_pos, ha₁⟩ := Metric.continuousAt_iff.mp (hsmul_cont.continuousAt (x := (0 : ℝ)))
      (δ₁ / 8) (by positivity)
    let ε₁ : ℝ := δ₁ / 8
    let c₀ : ℝ := min (α p₀ / 2) (min a₁ (δ₁ / 4))
    have hc₀_pos : 0 < c₀ := lt_min (half_pos (hα_pos p₀)) (lt_min ha₁_pos (by positivity))
    have hα_lower : ∀ (n : ℕ) (z : HilbertCube), dist (g n z) p₀ < ε₁ → c₀ ≤ α (f n z) := by
      intro n z hgp
      by_contra hlt
      push Not at hlt
      obtain ⟨w, -, hgw, hw_small⟩ := hg_form n z
      let a : ℝ := α (f n z)
      have ha_pos : 0 < a := hα_pos (f n z)
      have ha_le : a ≤ 1 / 4 := hα_le_quarter (f n z)
      have h1a_pos : 0 < 1 - a := by linarith
      have h1a_inv_le : (1 - a)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1a_pos zero_lt_two]; linarith
      have hsolve : (f n z).1 - p₀.1 =
          (1 - a)⁻¹ • (((g n z).1 - p₀.1) + (a • p₀.1 - a • w)) := by
        have hstep1 : (1 - a) • ((f n z).1 - p₀.1) = ((g n z).1 - p₀.1) + (a • p₀.1 - a • w) := by
          rw [hgw]
          change (1 - a) • ((f n z).1 - p₀.1) =
            ((1 - a) • (f n z).1 + a • w - p₀.1) + (a • p₀.1 - a • w)
          rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
        rw [← hstep1, inv_smul_smul₀ h1a_pos.ne']
      have hdist_fp : dist (f n z) p₀ < δ₁ := by
        change frechetDist p (f n z).1 p₀.1 < δ₁
        rw [frechetDist_sub_eq, hsolve]
        have h1 := frechetDist_smul_le_two p (inv_nonneg.mpr h1a_pos.le) h1a_inv_le
          (((g n z).1 - p₀.1) + (a • p₀.1 - a • w))
        have htri1 : frechetDist p 0 (((g n z).1 - p₀.1) + (a • p₀.1 - a • w)) ≤
            frechetDist p 0 ((g n z).1 - p₀.1) + frechetDist p 0 (a • p₀.1 - a • w) := by
          have ht := frechetDist_triangle p 0 ((g n z).1 - p₀.1)
            (((g n z).1 - p₀.1) + (a • p₀.1 - a • w))
          have hsh : frechetDist p ((g n z).1 - p₀.1) (((g n z).1 - p₀.1) + (a • p₀.1 - a • w)) =
              frechetDist p 0 (a • p₀.1 - a • w) := by
            rw [← frechetDist_add_right p 0 (a • p₀.1 - a • w) ((g n z).1 - p₀.1),
              zero_add, add_comm]
          linarith
        have htri2 : frechetDist p 0 (a • p₀.1 - a • w) ≤
            frechetDist p 0 (a • p₀.1) + frechetDist p 0 (a • w) := by
          have ht := frechetDist_triangle p 0 (a • p₀.1) (a • p₀.1 - a • w)
          have hsh : frechetDist p (a • p₀.1) (a • p₀.1 - a • w) = frechetDist p 0 (a • w) := by
            rw [frechetDist_sub_eq, sub_sub_cancel]
          linarith
        have hb1 : frechetDist p 0 ((g n z).1 - p₀.1) < δ₁ / 8 := by
          rw [← frechetDist_sub_eq]; exact hgp
        have hb2 : frechetDist p 0 (a • p₀.1) < δ₁ / 8 := by
          have ha_lt_a1 : dist a 0 < a₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
            exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
          have := ha₁ ha_lt_a1
          simpa [frechetMetricSpace_dist, frechetDist_comm] using this
        have hb3 : frechetDist p 0 (a • w) < δ₁ / 8 := by
          have hle1 := frechetDist_smul_le p ha_pos.le (by linarith) w
          have ha_lt_d : a < δ₁ / 4 :=
            lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
          linarith
        linarith
      have hα_near := hδ₁ hdist_fp
      rw [Real.dist_eq, abs_lt] at hα_near
      have hc0_le : c₀ ≤ α p₀ / 2 := min_le_left _ _
      linarith
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hc₀_pos (by norm_num : (2⁻¹ : ℝ) < 1)
    let ηMin : ℝ := (Finset.range (J + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩ η
    have hηMin_pos : 0 < ηMin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hη_pos k
    let ε : ℝ := min ε₁ (ηMin / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hηMin_pos)
    refine ⟨Metric.ball p₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos, fun m hm n hn ↦ ?_⟩
    by_contra hne
    wlog hmn : m < n generalizing m n
    · exact this n hn m hm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hmn) (Ne.symm hne))
    obtain ⟨ym, hymV, w, rfl⟩ := hm
    obtain ⟨yn, hynV, z, rfl⟩ := hn
    have hgn_p : dist (g n z) p₀ < ε := by simpa [Metric.mem_ball] using hynV
    have hgm_p : dist (g m w) p₀ < ε := by simpa [Metric.mem_ball] using hymV
    have hα_ge : c₀ ≤ α (f n z) := hα_lower n z (lt_of_lt_of_le hgn_p (min_le_left _ _))
    let t : Set.Ioc (0 : ℝ) 1 := ⟨α (f n z), hα_mem_Ioc (f n z)⟩
    obtain ⟨hlo, hhi⟩ := dyadicIdx_spec t
    have hk_lt : dyadicIdx t < J + 1 := by
      by_contra hge; push Not at hge
      have hpow : (2⁻¹ : ℝ) ^ (dyadicIdx t) ≤ (2⁻¹ : ℝ) ^ (J + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      have hpow2 : (2⁻¹ : ℝ) ^ (J + 1) < (2⁻¹ : ℝ) ^ J :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self J)
      linarith
    have hη_le : ηMin ≤ η (dyadicIdx t) := Finset.inf'_le η (Finset.mem_range.mpr hk_lt)
    have hsep_dist : η (dyadicIdx t) ≤ dist (g n z) (g m w) :=
      hg_sep hmn (dyadicIdx t) z w hlo.le hhi
    have htri := dist_triangle (g n z) p₀ (g m w)
    rw [dist_comm p₀ (g m w)] at htri
    have hε2 : ε ≤ ηMin / 2 := min_le_right _ _
    linarith

/-- **Dobrowolski–Toruńczyk discrete-cells theorem for closed convex subsets of Fréchet spaces**:
every non-locally-compact closed convex subset `D` of a Fréchet space `E` satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty ↥D`. -/
theorem hasTorunczykDiscreteCellsProperty_of_closed_convex
    (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    {D : Set E} (hD_cl : IsClosed D) (hD_conv : Convex ℝ D)
    (hD_notLC : ¬ LocallyCompactSpace ↥D) :
    HasTorunczykDiscreteCellsProperty ↥D := by
  have hex : ∃ x₀ : ↥D, ∀ K ∈ 𝓝 x₀, ¬ IsCompact K := by
    by_contra! hlc
    let _ : WeaklyLocallyCompactSpace ↥D :=
      ⟨fun x ↦ let ⟨K, hKnhds, hKcomp⟩ := hlc x; ⟨K, hKcomp, hKnhds⟩⟩
    exact hD_notLC inferInstance
  obtain ⟨x₀, hx₀⟩ := hex
  let tr : E ≃ₜ E := Homeomorph.addLeft (-x₀.1)
  let D' : Set E := tr '' D
  have hD'_cl : IsClosed D' := tr.isClosedMap D hD_cl
  have hD'_conv : Convex ℝ D' := hD_conv.translate (-x₀.1)
  have h0_mem : (0 : E) ∈ D' := ⟨x₀.1, x₀.2, by simp [tr]⟩
  let eD : ↥D ≃ₜ ↥D' :=
    { toFun := fun x ↦ ⟨tr x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨tr.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := y.2
        rw [← hxy, tr.symm_apply_apply]
        exact hx⟩
      left_inv := fun x ↦ Subtype.ext (tr.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (tr.apply_symm_apply y.1)
      continuous_toFun := (tr.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (tr.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
        obtain ⟨x, hx, hxy⟩ := y.2
        dsimp only [Function.comp_apply]
        rw [← hxy, tr.symm_apply_apply]
        exact hx }
  have heD_x0 : eD x₀ = ⟨0, h0_mem⟩ := Subtype.ext (by simp [eD, tr])
  have h0_notLC : ∀ K ∈ 𝓝 (⟨0, h0_mem⟩ : ↥D'), ¬ IsCompact K := fun K hKnhds hKcomp ↦ by
    have hpre_nhds : eD ⁻¹' K ∈ 𝓝 x₀ :=
      eD.continuous.continuousAt.preimage_mem_nhds (by rwa [heD_x0])
    have hpre_comp : IsCompact (eD ⁻¹' K) := eD.isClosedEmbedding.isCompact_preimage hKcomp
    exact hx₀ (eD ⁻¹' K) hpre_nhds hpre_comp
  exact (hasTorunczykDiscreteCellsProperty_of_closed_convex_zero hD'_cl hD'_conv h0_mem
    h0_notLC).of_homeomorph eD.symm

/-- **Compact infinite-dimensional convex core**: every locally compact convex subset `K` of a
Hausdorff locally convex real topological vector space whose affine vector span over `ℝ` is
infinite-dimensional contains a compact convex subset `K₀ ⊆ K` whose affine vector span over `ℝ`
is still infinite-dimensional. -/
theorem exists_compact_convex_not_finite_of_locallyCompact
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_lc : LocallyCompactSpace ↥K)
    (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    ∃ K₀ : Set E, K₀ ⊆ K ∧ IsCompact K₀ ∧ Convex ℝ K₀ ∧ ¬ Module.Finite ℝ (vectorSpan ℝ K₀) := by
  have hKne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h; subst h
    rw [vectorSpan_empty] at hK_inf; exact hK_inf inferInstance
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds (⟨x₀, hx₀⟩ : ↥K)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hV_nhds
  obtain ⟨O, hO_nhds, hOV⟩ := hV_nhds
  have hO0 : (fun v ↦ x₀ + v) ⁻¹' O ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hO_nhds)
  obtain ⟨U, ⟨hU_zero, hU_open, hU_conv⟩, hUO⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp hO0
  let S : Set E := ((fun v ↦ x₀ + v) '' U) ∩ K
  have hS_conv : Convex ℝ S := (hU_conv.translate x₀).inter hK_conv
  have hS_sub_V : S ⊆ Subtype.val '' V := by
    rintro y ⟨⟨v, hvU, rfl⟩, hyK⟩
    exact ⟨⟨x₀ + v, hyK⟩, hOV (hUO hvU), rfl⟩
  have hV_img_comp : IsCompact (Subtype.val '' V) := hV_comp.image continuous_subtype_val
  let K₀ : Set E := closure S
  have hK₀_sub_V : K₀ ⊆ Subtype.val '' V := hV_img_comp.isClosed.closure_subset_iff.mpr hS_sub_V
  have hK₀_sub_K : K₀ ⊆ K := hK₀_sub_V.trans (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have hK₀_comp : IsCompact K₀ := hV_img_comp.of_isClosed_subset isClosed_closure hK₀_sub_V
  have hK₀_conv : Convex ℝ K₀ := hS_conv.closure
  have hx₀_K₀ : x₀ ∈ K₀ := subset_closure ⟨⟨0, hU_zero, add_zero x₀⟩, hx₀⟩
  have hspan_le : vectorSpan ℝ K ≤ vectorSpan ℝ K₀ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, hyK, z, hzK, rfl⟩
    have hmem_one : ∀ w ∈ K, w - x₀ ∈ vectorSpan ℝ K₀ := fun w hwK ↦ by
      have hcont : Continuous (fun t : ℝ ↦ t • (w - x₀)) := continuous_id.smul continuous_const
      have hpre : (fun t : ℝ ↦ t • (w - x₀)) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hU_zero)
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhds_iff.mp hpre
      let t : ℝ := min 1 (δ / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hδ_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_lt : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have htv_U : t • (w - x₀) ∈ U :=
        hδU (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt)
      let u : E := (1 - t) • x₀ + t • w
      have hu_eq : u = x₀ + t • (w - x₀) := by
        dsimp only [u]; rw [smul_sub, sub_smul, one_smul]; abel
      have hu_K : u ∈ K := hK_conv hx₀ hwK (by linarith) ht_pos.le (by ring)
      have hu_K₀ : u ∈ K₀ := subset_closure ⟨⟨t • (w - x₀), htv_U, hu_eq.symm⟩, hu_K⟩
      have hdiff : u - x₀ ∈ vectorSpan ℝ K₀ := vsub_mem_vectorSpan ℝ hu_K₀ hx₀_K₀
      have hsmul : t⁻¹ • (u - x₀) ∈ vectorSpan ℝ K₀ := Submodule.smul_mem _ t⁻¹ hdiff
      have heq : t⁻¹ • (u - x₀) = w - x₀ := by
        rw [hu_eq, add_sub_cancel_left, inv_smul_smul₀ ht_pos.ne']
      rwa [heq] at hsmul
    have hsub_eq : y - z = (y - x₀) - (z - x₀) := by abel
    change y - z ∈ vectorSpan ℝ K₀
    rw [hsub_eq]
    exact Submodule.sub_mem _ (hmem_one y hyK) (hmem_one z hzK)
  have hK₀_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K₀) := fun hfin ↦
    hK_inf (Module.Finite.of_injective (Submodule.inclusion hspan_le)
      (Submodule.inclusion_injective hspan_le))
  exact ⟨K₀, hK₀_sub_K, hK₀_comp, hK₀_conv, hK₀_inf⟩

end

end PaperLib.Topology.InfiniteDimensionalManifolds
