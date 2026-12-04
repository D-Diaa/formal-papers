module

public import PaperLib.MeasureTheory.Geometric.MappingContent.Basic

import PaperLib.MeasureTheory.Geometric.MappingContent.Kinneberg
import PaperLib.MeasureTheory.Geometric.MappingContent.SeminormSVD
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lower Bounds for Mapping Content via Kinneberg's Inequality

This module proves mapping-content lower bounds on the closed unit cube $Q_0 = [0, 1]^{n+m}$
and on arbitrary rotated and scaled Euclidean subcubes under standard Lean axioms:

1. **Opposite-face lower bound** (`PaperLib.MeasureTheory.prod_faceDist_le_arbMappingContent`
   and `PaperLib.MeasureTheory.prod_faceDist_le_mappingContent`): for any continuous map
   $f \colon [0, 1]^{n+m} \to Y$ into a metric space, both $\hat{\mathcal{H}}^{n,m}_\infty(f, Q_0)$
   and $\mathcal{H}^{n,m}_\infty(f, Q_0)$ are bounded below by
   $\prod_{k=1}^n \mathrm{dist}_Y(f(F_k), f(F'_k))$.
2. **Coordinate-projection lower bounds**
   (`PaperLib.MeasureTheory.one_le_arbMappingContent_splitLeft`,
   `PaperLib.MeasureTheory.one_le_mappingContent_splitLeft`,
   `PaperLib.MeasureTheory.mappingContent_splitLeft_le`): sharp specialization to
   $\pi_n(x, y) = x$.
3. **Seminorm-approximated cube lower bound**
   (`PaperLib.MeasureTheory.mappingContent_ge_volume_of_seminorm_approx`): if a map
   $f \colon Q_0 \to Y$ is approximated on a dyadic cube $Q$ by a seminorm $N$ that is
   $c$-coercive on an $n$-dimensional subspace $P$ with error $< \eta \cdot (3\,\mathrm{side}(Q))$
   for sufficiently small $\eta = \eta(n, m, c) > 0$, then
   $\mathcal{H}^{n,m}_\infty(f, Q) \ge C(n, m, c)\,|Q|$.

## Main definitions

- `PaperLib.MeasureTheory.setEDist`: extended infimal distance between two subsets of an
  extended pseudometric space.

## Main results

- `PaperLib.MeasureTheory.prod_faceDist_le_arbMappingContent`: opposite-face lower bound for
  $\hat{\mathcal{H}}^{n,m}_\infty(f, [0, 1]^{n+m})$.
- `PaperLib.MeasureTheory.prod_faceDist_le_mappingContent`: opposite-face lower bound for
  $\mathcal{H}^{n,m}_\infty(f, [0, 1]^{n+m})$.
- `PaperLib.MeasureTheory.one_le_arbMappingContent_splitLeft`,
  `PaperLib.MeasureTheory.one_le_mappingContent_splitLeft`,
  `PaperLib.MeasureTheory.mappingContent_splitLeft_le`.
- `PaperLib.MeasureTheory.mappingContent_ge_volume_of_seminorm_approx`: positive mapping-content
  lower bound on a dyadic cube from local seminorm approximation and $n$-plane coercivity.

## References

- G. C. David and R. Schul, *Lower bounds on mapping content and quantitative factorization
  through trees*, *J. London Math. Soc.* (2022), https://doi.org/10.1112/jlms.12595.
- K. Kinneberg, *Discrete length-volume inequalities and lower volume bounds in metric spaces*,
  *Math. Z.* 282 (2016), 747–768, https://doi.org/10.1007/s00209-015-1563-z.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section SetEDist

/-- The extended infimal distance $\inf_{a \in A,\, b \in B} \mathrm{edist}(a, b)$ between two
subsets `A, B` of a pseudometric/extended pseudometric space. -/
@[expose] noncomputable def setEDist {Y : Type*} [PseudoEMetricSpace Y] (A B : Set Y) : ℝ≥0∞ :=
  ⨅ a ∈ A, ⨅ b ∈ B, edist a b

/-- Definitional unfolding of `PaperLib.MeasureTheory.setEDist`. -/
theorem setEDist_def {Y : Type*} [PseudoEMetricSpace Y] (A B : Set Y) :
    setEDist A B = ⨅ a ∈ A, ⨅ b ∈ B, edist a b := rfl

/-- Lower-bound characterization of `PaperLib.MeasureTheory.setEDist`. -/
theorem le_setEDist_iff {Y : Type*} [PseudoEMetricSpace Y] {A B : Set Y} {r : ℝ≥0∞} :
    r ≤ setEDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ edist a b := by
  simp only [setEDist_def, le_iInf_iff]

/-- Pairwise distance upper bound for `PaperLib.MeasureTheory.setEDist`. -/
theorem setEDist_le_edist {Y : Type*} [PseudoEMetricSpace Y] {A B : Set Y} {a b : Y}
    (ha : a ∈ A) (hb : b ∈ B) : setEDist A B ≤ edist a b :=
  le_setEDist_iff.mp le_rfl a ha b hb

/-- Extended distance between the images of the `k`-th opposite faces of `[0, 1]^d`. -/
theorem setEDist_image_unitCubeFace_ne_top {d : ℕ} {Y : Type*} [MetricSpace Y]
    (f : EuclideanSpace ℝ (Fin d) → Y) (k : Fin d) :
    setEDist (f '' unitCubeFaceLo d k) (f '' unitCubeFaceHi d k) ≠ ⊤ := by
  let x₀ : EuclideanSpace ℝ (Fin d) := 0
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1
  have hx₀ : x₀ ∈ unitCubeFaceLo d k := ⟨zero_mem_closedUnitCube d, rfl⟩
  have hx₁ : x₁ ∈ unitCubeFaceHi d k := ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact ne_top_of_le_ne_top (edist_ne_top (f x₀) (f x₁))
    (setEDist_le_edist ⟨x₀, hx₀, rfl⟩ ⟨x₁, hx₁, rfl⟩)

end SetEDist

section LowerBoundHelpers

/-- Chain triangle inequality: if a chain of sets `U` connects `E` to `F`, then the sum of
extended diameters of the sets in the chain is at least `setEDist E F`. -/
private lemma setEDist_le_sum_ediam_of_connectsByChain {X ι : Type*} [PseudoEMetricSpace X]
    {U : ι → Set X} {E F : Set X} {c : List ι} (hc : ConnectsByChain U E F c) :
    setEDist E F ≤ (c.map (fun i ↦ ediam (U i))).sum := by
  rcases hc with ⟨hne, hchain, ⟨x₀, hx₀E, hx₀U⟩, ⟨y₀, hy₀F, hy₀U⟩⟩
  have haux : ∀ (l : List ι) (hl : l ≠ []),
      l.IsChain (fun a b ↦ (U a ∩ U b).Nonempty) →
      ∀ x ∈ U (l.head hl), ∀ y ∈ U (l.getLast hl),
      edist x y ≤ (l.map (fun i ↦ ediam (U i))).sum := by
    intro l
    induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons a t ih =>
      intro _ hch x hx y hy
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hx hy
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact edist_le_ediam_of_mem hx hy
      | cons b r =>
        have hrel : (U a ∩ U b).Nonempty := hch.rel
        have htail : (b :: r).IsChain (fun i j ↦ (U i ∩ U j).Nonempty) :=
          List.IsChain.tail hch
        obtain ⟨z, hza, hzb⟩ := hrel
        have hstep1 : edist x z ≤ ediam (U a) := edist_le_ediam_of_mem hx hza
        have hstep2 : edist z y ≤ ((b :: r).map (fun i ↦ ediam (U i))).sum :=
          ih (List.cons_ne_nil b r) htail z hzb y (by simpa using hy)
        simp only [List.map_cons, List.sum_cons]
        exact (edist_triangle x z y).trans (add_le_add hstep1 hstep2)
  exact (setEDist_le_edist hx₀E hy₀F).trans (haux c hne hchain x₀ hx₀U y₀ hy₀U)

/-- Continuity of `s ↦ (a + ENNReal.ofReal (2 * s)) ^ k` on `ℝ`. -/
private lemma continuous_add_ofReal_two_mul_pow (a : ℝ≥0∞) (k : ℕ) :
    Continuous (fun s : ℝ ↦ (a + ENNReal.ofReal (2 * s)) ^ k) := by
  have hbase : Continuous (fun s : ℝ ↦ a + ENNReal.ofReal (2 * s)) :=
    continuous_const.add (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hrpow : Continuous (fun s : ℝ ↦ (a + ENNReal.ofReal (2 * s)) ^ (k : ℝ)) :=
    ENNReal.continuous_rpow_const.comp hbase
  simpa only [ENNReal.rpow_natCast] using hrpow

/-- For any `n ≥ 1`, any bounded subset `A` of a metric space `Y`, and any `δ > 0`, there exists a
countable open cover `{U j}` of `A` by bounded open sets whose `n`-th diameter sum is within `δ` of
`hausdorffContent n A`. -/
private lemma exists_open_cover_ediam_sum_le {Y : Type*} [MetricSpace Y] {n : ℕ} (hn : 1 ≤ n)
    {A : Set Y} (hA_bdd : ediam A ≠ ⊤) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ U : ℕ → Set Y,
      (∀ j, IsOpen (U j)) ∧ A ⊆ ⋃ j, U j ∧ (∀ j, ediam (U j) ≠ ⊤) ∧
      (∑' j, (ediam (U j)) ^ n) ≤ hausdorffContent n A + δ := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hH_ne_top : hausdorffContent n A ≠ ⊤ := by
    have hcov : A ⊆ ⋃ _k ∈ ({0} : Finset ℕ), A := by
      intro y hy
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact hy
    have hle := hausdorffContent_le_sum_finset (n : ℝ) (I := ({0} : Finset ℕ)) (U := fun _ ↦ A) hcov
    have hle' : hausdorffContent (n : ℝ) A ≤ (ediam A) ^ n := by
      refine hle.trans ?_
      simp only [Finset.sum_singleton]
      exact iSup_le fun _ ↦ by rw [ENNReal.rpow_natCast]
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hA_bdd) hle'
  have hδ_half : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  have hlt_cov : hausdorffContent n A < hausdorffContent n A + δ / 2 :=
    ENNReal.lt_add_right hH_ne_top hδ_half.ne'
  rw [hausdorffContent_def] at hlt_cov
  simp only [iInf_lt_iff, exists_prop] at hlt_cov
  obtain ⟨t, ht_cov, ht_sum⟩ := hlt_cov
  let t' : ℕ → Set Y := fun j ↦ t j ∩ A
  have ht'_cov : A ⊆ ⋃ j, t' j := fun y hy ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (ht_cov hy)
    exact mem_iUnion.mpr ⟨j, hj, hy⟩
  have ht'_fin : ∀ j, ediam (t' j) ≠ ⊤ := fun j ↦
    ne_top_of_le_ne_top hA_bdd (ediam_mono inter_subset_right)
  have ht'_le : ∀ j, (⨆ _ : (t' j).Nonempty, ediam (t' j) ^ (n : ℝ)) ≤
      ⨆ _ : (t j).Nonempty, ediam (t j) ^ (n : ℝ) := fun j ↦
    iSup_le fun hne ↦ by
      rw [iSup_pos (hne.mono inter_subset_left)]
      exact ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) (Nat.cast_nonneg n)
  obtain ⟨θ, hθ_pos, hθ_sum⟩ := ENNReal.exists_pos_sum_of_countable hδ_half.ne' ℕ
  have hthick : ∀ j : ℕ, ∃ U : Set Y,
      IsOpen U ∧ t' j ⊆ U ∧ ediam U ≠ ⊤ ∧
      (ediam U) ^ n ≤ (⨆ _ : (t' j).Nonempty, ediam (t' j) ^ (n : ℝ)) + θ j := by
    intro j
    by_cases hne : (t' j).Nonempty
    · have hcont_j := continuous_add_ofReal_two_mul_pow (ediam (t' j)) n
      have hlim_j : Tendsto (fun s : ℝ ↦ (ediam (t' j) + ENNReal.ofReal (2 * s)) ^ n)
          (𝓝 0) (𝓝 ((ediam (t' j)) ^ n)) := by
        simpa using hcont_j.tendsto 0
      have hlt_j : (ediam (t' j)) ^ n < (ediam (t' j)) ^ n + θ j :=
        ENNReal.lt_add_right (ENNReal.pow_ne_top (ht'_fin j))
          (ENNReal.coe_ne_zero.mpr (hθ_pos j).ne')
      have hev_j := (tendsto_order.1 hlim_j).2 _ hlt_j
      rw [Metric.eventually_nhds_iff] at hev_j
      obtain ⟨s, hs_pos, hs⟩ := hev_j
      let s' : ℝ := s / 2
      have hs'_pos : 0 < s' := half_pos hs_pos
      have hed : ediam (thickening s' (t' j)) ≤ ediam (t' j) + ENNReal.ofReal (2 * s') := by
        refine ediam_le fun x hx y hy ↦ ?_
        rw [mem_thickening_iff] at hx hy
        obtain ⟨x', hx', hxx'⟩ := hx
        obtain ⟨y', hy', hyy'⟩ := hy
        calc edist x y ≤ edist x x' + edist x' y' + edist y' y := edist_triangle4 x x' y' y
          _ ≤ ENNReal.ofReal s' + ediam (t' j) + ENNReal.ofReal s' := by
              refine add_le_add (add_le_add ?_ (edist_le_ediam_of_mem hx' hy')) ?_
              · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxx'.le
              · rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal hyy'.le
          _ = ediam (t' j) + ENNReal.ofReal (2 * s') := by
              rw [two_mul, ENNReal.ofReal_add hs'_pos.le hs'_pos.le]; ac_rfl
      refine ⟨thickening s' (t' j), isOpen_thickening, self_subset_thickening hs'_pos _,
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ht'_fin j, ENNReal.ofReal_ne_top⟩) hed, ?_⟩
      calc (ediam (thickening s' (t' j))) ^ n
          ≤ (ediam (t' j) + ENNReal.ofReal (2 * s')) ^ n := pow_le_pow_left' hed n
        _ ≤ (ediam (t' j)) ^ n + θ j :=
            (hs (by rw [Real.dist_eq, sub_zero, abs_of_pos hs'_pos]; change s / 2 < s; linarith)).le
        _ = (⨆ _ : (t' j).Nonempty, ediam (t' j) ^ (n : ℝ)) + θ j := by
            rw [iSup_pos hne, ENNReal.rpow_natCast]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      refine ⟨∅, isOpen_empty, Subset.rfl, by simp, ?_⟩
      simp [zero_pow hn0]
  choose U hU_open hU_sub hU_fin hU_le using hthick
  refine ⟨U, hU_open, ht'_cov.trans (iUnion_mono hU_sub), hU_fin, ?_⟩
  calc (∑' j, (ediam (U j)) ^ n)
      ≤ ∑' j, ((⨆ _ : (t' j).Nonempty, ediam (t' j) ^ (n : ℝ)) + θ j) := tsum_le_tsum hU_le
    _ = (∑' j, ⨆ _ : (t' j).Nonempty, ediam (t' j) ^ (n : ℝ)) + ∑' j, (θ j : ℝ≥0∞) := tsum_add
    _ ≤ (∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ (n : ℝ)) + ∑' j, (θ j : ℝ≥0∞) :=
        add_le_add (tsum_le_tsum ht'_le) le_rfl
    _ ≤ (hausdorffContent n A + δ / 2) + δ / 2 := add_le_add ht_sum.le hθ_sum.le
    _ = hausdorffContent n A + δ := by rw [add_assoc, ENNReal.add_halves]

/-- Unified Kinneberg-based opposite-face lower bound for any countable cover `{S i}` of
`[0, 1]^{n+m}` with coordinate-diameter weights `M i` bounding the `k`-th coordinate diameter of
`S i` for each `k ≥ n`. -/
private lemma prod_faceDist_le_tsum_of_cover {n m : ℕ} {Y : Type*} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y} (hf : ContinuousOn f (closedUnitCube (n + m)))
    {S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m)))} (hS_sub : ∀ i, S i ⊆ closedUnitCube (n + m))
    (hS_cov : closedUnitCube (n + m) ⊆ ⋃ i, S i)
    (M : ℕ → ℝ≥0∞) (hM_fin : ∀ i, M i ≠ ⊤)
    (hM_coord : ∀ (i : ℕ) (k : Fin m),
      ∀ x ∈ S i, ∀ y ∈ S i, edist (x (Fin.natAdd n k)) (y (Fin.natAdd n k)) ≤ M i) :
    ∏ k : Fin n, setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
        (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) ≤
      ∑' i, hausdorffContent n (f '' S i) * (M i) ^ m := by
  classical
  -- Restrict to nonempty pieces `S i`: when `n = 0`, `hausdorffContent 0 (f '' S i) = 1` on
  -- nonempty pieces, while for `n ≥ 1` we cover `f '' S i` by countably many open sets.
  have hImg_bdd : ediam (f '' closedUnitCube (n + m)) ≠ ⊤ :=
    ((isCompact_closedUnitCube (n + m)).image_of_continuousOn hf).isBounded.ediam_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hfin : ∀ i, hausdorffContent n (f '' S i) * (M i) ^ m ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top htop.ne (le_tsum (fun j ↦ hausdorffContent n (f '' S j) * (M j) ^ m) i)
  obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hpick0 : ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧
        hausdorffContent (0 : ℕ) (f '' S i) * (M i + ENNReal.ofReal (2 * r)) ^ m ≤
          hausdorffContent (0 : ℕ) (f '' S i) * (M i) ^ m + η i := by
      intro i
      have hcont_pow := continuous_add_ofReal_two_mul_pow (M i) m
      have hlim_pow : Tendsto (fun r : ℝ ↦ (M i + ENNReal.ofReal (2 * r)) ^ m) (𝓝 0)
          (𝓝 ((M i) ^ m)) := by
        simpa using hcont_pow.tendsto 0
      have hH_ne_top : hausdorffContent (0 : ℕ) (f '' S i) ≠ ⊤ := by
        have hcov : f '' S i ⊆ ⋃ _k ∈ ({0} : Finset ℕ), f '' S i := fun y hy ↦ by
          simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
          exact hy
        have hle := hausdorffContent_le_sum_finset (0 : ℝ) (I := ({0} : Finset ℕ))
          (U := fun _ ↦ f '' S i) hcov
        have hle1 : hausdorffContent (0 : ℝ) (f '' S i) ≤ 1 := by
          refine hle.trans ?_
          simp only [Finset.sum_singleton]
          exact iSup_le fun _ ↦ by simp
        rw [Nat.cast_zero]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
      have hlim : Tendsto (fun r : ℝ ↦
          hausdorffContent (0 : ℕ) (f '' S i) * (M i + ENNReal.ofReal (2 * r)) ^ m) (𝓝 0)
          (𝓝 (hausdorffContent (0 : ℕ) (f '' S i) * (M i) ^ m)) :=
        ENNReal.Tendsto.const_mul hlim_pow (Or.inr hH_ne_top)
      have hlt1 : hausdorffContent (0 : ℕ) (f '' S i) * (M i) ^ m <
          hausdorffContent (0 : ℕ) (f '' S i) * (M i) ^ m + η i :=
        ENNReal.lt_add_right (hfin i) (ENNReal.coe_ne_zero.mpr (hη_pos i).ne')
      have hev := (tendsto_order.1 hlim).2 _ hlt1
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ρ, hρ_pos, hρ⟩ := hev
      refine ⟨ρ / 2, half_pos hρ_pos, ?_⟩
      exact (hρ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hρ_pos)]; linarith)).le
    choose r hr_pos hr_bound using hpick0
    let V0 : {i : ℕ // (S i).Nonempty} → Set (EuclideanSpace ℝ (Fin m)) :=
      fun i ↦ thickening (r i.1) (splitRight 0 m '' S i.1)
    have hV0_open : ∀ i, IsOpen (V0 i) := fun _ ↦ isOpen_thickening
    have hV0_cov : splitRight 0 m '' closedUnitCube (0 + m) ⊆ ⋃ i, V0 i := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hS_cov hx)
      exact mem_iUnion.mpr ⟨⟨i, ⟨x, hi⟩⟩, self_subset_thickening (hr_pos i) _ ⟨x, hi, rfl⟩⟩
    let w0 : Fin (0 + m) → {i : ℕ // (S i).Nonempty} → ℝ≥0 :=
      fun _ i ↦ (M i.1 + ENNReal.ofReal (2 * r i.1)).toNNReal
    have hw0_coe : ∀ k i, (w0 k i : ℝ≥0∞) = M i.1 + ENNReal.ofReal (2 * r i.1) := fun _ i ↦
      ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hM_fin i.1, ENNReal.ofReal_ne_top⟩)
    have hkin0 := kinneberg_prod_combDist_le (d := 0 + m) (g := splitRight 0 m)
      (lipschitzWith_splitRight 0 m).continuous.continuousOn hV0_open hV0_cov w0
    have hcomb0 : ∀ k : Fin (0 + m),
        1 ≤ combDist V0 (fun i ↦ (w0 k i : ℝ≥0∞))
          (splitRight 0 m '' {x : EuclideanSpace ℝ (Fin (0 + m)) |
            (∀ j : Fin (0 + m), x j ∈ Icc (0 : ℝ) 1) ∧ x k = 0})
          (splitRight 0 m '' {x : EuclideanSpace ℝ (Fin (0 + m)) |
            (∀ j : Fin (0 + m), x j ∈ Icc (0 : ℝ) 1) ∧ x k = 1}) := by
      intro k
      let k' : Fin m := ⟨k.1, by omega⟩
      refine le_combDist_iff.mpr fun c hc ↦ ?_
      let proj : EuclideanSpace ℝ (Fin m) → ℝ := fun q ↦ q k'
      have hproj_conn : ConnectsByChain (fun i ↦ proj '' V0 i)
          ({0} : Set ℝ) ({1} : Set ℝ) c := by
        rcases hc with ⟨hne, hch, ⟨q₀, ⟨x₀, ⟨_, hx₀⟩, rfl⟩, hq₀V⟩,
          ⟨q₁, ⟨x₁, ⟨_, hx₁⟩, rfl⟩, hq₁V⟩⟩
        have hx₀' : proj (splitRight 0 m x₀) = 0 := by simpa [proj, k'] using hx₀
        have hx₁' : proj (splitRight 0 m x₁) = 1 := by simpa [proj, k'] using hx₁
        refine ⟨hne, ?_, ⟨0, rfl, splitRight 0 m x₀, hq₀V, hx₀'⟩,
          ⟨1, rfl, splitRight 0 m x₁, hq₁V, hx₁'⟩⟩
        exact hch.imp fun {a b} ⟨q, hqa, hqb⟩ ↦ ⟨proj q, ⟨q, hqa, rfl⟩, ⟨q, hqb, rfl⟩⟩
      have hdiam_le : ∀ i : {i : ℕ // (S i).Nonempty},
          ediam (proj '' V0 i) ≤ (w0 k i : ℝ≥0∞) := by
        intro i
        rw [hw0_coe k i]
        refine ediam_le ?_
        rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
        rw [mem_thickening_iff] at hq₁ hq₂
        obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hdist₁⟩ := hq₁
        obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hdist₂⟩ := hq₂
        have hd1 : edist (q₁ k') (x₁ (Fin.natAdd 0 k')) ≤ ENNReal.ofReal (r i.1) := by
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcoord := PiLp.norm_apply_le (q₁ - splitRight 0 m x₁) k'
          have hle : dist (q₁ k') (x₁ (Fin.natAdd 0 k')) ≤ dist q₁ (splitRight 0 m x₁) := by
            simpa [dist_eq_norm] using hcoord
          exact hle.trans hdist₁.le
        have hd2 : edist (x₂ (Fin.natAdd 0 k')) (q₂ k') ≤ ENNReal.ofReal (r i.1) := by
          rw [edist_comm, edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcoord := PiLp.norm_apply_le (q₂ - splitRight 0 m x₂) k'
          have hle : dist (q₂ k') (x₂ (Fin.natAdd 0 k')) ≤ dist q₂ (splitRight 0 m x₂) := by
            simpa [dist_eq_norm] using hcoord
          exact hle.trans hdist₂.le
        calc edist (proj q₁) (proj q₂)
            ≤ edist (q₁ k') (x₁ (Fin.natAdd 0 k')) +
                edist (x₁ (Fin.natAdd 0 k')) (x₂ (Fin.natAdd 0 k')) +
                edist (x₂ (Fin.natAdd 0 k')) (q₂ k') := edist_triangle4 _ _ _ _
          _ ≤ ENNReal.ofReal (r i.1) + M i.1 + ENNReal.ofReal (r i.1) :=
              add_le_add (add_le_add hd1 (hM_coord i.1 k' x₁ hx₁ x₂ hx₂)) hd2
          _ = M i.1 + ENNReal.ofReal (2 * r i.1) := by
              rw [two_mul, ENNReal.ofReal_add (hr_pos i.1).le (hr_pos i.1).le]; ac_rfl
      have h1 : (1 : ℝ≥0∞) ≤ (c.map fun i ↦ ediam (proj '' V0 i)).sum := by
        have hse := setEDist_le_sum_ediam_of_connectsByChain hproj_conn
        have h01 : setEDist ({0} : Set ℝ) ({1} : Set ℝ) = 1 := by
          simp [setEDist_def, edist_dist]
        rwa [h01] at hse
      refine h1.trans ?_
      have hlist : ∀ l : List {i : ℕ // (S i).Nonempty},
          (l.map fun i ↦ ediam (proj '' V0 i)).sum ≤
            (l.map fun i ↦ (w0 k i : ℝ≥0∞)).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hdiam_le a) ih
      exact hlist c
    have hH0_ge : ∀ i : {i : ℕ // (S i).Nonempty},
        1 ≤ hausdorffContent (0 : ℕ) (f '' S i.1) := fun ⟨i, x₀, hx₀⟩ ↦ by
      rw [Nat.cast_zero, hausdorffContent_def]
      refine le_iInf₂ fun u hu ↦ ?_
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hu ⟨x₀, hx₀, rfl⟩)
      have hne_u : (u k).Nonempty := ⟨f x₀, hk⟩
      calc (1 : ℝ≥0∞) = ⨆ _ : (u k).Nonempty, ediam (u k) ^ (0 : ℝ) := by
            rw [iSup_pos hne_u, ENNReal.rpow_zero]
        _ ≤ ∑' j, ⨆ _ : (u j).Nonempty, ediam (u j) ^ (0 : ℝ) :=
            le_tsum (fun j ↦ ⨆ _ : (u j).Nonempty, ediam (u j) ^ (0 : ℝ)) k
    calc (1 : ℝ≥0∞) = ∏ _k : Fin (0 + m), (1 : ℝ≥0∞) := by simp
      _ ≤ ∏ k : Fin (0 + m), combDist V0 (fun i ↦ (w0 k i : ℝ≥0∞))
            (splitRight 0 m '' {x : EuclideanSpace ℝ (Fin (0 + m)) |
              (∀ j : Fin (0 + m), x j ∈ Icc (0 : ℝ) 1) ∧ x k = 0})
            (splitRight 0 m '' {x : EuclideanSpace ℝ (Fin (0 + m)) |
              (∀ j : Fin (0 + m), x j ∈ Icc (0 : ℝ) 1) ∧ x k = 1}) :=
            Finset.prod_le_prod fun k _ ↦ hcomb0 k
      _ ≤ ∑' i : {i : ℕ // (S i).Nonempty}, ∏ k : Fin (0 + m), (w0 k i : ℝ≥0∞) := hkin0
      _ = ∑' i : {i : ℕ // (S i).Nonempty}, (M i.1 + ENNReal.ofReal (2 * r i.1)) ^ m := by
            refine tsum_congr fun i ↦ ?_
            simp [hw0_coe]
      _ ≤ ∑' i : {i : ℕ // (S i).Nonempty},
            hausdorffContent (0 : ℕ) (f '' S i.1) * (M i.1 + ENNReal.ofReal (2 * r i.1)) ^ m := by
            refine tsum_le_tsum fun i ↦ ?_
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH0_ge i) zero_le
      _ ≤ ∑' i : ℕ,
            hausdorffContent (0 : ℕ) (f '' S i) * (M i + ENNReal.ofReal (2 * r i)) ^ m :=
            tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun i ↦ hausdorffContent (0 : ℕ) (f '' S i) * (M i + ENNReal.ofReal (2 * r i)) ^ m)
      _ ≤ ∑' i : ℕ, (hausdorffContent (0 : ℕ) (f '' S i) * (M i) ^ m + η i) :=
            tsum_le_tsum hr_bound
      _ = (∑' i : ℕ, hausdorffContent (0 : ℕ) (f '' S i) * (M i) ^ m) + ∑' i : ℕ, (η i : ℝ≥0∞) :=
            tsum_add
      _ ≤ (∑' i : ℕ, hausdorffContent (0 : ℕ) (f '' S i) * (M i) ^ m) + ε :=
            add_le_add le_rfl hη_sum.le
  have hn_pos : 1 ≤ n := by omega
  have hpick : ∀ i : ℕ, ∃ (r : ℝ) (U : ℕ → Set Y),
      0 < r ∧ (∀ j, IsOpen (U j)) ∧ f '' S i ⊆ ⋃ j, U j ∧ (∀ j, ediam (U j) ≠ ⊤) ∧
      (∑' j, (ediam (U j)) ^ n) * (M i + ENNReal.ofReal (2 * r)) ^ m ≤
        hausdorffContent n (f '' S i) * (M i) ^ m + η i := by
    intro i
    have hhalf_pos : (0 : ℝ≥0∞) < (η i : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (ENNReal.coe_ne_zero.mpr (hη_pos i).ne') (by norm_num)
    have hcont_pow := continuous_add_ofReal_two_mul_pow (M i) m
    have hlim_pow : Tendsto (fun r : ℝ ↦ (M i + ENNReal.ofReal (2 * r)) ^ m) (𝓝 0)
        (𝓝 ((M i) ^ m)) := by
      simpa using hcont_pow.tendsto 0
    have hfSi_bdd : ediam (f '' S i) ≠ ⊤ :=
      ne_top_of_le_ne_top hImg_bdd (ediam_mono (image_mono (hS_sub i)))
    have hH_ne_top : hausdorffContent n (f '' S i) ≠ ⊤ := by
      have hcov : f '' S i ⊆ ⋃ _k ∈ ({0} : Finset ℕ), f '' S i := fun y hy ↦ by
        simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
        exact hy
      have hle := hausdorffContent_le_sum_finset (n : ℝ) (I := ({0} : Finset ℕ))
        (U := fun _ ↦ f '' S i) hcov
      have hle' : hausdorffContent (n : ℝ) (f '' S i) ≤ (ediam (f '' S i)) ^ n := by
        refine hle.trans ?_
        simp only [Finset.sum_singleton]
        exact iSup_le fun _ ↦ by rw [ENNReal.rpow_natCast]
      exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hfSi_bdd) hle'
    have hlim : Tendsto (fun r : ℝ ↦
        hausdorffContent n (f '' S i) * (M i + ENNReal.ofReal (2 * r)) ^ m) (𝓝 0)
        (𝓝 (hausdorffContent n (f '' S i) * (M i) ^ m)) :=
      ENNReal.Tendsto.const_mul hlim_pow (Or.inr hH_ne_top)
    have hlt1 : hausdorffContent n (f '' S i) * (M i) ^ m <
        hausdorffContent n (f '' S i) * (M i) ^ m + (η i : ℝ≥0∞) / 2 :=
      ENNReal.lt_add_right (hfin i) hhalf_pos.ne'
    have hev := (tendsto_order.1 hlim).2 _ hlt1
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ_pos, hρ⟩ := hev
    let r : ℝ := ρ / 2
    have hr_pos : 0 < r := half_pos hρ_pos
    have hr_bound : hausdorffContent n (f '' S i) * (M i + ENNReal.ofReal (2 * r)) ^ m <
        hausdorffContent n (f '' S i) * (M i) ^ m + (η i : ℝ≥0∞) / 2 :=
      hρ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; change ρ / 2 < ρ; linarith)
    set W : ℝ≥0∞ := (M i + ENNReal.ofReal (2 * r)) ^ m
    have hW_ne_top : W ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨hM_fin i, ENNReal.ofReal_ne_top⟩)
    have hW_pos : 0 < W :=
      ENNReal.pow_pos ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le le_add_self) m
    let δ : ℝ≥0∞ := ((η i : ℝ≥0∞) / 2) / W
    have hδ_pos : 0 < δ := ENNReal.div_pos hhalf_pos.ne' hW_ne_top
    obtain ⟨U, hU_open, hU_cov, hU_fin, hU_sum⟩ :=
      exists_open_cover_ediam_sum_le hn_pos hfSi_bdd hδ_pos
    refine ⟨r, U, hr_pos, hU_open, hU_cov, hU_fin, ?_⟩
    calc (∑' j, (ediam (U j)) ^ n) * W
        ≤ (hausdorffContent n (f '' S i) + δ) * W := mul_le_mul_of_nonneg_right hU_sum zero_le
      _ = hausdorffContent n (f '' S i) * W + δ * W := add_mul _ _ _
      _ = hausdorffContent n (f '' S i) * W + (η i : ℝ≥0∞) / 2 := by
          rw [ENNReal.div_mul_cancel hW_pos.ne' hW_ne_top]
      _ ≤ (hausdorffContent n (f '' S i) * (M i) ^ m + (η i : ℝ≥0∞) / 2) +
            (η i : ℝ≥0∞) / 2 := add_le_add hr_bound.le le_rfl
      _ = hausdorffContent n (f '' S i) * (M i) ^ m + η i := by
          rw [add_assoc, ENNReal.add_halves]
  choose r U hr_pos hU_open hU_cov hU_fin hU_bound using hpick
  -- Apply Kinneberg's inequality to `h : [0, 1]^{n+m} → Y × EuclideanSpace ℝ (Fin m)` given by
  -- `h x = (f x, splitRight n m x)` with cover `V (i, j) = U i j ×ˢ N_{r i}(splitRight '' S i)`.
  let h : EuclideanSpace ℝ (Fin (n + m)) → Y × EuclideanSpace ℝ (Fin m) :=
    fun x ↦ (f x, splitRight n m x)
  have hh_cont : ContinuousOn h (closedUnitCube (n + m)) :=
    hf.prodMk (lipschitzWith_splitRight n m).continuous.continuousOn
  let V : ℕ × ℕ → Set (Y × EuclideanSpace ℝ (Fin m)) := fun p ↦
    U p.1 p.2 ×ˢ thickening (r p.1) (splitRight n m '' S p.1)
  have hV_open : ∀ p, IsOpen (V p) := fun p ↦ (hU_open p.1 p.2).prod isOpen_thickening
  have hV_cov : h '' closedUnitCube (n + m) ⊆ ⋃ p, V p := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS_cov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hU_cov i ⟨x, hi, rfl⟩)
    exact mem_iUnion.mpr ⟨(i, j), hj, self_subset_thickening (hr_pos i) _ ⟨x, hi, rfl⟩⟩
  let w : Fin (n + m) → ℕ × ℕ → ℝ≥0 := fun k p ↦
    if (k : ℕ) < n then (ediam (U p.1 p.2)).toNNReal
    else (M p.1 + ENNReal.ofReal (2 * r p.1)).toNNReal
  have hw_coe : ∀ k p, (w k p : ℝ≥0∞) =
      if (k : ℕ) < n then ediam (U p.1 p.2)
      else M p.1 + ENNReal.ofReal (2 * r p.1) := fun k p ↦ by
    dsimp only [w]
    split_ifs
    · exact ENNReal.coe_toNNReal (hU_fin p.1 p.2)
    · exact ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hM_fin p.1, ENNReal.ofReal_ne_top⟩)
  have hkin := kinneberg_prod_combDist_le (d := n + m) (g := h) hh_cont hV_open hV_cov w
  have hcomb_left : ∀ k : Fin n,
      setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
          (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) ≤
        combDist V (fun p ↦ (w (Fin.castAdd m k) p : ℝ≥0∞))
          (h '' {x : EuclideanSpace ℝ (Fin (n + m)) |
            (∀ j : Fin (n + m), x j ∈ Icc (0 : ℝ) 1) ∧ x (Fin.castAdd m k) = 0})
          (h '' {x : EuclideanSpace ℝ (Fin (n + m)) |
            (∀ j : Fin (n + m), x j ∈ Icc (0 : ℝ) 1) ∧ x (Fin.castAdd m k) = 1}) := by
    intro k
    refine le_combDist_iff.mpr fun c hc ↦ ?_
    have hproj_conn : ConnectsByChain (fun p : ℕ × ℕ ↦ U p.1 p.2)
        (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
        (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) c := by
      rcases hc with ⟨hne, hch, ⟨⟨y₀, z₀⟩, ⟨x₀, hx₀, heq₀⟩, hy₀V⟩,
        ⟨⟨y₁, z₁⟩, ⟨x₁, hx₁, heq₁⟩, hy₁V⟩⟩
      have hfx₀ : f x₀ = y₀ := congrArg Prod.fst heq₀
      have hfx₁ : f x₁ = y₁ := congrArg Prod.fst heq₁
      refine ⟨hne, ?_, ⟨y₀, ⟨x₀, hx₀, hfx₀⟩, hy₀V.1⟩, ⟨y₁, ⟨x₁, hx₁, hfx₁⟩, hy₁V.1⟩⟩
      exact hch.imp fun {a b} ⟨z, hza, hzb⟩ ↦ ⟨z.1, hza.1, hzb.1⟩
    have h1 := setEDist_le_sum_ediam_of_connectsByChain hproj_conn
    have hweq : (fun p : ℕ × ℕ ↦ (w (Fin.castAdd m k) p : ℝ≥0∞)) =
        (fun p : ℕ × ℕ ↦ ediam (U p.1 p.2)) := by
      funext p
      rw [hw_coe]
      exact ite_eq_left (by simp [k.isLt])
    rwa [hweq]
  have hcomb_right : ∀ k : Fin m,
      1 ≤ combDist V (fun p ↦ (w (Fin.natAdd n k) p : ℝ≥0∞))
        (h '' {x : EuclideanSpace ℝ (Fin (n + m)) |
          (∀ j : Fin (n + m), x j ∈ Icc (0 : ℝ) 1) ∧ x (Fin.natAdd n k) = 0})
        (h '' {x : EuclideanSpace ℝ (Fin (n + m)) |
          (∀ j : Fin (n + m), x j ∈ Icc (0 : ℝ) 1) ∧ x (Fin.natAdd n k) = 1}) := by
    intro k
    refine le_combDist_iff.mpr fun c hc ↦ ?_
    let proj : Y × EuclideanSpace ℝ (Fin m) → ℝ := fun q ↦ q.2 k
    have hproj_conn : ConnectsByChain (fun p : ℕ × ℕ ↦ proj '' V p)
        ({0} : Set ℝ) ({1} : Set ℝ) c := by
      rcases hc with ⟨hne, hch, ⟨q₀, ⟨x₀, ⟨_, hx₀⟩, rfl⟩, hq₀V⟩,
        ⟨q₁, ⟨x₁, ⟨_, hx₁⟩, rfl⟩, hq₁V⟩⟩
      refine ⟨hne, ?_, ⟨0, rfl, h x₀, hq₀V, hx₀⟩, ⟨1, rfl, h x₁, hq₁V, hx₁⟩⟩
      exact hch.imp fun {a b} ⟨q, hqa, hqb⟩ ↦ ⟨proj q, ⟨q, hqa, rfl⟩, ⟨q, hqb, rfl⟩⟩
    have hdiam_le : ∀ p : ℕ × ℕ, ediam (proj '' V p) ≤ (w (Fin.natAdd n k) p : ℝ≥0∞) := by
      intro p
      rw [hw_coe, ite_eq_right (by simp)]
      refine ediam_le ?_
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      have hq₁_th : q₁.2 ∈ thickening (r p.1) (splitRight n m '' S p.1) := hq₁.2
      have hq₂_th : q₂.2 ∈ thickening (r p.1) (splitRight n m '' S p.1) := hq₂.2
      rw [mem_thickening_iff] at hq₁_th hq₂_th
      obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hdist₁⟩ := hq₁_th
      obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hdist₂⟩ := hq₂_th
      have hd1 : edist (q₁.2 k) (x₁ (Fin.natAdd n k)) ≤ ENNReal.ofReal (r p.1) := by
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcoord := PiLp.norm_apply_le (q₁.2 - splitRight n m x₁) k
        have hle : dist (q₁.2 k) (x₁ (Fin.natAdd n k)) ≤ dist q₁.2 (splitRight n m x₁) := by
          simpa [dist_eq_norm] using hcoord
        exact hle.trans hdist₁.le
      have hd2 : edist (x₂ (Fin.natAdd n k)) (q₂.2 k) ≤ ENNReal.ofReal (r p.1) := by
        rw [edist_comm, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcoord := PiLp.norm_apply_le (q₂.2 - splitRight n m x₂) k
        have hle : dist (q₂.2 k) (x₂ (Fin.natAdd n k)) ≤ dist q₂.2 (splitRight n m x₂) := by
          simpa [dist_eq_norm] using hcoord
        exact hle.trans hdist₂.le
      calc edist (proj q₁) (proj q₂)
          ≤ edist (q₁.2 k) (x₁ (Fin.natAdd n k)) +
              edist (x₁ (Fin.natAdd n k)) (x₂ (Fin.natAdd n k)) +
              edist (x₂ (Fin.natAdd n k)) (q₂.2 k) := edist_triangle4 _ _ _ _
        _ ≤ ENNReal.ofReal (r p.1) + M p.1 + ENNReal.ofReal (r p.1) :=
            add_le_add (add_le_add hd1 (hM_coord p.1 k x₁ hx₁ x₂ hx₂)) hd2
        _ = M p.1 + ENNReal.ofReal (2 * r p.1) := by
            rw [two_mul, ENNReal.ofReal_add (hr_pos p.1).le (hr_pos p.1).le]; ac_rfl
    have h1 : (1 : ℝ≥0∞) ≤ (c.map fun p ↦ ediam (proj '' V p)).sum := by
      have hse := setEDist_le_sum_ediam_of_connectsByChain hproj_conn
      have h01 : setEDist ({0} : Set ℝ) ({1} : Set ℝ) = 1 := by
        simp [setEDist_def, edist_dist]
      rwa [h01] at hse
    refine h1.trans ?_
    have hlist : ∀ l : List (ℕ × ℕ),
        (l.map fun p ↦ ediam (proj '' V p)).sum ≤
          (l.map fun p ↦ (w (Fin.natAdd n k) p : ℝ≥0∞)).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hdiam_le a) ih
    exact hlist c
  have hprod_ge :
      (∏ k : Fin n, setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
          (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k))) ≤
        ∑' p : ℕ × ℕ, ∏ k : Fin (n + m), (w k p : ℝ≥0∞) := by
    let F : Fin (n + m) → ℝ≥0∞ := fun k ↦
      combDist V (fun p ↦ (w k p : ℝ≥0∞))
        (h '' {x : EuclideanSpace ℝ (Fin (n + m)) |
          (∀ j : Fin (n + m), x j ∈ Icc (0 : ℝ) 1) ∧ x k = 0})
        (h '' {x : EuclideanSpace ℝ (Fin (n + m)) |
          (∀ j : Fin (n + m), x j ∈ Icc (0 : ℝ) 1) ∧ x k = 1})
    calc (∏ k : Fin n, setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
            (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k)))
        = (∏ k : Fin n, setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
            (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k))) * ∏ _k : Fin m, (1 : ℝ≥0∞) := by
            simp
      _ ≤ (∏ k : Fin n, F (Fin.castAdd m k)) * (∏ k : Fin m, F (Fin.natAdd n k)) :=
            mul_le_mul' (Finset.prod_le_prod fun k _ ↦ hcomb_left k)
              (Finset.prod_le_prod fun k _ ↦ hcomb_right k)
      _ = ∏ k : Fin (n + m), F k := (Fin.prod_univ_add F).symm
      _ ≤ ∑' p : ℕ × ℕ, ∏ k : Fin (n + m), (w k p : ℝ≥0∞) := hkin
  have hprod_eq : ∀ p : ℕ × ℕ,
      ∏ k : Fin (n + m), (w k p : ℝ≥0∞) =
        (ediam (U p.1 p.2)) ^ n * (M p.1 + ENNReal.ofReal (2 * r p.1)) ^ m := fun p ↦ by
    rw [Fin.prod_univ_add]
    congr 1
    · have h1 : ∀ k : Fin n, (w (Fin.castAdd m k) p : ℝ≥0∞) = ediam (U p.1 p.2) := fun k ↦ by
        rw [hw_coe]
        exact ite_eq_left (by simp [k.isLt])
      simp [h1]
    · have h2 : ∀ k : Fin m, (w (Fin.natAdd n k) p : ℝ≥0∞) =
          M p.1 + ENNReal.ofReal (2 * r p.1) := fun k ↦ by
        rw [hw_coe, ite_eq_right (by simp)]
      simp [h2]
  calc (∏ k : Fin n, setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
          (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k)))
      ≤ ∑' p : ℕ × ℕ, ∏ k : Fin (n + m), (w k p : ℝ≥0∞) := hprod_ge
    _ = ∑' p : ℕ × ℕ, (ediam (U p.1 p.2)) ^ n * (M p.1 + ENNReal.ofReal (2 * r p.1)) ^ m :=
        tsum_congr hprod_eq
    _ = ∑' i : ℕ, ∑' j : ℕ, (ediam (U i j)) ^ n * (M i + ENNReal.ofReal (2 * r i)) ^ m :=
        tsum_prod' (f := fun p : ℕ × ℕ ↦
          (ediam (U p.1 p.2)) ^ n * (M p.1 + ENNReal.ofReal (2 * r p.1)) ^ m)
    _ = ∑' i : ℕ, (∑' j : ℕ, (ediam (U i j)) ^ n) * (M i + ENNReal.ofReal (2 * r i)) ^ m :=
        tsum_congr fun i ↦ ENNReal.tsum_mul_right
    _ ≤ ∑' i : ℕ, (hausdorffContent n (f '' S i) * (M i) ^ m + η i) := tsum_le_tsum hU_bound
    _ = (∑' i : ℕ, hausdorffContent n (f '' S i) * (M i) ^ m) + ∑' i : ℕ, (η i : ℝ≥0∞) :=
        tsum_add
    _ ≤ (∑' i : ℕ, hausdorffContent n (f '' S i) * (M i) ^ m) + ε :=
        add_le_add le_rfl hη_sum.le

end LowerBoundHelpers

section MainLowerBounds

/-- **Opposite-face lower bound for arbitrary-cover mapping content**: for any continuous map
$f \colon [0, 1]^{n+m} \to Y$ into a metric space,
$\prod_{k=1}^n \mathrm{dist}_Y(f(F_k), f(F'_k)) \le
\hat{\mathcal{H}}^{n,m}_\infty(f, [0, 1]^{n+m})$. -/
theorem prod_faceDist_le_arbMappingContent {n m : ℕ} {Y : Type*} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y} (hf : ContinuousOn f (closedUnitCube (n + m))) :
    ∏ k : Fin n, setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
        (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) ≤
      arbMappingContent n m f (closedUnitCube (n + m)) := by
  rw [arbMappingContent_def]
  refine le_iInf fun S ↦ le_iInf fun hS_sub ↦ le_iInf fun hS_cov ↦ ?_
  refine prod_faceDist_le_tsum_of_cover hf hS_sub hS_cov (fun i ↦ ediam (S i))
    (fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((ediam_mono (hS_sub i)).trans (ediam_closedUnitCube_le (n + m)))) ?_
  intro i k x hx y hy
  have h1 : edist (x (Fin.natAdd n k)) (y (Fin.natAdd n k)) ≤ edist x y := by
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcoord := PiLp.norm_apply_le (x - y) (Fin.natAdd n k)
    simpa [dist_eq_norm] using hcoord
  exact h1.trans (edist_le_ediam_of_mem hx hy)

/-- **Opposite-face lower bound for dyadic mapping content**: for any continuous map
$f \colon [0, 1]^{n+m} \to Y$ into a metric space,
$\prod_{k=1}^n \mathrm{dist}_Y(f(F_k), f(F'_k)) \le
\mathcal{H}^{n,m}_\infty(f, [0, 1]^{n+m})$. -/
theorem prod_faceDist_le_mappingContent {n m : ℕ} {Y : Type*} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y} (hf : ContinuousOn f (closedUnitCube (n + m))) :
    ∏ k : Fin n, setEDist (f '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
        (f '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) ≤
      mappingContent n m f (closedUnitCube (n + m)) := by
  classical
  rw [mappingContent_def]
  refine le_iInf fun 𝒞 ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  have : Countable 𝒞 := Subtype.countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat 𝒞
  let S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m))) := fun i ↦
    if h : ∃ Q : 𝒞, e Q = i then UnitDyadicCube.closedSet (Classical.choose h).1 else ∅
  let M : ℕ → ℝ≥0∞ := fun i ↦
    if h : ∃ Q : 𝒞, e Q = i then ENNReal.ofReal (UnitDyadicCube.side (Classical.choose h).1) else 0
  have hS_sub : ∀ i, S i ⊆ closedUnitCube (n + m) := fun i ↦ by
    dsimp only [S]
    split_ifs with h
    · exact UnitDyadicCube.closedSet_subset_closedUnitCube (Classical.choose h).1
    · exact empty_subset _
  have hS_cov : closedUnitCube (n + m) ⊆ ⋃ i, S i := fun x hx ↦ by
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov hx)
    refine mem_iUnion.mpr ⟨e ⟨Q, hQ⟩, ?_⟩
    have hex : ∃ R : 𝒞, e R = e ⟨Q, hQ⟩ := ⟨⟨Q, hQ⟩, rfl⟩
    dsimp only [S]
    rw [dite_eq_left hex, he (Classical.choose_spec hex)]
    exact hxQ
  have hM_fin : ∀ i, M i ≠ ⊤ := fun i ↦ by
    dsimp only [M]
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have hM_coord : ∀ (i : ℕ) (k : Fin m),
      ∀ x ∈ S i, ∀ y ∈ S i, edist (x (Fin.natAdd n k)) (y (Fin.natAdd n k)) ≤ M i := by
    intro i k x hx y hy
    dsimp only [S, M] at hx hy ⊢
    split_ifs at hx hy ⊢ with h
    · set Q := (Classical.choose h).1
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq, abs_le]
      have hxk := hx (Fin.natAdd n k)
      have hyk := hy (Fin.natAdd n k)
      exact ⟨by linarith, by linarith⟩
    · exact hx.elim
  have hmain := prod_faceDist_le_tsum_of_cover hf hS_sub hS_cov M hM_fin hM_coord
  refine hmain.trans_eq ?_
  have hsupp : Function.support (fun i ↦ hausdorffContent n (f '' S i) * (M i) ^ m) ⊆ range e := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hnot
    exact hi (by
      dsimp only [S, M]
      have hneg : ¬ ∃ Q : 𝒞, e Q = i := fun h ↦ hnot h
      rw [dite_eq_right hneg, image_empty, hausdorffContent_empty, zero_mul])
  rw [← Function.Injective.tsum_eq he hsupp]
  refine tsum_congr fun Q ↦ ?_
  have hex : ∃ R : 𝒞, e R = e Q := ⟨Q, rfl⟩
  dsimp only [S, M]
  simp only [dite_eq_left hex, he (Classical.choose_spec hex)]

/-- Coordinate projection lower bound on arbitrary-cover mapping content:
$1 \le \hat{\mathcal{H}}^{n,m}_\infty(\pi_n, [0, 1]^{n+m})$. -/
theorem one_le_arbMappingContent_splitLeft (n m : ℕ) :
    1 ≤ arbMappingContent n m (splitLeft n m) (closedUnitCube (n + m)) := by
  have h := prod_faceDist_le_arbMappingContent (n := n) (m := m)
    (lipschitzWith_splitLeft n m).continuous.continuousOn
  refine le_trans ?_ h
  calc (1 : ℝ≥0∞) = ∏ _k : Fin n, (1 : ℝ≥0∞) := by simp
    _ ≤ ∏ k : Fin n, setEDist (splitLeft n m '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
          (splitLeft n m '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) := by
        gcongr with k
        rw [le_setEDist_iff]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [edist_dist, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcoord := PiLp.norm_apply_le (splitLeft n m x - splitLeft n m y) k
        have h0 : x (Fin.castAdd m k) = 0 := hx.2
        have h1 : y (Fin.castAdd m k) = 1 := hy.2
        have habs : |(splitLeft n m x - splitLeft n m y) k| = 1 := by
          simp [h0, h1]
        rw [dist_eq_norm]
        exact habs.symm.le.trans (by simpa [Real.norm_eq_abs] using hcoord)

/-- Coordinate projection lower bound on dyadic mapping content:
$1 \le \mathcal{H}^{n,m}_\infty(\pi_n, [0, 1]^{n+m})$. -/
theorem one_le_mappingContent_splitLeft (n m : ℕ) :
    1 ≤ mappingContent n m (splitLeft n m) (closedUnitCube (n + m)) := by
  have h := prod_faceDist_le_mappingContent (n := n) (m := m)
    (lipschitzWith_splitLeft n m).continuous.continuousOn
  refine le_trans ?_ h
  calc (1 : ℝ≥0∞) = ∏ _k : Fin n, (1 : ℝ≥0∞) := by simp
    _ ≤ ∏ k : Fin n, setEDist (splitLeft n m '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
          (splitLeft n m '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) := by
        gcongr with k
        rw [le_setEDist_iff]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [edist_dist, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcoord := PiLp.norm_apply_le (splitLeft n m x - splitLeft n m y) k
        have h0 : x (Fin.castAdd m k) = 0 := hx.2
        have h1 : y (Fin.castAdd m k) = 1 := hy.2
        have habs : |(splitLeft n m x - splitLeft n m y) k| = 1 := by
          simp [h0, h1]
        rw [dist_eq_norm]
        exact habs.symm.le.trans (by simpa [Real.norm_eq_abs] using hcoord)

/-- Coordinate projection upper bound on dyadic mapping content:
$\mathcal{H}^{n,m}_\infty(\pi_n, [0, 1]^{n+m}) \le (\sqrt{n})^n$. -/
theorem mappingContent_splitLeft_le (n m : ℕ) :
    mappingContent n m (splitLeft n m) (closedUnitCube (n + m)) ≤
      (ENNReal.ofReal (Real.sqrt n)) ^ n := by
  have hQ : closedUnitCube (n + m) ⊆ UnitDyadicCube.closedSet (UnitDyadicCube.root (n + m)) :=
    (UnitDyadicCube.closedSet_root (n + m)).symm.subset
  refine (mappingContent_le_hausdorffContent_mul_side (n := n) (m := m) (splitLeft n m) hQ).trans
    ?_
  rw [UnitDyadicCube.side_root, ENNReal.ofReal_one, one_pow, mul_one, UnitDyadicCube.closedSet_root]
  have himg : splitLeft n m '' closedUnitCube (n + m) ⊆ closedUnitCube n := by
    rintro _ ⟨x, hx, rfl⟩ k
    exact hx (Fin.castAdd m k)
  have hcov : splitLeft n m '' closedUnitCube (n + m) ⊆
      ⋃ _i ∈ ({0} : Finset ℕ), closedUnitCube n := by
    intro y hy
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
    exact himg hy
  have hle := hausdorffContent_le_sum_finset (n : ℝ) (I := ({0} : Finset ℕ))
    (U := fun _ ↦ closedUnitCube n) hcov
  refine hle.trans ?_
  simp only [Finset.sum_singleton]
  refine iSup_le fun _ ↦ ?_
  rw [ENNReal.rpow_natCast]
  exact pow_le_pow_left' (ediam_closedUnitCube_le n) n

/-- **Local positive mapping-content lower bound**: given $n, m \in \mathbb{N}$ and $c > 0$, there
exist $\eta_0 = \eta_0(n, m, c) > 0$ and $C = C(n, m, c) > 0$ such that for every metric space $Y$,
every map $f \colon \mathbb{R}^{n+m} \to Y$ continuous on $[0, 1]^{n+m}$, every dyadic cube $Q$,
every seminorm $N$ on $\mathbb{R}^{n+m}$, and every $n$-dimensional subspace
$P \subseteq \mathbb{R}^{n+m}$ with $N(v) \ge c\|v\|$ on $P$ and
$|d_Y(f(x), f(y)) - N(x - y)| < \eta_0 \cdot (3\,\mathrm{side}(Q))$ on $3Q \cap [0, 1]^{n+m}$, one
has $C \cdot |Q| \le \mathcal{H}^{n,m}_\infty(f, Q)$. -/
theorem mappingContent_ge_volume_of_seminorm_approx (n m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (η₀ C : ℝ), 0 < η₀ ∧ 0 < C ∧
      ∀ {Y : Type*} [MetricSpace Y] {f : EuclideanSpace ℝ (Fin (n + m)) → Y},
        ContinuousOn f (closedUnitCube (n + m)) →
        ∀ (Q : UnitDyadicCube (n + m))
          (N : Seminorm ℝ (EuclideanSpace ℝ (Fin (n + m))))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + m)))),
          Module.finrank ℝ P = n →
          (∀ v ∈ P, c * ‖v‖ ≤ N v) →
          (∀ x ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
            ∀ y ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m),
            |dist (f x) (f y) - N (x - y)| < η₀ * (3 * UnitDyadicCube.side Q)) →
          ENNReal.ofReal C * volume (UnitDyadicCube.closedSet Q) ≤
            mappingContent n m f (UnitDyadicCube.closedSet Q) := by
  -- Set explicit positive dimension-and-coercivity constants.
  let d : ℕ := max 1 (n + m)
  let r₀ : ℝ := 1 / Real.sqrt d
  let κ : ℝ := c / (Real.sqrt (max 1 n) * Real.sqrt (max 1 (n + m)))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr₀_pos : 0 < r₀ := div_pos one_pos (Real.sqrt_pos.mpr hd_pos)
  have hκ_pos : 0 < κ := by
    refine div_pos hc (mul_pos (Real.sqrt_pos.mpr ?_) (Real.sqrt_pos.mpr ?_)) <;>
      exact_mod_cast (show 0 < max 1 _ by omega)
  let η₀ : ℝ := κ * r₀ / 6
  have hη₀_pos : 0 < η₀ := by positivity
  let a : ℝ := κ * r₀ / 2
  have ha_pos : 0 < a := by positivity
  let C : ℝ := a ^ n * r₀ ^ m / (Real.sqrt d) ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨η₀, C, hη₀_pos, hC_pos, ?_⟩
  intro Y _ f hf Q N P hP hcoerc happrox
  obtain ⟨b, hb⟩ := PaperLib.Seminorm.exists_orthonormalBasis_lower_bound N P hP hc hcoerc
  -- Construct the rotated and scaled cube
  -- `Q' = φ '' [0, 1]^{n+m} ⊆ UnitDyadicCube.closedSet Q`, where
  -- `φ(t) = UnitDyadicCube.center Q + (r₀ * UnitDyadicCube.side Q) • ∑ i, (t i - 1/2) • b i`.
  let s' : ℝ := r₀ * UnitDyadicCube.side Q
  have hs'_pos : 0 < s' := mul_pos hr₀_pos (UnitDyadicCube.side_pos Q)
  let φ : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)) :=
    fun t ↦ UnitDyadicCube.center Q + s' • ∑ i : Fin (n + m), (t i - 1 / 2) • b i
  have hφ_dist : ∀ t₁ t₂ : EuclideanSpace ℝ (Fin (n + m)),
      dist (φ t₁) (φ t₂) = s' * dist t₁ t₂ := fun t₁ t₂ ↦ by
    have hdiff : φ t₁ - φ t₂ = s' • ∑ i : Fin (n + m), (t₁ i - t₂ i) • b i := by
      dsimp only [φ]
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs'_pos.le]
    congr 1
    have hnorm_b : ‖∑ i : Fin (n + m), (t₁ i - t₂ i) • b i‖ =
        Real.sqrt (∑ i : Fin (n + m), (t₁ i - t₂ i) ^ 2) := by
      have hsq : ‖∑ i : Fin (n + m), (t₁ i - t₂ i) • b i‖ ^ 2 =
          ∑ i : Fin (n + m), (t₁ i - t₂ i) ^ 2 := by
        rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrepr_i : b.repr (∑ j : Fin (n + m), (t₁ j - t₂ j) • b j) i = t₁ i - t₂ i := by
          rw [b.repr_apply_apply, inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
          · intro j _ hji
            rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
        rw [hrepr_i, Real.norm_eq_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm_b, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
  have hφ_sub : ∀ t ∈ closedUnitCube (n + m), φ t ∈ UnitDyadicCube.closedSet Q := by
    intro t ht k
    have hnorm : ‖φ t - UnitDyadicCube.center Q‖ ≤ UnitDyadicCube.side Q / 2 := by
      have hcenter : φ (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) = UnitDyadicCube.center Q := by
        simp [φ]
      rw [← dist_eq_norm, ← hcenter, hφ_dist]
      have hdt : dist t (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) ≤ Real.sqrt d / 2 := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin (n + m), dist (t i) (1 / 2 : ℝ) ^ 2 ≤ (d : ℝ) / 4 := by
          calc ∑ i : Fin (n + m), dist (t i) (1 / 2 : ℝ) ^ 2
              ≤ ∑ _i : Fin (n + m), (1 / 4 : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.dist_eq, sq_abs]
                have hti := ht i
                nlinarith [hti.1, hti.2]
            _ = (n + m : ℕ) * (1 / 4 : ℝ) := by simp
            _ ≤ (d : ℝ) / 4 := by
                have hnm : ((n + m : ℕ) : ℝ) ≤ d := by exact_mod_cast (show n + m ≤ d by omega)
                linarith
        calc Real.sqrt (∑ i : Fin (n + m), dist (t i) (1 / 2 : ℝ) ^ 2)
            ≤ Real.sqrt ((d : ℝ) / 4) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt d / 2 := by
              rw [Real.sqrt_div hd_pos.le,
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]]
      calc s' * dist t (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))
          ≤ s' * (Real.sqrt d / 2) := mul_le_mul_of_nonneg_left hdt hs'_pos.le
        _ = UnitDyadicCube.side Q / 2 := by
            dsimp only [s', r₀]
            field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
    have hcoord : |φ t k - UnitDyadicCube.center Q k| ≤ UnitDyadicCube.side Q / 2 := by
      have h := PiLp.norm_apply_le (φ t - UnitDyadicCube.center Q) k
      simpa using h.trans hnorm
    have habs := abs_le.mp hcoord
    simp only [UnitDyadicCube.center_apply] at habs
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hφ_cont : Continuous φ := by
    have hsum_cont : ∀ s : Finset (Fin (n + m)),
        Continuous (fun t : EuclideanSpace ℝ (Fin (n + m)) ↦
          ∑ i ∈ s, (t i - 1 / 2) • b i) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | cons i s hi ih =>
        simp_rw [Finset.sum_cons]
        exact (((EuclideanSpace.proj i).continuous.sub continuous_const).smul
          continuous_const).add ih
    exact continuous_const.add (hsum_cont Finset.univ |>.const_smul s')
  -- Lower bound opposite-face distances of `f ∘ φ` on `[0, 1]^{n+m}`.
  have hface_ge : ∀ k : Fin n,
      ENNReal.ofReal (a * UnitDyadicCube.side Q) ≤
        setEDist ((f ∘ φ) '' unitCubeFaceLo (n + m) (Fin.castAdd m k))
          ((f ∘ φ) '' unitCubeFaceHi (n + m) (Fin.castAdd m k)) := by
    intro k
    rw [le_setEDist_iff]
    rintro _ ⟨t₀, ht₀, rfl⟩ _ ⟨t₁, ht₁, rfl⟩
    have hx₀_Q : φ t₀ ∈ UnitDyadicCube.closedSet Q := hφ_sub t₀ ht₀.1
    have hx₁_Q : φ t₁ ∈ UnitDyadicCube.closedSet Q := hφ_sub t₁ ht₁.1
    have hx₀_3Q : φ t₀ ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m) :=
      ⟨UnitDyadicCube.closedSet_subset_closedDilate (by norm_num) Q hx₀_Q,
        UnitDyadicCube.closedSet_subset_closedUnitCube Q hx₀_Q⟩
    have hx₁_3Q : φ t₁ ∈ UnitDyadicCube.closedDilate 3 Q ∩ closedUnitCube (n + m) :=
      ⟨UnitDyadicCube.closedSet_subset_closedDilate (by norm_num) Q hx₁_Q,
        UnitDyadicCube.closedSet_subset_closedUnitCube Q hx₁_Q⟩
    have hdiff_φ : φ t₁ - φ t₀ = ∑ i : Fin (n + m), (s' * (t₁ i - t₀ i)) • b i := by
      dsimp only [φ]
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul, smul_smul]
      congr 1
      ring
    have hN_ge : κ * s' ≤ N (φ t₁ - φ t₀) := by
      rw [hdiff_φ]
      have h1 := hb (fun i ↦ s' * (t₁ i - t₀ i))
      have h2 : s' ≤ ∑ i : Fin n, |s' * (t₁ (Fin.castAdd m i) - t₀ (Fin.castAdd m i))| := by
        calc s' = |s' * (t₁ (Fin.castAdd m k) - t₀ (Fin.castAdd m k))| := by
              rw [ht₁.2, ht₀.2, sub_zero, mul_one, abs_of_pos hs'_pos]
          _ ≤ ∑ i : Fin n, |s' * (t₁ (Fin.castAdd m i) - t₀ (Fin.castAdd m i))| :=
              Finset.single_le_sum
                (f := fun i : Fin n ↦ |s' * (t₁ (Fin.castAdd m i) - t₀ (Fin.castAdd m i))|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      exact (mul_le_mul_of_nonneg_left h2 hκ_pos.le).trans h1
    have happ := happrox (φ t₁) hx₁_3Q (φ t₀) hx₀_3Q
    have hdist_ge : a * UnitDyadicCube.side Q ≤ dist (f (φ t₀)) (f (φ t₁)) := by
      rw [dist_comm]
      have hlo := (abs_lt.mp happ).1
      have hκs : κ * s' = 2 * (a * UnitDyadicCube.side Q) := by dsimp only [a, s']; ring
      have hη3 : η₀ * (3 * UnitDyadicCube.side Q) = a * UnitDyadicCube.side Q := by
        dsimp only [η₀, a]; ring
      linarith
    rw [Function.comp_apply, Function.comp_apply, edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist_ge
  -- Apply the opposite-face lower bound (`prod_faceDist_le_arbMappingContent`) to `f ∘ φ`.
  have hcomp_cont : ContinuousOn (f ∘ φ) (closedUnitCube (n + m)) :=
    hf.comp hφ_cont.continuousOn fun t ht ↦
      UnitDyadicCube.closedSet_subset_closedUnitCube Q (hφ_sub t ht)
  have harb_comp : (ENNReal.ofReal (a * UnitDyadicCube.side Q)) ^ n ≤
      arbMappingContent n m (f ∘ φ) (closedUnitCube (n + m)) := by
    have hprod := prod_faceDist_le_arbMappingContent (n := n) (m := m) hcomp_cont
    refine le_trans ?_ hprod
    calc (ENNReal.ofReal (a * UnitDyadicCube.side Q)) ^ n
        = ∏ _k : Fin n, ENNReal.ofReal (a * UnitDyadicCube.side Q) := by simp
      _ ≤ _ := by gcongr with k; exact hface_ge k
  -- Relate `arbMappingContent n m (f ∘ φ) [0, 1]^{n+m}` to
  -- `arbMappingContent n m f (φ '' [0, 1]^{n+m})` via `dist (φ t₁) (φ t₂) = s' * dist t₁ t₂`.
  have harb_scale :
      (ENNReal.ofReal s') ^ m * arbMappingContent n m (f ∘ φ) (closedUnitCube (n + m)) ≤
        arbMappingContent n m f (φ '' closedUnitCube (n + m)) := by
    conv_rhs => rw [arbMappingContent_def]
    refine le_iInf fun S ↦ le_iInf fun _ ↦ le_iInf fun hS_cov ↦ ?_
    let T : ℕ → Set (EuclideanSpace ℝ (Fin (n + m))) := fun i ↦ φ ⁻¹' S i ∩ closedUnitCube (n + m)
    have hT_sub : ∀ i, T i ⊆ closedUnitCube (n + m) := fun _ ↦ inter_subset_right
    have hT_cov : closedUnitCube (n + m) ⊆ ⋃ i, T i := fun t ht ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hS_cov ⟨t, ht, rfl⟩)
      exact mem_iUnion.mpr ⟨i, hi, ht⟩
    calc (ENNReal.ofReal s') ^ m * arbMappingContent n m (f ∘ φ) (closedUnitCube (n + m))
        ≤ (ENNReal.ofReal s') ^ m *
            ∑' i, hausdorffContent n ((f ∘ φ) '' T i) * (ediam (T i)) ^ m :=
          mul_le_mul_of_nonneg_left (arbMappingContent_le_tsum (f ∘ φ) hT_sub hT_cov) zero_le
      _ = ∑' i, (ENNReal.ofReal s') ^ m *
            (hausdorffContent n ((f ∘ φ) '' T i) * (ediam (T i)) ^ m) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' i, hausdorffContent n (f '' S i) * (ediam (S i)) ^ m := by
          refine tsum_le_tsum fun i ↦ ?_
          have hH : hausdorffContent n ((f ∘ φ) '' T i) ≤ hausdorffContent n (f '' S i) := by
            refine hausdorffContent_mono n ?_
            rintro _ ⟨t, ⟨htS, _⟩, rfl⟩
            exact ⟨φ t, htS, rfl⟩
          have hdiam : ENNReal.ofReal s' * ediam (T i) ≤ ediam (S i) := by
            have hs'_ne0 : ENNReal.ofReal s' ≠ 0 := (ENNReal.ofReal_pos.mpr hs'_pos).ne'
            have hle_div : ediam (T i) ≤ ediam (S i) / ENNReal.ofReal s' := by
              refine ediam_le fun t₁ ht₁ t₂ ht₂ ↦ ?_
              rw [ENNReal.le_div_iff_mul_le (Or.inl hs'_ne0) (Or.inl ENNReal.ofReal_ne_top),
                mul_comm]
              have hed : ENNReal.ofReal s' * edist t₁ t₂ = edist (φ t₁) (φ t₂) := by
                rw [edist_dist, edist_dist, hφ_dist, ENNReal.ofReal_mul hs'_pos.le]
              rw [hed]
              exact edist_le_ediam_of_mem ht₁.1 ht₂.1
            calc ENNReal.ofReal s' * ediam (T i)
                ≤ ENNReal.ofReal s' * (ediam (S i) / ENNReal.ofReal s') :=
                  mul_le_mul_of_nonneg_left hle_div zero_le
              _ = ediam (S i) := by
                  rw [mul_comm, ENNReal.div_mul_cancel hs'_ne0 ENNReal.ofReal_ne_top]
          calc (ENNReal.ofReal s') ^ m *
                (hausdorffContent n ((f ∘ φ) '' T i) * (ediam (T i)) ^ m)
              = hausdorffContent n ((f ∘ φ) '' T i) * (ENNReal.ofReal s' * ediam (T i)) ^ m := by
                  rw [mul_pow]; ac_rfl
            _ ≤ hausdorffContent n (f '' S i) * (ediam (S i)) ^ m := by
                  gcongr
  -- Chain `Q' ⊆ Q`, `arbMappingContent ≤ √d^m * mappingContent`,
  -- and `volume (UnitDyadicCube.closedSet Q) = (UnitDyadicCube.side Q)^(n+m)`.
  have hQ'_sub : φ '' closedUnitCube (n + m) ⊆ UnitDyadicCube.closedSet Q := by
    rintro _ ⟨t, ht, rfl⟩
    exact hφ_sub t ht
  have hsqrt_le : ENNReal.ofReal (Real.sqrt (n + m)) ≤ ENNReal.ofReal (Real.sqrt d) :=
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by exact_mod_cast (show n + m ≤ d by omega)))
  have hstep1 : (ENNReal.ofReal (a * UnitDyadicCube.side Q)) ^ n * (ENNReal.ofReal s') ^ m ≤
      (ENNReal.ofReal (Real.sqrt d)) ^ m * mappingContent n m f (UnitDyadicCube.closedSet Q) := by
    calc (ENNReal.ofReal (a * UnitDyadicCube.side Q)) ^ n * (ENNReal.ofReal s') ^ m
        = (ENNReal.ofReal s') ^ m * (ENNReal.ofReal (a * UnitDyadicCube.side Q)) ^ n :=
          mul_comm _ _
      _ ≤ (ENNReal.ofReal s') ^ m * arbMappingContent n m (f ∘ φ) (closedUnitCube (n + m)) := by
          gcongr
      _ ≤ arbMappingContent n m f (φ '' closedUnitCube (n + m)) := harb_scale
      _ ≤ arbMappingContent n m f (UnitDyadicCube.closedSet Q) :=
          arbMappingContent_mono f hQ'_sub
      _ ≤ (ENNReal.ofReal (Real.sqrt (n + m))) ^ m *
            mappingContent n m f (UnitDyadicCube.closedSet Q) :=
          arbMappingContent_le_mappingContent n m f (UnitDyadicCube.closedSet Q)
      _ ≤ (ENNReal.ofReal (Real.sqrt d)) ^ m *
            mappingContent n m f (UnitDyadicCube.closedSet Q) := by
          gcongr
  have hden_pos : (0 : ℝ≥0∞) < (ENNReal.ofReal (Real.sqrt d)) ^ m :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hd_pos)) m
  have hden_top : (ENNReal.ofReal (Real.sqrt d)) ^ m ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [UnitDyadicCube.volume_closedSet Q, ← ENNReal.ofReal_mul hC_pos.le]
  have hLHS : ENNReal.ofReal (C * UnitDyadicCube.side Q ^ (n + m)) *
        (ENNReal.ofReal (Real.sqrt d)) ^ m =
      (ENNReal.ofReal (a * UnitDyadicCube.side Q)) ^ n * (ENNReal.ofReal s') ^ m := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg d),
      ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (pow_nonneg (UnitDyadicCube.side_nonneg Q) _)),
      ← ENNReal.ofReal_pow (mul_nonneg ha_pos.le (UnitDyadicCube.side_nonneg Q)),
      ← ENNReal.ofReal_pow hs'_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg ha_pos.le (UnitDyadicCube.side_nonneg Q)) n)]
    congr 1
    dsimp only [C, s']
    rw [pow_add, mul_pow, mul_pow]
    have hsd : (Real.sqrt d) ^ m ≠ 0 := pow_ne_zero m (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hsd]
  have hmul : ENNReal.ofReal (C * UnitDyadicCube.side Q ^ (n + m)) *
        (ENNReal.ofReal (Real.sqrt d)) ^ m ≤
      mappingContent n m f (UnitDyadicCube.closedSet Q) *
        (ENNReal.ofReal (Real.sqrt d)) ^ m := by
    rw [hLHS, mul_comm (mappingContent n m f (UnitDyadicCube.closedSet Q))]
    exact hstep1
  exact (ENNReal.mul_le_mul_iff_left hden_pos.ne' hden_top).mp hmul

end MainLowerBounds

end PaperLib.MeasureTheory
