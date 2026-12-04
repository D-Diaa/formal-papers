module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import TauCeti.Topology.Covering.Pullback

/-!
# The Shrinking Wedge of Circles and Its Unwrapped Covering Space

This module constructs the planar shrinking wedge of circles
$B = \bigcup_{n \in \mathbb{N}} C_n \subseteq \mathbb{R}^2$, where $C_n$ is the circle of center
$(\frac{1}{n+1}, 0)$ and radius $\frac{1}{n+1}$, together with the covering space
$p \colon E \to B$ obtained by unwrapping the outer circle $C_0$ to $\mathbb{R}$ and attaching a
copy of the inner circles $\bigcup_{n \ge 1} C_n$ at every integer $k \in \mathbb{Z}$.

This covering map has countably infinite ($\mathbb{Z}$-indexed) fibers and serves as the lower
covering map in `PaperLib.AlgebraicTopology.UniversalCover.Pathologies` to show that the
composition of covering maps need not be a covering map when the lower covering has infinite
fibers (compare Hatcher, *Algebraic Topology*, §1.3, Exercise 1.3.16, and Munkres, *Topology*,
§53).

## Main declarations

- `CoveringMap.shrinkingWedgeCircle`, `CoveringMap.shrinkingWedgeSet`,
  `CoveringMap.shrinkingWedgeInnerSet`, `CoveringMap.ShrinkingWedge`,
  `CoveringMap.instNontrivialShrinkingWedge`: the circles $C_n$, the nontrivial shrinking
  wedge $B = \bigcup_{n \in \mathbb{N}} C_n$, and the inner sub-wedge $\bigcup_{n \ge 1} C_n$.
- `CoveringMap.isClosed_iUnion_shrinkingWedgeCircle_of_subset`,
  `CoveringMap.isClosed_shrinkingWedgeInnerSet`: closedness of any sub-union
  $\bigcup_{n \in S} C_n$ and of the inner sub-wedge in $\mathbb{R}^2$.
- `CoveringMap.shrinkingWedgeCoverSet`, `CoveringMap.ShrinkingWedgeCover`,
  `CoveringMap.instNontrivialShrinkingWedgeCover`, `CoveringMap.shrinkingWedgeProj`: the
  nontrivial unwrapped covering space $E$ and its projection $p \colon E \to B$.
- `CoveringMap.isEvenlyCovered_of_sections`: helper constructing `IsEvenlyCovered` from a
  continuous sheet-index map and a family of continuous local sections.
- `CoveringMap.isCoveringMap_shrinkingWedgeProj`: proof that `shrinkingWedgeProj` is a
  covering map.
- `CoveringMap.shrinkingWedgeProj_fiber_equiv_int`,
  `CoveringMap.infinite_preimage_shrinkingWedgeProj`: every fiber of `shrinkingWedgeProj`
  is in bijection with $\mathbb{Z}$ and hence infinite.
-/

@[expose] public section

open Set Topology

namespace CoveringMap

/-- Helper: given an open base neighborhood `U ∋ b`, a discrete fiber `I`, a continuous sheet-index
map `idx : f ⁻¹' U → I`, and continuous local sections `sec : I → U → E` inverting `(f, idx)`,
conclude `IsEvenlyCovered f b (f ⁻¹' {b})`. -/
theorem isEvenlyCovered_of_sections {E B I : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace I] [DiscreteTopology I]
    {f : E → B} (hf : Continuous f) {b : B} {U : Set B} (hb : b ∈ U) (hU : IsOpen U)
    (idx : f ⁻¹' U → I) (hidx : Continuous idx)
    (sec : I → U → E) (hsec : ∀ i, Continuous (sec i))
    (hproj : ∀ i u, f (sec i u) = u.1)
    (hidx_sec : ∀ i u, idx ⟨sec i u, Set.mem_preimage.mpr (hproj i u ▸ u.2)⟩ = i)
    (hsec_idx : ∀ e : f ⁻¹' U, sec (idx e) ⟨f e.1, e.2⟩ = e.1) :
    IsEvenlyCovered f b (f ⁻¹' {b}) := by
  have hE : IsEvenlyCovered f b I := by
    let H : (f ⁻¹' U) ≃ₜ U × I :=
      { toFun e := (⟨f e.1, e.2⟩, idx e)
        invFun p := ⟨sec p.2 p.1, Set.mem_preimage.mpr (hproj p.2 p.1 ▸ p.1.2)⟩
        left_inv e := Subtype.ext (hsec_idx e)
        right_inv p := Prod.ext (Subtype.ext (hproj p.2 p.1)) (hidx_sec p.2 p.1)
        continuous_toFun :=
          ((hf.comp continuous_subtype_val).subtype_mk _).prodMk hidx
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_prod_of_discrete_right.mpr hsec }
    exact ⟨inferInstance, U, hb, hU, hU.preimage hf, H, fun _ ↦ rfl⟩
  exact hE.to_isEvenlyCovered_preimage

/-- The $n$-th circle $C_n \subseteq \mathbb{R}^2$ of center $(\frac{1}{n+1}, 0)$ and radius
$\frac{1}{n+1}$ in the shrinking wedge of circles. -/
def shrinkingWedgeCircle (n : ℕ) : Set (ℝ × ℝ) :=
  {p | (p.1 - 1 / ((n : ℝ) + 1)) ^ 2 + p.2 ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2}

/-- Defining formula for `CoveringMap.shrinkingWedgeCircle`. -/
theorem shrinkingWedgeCircle_def (n : ℕ) :
    shrinkingWedgeCircle n =
      {p : ℝ × ℝ | (p.1 - 1 / ((n : ℝ) + 1)) ^ 2 + p.2 ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2} :=
  rfl

/-- Membership characterization for `CoveringMap.shrinkingWedgeCircle n`. -/
@[grind =]
theorem mem_shrinkingWedgeCircle_iff {n : ℕ} {p : ℝ × ℝ} :
    p ∈ shrinkingWedgeCircle n ↔
      (p.1 - 1 / ((n : ℝ) + 1)) ^ 2 + p.2 ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 :=
  Iff.rfl

/-- The origin `(0, 0)` belongs to every circle `shrinkingWedgeCircle n`. -/
@[simp]
theorem zero_mem_shrinkingWedgeCircle (n : ℕ) : ((0 : ℝ), (0 : ℝ)) ∈ shrinkingWedgeCircle n := by
  simp [shrinkingWedgeCircle_def]

/-- Every circle `shrinkingWedgeCircle n` is closed in `ℝ × ℝ`. -/
theorem isClosed_shrinkingWedgeCircle (n : ℕ) : IsClosed (shrinkingWedgeCircle n) := by
  refine isClosed_eq ?_ continuous_const
  fun_prop

/-- Equivalent squared-norm equation `p.1 ^ 2 + p.2 ^ 2 = 2 * p.1 / (n + 1)` on
`shrinkingWedgeCircle n`. -/
theorem shrinkingWedgeCircle_sq_sum {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ shrinkingWedgeCircle n) :
    p.1 ^ 2 + p.2 ^ 2 = 2 * p.1 / ((n : ℝ) + 1) := by
  rw [mem_shrinkingWedgeCircle_iff] at hp
  ring_nf at hp ⊢
  linarith

/-- Every point on `shrinkingWedgeCircle n` has nonnegative first coordinate. -/
theorem shrinkingWedgeCircle_fst_nonneg {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ shrinkingWedgeCircle n) :
    0 ≤ p.1 := by
  have h := shrinkingWedgeCircle_sq_sum hp
  have hsq : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv : 0 ≤ 2 * p.1 / ((n : ℝ) + 1) := h ▸ hsq
  have hmul : 0 ≤ 2 * p.1 :=
    (div_nonneg_iff.mp hdiv).resolve_right (fun hc ↦ by linarith [hc.2]) |>.1
  linarith

/-- Every point on `shrinkingWedgeCircle n` satisfies `p.1 ≤ 2 / (n + 1)`. -/
theorem shrinkingWedgeCircle_fst_le {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ shrinkingWedgeCircle n) :
    p.1 ≤ 2 / ((n : ℝ) + 1) := by
  have h := shrinkingWedgeCircle_sq_sum hp
  have hp2 : 0 ≤ p.2 ^ 2 := sq_nonneg _
  have hp1 : p.1 ^ 2 ≤ 2 * p.1 / ((n : ℝ) + 1) := by linarith
  by_cases h0 : p.1 = 0
  · rw [h0]; positivity
  · have hpos : 0 < p.1 := lt_of_le_of_ne (shrinkingWedgeCircle_fst_nonneg hp) (Ne.symm h0)
    have hmul : p.1 * p.1 ≤ p.1 * (2 / ((n : ℝ) + 1)) := by
      calc p.1 * p.1 = p.1 ^ 2 := (sq p.1).symm
        _ ≤ 2 * p.1 / ((n : ℝ) + 1) := hp1
        _ = p.1 * (2 / ((n : ℝ) + 1)) := by ring
    exact le_of_mul_le_mul_left hmul hpos

/-- Every point on `shrinkingWedgeCircle n` satisfies `|p.2| ≤ 1 / (n + 1)`. -/
theorem shrinkingWedgeCircle_abs_snd_le {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ shrinkingWedgeCircle n) :
    |p.2| ≤ 1 / ((n : ℝ) + 1) := by
  rw [mem_shrinkingWedgeCircle_iff] at hp
  have hsq : p.2 ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
    nlinarith [sq_nonneg (p.1 - 1 / ((n : ℝ) + 1))]
  have hn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  exact abs_le_of_sq_le_sq hsq hn

/-- Distinct circles `shrinkingWedgeCircle m` and `shrinkingWedgeCircle n` intersect only at
`(0, 0)`. -/
theorem shrinkingWedgeCircle_unique_index {m n : ℕ} {p : ℝ × ℝ}
    (hm : p ∈ shrinkingWedgeCircle m) (hn : p ∈ shrinkingWedgeCircle n) (hp : p ≠ (0, 0)) :
    m = n := by
  have hm' := shrinkingWedgeCircle_sq_sum hm
  have hn' := shrinkingWedgeCircle_sq_sum hn
  have hp1 : p.1 ≠ 0 := by
    intro h0
    rw [h0] at hm'
    norm_num at hm'
    exact hp (Prod.ext h0 hm')
  have heq : 2 * p.1 / ((m : ℝ) + 1) = 2 * p.1 / ((n : ℝ) + 1) := hm'.symm.trans hn'
  have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcast : (m : ℝ) + 1 = (n : ℝ) + 1 := by
    field_simp [hm0, hn0] at heq
    exact heq.symm
  exact_mod_cast add_right_cancel hcast

/-- The shrinking wedge of circles $B = \bigcup_{n \in \mathbb{N}} C_n \subseteq \mathbb{R}^2$. -/
def shrinkingWedgeSet : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, shrinkingWedgeCircle n

/-- Defining formula for `CoveringMap.shrinkingWedgeSet`. -/
theorem shrinkingWedgeSet_def : shrinkingWedgeSet = ⋃ n : ℕ, shrinkingWedgeCircle n :=
  rfl

/-- Membership characterization for `CoveringMap.shrinkingWedgeSet`. -/
@[grind =]
theorem mem_shrinkingWedgeSet_iff {p : ℝ × ℝ} :
    p ∈ shrinkingWedgeSet ↔ ∃ n : ℕ, p ∈ shrinkingWedgeCircle n :=
  mem_iUnion

/-- The inner circles $\bigcup_{n \ge 1} C_n \subseteq \mathbb{R}^2$ (all circles except the outer
unit circle $C_0$). -/
def shrinkingWedgeInnerSet : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, shrinkingWedgeCircle (n + 1)

/-- Defining formula for `CoveringMap.shrinkingWedgeInnerSet`. -/
theorem shrinkingWedgeInnerSet_def :
    shrinkingWedgeInnerSet = ⋃ n : ℕ, shrinkingWedgeCircle (n + 1) :=
  rfl

/-- Membership characterization for `CoveringMap.shrinkingWedgeInnerSet`. -/
@[grind =]
theorem mem_shrinkingWedgeInnerSet_iff {p : ℝ × ℝ} :
    p ∈ shrinkingWedgeInnerSet ↔ ∃ n : ℕ, p ∈ shrinkingWedgeCircle (n + 1) :=
  mem_iUnion

/-- Every sub-union `⋃ n ∈ S, shrinkingWedgeCircle n` is closed in `ℝ × ℝ`. -/
theorem isClosed_iUnion_shrinkingWedgeCircle_of_subset (S : Set ℕ) :
    IsClosed (⋃ n ∈ S, shrinkingWedgeCircle n) := by
  classical
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hp
  by_cases hp0 : p = (0, 0)
  · subst hp0
    have hS : S = ∅ := by
      ext n
      simp only [mem_empty_iff_false, iff_false]
      intro hn
      exact hp n hn (zero_mem_shrinkingWedgeCircle n)
    refine ⟨1, one_pos, fun q _ ↦ ?_⟩
    simp [hS]
  · have hnorm : 0 < max |p.1| |p.2| := by
      rcases lt_or_eq_of_le (abs_nonneg p.1) with h1 | h1
      · exact lt_of_lt_of_le h1 (le_max_left _ _)
      · rcases lt_or_eq_of_le (abs_nonneg p.2) with h2 | h2
        · exact lt_of_lt_of_le h2 (le_max_right _ _)
        · exact absurd (Prod.ext (abs_eq_zero.mp h1.symm) (abs_eq_zero.mp h2.symm)) hp0
    set r : ℝ := max |p.1| |p.2| / 2
    have hr : 0 < r := half_pos hnorm
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
    have hFinClosed : IsClosed (⋃ n ∈ Finset.range N,
        if n ∈ S then shrinkingWedgeCircle n else ∅) := by
      refine isClosed_biUnion_finset fun n _ ↦ ?_
      split_ifs
      · exact isClosed_shrinkingWedgeCircle n
      · exact isClosed_empty
    have hpNotFin : p ∉ (⋃ n ∈ Finset.range N,
        if n ∈ S then shrinkingWedgeCircle n else ∅) := by
      simp only [mem_iUnion, exists_prop]
      rintro ⟨n, _, hmem⟩
      split_ifs at hmem with hnS
      · exact hp n hnS hmem
      · exact hmem
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hFinClosed.isOpen_compl p hpNotFin
    refine ⟨min r δ, lt_min hr hδ, fun q hq ↦ ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro n hnS hqn
    by_cases hnN : n < N
    · have hqδ : q ∈ Metric.ball p δ := Metric.ball_subset_ball (min_le_right _ _) hq
      have hnot := hBall hqδ
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists] at hnot
      exact hnot n ⟨Finset.mem_range.mpr hnN, by simp [hnS, hqn]⟩
    · have hqr : dist q p < r := Metric.ball_subset_ball (min_le_left _ _) hq
      have hq1 : |q.1| ≤ 2 / ((n : ℝ) + 1) := by
        rw [abs_of_nonneg (shrinkingWedgeCircle_fst_nonneg hqn)]
        exact shrinkingWedgeCircle_fst_le hqn
      have hq2 : |q.2| ≤ 2 / ((n : ℝ) + 1) :=
        (shrinkingWedgeCircle_abs_snd_le hqn).trans (by
          have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          gcongr; norm_num)
      have hq_lt : max |q.1| |q.2| < r := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt hnN
        have hdiv : 2 / ((n : ℝ) + 1) < r := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have : 2 < r * (N : ℝ) := by
            have := (div_lt_iff₀ hr).mp hN
            linarith
          nlinarith
        exact max_lt (hq1.trans_lt hdiv) (hq2.trans_lt hdiv)
      have hdist : max |p.1| |p.2| - max |q.1| |q.2| ≤ dist q p := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |p.1| - |q.1| ≤ |q.1 - p.1| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have h2 : |p.2| - |q.2| ≤ |q.2 - p.2| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        exact sub_le_iff_le_add.mpr (max_le
          (by linarith [le_max_left |q.1 - p.1| |q.2 - p.2|, le_max_left |q.1| |q.2|])
          (by linarith [le_max_right |q.1 - p.1| |q.2 - p.2|, le_max_right |q.1| |q.2|]))
      have hr_eq : r = max |p.1| |p.2| / 2 := rfl
      linarith

/-- The inner sub-wedge `shrinkingWedgeInnerSet = ⋃ n ≥ 1, C_n` is closed in `ℝ × ℝ`. -/
theorem isClosed_shrinkingWedgeInnerSet : IsClosed shrinkingWedgeInnerSet := by
  have hEq : shrinkingWedgeInnerSet =
      ⋃ n ∈ ({n : ℕ | 1 ≤ n} : Set ℕ), shrinkingWedgeCircle n := by
    ext p
    simp only [mem_shrinkingWedgeInnerSet_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.succ_pos n, hn⟩,
      fun ⟨n, hn, hp⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩⟩
  rw [hEq]
  exact isClosed_iUnion_shrinkingWedgeCircle_of_subset _

/-- The shrinking wedge of circles as a topological subspace of $\mathbb{R}^2$. -/
abbrev ShrinkingWedge : Type :=
  shrinkingWedgeSet

/-- `ShrinkingWedge` is nontrivial, witnessed by `(0, 0) ≠ (2, 0)` on the outer circle $C_0$. -/
scoped instance instNontrivialShrinkingWedge : Nontrivial ShrinkingWedge := by
  refine ⟨⟨(0, 0), mem_shrinkingWedgeSet_iff.mpr ⟨0, zero_mem_shrinkingWedgeCircle 0⟩⟩,
    ⟨(2, 0), mem_shrinkingWedgeSet_iff.mpr ⟨0, by rw [mem_shrinkingWedgeCircle_iff]; norm_num⟩⟩,
    fun h ↦ ?_⟩
  have h1 : (0 : ℝ) = 2 := congrArg (fun x : ShrinkingWedge ↦ x.1.1) h
  norm_num at h1

/-- The unwrapped shrinking-wedge cover $E \subseteq \mathbb{R} \times \mathbb{R}^2$: the real
line $\mathbb{R} \times \{(0, 0)\}$ with a copy of the inner circles $\bigcup_{n \ge 1} C_n$
attached at every integer $(k, (0, 0))$. -/
def shrinkingWedgeCoverSet : Set (ℝ × (ℝ × ℝ)) :=
  {q | q.2 = (0, 0) ∨ (∃ k : ℤ, q.1 = k) ∧ q.2 ∈ shrinkingWedgeInnerSet}

/-- Defining formula for `CoveringMap.shrinkingWedgeCoverSet`. -/
theorem shrinkingWedgeCoverSet_def :
    shrinkingWedgeCoverSet =
      {q : ℝ × (ℝ × ℝ) | q.2 = (0, 0) ∨ (∃ k : ℤ, q.1 = k) ∧ q.2 ∈ shrinkingWedgeInnerSet} :=
  rfl

/-- Membership characterization for `CoveringMap.shrinkingWedgeCoverSet`. -/
@[grind =]
theorem mem_shrinkingWedgeCoverSet_iff {q : ℝ × (ℝ × ℝ)} :
    q ∈ shrinkingWedgeCoverSet ↔
      q.2 = (0, 0) ∨ (∃ k : ℤ, q.1 = k) ∧ q.2 ∈ shrinkingWedgeInnerSet :=
  Iff.rfl

/-- The covering space $E$ of the shrinking wedge of circles. -/
abbrev ShrinkingWedgeCover : Type :=
  shrinkingWedgeCoverSet

/-- `ShrinkingWedgeCover` is nontrivial, witnessed by `(0, (0, 0)) ≠ (1, (0, 0))` in the fiber
over `(0, 0)`. -/
scoped instance instNontrivialShrinkingWedgeCover : Nontrivial ShrinkingWedgeCover := by
  refine ⟨⟨(0, (0, 0)), Or.inl rfl⟩, ⟨(1, (0, 0)), Or.inl rfl⟩, fun h ↦ ?_⟩
  have h1 : (0 : ℝ) = 1 := congrArg (fun q : ShrinkingWedgeCover ↦ q.1.1) h
  norm_num at h1

/-- The projection $p \colon E \to B$ wrapping $\mathbb{R} \times \{(0, 0)\}$ around the outer
circle $C_0$ via $t \mapsto (1 - \cos(2\pi t), \sin(2\pi t))$ and mapping each attached inner
wedge $\{k\} \times \bigcup_{n \ge 1} C_n$ identically onto $\bigcup_{n \ge 1} C_n$. -/
noncomputable def shrinkingWedgeProj (q : ShrinkingWedgeCover) : ShrinkingWedge :=
  if h : q.1.2 = (0, 0) then
    ⟨(1 - Real.cos (2 * Real.pi * q.1.1), Real.sin (2 * Real.pi * q.1.1)),
      mem_shrinkingWedgeSet_iff.mpr ⟨0, by
        rw [mem_shrinkingWedgeCircle_iff]
        norm_num⟩⟩
  else
    ⟨q.1.2, by
      rcases q.2 with h0 | ⟨_, hinner⟩
      · exact absurd h0 h
      · rcases mem_shrinkingWedgeInnerSet_iff.mp hinner with ⟨n, hn⟩
        exact mem_shrinkingWedgeSet_iff.mpr ⟨n + 1, hn⟩⟩

/-- Evaluation of `shrinkingWedgeProj` on points of the unwrapped line `ℝ × {(0, 0)}`. -/
theorem shrinkingWedgeProj_of_snd_eq_zero (q : ShrinkingWedgeCover) (hq : q.1.2 = (0, 0)) :
    (shrinkingWedgeProj q).1 =
      (1 - Real.cos (2 * Real.pi * q.1.1), Real.sin (2 * Real.pi * q.1.1)) := by
  simp [shrinkingWedgeProj, hq]

/-- Evaluation of `shrinkingWedgeProj` on points off the unwrapped line (`q.1.2 ≠ (0, 0)`). -/
theorem shrinkingWedgeProj_of_snd_ne_zero (q : ShrinkingWedgeCover) (hq : q.1.2 ≠ (0, 0)) :
    (shrinkingWedgeProj q).1 = q.1.2 := by
  simp [shrinkingWedgeProj, hq]

/-- At integer heights `q.1.1 = k`, `shrinkingWedgeProj` acts as the second-coordinate projection
`q ↦ q.1.2`. -/
theorem shrinkingWedgeProj_of_int (q : ShrinkingWedgeCover) {k : ℤ} (hk : q.1.1 = k) :
    (shrinkingWedgeProj q).1 = q.1.2 := by
  by_cases h0 : q.1.2 = (0, 0)
  · rw [shrinkingWedgeProj_of_snd_eq_zero q h0, hk, h0]
    have hmul : 2 * Real.pi * (k : ℝ) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
    rw [hmul, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_zero,
      Real.sin_zero, sub_self]
  · exact shrinkingWedgeProj_of_snd_ne_zero q h0

/-- The projection `shrinkingWedgeProj : ShrinkingWedgeCover → ShrinkingWedge` is continuous. -/
theorem continuous_shrinkingWedgeProj : Continuous shrinkingWedgeProj := by
  refine continuous_induced_rng.mpr ?_
  let A : Set ShrinkingWedgeCover := {q | q.1.2 = (0, 0)}
  let B : Set ShrinkingWedgeCover := {q | (∃ k : ℤ, q.1.1 = k) ∧ q.1.2 ∈ shrinkingWedgeInnerSet}
  have hA : IsClosed A := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hIntClosed : IsClosed (Set.range ((↑) : ℤ → ℝ)) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    set k : ℤ := round x
    have hne : x ≠ k := fun h ↦ hx ⟨k, h.symm⟩
    set δ : ℝ := min |x - k| (1 / 2)
    have hδ : 0 < δ := lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rintro ⟨m, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hmk : |(m : ℝ) - k| < 1 := by
      have h1 : |x - k| ≤ 1 / 2 := abs_sub_round x
      have h2 : |(m : ℝ) - x| < 1 / 2 := hy.trans_le (min_le_right _ _)
      have htri : |(m : ℝ) - k| ≤ |(m : ℝ) - x| + |x - k| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le ((m : ℝ) - x) (x - k)
      linarith
    have hmkZ : |m - k| < 1 := by exact_mod_cast hmk
    have hm_eq : m = k := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hmkZ)
    subst hm_eq
    have : |(k : ℝ) - x| < |x - k| := hy.trans_le (min_le_left _ _)
    rw [abs_sub_comm] at this
    exact lt_irrefl _ this
  have hB : IsClosed B := by
    have hEq : B = (fun q : ShrinkingWedgeCover ↦ q.1.1) ⁻¹' Set.range ((↑) : ℤ → ℝ) ∩
        (fun q : ShrinkingWedgeCover ↦ q.1.2) ⁻¹' shrinkingWedgeInnerSet := by
      ext q
      simp [B, eq_comm]
    rw [hEq]
    exact (hIntClosed.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isClosed_shrinkingWedgeInnerSet.preimage (continuous_snd.comp continuous_subtype_val))
  have hCov : A ∪ B = univ := by
    ext q
    simp only [mem_union, mem_univ, iff_true]
    exact q.2
  have hContA : ContinuousOn (Subtype.val ∘ shrinkingWedgeProj) A := by
    refine ContinuousOn.congr (f := fun q : ShrinkingWedgeCover ↦
      (1 - Real.cos (2 * Real.pi * q.1.1), Real.sin (2 * Real.pi * q.1.1))) ?_ ?_
    · fun_prop
    · intro q hq
      exact shrinkingWedgeProj_of_snd_eq_zero q hq
  have hContB : ContinuousOn (Subtype.val ∘ shrinkingWedgeProj) B := by
    refine ContinuousOn.congr (f := fun q : ShrinkingWedgeCover ↦ q.1.2) ?_ ?_
    · fun_prop
    · rintro q ⟨⟨k, hk⟩, _⟩
      exact shrinkingWedgeProj_of_int q hk
  rw [← continuousOn_univ, ← hCov]
  exact hContA.union_of_isClosed hContB hA hB

private theorem continuous_int_index {X : Type*} [TopologicalSpace X] (t : X → ℝ)
    (ht : Continuous t) (idx : X → ℤ) (δ : ℝ) (hδ_half : δ ≤ 1 / 2)
    (hbound : ∀ x, |t x - idx x| < δ) : Continuous idx := by
  rw [continuous_discrete_rng]
  intro k
  have hEq : idx ⁻¹' {k} = t ⁻¹' Metric.ball (k : ℝ) δ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Metric.mem_ball, Real.dist_eq]
    constructor
    · rintro rfl; exact hbound x
    · intro hx
      have h1 := hbound x
      have htri : |(idx x : ℝ) - k| < 2 * δ := by
        have hle : |(idx x : ℝ) - k| ≤ |t x - idx x| + |t x - k| := by
          have : (idx x : ℝ) - k = -(t x - idx x) + (t x - k) := by ring
          rw [this]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
        linarith
      have hlt1 : |(idx x - k : ℤ)| < 1 := by
        have : (|(idx x - k : ℤ)| : ℝ) < 1 := by
          push_cast; linarith
        exact_mod_cast this
      exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt1)
  rw [hEq]
  exact Metric.isOpen_ball.preimage ht

private theorem abs_sub_round_lt_of_cos_gt_half {t : ℝ} (h : 1 / 2 < Real.cos (2 * Real.pi * t)) :
    |t - round t| < 1 / 6 := by
  set k : ℤ := round t
  have hle : |t - k| ≤ 1 / 2 := abs_sub_round t
  have hcos : Real.cos (2 * Real.pi * |t - k|) = Real.cos (2 * Real.pi * t) := by
    rcases le_or_gt 0 (t - k) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have : 2 * Real.pi * (t - k) = 2 * Real.pi * t - (k : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_sub_int_mul_two_pi]
    · rw [abs_of_neg hneg]
      have : 2 * Real.pi * -(t - k) = -(2 * Real.pi * t - (k : ℝ) * (2 * Real.pi)) := by ring
      rw [this, Real.cos_neg, Real.cos_sub_int_mul_two_pi]
  by_contra hge
  push Not at hge
  have h1 : Real.pi / 3 ≤ 2 * Real.pi * |t - k| := by nlinarith [Real.pi_pos]
  have h2 : 2 * Real.pi * |t - k| ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hmono : Real.cos (2 * Real.pi * |t - k|) ≤ Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], h2⟩ h1
  rw [Real.cos_pi_div_three, hcos] at hmono
  linarith

private noncomputable def shrinkingWedgeZeroSection (k : ℤ)
    (u : ({x : ShrinkingWedge | x.1.1 < 1 / 2} : Set ShrinkingWedge)) : ShrinkingWedgeCover := by
  classical
  exact if h : u.1.1 ∈ shrinkingWedgeCircle 0 then
    ⟨((k : ℝ) + Real.arcsin u.1.1.2 / (2 * Real.pi), (0, 0)), Or.inl rfl⟩
  else
    ⟨((k : ℝ), u.1.1), Or.inr ⟨⟨k, rfl⟩, by
      rcases mem_shrinkingWedgeSet_iff.mp u.1.2 with ⟨n, hn⟩
      cases n with
      | zero => exact absurd hn h
      | succ m => exact mem_shrinkingWedgeInnerSet_iff.mpr ⟨m, hn⟩⟩⟩

private theorem continuous_shrinkingWedgeZeroSection (k : ℤ) :
    Continuous (shrinkingWedgeZeroSection k) := by
  classical
  let U : Set ShrinkingWedge := {x | x.1.1 < 1 / 2}
  refine continuous_induced_rng.mpr ?_
  let A : Set U := {u | u.1.1 ∈ shrinkingWedgeCircle 0}
  let B : Set U := {u | u.1.1 ∈ shrinkingWedgeInnerSet}
  have hA : IsClosed A :=
    (isClosed_shrinkingWedgeCircle 0).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hB : IsClosed B :=
    isClosed_shrinkingWedgeInnerSet.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hCov : A ∪ B = univ := by
    ext u
    simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]
    rcases mem_shrinkingWedgeSet_iff.mp u.1.2 with ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ m => exact Or.inr (mem_shrinkingWedgeInnerSet_iff.mpr ⟨m, hn⟩)
  have hCA : ContinuousOn (Subtype.val ∘ shrinkingWedgeZeroSection k) A := by
    refine ContinuousOn.congr (f := fun u : U ↦
      ((k : ℝ) + Real.arcsin u.1.1.2 / (2 * Real.pi), (0, 0))) ?_ ?_
    · fun_prop
    · intro u hu
      change (shrinkingWedgeZeroSection k u).1 = _
      dsimp only [shrinkingWedgeZeroSection]
      split_ifs
      · rfl
      · contradiction
  have hCB : ContinuousOn (Subtype.val ∘ shrinkingWedgeZeroSection k) B := by
    refine ContinuousOn.congr (f := fun u : U ↦ ((k : ℝ), u.1.1)) ?_ ?_
    · fun_prop
    · intro u hu
      simp only [Function.comp_apply, shrinkingWedgeZeroSection]
      split_ifs with h0
      · rcases mem_shrinkingWedgeInnerSet_iff.mp hu with ⟨m, hm⟩
        have hu0 : u.1.1 = (0, 0) := by
          by_contra hne
          exact Nat.zero_ne_add_one m (shrinkingWedgeCircle_unique_index h0 hm hne)
        simp [hu0]
      · rfl
  rw [← continuousOn_univ, ← hCov]
  exact hCA.union_of_isClosed hCB hA hB

private theorem isEvenlyCovered_shrinkingWedgeProj_zero {b : ShrinkingWedge} (hb0 : b.1 = (0, 0)) :
    IsEvenlyCovered shrinkingWedgeProj b (shrinkingWedgeProj ⁻¹' {b}) := by
  classical
  let U : Set ShrinkingWedge := {x | x.1.1 < 1 / 2}
  have hU : IsOpen U := isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  have hbU : b ∈ U := by change b.1.1 < 1 / 2; rw [hb0]; norm_num
  have hbound : ∀ e : shrinkingWedgeProj ⁻¹' U, |e.1.1.1 - round e.1.1.1| < 1 / 6 := by
    intro e
    by_cases h0 : e.1.1.2 = (0, 0)
    · have he : 1 - Real.cos (2 * Real.pi * e.1.1.1) < 1 / 2 := by
        have := e.2
        change (shrinkingWedgeProj e.1).1.1 < 1 / 2 at this
        rwa [shrinkingWedgeProj_of_snd_eq_zero e.1 h0] at this
      exact abs_sub_round_lt_of_cos_gt_half (by linarith)
    · rcases e.1.2 with hbad | ⟨⟨k, hk⟩, _⟩
      · exact absurd hbad h0
      · rw [hk, round_intCast, sub_self, abs_zero]; norm_num
  let idx : shrinkingWedgeProj ⁻¹' U → ℤ := fun e ↦ round e.1.1.1
  have hidx : Continuous idx :=
    continuous_int_index (fun e ↦ e.1.1.1)
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
      idx (1 / 6) (by norm_num) hbound
  have hproj : ∀ k u, shrinkingWedgeProj (shrinkingWedgeZeroSection k u) = u.1 := by
    intro k u
    apply Subtype.ext
    dsimp only [shrinkingWedgeZeroSection]
    split_ifs with h0
    · rw [shrinkingWedgeProj_of_snd_eq_zero _ rfl]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have harg : 2 * Real.pi * ((k : ℝ) + Real.arcsin u.1.1.2 / (2 * Real.pi)) =
          Real.arcsin u.1.1.2 + (k : ℝ) * (2 * Real.pi) := by
        field_simp [hpi]; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      have h2le : |u.1.1.2| ≤ 1 := by simpa using shrinkingWedgeCircle_abs_snd_le h0
      have hsin : Real.sin (Real.arcsin u.1.1.2) = u.1.1.2 :=
        Real.sin_arcsin (abs_le.mp h2le).1 (abs_le.mp h2le).2
      have h1 : 0 < 1 - u.1.1.1 := by have := u.2; change u.1.1.1 < 1 / 2 at this; linarith
      have hsq : 1 - u.1.1.2 ^ 2 = (1 - u.1.1.1) ^ 2 := by
        rw [mem_shrinkingWedgeCircle_iff] at h0; norm_num at h0; linarith
      have hcos : Real.cos (Real.arcsin u.1.1.2) = 1 - u.1.1.1 := by
        rw [Real.cos_arcsin, hsq, Real.sqrt_sq h1.le]
      rw [hcos, hsin]
      exact Prod.ext (by ring) rfl
    · exact shrinkingWedgeProj_of_int _ rfl
  have hidx_sec : ∀ k u,
      idx ⟨shrinkingWedgeZeroSection k u, Set.mem_preimage.mpr (hproj k u ▸ u.2)⟩ = k := by
    intro k u
    dsimp only [idx, shrinkingWedgeZeroSection]
    split_ifs with h0
    · have harc : |Real.arcsin u.1.1.2 / (2 * Real.pi)| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h1 : |Real.arcsin u.1.1.2| ≤ Real.pi / 2 :=
          abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [div_lt_iff₀ (by positivity)]
        linarith
      rw [round_eq_iff]
      have hsub : |((k : ℝ) + Real.arcsin u.1.1.2 / (2 * Real.pi)) - k| < 1 / 2 := by
        simpa using harc
      have ⟨ha, hb⟩ := abs_lt.mp hsub
      exact ⟨by linarith, by linarith⟩
    · simp
  have hsec_idx : ∀ e : shrinkingWedgeProj ⁻¹' U,
      shrinkingWedgeZeroSection (idx e) ⟨shrinkingWedgeProj e.1, e.2⟩ = e.1 := by
    intro e
    apply Subtype.ext
    dsimp only [shrinkingWedgeZeroSection, idx]
    by_cases h0 : e.1.1.2 = (0, 0)
    · have hmem0 : (shrinkingWedgeProj e.1).1 ∈ shrinkingWedgeCircle 0 := by
        rw [shrinkingWedgeProj_of_snd_eq_zero e.1 h0, mem_shrinkingWedgeCircle_iff]
        norm_num
      rw [dite_eq_left hmem0]
      change ((round e.1.1.1 : ℝ) + Real.arcsin (shrinkingWedgeProj e.1).1.2 / (2 * Real.pi),
        (0, 0)) = e.1.1
      rw [shrinkingWedgeProj_of_snd_eq_zero e.1 h0]
      refine Prod.ext ?_ h0.symm
      set k : ℤ := round e.1.1.1
      have hlt : |e.1.1.1 - k| < 1 / 6 := hbound e
      have hsin : Real.sin (2 * Real.pi * e.1.1.1) = Real.sin (2 * Real.pi * (e.1.1.1 - k)) := by
        have : 2 * Real.pi * (e.1.1.1 - k) =
            2 * Real.pi * e.1.1.1 - (k : ℝ) * (2 * Real.pi) := by ring
        rw [this, Real.sin_sub_int_mul_two_pi]
      have hrange : 2 * Real.pi * (e.1.1.1 - k) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have ⟨ha, hb⟩ := abs_lt.mp hlt
        exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      rw [hsin, Real.arcsin_sin hrange.1 hrange.2]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]; ring
    · rcases e.1.2 with hbad | ⟨⟨k, hk⟩, hinner⟩
      · exact absurd hbad h0
      · have hnot0 : (shrinkingWedgeProj e.1).1 ∉ shrinkingWedgeCircle 0 := by
          rw [shrinkingWedgeProj_of_snd_ne_zero e.1 h0]
          intro hmem0
          rcases mem_shrinkingWedgeInnerSet_iff.mp hinner with ⟨m, hm⟩
          exact Nat.zero_ne_add_one m (shrinkingWedgeCircle_unique_index hmem0 hm h0)
        rw [dite_eq_right hnot0]
        change ((round e.1.1.1 : ℝ), (shrinkingWedgeProj e.1).1) = e.1.1
        rw [shrinkingWedgeProj_of_snd_ne_zero e.1 h0, hk, round_intCast]
        exact Prod.ext hk.symm rfl
  exact isEvenlyCovered_of_sections continuous_shrinkingWedgeProj hbU hU idx hidx
    shrinkingWedgeZeroSection continuous_shrinkingWedgeZeroSection hproj hidx_sec hsec_idx

private theorem isEvenlyCovered_shrinkingWedgeProj_outer {b : ShrinkingWedge}
    (hb0 : b.1 ≠ (0, 0)) (hbC0 : b.1 ∈ shrinkingWedgeCircle 0) :
    IsEvenlyCovered shrinkingWedgeProj b (shrinkingWedgeProj ⁻¹' {b}) := by
  let V : Set ShrinkingWedge := {x | x.1 ∉ shrinkingWedgeInnerSet}
  have hV : IsOpen V :=
    isClosed_shrinkingWedgeInnerSet.isOpen_compl.preimage continuous_subtype_val
  have hbV : b ∈ V := by
    intro hmem
    rcases mem_shrinkingWedgeInnerSet_iff.mp hmem with ⟨m, hm⟩
    exact Nat.zero_ne_add_one m (shrinkingWedgeCircle_unique_index hbC0 hm hb0)
  have hSubC0 : ∀ x : V, x.1.1 ∈ shrinkingWedgeCircle 0 := by
    intro x
    rcases mem_shrinkingWedgeSet_iff.mp x.1.2 with ⟨n, hn⟩
    cases n with
    | zero => exact hn
    | succ m => exact absurd (mem_shrinkingWedgeInnerSet_iff.mpr ⟨m, hn⟩) x.2
  have hPreSnd : ∀ e : shrinkingWedgeProj ⁻¹' V, e.1.1.2 = (0, 0) := by
    intro e
    by_contra hne
    rcases e.1.2 with h0 | ⟨_, hinner⟩
    · exact hne h0
    · have heV : (shrinkingWedgeProj e.1).1 ∉ shrinkingWedgeInnerSet := e.2
      rw [shrinkingWedgeProj_of_snd_ne_zero e.1 hne] at heV
      exact heV hinner
  let toCircle : V → Circle := fun x ↦
    ⟨Complex.ofReal (1 - x.1.1.1) + Complex.ofReal x.1.1.2 * Complex.I, by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm]
      rw [Complex.norm_def, Complex.normSq_apply]
      have hC0 := hSubC0 x
      rw [mem_shrinkingWedgeCircle_iff] at hC0
      norm_num at hC0
      have hsq : (1 - x.1.1.1) * (1 - x.1.1.1) + x.1.1.2 * x.1.1.2 = 1 := by nlinarith
      simp [hsq]⟩
  have htoCircle : Continuous toCircle := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hPull : IsCoveringMap (Function.Pullback.fst : toCircle.Pullback Circle.exp → V) :=
    Circle.isCoveringMap_exp.pullback_fst htoCircle
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  let eHomeo : shrinkingWedgeProj ⁻¹' V ≃ₜ toCircle.Pullback Circle.exp :=
    { toFun q := ⟨(⟨shrinkingWedgeProj q.1, q.2⟩, 2 * Real.pi * q.1.1.1), by
        apply Subtype.ext
        simp only [toCircle, shrinkingWedgeProj_of_snd_eq_zero q.1 (hPreSnd q),
          sub_sub_cancel, Circle.coe_exp, Complex.exp_mul_I]
        push_cast
        simp⟩
      invFun w := ⟨⟨(w.1.2 / (2 * Real.pi), (0, 0)), Or.inl rfl⟩, by
        have hw : shrinkingWedgeProj ⟨(w.1.2 / (2 * Real.pi), (0, 0)), Or.inl rfl⟩ =
            w.1.1.1 := by
          apply Subtype.ext
          rw [shrinkingWedgeProj_of_snd_eq_zero _ rfl, mul_div_cancel₀ _ hpi]
          have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) w.2
          have him := congrArg (fun z : Circle ↦ (z : ℂ).im) w.2
          simp only [toCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
            add_zero, Complex.add_im, Complex.mul_im, zero_add] at hre him
          exact Prod.ext (by linarith) him.symm
        exact Set.mem_preimage.mpr (hw ▸ w.1.1.2)⟩
      left_inv q := by
        apply Subtype.ext; apply Subtype.ext
        refine Prod.ext ?_ (hPreSnd q).symm
        exact mul_div_cancel_left₀ _ hpi
      right_inv w := by
        apply Subtype.ext
        refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (mul_div_cancel₀ _ hpi)
        rw [shrinkingWedgeProj_of_snd_eq_zero _ rfl, mul_div_cancel₀ _ hpi]
        have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) w.2
        have him := congrArg (fun z : Circle ↦ (z : ℂ).im) w.2
        simp only [toCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
          add_zero, Complex.add_im, Complex.mul_im, zero_add] at hre him
        exact Prod.ext (by linarith) him.symm
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine ((continuous_shrinkingWedgeProj.comp continuous_subtype_val).subtype_mk _).prodMk ?_
        exact continuous_const.mul
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact ((Function.Pullback.continuous_snd.div_const _)).prodMk continuous_const }
  have hRestr : IsCoveringMap (V.restrictPreimage shrinkingWedgeProj) :=
    hPull.comp_homeomorph eHomeo
  exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hV
    (hV.preimage continuous_shrinkingWedgeProj) hRestr b hbV

private theorem isEvenlyCovered_shrinkingWedgeProj_inner {b : ShrinkingWedge}
    (hbC0 : b.1 ∉ shrinkingWedgeCircle 0) :
    IsEvenlyCovered shrinkingWedgeProj b (shrinkingWedgeProj ⁻¹' {b}) := by
  let U : Set ShrinkingWedge := {x | x.1 ∉ shrinkingWedgeCircle 0}
  have hU : IsOpen U :=
    (isClosed_shrinkingWedgeCircle 0).isOpen_compl.preimage continuous_subtype_val
  have hbU : b ∈ U := hbC0
  have hPreInt : ∀ e : shrinkingWedgeProj ⁻¹' U, ∃ k : ℤ, e.1.1.1 = k := by
    intro e
    by_cases h0 : e.1.1.2 = (0, 0)
    · exfalso
      apply e.2
      rw [shrinkingWedgeProj_of_snd_eq_zero e.1 h0, mem_shrinkingWedgeCircle_iff]
      norm_num
    · rcases e.1.2 with hbad | ⟨hk, _⟩
      · exact absurd hbad h0
      · exact hk
  let idx : shrinkingWedgeProj ⁻¹' U → ℤ := fun e ↦ round e.1.1.1
  have hidx : Continuous idx :=
    continuous_int_index (fun e ↦ e.1.1.1)
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
      idx (1 / 2) le_rfl fun e ↦ by
        rcases hPreInt e with ⟨k, hk⟩
        dsimp only [idx]
        rw [hk, round_intCast, sub_self, abs_zero]; norm_num
  let sec : ℤ → U → ShrinkingWedgeCover := fun k u ↦
    ⟨((k : ℝ), u.1.1), Or.inr ⟨⟨k, rfl⟩, by
      rcases mem_shrinkingWedgeSet_iff.mp u.1.2 with ⟨n, hn⟩
      cases n with
      | zero => exact absurd hn u.2
      | succ m => exact mem_shrinkingWedgeInnerSet_iff.mpr ⟨m, hn⟩⟩⟩
  have hsec : ∀ k, Continuous (sec k) := fun k ↦ by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val)
  have hproj : ∀ k u, shrinkingWedgeProj (sec k u) = u.1 := fun k u ↦
    Subtype.ext (shrinkingWedgeProj_of_int _ rfl)
  have hidx_sec : ∀ k u, idx ⟨sec k u, Set.mem_preimage.mpr (hproj k u ▸ u.2)⟩ = k :=
    fun k u ↦ by simp [idx, sec]
  have hsec_idx : ∀ e : shrinkingWedgeProj ⁻¹' U,
      sec (idx e) ⟨shrinkingWedgeProj e.1, e.2⟩ = e.1 := by
    intro e
    rcases hPreInt e with ⟨k, hk⟩
    apply Subtype.ext
    dsimp only [sec, idx]
    rw [shrinkingWedgeProj_of_int e.1 hk, hk, round_intCast]
    exact Prod.ext hk.symm rfl
  exact isEvenlyCovered_of_sections continuous_shrinkingWedgeProj hbU hU idx hidx sec hsec
    hproj hidx_sec hsec_idx

/-- The projection `shrinkingWedgeProj : ShrinkingWedgeCover → ShrinkingWedge` is a covering
map. -/
theorem isCoveringMap_shrinkingWedgeProj : IsCoveringMap shrinkingWedgeProj := by
  intro b
  by_cases hb0 : b.1 = (0, 0)
  · exact isEvenlyCovered_shrinkingWedgeProj_zero hb0
  · by_cases hbC0 : b.1 ∈ shrinkingWedgeCircle 0
    · exact isEvenlyCovered_shrinkingWedgeProj_outer hb0 hbC0
    · exact isEvenlyCovered_shrinkingWedgeProj_inner hbC0

/-- Every fiber of `shrinkingWedgeProj` is in bijection with $\mathbb{Z}$. -/
theorem shrinkingWedgeProj_fiber_equiv_int (b : ShrinkingWedge) :
    Nonempty ((shrinkingWedgeProj ⁻¹' {b}) ≃ ℤ) := by
  by_cases hbC0 : b.1 ∈ shrinkingWedgeCircle 0
  · have hPreSnd : ∀ q ∈ shrinkingWedgeProj ⁻¹' {b}, q.1.2 = (0, 0) := by
      intro q hq
      by_contra hne
      rcases q.2 with h0 | ⟨_, hinner⟩
      · exact hne h0
      · have hqb : q.1.2 = b.1 := by
          have := congrArg Subtype.val hq
          rwa [shrinkingWedgeProj_of_snd_ne_zero q hne] at this
        rcases mem_shrinkingWedgeInnerSet_iff.mp hinner with ⟨m, hm⟩
        exact Nat.zero_ne_add_one m (shrinkingWedgeCircle_unique_index (hqb ▸ hbC0) hm hne)
    let z : ℂ := Complex.ofReal (1 - b.1.1) + Complex.ofReal b.1.2 * Complex.I
    have hznorm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hC0 := hbC0
      rw [mem_shrinkingWedgeCircle_iff] at hC0
      norm_num at hC0
      have hsq : (1 - b.1.1) * (1 - b.1.1) + b.1.2 * b.1.2 = 1 := by nlinarith
      simp [z, hsq]
    have hzexp : Complex.exp (z.arg * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      simpa [hznorm] using h
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    set t₀ : ℝ := z.arg / (2 * Real.pi)
    have ht0 : 2 * Real.pi * t₀ = z.arg := mul_div_cancel₀ _ hpi
    have hchar : ∀ t : ℝ,
        shrinkingWedgeProj ⟨(t, (0, 0)), Or.inl rfl⟩ = b ↔ ∃ k : ℤ, t = t₀ + k := by
      intro t
      have hexp_iff : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = z ↔
          ∃ k : ℤ, t = t₀ + k := by
        rw [← hzexp, ← ht0, Complex.exp_eq_exp_iff_exists_int]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have him := congrArg Complex.im hk
          simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
            Complex.intCast_re, Complex.intCast_im, zero_mul, Complex.re_ofNat,
            Complex.im_ofNat, sub_zero] at him
          have hmul : 2 * Real.pi * t = 2 * Real.pi * (t₀ + k) := by linarith
          exact mul_left_cancel₀ hpi hmul
        · rintro ⟨k, rfl⟩
          refine ⟨k, ?_⟩
          push_cast
          ring
      rw [← hexp_iff]
      constructor
      · intro h
        have h1 := congrArg (fun x : ShrinkingWedge ↦ x.1.1) h
        have h2 := congrArg (fun x : ShrinkingWedge ↦ x.1.2) h
        rw [shrinkingWedgeProj_of_snd_eq_zero _ rfl] at h1 h2
        apply Complex.ext
        · simp only [Complex.exp_ofReal_mul_I_re, z, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero]
          linarith
        · simp only [Complex.exp_ofReal_mul_I_im, z, Complex.add_im, Complex.ofReal_im,
            Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
            add_zero, zero_add]
          exact h2
      · intro h
        apply Subtype.ext
        rw [shrinkingWedgeProj_of_snd_eq_zero _ rfl]
        have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, z, Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          zero_add] at hre him
        exact Prod.ext (by linarith) him
    exact ⟨{
      toFun q := round (q.1.1.1 - t₀)
      invFun k := ⟨⟨(t₀ + k, (0, 0)), Or.inl rfl⟩, (hchar (t₀ + k)).mpr ⟨k, rfl⟩⟩
      left_inv q := by
        apply Subtype.ext; apply Subtype.ext
        have hsnd := hPreSnd q.1 q.2
        have hq' : shrinkingWedgeProj ⟨(q.1.1.1, (0, 0)), Or.inl rfl⟩ = b := by
          have heq : (⟨(q.1.1.1, (0, 0)), Or.inl rfl⟩ : ShrinkingWedgeCover) = q.1 :=
            Subtype.ext (Prod.ext rfl hsnd.symm)
          rw [heq]; exact q.2
        rcases (hchar q.1.1.1).mp hq' with ⟨k, hk⟩
        refine Prod.ext ?_ hsnd.symm
        dsimp only
        rw [hk, add_sub_cancel_left, round_intCast]
      right_inv k := by simp }⟩
  · have hbInner : b.1 ∈ shrinkingWedgeInnerSet := by
      rcases mem_shrinkingWedgeSet_iff.mp b.2 with ⟨n, hn⟩
      cases n with
      | zero => exact absurd hn hbC0
      | succ m => exact mem_shrinkingWedgeInnerSet_iff.mpr ⟨m, hn⟩
    have hPre : ∀ q ∈ shrinkingWedgeProj ⁻¹' {b}, (∃ k : ℤ, q.1.1 = k) ∧ q.1.2 = b.1 := by
      intro q hq
      have hne : q.1.2 ≠ (0, 0) := by
        intro h0
        apply hbC0
        have := congrArg Subtype.val hq
        rw [shrinkingWedgeProj_of_snd_eq_zero q h0] at this
        rw [← this, mem_shrinkingWedgeCircle_iff]
        norm_num
      rcases q.2 with hbad | ⟨hk, _⟩
      · exact absurd hbad hne
      · refine ⟨hk, ?_⟩
        have := congrArg Subtype.val hq
        rwa [shrinkingWedgeProj_of_snd_ne_zero q hne] at this
    exact ⟨{
      toFun q := round q.1.1.1
      invFun k := ⟨⟨(k, b.1), Or.inr ⟨⟨k, rfl⟩, hbInner⟩⟩,
        Subtype.ext (shrinkingWedgeProj_of_int _ rfl)⟩
      left_inv q := by
        apply Subtype.ext; apply Subtype.ext
        rcases hPre q.1 q.2 with ⟨⟨k, hk⟩, hsnd⟩
        refine Prod.ext ?_ hsnd.symm
        dsimp only
        rw [hk, round_intCast]
      right_inv k := by simp }⟩

/-- Every fiber of `shrinkingWedgeProj` is infinite. -/
theorem infinite_preimage_shrinkingWedgeProj (b : ShrinkingWedge) :
    (shrinkingWedgeProj ⁻¹' {b}).Infinite := by
  rcases shrinkingWedgeProj_fiber_equiv_int b with ⟨e⟩
  exact Set.infinite_coe_iff.mp (e.infinite_iff.mpr inferInstance)

end CoveringMap
