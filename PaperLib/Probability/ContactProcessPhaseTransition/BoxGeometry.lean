module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.ContactProcessPhaseTransition.GraphicalMixing
public import PaperLib.Probability.ContactProcessPhaseTransition.GraphicalEscape

import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-Box Boundary Geometry, Outward Coloring, and Stream Splitting

This module provides the boundary-face geometry, outward ball coloring, and product-measure
stream-splitting infrastructure used by `BoxOccupation` and `BoxSurgery`:

* `boxBoundary`, `boundaryAxis`, `boundarySign`, `outwardNeighbor`, `outwardCenter`,
  `outwardColor`, `ballStreams`, `outwardStreams`, and disjointness of same-color outward balls
  and stream index sets.
* `splitSample`, `joinSample`, `measurePreserving_splitSample`, `measurePreserving_joinSample`,
  `measure_joinSample_section_eq`, `measureReal_in_out_le`, and `measureReal_pastIn_out_future_ge`.
-/

open Combinatorics.Grid Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-! ### Box Geometry, Boundary Faces, and Outward Coloring -/

section BoxGeometry

/-- The `ℓ_∞`-boundary of the box `intLInfBall 0 L`: vertices at `ℓ_∞`-distance exactly `L`. -/
def boxBoundary (d L : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall (0 : Fin d → ℤ) L).filter fun u ↦ intLInfDist 0 u = L

/-- Membership characterization for `boxBoundary`. -/
@[simp] theorem mem_boxBoundary {d L : ℕ} {u : Fin d → ℤ} :
    u ∈ boxBoundary d L ↔ intLInfDist 0 u = L := by
  simp only [boxBoundary, Finset.mem_filter, mem_intLInfBall, and_iff_right_iff_imp]
  exact fun h ↦ h.le

/-- Any vertex at positive `ℓ_∞`-distance from `0` attains that distance at some coordinate. -/
theorem exists_coord_natAbs_eq_intLInfDist {d : ℕ} (u : Fin d → ℤ)
    (h : 1 ≤ intLInfDist 0 u) :
    ∃ i : Fin d, (u i).natAbs = intLInfDist 0 u := by
  by_contra hall
  push Not at hall
  have hlt : intLInfDist 0 u ≤ intLInfDist 0 u - 1 := by
    rw [intLInfDist_le_iff]
    intro i
    have hle : ((0 : Fin d → ℤ) i - u i).natAbs ≤ intLInfDist 0 u :=
      intLInfDist_le_iff.mp (le_refl (intLInfDist 0 u)) i
    simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hle ⊢
    have hne := hall i
    omega
  omega

/-- Canonical boundary face axis: the smallest coordinate `i : Fin d` attaining `(u i).natAbs = L`,
or `⟨0, hd⟩` when no coordinate achieves `L`. -/
def boundaryAxis {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (u : Fin d → ℤ) : Fin d :=
  let s := Finset.univ.filter fun i : Fin d ↦ (u i).natAbs = L
  if hs : s.Nonempty then s.min' hs else ⟨0, hd⟩

/-- For `u ∈ boxBoundary d L` with `1 ≤ L`, `boundaryAxis` attains `(u i).natAbs = L`. -/
theorem boundaryAxis_spec {d : ℕ} (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {u : Fin d → ℤ}
    (hu : u ∈ boxBoundary d L) :
    (u (boundaryAxis hd L u)).natAbs = L := by
  have hdist : intLInfDist 0 u = L := mem_boxBoundary.mp hu
  obtain ⟨i, hi⟩ := exists_coord_natAbs_eq_intLInfDist u (hdist ▸ hL)
  have hne : (Finset.univ.filter fun j : Fin d ↦ (u j).natAbs = L).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdist ▸ hi⟩⟩
  simp only [boundaryAxis, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Sign `±1` of `u` along its canonical boundary face axis (`1` if `+L`, `-1` if `-L`). -/
def boundarySign {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (u : Fin d → ℤ) : ℤ :=
  if u (boundaryAxis hd L u) = (L : ℤ) then 1 else -1

/-- `boundarySign` takes values in `{1, -1}`. -/
theorem boundarySign_eq_one_or_neg_one {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (u : Fin d → ℤ) :
    boundarySign hd L u = 1 ∨ boundarySign hd L u = -1 := by
  unfold boundarySign; split_ifs <;> simp

/-- Along `boundaryAxis`, `u` equals `boundarySign * L`. -/
theorem boundarySign_mul_eq {d : ℕ} (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {u : Fin d → ℤ}
    (hu : u ∈ boxBoundary d L) :
    u (boundaryAxis hd L u) = boundarySign hd L u * (L : ℤ) := by
  have habs := boundaryAxis_spec hd hL hu
  unfold boundarySign
  split_ifs with h
  · rw [h, one_mul]
  · omega

/-- Stepping `m` units outward from `u` along `boundaryAxis` in direction `boundarySign`. -/
def outwardStep {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (u : Fin d → ℤ) (m : ℕ) : Fin d → ℤ :=
  Function.update u (boundaryAxis hd L u)
    (u (boundaryAxis hd L u) + boundarySign hd L u * (m : ℤ))

/-- Immediate outward lattice neighbor of `u ∈ boxBoundary d L`. -/
def outwardNeighbor {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (u : Fin d → ℤ) : Fin d → ℤ :=
  outwardStep hd L u 1

/-- Center of the outward `ℓ_∞`-ball of radius `n` attached to `u ∈ boxBoundary d L`. -/
def outwardCenter {d : ℕ} (hd : 1 ≤ d) (n L : ℕ) (u : Fin d → ℤ) : Fin d → ℤ :=
  outwardStep hd L u (n + 1)

/-- `outwardNeighbor hd L u` is adjacent to `u` in `intLatticeGraph d`. -/
theorem outwardNeighbor_adj {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (u : Fin d → ℤ) :
    (intLatticeGraph d).Adj u (outwardNeighbor hd L u) := by
  let i := boundaryAxis hd L u
  rw [intLatticeGraph_adj, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, |u j - outwardNeighbor hd L u j| = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [outwardNeighbor, outwardStep, Function.update_of_ne (Finset.ne_of_mem_erase hj), i]
  rw [hrest, add_zero]
  simp only [outwardNeighbor, outwardStep, i, Function.update_self, Nat.cast_one, mul_one]
  rcases boundarySign_eq_one_or_neg_one hd L u with hs | hs <;> simp [hs]

/-- Exact face coordinates of `outwardStep hd L u m` for `u ∈ boxBoundary d L`. -/
theorem outwardStep_coords {d : ℕ} (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {u : Fin d → ℤ}
    (hu : u ∈ boxBoundary d L) (m : ℕ) :
    outwardStep hd L u m (boundaryAxis hd L u) = boundarySign hd L u * ((L + m : ℕ) : ℤ) ∧
    ∀ j, j ≠ boundaryAxis hd L u → outwardStep hd L u m j = u j := by
  refine ⟨?_, fun j hj ↦ by simp [outwardStep, Function.update_of_ne hj]⟩
  simp only [outwardStep, Function.update_self, boundarySign_mul_eq hd hL hu, Nat.cast_add]
  ring

/-- `outwardNeighbor hd L u` lies outside `intLInfBall 0 L`. -/
theorem outwardNeighbor_notMem_ball {d : ℕ} (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {u : Fin d → ℤ}
    (hu : u ∈ boxBoundary d L) :
    outwardNeighbor hd L u ∉ intLInfBall (0 : Fin d → ℤ) L := by
  intro hmem
  have hle := (intLInfDist_le_iff.mp (mem_intLInfBall.mp hmem)) (boundaryAxis hd L u)
  have hcoord := (outwardStep_coords hd hL hu 1).1
  simp only [outwardNeighbor, Pi.zero_apply, zero_sub, Int.natAbs_neg] at hle
  rw [hcoord] at hle
  rcases boundarySign_eq_one_or_neg_one hd L u with hs | hs <;> rw [hs] at hle <;> omega

/-- `outwardNeighbor hd L u` belongs to `intLInfBall (outwardCenter hd n L u) n`. -/
theorem outwardNeighbor_mem_outwardBall {d : ℕ} (hd : 1 ≤ d) (n L : ℕ) (u : Fin d → ℤ) :
    outwardNeighbor hd L u ∈ intLInfBall (outwardCenter hd n L u) n := by
  rw [mem_intLInfBall, intLInfDist_le_iff]
  intro j
  by_cases hj : j = boundaryAxis hd L u
  · subst hj
    simp only [outwardCenter, outwardNeighbor, outwardStep, Function.update_self, Nat.cast_add,
      Nat.cast_one]
    rcases boundarySign_eq_one_or_neg_one hd L u with hs | hs <;> rw [hs] <;> omega
  · simp [outwardCenter, outwardNeighbor, outwardStep, Function.update_of_ne hj]

/-- Every vertex in `intLInfBall (outwardCenter hd n L u) n` lies outside `intLInfBall 0 L`. -/
theorem outwardBall_disjoint_ball {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {u : Fin d → ℤ} (hu : u ∈ boxBoundary d L) :
    Disjoint (intLInfBall (outwardCenter hd n L u) n) (intLInfBall (0 : Fin d → ℤ) L) := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  have h1 := (intLInfDist_le_iff.mp (mem_intLInfBall.mp hv1)) (boundaryAxis hd L u)
  have h2 := (intLInfDist_le_iff.mp (mem_intLInfBall.mp hv2)) (boundaryAxis hd L u)
  have hc := (outwardStep_coords hd hL hu (n + 1)).1
  simp only [outwardCenter] at h1
  rw [hc] at h1
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at h2
  rcases boundarySign_eq_one_or_neg_one hd L u with hs | hs <;> rw [hs] at h1 <;> omega

/-- Every outward ball `intLInfBall (outwardCenter hd n L u) n` lies inside `B(0, L + 2*n + 1)`. -/
theorem outwardBall_subset_bigBall {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {u : Fin d → ℤ} (hu : u ∈ boxBoundary d L) :
    intLInfBall (outwardCenter hd n L u) n ⊆ intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) := by
  intro v hv
  rw [mem_intLInfBall, intLInfDist_le_iff] at hv ⊢
  have huL : ∀ j, (u j).natAbs ≤ L := by
    have h := intLInfDist_le_iff.mp (mem_boxBoundary.mp hu).le
    intro j; simpa using h j
  intro j
  have hvj := hv j
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]
  by_cases hj : j = boundaryAxis hd L u
  · subst hj
    have hc := (outwardStep_coords hd hL hu (n + 1)).1
    simp only [outwardCenter] at hvj
    rw [hc] at hvj
    rcases boundarySign_eq_one_or_neg_one hd L u with hs | hs <;> rw [hs] at hvj <;> omega
  · have hc := (outwardStep_coords hd hL hu (n + 1)).2 j hj
    simp only [outwardCenter] at hvj
    rw [hc] at hvj
    have huj := huL j
    omega

/-- Face coordinates of `outwardCenter hd n L u`: coordinate `boundaryAxis` equals
`±(L + n + 1)`, and all other coordinates have magnitude `≤ L`. -/
theorem outwardCenter_face {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {u : Fin d → ℤ} (hu : u ∈ boxBoundary d L) :
    outwardCenter hd n L u (boundaryAxis hd L u) = boundarySign hd L u * ((L + n + 1 : ℕ) : ℤ) ∧
    ∀ j, j ≠ boundaryAxis hd L u → (outwardCenter hd n L u j).natAbs ≤ L := by
  have hc := outwardStep_coords hd hL hu (n + 1)
  have huL : ∀ j, (u j).natAbs ≤ L := by
    have h := intLInfDist_le_iff.mp (mem_boxBoundary.mp hu).le
    intro j; simpa using h j
  refine ⟨by simpa [outwardCenter, Nat.add_assoc] using hc.1, fun j hj ↦ ?_⟩
  simp only [outwardCenter, hc.2 j hj]
  exact huL j

/-- Finite color space for outward boundary balls: axis, sign, and residue mod `2 * n + 1`. -/
abbrev OutwardColor (d n : ℕ) : Type :=
  Fin d × Bool × (Fin d → Fin (2 * n + 1))

/-- Cardinality of `OutwardColor d n` is `2 * d * (2 * n + 1) ^ d`. -/
theorem card_outwardColor (d n : ℕ) :
    Fintype.card (OutwardColor d n) = 2 * d * (2 * n + 1) ^ d := by
  simp only [OutwardColor, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun]
  ring

/-- Spatial color of a boundary vertex `u`, ensuring same-color vertices have disjoint outward
balls of radius `n`. -/
def outwardColor {d : ℕ} (hd : 1 ≤ d) (n L : ℕ) (u : Fin d → ℤ) : OutwardColor d n :=
  (boundaryAxis hd L u, decide (boundarySign hd L u = 1), fun j ↦
    ⟨(u j % ((2 * n + 1 : ℕ) : ℤ)).toNat, by
      have hpos : (0 : ℤ) < ((2 * n + 1 : ℕ) : ℤ) := by positivity
      have hnn := Int.emod_nonneg (u j) hpos.ne'
      have hlt := Int.emod_lt_of_pos (u j) hpos
      omega⟩)

/-- Distinct boundary vertices of the same `outwardColor` have disjoint outward `n`-balls. -/
theorem outwardBall_disjoint_of_outwardColor_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {L : ℕ}
    (hL : 1 ≤ L) {u v : Fin d → ℤ} (hu : u ∈ boxBoundary d L) (hv : v ∈ boxBoundary d L)
    (hne : u ≠ v) (hcol : outwardColor hd n L u = outwardColor hd n L v) :
    Disjoint (intLInfBall (outwardCenter hd n L u) n)
      (intLInfBall (outwardCenter hd n L v) n) := by
  have hax : boundaryAxis hd L u = boundaryAxis hd L v := congrArg Prod.fst hcol
  have hsgn_b : decide (boundarySign hd L u = 1) = decide (boundarySign hd L v = 1) :=
    congrArg (fun p ↦ p.2.1) hcol
  have hsgn : boundarySign hd L u = boundarySign hd L v := by
    rcases boundarySign_eq_one_or_neg_one hd L u with hu1 | hu1 <;>
      rcases boundarySign_eq_one_or_neg_one hd L v with hv1 | hv1 <;>
      simp_all
  have hmod : ∀ j : Fin d, u j % ((2 * n + 1 : ℕ) : ℤ) = v j % ((2 * n + 1 : ℕ) : ℤ) := by
    intro j
    have hj := congrArg (fun p ↦ (p.2.2 j).1) hcol
    dsimp only [outwardColor] at hj
    have hpos : (0 : ℤ) < ((2 * n + 1 : ℕ) : ℤ) := by positivity
    have h1 := Int.emod_nonneg (u j) hpos.ne'
    have h2 := Int.emod_nonneg (v j) hpos.ne'
    omega
  have hsame_ax : u (boundaryAxis hd L u) = v (boundaryAxis hd L u) := by
    rw [boundarySign_mul_eq hd hL hu, hax, hsgn, ← boundarySign_mul_eq hd hL hv]
  have hex : ∃ j : Fin d, j ≠ boundaryAxis hd L u ∧ u j ≠ v j := by
    by_contra hall; push Not at hall
    apply hne; funext j
    by_cases hj : j = boundaryAxis hd L u
    · exact hj ▸ hsame_ax
    · exact hall j hj
  obtain ⟨j, hj_ne, hj_uv⟩ := hex
  have hj_ne_v : j ≠ boundaryAxis hd L v := hax ▸ hj_ne
  have hdiff : (2 * n + 1 : ℕ) ≤ (u j - v j).natAbs := by
    have hdvd : ((2 * n + 1 : ℕ) : ℤ) ∣ (u j - v j) :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod j, sub_self, Int.zero_emod])
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := fun h0 ↦ hj_uv (by rw [h0, mul_zero] at hk; omega)
    have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
    have hnat : (u j - v j).natAbs = (2 * n + 1) * k.natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    nlinarith
  refine Finset.disjoint_left.mpr fun w hwu hwv ↦ ?_
  have h1 := (intLInfDist_le_iff.mp (mem_intLInfBall.mp hwu)) j
  have h2 := (intLInfDist_le_iff.mp (mem_intLInfBall.mp hwv)) j
  have hcu := (outwardStep_coords hd hL hu (n + 1)).2 j hj_ne
  have hcv := (outwardStep_coords hd hL hv (n + 1)).2 j hj_ne_v
  simp only [outwardCenter] at h1 h2
  rw [hcu] at h1; rw [hcv] at h2
  omega

/-- Finite set of all graphical stream indices (recoveries and arrows) supported inside
`intLInfBall z r`. -/
def ballStreams {d : ℕ} (z : Fin d → ℤ) (r : ℕ) :
    Finset (ContactStreamIndex (Fin d → ℤ)) :=
  let B := intLInfBall z r
  B.image Sum.inl ∪ (B ×ˢ B).image Sum.inr

/-- Membership characterization for `ballStreams`. -/
@[simp] theorem mem_ballStreams {d : ℕ} {z : Fin d → ℤ} {r : ℕ}
    {idx : ContactStreamIndex (Fin d → ℤ)} :
    idx ∈ ballStreams z r ↔
      match idx with
      | .inl v => v ∈ intLInfBall z r
      | .inr (a, b) => a ∈ intLInfBall z r ∧ b ∈ intLInfBall z r := by
  rcases idx with v | ⟨a, b⟩ <;> simp [ballStreams]

/-- Finite set of graphical stream indices used by the outward spawning attempt at boundary vertex
`u`: the outward arrow `(u, outwardNeighbor u)` together with all streams inside its outward
ball `intLInfBall (outwardCenter hd n L u) n`. -/
def outwardStreams {d : ℕ} (hd : 1 ≤ d) (n L : ℕ) (u : Fin d → ℤ) :
    Finset (ContactStreamIndex (Fin d → ℤ)) :=
  insert (.inr (u, outwardNeighbor hd L u)) (ballStreams (outwardCenter hd n L u) n)

/-- Outward spawning streams at `u ∈ boxBoundary d L` are disjoint from interior box streams. -/
theorem outwardStreams_disjoint_ballStreams {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {u : Fin d → ℤ} (hu : u ∈ boxBoundary d L) :
    Disjoint (outwardStreams hd n L u) (ballStreams (0 : Fin d → ℤ) L) := by
  refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
  rw [outwardStreams, Finset.mem_insert] at h1
  rcases h1 with rfl | h1
  · exact outwardNeighbor_notMem_ball hd hL hu (mem_ballStreams.mp h2).2
  · have hdisj := outwardBall_disjoint_ball hd n hL hu
    rcases idx with v | ⟨a, b⟩
    · exact Finset.disjoint_left.mp hdisj (mem_ballStreams.mp h1) (mem_ballStreams.mp h2)
    · exact Finset.disjoint_left.mp hdisj (mem_ballStreams.mp h1).1 (mem_ballStreams.mp h2).1

/-- Distinct boundary vertices with the same `outwardColor` have pairwise disjoint
`outwardStreams`. -/
theorem outwardStreams_disjoint_of_outwardColor_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {L : ℕ}
    (hL : 1 ≤ L) {u v : Fin d → ℤ} (hu : u ∈ boxBoundary d L) (hv : v ∈ boxBoundary d L)
    (hne : u ≠ v) (hcol : outwardColor hd n L u = outwardColor hd n L v) :
    Disjoint (outwardStreams hd n L u) (outwardStreams hd n L v) := by
  have hdisj := outwardBall_disjoint_of_outwardColor_eq hd n hL hu hv hne hcol
  have huB : u ∈ intLInfBall (0 : Fin d → ℤ) L := mem_intLInfBall.mpr (mem_boxBoundary.mp hu).le
  have hvB : v ∈ intLInfBall (0 : Fin d → ℤ) L := mem_intLInfBall.mpr (mem_boxBoundary.mp hv).le
  refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
  rw [outwardStreams, Finset.mem_insert] at h1 h2
  rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
  · exact hne (Prod.mk.inj (Sum.inr.inj h2)).1
  · exact Finset.disjoint_left.mp (outwardBall_disjoint_ball hd n hL hv)
      (mem_ballStreams.mp h2).1 huB
  · rw [h2] at h1
    exact Finset.disjoint_left.mp (outwardBall_disjoint_ball hd n hL hu)
      (mem_ballStreams.mp h1).1 hvB
  · rcases idx with x | ⟨a, b⟩
    · exact Finset.disjoint_left.mp hdisj (mem_ballStreams.mp h1) (mem_ballStreams.mp h2)
    · exact Finset.disjoint_left.mp hdisj (mem_ballStreams.mp h1).1 (mem_ballStreams.mp h2).1

end BoxGeometry

/-! ### Finite-Box Subgraph, Piecewise Constancy, and Dyadic Occupation Time -/

/-! ### Product-Measure Stream Splitting and Fubini Bounds -/

section StreamSplitting

/-- Splitting a graphical sample along a stream-index set `I` and its complement `Iᶜ`. -/
def splitSample {V : Type*} (I : Set (ContactStreamIndex V))
    (ω : ContactGraphicalSample V) :
    (I → ℕ → ℝ) × ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ) :=
  (fun i ↦ ω i.1, fun i ↦ ω i.1)

/-- Reassembling a graphical sample from its `I`-coordinates and `Iᶜ`-coordinates. -/
def joinSample {V : Type*} (I : Set (ContactStreamIndex V))
    (p : (I → ℕ → ℝ) × ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ)) :
    ContactGraphicalSample V :=
  fun idx ↦ @dite _ (idx ∈ I) (Classical.propDecidable _)
    (fun h ↦ p.1 ⟨idx, h⟩) (fun h ↦ p.2 ⟨idx, h⟩)

/-- Evaluation of `joinSample` at a stream index in `I`. -/
@[simp] theorem joinSample_of_mem {V : Type*} {I : Set (ContactStreamIndex V)}
    (p : (I → ℕ → ℝ) × ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ))
    {idx : ContactStreamIndex V} (h : idx ∈ I) :
    joinSample I p idx = p.1 ⟨idx, h⟩ := by
  unfold joinSample; simp [h]

/-- Evaluation of `joinSample` at a stream index outside `I`. -/
@[simp] theorem joinSample_of_notMem {V : Type*} {I : Set (ContactStreamIndex V)}
    (p : (I → ℕ → ℝ) × ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ))
    {idx : ContactStreamIndex V} (h : idx ∉ I) :
    joinSample I p idx = p.2 ⟨idx, h⟩ := by
  unfold joinSample; simp [h]

/-- `joinSample I (splitSample I ω) = ω`. -/
@[simp] theorem joinSample_splitSample {V : Type*} (I : Set (ContactStreamIndex V))
    (ω : ContactGraphicalSample V) : joinSample I (splitSample I ω) = ω := by
  funext idx
  by_cases h : idx ∈ I
  · simp [h, splitSample]
  · simp [h, splitSample]

/-- `splitSample I (joinSample I p) = p`. -/
@[simp] theorem splitSample_joinSample {V : Type*} (I : Set (ContactStreamIndex V))
    (p : (I → ℕ → ℝ) × ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ)) :
    splitSample I (joinSample I p) = p := by
  rcases p with ⟨p₁, p₂⟩
  ext ⟨i, hi⟩ k
  · exact congrFun (joinSample_of_mem (p₁, p₂) hi) k
  · exact congrFun (joinSample_of_notMem (p₁, p₂) hi) k

/-- Measurability of `splitSample`. -/
theorem measurable_splitSample {V : Type*} (I : Set (ContactStreamIndex V)) :
    Measurable (splitSample I) :=
  (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

/-- Measurability of `joinSample`. -/
theorem measurable_joinSample {V : Type*} (I : Set (ContactStreamIndex V)) :
    Measurable (joinSample I) := by
  refine measurable_pi_iff.mpr fun idx ↦ ?_
  by_cases h : idx ∈ I
  · have heq : (fun p ↦ joinSample I p idx) = fun p ↦ p.1 ⟨idx, h⟩ :=
      funext fun p ↦ joinSample_of_mem p h
    rw [heq]
    exact (measurable_pi_apply (⟨idx, h⟩ : I)).comp measurable_fst
  · have heq : (fun p ↦ joinSample I p idx) = fun p ↦ p.2 ⟨idx, h⟩ :=
      funext fun p ↦ joinSample_of_notMem p h
    rw [heq]
    exact (measurable_pi_apply (⟨idx, h⟩ : (Iᶜ : Set _))).comp measurable_snd

/-- Restricting an infinite product of `poissonStreamMeasure` to a subset of indices is
measure-preserving. -/
theorem measurePreserving_restrict_infinitePi {ι : Type*} (S : Set ι) :
    MeasurePreserving (fun (ω : ι → ℕ → ℝ) (i : S) ↦ ω i.1)
      (Measure.infinitePi (fun _ : ι ↦ poissonStreamMeasure))
      (Measure.infinitePi (fun _ : S ↦ poissonStreamMeasure)) := by
  have hm : Measurable (fun (ω : ι → ℕ → ℝ) (i : S) ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ ↦ ht _)]
  let emb : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let f (i : ι) : Set (ℕ → ℝ) :=
    @dite _ (i ∈ S) (Classical.propDecidable _) (fun hi ↦ t ⟨i, hi⟩) (fun _ ↦ Set.univ)
  have hf_mem {i : ι} (hi : i ∈ S) : f i = t ⟨i, hi⟩ := by
    simp only [f, hi, ↓reduceDIte]
  have hpre : (fun (ω : ι → ℕ → ℝ) (i : S) ↦ ω i.1) ⁻¹' ((s : Set S).pi t) =
      ((s.map emb : Finset ι) : Set ι).pi f := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro h i ⟨j, hj, rfl⟩
      rw [hf_mem j.2]
      exact h j hj
    · intro h j hj
      have hj' := h j.1 ⟨j, hj, rfl⟩
      rwa [hf_mem j.2] at hj'
  have hf_meas : ∀ i ∈ s.map emb, MeasurableSet (f i) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    dsimp only [emb, Function.Embedding.coeFn_mk]
    rw [hf_mem j.2]
    exact ht j
  rw [hpre, Measure.infinitePi_pi _ hf_meas, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ ↦ by
    dsimp only [emb, Function.Embedding.coeFn_mk]
    rw [hf_mem j.2]

/-- `splitSample I` is measure-preserving from `contactGraphicalMeasure V` to the product of
independent `Measure.infinitePi` laws on `I` and `Iᶜ`. -/
theorem measurePreserving_splitSample {V : Type*} (I : Set (ContactStreamIndex V)) :
    MeasurePreserving (splitSample I) (contactGraphicalMeasure V)
      ((Measure.infinitePi (fun _ : I ↦ poissonStreamMeasure)).prod
        (Measure.infinitePi
          (fun _ : (Iᶜ : Set (ContactStreamIndex V)) ↦ poissonStreamMeasure))) := by
  let μ := contactGraphicalMeasure V
  let π₁ : ContactGraphicalSample V → (I → ℕ → ℝ) := fun ω i ↦ ω i.1
  let π₂ : ContactGraphicalSample V → ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ) :=
    fun ω i ↦ ω i.1
  have hπ₁_m : Measurable π₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hπ₂_m : Measurable π₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hcoord : iIndepFun (fun i (ω : ContactGraphicalSample V) ↦ ω i) μ := by
    rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
      contactGraphicalMeasure_def V]
    exact iIndepFun_infinitePi (X := fun _ w ↦ w) (fun _ ↦ measurable_id)
  have hind : IndepFun π₁ π₂ μ :=
    hcoord.indepFun_set I Iᶜ disjoint_compl_right (fun _ ↦ measurable_pi_apply _)
  have hmap₁ : μ.map π₁ = Measure.infinitePi (fun _ : I ↦ poissonStreamMeasure) := by
    rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
      contactGraphicalMeasure_def V]
    exact (measurePreserving_restrict_infinitePi I).map_eq
  have hmap₂ : μ.map π₂ =
      Measure.infinitePi (fun _ : (Iᶜ : Set (ContactStreamIndex V)) ↦ poissonStreamMeasure) := by
    rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
      contactGraphicalMeasure_def V]
    exact (measurePreserving_restrict_infinitePi Iᶜ).map_eq
  refine ⟨measurable_splitSample I, ?_⟩
  rw [← hmap₁, ← hmap₂]
  exact (indepFun_iff_map_prod_eq_prod_map_map hπ₁_m.aemeasurable hπ₂_m.aemeasurable).mp hind

/-- `joinSample I` is measure-preserving from the product measure back to
`contactGraphicalMeasure V`. -/
theorem measurePreserving_joinSample {V : Type*} (I : Set (ContactStreamIndex V)) :
    MeasurePreserving (joinSample I)
      ((Measure.infinitePi (fun _ : I ↦ poissonStreamMeasure)).prod
        (Measure.infinitePi (fun _ : (Iᶜ : Set (ContactStreamIndex V)) ↦ poissonStreamMeasure)))
      (contactGraphicalMeasure V) := by
  refine ⟨measurable_joinSample I, ?_⟩
  rw [← (measurePreserving_splitSample I).map_eq,
    Measure.map_map (measurable_joinSample I) (measurable_splitSample I)]
  have hcomp : joinSample I ∘ splitSample I = id := funext (joinSample_splitSample I)
  rw [hcomp, Measure.map_id]

/-- For an event `F` depending only on streams outside `I`, its `Iᶜ`-section at any frozen `ω_in`
has measure equal to `contactGraphicalMeasure V F`. -/
theorem measure_joinSample_section_eq {V : Type*} (I : Set (ContactStreamIndex V))
    (ω_in : I → ℕ → ℝ) {F : Set (ContactGraphicalSample V)} (hF : MeasurableSet F)
    (hindep : ∀ ω₁ ω₂ : ContactGraphicalSample V,
      (∀ i ∉ I, ω₁ i = ω₂ i) → (ω₁ ∈ F ↔ ω₂ ∈ F)) :
    (Measure.infinitePi (fun _ : (Iᶜ : Set (ContactStreamIndex V)) ↦ poissonStreamMeasure))
        {ω_out | joinSample I (ω_in, ω_out) ∈ F} =
      contactGraphicalMeasure V F := by
  let π₂ : ContactGraphicalSample V → ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ) :=
    fun ω i ↦ ω i.1
  have hmp₂ : MeasurePreserving π₂ (contactGraphicalMeasure V)
      (Measure.infinitePi (fun _ : (Iᶜ : Set (ContactStreamIndex V)) ↦ poissonStreamMeasure)) := by
    rw [contactGraphicalMeasure_def V]
    exact measurePreserving_restrict_infinitePi Iᶜ
  have hsec_meas : MeasurableSet {ω_out | joinSample I (ω_in, ω_out) ∈ F} :=
    ((measurable_joinSample I).comp (measurable_const.prodMk measurable_id)) hF
  rw [← hmp₂.measure_preimage hsec_meas.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, π₂]
  exact hindep _ _ fun i hi ↦ by simp [hi]

/-- Two-way Fubini upper bound: if on a measurable event `A` depending only on `I`, the `Iᶜ`-section
of a measurable event `E` has probability `≤ c` almost surely, then `ℙ(A ∩ E) ≤ c`. -/
theorem measureReal_in_out_le {V : Type*} (I : Set (ContactStreamIndex V))
    {A E : Set (ContactGraphicalSample V)} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hA_in : ∀ ω₁ ω₂ : ContactGraphicalSample V,
      (∀ i ∈ I, ω₁ i = ω₂ i) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    {c : ℝ} (hc : 0 ≤ c)
    (hsec : ∀ᵐ ω_in ∂(Measure.infinitePi (fun _ : I ↦ poissonStreamMeasure)),
      (∀ ω_out, joinSample I (ω_in, ω_out) ∈ A) →
      (Measure.infinitePi (fun _ : (Iᶜ : Set (ContactStreamIndex V)) ↦ poissonStreamMeasure)).real
        {ω_out | joinSample I (ω_in, ω_out) ∈ E} ≤ c) :
    (contactGraphicalMeasure V).real (A ∩ E) ≤ c := by
  let μI := Measure.infinitePi (fun _ : I ↦ poissonStreamMeasure)
  let μIc := Measure.infinitePi (fun _ : (Iᶜ : Set (ContactStreamIndex V)) ↦ poissonStreamMeasure)
  have hpre : (contactGraphicalMeasure V) (A ∩ E) =
      (μI.prod μIc) (joinSample I ⁻¹' (A ∩ E)) :=
    ((measurePreserving_joinSample I).measure_preimage (hA.inter hE).nullMeasurableSet).symm
  rw [measureReal_def, hpre, Measure.prod_apply ((measurable_joinSample I) (hA.inter hE))]
  have hle_enn : ∫⁻ ω_in, μIc (Prod.mk ω_in ⁻¹' (joinSample I ⁻¹' (A ∩ E))) ∂μI ≤
      ENNReal.ofReal c := by
    calc ∫⁻ ω_in, μIc (Prod.mk ω_in ⁻¹' (joinSample I ⁻¹' (A ∩ E))) ∂μI
        ≤ ∫⁻ _ω_in, ENNReal.ofReal c ∂μI := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsec] with ω_in hω
          by_cases hA_in' : ∀ ω_out, joinSample I (ω_in, ω_out) ∈ A
          · have hsub : Prod.mk ω_in ⁻¹' (joinSample I ⁻¹' (A ∩ E)) ⊆
                {ω_out | joinSample I (ω_in, ω_out) ∈ E} := fun _ h ↦ h.2
            have h1 := measure_mono (μ := μIc) hsub
            have h2 := hω hA_in'
            rw [measureReal_def] at h2
            calc μIc (Prod.mk ω_in ⁻¹' (joinSample I ⁻¹' (A ∩ E)))
                ≤ μIc {ω_out | joinSample I (ω_in, ω_out) ∈ E} := h1
              _ = ENNReal.ofReal (μIc {ω_out | joinSample I (ω_in, ω_out) ∈ E}).toReal :=
                  (ENNReal.ofReal_toReal (measure_ne_top μIc _)).symm
              _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal h2
          · push Not at hA_in'
            obtain ⟨ω_out0, hnotA⟩ := hA_in'
            have hempty : Prod.mk ω_in ⁻¹' (joinSample I ⁻¹' (A ∩ E)) = ∅ := by
              ext ω_out
              simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
                not_and]
              intro hA1
              exact absurd ((hA_in _ _ fun i hi ↦ by simp [hi]).mp hA1) hnotA
            rw [hempty, measure_empty]
            exact zero_le
      _ = ENNReal.ofReal c := by simp
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal hc] at hto

/-- Three-way independence of `(pastTrunc|_I, pastTrunc|_{Iᶜ}, timeShift)` and resulting Fubini
lower bound for `A_in ∩ B_inOut ∩ C_inFut`. -/
theorem measureReal_pastIn_out_future_ge {V : Type*} (rate T : ℝ)
    (I : Set (ContactStreamIndex V))
    (A : Set (I → ℕ → ℝ)) (hA : MeasurableSet A)
    (B : Set ((I → ℕ → ℝ) × ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ))) (hB : MeasurableSet B)
    (C : Set ((I → ℕ → ℝ) × ContactGraphicalSample V)) (hC : MeasurableSet C)
    {cB cC : ℝ} (hcB : 0 ≤ cB) (hcC : 0 ≤ cC)
    (hsec : ∀ᵐ x₁ ∂((contactGraphicalMeasure V).map
        (fun ω (i : I) ↦ pastTruncSample rate T ω i.1)),
      x₁ ∈ A →
        cB ≤ ((contactGraphicalMeasure V).map
            (fun ω (i : (Iᶜ : Set (ContactStreamIndex V))) ↦
              pastTruncSample rate T ω i.1)).real {x₂ | (x₁, x₂) ∈ B} ∧
        cC ≤ (contactGraphicalMeasure V).real {x₃ | (x₁, x₃) ∈ C}) :
    let X₁ : ContactGraphicalSample V → (I → ℕ → ℝ) :=
      fun ω i ↦ pastTruncSample rate T ω i.1
    let X₂ : ContactGraphicalSample V → ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ) :=
      fun ω i ↦ pastTruncSample rate T ω i.1
    let X₃ : ContactGraphicalSample V → ContactGraphicalSample V := bgmeShiftSample rate T
    cB * cC * (contactGraphicalMeasure V).real (X₁ ⁻¹' A) ≤
      (contactGraphicalMeasure V).real
        {ω | X₁ ω ∈ A ∧ (X₁ ω, X₂ ω) ∈ B ∧ (X₁ ω, X₃ ω) ∈ C} := by
  intro X₁ X₂ X₃
  let μ := contactGraphicalMeasure V
  have hX₁_m : Measurable X₁ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp (measurable_pastTruncSample rate T)
  have hX₂_m : Measurable X₂ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp (measurable_pastTruncSample rate T)
  have hX₃_m : Measurable X₃ := bgasurable_timeShiftSample rate T
  have hind₁ : IndepFun X₁ (fun ω ↦ (X₂ ω, X₃ ω)) μ :=
    indepFun_pastTruncSample_restrict_pair rate T I
  have hind₂₃ : IndepFun X₂ X₃ μ := by
    let S₀ : Set (ContactStreamIndex V × Bool) := {p | p.2 = false ∧ p.1 ∉ I}
    let S₁ : Set (ContactStreamIndex V × Bool) := {p | p.2 = true}
    have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 ↦ by simp_all [S₀, S₁]
    have hset := (iIndepFun_pastTrunc_timeShift (V := V) rate T).indepFun_set S₀ S₁ hdisj fun p ↦ by
      cases p.2
      · exact (measurable_pi_apply p.1).comp (measurable_pastTruncSample rate T)
      · exact (measurable_pi_apply p.1).comp (bgasurable_timeShiftSample rate T)
    let φ₀ (f : S₀ → ℕ → ℝ) (i : (Iᶜ : Set (ContactStreamIndex V))) : ℕ → ℝ :=
      f ⟨(i.1, false), ⟨rfl, i.2⟩⟩
    let φ₁ (f : S₁ → ℕ → ℝ) (i : ContactStreamIndex V) : ℕ → ℝ :=
      f ⟨(i, true), rfl⟩
    have hφ₀ : Measurable φ₀ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hset.comp hφ₀ hφ₁
  have hmap₂₃ : μ.map (fun ω ↦ (X₂ ω, X₃ ω)) = (μ.map X₂).prod (μ.map X₃) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₂_m.aemeasurable hX₃_m.aemeasurable).mp hind₂₃
  have hmap₃ : μ.map X₃ = μ := (bgasurePreserving_timeShiftSample rate T).map_eq
  have hmap₁₂₃ : μ.map (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) =
      (μ.map X₁).prod ((μ.map X₂).prod μ) := by
    calc μ.map (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω)))
        = (μ.map X₁).prod (μ.map (fun ω ↦ (X₂ ω, X₃ ω))) :=
          (indepFun_iff_map_prod_eq_prod_map_map hX₁_m.aemeasurable
            (hX₂_m.prodMk hX₃_m).aemeasurable).mp hind₁
      _ = (μ.map X₁).prod ((μ.map X₂).prod μ) := by rw [hmap₂₃, hmap₃]
  let S : Set ((I → ℕ → ℝ) × (((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ) ×
      ContactGraphicalSample V)) :=
    {p | p.1 ∈ A ∧ (p.1, p.2.1) ∈ B ∧ (p.1, p.2.2) ∈ C}
  have hS_meas : MeasurableSet S :=
    (measurable_fst hA).inter <|
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hB).inter
        ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hC)
  have hEq : {ω | X₁ ω ∈ A ∧ (X₁ ω, X₂ ω) ∈ B ∧ (X₁ ω, X₃ ω) ∈ C} =
      (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) ⁻¹' S := rfl
  change cB * cC * μ.real (X₁ ⁻¹' A) ≤ μ.real _
  rw [hEq, measureReal_def (μ := μ) ((fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) ⁻¹' S),
    ← Measure.map_apply (hX₁_m.prodMk (hX₂_m.prodMk hX₃_m)) hS_meas,
    hmap₁₂₃, Measure.prod_apply hS_meas]
  have hge_enn : ENNReal.ofReal (cB * cC) * (μ.map X₁) A ≤
      ∫⁻ x₁, ((μ.map X₂).prod μ) (Prod.mk x₁ ⁻¹' S) ∂(μ.map X₁) := by
    have hconst : ENNReal.ofReal (cB * cC) * (μ.map X₁) A =
        ∫⁻ x₁, A.indicator (fun _ ↦ ENNReal.ofReal (cB * cC)) x₁ ∂(μ.map X₁) := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
    rw [hconst]
    refine lintegral_mono_ae ?_
    filter_upwards [hsec] with x₁ hx₁
    by_cases h1 : x₁ ∈ A
    · rw [Set.indicator_of_mem h1]
      obtain ⟨hB1, hC1⟩ := hx₁ h1
      have hsec_eq : Prod.mk x₁ ⁻¹' S =
          {x₂ | (x₁, x₂) ∈ B} ×ˢ {x₃ | (x₁, x₃) ∈ C} := by
        ext ⟨x₂, x₃⟩; simp [S, h1]
      rw [hsec_eq, Measure.prod_prod, ENNReal.ofReal_mul hcB]
      rw [measureReal_def] at hB1 hC1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map X₂) _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hB1) (ENNReal.ofReal_le_ofReal hC1)
    · rw [Set.indicator_of_notMem h1]
      exact zero_le
  have hne_top : ∫⁻ x₁, ((μ.map X₂).prod μ) (Prod.mk x₁ ⁻¹' S) ∂(μ.map X₁) ≠ ⊤ := by
    rw [← Measure.prod_apply hS_meas]
    exact measure_ne_top _ _
  have hto := ENNReal.toReal_mono hne_top hge_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hcB hcC),
    Measure.map_apply hX₁_m hA, ← measureReal_def] at hto
  exact hto

end StreamSplitting

end

end

end ProbabilityTheory
