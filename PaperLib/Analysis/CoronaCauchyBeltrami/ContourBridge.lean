module

public import PaperLib.Analysis.CoronaCauchyBeltrami.ContourGrid

/-!
# Level-8 Subdivision and Edge-Bridge Paths Avoiding Raw Collars

This module defines the level-`8` dyadic subdivision (`subdiv8Square`, `subdiv8`, `parent8`),
the shared-edge adjacency predicate `edgeTouch`, and straight-bridge level-`M₀` 4-paths
(`edgeBridge_path4`) connecting the centers (`coreCell`) of edge-touching Whitney squares
outside a component `T` while avoiding the 2-ring raw collar `subdiv8 T ∪ R1 ∪ R2`.
-/

open Complex Metric Set

namespace Complex

/-! ### Section 1: Level-8 Subdivision, `edgeTouch`, and Geometric Primitives -/

/-- Level-`8` dyadic subdivision (`256 × 256`) of a single dyadic square `q`. -/
@[expose] public def subdiv8Square (q : ℕ × ℤ × ℤ) : Finset (ℕ × ℤ × ℤ) :=
  (gridRefineSquare (q.1 + 8) q.1 q.2).image fun p ↦ (q.1 + 8, p)

/-- Level-`8` dyadic subdivision of a finite family of dyadic squares. -/
@[expose] public def subdiv8 (S : Finset (ℕ × ℤ × ℤ)) : Finset (ℕ × ℤ × ℤ) :=
  S.biUnion subdiv8Square

@[simp] public lemma subdiv8_empty : subdiv8 ∅ = ∅ := by simp [subdiv8]

/-- 8-step dyadic ancestor of a dyadic square. -/
@[expose] public def parent8 (w : ℕ × ℤ × ℤ) : ℕ × ℤ × ℤ :=
  (w.1 - 8, dyadicParent^[8] w.2)

public lemma mem_subdiv8Square_iff {q w : ℕ × ℤ × ℤ} :
    w ∈ subdiv8Square q ↔ w.1 = q.1 + 8 ∧ dyadicParent^[8] w.2 = q.2 := by
  simp only [subdiv8Square, Finset.mem_image, mem_gridRefineSquare_iff_parent,
    Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨rfl, hp⟩
  · rintro ⟨h1, h2⟩; exact ⟨w.2, h2, Prod.ext h1.symm rfl⟩

public lemma mem_subdiv8Square_coords {q w : ℕ × ℤ × ℤ} :
    w ∈ subdiv8Square q ↔
      w.1 = q.1 + 8 ∧
      q.2.1 * 256 ≤ w.2.1 ∧ w.2.1 < (q.2.1 + 1) * 256 ∧
      q.2.2 * 256 ≤ w.2.2 ∧ w.2.2 < (q.2.2 + 1) * 256 := by
  rw [mem_subdiv8Square_iff, dyadicParent_iter_eq_iff]
  norm_num

public lemma parent8_of_mem_subdiv8Square {q w : ℕ × ℤ × ℤ} (hw : w ∈ subdiv8Square q) :
    parent8 w = q := by
  rcases mem_subdiv8Square_iff.mp hw with ⟨h1, h2⟩
  exact Prod.ext (by dsimp [parent8]; omega) h2

public lemma isWhitneySub_of_mem_subdiv8Square {m : ℕ} {q w : ℕ × ℤ × ℤ}
    (hq : IsWhitneySub m q.1 q.2) (hw : w ∈ subdiv8Square q) :
    IsWhitneySub (m + 8) w.1 w.2 := by
  rcases mem_subdiv8Square_iff.mp hw with ⟨h1, h2⟩
  refine ⟨by have := hq.1; omega, ?_⟩
  have hsub : w.1 - (m + 8) = q.1 - m := by omega
  have hiter : dyadicParent^[m + 8] w.2 = dyadicParent^[m] q.2 := by
    rw [Function.iterate_add_apply, h2]
  rw [hsub, hiter]
  exact hq.2

public lemma isWhitneySub_of_mem_subdiv8 {m : ℕ} {S : Finset (ℕ × ℤ × ℤ)}
    (hS : ∀ q ∈ S, IsWhitneySub m q.1 q.2) {w : ℕ × ℤ × ℤ} (hw : w ∈ subdiv8 S) :
    IsWhitneySub (m + 8) w.1 w.2 := by
  rcases Finset.mem_biUnion.mp hw with ⟨q, hq, hwq⟩
  exact isWhitneySub_of_mem_subdiv8Square (hS q hq) hwq

public lemma parent8_mem_of_mem_subdiv8 {S : Finset (ℕ × ℤ × ℤ)} {w : ℕ × ℤ × ℤ}
    (hw : w ∈ subdiv8 S) : parent8 w ∈ S := by
  rcases Finset.mem_biUnion.mp hw with ⟨q, hq, hwq⟩
  rwa [parent8_of_mem_subdiv8Square hwq]

public lemma dyadicSquare_subset_parent8 {q w : ℕ × ℤ × ℤ} (hw : w ∈ subdiv8Square q) :
    dyadicSquare w.1 w.2 ⊆ dyadicSquare q.1 q.2 := by
  rcases mem_subdiv8Square_iff.mp hw with ⟨h1, h2⟩
  intro z hz
  have h := dyadicSquare_subset_anc q.1 8 w.2 (h1 ▸ hz)
  rwa [h2] at h

public lemma biUnion_subdiv8Square_eq (q : ℕ × ℤ × ℤ) :
    (⋃ w ∈ subdiv8Square q, dyadicSquare w.1 w.2) = dyadicSquare q.1 q.2 := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, hw, hzw⟩
    exact dyadicSquare_subset_parent8 hw hzw
  · intro hz
    rw [← biUnion_gridRefineSquare_eq (Nat.le_add_right q.1 8) q.2] at hz
    rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, hzp⟩
    exact ⟨(q.1 + 8, p), Finset.mem_image.mpr ⟨p, hp, rfl⟩, hzp⟩

public lemma biUnion_subdiv8_eq (S : Finset (ℕ × ℤ × ℤ)) :
    (⋃ w ∈ subdiv8 S, dyadicSquare w.1 w.2) = ⋃ q ∈ S, dyadicSquare q.1 q.2 := by
  ext z
  simp only [subdiv8, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, ⟨q, hq, hwq⟩, hzw⟩
    exact ⟨q, hq, dyadicSquare_subset_parent8 hwq hzw⟩
  · rintro ⟨q, hq, hzq⟩
    rw [← biUnion_subdiv8Square_eq q] at hzq
    rcases Set.mem_iUnion₂.mp hzq with ⟨w, hwq, hzw⟩
    exact ⟨w, ⟨q, hq, hwq⟩, hzw⟩

public lemma gridRefine_subdiv8_eq {M : ℕ} {S : Finset (ℕ × ℤ × ℤ)}
    (hM : ∀ q ∈ S, q.1 + 8 ≤ M) :
    gridRefine M (subdiv8 S) = gridRefine M S := by
  ext p
  simp only [gridRefine_def, subdiv8, Finset.mem_biUnion, mem_gridRefineSquare_iff_parent,
    mem_subdiv8Square_iff]
  constructor
  · rintro ⟨w, ⟨q, hq, h1, h2⟩, hp⟩
    refine ⟨q, hq, ?_⟩
    have hqM := hM q hq
    have hadd : 8 + (M - w.1) = M - q.1 := by omega
    rw [← hadd, Function.iterate_add_apply, hp, h2]
  · rintro ⟨q, hq, hp⟩
    have hqM := hM q hq
    have hadd : 8 + (M - (q.1 + 8)) = M - q.1 := by omega
    refine ⟨(q.1 + 8, dyadicParent^[M - (q.1 + 8)] p), ⟨q, hq, rfl, ?_⟩, rfl⟩
    rw [← Function.iterate_add_apply, hadd, hp]

/-- If the center of a level-`M` cell `p` lies in `dyadicSquare n q` (`n ≤ M`), then
`p ∈ gridRefineSquare M n q`. -/
public lemma mem_gridRefineSquare_of_center_mem {M n : ℕ} (hnM : n ≤ M) {p q : ℤ × ℤ}
    (hc : dyadicCenter M p ∈ dyadicSquare n q) : p ∈ gridRefineSquare M n q := by
  rw [mem_gridRefineSquare_iff]
  have hdM : 0 < dyadicSide M := dyadicSide_pos M
  have hside : dyadicSide n = (2 : ℝ) ^ (M - n) * dyadicSide M := dyadicSide_eq_pow_mul hnM
  have h1 : (q.1 : ℝ) * (2 : ℝ) ^ (M - n) ≤ (p.1 : ℝ) + 1 / 2 := by
    have := hc.1; dsimp [wCenter_def] at this; rw [hside] at this; nlinarith
  have h2 : (p.1 : ℝ) + 1 / 2 ≤ ((q.1 : ℝ) + 1) * (2 : ℝ) ^ (M - n) := by
    have := hc.2.1; dsimp [wCenter_def] at this; rw [hside] at this; nlinarith
  have h3 : (q.2 : ℝ) * (2 : ℝ) ^ (M - n) ≤ (p.2 : ℝ) + 1 / 2 := by
    have := hc.2.2.1; dsimp [wCenter_def] at this; rw [hside] at this; nlinarith
  have h4 : (p.2 : ℝ) + 1 / 2 ≤ ((q.2 : ℝ) + 1) * (2 : ℝ) ^ (M - n) := by
    have := hc.2.2.2; dsimp [wCenter_def] at this; rw [hside] at this; nlinarith
  have h1z : q.1 * (2 : ℤ) ^ (M - n) < p.1 + 1 := by
    exact_mod_cast (by linarith : (q.1 : ℝ) * (2 : ℝ) ^ (M - n) < (p.1 : ℝ) + 1)
  have h2z : p.1 < (q.1 + 1) * (2 : ℤ) ^ (M - n) := by
    exact_mod_cast (by linarith : (p.1 : ℝ) < ((q.1 : ℝ) + 1) * (2 : ℝ) ^ (M - n))
  have h3z : q.2 * (2 : ℤ) ^ (M - n) < p.2 + 1 := by
    exact_mod_cast (by linarith : (q.2 : ℝ) * (2 : ℝ) ^ (M - n) < (p.2 : ℝ) + 1)
  have h4z : p.2 < (q.2 + 1) * (2 : ℤ) ^ (M - n) := by
    exact_mod_cast (by linarith : (p.2 : ℝ) < ((q.2 : ℝ) + 1) * (2 : ℝ) ^ (M - n))
  exact ⟨by omega, h2z, by omega, h4z⟩

/-- Two dyadic squares share a non-degenerate vertical or horizontal boundary segment. -/
@[expose] public def edgeTouch (q₁ q₂ : ℕ × ℤ × ℤ) : Prop :=
  ((((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.1 : ℝ) * dyadicSide q₂.1 ∨
    ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 = (q₁.2.1 : ℝ) * dyadicSide q₁.1) ∧
    max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) <
    min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
      (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1)) ∨
  ((((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.2 : ℝ) * dyadicSide q₂.1 ∨
    ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1 = (q₁.2.2 : ℝ) * dyadicSide q₁.1) ∧
    max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) <
    min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
      (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1))

public lemma edgeTouch_symm {q₁ q₂ : ℕ × ℤ × ℤ} (h : edgeTouch q₁ q₂) :
    edgeTouch q₂ q₁ := by
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact Or.inl ⟨hx.symm, by rwa [max_comm, min_comm]⟩
  · exact Or.inr ⟨hy.symm, by rwa [max_comm, min_comm]⟩

private lemma mid_mem_inter {a₁ b₁ a₂ b₂ : ℝ} (h : max a₁ a₂ < min b₁ b₂) :
    a₁ < (max a₁ a₂ + min b₁ b₂) / 2 ∧ (max a₁ a₂ + min b₁ b₂) / 2 < b₁ ∧
    a₂ < (max a₁ a₂ + min b₁ b₂) / 2 ∧ (max a₁ a₂ + min b₁ b₂) / 2 < b₂ := by
  have h1 : a₁ ≤ max a₁ a₂ := le_max_left a₁ a₂
  have h2 : a₂ ≤ max a₁ a₂ := le_max_right a₁ a₂
  have h3 : min b₁ b₂ ≤ b₁ := min_le_left b₁ b₂
  have h4 : min b₁ b₂ ≤ b₂ := min_le_right b₁ b₂
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

public lemma sqTouch_of_edgeTouch {q₁ q₂ : ℕ × ℤ × ℤ} (h : edgeTouch q₁ q₂) :
    sqTouch q₁ q₂ := by
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨hy1, hy2, hy3, hy4⟩ := mid_mem_inter hy
    let y := (max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) +
      min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1)) / 2
    rcases hx with hxeq | hxeq
    · refine ⟨⟨((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1, y⟩,
        ⟨by nlinarith [dyadicSide_pos q₁.1], le_rfl, hy1.le, hy2.le⟩,
        ⟨hxeq.symm.le, by rw [hxeq]; nlinarith [dyadicSide_pos q₂.1], hy3.le, hy4.le⟩⟩
    · refine ⟨⟨(q₁.2.1 : ℝ) * dyadicSide q₁.1, y⟩,
        ⟨le_rfl, by nlinarith [dyadicSide_pos q₁.1], hy1.le, hy2.le⟩,
        ⟨by rw [← hxeq]; nlinarith [dyadicSide_pos q₂.1], hxeq.symm.le, hy3.le, hy4.le⟩⟩
  · obtain ⟨hx1, hx2, hx3, hx4⟩ := mid_mem_inter hx
    let x := (max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) +
      min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1)) / 2
    rcases hy with hyeq | hyeq
    · refine ⟨⟨x, ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1⟩,
        ⟨hx1.le, hx2.le, by nlinarith [dyadicSide_pos q₁.1], le_rfl⟩,
        ⟨hx3.le, hx4.le, hyeq.symm.le, by rw [hyeq]; nlinarith [dyadicSide_pos q₂.1]⟩⟩
    · refine ⟨⟨x, (q₁.2.2 : ℝ) * dyadicSide q₁.1⟩,
        ⟨hx1.le, hx2.le, le_rfl, by nlinarith [dyadicSide_pos q₁.1]⟩,
        ⟨hx3.le, hx4.le, by rw [← hyeq]; nlinarith [dyadicSide_pos q₂.1], hyeq.symm.le⟩⟩

private lemma not_inter_open_of_disjoint {q₁ q₂ : ℕ × ℤ × ℤ}
    (hdisj : Disjoint (dyadicOpenSquare q₁.1 q₁.2) (dyadicOpenSquare q₂.1 q₂.2))
    (hx : max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1))
    (hy : max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1)) : False := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := mid_mem_inter hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := mid_mem_inter hy
  exact Set.disjoint_left.mp hdisj
    (⟨hx1, hx2, hy1, hy2⟩ : (⟨_, _⟩ : ℂ) ∈ dyadicOpenSquare q₁.1 q₁.2)
    (⟨hx3, hx4, hy3, hy4⟩ : (⟨_, _⟩ : ℂ) ∈ dyadicOpenSquare q₂.1 q₂.2)

/-- Two open-disjoint dyadic squares with 4-adjacent level-`M` subcells share an edge. -/
public lemma edgeTouch_of_gridAdj4 {M : ℕ} {q₁ q₂ : ℕ × ℤ × ℤ} (h1 : q₁.1 ≤ M)
    (h2 : q₂.1 ≤ M)
    (hdisj : Disjoint (dyadicOpenSquare q₁.1 q₁.2) (dyadicOpenSquare q₂.1 q₂.2))
    {p₁ p₂ : ℤ × ℤ} (hp₁ : p₁ ∈ gridRefineSquare M q₁.1 q₁.2)
    (hp₂ : p₂ ∈ gridRefineSquare M q₂.1 q₂.2) (hadj : gridAdj4 p₁ p₂) :
    edgeTouch q₁ q₂ := by
  have hdM : 0 < dyadicSide M := dyadicSide_pos M
  have hs1 : dyadicSide q₁.1 = (2 : ℝ) ^ (M - q₁.1) * dyadicSide M := dyadicSide_eq_pow_mul h1
  have hs2 : dyadicSide q₂.1 = (2 : ℝ) ^ (M - q₂.1) * dyadicSide M := dyadicSide_eq_pow_mul h2
  rcases mem_gridRefineSquare_iff.mp hp₁ with ⟨a1, a2, b1, b2⟩
  rcases mem_gridRefineSquare_iff.mp hp₂ with ⟨c1, c2, d1, d2⟩
  have ha1 : (q₁.2.1 : ℝ) * dyadicSide q₁.1 ≤ (p₁.1 : ℝ) * dyadicSide M := by
    rw [hs1]
    have : (q₁.2.1 : ℝ) * (2 : ℝ) ^ (M - q₁.1) ≤ (p₁.1 : ℝ) := by exact_mod_cast a1
    nlinarith
  have ha2 :
      ((p₁.1 : ℝ) + 1) * dyadicSide M ≤ ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 := by
    rw [hs1]
    have : (p₁.1 : ℝ) + 1 ≤ ((q₁.2.1 : ℝ) + 1) * (2 : ℝ) ^ (M - q₁.1) := by
      exact_mod_cast (by omega : p₁.1 + 1 ≤ (q₁.2.1 + 1) * (2 : ℤ) ^ (M - q₁.1))
    nlinarith
  have hb1 : (q₁.2.2 : ℝ) * dyadicSide q₁.1 ≤ (p₁.2 : ℝ) * dyadicSide M := by
    rw [hs1]
    have : (q₁.2.2 : ℝ) * (2 : ℝ) ^ (M - q₁.1) ≤ (p₁.2 : ℝ) := by exact_mod_cast b1
    nlinarith
  have hb2 :
      ((p₁.2 : ℝ) + 1) * dyadicSide M ≤ ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 := by
    rw [hs1]
    have : (p₁.2 : ℝ) + 1 ≤ ((q₁.2.2 : ℝ) + 1) * (2 : ℝ) ^ (M - q₁.1) := by
      exact_mod_cast (by omega : p₁.2 + 1 ≤ (q₁.2.2 + 1) * (2 : ℤ) ^ (M - q₁.1))
    nlinarith
  have hc1 : (q₂.2.1 : ℝ) * dyadicSide q₂.1 ≤ (p₂.1 : ℝ) * dyadicSide M := by
    rw [hs2]
    have : (q₂.2.1 : ℝ) * (2 : ℝ) ^ (M - q₂.1) ≤ (p₂.1 : ℝ) := by exact_mod_cast c1
    nlinarith
  have hc2 :
      ((p₂.1 : ℝ) + 1) * dyadicSide M ≤ ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 := by
    rw [hs2]
    have : (p₂.1 : ℝ) + 1 ≤ ((q₂.2.1 : ℝ) + 1) * (2 : ℝ) ^ (M - q₂.1) := by
      exact_mod_cast (by omega : p₂.1 + 1 ≤ (q₂.2.1 + 1) * (2 : ℤ) ^ (M - q₂.1))
    nlinarith
  have hd1 : (q₂.2.2 : ℝ) * dyadicSide q₂.1 ≤ (p₂.2 : ℝ) * dyadicSide M := by
    rw [hs2]
    have : (q₂.2.2 : ℝ) * (2 : ℝ) ^ (M - q₂.1) ≤ (p₂.2 : ℝ) := by exact_mod_cast d1
    nlinarith
  have hd2 :
      ((p₂.2 : ℝ) + 1) * dyadicSide M ≤ ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1 := by
    rw [hs2]
    have : (p₂.2 : ℝ) + 1 ≤ ((q₂.2.2 : ℝ) + 1) * (2 : ℝ) ^ (M - q₂.1) := by
      exact_mod_cast (by omega : p₂.2 + 1 ≤ (q₂.2.2 + 1) * (2 : ℤ) ^ (M - q₂.1))
    nlinarith
  have hs1p : 0 < dyadicSide q₁.1 := dyadicSide_pos q₁.1
  have hs2p : 0 < dyadicSide q₂.1 := dyadicSide_pos q₂.1
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    have hpy : p₁.2 = p₂.2 := hy
    have hy_lt : max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) <
        min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
          (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1) := by
      rw [hpy] at hb1 hb2
      exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
    refine ⟨?_, hy_lt⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hx with h | h
    · right
      have hp12 : ((p₂.1 : ℝ) + 1) * dyadicSide M = (p₁.1 : ℝ) * dyadicSide M := by
        have : (p₂.1 : ℝ) + 1 = (p₁.1 : ℝ) := by
          exact_mod_cast (by omega : p₂.1 + 1 = p₁.1)
        rw [this]
      have hle :
          ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 ≤ (q₁.2.1 : ℝ) * dyadicSide q₁.1 := by
        by_contra hgt; push Not at hgt
        exact not_inter_open_of_disjoint hdisj
          (lt_min (max_lt (by linarith) (by linarith)) (max_lt hgt (by linarith))) hy_lt
      linarith
    · left
      have hp12 : ((p₁.1 : ℝ) + 1) * dyadicSide M = (p₂.1 : ℝ) * dyadicSide M := by
        have : (p₁.1 : ℝ) + 1 = (p₂.1 : ℝ) := by
          exact_mod_cast (by omega : p₁.1 + 1 = p₂.1)
        rw [this]
      have hle :
          ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 ≤ (q₂.2.1 : ℝ) * dyadicSide q₂.1 := by
        by_contra hgt; push Not at hgt
        exact not_inter_open_of_disjoint hdisj
          (lt_min (max_lt (by linarith) hgt) (max_lt (by linarith) (by linarith))) hy_lt
      linarith
  · right
    have hpx : p₁.1 = p₂.1 := hx
    have hx_lt : max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) <
        min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
          (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1) := by
      rw [hpx] at ha1 ha2
      exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
    refine ⟨?_, hx_lt⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy with h | h
    · right
      have hp12 : ((p₂.2 : ℝ) + 1) * dyadicSide M = (p₁.2 : ℝ) * dyadicSide M := by
        have : (p₂.2 : ℝ) + 1 = (p₁.2 : ℝ) := by
          exact_mod_cast (by omega : p₂.2 + 1 = p₁.2)
        rw [this]
      have hle :
          ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1 ≤ (q₁.2.2 : ℝ) * dyadicSide q₁.1 := by
        by_contra hgt; push Not at hgt
        exact not_inter_open_of_disjoint hdisj hx_lt
          (lt_min (max_lt (by linarith) (by linarith)) (max_lt hgt (by linarith)))
      linarith
    · left
      have hp12 : ((p₁.2 : ℝ) + 1) * dyadicSide M = (p₂.2 : ℝ) * dyadicSide M := by
        have : (p₁.2 : ℝ) + 1 = (p₂.2 : ℝ) := by
          exact_mod_cast (by omega : p₁.2 + 1 = p₂.2)
        rw [this]
      have hle :
          ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 ≤ (q₂.2.2 : ℝ) * dyadicSide q₂.1 := by
        by_contra hgt; push Not at hgt
        exact not_inter_open_of_disjoint hdisj hx_lt
          (lt_min (max_lt (by linarith) hgt) (max_lt (by linarith) (by linarith)))
      linarith

/-- Any `W_m`-square touching `closedBall 0 r` (`r < 1`) lies inside
`closedBall 0 ((r + 1) / 2)`. -/
public lemma norm_le_mid_of_inter_closedBall {m : ℕ} {q : ℕ × ℤ × ℤ}
    (hq : IsWhitneySub m q.1 q.2) {r : ℝ} (hr1 : r < 1)
    {z₀ : ℂ} (hz₀q : z₀ ∈ dyadicSquare q.1 q.2) (hz₀r : ‖z₀‖ ≤ r)
    {z : ℂ} (hzq : z ∈ dyadicSquare q.1 q.2) : ‖z‖ ≤ (r + 1) / 2 := by
  have hb := (isWhitneySub_bounds hq hz₀q).1
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hs_le : 7 * dyadicSide q.1 ≤ 1 - ‖z₀‖ := by nlinarith [dyadicSide_pos q.1]
  have hdist : ‖z - z₀‖ ≤ (3 / 2 : ℝ) * dyadicSide q.1 :=
    dist_le_of_mem_dyadicSquare hzq hz₀q
  have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
    have := norm_add_le z₀ (z - z₀); rwa [add_sub_cancel] at this
  nlinarith [norm_nonneg z₀]

/-- Every dyadic square is contained in the closure of its open square. -/
private lemma dyadicSquare_subset_closure_open' (n : ℕ) (p : ℤ × ℤ) :
    dyadicSquare n p ⊆ closure (dyadicOpenSquare n p) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  set c := dyadicCenter n p
  have hc := dyadicCenter_mem_openSquare n p
  let t : ℝ := min (1 / 2) (ε / (2 * (‖c - z‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w : ℂ := ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * c
  refine ⟨w, ⟨by simp [w]; nlinarith [hz.1, hc.1],
    by simp [w]; nlinarith [hz.2.1, hc.2.1],
    by simp [w]; nlinarith [hz.2.2.1, hc.2.2.1],
    by simp [w]; nlinarith [hz.2.2.2, hc.2.2.2]⟩, ?_⟩
  have hdiff : z - w = -(t : ℂ) * (c - z) := by dsimp [w]; push_cast; ring
  rw [dist_eq_norm, hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht0]
  have hpos : 0 < ‖c - z‖ + 1 := by positivity
  calc t * ‖c - z‖ ≤ (ε / (2 * (‖c - z‖ + 1))) * ‖c - z‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ = (ε / 2) * (‖c - z‖ / (‖c - z‖ + 1)) := by field_simp
    _ ≤ (ε / 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) (by linarith)
    _ < ε := by linarith

/-- If an open set `B` is contained in `dyadicSquare q₁ ∪ dyadicSquare q₂`, and `q'` is a
`W_m`-square distinct from both `q₁` and `q₂`, then `B` is disjoint from `dyadicSquare q'`. -/
private lemma disjoint_open_of_subset_two_squares {m : ℕ} {q₁ q₂ q' : ℕ × ℤ × ℤ}
    (hq₁ : IsWhitneySub m q₁.1 q₁.2) (hq₂ : IsWhitneySub m q₂.1 q₂.2)
    (hq' : IsWhitneySub m q'.1 q'.2) (hne1 : q' ≠ q₁) (hne2 : q' ≠ q₂)
    {B : Set ℂ} (hBopen : IsOpen B)
    (hBsub : B ⊆ dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2) :
    Disjoint B (dyadicSquare q'.1 q'.2) := by
  rw [Set.disjoint_left]
  intro z hzB hzq'
  obtain ⟨u, huB, huq'⟩ :=
    mem_closure_iff.mp (dyadicSquare_subset_closure_open' q'.1 q'.2 hzq') B hBopen hzB
  rcases hBsub huB with hu1 | hu2
  · obtain ⟨v, hvq', hv1⟩ :=
      mem_closure_iff.mp (dyadicSquare_subset_closure_open' q₁.1 q₁.2 hu1)
        _ (isOpen_dyadicOpenSquare q'.1 q'.2) huq'
    exact Set.disjoint_left.mp (isWhitneySub_disjoint_open hq' hq₁ hne1) hvq' hv1
  · obtain ⟨v, hvq', hv2⟩ :=
      mem_closure_iff.mp (dyadicSquare_subset_closure_open' q₂.1 q₂.2 hu2)
        _ (isOpen_dyadicOpenSquare q'.1 q'.2) huq'
    exact Set.disjoint_left.mp (isWhitneySub_disjoint_open hq' hq₂ hne2) hvq' hv2

/-! ### Section 2: Collar Localization via Core + Straight-Bridge Escape -/

/-- Distance bound for the 2-ring collar `C_raw = T8 ∪ R1 ∪ R2`: every point of every
`w ∈ C_raw` is within `(9 / 2) * dyadicSide w.1` of `⋃ q' ∈ T, dyadicSquare q'.1 q'.2`. -/
public lemma dist_le_nine_halves_of_mem_collarRaw {m : ℕ}
    {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    {w : ℕ × ℤ × ℤ} (hw : w ∈ subdiv8 T ∪ R1 ∪ R2)
    {z : ℂ} (hz : z ∈ dyadicSquare w.1 w.2) :
    ∃ q' ∈ T, ∃ z₀ ∈ dyadicSquare q'.1 q'.2,
      ‖z - z₀‖ ≤ (9 / 2 : ℝ) * dyadicSide w.1 := by
  rcases Finset.mem_union.mp hw with hw1 | hw2
  · rcases Finset.mem_union.mp hw1 with hwT | hwR1
    · rcases Finset.mem_biUnion.mp hwT with ⟨q', hq'T, hwq'⟩
      exact ⟨q', hq'T, z, dyadicSquare_subset_parent8 hwq' hz, by
        rw [sub_self, norm_zero]; positivity [dyadicSide_pos w.1]⟩
    · obtain ⟨w₀, hw₀T, ⟨z₀, hz₀w, hz₀w₀⟩⟩ := hR1_t w hwR1
      rcases Finset.mem_biUnion.mp hw₀T with ⟨q', hq'T, hw₀q'⟩
      refine ⟨q', hq'T, z₀, dyadicSquare_subset_parent8 hw₀q' hz₀w₀, ?_⟩
      linarith [dist_le_of_mem_dyadicSquare hz hz₀w, dyadicSide_pos w.1]
  · obtain ⟨w₁, hw₁R1, ⟨z₁, hz₁w, hz₁w₁⟩⟩ := hR2_t w hw2
    obtain ⟨w₀, hw₀T, ⟨z₀, hz₀w₁, hz₀w₀⟩⟩ := hR1_t w₁ hw₁R1
    rcases Finset.mem_biUnion.mp hw₀T with ⟨q', hq'T, hw₀q'⟩
    refine ⟨q', hq'T, z₀, dyadicSquare_subset_parent8 hw₀q' hz₀w₀, ?_⟩
    have hw_sub := isWhitneySub_of_mem_subdiv8 hW (hR2 hw2)
    have hw₁_sub := isWhitneySub_of_mem_subdiv8 hW (hR1 hw₁R1)
    have hadj := isWhitneySub_adj_level hw_sub hw₁_sub ⟨z₁, hz₁w, hz₁w₁⟩
    have hs1_le : dyadicSide w₁.1 ≤ 2 * dyadicSide w.1 := by
      rcases le_total w.1 w₁.1 with h | h
      · linarith [dyadicSide_anti h, dyadicSide_pos w.1]
      · rcases eq_or_lt_of_le h with heq | hlt
        · rw [heq]; linarith [dyadicSide_pos w.1]
        · have : w.1 = w₁.1 + 1 := by omega
          rw [this, dyadicSide_succ]; linarith [dyadicSide_pos w₁.1]
    have hd1 := dist_le_of_mem_dyadicSquare hz hz₁w
    have hd2 := dist_le_of_mem_dyadicSquare hz₁w₁ hz₀w₁
    have htri : ‖z - z₀‖ ≤ ‖z - z₁‖ + ‖z₁ - z₀‖ := by
      have := norm_add_le (z - z₁) (z₁ - z₀); rwa [sub_add_sub_cancel] at this
    nlinarith

/-- Any `w` lying strictly inside an open rectangle
`(x_lo, x_hi) × (y_lo, y_hi) ⊆ dyadicSquare q₁ ∪ dyadicSquare q₂`
(`q₁, q₂ ∈ W_all \ T`) with margin `≥ 5 * dyadicSide w.1` cannot belong to `C_raw`. -/
private lemma not_mem_collarRaw_of_openRect {m : ℕ}
    {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hTW : T ⊆ W_all)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ W_all) (hq₂W : q₂ ∈ W_all)
    (hq₁T : q₁ ∉ T) (hq₂T : q₂ ∉ T)
    (x_lo x_hi y_lo y_hi : ℝ)
    (hBsub : {z : ℂ | x_lo < z.re ∧ z.re < x_hi ∧ y_lo < z.im ∧ z.im < y_hi} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2)
    {w : ℕ × ℤ × ℤ}
    (hx1 : x_lo + 5 * dyadicSide w.1 ≤ (w.2.1 : ℝ) * dyadicSide w.1)
    (hx2 : ((w.2.1 : ℝ) + 1) * dyadicSide w.1 + 5 * dyadicSide w.1 ≤ x_hi)
    (hy1 : y_lo + 5 * dyadicSide w.1 ≤ (w.2.2 : ℝ) * dyadicSide w.1)
    (hy2 : ((w.2.2 : ℝ) + 1) * dyadicSide w.1 + 5 * dyadicSide w.1 ≤ y_hi) :
    w ∉ subdiv8 T ∪ R1 ∪ R2 := by
  intro hw
  set z := dyadicCenter w.1 w.2
  have hz : z ∈ dyadicSquare w.1 w.2 := dyadicCenter_mem_square w.1 w.2
  obtain ⟨q', hq'T, z₀, hz₀q', hdist⟩ :=
    dist_le_nine_halves_of_mem_collarRaw hW hR1 hR2 hR1_t hR2_t hw hz
  have hBopen : IsOpen {z : ℂ | x_lo < z.re ∧ z.re < x_hi ∧ y_lo < z.im ∧ z.im < y_hi} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hdisj := disjoint_open_of_subset_two_squares (hW q₁ hq₁W) (hW q₂ hq₂W)
    (hW q' (hTW hq'T)) (fun h ↦ hq₁T (h ▸ hq'T)) (fun h ↦ hq₂T (h ▸ hq'T)) hBopen hBsub
  have hz₀_not_B := Set.disjoint_right.mp hdisj hz₀q'
  have hre0 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
    simpa using Complex.abs_re_le_norm (z - z₀)
  have him0 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
    simpa using Complex.abs_im_le_norm (z - z₀)
  have hre : |z.re - z₀.re| ≤ (9 / 2 : ℝ) * dyadicSide w.1 := hre0.trans hdist
  have him : |z.im - z₀.im| ≤ (9 / 2 : ℝ) * dyadicSide w.1 := him0.trans hdist
  rw [abs_le] at hre him
  have hd : 0 < dyadicSide w.1 := dyadicSide_pos w.1
  have hzre : z.re = ((w.2.1 : ℝ) + 1 / 2) * dyadicSide w.1 := rfl
  have hzim : z.im = ((w.2.2 : ℝ) + 1 / 2) * dyadicSide w.1 := rfl
  exact hz₀_not_B ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma mem_subdiv8Square_of_offset (q : ℕ × ℤ × ℤ) {a b : ℤ}
    (ha1 : 0 ≤ a) (ha2 : a < 256) (hb1 : 0 ≤ b) (hb2 : b < 256) :
    (q.1 + 8, (256 * q.2.1 + a, 256 * q.2.2 + b)) ∈ subdiv8Square q := by
  simp only [mem_subdiv8Square_coords]
  exact ⟨trivial, by omega, by omega, by omega, by omega⟩

private lemma mem_gridRefineSquare_mul (M₀ n : ℕ) (u : ℤ × ℤ) :
    (u.1 * (2 : ℤ) ^ (M₀ - n), u.2 * (2 : ℤ) ^ (M₀ - n)) ∈ gridRefineSquare M₀ n u := by
  have hL : (1 : ℤ) ≤ (2 : ℤ) ^ (M₀ - n) := one_le_pow₀ (by norm_num)
  exact mem_gridRefineSquare_iff.mpr ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩

private lemma mem_gridRefineSquare_east (M₀ n : ℕ) (u : ℤ × ℤ) :
    ((u.1 + 1) * (2 : ℤ) ^ (M₀ - n) - 1, u.2 * (2 : ℤ) ^ (M₀ - n)) ∈
      gridRefineSquare M₀ n u := by
  have hL : (1 : ℤ) ≤ (2 : ℤ) ^ (M₀ - n) := one_le_pow₀ (by norm_num)
  exact mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by omega, le_rfl, by nlinarith⟩

private lemma mem_gridRefineSquare_north (M₀ n : ℕ) (u : ℤ × ℤ) :
    (u.1 * (2 : ℤ) ^ (M₀ - n), (u.2 + 1) * (2 : ℤ) ^ (M₀ - n) - 1) ∈
      gridRefineSquare M₀ n u := by
  have hL : (1 : ℤ) ≤ (2 : ℤ) ^ (M₀ - n) := one_le_pow₀ (by norm_num)
  exact mem_gridRefineSquare_iff.mpr ⟨le_rfl, by nlinarith, by nlinarith, by omega⟩

/-- Canonical level-`M₀` cell inside the center `W8`-subcell `(128, 128)` of `q`. -/
@[expose] public def coreCell (M₀ : ℕ) (q : ℕ × ℤ × ℤ) : ℤ × ℤ :=
  ((256 * q.2.1 + 128) * (2 : ℤ) ^ (M₀ - (q.1 + 8)),
   (256 * q.2.2 + 128) * (2 : ℤ) ^ (M₀ - (q.1 + 8)))

public lemma coreCell_mem_subdiv8 (M₀ : ℕ) (q : ℕ × ℤ × ℤ) :
    coreCell M₀ q ∈ gridRefineSquare M₀ (q.1 + 8) (256 * q.2.1 + 128, 256 * q.2.2 + 128) :=
  mem_gridRefineSquare_mul M₀ (q.1 + 8) (256 * q.2.1 + 128, 256 * q.2.2 + 128)

public lemma coreCell_mem_square {M₀ : ℕ} {q : ℕ × ℤ × ℤ} (hqM : q.1 + 8 ≤ M₀) :
    coreCell M₀ q ∈ gridRefineSquare M₀ q.1 q.2 := by
  have hsub := mem_gridRefineSquare_iff_parent.mp (coreCell_mem_subdiv8 M₀ q)
  have hpar : dyadicParent^[8] (256 * q.2.1 + 128, 256 * q.2.2 + 128) = q.2 := by
    rw [dyadicParent_iter_eq_iff]; norm_num; omega
  have hadd : 8 + (M₀ - (q.1 + 8)) = M₀ - q.1 := by omega
  rw [mem_gridRefineSquare_iff_parent, ← hadd, Function.iterate_add_apply, hsub, hpar]

/-- Two 4-adjacent level-`n` cells have 4-adjacent level-`M₀` subcells. -/
private lemma refine_adj4_pair {M₀ n : ℕ} {u₁ u₂ : ℤ × ℤ} (hadj : gridAdj4 u₁ u₂) :
    ∃ a ∈ gridRefineSquare M₀ n u₁,
      ∃ b ∈ gridRefineSquare M₀ n u₂, gridAdj4 a b := by
  set L : ℤ := (2 : ℤ) ^ (M₀ - n)
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with h | h
    · refine ⟨(u₁.1 * L, u₁.2 * L), mem_gridRefineSquare_mul M₀ n u₁,
        (u₁.1 * L - 1, u₁.2 * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inl ⟨by simp, rfl⟩⟩
    · refine ⟨((u₁.1 + 1) * L - 1, u₁.2 * L), mem_gridRefineSquare_east M₀ n u₁,
        ((u₁.1 + 1) * L, u₁.2 * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inl ⟨by simp, rfl⟩⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · refine ⟨(u₁.1 * L, u₁.2 * L), mem_gridRefineSquare_mul M₀ n u₁,
        (u₁.1 * L, u₁.2 * L - 1),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inr ⟨rfl, by simp⟩⟩
    · refine ⟨(u₁.1 * L, (u₁.2 + 1) * L - 1), mem_gridRefineSquare_north M₀ n u₁,
        (u₁.1 * L, (u₁.2 + 1) * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inr ⟨rfl, by simp⟩⟩

/-- Any level-`M₀` subcell of a `W8`-square `w ∈ subdiv8 W_all \ C_raw` avoids
`gridRefine M₀ C_raw`. -/
public lemma not_mem_gridRefine_of_subdiv8 {m M₀ : ℕ} {W_all C_raw : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hC_sub : C_raw ⊆ subdiv8 W_all)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀) {w : ℕ × ℤ × ℤ} (hwW : w ∈ subdiv8 W_all)
    (hwC : w ∉ C_raw) {x : ℤ × ℤ} (hxw : x ∈ gridRefineSquare M₀ w.1 w.2) :
    x ∉ gridRefine M₀ C_raw := by
  intro hxC
  rcases Finset.mem_biUnion.mp hxC with ⟨w', hw'C, hxw'⟩
  have hw_sub := isWhitneySub_of_mem_subdiv8 hW hwW
  have hw'_sub := isWhitneySub_of_mem_subdiv8 hW (hC_sub hw'C)
  have hwM : w.1 ≤ M₀ := by
    rcases Finset.mem_biUnion.mp hwW with ⟨q, hqW, hwq⟩
    have := (mem_subdiv8Square_iff.mp hwq).1; have := hM q hqW; omega
  have hw'M : w'.1 ≤ M₀ := by
    rcases Finset.mem_biUnion.mp (hC_sub hw'C) with ⟨q', hq'W, hw'q'⟩
    have := (mem_subdiv8Square_iff.mp hw'q').1; have := hM q' hq'W; omega
  have hc : dyadicCenter M₀ x ∈ dyadicOpenSquare M₀ x := dyadicCenter_mem_openSquare M₀ x
  have h1 : dyadicCenter M₀ x ∈ dyadicOpenSquare w.1 w.2 := by
    have heq : w.1 + (M₀ - w.1) = M₀ := by omega
    exact mem_gridRefineSquare_iff_parent.mp hxw ▸
      dyadicOpenSquare_subset_anc w.1 (M₀ - w.1) x (heq.symm ▸ hc)
  have h2 : dyadicCenter M₀ x ∈ dyadicOpenSquare w'.1 w'.2 := by
    have heq : w'.1 + (M₀ - w'.1) = M₀ := by omega
    exact mem_gridRefineSquare_iff_parent.mp hxw' ▸
      dyadicOpenSquare_subset_anc w'.1 (M₀ - w'.1) x (heq.symm ▸ hc)
  have heq_w : w = w' := by
    by_contra hne
    exact Set.disjoint_left.mp (isWhitneySub_disjoint_open hw_sub hw'_sub hne) h1 h2
  exact hwC (heq_w ▸ hw'C)

/-- Lift a `GridPath4` of `W8`-subcells inside `subdiv8Square q` (avoiding `C_raw`) to a
level-`M₀` `GridPath4` avoiding `gridRefine M₀ C_raw`. -/
public lemma lift_subdiv8_path4 {m M₀ : ℕ} {W_all C_raw : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hC_sub : C_raw ⊆ subdiv8 W_all)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀) {q : ℕ × ℤ × ℤ} (hqW : q ∈ W_all)
    {a b : ℤ × ℤ} (ha_ok : (q.1 + 8, a) ∈ subdiv8Square q ∧ (q.1 + 8, a) ∉ C_raw)
    (hpath : GridPath4 (fun u ↦ (q.1 + 8, u) ∈ subdiv8Square q ∧ (q.1 + 8, u) ∉ C_raw) a b)
    {pa pb : ℤ × ℤ} (hpa : pa ∈ gridRefineSquare M₀ (q.1 + 8) a)
    (hpb : pb ∈ gridRefineSquare M₀ (q.1 + 8) b) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ C_raw) pa pb := by
  have lift_in : ∀ {u : ℤ × ℤ} {x y : ℤ × ℤ},
      (q.1 + 8, u) ∈ subdiv8Square q → (q.1 + 8, u) ∉ C_raw →
      x ∈ gridRefineSquare M₀ (q.1 + 8) u → y ∈ gridRefineSquare M₀ (q.1 + 8) u →
      GridPath4 (fun z ↦ z ∉ gridRefine M₀ C_raw) x y := fun huq huC hx hy ↦
    gridPath4_mono (fun z hz ↦ not_mem_gridRefine_of_subdiv8 hW hC_sub hM
      (Finset.mem_biUnion.mpr ⟨q, hqW, huq⟩) huC hz) (gridRefineSquare_path4 hx hy)
  induction hpath generalizing pb with
  | refl => exact lift_in ha_ok.1 ha_ok.2 hpa hpb
  | tail _ hstep ih =>
    obtain ⟨x, hx, y, hy, hxy⟩ := refine_adj4_pair (M₀ := M₀) (n := q.1 + 8) hstep.2.2
    have hx_nc : x ∉ gridRefine M₀ C_raw := not_mem_gridRefine_of_subdiv8 hW hC_sub hM
      (Finset.mem_biUnion.mpr ⟨q, hqW, hstep.1.1⟩) hstep.1.2 hx
    have hy_nc : y ∉ gridRefine M₀ C_raw := not_mem_gridRefine_of_subdiv8 hW hC_sub hM
      (Finset.mem_biUnion.mpr ⟨q, hqW, hstep.2.1.1⟩) hstep.2.1.2 hy
    exact ((ih hx).trans (gridPath4_step hx_nc hy_nc hxy)).trans
      (lift_in hstep.2.1.1 hstep.2.1.2 hy hpb)

/-- Every `W8`-subcell in the inner box `[5, 250]²` of `q ∈ W_all \ T` avoids `C_raw`. -/
public lemma coreBox_not_mem_collarRaw {m : ℕ} {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hTW : T ⊆ W_all)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    {q : ℕ × ℤ × ℤ} (hqW : q ∈ W_all) (hqT : q ∉ T) {a b : ℤ}
    (ha1 : 5 ≤ a) (ha2 : a ≤ 250) (hb1 : 5 ≤ b) (hb2 : b ≤ 250) :
    (q.1 + 8, (256 * q.2.1 + a, 256 * q.2.2 + b)) ∉ subdiv8 T ∪ R1 ∪ R2 := by
  have hs : dyadicSide q.1 = 256 * dyadicSide (q.1 + 8) := by
    have := dyadicSide_eq_pow_mul (Nat.le_add_right q.1 8)
    rw [Nat.add_sub_cancel_left] at this; norm_num at this; exact this
  have hd : 0 < dyadicSide (q.1 + 8) := dyadicSide_pos (q.1 + 8)
  refine not_mem_collarRaw_of_openRect hW hTW hR1 hR2 hR1_t hR2_t hqW hqW hqT hqT
    ((q.2.1 : ℝ) * dyadicSide q.1) (((q.2.1 : ℝ) + 1) * dyadicSide q.1)
    ((q.2.2 : ℝ) * dyadicSide q.1) (((q.2.2 : ℝ) + 1) * dyadicSide q.1) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact Or.inl ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  · dsimp only; rw [hs]; push_cast
    have ha1' : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    nlinarith
  · dsimp only; rw [hs]; push_cast
    have ha2' : (a : ℝ) ≤ 250 := by exact_mod_cast ha2
    nlinarith
  · dsimp only; rw [hs]; push_cast
    have hb1' : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    nlinarith
  · dsimp only; rw [hs]; push_cast
    have hb2' : (b : ℝ) ≤ 250 := by exact_mod_cast hb2
    nlinarith

/-- Any two `W8`-cells in `[5, 250]²` inside `q ∈ W_all \ T` connect by a level-`M₀` 4-path
avoiding `gridRefine M₀ C_raw`. -/
public lemma coreBox_path4 {m M₀ : ℕ} {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hTW : T ⊆ W_all)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀)
    {q : ℕ × ℤ × ℤ} (hqW : q ∈ W_all) (hqT : q ∉ T) {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : 5 ≤ a₁ ∧ a₁ ≤ 250) (hb₁ : 5 ≤ b₁ ∧ b₁ ≤ 250)
    (ha₂ : 5 ≤ a₂ ∧ a₂ ≤ 250) (hb₂ : 5 ≤ b₂ ∧ b₂ ≤ 250)
    {p₁ p₂ : ℤ × ℤ}
    (hp₁ : p₁ ∈ gridRefineSquare M₀ (q.1 + 8) (256 * q.2.1 + a₁, 256 * q.2.2 + b₁))
    (hp₂ : p₂ ∈ gridRefineSquare M₀ (q.1 + 8) (256 * q.2.1 + a₂, 256 * q.2.2 + b₂)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2)) p₁ p₂ := by
  have hC_sub : subdiv8 T ∪ R1 ∪ R2 ⊆ subdiv8 W_all :=
    Finset.union_subset (Finset.union_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ hTW) hR1) hR2
  have hok : ∀ a b : ℤ, 5 ≤ a → a ≤ 250 → 5 ≤ b → b ≤ 250 →
      (q.1 + 8, (256 * q.2.1 + a, 256 * q.2.2 + b)) ∈ subdiv8Square q ∧
      (q.1 + 8, (256 * q.2.1 + a, 256 * q.2.2 + b)) ∉ subdiv8 T ∪ R1 ∪ R2 :=
    fun a b h1 h2 h3 h4 ↦
      ⟨mem_subdiv8Square_of_offset q (by omega) (by omega) (by omega) (by omega),
        coreBox_not_mem_collarRaw hW hTW hR1 hR2 hR1_t hR2_t hqW hqT h1 h2 h3 h4⟩
  set u₁ : ℤ × ℤ := (256 * q.2.1 + a₁, 256 * q.2.2 + b₁)
  set um : ℤ × ℤ := (256 * q.2.1 + a₂, 256 * q.2.2 + b₁)
  set u₂ : ℤ × ℤ := (256 * q.2.1 + a₂, 256 * q.2.2 + b₂)
  have hpath1 : GridPath4 (fun u ↦ (q.1 + 8, u) ∈ subdiv8Square q ∧
      (q.1 + 8, u) ∉ subdiv8 T ∪ R1 ∪ R2) u₁ um := by
    by_cases h : a₁ ≤ a₂
    · let d : ℕ := (a₂ - a₁).toNat
      have hd : u₁.1 + (d : ℤ) = um.1 := by dsimp [u₁, um, d]; omega
      have hgoal : (u₁.1 + (d : ℤ), u₁.2) = um := Prod.ext hd rfl
      rw [← hgoal]
      exact gridPath4_east u₁.1 u₁.2 d fun k hk ↦ by
        have heq : (u₁.1 + (k : ℤ), u₁.2) =
            (256 * q.2.1 + (a₁ + k), 256 * q.2.2 + b₁) := by dsimp [u₁]; ext <;> omega
        rw [heq]; exact hok (a₁ + k) b₁ (by omega) (by omega) hb₁.1 hb₁.2
    · let d : ℕ := (a₁ - a₂).toNat
      have hd : u₁.1 - (d : ℤ) = um.1 := by dsimp [u₁, um, d]; omega
      have hgoal : (u₁.1 - (d : ℤ), u₁.2) = um := Prod.ext hd rfl
      rw [← hgoal]
      exact gridPath4_west u₁.1 u₁.2 d fun k hk ↦ by
        have heq : (u₁.1 - (k : ℤ), u₁.2) =
            (256 * q.2.1 + (a₁ - k), 256 * q.2.2 + b₁) := by dsimp [u₁]; ext <;> omega
        rw [heq]; exact hok (a₁ - k) b₁ (by omega) (by omega) hb₁.1 hb₁.2
  have hpath2 : GridPath4 (fun u ↦ (q.1 + 8, u) ∈ subdiv8Square q ∧
      (q.1 + 8, u) ∉ subdiv8 T ∪ R1 ∪ R2) um u₂ := by
    by_cases h : b₁ ≤ b₂
    · let d : ℕ := (b₂ - b₁).toNat
      have hd : um.2 + (d : ℤ) = u₂.2 := by dsimp [um, u₂, d]; omega
      have hgoal : (um.1, um.2 + (d : ℤ)) = u₂ := Prod.ext rfl hd
      rw [← hgoal]
      exact gridPath4_north um.1 um.2 d fun k hk ↦ by
        have heq : (um.1, um.2 + (k : ℤ)) =
            (256 * q.2.1 + a₂, 256 * q.2.2 + (b₁ + k)) := by dsimp [um]; ext <;> omega
        rw [heq]; exact hok a₂ (b₁ + k) ha₂.1 ha₂.2 (by omega) (by omega)
    · let d : ℕ := (b₁ - b₂).toNat
      have hd : um.2 - (d : ℤ) = u₂.2 := by dsimp [um, u₂, d]; omega
      have hgoal : (um.1, um.2 - (d : ℤ)) = u₂ := Prod.ext rfl hd
      rw [← hgoal]
      exact gridPath4_south um.1 um.2 d fun k hk ↦ by
        have heq : (um.1, um.2 - (k : ℤ)) =
            (256 * q.2.1 + a₂, 256 * q.2.2 + (b₁ - k)) := by dsimp [um]; ext <;> omega
        rw [heq]; exact hok a₂ (b₁ - k) ha₂.1 ha₂.2 (by omega) (by omega)
  exact lift_subdiv8_path4 hW hC_sub hM hqW (hok a₁ b₁ ha₁.1 ha₁.2 hb₁.1 hb₁.2)
    (hpath1.trans hpath2) hp₁ hp₂

/-- Lift a horizontal eastbound run of `W8`-cells in `subdiv8Square q` avoiding `C_raw` to a
level-`M₀` 4-path. -/
private lemma lift_east_run {m M₀ : ℕ} {W_all C_raw : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hC_sub : C_raw ⊆ subdiv8 W_all)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀) {q : ℕ × ℤ × ℤ} (hqW : q ∈ W_all)
    {y₀ a₀ a₁ : ℤ} (ha : a₀ ≤ a₁)
    (hok : ∀ a : ℤ, a₀ ≤ a → a ≤ a₁ →
      (q.1 + 8, (256 * q.2.1 + a, y₀)) ∈ subdiv8Square q ∧
      (q.1 + 8, (256 * q.2.1 + a, y₀)) ∉ C_raw)
    {p₁ p₂ : ℤ × ℤ}
    (hp₁ : p₁ ∈ gridRefineSquare M₀ (q.1 + 8) (256 * q.2.1 + a₀, y₀))
    (hp₂ : p₂ ∈ gridRefineSquare M₀ (q.1 + 8) (256 * q.2.1 + a₁, y₀)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ C_raw) p₁ p₂ := by
  let d : ℕ := (a₁ - a₀).toNat
  have hpth : GridPath4 (fun u ↦ (q.1 + 8, u) ∈ subdiv8Square q ∧ (q.1 + 8, u) ∉ C_raw)
      (256 * q.2.1 + a₀, y₀) (256 * q.2.1 + a₀ + d, y₀) :=
    gridPath4_east (256 * q.2.1 + a₀) y₀ d fun k hk ↦ by
      have heq' : (256 * q.2.1 + a₀ + (k : ℤ), y₀) = (256 * q.2.1 + (a₀ + k), y₀) := by
        ext <;> omega
      rw [heq']; exact hok (a₀ + k) (by omega) (by omega)
  have heq_end : (256 * q.2.1 + a₀ + (d : ℤ), y₀) = (256 * q.2.1 + a₁, y₀) := by
    dsimp [d]; ext <;> omega
  rw [heq_end] at hpth
  exact lift_subdiv8_path4 hW hC_sub hM hqW (hok a₀ le_rfl ha) hpth hp₁ hp₂

private lemma dyadicSide_eq_256 (k : ℕ) : dyadicSide k = 256 * dyadicSide (k + 8) := by
  have := dyadicSide_eq_pow_mul (Nat.le_add_right k 8)
  rw [Nat.add_sub_cancel_left] at this; norm_num at this; exact this

private structure BridgeCtx (m M₀ : ℕ) where
  W_all : Finset (ℕ × ℤ × ℤ)
  T : Finset (ℕ × ℤ × ℤ)
  R1 : Finset (ℕ × ℤ × ℤ)
  R2 : Finset (ℕ × ℤ × ℤ)
  hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2
  hTW : T ⊆ W_all
  hR1 : R1 ⊆ subdiv8 W_all
  hR2 : R2 ⊆ subdiv8 W_all
  hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀
  hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁
  hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀

private abbrev BridgeCtx.C_raw {m M₀ : ℕ} (ctx : BridgeCtx m M₀) :
    Finset (ℕ × ℤ × ℤ) :=
  subdiv8 ctx.T ∪ ctx.R1 ∪ ctx.R2

private lemma BridgeCtx.hC_sub {m M₀ : ℕ} (ctx : BridgeCtx m M₀) :
    ctx.C_raw ⊆ subdiv8 ctx.W_all :=
  Finset.union_subset (Finset.union_subset
    (Finset.biUnion_subset_biUnion_of_subset_left _ ctx.hTW) ctx.hR1) ctx.hR2

private lemma BridgeCtx.noRaw {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T) (x_lo x_hi y_lo y_hi : ℝ)
    (hBsub : {z : ℂ | x_lo < z.re ∧ z.re < x_hi ∧ y_lo < z.im ∧ z.im < y_hi} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2)
    {w : ℕ × ℤ × ℤ}
    (hx1 : x_lo + 5 * dyadicSide w.1 ≤ (w.2.1 : ℝ) * dyadicSide w.1)
    (hx2 : ((w.2.1 : ℝ) + 1) * dyadicSide w.1 + 5 * dyadicSide w.1 ≤ x_hi)
    (hy1 : y_lo + 5 * dyadicSide w.1 ≤ (w.2.2 : ℝ) * dyadicSide w.1)
    (hy2 : ((w.2.2 : ℝ) + 1) * dyadicSide w.1 + 5 * dyadicSide w.1 ≤ y_hi) :
    w ∉ ctx.C_raw :=
  not_mem_collarRaw_of_openRect ctx.hW ctx.hTW ctx.hR1 ctx.hR2 ctx.hR1_t ctx.hR2_t
    hq₁W hq₂W hq₁T hq₂T x_lo x_hi y_lo y_hi hBsub hx1 hx2 hy1 hy2

private lemma BridgeCtx.corePath {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q : ℕ × ℤ × ℤ} (hqW : q ∈ ctx.W_all) (hqT : q ∉ ctx.T) {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : 5 ≤ a₁ ∧ a₁ ≤ 250) (hb₁ : 5 ≤ b₁ ∧ b₁ ≤ 250)
    (ha₂ : 5 ≤ a₂ ∧ a₂ ≤ 250) (hb₂ : 5 ≤ b₂ ∧ b₂ ≤ 250) {p₁ p₂ : ℤ × ℤ}
    (hp₁ : p₁ ∈ gridRefineSquare M₀ (q.1 + 8) (256 * q.2.1 + a₁, 256 * q.2.2 + b₁))
    (hp₂ : p₂ ∈ gridRefineSquare M₀ (q.1 + 8)
      (256 * q.2.1 + a₂, 256 * q.2.2 + b₂)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw) p₁ p₂ :=
  coreBox_path4 ctx.hW ctx.hTW ctx.hR1 ctx.hR2 ctx.hR1_t ctx.hR2_t ctx.hM
    hqW hqT ha₁ hb₁ ha₂ hb₂ hp₁ hp₂

private lemma BridgeCtx.seamStep {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    {u₁ u₂ p₁ p₂ : ℤ × ℤ}
    (h1 : (q₁.1 + 8, u₁) ∈ subdiv8Square q₁ ∧ (q₁.1 + 8, u₁) ∉ ctx.C_raw)
    (h2 : (q₂.1 + 8, u₂) ∈ subdiv8Square q₂ ∧ (q₂.1 + 8, u₂) ∉ ctx.C_raw)
    (hp₁ : p₁ ∈ gridRefineSquare M₀ (q₁.1 + 8) u₁)
    (hp₂ : p₂ ∈ gridRefineSquare M₀ (q₂.1 + 8) u₂) (hadj : gridAdj4 p₁ p₂) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw) p₁ p₂ :=
  gridPath4_step
    (not_mem_gridRefine_of_subdiv8 ctx.hW ctx.hC_sub ctx.hM
      (Finset.mem_biUnion.mpr ⟨q₁, hq₁W, h1.1⟩) h1.2 hp₁)
    (not_mem_gridRefine_of_subdiv8 ctx.hW ctx.hC_sub ctx.hM
      (Finset.mem_biUnion.mpr ⟨q₂, hq₂W, h2.1⟩) h2.2 hp₂)
    hadj

private lemma edgeBridge_vert_lt {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T) (hlev : q₂.1 = q₁.1 + 1)
    (hxeq : ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.1 : ℝ) * dyadicSide q₂.1)
    (hylt : max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hs2_pos : 0 < dyadicSide q₂.1 := dyadicSide_pos q₂.1
  have hs1_8 := dyadicSide_eq_256 q₁.1; have hs2_8 := dyadicSide_eq_256 q₂.1
  have hs12 : dyadicSide q₁.1 = 2 * dyadicSide q₂.1 := by rw [hlev, dyadicSide_succ]; ring
  have hx_int : q₂.2.1 = 2 * (q₁.2.1 + 1) := by
    have : (q₂.2.1 : ℝ) = 2 * ((q₁.2.1 : ℝ) + 1) := by
      rw [hs12] at hxeq; nlinarith only [hxeq, hs2_pos]
    exact_mod_cast this
  have hy1_int : 2 * q₁.2.2 < q₂.2.2 + 1 := by
    have h := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hylt (min_le_right _ _))
    rw [hs12] at h
    exact_mod_cast (by nlinarith only [h, hs2_pos] : (2 : ℝ) * q₁.2.2 < q₂.2.2 + 1)
  have hy2_int : q₂.2.2 < 2 * (q₁.2.2 + 1) := by
    have h := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hylt (min_le_left _ _))
    rw [hs12] at h
    exact_mod_cast (by nlinarith only [h, hs2_pos] : (q₂.2.2 : ℝ) < 2 * (q₁.2.2 + 1))
  let c : ℤ := q₂.2.2 - 2 * q₁.2.2
  have hc : c = 0 ∨ c = 1 := by dsimp [c]; omega
  have hy_eq : q₂.2.2 = 2 * q₁.2.2 + c := by dsimp [c]; omega
  have hBsub : {z : ℂ | (q₁.2.1 : ℝ) * dyadicSide q₁.1 < z.re ∧
      z.re < ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 ∧
      (q₂.2.2 : ℝ) * dyadicSide q₂.1 < z.im ∧
      z.im < ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2 := by
    intro z hz
    have hcy1 : (q₁.2.2 : ℝ) * dyadicSide q₁.1 ≤ (q₂.2.2 : ℝ) * dyadicSide q₂.1 := by
      rw [hs12, hy_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs2_pos])
    have hcy2 :
        ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1 ≤
          ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 := by
      rw [hs12, hy_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs2_pos])
    by_cases hle : z.re ≤ ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1
    · exact Or.inl ⟨hz.1.le, hle, hcy1.trans hz.2.2.1.le, hz.2.2.2.le.trans hcy2⟩
    · exact Or.inr ⟨by linarith, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hq1_ok : ∀ a : ℤ, 128 ≤ a → a ≤ 255 →
      (q₁.1 + 8, (256 * q₁.2.1 + a, 256 * q₁.2.2 + (128 * c + 64))) ∈ subdiv8Square q₁ ∧
      (q₁.1 + 8, (256 * q₁.2.1 + a, 256 * q₁.2.2 + (128 * c + 64))) ∉ ctx.C_raw := by
    intro a ha1 ha2
    refine ⟨mem_subdiv8Square_of_offset q₁ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd1 : 0 < dyadicSide (q₁.1 + 8) := dyadicSide_pos (q₁.1 + 8)
    have hs2_w1 : dyadicSide q₂.1 = 128 * dyadicSide (q₁.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_8]; push_cast
      have ha1' : (128 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      nlinarith only [ha1', hd1]
    · dsimp only; rw [hs2_w1, hx_int]; push_cast
      have ha2' : (a : ℝ) ≤ 255 := by exact_mod_cast ha2
      nlinarith only [ha2', hd1]
    · dsimp only; rw [hs2_w1, hy_eq]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs2_w1, hy_eq]; push_cast; nlinarith only [hd1]
  have hq2_ok : ∀ a : ℤ, 0 ≤ a → a ≤ 128 →
      (q₂.1 + 8, (256 * q₂.2.1 + a, 256 * q₂.2.2 + 128)) ∈ subdiv8Square q₂ ∧
      (q₂.1 + 8, (256 * q₂.2.1 + a, 256 * q₂.2.2 + 128)) ∉ ctx.C_raw := by
    intro a ha1 ha2
    refine ⟨mem_subdiv8Square_of_offset q₂ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd2 : 0 < dyadicSide (q₂.1 + 8) := dyadicSide_pos (q₂.1 + 8)
    have hs1_w2 : dyadicSide q₁.1 = 512 * dyadicSide (q₂.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_w2, hx_int]; push_cast
      have ha1' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      nlinarith only [ha1', hd2]
    · dsimp only; rw [hs2_8]; push_cast
      have ha2' : (a : ℝ) ≤ 128 := by exact_mod_cast ha2
      nlinarith only [ha2', hd2]
    · dsimp only; rw [hs2_8]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [hs2_8]; push_cast; nlinarith only [hd2]
  have hM1 := ctx.hM q₁ hq₁W; have hM2 := ctx.hM q₂ hq₂W
  have hL12 : (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) = 2 * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) := by
    have hexp : M₀ - (q₁.1 + 8) = (M₀ - (q₂.1 + 8)) + 1 := by omega
    rw [hexp, pow_succ]; ring
  have hp_mid1 := mem_gridRefineSquare_mul M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + 128, 256 * q₁.2.2 + (128 * c + 64))
  have hp_seam1 := mem_gridRefineSquare_east M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + 255, 256 * q₁.2.2 + (128 * c + 64))
  have hp_seam2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + 0, 256 * q₂.2.2 + 128)
  have h1 := ctx.corePath hq₁W hq₁T ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (coreCell_mem_subdiv8 M₀ q₁) hp_mid1
  have h2 := lift_east_run ctx.hW ctx.hC_sub ctx.hM hq₁W (by omega : (128 : ℤ) ≤ 255) hq1_ok
    hp_mid1 hp_seam1
  have hseam := ctx.seamStep hq₁W hq₂W (hq1_ok 255 (by omega) (by omega))
    (hq2_ok 0 (by omega) (by omega)) hp_seam1 hp_seam2 (Or.inl ⟨by
      have : (256 * q₁.2.1 + 255 + 1) * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) - 1 -
          (256 * q₂.2.1 + 0) * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = -1 := by
        rw [hL12, hx_int]; ring
      dsimp only; rw [this]; norm_num, by dsimp only; rw [hL12, hy_eq]; ring⟩)
  have h3 := lift_east_run ctx.hW ctx.hC_sub ctx.hM hq₂W (by omega : (0 : ℤ) ≤ 128) hq2_ok
    hp_seam2 (coreCell_mem_subdiv8 M₀ q₂)
  exact ((h1.trans h2).trans hseam).trans h3

private lemma edgeBridge_vert_eq {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T) (heq : q₁.1 = q₂.1)
    (hxeq : ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.1 : ℝ) * dyadicSide q₂.1)
    (hylt : max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hs2_pos : 0 < dyadicSide q₂.1 := dyadicSide_pos q₂.1
  have hs1_8 := dyadicSide_eq_256 q₁.1; have hs2_8 := dyadicSide_eq_256 q₂.1
  have hx_int : q₂.2.1 = q₁.2.1 + 1 := by
    have : (q₂.2.1 : ℝ) = (q₁.2.1 : ℝ) + 1 := by
      rw [heq] at hxeq; nlinarith only [hxeq, hs2_pos]
    exact_mod_cast this
  have hy_int : q₂.2.2 = q₁.2.2 := by
    have h1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hylt (min_le_right _ _))
    have h2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hylt (min_le_left _ _))
    rw [heq] at h1 h2
    have z1 : q₁.2.2 < q₂.2.2 + 1 := by
      exact_mod_cast (by nlinarith only [h1, hs2_pos] : (q₁.2.2 : ℝ) < q₂.2.2 + 1)
    have z2 : q₂.2.2 < q₁.2.2 + 1 := by
      exact_mod_cast (by nlinarith only [h2, hs2_pos] : (q₂.2.2 : ℝ) < q₁.2.2 + 1)
    omega
  have hBsub : {z : ℂ | (q₁.2.1 : ℝ) * dyadicSide q₁.1 < z.re ∧
      z.re < ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 ∧
      (q₁.2.2 : ℝ) * dyadicSide q₁.1 < z.im ∧
      z.im < ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2 := by
    intro z hz
    by_cases hle : z.re ≤ ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1
    · exact Or.inl ⟨hz.1.le, hle, hz.2.2.1.le, hz.2.2.2.le⟩
    · exact Or.inr ⟨by linarith, hz.2.1.le, by rw [← heq, hy_int]; exact hz.2.2.1.le,
        by rw [← heq, hy_int]; exact hz.2.2.2.le⟩
  have hq1_ok : ∀ a : ℤ, 128 ≤ a → a ≤ 255 →
      (q₁.1 + 8, (256 * q₁.2.1 + a, 256 * q₁.2.2 + 128)) ∈ subdiv8Square q₁ ∧
      (q₁.1 + 8, (256 * q₁.2.1 + a, 256 * q₁.2.2 + 128)) ∉ ctx.C_raw := by
    intro a ha1 ha2
    refine ⟨mem_subdiv8Square_of_offset q₁ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd1 : 0 < dyadicSide (q₁.1 + 8) := dyadicSide_pos (q₁.1 + 8)
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_8]; push_cast
      have ha1' : (128 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      nlinarith only [ha1', hd1]
    · dsimp only; rw [← heq, hs1_8, hx_int]; push_cast
      have ha2' : (a : ℝ) ≤ 255 := by exact_mod_cast ha2
      nlinarith only [ha2', hd1]
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
  have hq2_ok : ∀ a : ℤ, 0 ≤ a → a ≤ 128 →
      (q₂.1 + 8, (256 * q₂.2.1 + a, 256 * q₂.2.2 + 128)) ∈ subdiv8Square q₂ ∧
      (q₂.1 + 8, (256 * q₂.2.1 + a, 256 * q₂.2.2 + 128)) ∉ ctx.C_raw := by
    intro a ha1 ha2
    refine ⟨mem_subdiv8Square_of_offset q₂ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd2 : 0 < dyadicSide (q₂.1 + 8) := dyadicSide_pos (q₂.1 + 8)
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [heq, hs2_8, hx_int]; push_cast
      have ha1' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      nlinarith only [ha1', hd2]
    · dsimp only; rw [hs2_8]; push_cast
      have ha2' : (a : ℝ) ≤ 128 := by exact_mod_cast ha2
      nlinarith only [ha2', hd2]
    · dsimp only; rw [heq, hs2_8, hy_int]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [heq, hs2_8, hy_int]; push_cast; nlinarith only [hd2]
  have hL : (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) := by rw [heq]
  have hp_seam1 := mem_gridRefineSquare_east M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + 255, 256 * q₁.2.2 + 128)
  have hp_seam2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + 0, 256 * q₂.2.2 + 128)
  have h1 := lift_east_run ctx.hW ctx.hC_sub ctx.hM hq₁W (by omega : (128 : ℤ) ≤ 255) hq1_ok
    (coreCell_mem_subdiv8 M₀ q₁) hp_seam1
  have hseam := ctx.seamStep hq₁W hq₂W (hq1_ok 255 (by omega) (by omega))
    (hq2_ok 0 (by omega) (by omega)) hp_seam1 hp_seam2 (Or.inl ⟨by
      have : (256 * q₁.2.1 + 255 + 1) * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) - 1 -
          (256 * q₂.2.1 + 0) * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = -1 := by
        rw [hL, hx_int]; ring
      dsimp only; rw [this]; norm_num, by dsimp only; rw [hL, hy_int]⟩)
  have h2 := lift_east_run ctx.hW ctx.hC_sub ctx.hM hq₂W (by omega : (0 : ℤ) ≤ 128) hq2_ok
    hp_seam2 (coreCell_mem_subdiv8 M₀ q₂)
  exact (h1.trans hseam).trans h2

private lemma edgeBridge_vert_gt {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T) (hlev : q₁.1 = q₂.1 + 1)
    (hxeq : ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.1 : ℝ) * dyadicSide q₂.1)
    (hylt : max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hs1_pos : 0 < dyadicSide q₁.1 := dyadicSide_pos q₁.1
  have hs1_8 := dyadicSide_eq_256 q₁.1; have hs2_8 := dyadicSide_eq_256 q₂.1
  have hs21 : dyadicSide q₂.1 = 2 * dyadicSide q₁.1 := by rw [hlev, dyadicSide_succ]; ring
  have hx_int : q₁.2.1 + 1 = 2 * q₂.2.1 := by
    have : (q₁.2.1 : ℝ) + 1 = 2 * (q₂.2.1 : ℝ) := by
      rw [hs21] at hxeq; nlinarith only [hxeq, hs1_pos]
    exact_mod_cast this
  have hy1_int : 2 * q₂.2.2 < q₁.2.2 + 1 := by
    have h := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hylt (min_le_left _ _))
    rw [hs21] at h
    exact_mod_cast (by nlinarith only [h, hs1_pos] : (2 : ℝ) * q₂.2.2 < q₁.2.2 + 1)
  have hy2_int : q₁.2.2 < 2 * (q₂.2.2 + 1) := by
    have h := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hylt (min_le_right _ _))
    rw [hs21] at h
    exact_mod_cast (by nlinarith only [h, hs1_pos] : (q₁.2.2 : ℝ) < 2 * (q₂.2.2 + 1))
  let c : ℤ := q₁.2.2 - 2 * q₂.2.2
  have hc : c = 0 ∨ c = 1 := by dsimp [c]; omega
  have hy_eq : q₁.2.2 = 2 * q₂.2.2 + c := by dsimp [c]; omega
  have hBsub : {z : ℂ | (q₁.2.1 : ℝ) * dyadicSide q₁.1 < z.re ∧
      z.re < ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 ∧
      (q₁.2.2 : ℝ) * dyadicSide q₁.1 < z.im ∧
      z.im < ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2 := by
    intro z hz
    have hcy1 : (q₂.2.2 : ℝ) * dyadicSide q₂.1 ≤ (q₁.2.2 : ℝ) * dyadicSide q₁.1 := by
      rw [hs21, hy_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs1_pos])
    have hcy2 :
        ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 ≤
          ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1 := by
      rw [hs21, hy_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs1_pos])
    by_cases hle : z.re ≤ ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1
    · exact Or.inl ⟨hz.1.le, hle, hz.2.2.1.le, hz.2.2.2.le⟩
    · exact Or.inr ⟨by linarith, hz.2.1.le, hcy1.trans hz.2.2.1.le, hz.2.2.2.le.trans hcy2⟩
  have hq1_ok : ∀ a : ℤ, 128 ≤ a → a ≤ 255 →
      (q₁.1 + 8, (256 * q₁.2.1 + a, 256 * q₁.2.2 + 128)) ∈ subdiv8Square q₁ ∧
      (q₁.1 + 8, (256 * q₁.2.1 + a, 256 * q₁.2.2 + 128)) ∉ ctx.C_raw := by
    intro a ha1 ha2
    refine ⟨mem_subdiv8Square_of_offset q₁ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd1 : 0 < dyadicSide (q₁.1 + 8) := dyadicSide_pos (q₁.1 + 8)
    have hs2_w1 : dyadicSide q₂.1 = 512 * dyadicSide (q₁.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_8]; push_cast
      have ha1' : (128 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      nlinarith only [ha1', hd1]
    · dsimp only; rw [hs2_w1]
      have hx' : (q₁.2.1 : ℝ) + 1 = 2 * (q₂.2.1 : ℝ) := by exact_mod_cast hx_int
      have ha2' : (a : ℝ) ≤ 255 := by exact_mod_cast ha2
      push_cast; nlinarith only [hx', ha2', hd1]
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
  have hq2_ok : ∀ a : ℤ, 0 ≤ a → a ≤ 128 →
      (q₂.1 + 8, (256 * q₂.2.1 + a, 256 * q₂.2.2 + (128 * c + 64))) ∈ subdiv8Square q₂ ∧
      (q₂.1 + 8, (256 * q₂.2.1 + a, 256 * q₂.2.2 + (128 * c + 64))) ∉ ctx.C_raw := by
    intro a ha1 ha2
    refine ⟨mem_subdiv8Square_of_offset q₂ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd2 : 0 < dyadicSide (q₂.1 + 8) := dyadicSide_pos (q₂.1 + 8)
    have hs1_w2 : dyadicSide q₁.1 = 128 * dyadicSide (q₂.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_w2]
      have hx' : (q₁.2.1 : ℝ) + 1 = 2 * (q₂.2.1 : ℝ) := by exact_mod_cast hx_int
      have ha1' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      push_cast; nlinarith only [hx', ha1', hd2]
    · dsimp only; rw [hs2_8]; push_cast
      have ha2' : (a : ℝ) ≤ 128 := by exact_mod_cast ha2
      nlinarith only [ha2', hd2]
    · dsimp only; rw [hs1_w2, hy_eq]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [hs1_w2, hy_eq]; push_cast; nlinarith only [hd2]
  have hM1 := ctx.hM q₁ hq₁W; have hM2 := ctx.hM q₂ hq₂W
  have hL21 : (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = 2 * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) := by
    have hexp : M₀ - (q₂.1 + 8) = (M₀ - (q₁.1 + 8)) + 1 := by omega
    rw [hexp, pow_succ]; ring
  have hp_seam1 := mem_gridRefineSquare_east M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + 255, 256 * q₁.2.2 + 128)
  have hp_seam2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + 0, 256 * q₂.2.2 + (128 * c + 64))
  have hp_mid2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + 128, 256 * q₂.2.2 + (128 * c + 64))
  have h1 := lift_east_run ctx.hW ctx.hC_sub ctx.hM hq₁W (by omega : (128 : ℤ) ≤ 255) hq1_ok
    (coreCell_mem_subdiv8 M₀ q₁) hp_seam1
  have hseam := ctx.seamStep hq₁W hq₂W (hq1_ok 255 (by omega) (by omega))
    (hq2_ok 0 (by omega) (by omega)) hp_seam1 hp_seam2 (Or.inl ⟨by
      have : (256 * q₁.2.1 + 255 + 1) * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) - 1 -
          (256 * q₂.2.1 + 0) * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = -1 := by
        rw [hL21]; linear_combination 256 * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) * hx_int
      dsimp only; rw [this]; norm_num, by dsimp only; rw [hL21, hy_eq]; ring⟩)
  have h2 := lift_east_run ctx.hW ctx.hC_sub ctx.hM hq₂W (by omega : (0 : ℤ) ≤ 128) hq2_ok
    hp_seam2 hp_mid2
  have h3 := ctx.corePath hq₂W hq₂T ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hp_mid2 (coreCell_mem_subdiv8 M₀ q₂)
  exact ((h1.trans hseam).trans h2).trans h3

private lemma edgeBridge_vertical_left {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T)
    (hxeq : ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.1 : ℝ) * dyadicSide q₂.1)
    (hylt : max ((q₁.2.2 : ℝ) * dyadicSide q₁.1) ((q₂.2.2 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hadj := isWhitneySub_adj_level (ctx.hW q₁ hq₁W) (ctx.hW q₂ hq₂W)
    (sqTouch_of_edgeTouch (Or.inl ⟨Or.inl hxeq, hylt⟩))
  rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
  · exact edgeBridge_vert_lt ctx hq₁W hq₂W hq₁T hq₂T (by omega) hxeq hylt
  · exact edgeBridge_vert_eq ctx hq₁W hq₂W hq₁T hq₂T heq hxeq hylt
  · exact edgeBridge_vert_gt ctx hq₁W hq₂W hq₁T hq₂T (by omega) hxeq hylt

/-- Lift a vertical northbound run of `W8`-cells in `subdiv8Square q` avoiding `C_raw` to a
level-`M₀` 4-path. -/
private lemma lift_north_run {m M₀ : ℕ} {W_all C_raw : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hC_sub : C_raw ⊆ subdiv8 W_all)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀) {q : ℕ × ℤ × ℤ} (hqW : q ∈ W_all)
    {x₀ b₀ b₁ : ℤ} (hb : b₀ ≤ b₁)
    (hok : ∀ b : ℤ, b₀ ≤ b → b ≤ b₁ →
      (q.1 + 8, (x₀, 256 * q.2.2 + b)) ∈ subdiv8Square q ∧
      (q.1 + 8, (x₀, 256 * q.2.2 + b)) ∉ C_raw)
    {p₁ p₂ : ℤ × ℤ}
    (hp₁ : p₁ ∈ gridRefineSquare M₀ (q.1 + 8) (x₀, 256 * q.2.2 + b₀))
    (hp₂ : p₂ ∈ gridRefineSquare M₀ (q.1 + 8) (x₀, 256 * q.2.2 + b₁)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ C_raw) p₁ p₂ := by
  let d : ℕ := (b₁ - b₀).toNat
  have hpth : GridPath4 (fun u ↦ (q.1 + 8, u) ∈ subdiv8Square q ∧ (q.1 + 8, u) ∉ C_raw)
      (x₀, 256 * q.2.2 + b₀) (x₀, 256 * q.2.2 + b₀ + d) :=
    gridPath4_north x₀ (256 * q.2.2 + b₀) d fun k hk ↦ by
      have heq' : (x₀, 256 * q.2.2 + b₀ + (k : ℤ)) = (x₀, 256 * q.2.2 + (b₀ + k)) := by
        ext <;> omega
      rw [heq']; exact hok (b₀ + k) (by omega) (by omega)
  have heq_end : (x₀, 256 * q.2.2 + b₀ + (d : ℤ)) = (x₀, 256 * q.2.2 + b₁) := by
    dsimp [d]; ext <;> omega
  rw [heq_end] at hpth
  exact lift_subdiv8_path4 hW hC_sub hM hqW (hok b₀ le_rfl hb) hpth hp₁ hp₂

private lemma edgeBridge_horiz_lt {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T) (hlev : q₂.1 = q₁.1 + 1)
    (hyeq : ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.2 : ℝ) * dyadicSide q₂.1)
    (hxlt : max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hs2_pos : 0 < dyadicSide q₂.1 := dyadicSide_pos q₂.1
  have hs1_8 := dyadicSide_eq_256 q₁.1; have hs2_8 := dyadicSide_eq_256 q₂.1
  have hs12 : dyadicSide q₁.1 = 2 * dyadicSide q₂.1 := by rw [hlev, dyadicSide_succ]; ring
  have hy_int : q₂.2.2 = 2 * (q₁.2.2 + 1) := by
    have : (q₂.2.2 : ℝ) = 2 * ((q₁.2.2 : ℝ) + 1) := by
      rw [hs12] at hyeq; nlinarith only [hyeq, hs2_pos]
    exact_mod_cast this
  have hx1_int : 2 * q₁.2.1 < q₂.2.1 + 1 := by
    have h := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hxlt (min_le_right _ _))
    rw [hs12] at h
    exact_mod_cast (by nlinarith only [h, hs2_pos] : (2 : ℝ) * q₁.2.1 < q₂.2.1 + 1)
  have hx2_int : q₂.2.1 < 2 * (q₁.2.1 + 1) := by
    have h := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hxlt (min_le_left _ _))
    rw [hs12] at h
    exact_mod_cast (by nlinarith only [h, hs2_pos] : (q₂.2.1 : ℝ) < 2 * (q₁.2.1 + 1))
  let c : ℤ := q₂.2.1 - 2 * q₁.2.1
  have hc : c = 0 ∨ c = 1 := by dsimp [c]; omega
  have hx_eq : q₂.2.1 = 2 * q₁.2.1 + c := by dsimp [c]; omega
  have hBsub : {z : ℂ | (q₂.2.1 : ℝ) * dyadicSide q₂.1 < z.re ∧
      z.re < ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 ∧
      (q₁.2.2 : ℝ) * dyadicSide q₁.1 < z.im ∧
      z.im < ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2 := by
    intro z hz
    have hcx1 : (q₁.2.1 : ℝ) * dyadicSide q₁.1 ≤ (q₂.2.1 : ℝ) * dyadicSide q₂.1 := by
      rw [hs12, hx_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs2_pos])
    have hcx2 :
        ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 ≤
          ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 := by
      rw [hs12, hx_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs2_pos])
    by_cases hle : z.im ≤ ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1
    · exact Or.inl ⟨hcx1.trans hz.1.le, hz.2.1.le.trans hcx2, hz.2.2.1.le, hle⟩
    · exact Or.inr ⟨hz.1.le, hz.2.1.le, by linarith, hz.2.2.2.le⟩
  have hq1_ok : ∀ b : ℤ, 128 ≤ b → b ≤ 255 →
      (q₁.1 + 8, (256 * q₁.2.1 + (128 * c + 64), 256 * q₁.2.2 + b)) ∈ subdiv8Square q₁ ∧
      (q₁.1 + 8, (256 * q₁.2.1 + (128 * c + 64), 256 * q₁.2.2 + b)) ∉ ctx.C_raw := by
    intro b hb1 hb2
    refine ⟨mem_subdiv8Square_of_offset q₁ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd1 : 0 < dyadicSide (q₁.1 + 8) := dyadicSide_pos (q₁.1 + 8)
    have hs2_w1 : dyadicSide q₂.1 = 128 * dyadicSide (q₁.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs2_w1, hx_eq]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs2_w1, hx_eq]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs1_8]; push_cast
      have hb1' : (128 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      nlinarith only [hb1', hd1]
    · dsimp only; rw [hs2_w1, hy_int]; push_cast
      have hb2' : (b : ℝ) ≤ 255 := by exact_mod_cast hb2
      nlinarith only [hb2', hd1]
  have hq2_ok : ∀ b : ℤ, 0 ≤ b → b ≤ 128 →
      (q₂.1 + 8, (256 * q₂.2.1 + 128, 256 * q₂.2.2 + b)) ∈ subdiv8Square q₂ ∧
      (q₂.1 + 8, (256 * q₂.2.1 + 128, 256 * q₂.2.2 + b)) ∉ ctx.C_raw := by
    intro b hb1 hb2
    refine ⟨mem_subdiv8Square_of_offset q₂ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd2 : 0 < dyadicSide (q₂.1 + 8) := dyadicSide_pos (q₂.1 + 8)
    have hs1_w2 : dyadicSide q₁.1 = 512 * dyadicSide (q₂.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs2_8]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [hs2_8]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [hs1_w2, hy_int]; push_cast
      have hb1' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      nlinarith only [hb1', hd2]
    · dsimp only; rw [hs2_8]; push_cast
      have hb2' : (b : ℝ) ≤ 128 := by exact_mod_cast hb2
      nlinarith only [hb2', hd2]
  have hM1 := ctx.hM q₁ hq₁W; have hM2 := ctx.hM q₂ hq₂W
  have hL12 : (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) = 2 * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) := by
    have hexp : M₀ - (q₁.1 + 8) = (M₀ - (q₂.1 + 8)) + 1 := by omega
    rw [hexp, pow_succ]; ring
  have hp_mid1 := mem_gridRefineSquare_mul M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + (128 * c + 64), 256 * q₁.2.2 + 128)
  have hp_seam1 := mem_gridRefineSquare_north M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + (128 * c + 64), 256 * q₁.2.2 + 255)
  have hp_seam2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + 128, 256 * q₂.2.2 + 0)
  have h1 := ctx.corePath hq₁W hq₁T ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (coreCell_mem_subdiv8 M₀ q₁) hp_mid1
  have h2 := lift_north_run ctx.hW ctx.hC_sub ctx.hM hq₁W (by omega : (128 : ℤ) ≤ 255) hq1_ok
    hp_mid1 hp_seam1
  have hseam := ctx.seamStep hq₁W hq₂W (hq1_ok 255 (by omega) (by omega))
    (hq2_ok 0 (by omega) (by omega)) hp_seam1 hp_seam2 (Or.inr ⟨by
      dsimp only; rw [hL12, hx_eq]; ring, by
      have : (256 * q₁.2.2 + 255 + 1) * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) - 1 -
          (256 * q₂.2.2 + 0) * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = -1 := by
        rw [hL12, hy_int]; ring
      dsimp only; rw [this]; norm_num⟩)
  have h3 := lift_north_run ctx.hW ctx.hC_sub ctx.hM hq₂W (by omega : (0 : ℤ) ≤ 128) hq2_ok
    hp_seam2 (coreCell_mem_subdiv8 M₀ q₂)
  exact ((h1.trans h2).trans hseam).trans h3

private lemma edgeBridge_horiz_eq {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T) (heq : q₁.1 = q₂.1)
    (hyeq : ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.2 : ℝ) * dyadicSide q₂.1)
    (hxlt : max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hs2_pos : 0 < dyadicSide q₂.1 := dyadicSide_pos q₂.1
  have hs1_8 := dyadicSide_eq_256 q₁.1; have hs2_8 := dyadicSide_eq_256 q₂.1
  have hy_int : q₂.2.2 = q₁.2.2 + 1 := by
    have : (q₂.2.2 : ℝ) = (q₁.2.2 : ℝ) + 1 := by
      rw [heq] at hyeq; nlinarith only [hyeq, hs2_pos]
    exact_mod_cast this
  have hx_int : q₂.2.1 = q₁.2.1 := by
    have h1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hxlt (min_le_right _ _))
    have h2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hxlt (min_le_left _ _))
    rw [heq] at h1 h2
    have z1 : q₁.2.1 < q₂.2.1 + 1 := by
      exact_mod_cast (by nlinarith only [h1, hs2_pos] : (q₁.2.1 : ℝ) < q₂.2.1 + 1)
    have z2 : q₂.2.1 < q₁.2.1 + 1 := by
      exact_mod_cast (by nlinarith only [h2, hs2_pos] : (q₂.2.1 : ℝ) < q₁.2.1 + 1)
    omega
  have hBsub : {z : ℂ | (q₁.2.1 : ℝ) * dyadicSide q₁.1 < z.re ∧
      z.re < ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 ∧
      (q₁.2.2 : ℝ) * dyadicSide q₁.1 < z.im ∧
      z.im < ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2 := by
    intro z hz
    by_cases hle : z.im ≤ ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1
    · exact Or.inl ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hle⟩
    · exact Or.inr ⟨by rw [← heq, hx_int]; exact hz.1.le,
        by rw [← heq, hx_int]; exact hz.2.1.le, by linarith, hz.2.2.2.le⟩
  have hq1_ok : ∀ b : ℤ, 128 ≤ b → b ≤ 255 →
      (q₁.1 + 8, (256 * q₁.2.1 + 128, 256 * q₁.2.2 + b)) ∈ subdiv8Square q₁ ∧
      (q₁.1 + 8, (256 * q₁.2.1 + 128, 256 * q₁.2.2 + b)) ∉ ctx.C_raw := by
    intro b hb1 hb2
    refine ⟨mem_subdiv8Square_of_offset q₁ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd1 : 0 < dyadicSide (q₁.1 + 8) := dyadicSide_pos (q₁.1 + 8)
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs1_8]; push_cast
      have hb1' : (128 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      nlinarith only [hb1', hd1]
    · dsimp only; rw [← heq, hs1_8, hy_int]; push_cast
      have hb2' : (b : ℝ) ≤ 255 := by exact_mod_cast hb2
      nlinarith only [hb2', hd1]
  have hq2_ok : ∀ b : ℤ, 0 ≤ b → b ≤ 128 →
      (q₂.1 + 8, (256 * q₂.2.1 + 128, 256 * q₂.2.2 + b)) ∈ subdiv8Square q₂ ∧
      (q₂.1 + 8, (256 * q₂.2.1 + 128, 256 * q₂.2.2 + b)) ∉ ctx.C_raw := by
    intro b hb1 hb2
    refine ⟨mem_subdiv8Square_of_offset q₂ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd2 : 0 < dyadicSide (q₂.1 + 8) := dyadicSide_pos (q₂.1 + 8)
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [heq, hs2_8, hx_int]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [heq, hs2_8, hx_int]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [heq, hs2_8, hy_int]; push_cast
      have hb1' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      nlinarith only [hb1', hd2]
    · dsimp only; rw [hs2_8]; push_cast
      have hb2' : (b : ℝ) ≤ 128 := by exact_mod_cast hb2
      nlinarith only [hb2', hd2]
  have hL : (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) := by rw [heq]
  have hp_seam1 := mem_gridRefineSquare_north M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + 128, 256 * q₁.2.2 + 255)
  have hp_seam2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + 128, 256 * q₂.2.2 + 0)
  have h1 := lift_north_run ctx.hW ctx.hC_sub ctx.hM hq₁W (by omega : (128 : ℤ) ≤ 255) hq1_ok
    (coreCell_mem_subdiv8 M₀ q₁) hp_seam1
  have hseam := ctx.seamStep hq₁W hq₂W (hq1_ok 255 (by omega) (by omega))
    (hq2_ok 0 (by omega) (by omega)) hp_seam1 hp_seam2 (Or.inr ⟨by
      dsimp only; rw [hL, hx_int], by
      have : (256 * q₁.2.2 + 255 + 1) * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) - 1 -
          (256 * q₂.2.2 + 0) * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = -1 := by
        rw [hL, hy_int]; ring
      dsimp only; rw [this]; norm_num⟩)
  have h2 := lift_north_run ctx.hW ctx.hC_sub ctx.hM hq₂W (by omega : (0 : ℤ) ≤ 128) hq2_ok
    hp_seam2 (coreCell_mem_subdiv8 M₀ q₂)
  exact (h1.trans hseam).trans h2

private lemma edgeBridge_horiz_gt {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T) (hlev : q₁.1 = q₂.1 + 1)
    (hyeq : ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.2 : ℝ) * dyadicSide q₂.1)
    (hxlt : max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hs1_pos : 0 < dyadicSide q₁.1 := dyadicSide_pos q₁.1
  have hs1_8 := dyadicSide_eq_256 q₁.1; have hs2_8 := dyadicSide_eq_256 q₂.1
  have hs21 : dyadicSide q₂.1 = 2 * dyadicSide q₁.1 := by rw [hlev, dyadicSide_succ]; ring
  have hy_int : q₁.2.2 + 1 = 2 * q₂.2.2 := by
    have : (q₁.2.2 : ℝ) + 1 = 2 * (q₂.2.2 : ℝ) := by
      rw [hs21] at hyeq; nlinarith only [hyeq, hs1_pos]
    exact_mod_cast this
  have hx1_int : 2 * q₂.2.1 < q₁.2.1 + 1 := by
    have h := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hxlt (min_le_left _ _))
    rw [hs21] at h
    exact_mod_cast (by nlinarith only [h, hs1_pos] : (2 : ℝ) * q₂.2.1 < q₁.2.1 + 1)
  have hx2_int : q₁.2.1 < 2 * (q₂.2.1 + 1) := by
    have h := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hxlt (min_le_right _ _))
    rw [hs21] at h
    exact_mod_cast (by nlinarith only [h, hs1_pos] : (q₁.2.1 : ℝ) < 2 * (q₂.2.1 + 1))
  let c : ℤ := q₁.2.1 - 2 * q₂.2.1
  have hc : c = 0 ∨ c = 1 := by dsimp [c]; omega
  have hx_eq : q₁.2.1 = 2 * q₂.2.1 + c := by dsimp [c]; omega
  have hBsub : {z : ℂ | (q₁.2.1 : ℝ) * dyadicSide q₁.1 < z.re ∧
      z.re < ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 ∧
      (q₁.2.2 : ℝ) * dyadicSide q₁.1 < z.im ∧
      z.im < ((q₂.2.2 : ℝ) + 1) * dyadicSide q₂.1} ⊆
      dyadicSquare q₁.1 q₁.2 ∪ dyadicSquare q₂.1 q₂.2 := by
    intro z hz
    have hcx1 : (q₂.2.1 : ℝ) * dyadicSide q₂.1 ≤ (q₁.2.1 : ℝ) * dyadicSide q₁.1 := by
      rw [hs21, hx_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs1_pos])
    have hcx2 :
        ((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1 ≤
          ((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1 := by
      rw [hs21, hx_eq]; push_cast
      rcases hc with h | h <;> (rw [h]; norm_num; nlinarith only [hs1_pos])
    by_cases hle : z.im ≤ ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1
    · exact Or.inl ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hle⟩
    · exact Or.inr ⟨hcx1.trans hz.1.le, hz.2.1.le.trans hcx2, by linarith, hz.2.2.2.le⟩
  have hq1_ok : ∀ b : ℤ, 128 ≤ b → b ≤ 255 →
      (q₁.1 + 8, (256 * q₁.2.1 + 128, 256 * q₁.2.2 + b)) ∈ subdiv8Square q₁ ∧
      (q₁.1 + 8, (256 * q₁.2.1 + 128, 256 * q₁.2.2 + b)) ∉ ctx.C_raw := by
    intro b hb1 hb2
    refine ⟨mem_subdiv8Square_of_offset q₁ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd1 : 0 < dyadicSide (q₁.1 + 8) := dyadicSide_pos (q₁.1 + 8)
    have hs2_w1 : dyadicSide q₂.1 = 512 * dyadicSide (q₁.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs1_8]; push_cast; nlinarith only [hd1]
    · dsimp only; rw [hs1_8]; push_cast
      have hb1' : (128 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      nlinarith only [hb1', hd1]
    · dsimp only; rw [hs2_w1]
      have hy' : (q₁.2.2 : ℝ) + 1 = 2 * (q₂.2.2 : ℝ) := by exact_mod_cast hy_int
      have hb2' : (b : ℝ) ≤ 255 := by exact_mod_cast hb2
      push_cast; nlinarith only [hy', hb2', hd1]
  have hq2_ok : ∀ b : ℤ, 0 ≤ b → b ≤ 128 →
      (q₂.1 + 8, (256 * q₂.2.1 + (128 * c + 64), 256 * q₂.2.2 + b)) ∈ subdiv8Square q₂ ∧
      (q₂.1 + 8, (256 * q₂.2.1 + (128 * c + 64), 256 * q₂.2.2 + b)) ∉ ctx.C_raw := by
    intro b hb1 hb2
    refine ⟨mem_subdiv8Square_of_offset q₂ (by omega) (by omega) (by omega) (by omega), ?_⟩
    have hd2 : 0 < dyadicSide (q₂.1 + 8) := dyadicSide_pos (q₂.1 + 8)
    have hs1_w2 : dyadicSide q₁.1 = 128 * dyadicSide (q₂.1 + 8) := by linarith
    refine ctx.noRaw hq₁W hq₂W hq₁T hq₂T _ _ _ _ hBsub ?_ ?_ ?_ ?_
    · dsimp only; rw [hs1_w2, hx_eq]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [hs1_w2, hx_eq]; push_cast; nlinarith only [hd2]
    · dsimp only; rw [hs1_w2]
      have hy' : (q₁.2.2 : ℝ) + 1 = 2 * (q₂.2.2 : ℝ) := by exact_mod_cast hy_int
      have hb1' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      push_cast; nlinarith only [hy', hb1', hd2]
    · dsimp only; rw [hs2_8]; push_cast
      have hb2' : (b : ℝ) ≤ 128 := by exact_mod_cast hb2
      nlinarith only [hb2', hd2]
  have hM1 := ctx.hM q₁ hq₁W; have hM2 := ctx.hM q₂ hq₂W
  have hL21 : (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = 2 * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) := by
    have hexp : M₀ - (q₂.1 + 8) = (M₀ - (q₁.1 + 8)) + 1 := by omega
    rw [hexp, pow_succ]; ring
  have hp_seam1 := mem_gridRefineSquare_north M₀ (q₁.1 + 8)
    (256 * q₁.2.1 + 128, 256 * q₁.2.2 + 255)
  have hp_seam2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + (128 * c + 64), 256 * q₂.2.2 + 0)
  have hp_mid2 := mem_gridRefineSquare_mul M₀ (q₂.1 + 8)
    (256 * q₂.2.1 + (128 * c + 64), 256 * q₂.2.2 + 128)
  have h1 := lift_north_run ctx.hW ctx.hC_sub ctx.hM hq₁W (by omega : (128 : ℤ) ≤ 255) hq1_ok
    (coreCell_mem_subdiv8 M₀ q₁) hp_seam1
  have hseam := ctx.seamStep hq₁W hq₂W (hq1_ok 255 (by omega) (by omega))
    (hq2_ok 0 (by omega) (by omega)) hp_seam1 hp_seam2 (Or.inr ⟨by
      dsimp only; rw [hL21, hx_eq]; ring, by
      have : (256 * q₁.2.2 + 255 + 1) * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) - 1 -
          (256 * q₂.2.2 + 0) * (2 : ℤ) ^ (M₀ - (q₂.1 + 8)) = -1 := by
        rw [hL21]; linear_combination 256 * (2 : ℤ) ^ (M₀ - (q₁.1 + 8)) * hy_int
      dsimp only; rw [this]; norm_num⟩)
  have h2 := lift_north_run ctx.hW ctx.hC_sub ctx.hM hq₂W (by omega : (0 : ℤ) ≤ 128) hq2_ok
    hp_seam2 hp_mid2
  have h3 := ctx.corePath hq₂W hq₂T ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hp_mid2 (coreCell_mem_subdiv8 M₀ q₂)
  exact ((h1.trans hseam).trans h2).trans h3

private lemma edgeBridge_horizontal_bot {m M₀ : ℕ} (ctx : BridgeCtx m M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ ctx.W_all) (hq₂W : q₂ ∈ ctx.W_all)
    (hq₁T : q₁ ∉ ctx.T) (hq₂T : q₂ ∉ ctx.T)
    (hyeq : ((q₁.2.2 : ℝ) + 1) * dyadicSide q₁.1 = (q₂.2.2 : ℝ) * dyadicSide q₂.1)
    (hxlt : max ((q₁.2.1 : ℝ) * dyadicSide q₁.1) ((q₂.2.1 : ℝ) * dyadicSide q₂.1) <
      min (((q₁.2.1 : ℝ) + 1) * dyadicSide q₁.1)
        (((q₂.2.1 : ℝ) + 1) * dyadicSide q₂.1)) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ ctx.C_raw)
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  have hadj := isWhitneySub_adj_level (ctx.hW q₁ hq₁W) (ctx.hW q₂ hq₂W)
    (sqTouch_of_edgeTouch (Or.inr ⟨Or.inl hyeq, hxlt⟩))
  rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
  · exact edgeBridge_horiz_lt ctx hq₁W hq₂W hq₁T hq₂T (by omega) hyeq hxlt
  · exact edgeBridge_horiz_eq ctx hq₁W hq₂W hq₁T hq₂T heq hyeq hxlt
  · exact edgeBridge_horiz_gt ctx hq₁W hq₂W hq₁T hq₂T (by omega) hyeq hxlt

/-- Straight-bridge avoiding `gridRefine M₀ C_raw` across any shared edge between `q₁, q₂ ∈
W_all \ T`. -/
public theorem edgeBridge_path4 {m M₀ : ℕ} {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hTW : T ⊆ W_all)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁W : q₁ ∈ W_all) (hq₂W : q₂ ∈ W_all)
    (hq₁T : q₁ ∉ T) (hq₂T : q₂ ∉ T) (he : edgeTouch q₁ q₂) :
    GridPath4 (fun x ↦ x ∉ gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2))
      (coreCell M₀ q₁) (coreCell M₀ q₂) := by
  let ctx : BridgeCtx m M₀ := ⟨W_all, T, R1, R2, hW, hTW, hR1, hR2, hR1_t, hR2_t, hM⟩
  rcases he with ⟨hxeq | hxeq, hylt⟩ | ⟨hyeq | hyeq, hxlt⟩
  · exact edgeBridge_vertical_left ctx hq₁W hq₂W hq₁T hq₂T hxeq hylt
  · exact gridPath4_symm (edgeBridge_vertical_left ctx hq₂W hq₁W hq₂T hq₁T
      hxeq (by rwa [max_comm, min_comm]))
  · exact edgeBridge_horizontal_bot ctx hq₁W hq₂W hq₁T hq₂T hyeq hxlt
  · exact gridPath4_symm (edgeBridge_horizontal_bot ctx hq₂W hq₁W hq₂T hq₁T
      hyeq (by rwa [max_comm, min_comm]))

end Complex

