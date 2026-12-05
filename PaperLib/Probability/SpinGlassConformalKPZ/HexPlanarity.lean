module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexLattice

/-!
# Straight-Line Planarity and Dual Voronoi Segment Geometry

This module proves straight-line planarity of `SimpleGraph.triangularLatticeGraph`
(`primalSeg_inter_subset_endpoints`, `walk_share_vertex_of_walkEmbed_inter`) and the exact Voronoi
characterization of dual hexagonal edges (`openDualSeg_mem_voronoi_iff`,
`dualSeg_inter_subset_endpoints`, `convex_toward_center_notMem_dualSeg`,
`primalSeg_disjoint_dualSeg`).
-/

@[expose] public section

namespace ProbabilityTheory

open Set Metric Topology Filter Complex
open scoped Real

private lemma sqrt3_pos_hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_hp : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-! ### Section 1: Straight-line planarity and Voronoi segment geometry -/

section Planarity

/-- Affine lattice coordinates inverting `triangularEmbed`:
`(x, y) = (z.re + z.im / √3, 2 z.im / √3)`. -/
noncomputable def triangularCoords (z : ℂ) : ℝ × ℝ :=
  (z.re + z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3)

theorem triangularCoords_def (z : ℂ) :
    triangularCoords z = (z.re + z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3) := rfl

@[simp]
theorem triangularCoords_triangularEmbed (p : ℤ × ℤ) :
    triangularCoords (triangularEmbed p) = ((p.1 : ℝ), (p.2 : ℝ)) := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_hp.ne'
  ext
  · simp only [triangularCoords, re_triangularEmbed, im_triangularEmbed]
    field_simp; ring
  · simp only [triangularCoords, im_triangularEmbed]
    field_simp

theorem triangularCoords_add (z w : ℂ) :
    triangularCoords (z + w) =
      ((triangularCoords z).1 + (triangularCoords w).1,
       (triangularCoords z).2 + (triangularCoords w).2) := by
  ext <;> simp only [triangularCoords, add_re, add_im] <;> ring

theorem triangularCoords_smul (t : ℝ) (z : ℂ) :
    triangularCoords (t • z) = (t * (triangularCoords z).1, t * (triangularCoords z).2) := by
  ext <;> simp only [triangularCoords, Complex.real_smul, mul_re, mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] <;> ring

theorem triangularCoords_injective : Function.Injective triangularCoords := by
  intro z w h
  have h1 : (triangularCoords z).1 = (triangularCoords w).1 := congrArg Prod.fst h
  have h2 : (triangularCoords z).2 = (triangularCoords w).2 := congrArg Prod.snd h
  simp only [triangularCoords] at h1 h2
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_hp.ne'
  have him : z.im = w.im := by
    have := congrArg (· * Real.sqrt 3) h2
    field_simp at this
    linarith
  have hre : z.re = w.re := by rw [him] at h1; linarith
  exact Complex.ext hre him

/-- Straight-line primal segment joining the centers of two triangular-lattice sites. -/
noncomputable def primalSeg (u v : ℤ × ℤ) : Set ℂ :=
  segment ℝ (triangularEmbed u) (triangularEmbed v)

theorem primalSeg_symm (u v : ℤ × ℤ) : primalSeg u v = primalSeg v u :=
  segment_symm ℝ _ _

/-- Helper: characterizing the 6 integer step vectors of `SimpleGraph.triangularLatticeGraph`. -/
theorem adj_sub_mem (u v : ℤ × ℤ) (h : SimpleGraph.triangularLatticeGraph.Adj u v) :
    (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = -1 ∧ v.2 - u.2 = 0) ∨
    (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = -1) ∨
    (v.1 - u.1 = 1 ∧ v.2 - u.2 = 1) ∨ (v.1 - u.1 = -1 ∧ v.2 - u.2 = -1) := by
  have hmem : v ∈ SimpleGraph.triangularNeighbors u :=
    SimpleGraph.mem_triangularNeighbors.mpr h
  rw [SimpleGraph.triangularNeighbors_def] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Straight-line planarity of `SimpleGraph.triangularLatticeGraph`**: distinct primal edges
intersect only at shared endpoints. -/
theorem primalSeg_inter_subset_endpoints {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (h₁ : SimpleGraph.triangularLatticeGraph.Adj u₁ v₁)
    (h₂ : SimpleGraph.triangularLatticeGraph.Adj u₂ v₂)
    (hne : ({u₁, v₁} : Set (ℤ × ℤ)) ≠ {u₂, v₂}) {z : ℂ}
    (hz₁ : z ∈ primalSeg u₁ v₁) (hz₂ : z ∈ primalSeg u₂ v₂) :
    ∃ p : ℤ × ℤ, z = triangularEmbed p ∧
      (p = u₁ ∨ p = v₁) ∧ (p = u₂ ∨ p = v₂) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hzeq₁⟩ := hz₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hzeq₂⟩ := hz₂
  have hcoords : triangularCoords (a₁ • triangularEmbed u₁ + b₁ • triangularEmbed v₁) =
      triangularCoords (a₂ • triangularEmbed u₂ + b₂ • triangularEmbed v₂) := by
    rw [hzeq₁, hzeq₂]
  simp only [triangularCoords_add, triangularCoords_smul, triangularCoords_triangularEmbed,
    Prod.mk.injEq] at hcoords
  have ha₁eq : a₁ = 1 - b₁ := by linarith
  have ha₂eq : a₂ = 1 - b₂ := by linarith
  set dx₁ : ℤ := v₁.1 - u₁.1
  set dy₁ : ℤ := v₁.2 - u₁.2
  set dx₂ : ℤ := v₂.1 - u₂.1
  set dy₂ : ℤ := v₂.2 - u₂.2
  have eqx : (u₁.1 : ℝ) + b₁ * (dx₁ : ℝ) = (u₂.1 : ℝ) + b₂ * (dx₂ : ℝ) := by
    have h := hcoords.1
    rw [ha₁eq, ha₂eq] at h
    push_cast [dx₁, dx₂]
    linarith
  have eqy : (u₁.2 : ℝ) + b₁ * (dy₁ : ℝ) = (u₂.2 : ℝ) + b₂ * (dy₂ : ℝ) := by
    have h := hcoords.2
    rw [ha₁eq, ha₂eq] at h
    push_cast [dy₁, dy₂]
    linarith
  have hb1_le : b₁ ≤ 1 := by linarith
  have hb2_le : b₂ ≤ 1 := by linarith
  have hfinish : (b₁ = 0 ∨ b₁ = 1) → (b₂ = 0 ∨ b₂ = 1) →
      ∃ p : ℤ × ℤ, z = triangularEmbed p ∧
        (p = u₁ ∨ p = v₁) ∧ (p = u₂ ∨ p = v₂) := by
    intro h1 h2
    have hz1' : z = triangularEmbed (if b₁ = 0 then u₁ else v₁) := by
      rcases h1 with rfl | rfl
      · simp only [↓reduceIte]; rw [← hzeq₁, ha₁eq]; simp
      · simp only [one_ne_zero, ↓reduceIte]; rw [← hzeq₁, ha₁eq]; simp
    have hz2' : z = triangularEmbed (if b₂ = 0 then u₂ else v₂) := by
      rcases h2 with rfl | rfl
      · simp only [↓reduceIte]; rw [← hzeq₂, ha₂eq]; simp
      · simp only [one_ne_zero, ↓reduceIte]; rw [← hzeq₂, ha₂eq]; simp
    have hp : (if b₁ = 0 then u₁ else v₁) = (if b₂ = 0 then u₂ else v₂) :=
      triangularEmbed_injective (hz1'.symm.trans hz2')
    refine ⟨if b₁ = 0 then u₁ else v₁, hz1', ?_, ?_⟩
    · split_ifs <;> simp
    · rw [hp]; split_ifs <;> simp
  set det : ℤ := dx₁ * dy₂ - dy₁ * dx₂
  by_cases hdet : det = 1 ∨ det = -1
  · have hdet_r : (dx₁ : ℝ) * (dy₂ : ℝ) - (dy₁ : ℝ) * (dx₂ : ℝ) = (det : ℝ) := by
      simp [det]
    have hb1_int : ∃ k : ℤ, b₁ = (k : ℝ) := by
      set num : ℤ := (u₂.1 - u₁.1) * dy₂ - (u₂.2 - u₁.2) * dx₂
      have hcr : b₁ * (det : ℝ) = (num : ℝ) := by
        rw [← hdet_r]; push_cast [num]
        linear_combination (dy₂ : ℝ) * eqx - (dx₂ : ℝ) * eqy
      rcases hdet with hd | hd
      · refine ⟨num, ?_⟩; rw [hd] at hcr; push_cast at hcr ⊢; linarith
      · refine ⟨-num, ?_⟩; rw [hd] at hcr; push_cast at hcr ⊢; linarith
    have hb2_int : ∃ k : ℤ, b₂ = (k : ℝ) := by
      set num : ℤ := dx₁ * (u₁.2 - u₂.2) - dy₁ * (u₁.1 - u₂.1)
      have hcr : b₂ * (det : ℝ) = (num : ℝ) := by
        rw [← hdet_r]; push_cast [num]
        linear_combination (dy₁ : ℝ) * eqx - (dx₁ : ℝ) * eqy
      rcases hdet with hd | hd
      · refine ⟨num, ?_⟩; rw [hd] at hcr; push_cast at hcr ⊢; linarith
      · refine ⟨-num, ?_⟩; rw [hd] at hcr; push_cast at hcr ⊢; linarith
    obtain ⟨k₁, hk₁⟩ := hb1_int
    obtain ⟨k₂, hk₂⟩ := hb2_int
    have hk1_01 : k₁ = 0 ∨ k₁ = 1 := by
      have h0 : (0 : ℤ) ≤ k₁ := by exact_mod_cast (hk₁ ▸ hb₁)
      have h1 : k₁ ≤ 1 := by exact_mod_cast (hk₁ ▸ hb1_le)
      omega
    have hk2_01 : k₂ = 0 ∨ k₂ = 1 := by
      have h0 : (0 : ℤ) ≤ k₂ := by exact_mod_cast (hk₂ ▸ hb₂)
      have h1 : k₂ ≤ 1 := by exact_mod_cast (hk₂ ▸ hb2_le)
      omega
    exact hfinish (by rcases hk1_01 with rfl | rfl <;> simp [hk₁])
      (by rcases hk2_01 with rfl | rfl <;> simp [hk₂])
  · -- Parallel case: `dx₁ * dy₂ - dy₁ * dx₂ = 0`, so `(dx₂, dy₂) = ±(dx₁, dy₁)`.
    have hsub₁ := adj_sub_mem u₁ v₁ h₁
    have hsub₂ := adj_sub_mem u₂ v₂ h₂
    have hpar : (dx₂ = dx₁ ∧ dy₂ = dy₁) ∨ (dx₂ = -dx₁ ∧ dy₂ = -dy₁) := by
      rcases hsub₁ with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ |
        ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;>
      rcases hsub₂ with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩ |
        ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩ <;>
      · simp only [det, dx₁, dy₁, dx₂, dy₂, h1x, h1y, h2x, h2y] at hdet ⊢
        first | exact absurd (by decide) hdet | decide
    have hnz : (dx₁ = 1 ∨ dx₁ = -1) ∨ (dy₁ = 1 ∨ dy₁ = -1) := by
      rcases hsub₁ with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ |
        ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;>
        simp [dx₁, dy₁, h1x, h1y]
    rcases hpar with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩
    · -- Same direction: `(u₁ - u₂) = (b₂ - b₁) d₁`
      have hdiff_int : ∃ k : ℤ, b₂ - b₁ = (k : ℝ) := by
        rcases hnz with (h | h) | (h | h)
        · refine ⟨u₁.1 - u₂.1, ?_⟩; rw [hdx, h] at eqx; push_cast at eqx ⊢; linarith
        · refine ⟨u₂.1 - u₁.1, ?_⟩; rw [hdx, h] at eqx; push_cast at eqx ⊢; linarith
        · refine ⟨u₁.2 - u₂.2, ?_⟩; rw [hdy, h] at eqy; push_cast at eqy ⊢; linarith
        · refine ⟨u₂.2 - u₁.2, ?_⟩; rw [hdy, h] at eqy; push_cast at eqy ⊢; linarith
      obtain ⟨k, hk⟩ := hdiff_int
      have hk_range : k = -1 ∨ k = 0 ∨ k = 1 := by
        have hlo : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ (k : ℝ) by linarith)
        have hhi : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
        omega
      rcases hk_range with rfl | rfl | rfl
      · push_cast at hk; exact hfinish (Or.inr (by linarith)) (Or.inl (by linarith))
      · exfalso
        have hbeq : b₂ = b₁ := by push_cast at hk; linarith
        have hu1 : u₁.1 = u₂.1 := by
          have : (u₁.1 : ℝ) = (u₂.1 : ℝ) := by rw [hdx, hbeq] at eqx; linarith
          exact_mod_cast this
        have hu2 : u₁.2 = u₂.2 := by
          have : (u₁.2 : ℝ) = (u₂.2 : ℝ) := by rw [hdy, hbeq] at eqy; linarith
          exact_mod_cast this
        have hu : u₁ = u₂ := Prod.ext hu1 hu2
        have hv : v₁ = v₂ := Prod.ext (by dsimp only [dx₁, dx₂] at hdx; omega)
          (by dsimp only [dy₁, dy₂] at hdy; omega)
        exact hne (by rw [hu, hv])
      · push_cast at hk; exact hfinish (Or.inl (by linarith)) (Or.inr (by linarith))
    · -- Opposite direction: `(u₁ - u₂) = -(b₁ + b₂) d₁`
      have hsum_int : ∃ k : ℤ, b₁ + b₂ = (k : ℝ) := by
        rcases hnz with (h | h) | (h | h)
        · refine ⟨u₂.1 - u₁.1, ?_⟩; rw [hdx, h] at eqx; push_cast at eqx ⊢; linarith
        · refine ⟨u₁.1 - u₂.1, ?_⟩; rw [hdx, h] at eqx; push_cast at eqx ⊢; linarith
        · refine ⟨u₂.2 - u₁.2, ?_⟩; rw [hdy, h] at eqy; push_cast at eqy ⊢; linarith
        · refine ⟨u₁.2 - u₂.2, ?_⟩; rw [hdy, h] at eqy; push_cast at eqy ⊢; linarith
      obtain ⟨k, hk⟩ := hsum_int
      have hk_range : k = 0 ∨ k = 1 ∨ k = 2 := by
        have hlo : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by linarith)
        have hhi : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith)
        omega
      rcases hk_range with rfl | rfl | rfl
      · push_cast at hk; exact hfinish (Or.inl (by linarith)) (Or.inl (by linarith))
      · exfalso
        have hbsum : b₁ + b₂ = 1 := by push_cast at hk; linarith
        have h1 : (u₁.1 : ℝ) + (dx₁ : ℝ) = (u₂.1 : ℝ) := by
          rw [hdx] at eqx; push_cast at eqx
          linear_combination eqx - (dx₁ : ℝ) * hbsum
        have h2 : (u₁.2 : ℝ) + (dy₁ : ℝ) = (u₂.2 : ℝ) := by
          rw [hdy] at eqy; push_cast at eqy
          linear_combination eqy - (dy₁ : ℝ) * hbsum
        have hv1 : v₁ = u₂ := Prod.ext (by
          have : (v₁.1 : ℝ) = (u₂.1 : ℝ) := by push_cast [dx₁] at h1; linarith
          exact_mod_cast this) (by
          have : (v₁.2 : ℝ) = (u₂.2 : ℝ) := by push_cast [dy₁] at h2; linarith
          exact_mod_cast this)
        have hv1_1 : v₁.1 = u₂.1 := congrArg Prod.fst hv1
        have hv1_2 : v₁.2 = u₂.2 := congrArg Prod.snd hv1
        have hv2 : v₂ = u₁ := Prod.ext (by dsimp only [dx₁, dx₂] at hdx; omega)
          (by dsimp only [dy₁, dy₂] at hdy; omega)
        exact hne (by rw [hv1, hv2, Set.pair_comm])
      · push_cast at hk; exact hfinish (Or.inr (by linarith)) (Or.inr (by linarith))

/-- A lattice site center lies on `primalSeg u v` (for adjacent `u, v`) iff it is `u` or `v`. -/
theorem triangularEmbed_mem_primalSeg_iff {u v p : ℤ × ℤ}
    (h : SimpleGraph.triangularLatticeGraph.Adj u v) :
    triangularEmbed p ∈ primalSeg u v ↔ p = u ∨ p = v := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    have hc := congrArg triangularCoords heq
    simp only [triangularCoords_add, triangularCoords_smul, triangularCoords_triangularEmbed,
      Prod.mk.injEq] at hc
    have hae : a = 1 - b := by linarith
    have hble : b ≤ 1 := by linarith
    have hsub := adj_sub_mem u v h
    have hb01 : b = 0 ∨ b = 1 := by
      have hint : ∃ k : ℤ, b = (k : ℝ) := by
        rcases hsub with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ |
          ⟨hx, _⟩ | ⟨hx, _⟩
        · refine ⟨p.1 - u.1, ?_⟩
          have : (v.1 : ℝ) - (u.1 : ℝ) = 1 := by exact_mod_cast hx
          have h1 := hc.1; rw [hae] at h1; push_cast; nlinarith
        · refine ⟨u.1 - p.1, ?_⟩
          have : (v.1 : ℝ) - (u.1 : ℝ) = -1 := by exact_mod_cast hx
          have h1 := hc.1; rw [hae] at h1; push_cast; nlinarith
        · refine ⟨p.2 - u.2, ?_⟩
          have : (v.2 : ℝ) - (u.2 : ℝ) = 1 := by exact_mod_cast hy
          have h2 := hc.2; rw [hae] at h2; push_cast; nlinarith
        · refine ⟨u.2 - p.2, ?_⟩
          have : (v.2 : ℝ) - (u.2 : ℝ) = -1 := by exact_mod_cast hy
          have h2 := hc.2; rw [hae] at h2; push_cast; nlinarith
        · refine ⟨p.1 - u.1, ?_⟩
          have : (v.1 : ℝ) - (u.1 : ℝ) = 1 := by exact_mod_cast hx
          have h1 := hc.1; rw [hae] at h1; push_cast; nlinarith
        · refine ⟨u.1 - p.1, ?_⟩
          have : (v.1 : ℝ) - (u.1 : ℝ) = -1 := by exact_mod_cast hx
          have h1 := hc.1; rw [hae] at h1; push_cast; nlinarith
      obtain ⟨k, hk⟩ := hint
      have h0 : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hb)
      have h1 : k ≤ 1 := by exact_mod_cast (hk ▸ hble)
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [hk]
    rcases hb01 with rfl | rfl
    · left; exact (triangularEmbed_injective (by rw [← heq, hae]; simp)).symm
    · right; exact (triangularEmbed_injective (by rw [← heq, hae]; simp)).symm
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Recursive piecewise-linear complex embedding of a walk in `SimpleGraph.triangularLatticeGraph`
on `[0, 1]`. -/
noncomputable def walkEmbed {u v : ℤ × ℤ} :
    SimpleGraph.triangularLatticeGraph.Walk u v → ℝ → ℂ
  | .nil, _ => triangularEmbed u
  | @SimpleGraph.Walk.cons _ _ a b c _ w, t =>
      if t ≤ 1 / 2 then
        ((1 - 2 * t : ℝ) : ℂ) * triangularEmbed a + ((2 * t : ℝ) : ℂ) * triangularEmbed b
      else
        walkEmbed w (2 * t - 1)

@[simp]
theorem walkEmbed_zero {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v) :
    walkEmbed w 0 = triangularEmbed u := by
  cases w <;> simp [walkEmbed]

@[simp]
theorem walkEmbed_one {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v) :
    walkEmbed w 1 = triangularEmbed v := by
  induction w with
  | nil => simp [walkEmbed]
  | cons _ w ih =>
    simp only [walkEmbed, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact ih

theorem continuousOn_walkEmbed {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v) :
    ContinuousOn (walkEmbed w) (Icc 0 1) := by
  induction w with
  | nil => exact continuousOn_const
  | @cons a b c _ w ih =>
    have hleft : ContinuousOn
        (fun t : ℝ ↦ ((1 - 2 * t : ℝ) : ℂ) * triangularEmbed a +
          ((2 * t : ℝ) : ℂ) * triangularEmbed b) (Icc 0 (1 / 2)) :=
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).mul
        continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const) |>.continuousOn
    have hright : ContinuousOn (fun t : ℝ ↦ walkEmbed w (2 * t - 1)) (Icc (1 / 2) 1) :=
      ih.comp (continuous_const.mul continuous_id |>.sub continuous_const).continuousOn
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hglue : ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) * triangularEmbed a +
        ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) * triangularEmbed b =
        walkEmbed w (2 * (1 / 2) - 1) := by
      norm_num [walkEmbed_zero]
    have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
      ext t; simp only [mem_Icc, mem_union]; constructor <;> intro h
      · by_cases ht : t ≤ 1 / 2
        · exact Or.inl ⟨h.1, ht⟩
        · exact Or.inr ⟨le_of_not_ge ht, h.2⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hleft.congr (fun t ht ↦ by simp only [walkEmbed, ht.2, ↓reduceIte])
    · refine hright.congr (fun t ht ↦ ?_)
      by_cases hle : t ≤ 1 / 2
      · have heq : t = 1 / 2 := le_antisymm hle ht.1
        subst heq; simp only [walkEmbed, le_refl, ↓reduceIte]; exact hglue
      · simp only [walkEmbed, hle, ↓reduceIte]

/-- Every point on `walkEmbed w` (for `t ∈ [0, 1]`) either equals `triangularEmbed u` (if `w` is
nil) or lies on `primalSeg a b` for an adjacent pair `a, b ∈ w.support`. -/
theorem walkEmbed_mem_primalSeg {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (walkEmbed w t = triangularEmbed u ∧ u ∈ w.support) ∨
    ∃ a b : ℤ × ℤ, SimpleGraph.triangularLatticeGraph.Adj a b ∧
      a ∈ w.support ∧ b ∈ w.support ∧ walkEmbed w t ∈ primalSeg a b := by
  induction w generalizing t with
  | nil =>
    left; exact ⟨by simp [walkEmbed], by simp⟩
  | @cons a b c hadj w ih =>
    by_cases hle : t ≤ 1 / 2
    · right
      refine ⟨a, b, hadj, by simp, by simp [SimpleGraph.Walk.start_mem_support], ?_⟩
      simp only [walkEmbed, hle, ↓reduceIte]
      refine ⟨1 - 2 * t, 2 * t, by linarith, by linarith [ht.1], by ring, ?_⟩
      simp [Complex.real_smul]
    · simp only [walkEmbed, hle, ↓reduceIte]
      have ht' : 2 * t - 1 ∈ Icc 0 1 := ⟨by linarith, by linarith [ht.2]⟩
      rcases ih ht' with ⟨heq, hmem⟩ | ⟨x, y, hxy, hx, hy, hseg⟩
      · right
        refine ⟨a, b, hadj, by simp, by simp [SimpleGraph.Walk.start_mem_support], ?_⟩
        rw [heq]; exact right_mem_segment ℝ _ _
      · right
        exact ⟨x, y, hxy, by simp [hx], by simp [hy], hseg⟩

/-- If the straight-line embeddings of two walks intersect, the walks share a lattice vertex. -/
theorem walk_share_vertex_of_walkEmbed_inter {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (w₁ : SimpleGraph.triangularLatticeGraph.Walk u₁ v₁)
    (w₂ : SimpleGraph.triangularLatticeGraph.Walk u₂ v₂)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (heq : walkEmbed w₁ s = walkEmbed w₂ t) :
    ∃ p : ℤ × ℤ, p ∈ w₁.support ∧ p ∈ w₂.support := by
  rcases walkEmbed_mem_primalSeg w₁ hs with
    ⟨h1, hu1⟩ | ⟨a₁, b₁, hadj₁, ha₁, hb₁, hseg₁⟩
  · rcases walkEmbed_mem_primalSeg w₂ ht with
      ⟨h2, hu2⟩ | ⟨a₂, b₂, hadj₂, ha₂, hb₂, hseg₂⟩
    · have hp : u₁ = u₂ := triangularEmbed_injective (h1.symm.trans (heq.trans h2))
      exact ⟨u₁, hu1, hp ▸ hu2⟩
    · rw [← heq, h1, triangularEmbed_mem_primalSeg_iff hadj₂] at hseg₂
      rcases hseg₂ with h | h
      · exact ⟨u₁, hu1, h ▸ ha₂⟩
      · exact ⟨u₁, hu1, h ▸ hb₂⟩
  · rcases walkEmbed_mem_primalSeg w₂ ht with
      ⟨h2, hu2⟩ | ⟨a₂, b₂, hadj₂, ha₂, hb₂, hseg₂⟩
    · rw [heq, h2, triangularEmbed_mem_primalSeg_iff hadj₁] at hseg₁
      rcases hseg₁ with h | h
      · exact ⟨u₂, h ▸ ha₁, hu2⟩
      · exact ⟨u₂, h ▸ hb₁, hu2⟩
    · by_cases hset : ({a₁, b₁} : Set (ℤ × ℤ)) = {a₂, b₂}
      · have hmem : a₁ ∈ ({a₂, b₂} : Set (ℤ × ℤ)) :=
          hset ▸ Set.mem_insert a₁ {b₁}
        rcases hmem with rfl | rfl
        · exact ⟨a₁, ha₁, ha₂⟩
        · exact ⟨a₁, ha₁, hb₂⟩
      · obtain ⟨p, -, hp1, hp2⟩ :=
          primalSeg_inter_subset_endpoints hadj₁ hadj₂ hset hseg₁ (heq ▸ hseg₂)
        exact ⟨p, by rcases hp1 with rfl | rfl <;> assumption,
          by rcases hp2 with rfl | rfl <;> assumption⟩

/-- Affine distance-squared comparison: a point in `V₁(u)` moved strictly toward `c_u` has `u`
as its unique closest triangular-lattice site. -/
theorem norm_sub_lt_of_mem_voronoi_convex {u v : ℤ × ℤ} (huv : u ≠ v)
    {p : ℂ} (hp : p ∈ triangularVoronoiCell 1 u) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ‖((1 - t) • p + t • triangularEmbed u) - triangularEmbed u‖ <
      ‖((1 - t) • p + t • triangularEmbed u) - triangularEmbed v‖ := by
  set q := (1 - t) • p + t • triangularEmbed u
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : 0 < t := ht.1
  have hp_sq : ‖p - triangularEmbed u‖ ^ 2 ≤ ‖p - triangularEmbed v‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                     simpa [dist_eq_norm] using hp v)
  have hcu_sq : (0 : ℝ) < ‖triangularEmbed u - triangularEmbed v‖ ^ 2 := by
    have hne : triangularEmbed u - triangularEmbed v ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ huv (triangularEmbed_injective h))
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hdiff : ‖q - triangularEmbed v‖ ^ 2 - ‖q - triangularEmbed u‖ ^ 2 =
      (1 - t) * (‖p - triangularEmbed v‖ ^ 2 - ‖p - triangularEmbed u‖ ^ 2) +
      t * ‖triangularEmbed u - triangularEmbed v‖ ^ 2 := by
    simp only [q, Complex.sq_norm, Complex.normSq_apply, Complex.real_smul,
      sub_re, sub_im, add_re, add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hpos : 0 < ‖q - triangularEmbed v‖ ^ 2 - ‖q - triangularEmbed u‖ ^ 2 := by
    rw [hdiff]; nlinarith
  nlinarith [norm_nonneg (q - triangularEmbed u), norm_nonneg (q - triangularEmbed v)]

/-- The exact 3 closest sites to `hexEmbed z` are `hexFace z 0, hexFace z 1, hexFace z 2`. -/
theorem dist_hexEmbed_eq_iff (z : HexVertex) (u : ℤ × ℤ) :
    dist (hexEmbed z) (triangularEmbed u) = 1 / Real.sqrt 3 ↔
      u = hexFace z 0 ∨ u = hexFace z 1 ∨ u = hexFace z 2 := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_hp.ne'
  have h0_dist : ∀ j : Fin 3, dist (hexEmbed z) (triangularEmbed (hexFace z j)) =
      1 / Real.sqrt 3 := by
    intro j
    rw [dist_eq_norm]
    have hsq : ‖hexEmbed z - triangularEmbed (hexFace z j)‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rcases z with ⟨p, b⟩
      cases b <;> fin_cases j <;>
        · simp [triangularEmbed_add]
          field_simp; nlinarith [sqrt3_sq_hp]
    have hpos : 0 ≤ 1 / Real.sqrt 3 := by positivity
    nlinarith [norm_nonneg (hexEmbed z - triangularEmbed (hexFace z j))]
  constructor
  · intro hdist
    set a := hexFace z 0
    by_cases hua : u = a
    · exact Or.inl hua
    · have hnorm_ua : ‖triangularEmbed (u - a)‖ < Real.sqrt 3 := by
        have htri : ‖triangularEmbed (u - a)‖ ≤
            ‖(hexEmbed z - triangularEmbed a)‖ + ‖hexEmbed z - triangularEmbed u‖ := by
          have : triangularEmbed (u - a) =
              (hexEmbed z - triangularEmbed a) - (hexEmbed z - triangularEmbed u) := by
            rw [triangularEmbed_sub]; ring
          rw [this]; exact norm_sub_le _ _
        have hd1 : ‖hexEmbed z - triangularEmbed a‖ = 1 / Real.sqrt 3 := by
          simpa [dist_eq_norm] using h0_dist 0
        have hd2 : ‖hexEmbed z - triangularEmbed u‖ = 1 / Real.sqrt 3 := by
          simpa [dist_eq_norm] using hdist
        have hlt : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 < Real.sqrt 3 := by
          rw [← two_mul, mul_one_div, div_lt_iff₀ sqrt3_pos_hp, sqrt3_sq_hp]; norm_num
        linarith
      have hadj : SimpleGraph.triangularLatticeGraph.Adj 0 (u - a) := by
        by_contra hnot
        have hge := sqrt_three_le_norm_triangularEmbed_of_not_adj
          (sub_ne_zero.mpr hua) hnot
        linarith
      have hmem : u - a ∈ SimpleGraph.triangularNeighbors 0 :=
        SimpleGraph.mem_triangularNeighbors.mpr hadj
      rw [SimpleGraph.triangularNeighbors_def] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.fst_zero, Prod.snd_zero,
        zero_add, zero_sub] at hmem
      have hsq_u : ‖hexEmbed z - triangularEmbed u‖ ^ 2 = 1 / 3 := by
        rw [← dist_eq_norm, hdist, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hu_eq : u = a + (u - a) := by ext <;> simp
      rcases z with ⟨p, b⟩
      cases b
      · -- z = (p, false), a = p + (1, 1)
        rcases hmem with hd | hd | hd | hd | hd | hd
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_false_zero, hexEmbed_false, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · right; left; rw [hu_eq, hd]; ext <;> simp [a]
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_false_zero, hexEmbed_false, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_false_zero, hexEmbed_false, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_false_zero, hexEmbed_false, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · right; right; rw [hu_eq, hd]; ext <;> simp [a]
      · -- z = (p, true), a = p + (1, 1)
        rcases hmem with hd | hd | hd | hd | hd | hd
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_true_zero, hexEmbed_true, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_true_zero, hexEmbed_true, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_true_zero, hexEmbed_true, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · right; right; rw [hu_eq, hd]; ext <;> simp [a]
        · exfalso; rw [hu_eq, hd] at hsq_u
          simp only [a, hexFace_true_zero, hexEmbed_true, Complex.sq_norm, Complex.normSq_apply,
            triangularEmbed_add, sub_re, sub_im, add_re, add_im, re_triangularEmbed,
            im_triangularEmbed] at hsq_u
          push_cast at hsq_u; field_simp at hsq_u; nlinarith [sqrt3_sq_hp]
        · right; left; rw [hu_eq, hd]; ext <;> simp [a]
  · rintro (rfl | rfl | rfl)
    · exact h0_dist 0
    · exact h0_dist 1
    · exact h0_dist 2

theorem hexEmbed_mem_voronoi_iff (z : HexVertex) (u : ℤ × ℤ) :
    hexEmbed z ∈ triangularVoronoiCell 1 u ↔
      u = hexFace z 0 ∨ u = hexFace z 1 ∨ u = hexFace z 2 := by
  constructor
  · intro hu
    have hle1 : dist (hexEmbed z) (triangularEmbed u) ≤
        dist (hexEmbed z) (triangularEmbed (hexFace z 0)) := by
      simpa using hu (hexFace z 0)
    have hle2 : dist (hexEmbed z) (triangularEmbed (hexFace z 0)) ≤
        dist (hexEmbed z) (triangularEmbed u) := by
      simpa using hexEmbed_mem_voronoi_hexFace z 0 u
    have heq : dist (hexEmbed z) (triangularEmbed u) = 1 / Real.sqrt 3 := by
      rw [le_antisymm hle1 hle2]
      exact (dist_hexEmbed_eq_iff z (hexFace z 0)).mpr (Or.inl rfl)
    exact (dist_hexEmbed_eq_iff z u).mp heq
  · rintro (rfl | rfl | rfl) <;> exact hexEmbed_mem_voronoi_hexFace z _

/-- Directed edge of the dual hexagonal lattice: vertex `z` and outgoing direction `j : Fin 3`. -/
abbrev HexDirEdge := HexVertex × Fin 3

/-- Target vertex of a directed dual edge. -/
def hexTarget (e : HexDirEdge) : HexVertex := hexNeighbor e.1 e.2

theorem hexTarget_def (e : HexDirEdge) : hexTarget e = hexNeighbor e.1 e.2 := rfl

/-- Reversal of a directed dual edge. -/
def hexRev (e : HexDirEdge) : HexDirEdge := (hexNeighbor e.1 e.2, hexRevIdx e.1 e.2)

theorem hexRev_def (e : HexDirEdge) : hexRev e = (hexNeighbor e.1 e.2, hexRevIdx e.1 e.2) := rfl

/-- Face on the left of a directed dual edge. -/
def hexLeft (e : HexDirEdge) : ℤ × ℤ := hexFace e.1 e.2

theorem hexLeft_def (e : HexDirEdge) : hexLeft e = hexFace e.1 e.2 := rfl

/-- Face on the right of a directed dual edge. -/
def hexRight (e : HexDirEdge) : ℤ × ℤ := hexFace e.1 (e.2 + 2)

theorem hexRight_def (e : HexDirEdge) : hexRight e = hexFace e.1 (e.2 + 2) := rfl

/-- Face behind a directed dual edge (at its source vertex). -/
def hexBack (e : HexDirEdge) : ℤ × ℤ := hexFace e.1 (e.2 + 1)

theorem hexBack_def (e : HexDirEdge) : hexBack e = hexFace e.1 (e.2 + 1) := rfl

/-- Straight-line dual segment of a directed dual edge. -/
noncomputable def dualSeg (e : HexDirEdge) : Set ℂ :=
  segment ℝ (hexEmbed e.1) (hexEmbed (hexTarget e))

theorem dualSeg_def (e : HexDirEdge) :
    dualSeg e = segment ℝ (hexEmbed e.1) (hexEmbed (hexTarget e)) := rfl

/-- Midpoint of a directed dual edge. -/
noncomputable def hexMidpoint (e : HexDirEdge) : ℂ :=
  ((1 : ℝ) / 2) • (hexEmbed e.1 + hexEmbed (hexTarget e))

theorem hexMidpoint_def (e : HexDirEdge) :
    hexMidpoint e = ((1 : ℝ) / 2) • (hexEmbed e.1 + hexEmbed (hexTarget e)) := rfl

@[simp]
theorem hexRev_hexRev (e : HexDirEdge) : hexRev (hexRev e) = e := by
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  cases b <;> fin_cases j <;> simp [hexRev]

@[simp]
theorem hexTarget_hexRev (e : HexDirEdge) : hexTarget (hexRev e) = e.1 :=
  hexNeighbor_rev e.1 e.2

@[simp]
theorem hexLeft_hexRev (e : HexDirEdge) : hexLeft (hexRev e) = hexRight e :=
  (hexFace_rev_left_right e.1 e.2).1

@[simp]
theorem hexRight_hexRev (e : HexDirEdge) : hexRight (hexRev e) = hexLeft e :=
  (hexFace_rev_left_right e.1 e.2).2

theorem hexLeft_ne_hexRight (e : HexDirEdge) : hexLeft e ≠ hexRight e := by
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  cases b <;> fin_cases j <;> simp [hexLeft, hexRight, Prod.ext_iff]

theorem hexLeft_adj_hexRight (e : HexDirEdge) :
    SimpleGraph.triangularLatticeGraph.Adj (hexLeft e) (hexRight e) := by
  rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def]
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  cases b <;> fin_cases j <;> simp [hexLeft, hexRight]

theorem hexFace_adj_hexFace (z : HexVertex) {i j : Fin 3} (hij : i ≠ j) :
    SimpleGraph.triangularLatticeGraph.Adj (hexFace z i) (hexFace z j) := by
  rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def]
  rcases z with ⟨⟨m, n⟩, b⟩
  cases b <;> fin_cases i <;> fin_cases j <;> simp_all

theorem hexFace_injective (z : HexVertex) : Function.Injective (hexFace z) := by
  intro i j hij
  by_contra hne
  exact (hexFace_adj_hexFace z hne).ne hij

theorem hexNeighbor_injective (z : HexVertex) : Function.Injective (hexNeighbor z) := by
  intro i j hij
  rcases z with ⟨⟨m, n⟩, b⟩
  cases b <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem hexMidpoint_eq_primal_midpoint (e : HexDirEdge) :
    hexMidpoint e =
      ((1 : ℝ) / 2) • (triangularEmbed (hexLeft e) + triangularEmbed (hexRight e)) := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_hp.ne'
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  cases b <;> fin_cases j <;>
    · apply Complex.ext <;>
      · simp [hexMidpoint, hexTarget, hexLeft, hexRight, Complex.real_smul]
        field_simp; nlinarith [sqrt3_sq_hp]

@[simp]
theorem hexMidpoint_hexRev (e : HexDirEdge) : hexMidpoint (hexRev e) = hexMidpoint e := by
  simp [hexMidpoint, hexTarget, hexRev, add_comm]

theorem dualSeg_hexRev (e : HexDirEdge) : dualSeg (hexRev e) = dualSeg e := by
  simp [dualSeg, hexTarget, hexRev, segment_symm]

theorem dualSeg_subset_voronoi_left (e : HexDirEdge) :
    dualSeg e ⊆ triangularVoronoiCell 1 (hexLeft e) := by
  have h1 : hexEmbed e.1 ∈ triangularVoronoiCell 1 (hexLeft e) :=
    hexEmbed_mem_voronoi_hexFace e.1 e.2
  have h2 : hexEmbed (hexTarget e) ∈ triangularVoronoiCell 1 (hexLeft e) := by
    have h := hexEmbed_mem_voronoi_hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2)
    simpa only [hexTarget, hexLeft, (hexFace_rev_left_right e.1 e.2).2] using h
  exact (convex_triangularVoronoiCell 1 (hexLeft e)).segment_subset h1 h2

theorem dualSeg_subset_voronoi_right (e : HexDirEdge) :
    dualSeg e ⊆ triangularVoronoiCell 1 (hexRight e) := by
  rw [← dualSeg_hexRev, ← hexLeft_hexRev]
  exact dualSeg_subset_voronoi_left (hexRev e)

theorem hexBack_ne_target_back (e : HexDirEdge) :
    hexBack e ≠ hexBack (hexRev e) := by
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  cases b <;> fin_cases j <;> simp [hexBack, hexRev, Prod.ext_iff]

/-- An interior point of `dualSeg e` belongs to `triangularVoronoiCell 1 u` iff `u` is `hexLeft e`
or `hexRight e`. -/
theorem openDualSeg_mem_voronoi_iff (e : HexDirEdge) {p : ℂ}
    (hp : p ∈ openSegment ℝ (hexEmbed e.1) (hexEmbed (hexTarget e))) (u : ℤ × ℤ) :
    p ∈ triangularVoronoiCell 1 u ↔ u = hexLeft e ∨ u = hexRight e := by
  constructor
  · intro hu
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    by_contra hnot
    push Not at hnot
    have hnot_both : ¬(hexEmbed e.1 ∈ triangularVoronoiCell 1 u ∧
        hexEmbed (hexTarget e) ∈ triangularVoronoiCell 1 u) := by
      rintro ⟨h1, h2⟩
      rw [hexEmbed_mem_voronoi_iff] at h1 h2
      have h1' : u = hexBack e := by
        rcases e with ⟨z, j⟩
        fin_cases j <;> simp only [hexLeft, hexRight, hexBack] at hnot ⊢ <;>
          rcases h1 with rfl | rfl | rfl <;> simp_all
      have h2' : u = hexBack (hexRev e) := by
        have hj : ∀ k : Fin 3, hexFace (hexTarget e) k = hexLeft (hexRev e) ∨
            hexFace (hexTarget e) k = hexRight (hexRev e) ∨
            hexFace (hexTarget e) k = hexBack (hexRev e) := by
          intro k
          have : k = hexRevIdx e.1 e.2 ∨ k = hexRevIdx e.1 e.2 + 2 ∨
              k = hexRevIdx e.1 e.2 + 1 := by
            generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> fin_cases k <;> decide
          rcases this with rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        rcases h2 with rfl | rfl | rfl
        · rcases hj 0 with h | h | h
          · exact absurd (by simpa using h) hnot.2
          · exact absurd (by simpa using h) hnot.1
          · exact h
        · rcases hj 1 with h | h | h
          · exact absurd (by simpa using h) hnot.2
          · exact absurd (by simpa using h) hnot.1
          · exact h
        · rcases hj 2 with h | h | h
          · exact absurd (by simpa using h) hnot.2
          · exact absurd (by simpa using h) hnot.1
          · exact h
      exact hexBack_ne_target_back e (h1'.symm.trans h2')
    set cL := triangularEmbed (hexLeft e)
    set cU := triangularEmbed u
    set x := hexEmbed e.1
    set y := hexEmbed (hexTarget e)
    have hL1 : x ∈ triangularVoronoiCell 1 (hexLeft e) :=
      dualSeg_subset_voronoi_left e (left_mem_segment ℝ x y)
    have hL2 : y ∈ triangularVoronoiCell 1 (hexLeft e) :=
      dualSeg_subset_voronoi_left e (right_mem_segment ℝ x y)
    have hge1 : ‖x - cL‖ ^ 2 ≤ ‖x - cU‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                       simpa [dist_eq_norm] using hL1 u)
    have hge2 : ‖y - cL‖ ^ 2 ≤ ‖y - cU‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                       simpa [dist_eq_norm] using hL2 u)
    have hstrict : ‖x - cL‖ ^ 2 < ‖x - cU‖ ^ 2 ∨ ‖y - cL‖ ^ 2 < ‖y - cU‖ ^ 2 := by
      by_contra hle; push Not at hle
      have heq1 : dist x (triangularEmbed u) = dist x (triangularEmbed (hexLeft e)) := by
        have hsq : ‖x - cU‖ ^ 2 = ‖x - cL‖ ^ 2 := le_antisymm hle.1 hge1
        simpa [dist_eq_norm, cU, cL] using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have heq2 : dist y (triangularEmbed u) = dist y (triangularEmbed (hexLeft e)) := by
        have hsq : ‖y - cU‖ ^ 2 = ‖y - cL‖ ^ 2 := le_antisymm hle.2 hge2
        simpa [dist_eq_norm, cU, cL] using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact hnot_both
        ⟨fun w ↦ by simpa [heq1] using hL1 w, fun w ↦ by simpa [heq2] using hL2 w⟩
    have haff : ‖(a • x + b • y) - cU‖ ^ 2 - ‖(a • x + b • y) - cL‖ ^ 2 =
        a * (‖x - cU‖ ^ 2 - ‖x - cL‖ ^ 2) + b * (‖y - cU‖ ^ 2 - ‖y - cL‖ ^ 2) := by
      have hae : a = 1 - b := by linarith
      rw [hae]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul,
        sub_re, sub_im, add_re, add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    have hpos : 0 < ‖(a • x + b • y) - cU‖ ^ 2 - ‖(a • x + b • y) - cL‖ ^ 2 := by
      rw [haff]
      rcases hstrict with hs | hs <;> nlinarith
    have hle_u : ‖(a • x + b • y) - cU‖ ^ 2 ≤ ‖(a • x + b • y) - cL‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                       simpa [dist_eq_norm] using hu (hexLeft e))
    linarith
  · rintro (rfl | rfl)
    · exact dualSeg_subset_voronoi_left e (openSegment_subset_segment ℝ _ _ hp)
    · exact dualSeg_subset_voronoi_right e (openSegment_subset_segment ℝ _ _ hp)

/-- Distinct undirected dual edges share the same unordered face pair iff they are equal or
reverses. -/
theorem hexDirEdge_eq_or_rev_of_faces_eq {e₁ e₂ : HexDirEdge}
    (h : ({hexLeft e₁, hexRight e₁} : Set (ℤ × ℤ)) = {hexLeft e₂, hexRight e₂}) :
    e₁ = e₂ ∨ e₁ = hexRev e₂ := by
  have h1 : (hexLeft e₁ = hexLeft e₂ ∧ hexRight e₁ = hexRight e₂) ∨
      (hexLeft e₁ = hexRight e₂ ∧ hexRight e₁ = hexLeft e₂) := by
    have hm1 : hexLeft e₁ ∈ ({hexLeft e₂, hexRight e₂} : Set (ℤ × ℤ)) :=
      h ▸ mem_insert _ _
    have hm2 : hexRight e₁ ∈ ({hexLeft e₂, hexRight e₂} : Set (ℤ × ℤ)) :=
      h ▸ mem_insert_of_mem _ rfl
    rcases hm1 with hL | hL <;> rcases hm2 with hR | hR
    · exact absurd (hL.trans hR.symm) (hexLeft_ne_hexRight e₁)
    · exact Or.inl ⟨hL, hR⟩
    · exact Or.inr ⟨hL, hR⟩
    · exact absurd (hL.trans hR.symm) (hexLeft_ne_hexRight e₁)
  have hsame : ∀ a b : HexDirEdge,
      hexLeft a = hexLeft b → hexRight a = hexRight b → a = b := by
    rintro ⟨⟨⟨m₁, n₁⟩, b₁⟩, j₁⟩ ⟨⟨⟨m₂, n₂⟩, b₂⟩, j₂⟩ hL hR
    cases b₁ <;> cases b₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [hexLeft, hexRight, Prod.ext_iff] at hL hR <;>
      first | (exfalso; omega) |
        (refine Prod.ext (Prod.ext (Prod.ext (by dsimp only; omega)
          (by dsimp only; omega)) rfl) rfl)
  rcases h1 with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact Or.inl (hsame e₁ e₂ hL hR)
  · exact Or.inr (hsame e₁ (hexRev e₂) (by simpa using hL) (by simpa using hR))

/-- Distinct undirected dual edges intersect only at shared endpoints. -/
theorem dualSeg_inter_subset_endpoints {e₁ e₂ : HexDirEdge}
    (hne : e₁ ≠ e₂) (hrev : e₁ ≠ hexRev e₂) {p : ℂ}
    (hp₁ : p ∈ dualSeg e₁) (hp₂ : p ∈ dualSeg e₂) :
    (p = hexEmbed e₁.1 ∨ p = hexEmbed (hexTarget e₁)) ∧
    (p = hexEmbed e₂.1 ∨ p = hexEmbed (hexTarget e₂)) := by
  have hnot_open : ∀ a b : HexDirEdge, a ≠ b → a ≠ hexRev b →
      p ∈ openSegment ℝ (hexEmbed a.1) (hexEmbed (hexTarget a)) →
      p ∈ dualSeg b → False := by
    intro a b hab har hop hdb
    by_cases hend : p = hexEmbed b.1 ∨ p = hexEmbed (hexTarget b)
    · rcases hend with rfl | rfl
      · have h0 := (openDualSeg_mem_voronoi_iff a hop (hexFace b.1 0)).mp
          (hexEmbed_mem_voronoi_hexFace b.1 0)
        have h1 := (openDualSeg_mem_voronoi_iff a hop (hexFace b.1 1)).mp
          (hexEmbed_mem_voronoi_hexFace b.1 1)
        have h2 := (openDualSeg_mem_voronoi_iff a hop (hexFace b.1 2)).mp
          (hexEmbed_mem_voronoi_hexFace b.1 2)
        have hinj := hexFace_injective b.1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
        · exact absurd (hinj (h0.trans h2.symm)) (by decide)
        · exact absurd (hinj (h1.trans h2.symm)) (by decide)
        · exact absurd (hinj (h1.trans h2.symm)) (by decide)
        · exact absurd (hinj (h0.trans h2.symm)) (by decide)
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
      · have h0 := (openDualSeg_mem_voronoi_iff a hop (hexFace (hexTarget b) 0)).mp
          (hexEmbed_mem_voronoi_hexFace (hexTarget b) 0)
        have h1 := (openDualSeg_mem_voronoi_iff a hop (hexFace (hexTarget b) 1)).mp
          (hexEmbed_mem_voronoi_hexFace (hexTarget b) 1)
        have h2 := (openDualSeg_mem_voronoi_iff a hop (hexFace (hexTarget b) 2)).mp
          (hexEmbed_mem_voronoi_hexFace (hexTarget b) 2)
        have hinj := hexFace_injective (hexTarget b)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
        · exact absurd (hinj (h0.trans h2.symm)) (by decide)
        · exact absurd (hinj (h1.trans h2.symm)) (by decide)
        · exact absurd (hinj (h1.trans h2.symm)) (by decide)
        · exact absurd (hinj (h0.trans h2.symm)) (by decide)
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
    · have hop2 : p ∈ openSegment ℝ (hexEmbed b.1) (hexEmbed (hexTarget b)) := by
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hdb
        rcases hs.eq_or_lt with rfl | hs'
        · exfalso; exact hend (Or.inr (by rw [show t = 1 by linarith]; simp))
        · rcases ht.eq_or_lt with rfl | ht'
          · exfalso; exact hend (Or.inl (by rw [show s = 1 by linarith]; simp))
          · exact ⟨s, t, hs', ht', hst, rfl⟩
      have hset : ({hexLeft a, hexRight a} : Set (ℤ × ℤ)) = {hexLeft b, hexRight b} := by
        ext u
        simp only [mem_insert_iff, mem_singleton_iff]
        rw [← openDualSeg_mem_voronoi_iff a hop u, openDualSeg_mem_voronoi_iff b hop2 u]
      rcases hexDirEdge_eq_or_rev_of_faces_eq hset with rfl | rfl
      · exact hab rfl
      · exact har rfl
  have h1 : p = hexEmbed e₁.1 ∨ p = hexEmbed (hexTarget e₁) := by
    by_contra hnot
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp₁
    rcases hs.eq_or_lt with rfl | hs'
    · exact hnot (Or.inr (by rw [show t = 1 by linarith]; simp))
    · rcases ht.eq_or_lt with rfl | ht'
      · exact hnot (Or.inl (by rw [show s = 1 by linarith]; simp))
      · exact hnot_open e₁ e₂ hne hrev ⟨s, t, hs', ht', hst, rfl⟩ hp₂
  have h2 : p = hexEmbed e₂.1 ∨ p = hexEmbed (hexTarget e₂) := by
    by_contra hnot
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp₂
    rcases hs.eq_or_lt with rfl | hs'
    · exact hnot (Or.inr (by rw [show t = 1 by linarith]; simp))
    · rcases ht.eq_or_lt with rfl | ht'
      · exact hnot (Or.inl (by rw [show s = 1 by linarith]; simp))
      · exact hnot_open e₂ e₁ hne.symm (fun h ↦ hrev (by rw [h, hexRev_hexRev]))
          ⟨s, t, hs', ht', hst, rfl⟩ hp₁
  exact ⟨h1, h2⟩

/-- A point strictly pulled from a Voronoi cell toward its center lies on no dual edge. -/
theorem convex_toward_center_notMem_dualSeg {u : ℤ × ℤ} {p : ℂ}
    (hp : p ∈ triangularVoronoiCell 1 u) {t : ℝ} (ht : t ∈ Ioc 0 1) (e : HexDirEdge) :
    ((1 - t) • p + t • triangularEmbed u) ∉ dualSeg e := by
  intro hmem
  have hL := dualSeg_subset_voronoi_left e hmem
  have hR := dualSeg_subset_voronoi_right e hmem
  have hne : hexLeft e ≠ u ∨ hexRight e ≠ u := by
    by_contra h; push Not at h
    exact hexLeft_ne_hexRight e (h.1.trans h.2.symm)
  rcases hne with h | h
  · have hlt := norm_sub_lt_of_mem_voronoi_convex h.symm hp ht
    have hge : ‖((1 - t) • p + t • triangularEmbed u) - triangularEmbed (hexLeft e)‖ ≤
        ‖((1 - t) • p + t • triangularEmbed u) - triangularEmbed u‖ := by
      simpa [dist_eq_norm] using hL u
    linarith
  · have hlt := norm_sub_lt_of_mem_voronoi_convex h.symm hp ht
    have hge : ‖((1 - t) • p + t • triangularEmbed u) - triangularEmbed (hexRight e)‖ ≤
        ‖((1 - t) • p + t • triangularEmbed u) - triangularEmbed u‖ := by
      simpa [dist_eq_norm] using hR u
    linarith

/-- For adjacent `u, v`, any point on `primalSeg u v` lies in `V₁(w)` only for `w ∈ {u, v}`. -/
theorem primalSeg_mem_voronoi_subset {u v : ℤ × ℤ}
    (h : SimpleGraph.triangularLatticeGraph.Adj u v)
    {p : ℂ} (hp : p ∈ primalSeg u v) {w : ℤ × ℤ} (hw : p ∈ triangularVoronoiCell 1 w) :
    w = u ∨ w = v := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  set m := ((1 : ℝ) / 2) • (triangularEmbed u + triangularEmbed v)
  have hm : m ∈ triangularVoronoiCell 1 u ∩ triangularVoronoiCell 1 v := by
    have hmid := midpoint_mem_triangularVoronoiCell_of_adj zero_lt_one h
    have hmeq : ((1 / 2 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * triangularEmbed u +
        ((1 : ℝ) : ℂ) * triangularEmbed v) = m := by
      simp only [m, Complex.real_smul, Complex.ofReal_one, one_mul]
    rwa [hmeq] at hmid
  have hm_u : m ∈ triangularVoronoiCell 1 u := hm.1
  have hm_v : m ∈ triangularVoronoiCell 1 v := hm.2
  by_cases hlt : b < 1 / 2
  · -- `a • c_u + b • c_v = (1 - (1 - 2b)) • m + (1 - 2b) • c_u`
    have heq : a • triangularEmbed u + b • triangularEmbed v =
        (1 - (1 - 2 * b)) • m + (1 - 2 * b) • triangularEmbed u := by
      simp only [m, smul_add, smul_smul]; rw [show a = 1 - b by linarith]
      module
    by_contra hne; push Not at hne
    have hstrict := norm_sub_lt_of_mem_voronoi_convex hne.1.symm hm_u
      (⟨by linarith, by linarith⟩ : 1 - 2 * b ∈ Ioc 0 1)
    rw [← heq] at hstrict
    have hge : ‖(a • triangularEmbed u + b • triangularEmbed v) - triangularEmbed w‖ ≤
        ‖(a • triangularEmbed u + b • triangularEmbed v) - triangularEmbed u‖ := by
      simpa [dist_eq_norm] using hw u
    linarith
  · by_cases hgt : 1 / 2 < b
    · have heq : a • triangularEmbed u + b • triangularEmbed v =
          (1 - (2 * b - 1)) • m + (2 * b - 1) • triangularEmbed v := by
        simp only [m, smul_add, smul_smul]; rw [show a = 1 - b by linarith]
        module
      by_contra hne; push Not at hne
      have hstrict := norm_sub_lt_of_mem_voronoi_convex hne.2.symm hm_v
        (⟨by linarith, by linarith⟩ : 2 * b - 1 ∈ Ioc 0 1)
      rw [← heq] at hstrict
      have hge : ‖(a • triangularEmbed u + b • triangularEmbed v) - triangularEmbed w‖ ≤
          ‖(a • triangularEmbed u + b • triangularEmbed v) - triangularEmbed v‖ := by
        simpa [dist_eq_norm] using hw v
      linarith
    · -- Midpoint `b = 1 / 2`: `‖(1/2)x - y‖² = (1/2)‖x - y‖² + (1/2)‖y‖² - (1/4)‖x‖²`.
      have hbe : b = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hae : a = 1 / 2 := by linarith
      have hpm : a • triangularEmbed u + b • triangularEmbed v = m := by
        simp [m, hae, hbe, smul_add]
      rw [hpm] at hw
      by_contra hne; push Not at hne
      set x := triangularEmbed (v - u)
      set y := triangularEmbed (w - u)
      have hx_norm : ‖x‖ = 1 := by
        have h1 := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one u v).mp h
        rw [dist_eq_norm, ← triangularEmbed_sub] at h1
        simpa [x, norm_sub_rev, triangularEmbed_sub] using h1
      have hnorm_ge_one : ∀ q : ℤ × ℤ, q ≠ 0 → (1 : ℝ) ≤ ‖triangularEmbed q‖ ^ 2 := by
        intro q hq
        rw [Complex.sq_norm, Complex.normSq_apply, re_triangularEmbed, im_triangularEmbed]
        have hsq_eq : ((q.1 : ℝ) - (q.2 : ℝ) / 2) * ((q.1 : ℝ) - (q.2 : ℝ) / 2) +
            (Real.sqrt 3 / 2 * (q.2 : ℝ)) * (Real.sqrt 3 / 2 * (q.2 : ℝ)) =
            ((q.1 ^ 2 - q.1 * q.2 + q.2 ^ 2 : ℤ) : ℝ) := by
          push_cast; nlinarith [sqrt3_sq_hp]
        rw [hsq_eq]
        have hpos_int : (1 : ℤ) ≤ q.1 ^ 2 - q.1 * q.2 + q.2 ^ 2 := by
          have h4 : 4 * (q.1 ^ 2 - q.1 * q.2 + q.2 ^ 2) = (2 * q.1 - q.2) ^ 2 + 3 * q.2 ^ 2 := by
            ring
          have hne_z : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
            by_contra h0; push Not at h0; exact hq (Prod.ext h0.1 h0.2)
          rcases hne_z with h1 | h2
          · by_cases hq2 : q.2 = 0
            · rw [hq2]; nlinarith [sq_pos_of_ne_zero h1]
            · nlinarith [sq_nonneg (2 * q.1 - q.2), sq_pos_of_ne_zero hq2]
          · nlinarith [sq_nonneg (2 * q.1 - q.2), sq_pos_of_ne_zero h2]
        exact_mod_cast hpos_int
      have hy_ge : (1 : ℝ) ≤ ‖y‖ ^ 2 := hnorm_ge_one (w - u) (sub_ne_zero.mpr hne.1)
      have hxy_ge : (1 : ℝ) ≤ ‖x - y‖ ^ 2 := by
        have hsub : x - y = triangularEmbed (v - w) := by
          simp only [x, y, triangularEmbed_sub]; ring
        rw [hsub]
        exact hnorm_ge_one (v - w) (sub_ne_zero.mpr hne.2.symm)
      have hid : ‖((1 : ℝ) / 2) • x - y‖ ^ 2 =
          (1 / 2) * ‖x - y‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 - (1 / 4) * ‖x‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, sub_re, sub_im,
          mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      have hmu : ‖m - triangularEmbed u‖ = 1 / 2 := by
        have : m - triangularEmbed u = ((1 : ℝ) / 2) • x := by
          simp only [m, x, triangularEmbed_sub, smul_add, smul_sub]; module
        rw [this, norm_smul, hx_norm, Real.norm_of_nonneg (by norm_num), mul_one]
      have hmw : m - triangularEmbed w = ((1 : ℝ) / 2) • x - y := by
        simp only [m, x, y, triangularEmbed_sub, smul_add]; module
      have hle : ‖m - triangularEmbed w‖ ≤ 1 / 2 := by
        have hle' : ‖m - triangularEmbed w‖ ≤ ‖m - triangularEmbed u‖ := by
          simpa [dist_eq_norm] using hw u
        linarith
      have hsq_le : ‖((1 : ℝ) / 2) • x - y‖ ^ 2 ≤ 1 / 4 := by
        rw [← hmw]; nlinarith [norm_nonneg (m - triangularEmbed w)]
      rw [hid, hx_norm] at hsq_le
      linarith

/-- A primal edge `primalSeg u v` is disjoint from every dual edge `dualSeg e` unless `e`
separates `u` and `v`. -/
theorem primalSeg_disjoint_dualSeg {u v : ℤ × ℤ}
    (h : SimpleGraph.triangularLatticeGraph.Adj u v)
    (e : HexDirEdge) (hne : ({hexLeft e, hexRight e} : Set (ℤ × ℤ)) ≠ {u, v}) :
    Disjoint (primalSeg u v) (dualSeg e) := by
  rw [Set.disjoint_left]
  intro p hp hd
  have hL := primalSeg_mem_voronoi_subset h hp (dualSeg_subset_voronoi_left e hd)
  have hR := primalSeg_mem_voronoi_subset h hp (dualSeg_subset_voronoi_right e hd)
  have hsub : ({hexLeft e, hexRight e} : Set (ℤ × ℤ)) = {u, v} := by
    rcases hL with hL | hL <;> rcases hR with hR | hR
    · exact absurd (hL.trans hR.symm) (hexLeft_ne_hexRight e)
    · rw [hL, hR]
    · rw [hL, hR, Set.pair_comm]
    · exact absurd (hL.trans hR.symm) (hexLeft_ne_hexRight e)
  exact hne hsub

end Planarity

end ProbabilityTheory
