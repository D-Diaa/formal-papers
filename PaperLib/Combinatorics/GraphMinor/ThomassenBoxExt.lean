module

public import PaperLib.Combinatorics.GraphMinor.ThomassenWallBox

/-!
# Box Exterior Geometry and Local Push-Out on a Brick Half-Wall

Complements `ThomassenWallBox` with exterior containment and push-out lemmas for a grid box
`B = [xL, xR] × [yB, yT]` on `W : SimpleGraph.BrickWall G`:

- `BrickWall.octPrefix`: finite prefix of `W.octVerts` up to column `X` (`octPrefix_finite`).
- `BrickWall.octWalkTube_subset_boxExt`: any `octGridGraph` walk avoiding `[xL, xR] × [yB, yT]`
  lifts into `W.boxExt B`.
- `BrickWall.boxExt_exists_walk_to_node`: every `z ∈ W.boxExt B` walks inside `W.boxExt B` to
  an exterior fat node `W.node x' y'`, with `x' ≤ X → z ∈ W.octPrefix X` whenever `X + 1 < B.xL`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

universe u

section BoxExterior

variable {V : Type u} {G : SimpleGraph V}

/-- Finite prefix of `W.octVerts` up to column `X`. -/
def BrickWall.octPrefix (W : BrickWall G) (X : ℕ) : Set V :=
  (⋃ y ≤ X, (W.ray y).1 '' Set.Iio (W.lo (X + 1) y)) ∪
    (⋃ x ≤ X, ⋃ y : ℕ, ⋃ (h : y < x), W.vertInt x y h)

lemma BrickWall.octPrefix_finite (W : BrickWall G) (X : ℕ) : (W.octPrefix X).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine Set.Finite.biUnion (Set.finite_Iic X) fun y _ ↦ ?_
    exact (Set.finite_Iio _).image _
  · refine Set.Finite.biUnion (Set.finite_Iic X) fun x _ ↦ ?_
    have hsub : (⋃ y : ℕ, ⋃ (h : y < x), W.vertInt x y h) ⊆
        ⋃ y ∈ Set.Iio x, {z : V | ∃ h : y < x, z ∈ (W.vert x y h).support} := by
      intro z hz
      simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨y, hy, hzv, -, -⟩ := hz
      exact ⟨y, hy, hy, hzv⟩
    refine (Set.Finite.biUnion (Set.finite_Iio x) fun y hy ↦ ?_).subset hsub
    have heq : {z : V | ∃ h : y < x, z ∈ (W.vert x y h).support} =
        {z : V | z ∈ (W.vert x y hy).support} :=
      Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hy, h⟩⟩
    rw [heq]
    exact (W.vert x y hy).support.finite_toSet

/-- Helper: a ray vertex `(W.ray y).1 k` lies in `boxExt B` if it is outside the box's
row/column span on `W.ray y`. -/
lemma BrickWall.ray_mem_boxExt (W : BrickWall G) (B : BoxSpec) {y k : ℕ}
    (hlo : W.lo y y ≤ k)
    (hout : y < B.yB ∨ B.yT < y ∨
      (y = B.yB ∧ (k < W.uUp B.xL B.yB ∨ W.uUp B.xR B.yB < k)) ∨
      (y = B.yT ∧ (k < W.uDown B.xL B.yT ∨ W.uDown B.xR B.yT < k)) ∨
      (B.yB < y ∧ y < B.yT ∧ (k < W.lo B.xL y ∨ W.hi B.xR y < k))) :
    (W.ray y).1 k ∈ BrickWall.boxExt W B := by
  refine ⟨Or.inl (Set.mem_iUnion.mpr ⟨y, k, hlo, rfl⟩), ?_⟩
  have hno_vert : ∀ x y' (h : y' < x), (W.ray y).1 k ∉ W.vertInt x y' h :=
    fun x y' h ⟨hz, hza, hzb⟩ ↦ W.vert_int_disjoint_ray x y' h _ hz hza hzb y ⟨k, rfl⟩
  have huUp_lt : W.uUp B.xL B.yB < W.uUp B.xR B.yB := by
    have h1 := W.hi_lt_lo (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega)
      (show B.xL < B.xR by have := B.hwidth; omega)
    have h2 := (W.uUp_mem_window B.xL B.yB).2
    have h3 := (W.uUp_mem_window B.xR B.yB).1; omega
  have huDown_lt : W.uDown B.xL B.yT < W.uDown B.xR B.yT := by
    have h1 := W.hi_lt_lo (show B.yT ≤ B.xL by have := B.hoct; omega)
      (show B.xL < B.xR by have := B.hwidth; omega)
    have h2 := (W.uDown_mem_window B.xL B.yT).2
    have h3 := (W.uDown_mem_window B.xR B.yT).1; omega
  rintro (hI | (((hB | hR) | hT) | hL))
  · rcases hI with hH | hV
    · simp only [Set.mem_iUnion] at hH
      obtain ⟨y', ⟨hy'1, hy'2⟩, k', ⟨hk'1, hk'2⟩, heq⟩ := hH
      by_cases hyy : y = y'
      · subst hyy
        have hkeq := (W.ray y).injective heq.symm; subst hkeq
        have h1 := W.lo_le_hi B.xL y; have h2 := W.lo_le_hi B.xR y
        rcases hout with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h | h⟩ <;> omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨x, y', _, hz⟩ := hV; exact hno_vert x y' _ hz
  · obtain ⟨k', ⟨hk'1, hk'2⟩, heq⟩ := hB
    by_cases hyy : y = B.yB
    · subst hyy
      have hkeq := (W.ray B.yB).injective heq.symm; subst hkeq
      rcases hout with h | h | ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
      · omega
      · have := B.hheight; omega
      · omega
      · omega
      · have := B.hheight; omega
      · omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨k', heq⟩
  · rcases hR with (heq | hN) | hV
    · by_cases hyy : y = B.yB
      · subst hyy
        have hkeq := (W.ray B.yB).injective heq; subst hkeq
        rcases hout with h | h | ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
        · omega
        · have := B.hheight; omega
        · omega
        · omega
        · have := B.hheight; omega
        · omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨_, heq.symm⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', ⟨hy'1, hy'2⟩, k', ⟨hk'1, hk'2⟩, heq⟩ := hN
      by_cases hyy : y = y'
      · subst hyy
        have hkeq := (W.ray y).injective heq.symm; subst hkeq
        have hlt := W.hi_lt_lo (show y ≤ B.xL by have := B.hoct; omega)
          (show B.xL < B.xR by have := B.hwidth; omega)
        have h1 := W.lo_le_hi B.xL y
        rcases hout with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h | h⟩ <;> omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y', _, hz⟩ := hV; exact hno_vert B.xR y' _ hz
  · obtain ⟨k', ⟨hk'1, hk'2⟩, heq⟩ := hT
    by_cases hyy : y = B.yT
    · subst hyy
      have hkeq := (W.ray B.yT).injective heq.symm; subst hkeq
      rcases hout with h | h | ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨_, h, _⟩
      · have := B.hheight; omega
      · omega
      · have := B.hheight; omega
      · omega
      · omega
      · omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨k', heq⟩
  · rcases hL with (heq | hN) | hV
    · by_cases hyy : y = B.yT
      · subst hyy
        have hkeq := (W.ray B.yT).injective heq; subst hkeq
        rcases hout with h | h | ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨_, h, _⟩
        · have := B.hheight; omega
        · omega
        · have := B.hheight; omega
        · omega
        · omega
        · omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨_, heq.symm⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', ⟨hy'1, hy'2⟩, k', ⟨hk'1, hk'2⟩, heq⟩ := hN
      by_cases hyy : y = y'
      · subst hyy
        have hkeq := (W.ray y).injective heq.symm; subst hkeq
        have hlt := W.hi_lt_lo (show y ≤ B.xL by have := B.hoct; omega)
          (show B.xL < B.xR by have := B.hwidth; omega)
        have h2 := W.lo_le_hi B.xR y
        rcases hout with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h | h⟩ <;> omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y', _, hz⟩ := hV; exact hno_vert B.xL y' _ hz

/-- Helper: a vertical internal vertex lies in `boxExt B` if `(x, y)` is outside the box's
vertical edges `[B.xL, B.xR] × [B.yB, B.yT)`. -/
lemma BrickWall.vertInt_mem_boxExt (W : BrickWall G) (B : BoxSpec) {x y : ℕ} (h : y < x)
    (hout : x < B.xL ∨ B.xR < x ∨ y < B.yB ∨ B.yT ≤ y) {z : V} (hz : z ∈ W.vertInt x y h) :
    z ∈ BrickWall.boxExt W B := by
  refine ⟨W.vertInt_subset_octVerts h hz, ?_⟩
  have hno_ray : ∀ y' k, z ≠ (W.ray y').1 k := fun y' k heq ↦
    W.vert_int_disjoint_ray x y h z hz.1 hz.2.1 hz.2.2 y' ⟨k, heq.symm⟩
  rintro (hI | (((hB | hR) | hT) | hL))
  · rcases hI with hH | hV
    · simp only [Set.mem_iUnion] at hH
      obtain ⟨y', _, k, _, heq⟩ := hH; exact hno_ray y' k heq.symm
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨x', y', ⟨hx1, hx2, hy1, hy2⟩, hz'⟩ := hV
      exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt h _ (fun heq ↦ by
        have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega)) hz hz'
  · obtain ⟨k, _, heq⟩ := hB; exact hno_ray B.yB k heq.symm
  · rcases hR with (heq | hN) | hV
    · exact hno_ray B.yB _ heq
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', _, k, _, heq⟩ := hN; exact hno_ray y' k heq.symm
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y', ⟨hy1, hy2⟩, hz'⟩ := hV
      exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt h _ (fun heq ↦ by
        have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
        have := B.hwidth; omega)) hz hz'
  · obtain ⟨k, _, heq⟩ := hT; exact hno_ray B.yT k heq.symm
  · rcases hL with (heq | hN) | hV
    · exact hno_ray B.yT _ heq
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', _, k, _, heq⟩ := hN; exact hno_ray y' k heq.symm
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y', ⟨hy1, hy2⟩, hz'⟩ := hV
      exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt h _ (fun heq ↦ by
        have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
        have := B.hwidth; omega)) hz hz'

/-- A fat node `W.node x y` outside `[B.xL, B.xR] × [B.yB, B.yT]` lies in `W.boxExt B`. -/
lemma BrickWall.node_subset_boxExt (W : BrickWall G) (B : BoxSpec) {x y : ℕ} (hy : y ≤ x)
    (hout : x < B.xL ∨ B.xR < x ∨ y < B.yB ∨ B.yT < y) :
    W.node x y ⊆ BrickWall.boxExt W B := by
  rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
  refine W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hy) hk1) ?_
  by_cases hy1 : y < B.yB
  · exact Or.inl hy1
  · by_cases hy2 : B.yT < y
    · exact Or.inr (Or.inl hy2)
    · have hxout : x < B.xL ∨ B.xR < x := by omega
      have hxb : (x < B.xL → k < W.lo B.xL y) ∧ (B.xR < x → W.hi B.xR y < k) := by
        constructor
        · intro hlt; have := W.hi_lt_lo hy hlt; omega
        · intro hgt
          have := W.hi_lt_lo (show y ≤ B.xR by have := B.hwidth; have := B.hoct; omega) hgt
          omega
      have h1 := W.uUp_mem_window B.xL B.yB
      have h2 := W.uUp_mem_window B.xR B.yB
      have h3 := W.uDown_mem_window B.xL B.yT
      have h4 := W.uDown_mem_window B.xR B.yT
      by_cases hB : y = B.yB
      · subst hB; refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
        rcases hxout with h | h
        · left; have := hxb.1 h; omega
        · right; have := hxb.2 h; omega
      · by_cases hT : y = B.yT
        · subst hT; refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
          rcases hxout with h | h
          · left; have := hxb.1 h; omega
          · right; have := hxb.2 h; omega
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))
          rcases hxout with h | h
          · exact Or.inl (hxb.1 h)
          · exact Or.inr (hxb.2 h)

/-- Any octant walk avoiding `[B.xL, B.xR] × [B.yB, B.yT]` has its lifted tube inside
`BrickWall.boxExt W B`. -/
theorem BrickWall.octWalkTube_subset_boxExt (W : BrickWall G) (B : BoxSpec) {p q : ℕ × ℕ}
    (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q)
    (havoid : ∀ a ∈ w.support, a.1 < B.xL ∨ B.xR < a.1 ∨ a.2 < B.yB ∨ B.yT < a.2) :
    W.octWalkTube w ⊆ BrickWall.boxExt W B := by
  rintro z (hN | hE)
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨a, ha, hza⟩ := hN
    exact W.node_subset_boxExt B (octGridGraph_mem_support_le w hp a ha) (havoid a ha) hza
  · simp only [Set.mem_iUnion] at hE
    obtain ⟨e, he, hze⟩ := hE
    obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
    have ha1 := havoid e.fst hs1
    have ha2 := havoid e.snd hs2
    have hhoriz : ∀ (x y : ℕ) (hy : y ≤ x),
        (x < B.xL ∨ B.xR < x ∨ y < B.yB ∨ B.yT < y) →
        (x + 1 < B.xL ∨ B.xR < x + 1 ∨ y < B.yB ∨ B.yT < y) →
        W.horizOpen x y ⊆ BrickWall.boxExt W B := by
      rintro x y hy o1 o2 _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine W.ray_mem_boxExt B
        (le_trans (W.lo_le_lo le_rfl hy) (le_trans (W.lo_le_hi x y) (le_of_lt hk1))) ?_
      by_cases hy1 : y < B.yB
      · exact Or.inl hy1
      · by_cases hy2 : B.yT < y
        · exact Or.inr (Or.inl hy2)
        · have hxout : x + 1 < B.xL ∨ B.xR < x := by have := B.hwidth; omega
          have hxb : (x + 1 < B.xL → k < W.lo B.xL y) ∧ (B.xR < x → W.hi B.xR y < k) := by
            constructor
            · intro hlt
              have := W.lo_le_lo (show y ≤ x + 1 by omega) (le_of_lt hlt); omega
            · intro hgt
              have h1 := W.hi_lt_lo
                (show y ≤ B.xR by have := B.hwidth; have := B.hoct; omega) hgt
              have h2 := W.lo_le_hi x y; omega
          have h1 := W.uUp_mem_window B.xL B.yB; have h2 := W.uUp_mem_window B.xR B.yB
          have h3 := W.uDown_mem_window B.xL B.yT; have h4 := W.uDown_mem_window B.xR B.yT
          by_cases hB : y = B.yB
          · subst hB; refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
            rcases hxout with h | h
            · left; have := hxb.1 h; omega
            · right; have := hxb.2 h; omega
          · by_cases hT : y = B.yT
            · subst hT; refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
              rcases hxout with h | h
              · left; have := hxb.1 h; omega
              · right; have := hxb.2 h; omega
            · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))
              rcases hxout with h | h
              · exact Or.inl (hxb.1 h)
              · exact Or.inr (hxb.2 h)
    rcases W.edgeOpen_mem_cases hze with ⟨c1, c2, hH⟩ | ⟨c1, c2, hH⟩ | ⟨hl, c1, c2, hV⟩ |
        ⟨hl, c1, c2, hV⟩
    · exact hhoriz e.fst.1 e.fst.2 e.adj.1.1 ha1 (by rw [c1, c2]; exact ha2) hH
    · exact hhoriz e.snd.1 e.snd.2 e.adj.1.2 ha2 (by rw [← c1, c2]; exact ha1) hH
    · exact W.vertInt_mem_boxExt B hl (by omega) hV
    · exact W.vertInt_mem_boxExt B hl (by omega) hV

/-- Every ray index `k ≥ W.lo y y` lies in `[W.lo x y, W.lo (x + 1) y)` for a unique `x ≥ y`. -/
lemma BrickWall.exists_col_of_ray_ge_lo (W : BrickWall G) {y k : ℕ} (hlo : W.lo y y ≤ k) :
    ∃ x : ℕ, y ≤ x ∧ W.lo x y ≤ k ∧ k < W.lo (x + 1) y := by
  classical
  have hex : ∃ d : ℕ, k < W.lo (y + d) y := by
    refine ⟨k + 1, ?_⟩
    have hstep : ∀ d, d ≤ W.lo (y + d) y := by
      intro d
      induction d with
      | zero => exact Nat.zero_le _
      | succ d ih =>
        have hlt := W.hi_lt_lo (show y ≤ y + d by omega) (show y + d < y + (d + 1) by omega)
        have hle := W.lo_le_hi (y + d) y
        omega
    have := hstep (k + 1); omega
  let d₀ := Nat.find hex
  have hd₀_spec : k < W.lo (y + d₀) y := Nat.find_spec hex
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0
    have : d₀ = 0 := by omega
    rw [this, Nat.add_zero] at hd₀_spec; omega
  have hprev : ¬ (k < W.lo (y + (d₀ - 1)) y) := Nat.find_min hex (by omega)
  refine ⟨y + (d₀ - 1), by omega, by omega, ?_⟩
  rwa [show y + (d₀ - 1) + 1 = y + d₀ by omega]

/-- Local neighborhood of an octant node `(x', y')` containing the push-out walks from
`BrickWall.boxExt_exists_walk_to_node`. -/
def BrickWall.nearNode (W : BrickWall G) (x' y' : ℕ) : Set V :=
  (⋃ a : ℕ, ⋃ (_ : y' ≤ a ∧ a ≤ x' + 1 ∧ x' ≤ a + 1), W.node a y') ∪
  (⋃ a : ℕ, ⋃ (_ : y' ≤ a ∧ a ≤ x' ∧ x' ≤ a + 1), W.horizOpen a y') ∪
  (⋃ (h : y' < x'), W.vertInt x' y' h) ∪
  (⋃ (h : y' - 1 < x'), W.vertInt x' (y' - 1) h)

lemma BrickWall.ray_mem_nearNode_right (W : BrickWall G) {x' y' t : ℕ} (hy : y' ≤ x')
    (h1 : W.lo x' y' ≤ t) (h2 : t ≤ W.hi (x' + 1) y') :
    (W.ray y').1 t ∈ W.nearNode x' y' := by
  by_cases ha : t ≤ W.hi x' y'
  · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x', Set.mem_iUnion.mpr
      ⟨⟨hy, by omega, by omega⟩, t, ⟨h1, ha⟩, rfl⟩⟩)))
  · by_cases hb : t < W.lo (x' + 1) y'
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x', Set.mem_iUnion.mpr
        ⟨⟨hy, le_rfl, by omega⟩, t, ⟨by omega, hb⟩, rfl⟩⟩)))
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x' + 1, Set.mem_iUnion.mpr
        ⟨⟨by omega, le_rfl, by omega⟩, t, ⟨by omega, h2⟩, rfl⟩⟩)))

lemma BrickWall.ray_mem_nearNode_left (W : BrickWall G) {x' y' t : ℕ} (hx : 1 ≤ x')
    (hy : y' ≤ x' - 1) (h1 : W.lo (x' - 1) y' ≤ t) (h2 : t ≤ W.hi x' y') :
    (W.ray y').1 t ∈ W.nearNode x' y' := by
  by_cases ha : t ≤ W.hi (x' - 1) y'
  · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x' - 1, Set.mem_iUnion.mpr
      ⟨⟨hy, by omega, by omega⟩, t, ⟨h1, ha⟩, rfl⟩⟩)))
  · by_cases hb : t < W.lo x' y'
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x' - 1, Set.mem_iUnion.mpr
        ⟨⟨hy, by omega, by omega⟩, t,
          ⟨by omega, by rwa [show x' - 1 + 1 = x' by omega]⟩, rfl⟩⟩)))
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x', Set.mem_iUnion.mpr
        ⟨⟨by omega, by omega, by omega⟩, t, ⟨by omega, h2⟩, rfl⟩⟩)))

/-- Any octant walk staying at `L∞`-distance `≥ 2` from `(x', y')` has its lifted tube disjoint
from `W.nearNode x' y'`. -/
theorem BrickWall.disjoint_octWalkTube_nearNode (W : BrickWall G) {x' y' : ℕ}
    {p q : ℕ × ℕ} (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q)
    (hfar : ∀ a ∈ w.support, a.1 + 2 ≤ x' ∨ x' + 2 ≤ a.1 ∨ a.2 + 2 ≤ y' ∨ y' + 2 ≤ a.2) :
    Disjoint (W.octWalkTube w) (W.nearNode x' y') := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hray_vert : ∀ x y (h : y < x) y₀ k,
      (W.ray y₀).1 k ∈ W.vertInt x y h → False := fun x y h y₀ k hv ↦
    W.vert_int_disjoint_ray x y h _ hv.1 hv.2.1 hv.2.2 y₀ ⟨k, rfl⟩
  rcases hz1 with hN | hE
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨a, ha, k, ⟨hk1, hk2⟩, rfl⟩ := hN
    have hay : a.2 ≤ a.1 := octGridGraph_mem_support_le w hp a ha
    have hfa := hfar a ha
    rcases hz2 with ((hNN | hNH) | hNV1) | hNV2
    · simp only [Set.mem_iUnion] at hNN
      obtain ⟨c, ⟨hc0, hc1, hc2⟩, k', ⟨hk'1, hk'2⟩, heq⟩ := hNN
      by_cases hy : a.2 = y'
      · subst hy
        have := (W.ray a.2).injective heq; subst this
        by_cases hlt : a.1 < c
        · have := W.hi_lt_lo hay hlt; omega
        · by_cases hgt : c < a.1
          · have := W.hi_lt_lo hc0 hgt; omega
          · omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hNH
      obtain ⟨c, ⟨hc0, hc1, hc2⟩, k', ⟨hk'1, hk'2⟩, heq⟩ := hNH
      by_cases hy : a.2 = y'
      · subst hy
        have := (W.ray a.2).injective heq; subst this
        by_cases hca : a.1 ≤ c
        · have := W.hi_le_hi hay hca; omega
        · have := W.lo_le_lo (show a.2 ≤ c + 1 by omega) (by omega : c + 1 ≤ a.1); omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hNV1
      obtain ⟨h, hv⟩ := hNV1; exact hray_vert x' y' h a.2 k hv
    · simp only [Set.mem_iUnion] at hNV2
      obtain ⟨h, hv⟩ := hNV2; exact hray_vert x' (y' - 1) h a.2 k hv
  · simp only [Set.mem_iUnion] at hE
    obtain ⟨e, he, hze⟩ := hE
    obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
    have hf1 := hfar e.fst hs1
    have hf2 := hfar e.snd hs2
    have hle1 := octGridGraph_mem_support_le w hp e.fst hs1
    have hle2 := octGridGraph_mem_support_le w hp e.snd hs2
    rcases W.edgeOpen_mem_cases hze with
      ⟨heq, _, hH⟩ | ⟨heq, _, hH⟩ | ⟨hl, heq, _, hV⟩ | ⟨hl, heq, _, hV⟩
    · obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hH
      rcases hz2 with ((hNN | hNH) | hNV1) | hNV2
      · simp only [Set.mem_iUnion] at hNN
        obtain ⟨c, ⟨hc0, hc1, hc2⟩, k', ⟨hk'1, hk'2⟩, heq'⟩ := hNN
        by_cases hy : e.fst.2 = y'
        · rw [hy] at heq' hle1 hk1 hk2
          have := (W.ray y').injective heq'; subst this
          by_cases hce : c ≤ e.fst.1
          · have := W.hi_le_hi hc0 hce; omega
          · have := W.lo_le_lo (show y' ≤ e.fst.1 + 1 by omega) (by omega : e.fst.1 + 1 ≤ c)
            omega
        · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k, rfl⟩ ⟨k', heq'⟩
      · simp only [Set.mem_iUnion] at hNH
        obtain ⟨c, ⟨hc0, hc1, hc2⟩, k', ⟨hk'1, hk'2⟩, heq'⟩ := hNH
        by_cases hy : e.fst.2 = y'
        · rw [hy] at heq' hle1 hk1 hk2
          have := (W.ray y').injective heq'; subst this
          by_cases hlt : e.fst.1 < c
          · have := W.lo_le_lo (show y' ≤ e.fst.1 + 1 by omega) (by omega : e.fst.1 + 1 ≤ c)
            have := W.lo_le_hi c y'; omega
          · by_cases hgt : c < e.fst.1
            · have := W.lo_le_lo (show y' ≤ c + 1 by omega) (by omega : c + 1 ≤ e.fst.1)
              have := W.lo_le_hi e.fst.1 y'; omega
            · omega
        · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k, rfl⟩ ⟨k', heq'⟩
      · simp only [Set.mem_iUnion] at hNV1
        obtain ⟨h, hv⟩ := hNV1; exact hray_vert x' y' h e.fst.2 k hv
      · simp only [Set.mem_iUnion] at hNV2
        obtain ⟨h, hv⟩ := hNV2; exact hray_vert x' (y' - 1) h e.fst.2 k hv
    · obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hH
      rcases hz2 with ((hNN | hNH) | hNV1) | hNV2
      · simp only [Set.mem_iUnion] at hNN
        obtain ⟨c, ⟨hc0, hc1, hc2⟩, k', ⟨hk'1, hk'2⟩, heq'⟩ := hNN
        by_cases hy : e.snd.2 = y'
        · rw [hy] at heq' hle2 hk1 hk2
          have := (W.ray y').injective heq'; subst this
          by_cases hce : c ≤ e.snd.1
          · have := W.hi_le_hi hc0 hce; omega
          · have := W.lo_le_lo (show y' ≤ e.snd.1 + 1 by omega) (by omega : e.snd.1 + 1 ≤ c)
            omega
        · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k, rfl⟩ ⟨k', heq'⟩
      · simp only [Set.mem_iUnion] at hNH
        obtain ⟨c, ⟨hc0, hc1, hc2⟩, k', ⟨hk'1, hk'2⟩, heq'⟩ := hNH
        by_cases hy : e.snd.2 = y'
        · rw [hy] at heq' hle2 hk1 hk2
          have := (W.ray y').injective heq'; subst this
          by_cases hlt : e.snd.1 < c
          · have := W.lo_le_lo (show y' ≤ e.snd.1 + 1 by omega) (by omega : e.snd.1 + 1 ≤ c)
            have := W.lo_le_hi c y'; omega
          · by_cases hgt : c < e.snd.1
            · have := W.lo_le_lo (show y' ≤ c + 1 by omega) (by omega : c + 1 ≤ e.snd.1)
              have := W.lo_le_hi e.snd.1 y'; omega
            · omega
        · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k, rfl⟩ ⟨k', heq'⟩
      · simp only [Set.mem_iUnion] at hNV1
        obtain ⟨h, hv⟩ := hNV1; exact hray_vert x' y' h e.snd.2 k hv
      · simp only [Set.mem_iUnion] at hNV2
        obtain ⟨h, hv⟩ := hNV2; exact hray_vert x' (y' - 1) h e.snd.2 k hv
    · rcases hz2 with ((hNN | hNH) | hNV1) | hNV2
      · simp only [Set.mem_iUnion] at hNN
        obtain ⟨c, _, k', _, heq'⟩ := hNN
        exact hray_vert e.fst.1 e.fst.2 hl y' k' (heq'.symm ▸ hV)
      · simp only [Set.mem_iUnion] at hNH
        obtain ⟨c, _, k', _, heq'⟩ := hNH
        exact hray_vert e.fst.1 e.fst.2 hl y' k' (heq'.symm ▸ hV)
      · simp only [Set.mem_iUnion] at hNV1
        obtain ⟨h, hv⟩ := hNV1
        exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl h fun heq' ↦ by
          have := congrArg Prod.fst heq'; have := congrArg Prod.snd heq'; omega) hV hv
      · simp only [Set.mem_iUnion] at hNV2
        obtain ⟨h, hv⟩ := hNV2
        exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl h fun heq' ↦ by
          have := congrArg Prod.fst heq'; have := congrArg Prod.snd heq'; omega) hV hv
    · rcases hz2 with ((hNN | hNH) | hNV1) | hNV2
      · simp only [Set.mem_iUnion] at hNN
        obtain ⟨c, _, k', _, heq'⟩ := hNN
        exact hray_vert e.snd.1 e.snd.2 hl y' k' (heq'.symm ▸ hV)
      · simp only [Set.mem_iUnion] at hNH
        obtain ⟨c, _, k', _, heq'⟩ := hNH
        exact hray_vert e.snd.1 e.snd.2 hl y' k' (heq'.symm ▸ hV)
      · simp only [Set.mem_iUnion] at hNV1
        obtain ⟨h, hv⟩ := hNV1
        exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl h fun heq' ↦ by
          have := congrArg Prod.fst heq'; have := congrArg Prod.snd heq'; omega) hV hv
      · simp only [Set.mem_iUnion] at hNV2
        obtain ⟨h, hv⟩ := hNV2
        exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl h fun heq' ↦ by
          have := congrArg Prod.fst heq'; have := congrArg Prod.snd heq'; omega) hV hv

/-- Local push-out: every vertex `z ∈ W.boxExt B` has a walk staying inside `W.boxExt B` and
`W.nearNode x' y'` to a vertex in some exterior fat node `W.node x' y'` (`y' ≤ x'`), and if
`X + 1 < B.xL` and `x' ≤ X` then `z` already lies in the fixed finite prefix `W.octPrefix X`. -/
theorem BrickWall.boxExt_exists_walk_to_node (W : BrickWall G) (B : BoxSpec) {z : V}
    (hz : z ∈ BrickWall.boxExt W B) :
    ∃ (x' y' : ℕ), y' ≤ x' ∧ (x' < B.xL ∨ B.xR < x' ∨ y' < B.yB ∨ B.yT < y') ∧
      (∀ X : ℕ, X + 1 < B.xL → x' ≤ X → z ∈ W.octPrefix X) ∧
      ∃ w ∈ W.node x' y', ∃ P : G.Walk z w,
        (∀ u ∈ P.support, u ∈ BrickWall.boxExt W B) ∧
        (∀ u ∈ P.support, u ∈ W.nearNode x' y') := by
  obtain ⟨hoct, hnot⟩ := hz
  have hnotI : z ∉ BrickWall.boxInt W B := fun h ↦ hnot (Or.inl h)
  have hnotC : z ∉ BrickWall.boxCycle W B := fun h ↦ hnot (Or.inr h)
  rcases hoct with hR | hV
  · rw [Set.mem_iUnion] at hR
    obtain ⟨y, k, hlo, rfl⟩ := hR
    obtain ⟨x, hyx, hxk1, hxk2⟩ := W.exists_col_of_ray_ge_lo hlo
    have hpref_of : ∀ (X : ℕ), x ≤ X → (W.ray y).1 k ∈ W.octPrefix X := by
      intro X hxX
      left; simp only [Set.mem_iUnion]
      have hle := W.lo_le_lo (show y ≤ x + 1 by omega) (show x + 1 ≤ X + 1 by omega)
      exact ⟨y, by omega, k, show k < W.lo (X + 1) y by omega, rfl⟩
    have hnear_same : ∀ u ∈ ((W.ray y).walkBetween k (W.lo x y)).support, u ∈ W.nearNode x y := by
      intro u hu
      obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset _ _ u hu
      have := W.lo_le_hi (x + 1) y
      exact W.ray_mem_nearNode_right hyx (by omega) (by omega)
    by_cases hy_out : y < B.yB ∨ B.yT < y
    · refine ⟨x, y, hyx, by tauto, fun X _ hxX ↦ hpref_of X hxX,
        (W.ray y).1 (W.lo x y), ⟨W.lo x y, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
        (W.ray y).walkBetween k (W.lo x y), fun u hu ↦ ?_, hnear_same⟩
      obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset _ _ u hu
      exact W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hyx) (by omega)) (by tauto)
    · by_cases hyB : y = B.yB
      · subst hyB
        have hkne : k < W.uUp B.xL B.yB ∨ W.uUp B.xR B.yB < k := by
          by_contra h; push Not at h
          by_cases hlt : k < W.uUp B.xR B.yB
          · exact hnotC (Or.inl (Or.inl (Or.inl ⟨k, ⟨h.1, hlt⟩, rfl⟩)))
          · have heq : k = W.uUp B.xR B.yB := by omega
            exact hnotC (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (congrArg _ heq))))))
        rcases hkne with hlt | hgt
        · by_cases hxL : x < B.xL
          · refine ⟨x, B.yB, hyx, Or.inl hxL, fun X _ hxX ↦ hpref_of X hxX,
              (W.ray B.yB).1 (W.lo x B.yB), ⟨W.lo x B.yB, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
              (W.ray B.yB).walkBetween k (W.lo x B.yB), fun u hu ↦ ?_, hnear_same⟩
            obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkBetween_subset _ _ u hu
            exact W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hyx) (by omega))
              (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)))
          · have h1 := W.hi_lt_lo
              (show B.yB ≤ B.xL - 1 by have := B.hheight; have := B.hoct; omega)
              (show B.xL - 1 < B.xL by have := B.hheight; have := B.hoct; omega)
            have h2 := W.lo_le_lo
              (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega)
              (by omega : B.xL ≤ x)
            have h3 := W.lo_le_hi (B.xL - 1) B.yB
            have h4 := (W.uUp_mem_window B.xL B.yB).2
            refine ⟨B.xL - 1, B.yB, by have := B.hheight; have := B.hoct; omega,
              Or.inl (by have := B.hoct; omega), fun X hX hxX ↦ by omega,
              (W.ray B.yB).1 (W.lo (B.xL - 1) B.yB),
              ⟨W.lo (B.xL - 1) B.yB, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
              (W.ray B.yB).walkBetween k (W.lo (B.xL - 1) B.yB), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
            · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkBetween_subset _ _ u hu
              have hlo_prev := W.lo_le_lo le_rfl
                (show B.yB ≤ B.xL - 1 by have := B.hheight; have := B.hoct; omega)
              exact W.ray_mem_boxExt B (by omega)
                (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)))
            · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkBetween_subset _ _ u hu
              have hxl : B.xL - 1 + 1 = B.xL := by have := B.hheight; have := B.hoct; omega
              exact W.ray_mem_nearNode_right (by have := B.hheight; have := B.hoct; omega)
                (by omega) (by rw [hxl]; omega)
        · by_cases hxR : B.xR < x
          · have h1 := W.hi_lt_lo
              (show B.yB ≤ B.xR by have := B.hwidth; have := B.hheight; have := B.hoct; omega) hxR
            have h2 := (W.uUp_mem_window B.xR B.yB).2
            refine ⟨x, B.yB, hyx, Or.inr (Or.inl hxR),
              fun X hX hxX ↦ by have := B.hwidth; omega,
              (W.ray B.yB).1 (W.lo x B.yB), ⟨W.lo x B.yB, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
              (W.ray B.yB).walkBetween k (W.lo x B.yB), fun u hu ↦ ?_, hnear_same⟩
            obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkBetween_subset _ _ u hu
            exact W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hyx) (by omega))
              (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩)))
          · have h1 := W.hi_lt_lo
              (show B.yB ≤ B.xR by have := B.hwidth; have := B.hheight; have := B.hoct; omega)
              (show B.xR < B.xR + 1 by omega)
            have h2 := W.uUp_mem_window B.xR B.yB
            have hlo_next := W.lo_le_lo le_rfl
              (show B.yB ≤ B.xR + 1 by have := B.hwidth; have := B.hheight; have := B.hoct; omega)
            have hhi_next := W.lo_le_hi (B.xR + 1) B.yB
            have hk_lt := W.lo_le_lo (show B.yB ≤ x + 1 by omega) (by omega : x + 1 ≤ B.xR + 1)
            refine ⟨B.xR + 1, B.yB,
              by have := B.hwidth; have := B.hheight; have := B.hoct; omega,
              Or.inr (Or.inl (by omega)), fun X hX hxX ↦ by have := B.hwidth; omega,
              (W.ray B.yB).1 (W.lo (B.xR + 1) B.yB),
              ⟨W.lo (B.xR + 1) B.yB, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
              (W.ray B.yB).walkBetween k (W.lo (B.xR + 1) B.yB), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
            · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkBetween_subset _ _ u hu
              have hk_ge : W.lo B.yB B.yB ≤ k := hlo
              exact W.ray_mem_boxExt B (by omega)
                (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩)))
            · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkBetween_subset _ _ u hu
              exact W.ray_mem_nearNode_left (by omega)
                (by have := B.hwidth; have := B.hheight; have := B.hoct; omega)
                (by simp only [Nat.add_sub_cancel]; omega) (by omega)
      · by_cases hyT : y = B.yT
        · subst hyT
          have hkne : k < W.uDown B.xL B.yT ∨ W.uDown B.xR B.yT < k := by
            by_contra h; push Not at h
            by_cases hgt : W.uDown B.xL B.yT < k
            · exact hnotC (Or.inl (Or.inr ⟨k, ⟨hgt, h.2⟩, rfl⟩))
            · have heq : k = W.uDown B.xL B.yT := by omega
              exact hnotC (Or.inr (Or.inl (Or.inl (congrArg _ heq))))
          rcases hkne with hlt | hgt
          · by_cases hxL : x < B.xL
            · refine ⟨x, B.yT, hyx, Or.inl hxL, fun X _ hxX ↦ hpref_of X hxX,
                (W.ray B.yT).1 (W.lo x B.yT), ⟨W.lo x B.yT, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
                (W.ray B.yT).walkBetween k (W.lo x B.yT), fun u hu ↦ ?_, hnear_same⟩
              obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yT).support_walkBetween_subset _ _ u hu
              exact W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hyx) (by omega))
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))))
            · have h1 := W.hi_lt_lo (show B.yT ≤ B.xL - 1 by have := B.hoct; omega)
                (show B.xL - 1 < B.xL by have := B.hoct; omega)
              have h2 := W.lo_le_lo (show B.yT ≤ B.xL by have := B.hoct; omega)
                (by omega : B.xL ≤ x)
              have h3 := W.lo_le_hi (B.xL - 1) B.yT
              have h4 := (W.uDown_mem_window B.xL B.yT).2
              refine ⟨B.xL - 1, B.yT, by have := B.hoct; omega,
                Or.inl (by have := B.hoct; omega), fun X hX hxX ↦ by omega,
                (W.ray B.yT).1 (W.lo (B.xL - 1) B.yT),
                ⟨W.lo (B.xL - 1) B.yT, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
                (W.ray B.yT).walkBetween k (W.lo (B.xL - 1) B.yT), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
              · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yT).support_walkBetween_subset _ _ u hu
                have hlo_prev := W.lo_le_lo le_rfl (show B.yT ≤ B.xL - 1 by have := B.hoct; omega)
                exact W.ray_mem_boxExt B (by omega)
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))))
              · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yT).support_walkBetween_subset _ _ u hu
                have hxl : B.xL - 1 + 1 = B.xL := by have := B.hoct; omega
                exact W.ray_mem_nearNode_right (by have := B.hoct; omega)
                  (by omega) (by rw [hxl]; omega)
          · by_cases hxR : B.xR < x
            · have h1 := W.hi_lt_lo
                (show B.yT ≤ B.xR by have := B.hwidth; have := B.hoct; omega) hxR
              have h2 := (W.uDown_mem_window B.xR B.yT).2
              refine ⟨x, B.yT, hyx, Or.inr (Or.inl hxR),
                fun X hX hxX ↦ by have := B.hwidth; omega,
                (W.ray B.yT).1 (W.lo x B.yT), ⟨W.lo x B.yT, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
                (W.ray B.yT).walkBetween k (W.lo x B.yT), fun u hu ↦ ?_, hnear_same⟩
              obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yT).support_walkBetween_subset _ _ u hu
              exact W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hyx) (by omega))
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩))))
            · have h1 := W.hi_lt_lo
                (show B.yT ≤ B.xR by have := B.hwidth; have := B.hoct; omega)
                (show B.xR < B.xR + 1 by omega)
              have h2 := W.uDown_mem_window B.xR B.yT
              have hlo_next := W.lo_le_lo le_rfl
                (show B.yT ≤ B.xR + 1 by have := B.hwidth; have := B.hoct; omega)
              have hhi_next := W.lo_le_hi (B.xR + 1) B.yT
              have hk_lt := W.lo_le_lo (show B.yT ≤ x + 1 by omega) (by omega : x + 1 ≤ B.xR + 1)
              refine ⟨B.xR + 1, B.yT, by have := B.hwidth; have := B.hoct; omega,
                Or.inr (Or.inl (by omega)), fun X hX hxX ↦ by have := B.hwidth; omega,
                (W.ray B.yT).1 (W.lo (B.xR + 1) B.yT),
                ⟨W.lo (B.xR + 1) B.yT, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
                (W.ray B.yT).walkBetween k (W.lo (B.xR + 1) B.yT), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
              · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yT).support_walkBetween_subset _ _ u hu
                have hk_ge : W.lo B.yT B.yT ≤ k := hlo
                exact W.ray_mem_boxExt B (by omega)
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩))))
              · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yT).support_walkBetween_subset _ _ u hu
                exact W.ray_mem_nearNode_left (by omega)
                  (by have := B.hwidth; have := B.hoct; omega)
                  (by simp only [Nat.add_sub_cancel]; omega) (by omega)
        · -- Strict interior rows `B.yB < y < B.yT`
          have hyin : B.yB < y ∧ y < B.yT := by omega
          have hkne : k < W.lo B.xL y ∨ W.hi B.xR y < k := by
            by_contra h; push Not at h
            by_cases h1 : k ≤ W.hi B.xL y
            · exact hnotC (Or.inr (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨y, hyin, k, ⟨h.1, h1⟩, rfl⟩))))
            · by_cases h2 : W.lo B.xR y ≤ k
              · exact hnotC (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨y, hyin, k, ⟨h2, h.2⟩, rfl⟩))))))
              · exact hnotI (Or.inl (Set.mem_iUnion₂.mpr ⟨y, hyin, k, ⟨by omega, by omega⟩, rfl⟩))
          rcases hkne with hlt | hgt
          · have hxL : x < B.xL := by
              by_contra hge
              have := W.lo_le_lo (show y ≤ B.xL by have := B.hoct; omega) (by omega : B.xL ≤ x)
              omega
            refine ⟨x, y, hyx, Or.inl hxL, fun X _ hxX ↦ hpref_of X hxX,
              (W.ray y).1 (W.lo x y), ⟨W.lo x y, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
              (W.ray y).walkBetween k (W.lo x y), fun u hu ↦ ?_, hnear_same⟩
            obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset _ _ u hu
            exact W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hyx) (by omega))
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyin.1, hyin.2, Or.inl (by omega)⟩))))
          · by_cases hxR : B.xR < x
            · have h1 := W.hi_lt_lo
                (show y ≤ B.xR by have := B.hwidth; have := B.hoct; omega) hxR
              refine ⟨x, y, hyx, Or.inr (Or.inl hxR),
                fun X hX hxX ↦ by have := B.hwidth; omega,
                (W.ray y).1 (W.lo x y), ⟨W.lo x y, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
                (W.ray y).walkBetween k (W.lo x y), fun u hu ↦ ?_, hnear_same⟩
              obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset _ _ u hu
              exact W.ray_mem_boxExt B (le_trans (W.lo_le_lo le_rfl hyx) (by omega))
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyin.1, hyin.2, Or.inr (by omega)⟩))))
            · have h1 := W.hi_lt_lo (show y ≤ B.xR by have := B.hwidth; have := B.hoct; omega)
                (show B.xR < B.xR + 1 by omega)
              have hlo_next := W.lo_le_lo le_rfl
                (show y ≤ B.xR + 1 by have := B.hwidth; have := B.hoct; omega)
              have hhi_next := W.lo_le_hi (B.xR + 1) y
              have hlo_R := W.lo_le_hi B.xR y
              have hk_lt := W.lo_le_lo (show y ≤ x + 1 by omega) (by omega : x + 1 ≤ B.xR + 1)
              refine ⟨B.xR + 1, y, by have := B.hwidth; have := B.hoct; omega,
                Or.inr (Or.inl (by omega)), fun X hX hxX ↦ by have := B.hwidth; omega,
                (W.ray y).1 (W.lo (B.xR + 1) y),
                ⟨W.lo (B.xR + 1) y, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩,
                (W.ray y).walkBetween k (W.lo (B.xR + 1) y), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
              · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset _ _ u hu
                have hk_ge : W.lo y y ≤ k := hlo
                exact W.ray_mem_boxExt B (by omega)
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyin.1, hyin.2, Or.inr (by omega)⟩))))
              · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset _ _ u hu
                exact W.ray_mem_nearNode_left (by omega)
                  (by have := B.hwidth; have := B.hoct; omega)
                  (by simp only [Nat.add_sub_cancel]; omega) (by omega)
  · -- Vertical internal vertex `z ∈ W.vertInt x y hyx`
    simp only [Set.mem_iUnion] at hV
    obtain ⟨x, y, hyx, hzv⟩ := hV
    have hout : x < B.xL ∨ B.xR < x ∨ y < B.yB ∨ B.yT ≤ y := by
      by_contra h; push Not at h
      by_cases hxL : x = B.xL
      · subst hxL
        exact hnotC (Or.inr (Or.inr (Set.mem_iUnion.mpr
          ⟨y, Set.mem_iUnion.mpr ⟨⟨h.2.2.1, h.2.2.2⟩, hzv⟩⟩)))
      · by_cases hxR : x = B.xR
        · subst hxR
          exact hnotC (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr
            ⟨y, Set.mem_iUnion.mpr ⟨⟨h.2.2.1, h.2.2.2⟩, hzv⟩⟩)))))
        · exact hnotI (Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr
            ⟨y, Set.mem_iUnion.mpr ⟨⟨by omega, by omega, h.2.2.1, h.2.2.2⟩, hzv⟩⟩⟩))
    have hprefV : ∀ X : ℕ, x ≤ X → z ∈ W.octPrefix X := fun X hxX ↦
      Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxX,
        Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hyx, hzv⟩⟩⟩⟩)
    have hnearV_bot : ∀ (u : V),
        (u ∈ W.vertInt x y hyx ∨ u = (W.ray y).1 (W.uUp x y)) → u ∈ W.nearNode x y := by
      rintro u (hint | rfl)
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨hyx, hint⟩))
      · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr
          ⟨⟨le_of_lt hyx, by omega, by omega⟩, W.uUp x y, W.uUp_mem_window _ _, rfl⟩⟩)))
    rcases hout with hxy | hxy | hxy | hyT
    · obtain ⟨P, hP⟩ := BrickWall.vert_walk_to_bot W hyx hzv.1 hzv.2.2
      refine ⟨x, y, le_of_lt hyx, Or.inl hxy, fun X _ hxX ↦ hprefV X hxX,
        (W.ray y).1 (W.uUp x y), ⟨W.uUp x y, W.uUp_mem_window _ _, rfl⟩, P, fun u hu ↦ ?_,
        fun u hu ↦ hnearV_bot u (hP u hu)⟩
      rcases hP u hu with hint | rfl
      · exact W.vertInt_mem_boxExt B hyx (Or.inl hxy) hint
      · exact W.node_subset_boxExt B (le_of_lt hyx) (Or.inl hxy)
          ⟨W.uUp x y, W.uUp_mem_window _ _, rfl⟩
    · obtain ⟨P, hP⟩ := BrickWall.vert_walk_to_bot W hyx hzv.1 hzv.2.2
      refine ⟨x, y, le_of_lt hyx, Or.inr (Or.inl hxy), fun X _ hxX ↦ hprefV X hxX,
        (W.ray y).1 (W.uUp x y), ⟨W.uUp x y, W.uUp_mem_window _ _, rfl⟩, P, fun u hu ↦ ?_,
        fun u hu ↦ hnearV_bot u (hP u hu)⟩
      rcases hP u hu with hint | rfl
      · exact W.vertInt_mem_boxExt B hyx (Or.inr (Or.inl hxy)) hint
      · exact W.node_subset_boxExt B (le_of_lt hyx) (Or.inr (Or.inl hxy))
          ⟨W.uUp x y, W.uUp_mem_window _ _, rfl⟩
    · obtain ⟨P, hP⟩ := BrickWall.vert_walk_to_bot W hyx hzv.1 hzv.2.2
      refine ⟨x, y, le_of_lt hyx, Or.inr (Or.inr (Or.inl hxy)), fun X _ hxX ↦ hprefV X hxX,
        (W.ray y).1 (W.uUp x y), ⟨W.uUp x y, W.uUp_mem_window _ _, rfl⟩, P, fun u hu ↦ ?_,
        fun u hu ↦ hnearV_bot u (hP u hu)⟩
      rcases hP u hu with hint | rfl
      · exact W.vertInt_mem_boxExt B hyx (Or.inr (Or.inr (Or.inl hxy))) hint
      · exact W.node_subset_boxExt B (le_of_lt hyx) (Or.inr (Or.inr (Or.inl hxy)))
          ⟨W.uUp x y, W.uUp_mem_window _ _, rfl⟩
    · obtain ⟨P, hP⟩ := BrickWall.vert_walk_to_top W hyx hzv.1 hzv.2.1
      refine ⟨x, y + 1, hyx, Or.inr (Or.inr (Or.inr (by omega))), fun X _ hxX ↦ hprefV X hxX,
        (W.ray (y + 1)).1 (W.uDown x (y + 1)), ⟨W.uDown x (y + 1), W.uDown_mem_window _ _, rfl⟩,
        P, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · rcases hP u hu with hint | rfl
        · exact W.vertInt_mem_boxExt B hyx (Or.inr (Or.inr (Or.inr hyT))) hint
        · exact W.node_subset_boxExt B hyx (Or.inr (Or.inr (Or.inr (by omega))))
            ⟨W.uDown x (y + 1), W.uDown_mem_window _ _, rfl⟩
      · rcases hP u hu with hint | rfl
        · exact Or.inr (Set.mem_iUnion.mpr ⟨by simp only [Nat.add_sub_cancel]; exact hyx,
            by simpa only [Nat.add_sub_cancel] using hint⟩)
        · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr
            ⟨⟨hyx, by omega, by omega⟩, W.uDown x (y + 1), W.uDown_mem_window _ _, rfl⟩⟩)))

end BoxExterior

end SimpleGraph
