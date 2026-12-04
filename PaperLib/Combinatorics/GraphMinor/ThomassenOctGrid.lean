module

public import PaperLib.Combinatorics.GraphMinor.ThomassenHalfGrid
public import PaperLib.Combinatorics.GraphMinor.ThomassenMenger

/-!
# Brick Half-Wall Shifting and Octant Grid Walk Lifting

This module develops two foundational geometric tools on a subdivided brick half-wall
`W : SimpleGraph.BrickWall G`:

1. **Shifting past finite forbidden sets** (`BrickWall.shift`, `BrickWall.exists_shift_disjoint`):
   for any finite set `Used : Set V`, shifting columns by a sufficiently large `X₁ ≥ 1` yields a
   clean `BrickWall G` completely disjoint from `Used`.
2. **Octant grid decomposition and walk lifting** (`octGridGraph`, `BrickWall.node`,
   `BrickWall.octVerts`, `BrickWall.exists_liftOctWalk`, `BrickWall.octWalkTube_disjoint`):
   views the octant `0 ≤ y ≤ x` of `W` as pairwise disjoint fat nodes joined by pairwise internally
   disjoint horizontal and vertical edge tubes, lifting vertex-disjoint walks in `octGridGraph` to
   vertex-disjoint walks in `G`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section RayTailAndWallShift

variable {V : Type u} {G : SimpleGraph V}

/-- The tail of a ray starting at index `k`. -/
def Ray.tail (r : G.Ray) (k : ℕ) : G.Ray :=
  ⟨fun n ↦ r.1 (k + n),
    fun _ _ h ↦ Nat.add_left_cancel (r.injective h),
    fun n ↦ by simpa [Nat.add_assoc] using r.adj (k + n)⟩

@[simp] lemma Ray.tail_apply (r : G.Ray) (k n : ℕ) : (r.tail k).1 n = r.1 (k + n) := rfl

/-- Walk along a ray between arbitrary indices `a` and `b` (forward or backward). -/
def Ray.walkBetween (r : G.Ray) (a b : ℕ) : G.Walk (r.1 a) (r.1 b) :=
  if h : a ≤ b then r.walkOfLe h else (r.walkOfLe (le_of_not_ge h)).reverse

theorem Ray.support_walkBetween_subset (r : G.Ray) (a b : ℕ) :
    ∀ z ∈ (r.walkBetween a b).support, ∃ t, min a b ≤ t ∧ t ≤ max a b ∧ r.1 t = z := by
  intro z hz
  unfold Ray.walkBetween at hz
  split_ifs at hz with h
  · obtain ⟨t, ht1, ht2, rfl⟩ := r.support_walkOfLe_subset h z hz
    exact ⟨t, by omega, by omega, rfl⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨t, ht1, ht2, rfl⟩ := r.support_walkOfLe_subset (le_of_not_ge h) z hz
    exact ⟨t, by omega, by omega, rfl⟩

/-- Lower endpoint of column `x`'s attachment window on row `y`. -/
def BrickWall.lo (W : BrickWall G) (x y : ℕ) : ℕ := min (W.uDown x y) (W.uUp x y)

/-- Upper endpoint of column `x`'s attachment window on row `y`. -/
def BrickWall.hi (W : BrickWall G) (x y : ℕ) : ℕ := max (W.uDown x y) (W.uUp x y)

lemma BrickWall.lo_le_hi (W : BrickWall G) (x y : ℕ) : W.lo x y ≤ W.hi x y :=
  le_trans (min_le_left _ _) (le_max_left _ _)

lemma BrickWall.uDown_mem_window (W : BrickWall G) (x y : ℕ) :
    W.lo x y ≤ W.uDown x y ∧ W.uDown x y ≤ W.hi x y :=
  ⟨min_le_left _ _, le_max_left _ _⟩

lemma BrickWall.uUp_mem_window (W : BrickWall G) (x y : ℕ) :
    W.lo x y ≤ W.uUp x y ∧ W.uUp x y ≤ W.hi x y :=
  ⟨min_le_right _ _, le_max_right _ _⟩

lemma BrickWall.hi_lt_lo (W : BrickWall G) {x₁ x₂ y : ℕ} (hy : y ≤ x₁) (hx : x₁ < x₂) :
    W.hi x₁ y < W.lo x₂ y :=
  W.window_lt_of_lt hy hx

lemma BrickWall.lo_le_lo (W : BrickWall G) {x₁ x₂ y : ℕ} (hy : y ≤ x₁) (hx : x₁ ≤ x₂) :
    W.lo x₁ y ≤ W.lo x₂ y := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (lt_of_le_of_lt (W.lo_le_hi x₁ y) (W.hi_lt_lo hy hlt))

lemma BrickWall.hi_le_hi (W : BrickWall G) {x₁ x₂ y : ℕ} (hy : y ≤ x₁) (hx : x₁ ≤ x₂) :
    W.hi x₁ y ≤ W.hi x₂ y := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (lt_of_lt_of_le (W.hi_lt_lo hy hlt) (W.lo_le_hi x₂ y))

/-- All vertices appearing anywhere in a `BrickWall` (all horizontal rays and vertical paths). -/
def BrickWall.allVerts (W : BrickWall G) : Set V :=
  (⋃ y : ℕ, Set.range (W.ray y).1) ∪
    (⋃ x : ℕ, ⋃ y : ℕ, ⋃ (h : y < x), {z : V | z ∈ (W.vert x y h).support})

/-- Offset on row `y` used when shifting a `BrickWall` by `X₁` columns. -/
def BrickWall.shiftOff (W : BrickWall G) (X₁ y : ℕ) : ℕ :=
  if y < X₁ then W.lo (X₁ + y) y else 0

lemma BrickWall.shiftOff_le_lo (W : BrickWall G) (X₁ : ℕ) {x y : ℕ} (hy : y ≤ x) :
    W.shiftOff X₁ y ≤ W.lo (X₁ + x) y := by
  unfold BrickWall.shiftOff
  split_ifs with hlt
  · exact W.lo_le_lo (by omega) (by omega)
  · exact Nat.zero_le _

lemma BrickWall.shiftOff_pos (W : BrickWall G) {X₁ y : ℕ} (hy : y < X₁) :
    1 ≤ W.shiftOff X₁ y := by
  simp only [BrickWall.shiftOff, hy, ↓reduceIte]
  have h1 : W.hi y y < W.lo (X₁ + y) y := W.hi_lt_lo le_rfl (by omega)
  omega

/-- Shift a `BrickWall` to columns `≥ X₁`, dropping initial prefixes on rows `y < X₁`. -/
def BrickWall.shift (W : BrickWall G) (X₁ : ℕ) (hX₁ : 1 ≤ X₁) : BrickWall G where
  ray y := (W.ray y).tail (W.shiftOff X₁ y)
  ray_disjoint y₁ y₂ hne := by
    refine (W.ray_disjoint hne).mono ?_ ?_
    · rintro v ⟨k, rfl⟩; exact ⟨W.shiftOff X₁ y₁ + k, rfl⟩
    · rintro v ⟨k, rfl⟩; exact ⟨W.shiftOff X₁ y₂ + k, rfl⟩
  uUp x y := W.uUp (X₁ + x) y - W.shiftOff X₁ y
  uDown x y := W.uDown (X₁ + x) y - W.shiftOff X₁ y
  window_strictMono x y hy := by
    have h1 := W.shiftOff_le_lo X₁ hy
    have h2 := W.shiftOff_le_lo X₁ (show y ≤ x + 1 by omega)
    have hlt := W.hi_lt_lo (show y ≤ X₁ + x by omega) (show X₁ + x < X₁ + (x + 1) by omega)
    have hd1 := W.uDown_mem_window (X₁ + x) y
    have hu1 := W.uUp_mem_window (X₁ + x) y
    have hd2 := W.uDown_mem_window (X₁ + (x + 1)) y
    have hu2 := W.uUp_mem_window (X₁ + (x + 1)) y
    dsimp only [BrickWall.lo, BrickWall.hi] at *
    omega
  vert x y hy :=
    (W.vert (X₁ + x) y (by omega)).copy
      (by
        change (W.ray y).1 (W.uUp (X₁ + x) y) =
          (W.ray y).1 (W.shiftOff X₁ y + (W.uUp (X₁ + x) y - W.shiftOff X₁ y))
        have h1 := W.shiftOff_le_lo X₁ (show y ≤ x by omega)
        have h2 := (W.uUp_mem_window (X₁ + x) y).1
        exact congrArg (W.ray y).1 (by omega))
      (by
        change (W.ray (y + 1)).1 (W.uDown (X₁ + x) (y + 1)) =
          (W.ray (y + 1)).1 (W.shiftOff X₁ (y + 1) +
            (W.uDown (X₁ + x) (y + 1) - W.shiftOff X₁ (y + 1)))
        have h1 := W.shiftOff_le_lo X₁ (show y + 1 ≤ x by omega)
        have h2 := (W.uDown_mem_window (X₁ + x) (y + 1)).1
        exact congrArg (W.ray (y + 1)).1 (by omega))
  vert_isPath x y hy := (Walk.isPath_copy _ _ _).mpr (W.vert_isPath (X₁ + x) y (by omega))
  vert_int_disjoint_ray x y hy z hz hza hzb w hw := by
    rw [Walk.support_copy] at hz
    have h1 := W.shiftOff_le_lo X₁ (show y ≤ x by omega)
    have h2 := (W.uUp_mem_window (X₁ + x) y).1
    have h3 := W.shiftOff_le_lo X₁ (show y + 1 ≤ x by omega)
    have h4 := (W.uDown_mem_window (X₁ + x) (y + 1)).1
    have hza' : z ≠ (W.ray y).1 (W.uUp (X₁ + x) y) := by
      intro h; apply hza; rw [h]; exact congrArg (W.ray y).1 (by omega)
    have hzb' : z ≠ (W.ray (y + 1)).1 (W.uDown (X₁ + x) (y + 1)) := by
      intro h; apply hzb; rw [h]; exact congrArg (W.ray (y + 1)).1 (by omega)
    obtain ⟨k, hk⟩ := hw
    exact W.vert_int_disjoint_ray (X₁ + x) y (by omega) z hz hza' hzb' w ⟨W.shiftOff X₁ w + k, hk⟩
  vert_int_disjoint_vert x y x' y' hy hy' hne z hz hza hzb hz' := by
    rw [Walk.support_copy] at hz hz'
    have h1 := W.shiftOff_le_lo X₁ (show y ≤ x by omega)
    have h2 := (W.uUp_mem_window (X₁ + x) y).1
    have h3 := W.shiftOff_le_lo X₁ (show y + 1 ≤ x by omega)
    have h4 := (W.uDown_mem_window (X₁ + x) (y + 1)).1
    have hza' : z ≠ (W.ray y).1 (W.uUp (X₁ + x) y) := by
      intro h; apply hza; rw [h]; exact congrArg (W.ray y).1 (by omega)
    have hzb' : z ≠ (W.ray (y + 1)).1 (W.uDown (X₁ + x) (y + 1)) := by
      intro h; apply hzb; rw [h]; exact congrArg (W.ray (y + 1)).1 (by omega)
    have hne' : (X₁ + x, y) ≠ (X₁ + x', y') := by
      intro h; apply hne
      have hx : X₁ + x = X₁ + x' := congrArg Prod.fst h
      have hy'' : y = y' := congrArg Prod.snd h
      exact Prod.ext (by omega) hy''
    exact W.vert_int_disjoint_vert (X₁ + x) y (X₁ + x') y' (by omega) (by omega) hne' z hz hza'
      hzb' hz'

/-- For any finite forbidden set `Used` and minimum threshold `M`, there is a shift `X₁ ≥ max 1 M`
making `W.shift X₁` completely disjoint from `Used`. -/
theorem BrickWall.exists_shift_disjoint (W : BrickWall G) {Used : Set V} (hUsed : Used.Finite)
    (M : ℕ) :
    ∃ (X₁ : ℕ) (hX₁ : 1 ≤ X₁), M ≤ X₁ ∧ Disjoint Used (W.shift X₁ hX₁).allVerts := by
  classical
  let U : Finset V := hUsed.toFinset
  have hrow_hit : ∀ u ∈ U, ∃ N : ℕ, ∀ y ≥ N, u ∉ Set.range (W.ray y).1 := by
    intro u _
    by_cases h : ∃ y, u ∈ Set.range (W.ray y).1
    · obtain ⟨y₀, hy₀⟩ := h
      refine ⟨y₀ + 1, fun y hy hmem ↦ ?_⟩
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y₀ ≠ y)) hy₀ hmem
    · push Not at h
      exact ⟨0, fun y _ ↦ h y⟩
  have hvert_hit : ∀ u ∈ U, ∃ N : ℕ, ∀ x ≥ N, ∀ (y : ℕ) (hy : y < x),
      u ∈ (W.vert x y hy).support →
      u = (W.ray y).1 (W.uUp x y) ∨ u = (W.ray (y + 1)).1 (W.uDown x (y + 1)) := by
    intro u _
    by_cases h : ∃ x : ℕ, ∃ y : ℕ, ∃ hy : y < x, u ∈ (W.vert x y hy).support ∧
        u ≠ (W.ray y).1 (W.uUp x y) ∧ u ≠ (W.ray (y + 1)).1 (W.uDown x (y + 1))
    · obtain ⟨x₀, y₀, hy₀, hmem₀, hne1, hne2⟩ := h
      refine ⟨x₀ + 1, fun x hx y hy hmem ↦ ?_⟩
      exfalso
      have hpair : (x₀, y₀) ≠ (x, y) := fun heq ↦ by
        have : x₀ = x := congrArg Prod.fst heq; omega
      exact W.vert_int_disjoint_vert x₀ y₀ x y hy₀ hy hpair u hmem₀ hne1 hne2 hmem
    · push Not at h
      refine ⟨0, fun x _ y hy hmem ↦ ?_⟩
      by_cases h1 : u = (W.ray y).1 (W.uUp x y)
      · exact Or.inl h1
      · exact Or.inr (h x y hy hmem h1)
  choose Nr hNr using hrow_hit
  choose Nv hNv using hvert_hit
  let Y₀ : ℕ := max (max 1 M) (max (U.attach.sup fun u ↦ Nr u.1 u.2)
    (U.attach.sup fun u ↦ Nv u.1 u.2))
  have hidx_hit : ∀ y : Fin Y₀, ∃ T : ℕ, ∀ u ∈ U, ∀ k ≥ T, (W.ray y.1).1 k ≠ u := by
    intro y
    let f : V → ℕ := fun u ↦
      if h : ∃ k, (W.ray y.1).1 k = u then h.choose + 1 else 0
    refine ⟨U.sup f, fun u hu k hk hku ↦ ?_⟩
    have hle : f u ≤ U.sup f := Finset.le_sup (f := f) hu
    have hex : ∃ k', (W.ray y.1).1 k' = u := ⟨k, hku⟩
    have hfeq : f u = hex.choose + 1 := by simp only [f, hex, ↓reduceDIte]
    have hk_eq : k = hex.choose := (W.ray y.1).injective (hku.trans hex.choose_spec.symm)
    omega
  choose Tidx hTidx using hidx_hit
  let Tmax : ℕ := Finset.univ.sup Tidx
  let X₁ : ℕ := Y₀ + Tmax + 1
  have hX₁ : 1 ≤ X₁ := by omega
  have hMX₁ : M ≤ X₁ := by omega
  refine ⟨X₁, hX₁, hMX₁, ?_⟩
  rw [Set.disjoint_left]
  intro u hu hall
  have huU : u ∈ U := hUsed.mem_toFinset.mpr hu
  have hY₀_r : Nr u huU ≤ Y₀ :=
    le_trans (le_trans (Finset.le_sup (f := fun x : {x // x ∈ U} ↦ Nr x.1 x.2)
      (Finset.mem_attach U ⟨u, huU⟩)) (le_max_left _ _)) (le_max_right _ _)
  have hY₀_v : Nv u huU ≤ Y₀ :=
    le_trans (le_trans (Finset.le_sup (f := fun x : {x // x ∈ U} ↦ Nv x.1 x.2)
      (Finset.mem_attach U ⟨u, huU⟩)) (le_max_right _ _)) (le_max_right _ _)
  have hno_ray : ∀ y, u ∉ Set.range ((W.shift X₁ hX₁).ray y).1 := by
    intro y ⟨k, hk⟩
    change (W.ray y).1 (W.shiftOff X₁ y + k) = u at hk
    by_cases hy : y < Y₀
    · have hyX : y < X₁ := by omega
      have hge : Tmax ≤ W.shiftOff X₁ y := by
        simp only [BrickWall.shiftOff, hyX, ↓reduceIte]
        have hstep : ∀ d, d ≤ W.lo (y + d) y := by
          intro d
          induction d with
          | zero => exact Nat.zero_le _
          | succ d ih =>
            have hlt := W.hi_lt_lo (show y ≤ y + d by omega) (show y + d < y + (d + 1) by omega)
            have hle := W.lo_le_hi (y + d) y
            omega
        have h := hstep X₁
        rw [Nat.add_comm] at h
        omega
      have hTy : Tidx ⟨y, hy⟩ ≤ Tmax :=
        Finset.le_sup (f := Tidx) (Finset.mem_univ (⟨y, hy⟩ : Fin Y₀))
      exact hTidx ⟨y, hy⟩ u huU (W.shiftOff X₁ y + k) (by omega) hk
    · exact hNr u huU y (by omega) ⟨W.shiftOff X₁ y + k, hk⟩
  rcases hall with h1 | h2
  · rw [Set.mem_iUnion] at h1
    obtain ⟨y, hy⟩ := h1
    exact hno_ray y hy
  · simp only [Set.mem_iUnion] at h2
    obtain ⟨x, y, hy, hmem⟩ := h2
    change u ∈ ((W.shift X₁ hX₁).vert x y hy).support at hmem
    have hmemW : u ∈ (W.vert (X₁ + x) y (by omega)).support := by
      dsimp only [BrickWall.shift] at hmem
      rwa [Walk.support_copy] at hmem
    have h1 := W.shiftOff_le_lo X₁ (show y ≤ x by omega)
    have h2' := (W.uUp_mem_window (X₁ + x) y).1
    have h3 := W.shiftOff_le_lo X₁ (show y + 1 ≤ x by omega)
    have h4 := (W.uDown_mem_window (X₁ + x) (y + 1)).1
    rcases hNv u huU (X₁ + x) (by omega) y (by omega) hmemW with h_eq | h_eq
    · refine hno_ray y ⟨W.uUp (X₁ + x) y - W.shiftOff X₁ y, ?_⟩
      change (W.ray y).1 (W.shiftOff X₁ y + (W.uUp (X₁ + x) y - W.shiftOff X₁ y)) = u
      rw [Nat.add_sub_of_le (le_trans h1 h2'), h_eq]
    · refine hno_ray (y + 1) ⟨W.uDown (X₁ + x) (y + 1) - W.shiftOff X₁ (y + 1), ?_⟩
      change (W.ray (y + 1)).1 (W.shiftOff X₁ (y + 1) +
        (W.uDown (X₁ + x) (y + 1) - W.shiftOff X₁ (y + 1))) = u
      rw [Nat.add_sub_of_le (le_trans h3 h4), h_eq]

end RayTailAndWallShift

/-! ### 2. Octant Grid Decomposition and Abstract Walk Lifting -/

section OctantGrid

variable {V : Type u} {G : SimpleGraph V}

/-- The abstract octant grid graph on `ℕ × ℕ`, with edges between adjacent lattice points in
`{p : ℕ × ℕ | p.2 ≤ p.1}`. -/
def octGridGraph : SimpleGraph (ℕ × ℕ) where
  Adj p q :=
    (p.2 ≤ p.1 ∧ q.2 ≤ q.1) ∧
    ((p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
     (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)))
  symm := ⟨fun _ _ h ↦ ⟨⟨h.1.2, h.1.1⟩, h.2.elim
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h.2 with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩ <;> omega⟩

/-- The fat node at grid coordinate `(x, y)` (`y ≤ x`): the closed window `[lo x y, hi x y]` on
`W.ray y`. -/
def BrickWall.node (W : BrickWall G) (x y : ℕ) : Set V :=
  (W.ray y).1 '' Set.Icc (W.lo x y) (W.hi x y)

/-- The open horizontal edge tube strictly between column `x` and column `x + 1` on row `y`. -/
def BrickWall.horizOpen (W : BrickWall G) (x y : ℕ) : Set V :=
  (W.ray y).1 '' Set.Ioo (W.hi x y) (W.lo (x + 1) y)

/-- The internal vertices of vertical connector `W.vert x y` (`y < x`). -/
def BrickWall.vertInt (W : BrickWall G) (x y : ℕ) (h : y < x) : Set V :=
  {z : V | z ∈ (W.vert x y h).support ∧
    z ≠ (W.ray y).1 (W.uUp x y) ∧ z ≠ (W.ray (y + 1)).1 (W.uDown x (y + 1))}

/-- All vertices of the octant grid `0 ≤ y ≤ x` inside `W`. -/
def BrickWall.octVerts (W : BrickWall G) : Set V :=
  (⋃ y : ℕ, (W.ray y).1 '' Set.Ici (W.lo y y)) ∪
    (⋃ x : ℕ, ⋃ y : ℕ, ⋃ (h : y < x), W.vertInt x y h)

lemma BrickWall.octVerts_subset_allVerts (W : BrickWall G) : W.octVerts ⊆ W.allVerts := by
  rintro z (h1 | h2)
  · left
    rw [Set.mem_iUnion] at h1 ⊢
    obtain ⟨y, k, _, rfl⟩ := h1
    exact ⟨y, k, rfl⟩
  · right
    simp only [Set.mem_iUnion] at h2 ⊢
    obtain ⟨x, y, hy, hz, -, -⟩ := h2
    exact ⟨x, y, hy, hz⟩

lemma BrickWall.node_subset_octVerts (W : BrickWall G) {x y : ℕ} (hy : y ≤ x) :
    W.node x y ⊆ W.octVerts := by
  rintro _ ⟨k, ⟨hk1, _⟩, rfl⟩
  left
  rw [Set.mem_iUnion]
  exact ⟨y, k, le_trans (W.lo_le_lo le_rfl hy) hk1, rfl⟩

lemma BrickWall.horizOpen_subset_octVerts (W : BrickWall G) {x y : ℕ} (hy : y ≤ x) :
    W.horizOpen x y ⊆ W.octVerts := by
  rintro _ ⟨k, ⟨hk1, _⟩, rfl⟩
  left
  rw [Set.mem_iUnion]
  exact ⟨y, k, le_trans (W.lo_le_lo le_rfl hy) (le_trans (W.lo_le_hi x y) (le_of_lt hk1)), rfl⟩

lemma BrickWall.vertInt_subset_octVerts (W : BrickWall G) {x y : ℕ} (hy : y < x) :
    W.vertInt x y hy ⊆ W.octVerts := by
  intro z hz
  right
  simp only [Set.mem_iUnion]
  exact ⟨x, y, hy, hz⟩

lemma BrickWall.node_disjoint (W : BrickWall G) {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : y₁ ≤ x₁) (h₂ : y₂ ≤ x₂) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    Disjoint (W.node x₁ y₁) (W.node x₂ y₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k₁, ⟨hk₁a, hk₁b⟩, rfl⟩ ⟨k₂, ⟨hk₂a, hk₂b⟩, heq⟩
  by_cases hy : y₁ = y₂
  · subst hy
    have hkx : x₁ ≠ x₂ := fun hx ↦ hne (Prod.ext hx rfl)
    have hkeq : k₁ = k₂ := (W.ray y₁).injective heq.symm
    subst hkeq
    rcases lt_or_gt_of_ne hkx with hlt | hgt
    · have := W.hi_lt_lo h₁ hlt; omega
    · have := W.hi_lt_lo h₂ hgt; omega
  · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k₁, rfl⟩ ⟨k₂, heq⟩

lemma BrickWall.horizOpen_disjoint_node (W : BrickWall G) {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : y₁ ≤ x₁) (h₂ : y₂ ≤ x₂) :
    Disjoint (W.horizOpen x₁ y₁) (W.node x₂ y₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k₁, ⟨hk₁a, hk₁b⟩, rfl⟩ ⟨k₂, ⟨hk₂a, hk₂b⟩, heq⟩
  by_cases hy : y₁ = y₂
  · subst hy
    have hkeq : k₁ = k₂ := (W.ray y₁).injective heq.symm
    subst hkeq
    by_cases hx : x₂ ≤ x₁
    · have := W.hi_le_hi h₂ hx; omega
    · have := W.lo_le_lo (show y₁ ≤ x₁ + 1 by omega) (show x₁ + 1 ≤ x₂ by omega); omega
  · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k₁, rfl⟩ ⟨k₂, heq⟩

lemma BrickWall.horizOpen_disjoint_horizOpen (W : BrickWall G) {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : y₁ ≤ x₁) (h₂ : y₂ ≤ x₂) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    Disjoint (W.horizOpen x₁ y₁) (W.horizOpen x₂ y₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k₁, ⟨hk₁a, hk₁b⟩, rfl⟩ ⟨k₂, ⟨hk₂a, hk₂b⟩, heq⟩
  by_cases hy : y₁ = y₂
  · subst hy
    have hkx : x₁ ≠ x₂ := fun hx ↦ hne (Prod.ext hx rfl)
    have hkeq : k₁ = k₂ := (W.ray y₁).injective heq.symm
    subst hkeq
    rcases lt_or_gt_of_ne hkx with hlt | hgt
    · have hle := W.lo_le_lo (show y₁ ≤ x₁ + 1 by omega) (show x₁ + 1 ≤ x₂ by omega)
      have hmid := W.lo_le_hi x₂ y₁
      omega
    · have hle := W.lo_le_lo (show y₁ ≤ x₂ + 1 by omega) (show x₂ + 1 ≤ x₁ by omega)
      have hmid := W.lo_le_hi x₁ y₁
      omega
  · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨k₁, rfl⟩ ⟨k₂, heq⟩

lemma BrickWall.vertInt_disjoint_node (W : BrickWall G) {x₁ y₁ x₂ y₂ : ℕ} (h₁ : y₁ < x₁) :
    Disjoint (W.vertInt x₁ y₁ h₁) (W.node x₂ y₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz, hza, hzb⟩ ⟨k, _, rfl⟩
  exact W.vert_int_disjoint_ray x₁ y₁ h₁ _ hz hza hzb y₂ ⟨k, rfl⟩

lemma BrickWall.vertInt_disjoint_horizOpen (W : BrickWall G) {x₁ y₁ x₂ y₂ : ℕ} (h₁ : y₁ < x₁) :
    Disjoint (W.vertInt x₁ y₁ h₁) (W.horizOpen x₂ y₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz, hza, hzb⟩ ⟨k, _, rfl⟩
  exact W.vert_int_disjoint_ray x₁ y₁ h₁ _ hz hza hzb y₂ ⟨k, rfl⟩

lemma BrickWall.vertInt_disjoint_vertInt (W : BrickWall G) {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : y₁ < x₁) (h₂ : y₂ < x₂) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    Disjoint (W.vertInt x₁ y₁ h₁) (W.vertInt x₂ y₂ h₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz₁, hza₁, hzb₁⟩ ⟨hz₂, -, -⟩
  exact W.vert_int_disjoint_vert x₁ y₁ x₂ y₂ h₁ h₂ hne z hz₁ hza₁ hzb₁ hz₂

/-- Open edge tube between two adjacent octant grid points `p, q` (disjoint from all fat nodes). -/
def BrickWall.edgeOpen (W : BrickWall G) (p q : ℕ × ℕ) : Set V :=
  if p.2 = q.2 ∧ p.1 + 1 = q.1 then W.horizOpen p.1 p.2
  else if p.2 = q.2 ∧ q.1 + 1 = p.1 then W.horizOpen q.1 q.2
  else if h : p.1 = q.1 ∧ p.2 + 1 = q.2 ∧ p.2 < p.1 then W.vertInt p.1 p.2 h.2.2
  else if h : p.1 = q.1 ∧ q.2 + 1 = p.2 ∧ q.2 < q.1 then W.vertInt q.1 q.2 h.2.2
  else ∅

lemma BrickWall.edgeOpen_mem_cases (W : BrickWall G) {p q : ℕ × ℕ} {z : V}
    (hz : z ∈ W.edgeOpen p q) :
    (p.2 = q.2 ∧ p.1 + 1 = q.1 ∧ z ∈ W.horizOpen p.1 p.2) ∨
    (p.2 = q.2 ∧ q.1 + 1 = p.1 ∧ z ∈ W.horizOpen q.1 q.2) ∨
    (∃ h : p.2 < p.1, p.1 = q.1 ∧ p.2 + 1 = q.2 ∧ z ∈ W.vertInt p.1 p.2 h) ∨
    (∃ h : q.2 < q.1, p.1 = q.1 ∧ q.2 + 1 = p.2 ∧ z ∈ W.vertInt q.1 q.2 h) := by
  unfold BrickWall.edgeOpen at hz
  split_ifs at hz with c1 c2 c3 c4
  · exact Or.inl ⟨c1.1, c1.2, hz⟩
  · exact Or.inr (Or.inl ⟨c2.1, c2.2, hz⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c3.2.2, c3.1, c3.2.1, hz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c4.2.2, c4.1, c4.2.1, hz⟩))
  · exact hz.elim

lemma BrickWall.edgeOpen_disjoint_node (W : BrickWall G) {p q : ℕ × ℕ}
    (hadj : octGridGraph.Adj p q) {x y : ℕ} (hy : y ≤ x) :
    Disjoint (W.edgeOpen p q) (W.node x y) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases W.edgeOpen_mem_cases hz1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hl, _, _, h⟩ | ⟨hl, _, _, h⟩
  · exact Set.disjoint_left.mp (W.horizOpen_disjoint_node hadj.1.1 hy) h hz2
  · exact Set.disjoint_left.mp (W.horizOpen_disjoint_node hadj.1.2 hy) h hz2
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_node hl) h hz2
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_node hl) h hz2

lemma BrickWall.edgeOpen_disjoint_of_ne_pairs (W : BrickWall G) {p₁ q₁ p₂ q₂ : ℕ × ℕ}
    (h₁ : octGridGraph.Adj p₁ q₁) (h₂ : octGridGraph.Adj p₂ q₂)
    (hdisj : p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂) :
    Disjoint (W.edgeOpen p₁ q₁) (W.edgeOpen p₂ q₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases W.edgeOpen_mem_cases hz1 with ⟨_, _, a⟩ | ⟨_, _, a⟩ | ⟨hl1, _, _, a⟩ | ⟨hl1, _, _, a⟩ <;>
  rcases W.edgeOpen_mem_cases hz2 with ⟨_, _, b⟩ | ⟨_, _, b⟩ | ⟨hl2, _, _, b⟩ | ⟨hl2, _, _, b⟩
  · exact Set.disjoint_left.mp (W.horizOpen_disjoint_horizOpen h₁.1.1 h₂.1.1 hdisj.1) a b
  · exact Set.disjoint_left.mp (W.horizOpen_disjoint_horizOpen h₁.1.1 h₂.1.2 hdisj.2.1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl2) b a
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl2) b a
  · exact Set.disjoint_left.mp (W.horizOpen_disjoint_horizOpen h₁.1.2 h₂.1.1 hdisj.2.2.1) a b
  · exact Set.disjoint_left.mp (W.horizOpen_disjoint_horizOpen h₁.1.2 h₂.1.2 hdisj.2.2.2) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl2) b a
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl2) b a
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl1 hl2 hdisj.1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl1 hl2 hdisj.2.1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_horizOpen hl1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl1 hl2 hdisj.2.2.1) a b
  · exact Set.disjoint_left.mp (W.vertInt_disjoint_vertInt hl1 hl2 hdisj.2.2.2) a b

/-- Walk inside a single fat node `W.node x y` between any two vertices in it. -/
lemma BrickWall.exists_walk_in_node (W : BrickWall G) {x y : ℕ} {u v : V}
    (hu : u ∈ W.node x y) (hv : v ∈ W.node x y) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ W.node x y := by
  obtain ⟨ku, ⟨hku1, hku2⟩, rfl⟩ := hu
  obtain ⟨kv, ⟨hkv1, hkv2⟩, rfl⟩ := hv
  refine ⟨(W.ray y).walkBetween ku kv, fun z hz ↦ ?_⟩
  obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset ku kv z hz
  exact ⟨t, ⟨le_trans (le_min hku1 hkv1) ht1, le_trans ht2 (max_le hku2 hkv2)⟩, rfl⟩

/-- Walk across a single octant-grid edge `octGridGraph.Adj p q`, staying inside
`W.node p ∪ W.edgeOpen p q ∪ W.node q`. -/
lemma BrickWall.exists_walk_of_octAdj (W : BrickWall G) {p q : ℕ × ℕ}
    (hadj : octGridGraph.Adj p q) {u v : V}
    (hu : u ∈ W.node p.1 p.2) (hv : v ∈ W.node q.1 q.2) :
    ∃ P : G.Walk u v, ∀ z ∈ P.support,
      z ∈ W.node p.1 p.2 ∨ z ∈ W.edgeOpen p q ∨ z ∈ W.node q.1 q.2 := by
  rcases hadj.2 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · -- Horizontal step right
    have heq_open : W.edgeOpen p q = W.horizOpen p.1 p.2 := by
      simp only [BrickWall.edgeOpen, hy, hx, and_self, ↓reduceIte]
    obtain ⟨ku, ⟨hku1, hku2⟩, rfl⟩ := hu
    obtain ⟨kv, ⟨hkv1, hkv2⟩, rfl⟩ := hv
    have hlt : W.hi p.1 p.2 < W.lo q.1 p.2 := by
      rw [← hx]; exact W.hi_lt_lo hadj.1.1 (by omega)
    rw [← hy] at hkv1 hkv2
    have hle : ku ≤ kv := by omega
    let P : G.Walk ((W.ray p.2).1 ku) ((W.ray q.2).1 kv) :=
      ((W.ray p.2).walkOfLe hle).copy rfl (by rw [hy])
    refine ⟨P, fun z hz ↦ ?_⟩
    rw [Walk.support_copy] at hz
    obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray p.2).support_walkOfLe_subset hle z hz
    by_cases h1 : t ≤ W.hi p.1 p.2
    · exact Or.inl ⟨t, ⟨le_trans hku1 ht1, h1⟩, rfl⟩
    · by_cases h2 : t < W.lo q.1 p.2
      · rw [heq_open]
        exact Or.inr (Or.inl ⟨t, ⟨by omega, by rw [hx]; exact h2⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ⟨by rw [← hy]; omega, by rw [← hy]; exact le_trans ht2 hkv2⟩,
          by rw [hy]⟩)
  · -- Horizontal step left
    have heq_open : W.edgeOpen p q = W.horizOpen q.1 q.2 := by
      unfold BrickWall.edgeOpen
      split_ifs <;> first | rfl | omega
    obtain ⟨ku, ⟨hku1, hku2⟩, rfl⟩ := hu
    obtain ⟨kv, ⟨hkv1, hkv2⟩, rfl⟩ := hv
    have hlt : W.hi q.1 q.2 < W.lo p.1 q.2 := by
      rw [← hx]; exact W.hi_lt_lo hadj.1.2 (by omega)
    rw [hy] at hku1 hku2
    have hle : kv ≤ ku := by omega
    let P : G.Walk ((W.ray p.2).1 ku) ((W.ray q.2).1 kv) :=
      ((W.ray q.2).walkOfLe hle).reverse.copy (by rw [hy]) rfl
    refine ⟨P, fun z hz ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray q.2).support_walkOfLe_subset hle z hz
    by_cases h1 : t ≤ W.hi q.1 q.2
    · exact Or.inr (Or.inr ⟨t, ⟨le_trans hkv1 ht1, h1⟩, rfl⟩)
    · by_cases h2 : t < W.lo p.1 q.2
      · rw [heq_open]
        exact Or.inr (Or.inl ⟨t, ⟨by omega, by rw [hx]; exact h2⟩, rfl⟩)
      · exact Or.inl ⟨t, ⟨by rw [hy]; omega, by rw [hy]; exact le_trans ht2 hku2⟩,
          by rw [hy]⟩
  · -- Vertical step up
    have hlt : p.2 < p.1 := by have := hadj.1.2; omega
    have heq_open : W.edgeOpen p q = W.vertInt p.1 p.2 hlt := by
      unfold BrickWall.edgeOpen
      split_ifs <;> first | rfl | omega
    obtain ⟨p1, hp1⟩ := W.exists_walk_in_node hu
      ⟨W.uUp p.1 p.2, W.uUp_mem_window p.1 p.2, rfl⟩
    have hv' : v ∈ W.node p.1 (p.2 + 1) := by rwa [hx, hy]
    obtain ⟨p2, hp2⟩ := W.exists_walk_in_node
      ⟨W.uDown p.1 (p.2 + 1), W.uDown_mem_window p.1 (p.2 + 1), rfl⟩ hv'
    refine ⟨p1.append ((W.vert p.1 p.2 hlt).append p2), fun z hz ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz1 | hz2
    · exact Or.inl (hp1 z hz1)
    · rw [Walk.mem_support_append_iff] at hz2
      rcases hz2 with hmid | hz3
      · by_cases ha : z = (W.ray p.2).1 (W.uUp p.1 p.2)
        · exact Or.inl (ha ▸ ⟨W.uUp p.1 p.2, W.uUp_mem_window p.1 p.2, rfl⟩)
        · by_cases hb : z = (W.ray (p.2 + 1)).1 (W.uDown p.1 (p.2 + 1))
          · refine Or.inr (Or.inr ?_)
            rw [← hx, ← hy]
            exact hb ▸ ⟨W.uDown p.1 (p.2 + 1), W.uDown_mem_window p.1 (p.2 + 1), rfl⟩
          · rw [heq_open]; exact Or.inr (Or.inl ⟨hmid, ha, hb⟩)
      · refine Or.inr (Or.inr ?_); rw [← hx, ← hy]; exact hp2 z hz3
  · -- Vertical step down
    have hlt : q.2 < q.1 := by have := hadj.1.1; omega
    have heq_open : W.edgeOpen p q = W.vertInt q.1 q.2 hlt := by
      unfold BrickWall.edgeOpen
      split_ifs <;> first | rfl | omega
    have hu' : u ∈ W.node q.1 (q.2 + 1) := by rwa [← hx, hy]
    obtain ⟨p1, hp1⟩ := W.exists_walk_in_node hu'
      ⟨W.uDown q.1 (q.2 + 1), W.uDown_mem_window q.1 (q.2 + 1), rfl⟩
    obtain ⟨p2, hp2⟩ := W.exists_walk_in_node
      ⟨W.uUp q.1 q.2, W.uUp_mem_window q.1 q.2, rfl⟩ hv
    refine ⟨p1.append ((W.vert q.1 q.2 hlt).reverse.append p2), fun z hz ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz1 | hz2
    · refine Or.inl ?_; rw [hx, ← hy]; exact hp1 z hz1
    · rw [Walk.mem_support_append_iff] at hz2
      rcases hz2 with hmid | hz3
      · rw [Walk.support_reverse, List.mem_reverse] at hmid
        by_cases ha : z = (W.ray q.2).1 (W.uUp q.1 q.2)
        · exact Or.inr (Or.inr (ha ▸ ⟨W.uUp q.1 q.2, W.uUp_mem_window q.1 q.2, rfl⟩))
        · by_cases hb : z = (W.ray (q.2 + 1)).1 (W.uDown q.1 (q.2 + 1))
          · refine Or.inl ?_
            rw [hx, ← hy]
            exact hb ▸ ⟨W.uDown q.1 (q.2 + 1), W.uDown_mem_window q.1 (q.2 + 1), rfl⟩
          · rw [heq_open]; exact Or.inr (Or.inl ⟨hmid, ha, hb⟩)
      · exact Or.inr (Or.inr (hp2 z hz3))

/-- Support tube of a walk `w` in `octGridGraph` lifted to `G`. -/
def BrickWall.octWalkTube (W : BrickWall G) {p q : ℕ × ℕ} (w : octGridGraph.Walk p q) : Set V :=
  (⋃ a ∈ w.support, W.node a.1 a.2) ∪
    (⋃ e ∈ w.darts, W.edgeOpen e.fst e.snd)

/-- Lift any walk in `octGridGraph` to a walk in `G` staying inside `W.octWalkTube w`. -/
theorem BrickWall.exists_liftOctWalk (W : BrickWall G) {p q : ℕ × ℕ}
    (w : octGridGraph.Walk p q) {u v : V}
    (hu : u ∈ W.node p.1 p.2) (hv : v ∈ W.node q.1 q.2) :
    ∃ P : G.Walk u v, ∀ z ∈ P.support, z ∈ W.octWalkTube w := by
  induction w generalizing u with
  | @nil a =>
    obtain ⟨P, hP⟩ := W.exists_walk_in_node hu hv
    refine ⟨P, fun z hz ↦ Or.inl ?_⟩
    simp only [Set.mem_iUnion, Walk.support_nil, List.mem_singleton]
    exact ⟨a, rfl, hP z hz⟩
  | @cons a b c hadj rest ih =>
    let mid : V := (W.ray b.2).1 (W.lo b.1 b.2)
    have hmid : mid ∈ W.node b.1 b.2 := ⟨W.lo b.1 b.2, ⟨le_rfl, W.lo_le_hi b.1 b.2⟩, rfl⟩
    obtain ⟨P1, hP1⟩ := W.exists_walk_of_octAdj hadj hu hmid
    obtain ⟨P2, hP2⟩ := ih hmid hv
    refine ⟨P1.append P2, fun z hz ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with h1 | h2
    · rcases hP1 z h1 with ha | he | hb
      · left; simp only [Set.mem_iUnion, Walk.support_cons, List.mem_cons]
        exact ⟨a, Or.inl rfl, ha⟩
      · right; simp only [Set.mem_iUnion, Walk.darts_cons, List.mem_cons]
        exact ⟨⟨(a, b), hadj⟩, Or.inl rfl, he⟩
      · left; simp only [Set.mem_iUnion, Walk.support_cons, List.mem_cons]
        exact ⟨b, Or.inr rest.start_mem_support, hb⟩
    · rcases hP2 z h2 with hN | hE
      · left; simp only [Set.mem_iUnion, Walk.support_cons, List.mem_cons] at hN ⊢
        obtain ⟨x, hx, hzx⟩ := hN
        exact ⟨x, Or.inr hx, hzx⟩
      · right; simp only [Set.mem_iUnion, Walk.darts_cons, List.mem_cons] at hE ⊢
        obtain ⟨e, he, hze⟩ := hE
        exact ⟨e, Or.inr he, hze⟩

/-- Endpoints of every dart of a walk lie in the walk's support. -/
lemma walk_darts_mem_support {W : Type*} {H : SimpleGraph W} {a b : W}
    (w : H.Walk a b) (e : H.Dart) (he : e ∈ w.darts) :
    e.fst ∈ w.support ∧ e.snd ∈ w.support := by
  induction w with
  | nil => simp at he
  | cons _ rest ih =>
    rw [Walk.darts_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ rest.start_mem_support⟩
    · obtain ⟨h1, h2⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- Every vertex in the support of a walk in `octGridGraph` starting inside `y ≤ x` lies in
`y ≤ x`. -/
lemma octGridGraph_mem_support_le {a b : ℕ × ℕ} (w : octGridGraph.Walk a b) (ha : a.2 ≤ a.1) :
    ∀ x ∈ w.support, x.2 ≤ x.1 := by
  induction w with
  | nil =>
    intro x hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ ha
  | cons hadj rest ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hadj.1.1
    · exact ih hadj.1.2 x hx

/-- Vertex-disjoint walks in `octGridGraph` (with valid octant endpoints) have completely disjoint
lifted tubes in `G`. -/
theorem BrickWall.octWalkTube_disjoint (W : BrickWall G)
    {p₁ q₁ p₂ q₂ : ℕ × ℕ} (hp₁ : p₁.2 ≤ p₁.1) (hp₂ : p₂.2 ≤ p₂.1)
    {w₁ : octGridGraph.Walk p₁ q₁} {w₂ : octGridGraph.Walk p₂ q₂}
    (hdisj : List.Disjoint w₁.support w₂.support) :
    Disjoint (W.octWalkTube w₁) (W.octWalkTube w₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases hz1 with hN1 | hE1 <;> rcases hz2 with hN2 | hE2
  · simp only [Set.mem_iUnion] at hN1 hN2
    obtain ⟨a, ha, hza⟩ := hN1
    obtain ⟨b, hb, hzb⟩ := hN2
    exact Set.disjoint_left.mp
      (W.node_disjoint (octGridGraph_mem_support_le w₁ hp₁ a ha)
        (octGridGraph_mem_support_le w₂ hp₂ b hb)
        (fun heq ↦ hdisj ha
          ((show a = b from Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)) ▸ hb)))
      hza hzb
  · simp only [Set.mem_iUnion] at hN1 hE2
    obtain ⟨a, ha, hza⟩ := hN1
    obtain ⟨e, -, hze⟩ := hE2
    exact Set.disjoint_left.mp
      (W.edgeOpen_disjoint_node e.adj (octGridGraph_mem_support_le w₁ hp₁ a ha)) hze hza
  · simp only [Set.mem_iUnion] at hE1 hN2
    obtain ⟨e, -, hze⟩ := hE1
    obtain ⟨b, hb, hzb⟩ := hN2
    exact Set.disjoint_left.mp
      (W.edgeOpen_disjoint_node e.adj (octGridGraph_mem_support_le w₂ hp₂ b hb)) hze hzb
  · simp only [Set.mem_iUnion] at hE1 hE2
    obtain ⟨e₁, he₁, hze₁⟩ := hE1
    obtain ⟨e₂, he₂, hze₂⟩ := hE2
    obtain ⟨h1a, h1b⟩ := walk_darts_mem_support w₁ e₁ he₁
    obtain ⟨h2a, h2b⟩ := walk_darts_mem_support w₂ e₂ he₂
    exact Set.disjoint_left.mp
      (W.edgeOpen_disjoint_of_ne_pairs e₁.adj e₂.adj
        ⟨fun h ↦ hdisj h1a (h ▸ h2a), fun h ↦ hdisj h1a (h ▸ h2b),
         fun h ↦ hdisj h1b (h ▸ h2a), fun h ↦ hdisj h1b (h ▸ h2b)⟩) hze₁ hze₂

lemma BrickWall.octWalkTube_subset_octVerts (W : BrickWall G) {p q : ℕ × ℕ}
    (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q) :
    W.octWalkTube w ⊆ W.octVerts := by
  rintro z (hN | hE)
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨a, ha, hza⟩ := hN
    exact W.node_subset_octVerts (octGridGraph_mem_support_le w hp a ha) hza
  · simp only [Set.mem_iUnion] at hE
    obtain ⟨e, -, hze⟩ := hE
    rcases W.edgeOpen_mem_cases hze with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hl, _, _, h⟩ | ⟨hl, _, _, h⟩
    · exact W.horizOpen_subset_octVerts e.adj.1.1 h
    · exact W.horizOpen_subset_octVerts e.adj.1.2 h
    · exact W.vertInt_subset_octVerts hl h
    · exact W.vertInt_subset_octVerts hl h

lemma octGridGraph_adj_horiz (y x : ℕ) (hy : y ≤ x) :
    octGridGraph.Adj (x, y) (x + 1, y) :=
  ⟨⟨hy, by omega⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩

lemma octGridGraph_adj_vert (x y : ℕ) (hx : y + 1 ≤ x) :
    octGridGraph.Adj (x, y) (x, y + 1) :=
  ⟨⟨by omega, hx⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩

/-- Horizontal walk in `octGridGraph` along row `y` from `(x₁, y)` to `(x₁ + d, y)` (`y ≤ x₁`). -/
def octHorizWalk (y x₁ : ℕ) : ∀ (d : ℕ), y ≤ x₁ → octGridGraph.Walk (x₁, y) (x₁ + d, y)
  | 0, _ => Walk.nil
  | d + 1, hy =>
    (octHorizWalk y x₁ d hy).concat (octGridGraph_adj_horiz y (x₁ + d) (by omega))

lemma mem_support_octHorizWalk (y x₁ d : ℕ) (hy : y ≤ x₁) (p : ℕ × ℕ) :
    p ∈ (octHorizWalk y x₁ d hy).support ↔ p.2 = y ∧ x₁ ≤ p.1 ∧ p.1 ≤ x₁ + d := by
  induction d with
  | zero =>
    change p ∈ [(x₁, y)] ↔ p.2 = y ∧ x₁ ≤ p.1 ∧ p.1 ≤ x₁ + 0
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact Prod.ext (by omega) h1
  | succ d ih =>
    simp only [octHorizWalk, Walk.support_concat, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨h1, h2, h3⟩ | rfl)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨rfl, by omega, le_rfl⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases heq : p.1 = x₁ + (d + 1)
      · exact Or.inr (Prod.ext heq h1)
      · exact Or.inl ⟨h1, h2, by omega⟩

/-- Vertical walk in `octGridGraph` along column `x` from `(x, y₁)` to `(x, y₁ + d)`
(`y₁ + d ≤ x`). -/
def octVertWalk (x y₁ : ℕ) : ∀ (d : ℕ), y₁ + d ≤ x → octGridGraph.Walk (x, y₁) (x, y₁ + d)
  | 0, _ => Walk.nil
  | d + 1, hx =>
    (octVertWalk x y₁ d (by omega)).concat (octGridGraph_adj_vert x (y₁ + d) (by omega))

lemma mem_support_octVertWalk (x y₁ d : ℕ) (hx : y₁ + d ≤ x) (p : ℕ × ℕ) :
    p ∈ (octVertWalk x y₁ d hx).support ↔ p.1 = x ∧ y₁ ≤ p.2 ∧ p.2 ≤ y₁ + d := by
  induction d with
  | zero =>
    change p ∈ [(x, y₁)] ↔ p.1 = x ∧ y₁ ≤ p.2 ∧ p.2 ≤ y₁ + 0
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact Prod.ext h1 (by omega)
  | succ d ih =>
    simp only [octVertWalk, Walk.support_concat, List.mem_append, List.mem_singleton,
      ih (by omega)]
    constructor
    · rintro (⟨h1, h2, h3⟩ | rfl)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨rfl, by omega, le_rfl⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases heq : p.2 = y₁ + (d + 1)
      · exact Or.inr (Prod.ext h1 heq)
      · exact Or.inl ⟨h1, h2, by omega⟩

/-- Horizontal walk in `octGridGraph` from `(x₁, y)` to `(x₂, y)` for arbitrary `y ≤ x₁, x₂`. -/
def octHoriz (y x₁ x₂ : ℕ) (h₁ : y ≤ x₁) (h₂ : y ≤ x₂) :
    octGridGraph.Walk (x₁, y) (x₂, y) :=
  if h : x₁ ≤ x₂ then
    (octHorizWalk y x₁ (x₂ - x₁) h₁).copy rfl (by rw [Nat.add_sub_of_le h])
  else
    ((octHorizWalk y x₂ (x₁ - x₂) h₂).copy rfl
      (by rw [Nat.add_sub_of_le (le_of_not_ge h)])).reverse

lemma mem_support_octHoriz {y x₁ x₂ : ℕ} (h₁ : y ≤ x₁) (h₂ : y ≤ x₂) (p : ℕ × ℕ) :
    p ∈ (octHoriz y x₁ x₂ h₁ h₂).support ↔ p.2 = y ∧ min x₁ x₂ ≤ p.1 ∧ p.1 ≤ max x₁ x₂ := by
  unfold octHoriz
  split_ifs with h
  · rw [Walk.support_copy, mem_support_octHorizWalk]; omega
  · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy, mem_support_octHorizWalk]; omega

/-- Vertical walk in `octGridGraph` from `(x, y₁)` to `(x, y₂)` for arbitrary `y₁, y₂ ≤ x`. -/
def octVert (x y₁ y₂ : ℕ) (h₁ : y₁ ≤ x) (h₂ : y₂ ≤ x) :
    octGridGraph.Walk (x, y₁) (x, y₂) :=
  if h : y₁ ≤ y₂ then
    (octVertWalk x y₁ (y₂ - y₁) (by omega)).copy rfl (by rw [Nat.add_sub_of_le h])
  else
    ((octVertWalk x y₂ (y₁ - y₂) (by omega)).copy rfl
      (by rw [Nat.add_sub_of_le (le_of_not_ge h)])).reverse

lemma mem_support_octVert {x y₁ y₂ : ℕ} (h₁ : y₁ ≤ x) (h₂ : y₂ ≤ x) (p : ℕ × ℕ) :
    p ∈ (octVert x y₁ y₂ h₁ h₂).support ↔ p.1 = x ∧ min y₁ y₂ ≤ p.2 ∧ p.2 ≤ max y₁ y₂ := by
  unfold octVert
  split_ifs with h
  · rw [Walk.support_copy, mem_support_octVertWalk]; omega
  · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy, mem_support_octVertWalk]; omega

end OctantGrid

end SimpleGraph
