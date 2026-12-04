module

public import PaperLib.Geometry.Packing.SquarePacking.Strategies

/-!
# Windowpane Cornering, Forced Core Relations, Column Bound, and Corner Frames

Combinatorial-geometric obstruction theory for axis-parallel square packings in `[0, L]^2` below a
clearing threshold `L < thresh`: single-square wall translations in the absence of directional
blockers, clearing chain exclusions, the four-square windowpane structure and fixed-other-squares
cornering translation, forced core relations from four large squares, the general column lower
bound for `n ≥ 6`, and the corner-frame decomposition into perpendicular arms.

## Main declarations

- Single-square wall translations and clearing exclusions: `slide_y_to_zero`, `slide_y_to_top`,
  `slide_x_to_zero`, `slide_x_to_top`, `not_triple_xDisjoint`, `not_triple_yDisjoint`,
  `not_triple_xOverlap`, `not_triple_yOverlap`, `not_quad_xDisjoint`, `not_quad_yDisjoint`
- Windowpane structure and cornering: `windowpane_of_four_clearing`,
  `exists_corner_translation_of_windowpane`, `exists_cornered_packing_of_windowpane`
- Forced core relations from four large squares: `forced_relations_of_cornered`
- Column lower bound for `n ≥ 6`: `column_bound_optSquareSide`, `column_bound_optSideN`,
  `column_bound_optSideStar`
- Corner frames: `rightArm`, `rightArm_def`, `mem_rightArm_iff`, `upperArm`, `upperArm_def`,
  `mem_upperArm_iff`, `frame_of_already_cornered`, `exists_reflected_frame_of_corner`,
  `exists_corner_translation_of_prefix_clearing`, `exists_cornered_frame_of_clearing`

## References

- Peter Brass, William Moser, and János Pach, *Research Problems in Discrete Geometry*,
  Springer New York, 2005, doi:10.1007/0-387-29929-7.
- Peter M. Gruber, *Convex and Discrete Geometry*, Springer Berlin Heidelberg, 2007,
  doi:10.1007/978-3-540-71133-9.
- J. W. Moon and L. Moser, *Some packing and covering theorems*,
  Colloquium Mathematicum 17(1) (1967), 103–110, doi:10.4064/cm-17-1-103-110.
- Stefan Hougardy, *On packing squares into a rectangle*,
  Computational Geometry 44(8) (2011), 456–463, doi:10.1016/j.comgeo.2011.05.001.
- Marc M. Paulhus, *An Algorithm for Packing Squares*,
  Journal of Combinatorial Theory, Series A 82(2) (1998), 147–157, doi:10.1006/jcta.1997.2836.
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### Wall translations and clearing exclusion lemmas -/

section WallTranslationAndClearing

variable {ι : Type*}

private lemma xDisj_left {s x : ι → ℝ} {i j : ι} (h : x i + s i ≤ x j) : IsXDisjoint s x i j :=
  isXDisjoint_iff.mpr (Or.inl h)

private lemma xDisj_right {s x : ι → ℝ} {i j : ι} (h : x j + s j ≤ x i) : IsXDisjoint s x i j :=
  isXDisjoint_iff.mpr (Or.inr h)

private lemma yDisj_below {s y : ι → ℝ} {i j : ι} (h : y i + s i ≤ y j) : IsYDisjoint s y i j :=
  isYDisjoint_iff.mpr (Or.inl h)

private lemma yDisj_above {s y : ι → ℝ} {i j : ι} (h : y j + s j ≤ y i) : IsYDisjoint s y i j :=
  isYDisjoint_iff.mpr (Or.inr h)

/-- Translating a single square `k` vertically down to `y' k = 0` while keeping all other squares
fixed preserves an axis-parallel square packing whenever `k` has no downward blocker. -/
theorem slide_y_to_zero [DecidableEq ι] {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (k : ι)
    (hclear : ∀ j, j ≠ k → 0 < s j → y j + s j ≤ y k → IsXDisjoint s x j k) :
    IsAxisParallelSquarePacking s L x (Function.update y k 0) := by
  rw [isAxisParallelSquarePacking_iff] at hpack ⊢
  refine ⟨hpack.1, fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik; obtain ⟨hx0, hxL, hy0, hyL⟩ := hpack.2.1 i hi
      simp only [Function.update_self]; exact ⟨hx0, hxL, le_rfl, by linarith [hy0, hyL]⟩
    · simpa [Function.update_of_ne hik] using hpack.2.1 i hi
  · by_cases hik : i = k
    · subst hik; simp only [Function.update_self, Function.update_of_ne hij.symm]
      obtain ⟨_, _, hyk0, _⟩ := hpack.2.1 i hi
      rcases hpack.2.2 i j hij hi hj with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact (isXDisjoint_iff.mp (hclear j hij.symm hj h)).symm.imp id Or.inl
    · by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, Function.update_of_ne hik]
        obtain ⟨_, _, hyk0, _⟩ := hpack.2.1 j hj
        rcases hpack.2.2 i j hij hi hj with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact (isXDisjoint_iff.mp (hclear i hik hi h)).imp id Or.inl
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · simpa only [Function.update_of_ne hik, Function.update_of_ne hjk] using
          hpack.2.2 i j hij hi hj

/-- Translating a single square `k` vertically up to `y' k = L - s k` while keeping all other
squares fixed preserves an axis-parallel square packing whenever `k` has no upward blocker. -/
theorem slide_y_to_top [DecidableEq ι] {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (k : ι)
    (hclear : ∀ j, j ≠ k → 0 < s j → y k + s k ≤ y j → IsXDisjoint s x j k) :
    IsAxisParallelSquarePacking s L x (Function.update y k (L - s k)) := by
  have hslide := slide_y_to_zero hpack.reflect_y k fun j hjk hj hyj ↦
    hclear j hjk hj (by linarith)
  have heq : (fun i ↦ L - Function.update (fun m ↦ L - y m - s m) k 0 i - s i) =
      Function.update y k (L - s k) := by
    ext i; by_cases hik : i = k <;> simp [hik]; ring
  simpa only [heq] using hslide.reflect_y

/-- Translating a single square `k` horizontally left to `x' k = 0` while keeping all other squares
fixed preserves an axis-parallel square packing whenever `k` has no left blocker. -/
theorem slide_x_to_zero [DecidableEq ι] {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (k : ι)
    (hclear : ∀ j, j ≠ k → 0 < s j → x j + s j ≤ x k → IsYDisjoint s y j k) :
    IsAxisParallelSquarePacking s L (Function.update x k 0) y :=
  (slide_y_to_zero hpack.swap_axes k hclear).swap_axes

/-- Translating a single square `k` horizontally right to `x' k = L - s k` while keeping all other
squares fixed preserves an axis-parallel square packing whenever `k` has no right blocker. -/
theorem slide_x_to_top [DecidableEq ι] {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (k : ι)
    (hclear : ∀ j, j ≠ k → 0 < s j → x k + s k ≤ x j → IsYDisjoint s y j k) :
    IsAxisParallelSquarePacking s L (Function.update x k (L - s k)) y :=
  (slide_y_to_top hpack.swap_axes k hclear).swap_axes

/-- Three distinct positive squares clearing `thresh > L` cannot be pairwise x-disjoint in an
axis-parallel packing in `[0, L]^2`. -/
theorem not_triple_xDisjoint {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 < s a) (hb : 0 < s b) (hc : 0 < s c) (hclear : thresh ≤ s a + s b + s c)
    (h1 : IsXDisjoint s x a b) (h2 : IsXDisjoint s x a c) (h3 : IsXDisjoint s x b c) :
    False := by
  classical
  have hsum := sum_le_of_xDisjoint hpack (I := {a, b, c})
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> linarith)
    (fun i hi j hj hij _ _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      all_goals first
        | exact (hij rfl).elim
        | exact h1 | exact h1.symm
        | exact h2 | exact h2.symm
        | exact h3 | exact h3.symm)
  have hcard : ∑ i ∈ ({a, b, c} : Finset ι), s i = s a + s b + s c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
  linarith

/-- Three distinct positive squares clearing `thresh > L` cannot be pairwise y-disjoint in an
axis-parallel packing in `[0, L]^2`. -/
theorem not_triple_yDisjoint {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 < s a) (hb : 0 < s b) (hc : 0 < s c) (hclear : thresh ≤ s a + s b + s c)
    (h1 : IsYDisjoint s y a b) (h2 : IsYDisjoint s y a c) (h3 : IsYDisjoint s y b c) :
    False :=
  not_triple_xDisjoint hpack.swap_axes hL hab hac hbc ha hb hc hclear h1 h2 h3

/-- Three distinct positive squares clearing `thresh > L` cannot pairwise x-overlap in an
axis-parallel packing in `[0, L]^2`. -/
theorem not_triple_xOverlap {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 < s a) (hb : 0 < s b) (hc : 0 < s c) (hclear : thresh ≤ s a + s b + s c)
    (h1 : IsXOverlap s x a b) (h2 : IsXOverlap s x a c) (h3 : IsXOverlap s x b c) :
    False :=
  not_triple_yDisjoint hpack hL hab hac hbc ha hb hc hclear
    (isYDisjoint_of_isXOverlap hpack hab ha hb h1)
    (isYDisjoint_of_isXOverlap hpack hac ha hc h2)
    (isYDisjoint_of_isXOverlap hpack hbc hb hc h3)

/-- Three distinct positive squares clearing `thresh > L` cannot pairwise y-overlap in an
axis-parallel packing in `[0, L]^2`. -/
theorem not_triple_yOverlap {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 < s a) (hb : 0 < s b) (hc : 0 < s c) (hclear : thresh ≤ s a + s b + s c)
    (h1 : IsYOverlap s y a b) (h2 : IsYOverlap s y a c) (h3 : IsYOverlap s y b c) :
    False :=
  not_triple_xOverlap hpack.swap_axes hL hab hac hbc ha hb hc hclear h1 h2 h3

/-- Four pairwise distinct positive squares clearing `thresh > L` cannot be pairwise x-disjoint in
an axis-parallel packing in `[0, L]^2`. -/
theorem not_quad_xDisjoint {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : 0 < s a) (hb : 0 < s b) (hc : 0 < s c) (hd : 0 < s d)
    (hclear : thresh ≤ s a + s b + s c + s d)
    (hab_x : IsXDisjoint s x a b) (hac_x : IsXDisjoint s x a c) (had_x : IsXDisjoint s x a d)
    (hbc_x : IsXDisjoint s x b c) (hbd_x : IsXDisjoint s x b d) (hcd_x : IsXDisjoint s x c d) :
    False := by
  classical
  have hsum := sum_le_of_xDisjoint hpack (I := {a, b, c, d})
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> linarith)
    (fun i hi j hj hij _ _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
      all_goals first
        | exact (hij rfl).elim
        | exact hab_x | exact hab_x.symm
        | exact hac_x | exact hac_x.symm
        | exact had_x | exact had_x.symm
        | exact hbc_x | exact hbc_x.symm
        | exact hbd_x | exact hbd_x.symm
        | exact hcd_x | exact hcd_x.symm)
  have hcard : ∑ i ∈ ({a, b, c, d} : Finset ι), s i = s a + s b + s c + s d := by
    rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; ring
  linarith

/-- Four pairwise distinct positive squares clearing `thresh > L` cannot be pairwise y-disjoint in
an axis-parallel packing in `[0, L]^2`. -/
theorem not_quad_yDisjoint {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : 0 < s a) (hb : 0 < s b) (hc : 0 < s c) (hd : 0 < s d)
    (hclear : thresh ≤ s a + s b + s c + s d)
    (hab_y : IsYDisjoint s y a b) (hac_y : IsYDisjoint s y a c) (had_y : IsYDisjoint s y a d)
    (hbc_y : IsYDisjoint s y b c) (hbd_y : IsYDisjoint s y b d) (hcd_y : IsYDisjoint s y c d) :
    False :=
  not_quad_xDisjoint hpack.swap_axes hL hab hac had hbc hbd hcd ha hb hc hd hclear
    hab_y hac_y had_y hbc_y hbd_y hcd_y

private lemma xOverlap_or_of_xDisjoint {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b e : ι} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (ha : 0 < s a) (hb : 0 < s b) (he : 0 < s e) (hclear : thresh ≤ s a + s b + s e)
    (hab_x : IsXDisjoint s x a b) : IsXOverlap s x e a ∨ IsXOverlap s x e b := by
  by_contra hn; push Not at hn
  exact not_triple_xDisjoint hpack hL hab hea.symm heb.symm ha hb he hclear hab_x
    (isXDisjoint_of_not_isXOverlap hn.1).symm (isXDisjoint_of_not_isXOverlap hn.2).symm

private lemma yOverlap_or_of_yDisjoint {s x y : ι → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    {a b e : ι} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (ha : 0 < s a) (hb : 0 < s b) (he : 0 < s e) (hclear : thresh ≤ s a + s b + s e)
    (hab_y : IsYDisjoint s y a b) : IsYOverlap s y e a ∨ IsYOverlap s y e b :=
  xOverlap_or_of_xDisjoint hpack.swap_axes hL hab hea heb ha hb he hclear hab_y

end WallTranslationAndClearing

/-! ### Windowpane structure and cornering criterion -/

section Windowpane

private lemma four_partner_props (a b c : Fin 4) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let col : Fin 4 → Fin 4 := fun i ↦
      if i = 0 then a else if i = a then 0 else if i = b then c else b
    (∀ i, col (col i) = i ∧ col i ≠ i) ∧
    (∀ i j, j ≠ i → j ≠ col i →
      ((i = 0 ∨ i = a) ∧ (j = b ∨ j = c)) ∨ ((i = b ∨ i = c) ∧ (j = 0 ∨ j = a))) := by
  intro col
  have hother : ∀ i : Fin 4, i = 0 ∨ i = a ∨ i = b ∨ i = c := fun i ↦ by omega
  have hcol0 : col 0 = a := by simp [col]
  have hcola : col a = 0 := by simp [col, ha0]
  have hcolb : col b = c := by simp [col, hb0, hab.symm]
  have hcolc : col c = b := by simp [col, hc0, hac.symm, hbc.symm]
  refine ⟨fun i ↦ ?_, fun i j hji hjci ↦ ?_⟩
  · rcases hother i with rfl | rfl | rfl | rfl
    · exact ⟨by rw [hcol0, hcola], by rw [hcol0]; exact ha0⟩
    · exact ⟨by rw [hcola, hcol0], by rw [hcola]; exact ha0.symm⟩
    · exact ⟨by rw [hcolb, hcolc], by rw [hcolb]; exact hbc.symm⟩
    · exact ⟨by rw [hcolc, hcolb], by rw [hcolc]; exact hbc⟩
  · rcases hother i with rfl | rfl | rfl | rfl <;> rcases hother j with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hji
      | exact absurd hcol0.symm hjci
      | exact absurd hcola.symm hjci
      | exact absurd hcolb.symm hjci
      | exact absurd hcolc.symm hjci
      | tauto

private lemma window_col_of_four {n : ℕ} (hn : 4 ≤ n) {s x y : Fin n → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin 4, 0 < s ⟨i.1, by omega⟩)
    (hclear : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      thresh ≤ s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩ + s ⟨c.1, by omega⟩) :
    ∃ col : Fin 4 → Fin 4,
      (∀ i, col (col i) = i ∧ col i ≠ i) ∧
      (∀ i, IsXOverlap s x ⟨i.1, by omega⟩ ⟨(col i).1, by omega⟩) ∧
      (∀ i j, j ≠ i → j ≠ col i →
        IsXDisjoint s x ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ∨
          IsXDisjoint s x ⟨i.1, by omega⟩ ⟨(col j).1, by omega⟩) := by
  let f : Fin 4 → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using h)
  have hno_ov : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      IsXOverlap s x (f a) (f b) → IsXOverlap s x (f a) (f c) → IsXOverlap s x (f b) (f c) →
      False := fun a b c hab hac hbc h1 h2 h3 ↦
    not_triple_xOverlap hpack hL (hf.ne hab) (hf.ne hac) (hf.ne hbc)
      (hs_pos a) (hs_pos b) (hs_pos c) (hclear a b c hab hac hbc) h1 h2 h3
  have hno_dj : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      IsXDisjoint s x (f a) (f b) → IsXDisjoint s x (f a) (f c) →
      IsXDisjoint s x (f b) (f c) → False :=
    fun a b c hab hac hbc h1 h2 h3 ↦ not_triple_xDisjoint hpack hL (hf.ne hab) (hf.ne hac)
      (hf.ne hbc) (hs_pos a) (hs_pos b) (hs_pos c) (hclear a b c hab hac hbc) h1 h2 h3
  have hmatch : ∃ a b c : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧
      b ≠ c ∧ IsXOverlap s x (f 0) (f a) ∧ IsXOverlap s x (f b) (f c) := by
    by_contra hnone
    have hnot_ov : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
        IsXOverlap s x (f 0) (f a) → IsXDisjoint s x (f b) (f c) :=
      fun a b c ha0 hb0 hc0 hab hac hbc h0a ↦ isXDisjoint_of_not_isXOverlap fun hbc_ov ↦
        hnone ⟨a, b, c, ha0, hb0, hc0, hab, hac, hbc, h0a, hbc_ov⟩
    have hex0 : ∃ a : Fin 4, a ≠ 0 ∧ IsXOverlap s x (f 0) (f a) := by
      by_contra h0n; push Not at h0n
      have h01 := isXDisjoint_of_not_isXOverlap (h0n 1 (by decide))
      have h02 := isXDisjoint_of_not_isXOverlap (h0n 2 (by decide))
      have h03 := isXDisjoint_of_not_isXOverlap (h0n 3 (by decide))
      exact hno_ov 1 2 3 (by decide) (by decide) (by decide)
        (isXOverlap_iff_not_isXDisjoint.mpr (hno_dj 0 1 2 (by decide) (by decide) (by decide)
          h01 h02))
        (isXOverlap_iff_not_isXDisjoint.mpr (hno_dj 0 1 3 (by decide) (by decide) (by decide)
          h01 h03))
        (isXOverlap_iff_not_isXDisjoint.mpr (hno_dj 0 2 3 (by decide) (by decide) (by decide)
          h02 h03))
    obtain ⟨a, ha0, h0a⟩ := hex0
    have hrem : ∃ b c : Fin 4, b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      fin_cases a
      · exact absurd rfl ha0
      · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨b, c, hb0, hc0, hab, hac, hbc⟩ := hrem
    have hbc_d := hnot_ov a b c ha0 hb0 hc0 hab hac hbc h0a
    by_cases h0b : IsXOverlap s x (f 0) (f b)
    · exact hno_dj a b c hab hac hbc
        (isXDisjoint_of_not_isXOverlap (hno_ov 0 a b ha0.symm hb0.symm hab h0a h0b))
        (hnot_ov b a c hb0 ha0 hc0 hab.symm hbc hac h0b) hbc_d
    · by_cases h0c : IsXOverlap s x (f 0) (f c)
      · exact hno_dj a b c hab hac hbc
          (hnot_ov c a b hc0 ha0 hb0 hac.symm hbc.symm hab h0c)
          (isXDisjoint_of_not_isXOverlap (hno_ov 0 a c ha0.symm hc0.symm hac h0a h0c)) hbc_d
      · exact hno_dj 0 b c hb0.symm hc0.symm hbc
          (isXDisjoint_of_not_isXOverlap h0b) (isXDisjoint_of_not_isXOverlap h0c) hbc_d
  obtain ⟨a, b, c, ha0, hb0, hc0, hab, hac, hbc, h0a, hbc_ov⟩ := hmatch
  let col : Fin 4 → Fin 4 := fun i ↦
    if i = 0 then a else if i = a then 0 else if i = b then c else b
  obtain ⟨hinv, hsep_cases⟩ := four_partner_props a b c ha0 hb0 hc0 hab hac hbc
  have hcol0 : col 0 = a := by simp [col]
  have hcola : col a = 0 := by simp [col, ha0]
  have hcolb : col b = c := by simp [col, hb0, hab.symm]
  have hcolc : col c = b := by simp [col, hc0, hac.symm, hbc.symm]
  have hov : ∀ i, IsXOverlap s x (f i) (f (col i)) := fun i ↦ by
    have hother : i = 0 ∨ i = a ∨ i = b ∨ i = c := by omega
    rcases hother with rfl | rfl | rfl | rfl
    · rw [hcol0]; exact h0a
    · rw [hcola]; exact h0a.symm
    · rw [hcolb]; exact hbc_ov
    · rw [hcolc]; exact hbc_ov.symm
  have hsep : ∀ i j, j ≠ i → j ≠ col i →
      IsXDisjoint s x (f i) (f j) ∨ IsXDisjoint s x (f i) (f (col j)) := by
    intro i j hji hjci
    have hpair : ∀ u v w : Fin 4, u ≠ v → u ≠ w → v ≠ w → IsXOverlap s x (f v) (f w) →
        IsXDisjoint s x (f u) (f v) ∨ IsXDisjoint s x (f u) (f w) := by
      intro u v w huv huw hvw hvw_ov
      by_contra hnot; push Not at hnot
      exact hno_ov u v w huv huw hvw (isXOverlap_iff_not_isXDisjoint.mpr hnot.1)
        (isXOverlap_iff_not_isXDisjoint.mpr hnot.2) hvw_ov
    rcases hsep_cases i j hji hjci with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hib : i ≠ b := by rcases hi with rfl | rfl <;> [exact hb0.symm; exact hab]
      have hic : i ≠ c := by rcases hi with rfl | rfl <;> [exact hc0.symm; exact hac]
      rcases hj with hjb | hjc <;> [rw [hjb, hcolb]; rw [hjc, hcolc]]
      · exact hpair i b c hib hic hbc hbc_ov
      · exact (hpair i b c hib hic hbc hbc_ov).symm
    · have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> [exact hb0; exact hc0]
      have hia : i ≠ a := by rcases hi with rfl | rfl <;> [exact hab.symm; exact hac.symm]
      rcases hj with hj0 | hja <;> [rw [hj0, hcol0]; rw [hja, hcola]]
      · exact hpair i 0 a hi0 hia ha0.symm h0a
      · exact (hpair i 0 a hi0 hia ha0.symm h0a).symm
  exact ⟨col, hinv, hov, hsep⟩

/-- Windowpane structure: when `4 ≤ n`, `L < thresh`, the first four
squares are positive, and every 3-element subset of `{0, 1, 2, 3}` clears `thresh`, the indices
`{0, 1, 2, 3}` partition into two x-overlapping columns and two y-overlapping rows given by
fixed-point-free involutions `col, row : Fin 4 → Fin 4` with `col i ≠ row i`, and no square
x-overlaps both members of the other column or y-overlaps both members of the other row. -/
theorem windowpane_of_four_clearing {n : ℕ} (hn : 4 ≤ n) {s x y : Fin n → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin 4, 0 < s ⟨i.1, by omega⟩)
    (hclear : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      thresh ≤ s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩ + s ⟨c.1, by omega⟩) :
    ∃ col row : Fin 4 → Fin 4,
      (∀ i, col (col i) = i ∧ col i ≠ i) ∧
      (∀ i, row (row i) = i ∧ row i ≠ i) ∧
      (∀ i, col i ≠ row i) ∧
      (∀ i, IsXOverlap s x ⟨i.1, by omega⟩ ⟨(col i).1, by omega⟩) ∧
      (∀ i, IsYOverlap s y ⟨i.1, by omega⟩ ⟨(row i).1, by omega⟩) ∧
      (∀ i j, j ≠ i → j ≠ col i →
        IsXDisjoint s x ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ∨
          IsXDisjoint s x ⟨i.1, by omega⟩ ⟨(col j).1, by omega⟩) ∧
      (∀ i j, j ≠ i → j ≠ row i →
        IsYDisjoint s y ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ∨
          IsYDisjoint s y ⟨i.1, by omega⟩ ⟨(row j).1, by omega⟩) := by
  obtain ⟨col, hcol_inv, hcol_ov, hcol_sep⟩ := window_col_of_four hn hpack hL hs_pos hclear
  obtain ⟨row, hrow_inv, hrow_ov, hrow_sep⟩ :=
    window_col_of_four hn hpack.swap_axes hL hs_pos hclear
  refine ⟨col, row, hcol_inv, hrow_inv, fun i hcr ↦ ?_, hcol_ov, hrow_ov, hcol_sep, hrow_sep⟩
  have hyd := isYDisjoint_of_isXOverlap hpack
    (fun h ↦ (hcol_inv i).2 (Fin.ext (congrArg Fin.val h).symm))
    (hs_pos i) (hs_pos (col i)) (hcol_ov i)
  have hidx : (⟨(col i).1, by omega⟩ : Fin n) = ⟨(row i).1, by omega⟩ :=
    Fin.ext (by simpa using congrArg Fin.val hcr)
  exact isYOverlap_iff_not_isYDisjoint.mp (hidx ▸ hrow_ov i) hyd

private lemma exists_wall_x_translation_of_windowpane {n : ℕ} (hn : 4 ≤ n) {s x y : Fin n → ℝ}
    {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin n, 0 < s i)
    (hclear4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      thresh ≤ s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩ + s ⟨c.1, by omega⟩)
    (hclear0 : ∀ b : Fin 4, b ≠ 0 → ∀ j : Fin n, j.1 ≠ 0 → j.1 ≠ b.1 →
      thresh ≤ s ⟨0, by omega⟩ + s ⟨b.1, by omega⟩ + s j) :
    ∃ cx : ℝ, (cx = 0 ∨ cx = L - s ⟨0, by omega⟩) ∧
      IsAxisParallelSquarePacking s L (Function.update x ⟨0, by omega⟩ cx) y := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨col, _, hcol_inv, _, _, _, _, hcol_sep, _⟩ :=
    windowpane_of_four_clearing hn hpack hL (fun i ↦ hs_pos ⟨i.1, by omega⟩) hclear4
  have hb_disj : ∃ b : Fin 4, b ≠ 0 ∧ IsXDisjoint s x i0 ⟨b.1, by omega⟩ := by
    let j : Fin 4 := if col 0 = 1 then 2 else 1
    have hj0 : j ≠ 0 := by simp only [j]; split_ifs <;> decide
    have hjc : j ≠ col 0 := by simp only [j]; split_ifs with h <;> [rw [h]; exact Ne.symm h]; decide
    rcases hcol_sep 0 j hj0 hjc with h | h
    · exact ⟨j, hj0, h⟩
    · refine ⟨col j, fun h0 ↦ hjc ?_, h⟩
      have hcol0 := congrArg col h0; rwa [(hcol_inv j).1] at hcol0
  obtain ⟨b, hb0, h0b_disj⟩ := hb_disj
  let ib : Fin n := ⟨b.1, by omega⟩
  have hib0 : ib ≠ i0 := fun h ↦ hb0 (Fin.ext (by simpa [ib, i0] using congrArg Fin.val h))
  have hno_both : ¬ ((∃ j : Fin n, j ≠ i0 ∧ x j + s j ≤ x i0 ∧ IsYOverlap s y j i0) ∧
      (∃ k : Fin n, k ≠ i0 ∧ x i0 + s i0 ≤ x k ∧ IsYOverlap s y i0 k)) := by
    rintro ⟨⟨j, hji0, hjx, _⟩, ⟨k, hki0, hkx, _⟩⟩
    have hjk : j ≠ k := fun h ↦ by subst h; linarith [hs_pos i0, hs_pos j]
    have h_clear_jk : thresh ≤ s i0 + s j + s k := by
      by_cases hjb : j = ib
      · subst hjb; exact hclear0 b hb0 k (fun h ↦ hki0 (Fin.ext h)) (fun h ↦ hjk (Fin.ext h.symm))
      · by_cases hkb : k = ib
        · subst hkb; linarith [hclear0 b hb0 j (fun h ↦ hji0 (Fin.ext h)) (fun h ↦ hjk (Fin.ext h))]
        · rcases isXDisjoint_iff.mp h0b_disj with h0b | hb0_x
          · have hcj := hclear0 b hb0 j (fun h ↦ hji0 (Fin.ext h)) (fun h ↦ hjb (Fin.ext h))
            exact False.elim (not_triple_xDisjoint hpack hL hji0.symm hib0.symm hjb
              (hs_pos i0) (hs_pos j) (hs_pos ib) (by linarith)
              (xDisj_right hjx) (xDisj_left h0b) (xDisj_left (by linarith [hs_pos i0])))
          · have hck := hclear0 b hb0 k (fun h ↦ hki0 (Fin.ext h)) (fun h ↦ hkb (Fin.ext h))
            exact False.elim (not_triple_xDisjoint hpack hL hki0.symm hib0.symm hkb
              (hs_pos i0) (hs_pos k) (hs_pos ib) (by linarith)
              (xDisj_left hkx) (xDisj_right hb0_x) (xDisj_right (by linarith [hs_pos i0])))
    exact not_triple_xDisjoint hpack hL hji0.symm hki0.symm hjk
      (hs_pos i0) (hs_pos j) (hs_pos k) h_clear_jk
      (xDisj_right hjx) (xDisj_left hkx) (xDisj_left (by linarith [hs_pos i0]))
  by_cases hleft : ∃ j : Fin n, j ≠ i0 ∧ x j + s j ≤ x i0 ∧ IsYOverlap s y j i0
  · exact ⟨L - s i0, Or.inr rfl, slide_x_to_top hpack i0 fun k hki0 _ hkx ↦
      isYDisjoint_of_not_isYOverlap fun hy ↦ hno_both ⟨hleft, ⟨k, hki0, hkx, hy.symm⟩⟩⟩
  · exact ⟨0, Or.inl rfl, slide_x_to_zero hpack i0 fun j hji0 _ hjx ↦
      isYDisjoint_of_not_isYOverlap fun hy ↦ hleft ⟨j, hji0, hjx, hy⟩⟩

/-- Windowpane corner translation: under the windowpane hypotheses and
clearing of every triple `{0, b, j}` (`b ∈ {1, 2, 3}`, `j ∉ {0, b}`), square `Q_0` can be
translated to a corner `(cx, cy) ∈ {0, L - s 0}^2` while all other squares `Q_1, ..., Q_{n-1}`
remain fixed. -/
theorem exists_corner_translation_of_windowpane {n : ℕ} (hn : 4 ≤ n) {s x y : Fin n → ℝ}
    {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin n, 0 < s i)
    (hclear4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      thresh ≤ s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩ + s ⟨c.1, by omega⟩)
    (hclear0 : ∀ b : Fin 4, b ≠ 0 → ∀ j : Fin n, j.1 ≠ 0 → j.1 ≠ b.1 →
      thresh ≤ s ⟨0, by omega⟩ + s ⟨b.1, by omega⟩ + s j) :
    ∃ cx cy : ℝ,
      (cx = 0 ∨ cx = L - s ⟨0, by omega⟩) ∧
      (cy = 0 ∨ cy = L - s ⟨0, by omega⟩) ∧
      IsAxisParallelSquarePacking s L
        (Function.update x ⟨0, by omega⟩ cx) (Function.update y ⟨0, by omega⟩ cy) := by
  obtain ⟨cx, hcx, hpack1⟩ :=
    exists_wall_x_translation_of_windowpane hn hpack hL hs_pos hclear4 hclear0
  obtain ⟨cy, hcy, hpack2⟩ :=
    exists_wall_x_translation_of_windowpane hn hpack1.swap_axes hL hs_pos hclear4 hclear0
  exact ⟨cx, cy, hcx, hcy, hpack2.swap_axes⟩

/-- Cornered packing corollary: under the windowpane and `{0, b, j}`
clearing hypotheses, translating `Q_0` to a corner and reflecting `[0, L]^2` if needed yields an
axis-parallel packing of `s` in `[0, L]^2` with `Q_0 = [0, s 0]^2`. -/
theorem exists_cornered_packing_of_windowpane {n : ℕ} (hn : 4 ≤ n) {s x y : Fin n → ℝ}
    {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin n, 0 < s i)
    (hclear4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      thresh ≤ s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩ + s ⟨c.1, by omega⟩)
    (hclear0 : ∀ b : Fin 4, b ≠ 0 → ∀ j : Fin n, j.1 ≠ 0 → j.1 ≠ b.1 →
      thresh ≤ s ⟨0, by omega⟩ + s ⟨b.1, by omega⟩ + s j) :
    ∃ x' y' : Fin n → ℝ,
      IsAxisParallelSquarePacking s L x' y' ∧
        x' ⟨0, by omega⟩ = 0 ∧ y' ⟨0, by omega⟩ = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨cx, cy, hcx, hcy, hpack'⟩ :=
    exists_corner_translation_of_windowpane hn hpack hL hs_pos hclear4 hclear0
  rcases hcx with rfl | rfl <;> rcases hcy with rfl | rfl
  · exact ⟨_, _, hpack', Function.update_self i0 0 x, Function.update_self i0 0 y⟩
  · exact ⟨_, _, hpack'.reflect_y, Function.update_self i0 0 x,
      by simp only [Function.update_self]; ring⟩
  · exact ⟨_, _, hpack'.reflect_x, by simp only [Function.update_self]; ring,
      Function.update_self i0 0 y⟩
  · exact ⟨_, _, hpack'.reflect_x.reflect_y, by simp only [Function.update_self]; ring,
      by simp only [Function.update_self]; ring⟩

end Windowpane

/-! ### Forced relations from four large squares -/

section ForcedCore

private lemma ge_s_of_zero_yDisjoint {ι : Type*} {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) {i j : ι}
    (hij : i ≠ j) (hi : 0 < s i) (hj : 0 < s j) (hyi : y i = 0)
    (hx : IsXOverlap s x i j) : s i ≤ y j := by
  rcases isYDisjoint_iff.mp (isYDisjoint_of_isXOverlap hpack hij hi hj hx) with h | h
  · linarith
  · obtain ⟨_, _, hyj, _⟩ := (isAxisParallelSquarePacking_iff.mp hpack).2.1 j hj; linarith

private lemma ge_s_of_zero_xDisjoint {ι : Type*} {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) {i j : ι}
    (hij : i ≠ j) (hi : 0 < s i) (hj : 0 < s j) (hxi : x i = 0)
    (hy : IsYOverlap s y i j) : s i ≤ x j :=
  ge_s_of_zero_yDisjoint hpack.swap_axes hij hi hj hxi hy

private lemma forced_relations_of_cornered_aux {n r : ℕ} (hr : 4 ≤ r) (hrn : r < n)
    {s x' y' : Fin n → ℝ} {L thresh : ℝ}
    (hpack' : IsAxisParallelSquarePacking s L x' y') (hL : L < thresh)
    (hs_anti : Antitone s) (hs_pos : ∀ i : Fin n, 0 < s i)
    (hx'0 : x' ⟨0, by omega⟩ = 0) (hy'0 : y' ⟨0, by omega⟩ = 0)
    (hx'1 : s ⟨0, by omega⟩ ≤ x' ⟨1, by omega⟩)
    (hclear4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      thresh ≤ s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩ + s ⟨c.1, by omega⟩)
    (hclear01 : ∀ j : Fin n, 2 ≤ j.1 → j.1 ≤ r →
      thresh ≤ s ⟨0, by omega⟩ + s ⟨1, by omega⟩ + s j)
    (hclear_bm : ∀ b : Fin 4, (b = 2 ∨ b = 3) → ∀ m : Fin n, 4 ≤ m.1 → m.1 ≤ r →
      thresh ≤ s ⟨0, by omega⟩ + s ⟨b.1, by omega⟩ + s m ∧
        thresh ≤ s ⟨1, by omega⟩ + s ⟨b.1, by omega⟩ + s m) :
    y' ⟨1, by omega⟩ < s ⟨0, by omega⟩ ∧
    ∃ p c : Fin 4, (p = 2 ∨ p = 3) ∧ (c = 2 ∨ c = 3) ∧ p ≠ c ∧
      IsXOverlap s x' ⟨0, by omega⟩ ⟨p.1, by omega⟩ ∧
      IsXOverlap s x' ⟨1, by omega⟩ ⟨c.1, by omega⟩ ∧
      y' ⟨1, by omega⟩ + s ⟨1, by omega⟩ ≤ y' ⟨c.1, by omega⟩ ∧
      x' ⟨p.1, by omega⟩ + s ⟨p.1, by omega⟩ ≤ x' ⟨c.1, by omega⟩ ∧
      (∀ m : Fin n, 4 ≤ m.1 → m.1 ≤ r →
        IsXDisjoint s x' m ⟨p.1, by omega⟩ ∧ IsXDisjoint s x' m ⟨c.1, by omega⟩ ∧
        IsYOverlap s y' m ⟨p.1, by omega⟩ ∧ IsYOverlap s y' m ⟨c.1, by omega⟩ ∧
        s ⟨1, by omega⟩ ≤ y' m) ∧
      (r + 1 = n → IsAxisParallelSquarePacking s L x' (Function.update y' ⟨1, by omega⟩ 0)) := by
  let f : Fin (r + 1) → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using h)
  let g : Fin 4 → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hg : Function.Injective g := fun a b h ↦ Fin.ext (by simpa [g] using h)
  let i0 : Fin n := g 0; let i1 : Fin n := g 1; let i4 : Fin n := ⟨4, by omega⟩
  have hx0' : x' i0 = 0 := hx'0; have hy0' : y' i0 = 0 := hy'0; have hx1' : s i0 ≤ x' i1 := hx'1
  have hne04 : i0 ≠ i4 := by simp [i0, i4, g, Fin.ext_iff]
  have hne14 : i1 ≠ i4 := by simp [i1, i4, g, Fin.ext_iff]
  have hne01 : i0 ≠ i1 := hg.ne (by decide)
  have hclear01_4 : thresh ≤ s i0 + s i1 + s i4 := hclear01 i4 (by simp [i4]) hr
  have hclear_bm4 : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
      (thresh ≤ s i0 + s (g b) + s i4) ∧ (thresh ≤ s i1 + s (g b) + s i4) :=
    fun b hb ↦ hclear_bm b hb i4 (by simp [i4]) hr
  obtain ⟨col', row', hcol'_inv, hrow'_inv, hcr'_ne, hcol'_ov, hrow'_ov, _, _⟩ :=
    windowpane_of_four_clearing (by omega : 4 ≤ n) hpack' hL (fun i ↦ hs_pos (g i)) hclear4
  have hcol0_ne1 : col' 0 ≠ 1 := fun h ↦ by
    have hov : IsXOverlap s x' (g 0) (g (col' 0)) := hcol'_ov 0
    rw [h] at hov; linarith [(isXOverlap_iff.mp hov).2, hx0', hx1']
  obtain ⟨p, hp_eq⟩ : ∃ p : Fin 4, col' 0 = p := ⟨col' 0, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ c : Fin 4, col' 1 = c := ⟨col' 1, rfl⟩
  have hp0 : p ≠ 0 := hp_eq ▸ (hcol'_inv 0).2
  have hp1 : p ≠ 1 := hp_eq ▸ hcol0_ne1
  have hp_23 : p = 2 ∨ p = 3 := by omega
  have hpc : p ≠ c := fun h ↦ by
    have h1 := congrArg col' (hp_eq.trans (h.trans hc_eq.symm))
    rw [(hcol'_inv 0).1, (hcol'_inv 1).1] at h1; exact (by decide : (0 : Fin 4) ≠ 1) h1
  have hc0 : c ≠ 0 := fun h ↦ by
    have h1 := congrArg col' (hc_eq.trans h); rw [(hcol'_inv 1).1] at h1; exact hcol0_ne1 h1.symm
  have hc1 : c ≠ 1 := hc_eq ▸ (hcol'_inv 1).2
  have hc_23 : c = 2 ∨ c = 3 := by omega
  have h0p_ov : IsXOverlap s x' i0 (g p) := by simpa [i0, g, hp_eq] using hcol'_ov 0
  have h1c_ov : IsXOverlap s x' i1 (g c) := by simpa [i1, g, hc_eq] using hcol'_ov 1
  have hp_lt_s0 : x' (g p) < s i0 := by linarith [(isXOverlap_iff.mp h0p_ov).2, hx0']
  have hp_above0 : s i0 ≤ y' (g p) :=
    ge_s_of_zero_yDisjoint hpack' (hg.ne hp0.symm) (hs_pos i0) (hs_pos (g p)) hy0' h0p_ov
  have hne_g4 : ∀ b : Fin 4, g b ≠ i4 := fun b h ↦ by
    have hv : b.1 = 4 := congrArg Fin.val h; have := b.isLt; omega
  have hy1_lt : y' i1 < s i0 := by
    by_contra hy1_ge; push Not at hy1_ge
    have hrow0_eq_c : row' 0 = c := by
      have hr0_0 := (hrow'_inv 0).2; have hr0_p : row' 0 ≠ p := hp_eq ▸ (hcr'_ne 0).symm
      have hr0_1 : row' 0 ≠ 1 := fun h ↦ by
        have hov : IsYOverlap s y' (g 0) (g (row' 0)) := hrow'_ov 0
        rw [h] at hov; linarith [(isYOverlap_iff.mp hov).2, hy0', hy1_ge]
      omega
    have hrow1_eq_p : row' 1 = p := by
      have hr1_1 := (hrow'_inv 1).2
      have hr1_0 : row' 1 ≠ 0 := fun h ↦ by
        have h1 := congrArg row' h; rw [(hrow'_inv 1).1] at h1
        exact hc1 (hrow0_eq_c.symm.trans h1.symm)
      have hr1_c : row' 1 ≠ c := fun h ↦ by
        have h1 := congrArg row' (h.trans hrow0_eq_c.symm)
        rw [(hrow'_inv 1).1, (hrow'_inv 0).1] at h1; exact (by decide : (1 : Fin 4) ≠ 0) h1
      omega
    have h0c_yov : IsYOverlap s y' i0 (g c) := by simpa [i0, g, hrow0_eq_c] using hrow'_ov 0
    have h1p_yov : IsYOverlap s y' i1 (g p) := by simpa [i1, g, hrow1_eq_p] using hrow'_ov 1
    have hc_right0 := ge_s_of_zero_xDisjoint hpack' (hg.ne hc0.symm) (hs_pos i0) (hs_pos (g c))
      hx0' h0c_yov
    have hp_left1 : x' (g p) + s (g p) ≤ x' i1 := by
      rcases isXDisjoint_iff.mp (isXDisjoint_of_isYOverlap hpack' (hg.ne hp1.symm)
          (hs_pos i1) (hs_pos (g p)) h1p_yov) with h | h
      · linarith [hp_lt_s0, hs_pos i1, hx1']
      · exact h
    have hc_below1 : y' (g c) + s (g c) ≤ y' i1 := by
      rcases isYDisjoint_iff.mp (isYDisjoint_of_isXOverlap hpack' (hg.ne hc1.symm)
          (hs_pos i1) (hs_pos (g c)) h1c_ov) with h | h
      · linarith [(isYOverlap_iff.mp h0c_yov).2, hy0', hs_pos i1, hy1_ge]
      · exact h
    by_cases h40y : IsYOverlap s y' i4 i0
    · have h4_right0 := ge_s_of_zero_xDisjoint hpack' hne04 (hs_pos i0) (hs_pos i4) hx0' h40y.symm
      rcases yOverlap_or_of_yDisjoint hpack' hL (hg.ne hc1.symm) hne14.symm (hne_g4 c).symm
          (hs_pos i1) (hs_pos (g c)) (hs_pos i4) (hclear_bm4 c hc_23).2
          (yDisj_above hc_below1) with h41 | h4c
      · exact not_triple_xDisjoint hpack' hL hne01 hne04 hne14 (hs_pos i0) (hs_pos i1) (hs_pos i4)
          hclear01_4 (xDisj_left (by linarith [hx0', hx1']))
          (xDisj_left (by linarith [hx0', h4_right0]))
          (isXDisjoint_of_isYOverlap hpack' hne14.symm (hs_pos i4) (hs_pos i1) h41).symm
      · exact not_triple_xDisjoint hpack' hL (hg.ne hc0.symm) hne04 (hne_g4 c)
          (hs_pos i0) (hs_pos (g c)) (hs_pos i4) (hclear_bm4 c hc_23).1
          (xDisj_left (by linarith [hx0', hc_right0])) (xDisj_left (by linarith [hx0', h4_right0]))
          (isXDisjoint_of_isYOverlap hpack' (hne_g4 c).symm (hs_pos i4) (hs_pos (g c)) h4c).symm
    · have h04y : IsYDisjoint s y' i0 i4 := isYDisjoint_of_not_isYOverlap fun h ↦ h40y h.symm
      have h41y := (yOverlap_or_of_yDisjoint hpack' hL hne01 hne04.symm hne14.symm
        (hs_pos i0) (hs_pos i1) (hs_pos i4) hclear01_4
        (yDisj_below (by linarith [hy0', hy1_ge]))).resolve_left h40y
      have h41x := isXDisjoint_of_isYOverlap hpack' hne14.symm (hs_pos i4) (hs_pos i1) h41y
      have h4p_ov := (xOverlap_or_of_xDisjoint hpack' hL (hg.ne hp1.symm) hne14.symm
        (hne_g4 p).symm (hs_pos i1) (hs_pos (g p)) (hs_pos i4) (hclear_bm4 p hp_23).2
        (xDisj_right hp_left1)).resolve_left fun h ↦ isXOverlap_iff_not_isXDisjoint.mp h h41x
      exact not_triple_yDisjoint hpack' hL (hg.ne hp0.symm) hne04 (hne_g4 p)
        (hs_pos i0) (hs_pos (g p)) (hs_pos i4) (hclear_bm4 p hp_23).1
        (yDisj_below (by linarith [hy0', hp_above0])) h04y
        (isYDisjoint_of_isXOverlap hpack' (hne_g4 p).symm (hs_pos i4) (hs_pos (g p)) h4p_ov).symm
  have hc_above1 : y' i1 + s i1 ≤ y' (g c) := by
    by_contra hnot
    have hc_below1 : y' (g c) + s (g c) ≤ y' i1 :=
      (isYDisjoint_iff.mp (isYDisjoint_of_isXOverlap hpack' (hg.ne hc1.symm) (hs_pos i1)
        (hs_pos (g c)) h1c_ov)).resolve_left hnot
    have hc_right0 : s i0 ≤ x' (g c) := by
      obtain ⟨_, _, hyc0, _⟩ := (isAxisParallelSquarePacking_iff.mp hpack').2.1 (g c) (hs_pos (g c))
      exact ge_s_of_zero_xDisjoint hpack' (hg.ne hc0.symm) (hs_pos i0) (hs_pos (g c)) hx0'
        (isYOverlap_iff.mpr ⟨by linarith [hy0', hs_pos (g c)],
          by linarith [hy0', hs_pos (g c), hy1_lt, hc_below1]⟩)
    have hp_yov_1 : IsYOverlap s y' (g p) i1 := isYOverlap_iff_not_isYDisjoint.mpr fun h ↦ by
      rcases isYDisjoint_iff.mp h with hp1_y | h1p_y
      · linarith [hs_pos (g p), hp_above0, hy1_lt]
      · exact not_triple_yDisjoint hpack' hL (hg.ne hc1) (hg.ne hpc.symm) (hg.ne hp1.symm)
          (hs_pos (g c)) (hs_pos i1) (hs_pos (g p)) (hclear4 c 1 p hc1 hpc.symm hp1.symm)
          (yDisj_below hc_below1) (yDisj_below (by linarith [hs_pos i1, hc_below1, h1p_y]))
          (yDisj_below h1p_y)
    have hp_left1 : x' (g p) + s (g p) ≤ x' i1 := by
      rcases isXDisjoint_iff.mp (isXDisjoint_of_isYOverlap hpack' (hg.ne hp1) (hs_pos (g p))
          (hs_pos i1) hp_yov_1) with h | h
      · exact h
      · linarith [hp_lt_s0, hs_pos i1, hx1']
    have h4_yov_1 : IsYOverlap s y' i4 i1 := by
      rcases yOverlap_or_of_yDisjoint hpack' hL (hg.ne hc1) (hne_g4 c).symm hne14.symm
          (hs_pos (g c)) (hs_pos i1) (hs_pos i4) (by linarith [(hclear_bm4 c hc_23).2])
          (yDisj_below hc_below1) with h4c | h41
      · exfalso
        have h4cx := isXDisjoint_of_isYOverlap hpack' (hne_g4 c).symm (hs_pos i4) (hs_pos (g c)) h4c
        obtain ⟨_, _, hy40, _⟩ := (isAxisParallelSquarePacking_iff.mp hpack').2.1 i4 (hs_pos i4)
        have h4_r0 := ge_s_of_zero_xDisjoint hpack' hne04 (hs_pos i0) (hs_pos i4) hx0'
          (isYOverlap_iff.mpr ⟨by linarith [hy0', hs_pos i4],
            by linarith [hy0', (isYOverlap_iff.mp h4c).1, hc_below1, hy1_lt]⟩)
        exact not_triple_xDisjoint hpack' hL (hg.ne hc0.symm) hne04 (hne_g4 c)
          (hs_pos i0) (hs_pos (g c)) (hs_pos i4) (hclear_bm4 c hc_23).1
          (xDisj_left (by linarith [hx0', hc_right0])) (xDisj_left (by linarith [hx0', h4_r0]))
          h4cx.symm
      · exact h41
    have h41x := isXDisjoint_of_isYOverlap hpack' hne14.symm (hs_pos i4) (hs_pos i1) h4_yov_1
    have h40_xov := (xOverlap_or_of_xDisjoint hpack' hL hne01 hne04.symm hne14.symm
      (hs_pos i0) (hs_pos i1) (hs_pos i4) hclear01_4
      (xDisj_left (by linarith [hx0', hx1']))).resolve_right fun h ↦
      isXOverlap_iff_not_isXDisjoint.mp h h41x
    have h4_above0 := ge_s_of_zero_yDisjoint hpack' hne04 (hs_pos i0) (hs_pos i4) hy0' h40_xov.symm
    by_cases h4p : IsXDisjoint s x' i4 (g p)
    · exact not_triple_xDisjoint hpack' hL (hg.ne hp1.symm) hne14 (hne_g4 p)
        (hs_pos i1) (hs_pos (g p)) (hs_pos i4) (hclear_bm4 p hp_23).2
        (xDisj_right hp_left1) h41x.symm h4p.symm
    · exact not_triple_yDisjoint hpack' hL (hg.ne hp0.symm) hne04 (hne_g4 p)
        (hs_pos i0) (hs_pos (g p)) (hs_pos i4) (hclear_bm4 p hp_23).1
        (yDisj_below (by linarith [hy0', hp_above0])) (yDisj_below (by linarith [hy0', h4_above0]))
        (isYDisjoint_of_isXOverlap hpack' (hne_g4 p).symm (hs_pos i4) (hs_pos (g p))
          (isXOverlap_iff_not_isXDisjoint.mpr h4p)).symm
  -- Lower Q_1 to the floor in the Fin (r + 1) subpacking.
  let s' : Fin (r + 1) → ℝ := s ∘ f
  let x_sub : Fin (r + 1) → ℝ := x' ∘ f
  let y_sub : Fin (r + 1) → ℝ := y' ∘ f
  let j0 : Fin (r + 1) := ⟨0, by omega⟩; let j1 : Fin (r + 1) := ⟨1, by omega⟩
  let jp : Fin (r + 1) := ⟨p.1, by omega⟩; let jc : Fin (r + 1) := ⟨c.1, by omega⟩
  have hpack_sub' : IsAxisParallelSquarePacking s' L x_sub y_sub := hpack'.comp_injective hf
  have hjp1 : jp ≠ j1 := fun h ↦ hp1 (Fin.ext (by simpa [jp, j1] using congrArg Fin.val h))
  have hjc1 : jc ≠ j1 := fun h ↦ hc1 (Fin.ext (by simpa [jc, j1] using congrArg Fin.val h))
  have hjpc : jp ≠ jc := fun h ↦ hpc (Fin.ext (by simpa [jp, jc] using congrArg Fin.val h))
  have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have hs'_0 : s' j0 = s ⟨0, by omega⟩ := rfl; have hs'_1 : s' j1 = s ⟨1, by omega⟩ := rfl
  have hs'_p : s' jp = s ⟨p.1, by omega⟩ := rfl; have hs'_c : s' jc = s ⟨c.1, by omega⟩ := rfl
  let y_low : Fin (r + 1) → ℝ := Function.update y_sub j1 0
  have hpack_low : IsAxisParallelSquarePacking s' L x_sub y_low := by
    refine slide_y_to_zero hpack_sub' j1 fun j hj1 _ hyj1 ↦ ?_
    by_cases hj0 : j = j0
    · subst hj0; exact xDisj_left (by change x' i0 + s i0 ≤ x' i1; linarith [hx0', hx1'])
    · have hjc : j ≠ jc := fun h ↦ by
        subst h; have hyc1 : y' (g c) + s (g c) ≤ y' i1 := hyj1
        linarith [hs_pos i1, hs_pos (g c), hc_above1]
      exact False.elim (not_triple_yDisjoint hpack_sub' hL hj1 hjc hjc1.symm
        (hs_pos (f j)) (hs_pos i1) (hs_pos (g c))
        (by
          by_cases hjlt : j.1 < 4
          · have h1j : (⟨j.1, hjlt⟩ : Fin 4) ≠ 1 := fun h ↦
              hj1 (Fin.ext (by simpa [j1] using congrArg Fin.val h))
            have hcj : (⟨j.1, hjlt⟩ : Fin 4) ≠ c := fun h ↦
              hjc (Fin.ext (by simpa [jc] using congrArg Fin.val h))
            exact hclear4 ⟨j.1, hjlt⟩ 1 c h1j hcj hc1.symm
          · have hbm_raw := (hclear_bm c hc_23 (f j) (by change 4 ≤ j.1; omega)
              (by change j.1 ≤ r; omega)).2
            have hsj : s' j = s (f j) := rfl
            rw [hs'_1, hs'_c, hsj]; linarith [hbm_raw])
        (yDisj_below hyj1)
        (yDisj_below (by
          have hyj1' : y' (f j) + s (f j) ≤ y' i1 := hyj1
          change y' (f j) + s (f j) ≤ y' (g c); linarith [hs_pos i1, hc_above1]))
        (yDisj_below hc_above1))
  have hy_low_0 : y_low j0 = 0 := (Function.update_of_ne hj01 0 y_sub).trans hy0'
  have hy_low_1 : y_low j1 = 0 := Function.update_self j1 0 y_sub
  have hy_low_p : y_low jp = y' (g p) := Function.update_of_ne hjp1 0 y_sub
  have hy_low_c : y_low jc = y' (g c) := Function.update_of_ne hjc1 0 y_sub
  have hs10 : s i1 ≤ s i0 :=
    hs_anti (Fin.le_iff_val_le_val.mpr (show (0 : ℕ) ≤ 1 by decide) : i0 ≤ i1)
  have h1p_yd : IsYDisjoint s' y_low j1 jp := yDisj_below (by
    rw [hy_low_1, hy_low_p, zero_add]; exact hs10.trans hp_above0)
  have h1c_yd : IsYDisjoint s' y_low j1 jc := yDisj_below (by
    rw [hy_low_1, hy_low_c, zero_add]
    obtain ⟨_, _, hy1_nn, _⟩ := (isAxisParallelSquarePacking_iff.mp hpack').2.1 i1 (hs_pos i1)
    linarith [hc_above1, show s' j1 = s i1 from rfl])
  have hpc_x : x' (g p) + s (g p) ≤ x' (g c) := by
    have hpc_yov : IsYOverlap s' y_low jp jc := isYOverlap_iff_not_isYDisjoint.mpr fun hpc_yd ↦
      not_triple_yDisjoint hpack_low hL hjp1.symm hjc1.symm hjpc
        (hs_pos i1) (hs_pos (g p)) (hs_pos (g c)) (hclear4 1 p c hp1.symm hc1.symm hpc)
        h1p_yd h1c_yd hpc_yd
    rcases isXDisjoint_iff.mp
        (isXDisjoint_of_isYOverlap hpack_low hjpc (hs_pos (g p)) (hs_pos (g c)) hpc_yov) with h | h
    · exact h
    · exfalso; have h' : x' (g c) + s (g c) ≤ x' (g p) := h
      linarith [hp_lt_s0, hx1', (isXOverlap_iff.mp h1c_ov).1]
  have hm_props : ∀ m : Fin n, 4 ≤ m.1 → m.1 ≤ r →
      IsXDisjoint s x' m (g p) ∧ IsXDisjoint s x' m (g c) ∧
      IsYOverlap s y' m (g p) ∧ IsYOverlap s y' m (g c) ∧ s i1 ≤ y' m := by
    intro m hm4 hmr
    let jm : Fin (r + 1) := ⟨m.1, by omega⟩
    have hfm : f jm = m := Fin.ext rfl
    have hjm0 : jm ≠ j0 := fun h ↦ by have : m.1 = 0 := congrArg Fin.val h; omega
    have hjm1 : jm ≠ j1 := fun h ↦ by have : m.1 = 1 := congrArg Fin.val h; omega
    have hjmp : jm ≠ jp := fun h ↦ by have : m.1 = p.1 := congrArg Fin.val h; have := p.isLt; omega
    have hjmc : jm ≠ jc := fun h ↦ by have : m.1 = c.1 := congrArg Fin.val h; have := c.isLt; omega
    have hy_low_m : y_low jm = y' m := by
      simpa [y_low, y_sub, hfm] using Function.update_of_ne hjm1 0 y_sub
    have hs'_m : s' jm = s m := congrArg s hfm
    have hm_xov := xOverlap_or_of_xDisjoint hpack_low hL hj01 hjm0 hjm1
      (hs_pos i0) (hs_pos i1) (hs'_m ▸ hs_pos m)
      (by rw [hs'_0, hs'_1, hs'_m]; exact hclear01 m (by omega) hmr)
      (xDisj_left (by change x' i0 + s i0 ≤ x' i1; linarith [hx0', hx1']))
    have hm_above_s1 : s i1 ≤ y' m := by
      rcases hm_xov with h0 | h1
      · have h0y := ge_s_of_zero_yDisjoint hpack_low hjm0.symm (hs_pos i0) (hs'_m ▸ hs_pos m)
          hy_low_0 h0.symm
        rw [hy_low_m] at h0y; exact hs10.trans h0y
      · have h1y := ge_s_of_zero_yDisjoint hpack_low hjm1.symm (hs_pos i1) (hs'_m ▸ hs_pos m)
          hy_low_1 h1.symm
        rwa [hy_low_m] at h1y
    have h1m_yd : IsYDisjoint s' y_low j1 jm := yDisj_below (by
      rw [hy_low_1, hy_low_m, zero_add]; exact hm_above_s1)
    have hmc_yov := (yOverlap_or_of_yDisjoint hpack_low hL hjc1.symm hjm1 hjmc
      (hs_pos i1) (hs_pos (g c)) (hs'_m ▸ hs_pos m)
      (by rw [hs'_1, hs'_c, hs'_m]; exact (hclear_bm c hc_23 m hm4 hmr).2)
      h1c_yd).resolve_left fun h ↦ isYOverlap_iff_not_isYDisjoint.mp h h1m_yd.symm
    have hmp_yov := (yOverlap_or_of_yDisjoint hpack_low hL hjp1.symm hjm1 hjmp
      (hs_pos i1) (hs_pos (g p)) (hs'_m ▸ hs_pos m)
      (by rw [hs'_1, hs'_p, hs'_m]; exact (hclear_bm p hp_23 m hm4 hmr).2)
      h1p_yd).resolve_left fun h ↦ isYOverlap_iff_not_isYDisjoint.mp h h1m_yd.symm
    have hmp_xd := isXDisjoint_of_isYOverlap hpack_low hjmp (hs'_m ▸ hs_pos m) (hs_pos (g p))
      hmp_yov
    have hmc_xd := isXDisjoint_of_isYOverlap hpack_low hjmc (hs'_m ▸ hs_pos m) (hs_pos (g c))
      hmc_yov
    refine ⟨?_, ?_, ?_, ?_, hm_above_s1⟩
    · simpa only [isXDisjoint_iff, x_sub, Function.comp_apply, hfm, hs'_m, hs'_p] using hmp_xd
    · simpa only [isXDisjoint_iff, x_sub, Function.comp_apply, hfm, hs'_m, hs'_c] using hmc_xd
    · simpa only [isYOverlap_iff, hy_low_m, hy_low_p, hs'_m, hs'_p] using hmp_yov
    · simpa only [isYOverlap_iff, hy_low_m, hy_low_c, hs'_m, hs'_c] using hmc_yov
  refine ⟨hy1_lt, p, c, hp_23, hc_23, hpc, h0p_ov, h1c_ov, hc_above1, hpc_x, hm_props,
    fun hreq ↦ ?_⟩
  let e : Fin n ≃ Fin (r + 1) := finCongr hreq.symm
  have hfe : ∀ i : Fin n, f (e i) = i := fun _ ↦ Fin.ext rfl
  have hcomp_s : s' ∘ e = s := funext fun i ↦ congrArg s (hfe i)
  have hcomp_x : x_sub ∘ e = x' := funext fun i ↦ congrArg x' (hfe i)
  have hcomp_y : y_low ∘ e = Function.update y' ⟨1, by omega⟩ 0 := by
    ext i
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simp [Function.comp_apply, show e ⟨1, by omega⟩ = j1 from Fin.ext rfl, y_low]
    · have hei : e i ≠ j1 := fun h ↦ hi (Fin.ext (by simpa [e, j1] using congrArg Fin.val h))
      simp [Function.comp_apply, y_low, Function.update_of_ne hei, Function.update_of_ne hi,
        y_sub, hfe i]
  rw [← hcomp_s, ← hcomp_x, ← hcomp_y]
  exact hpack_low.comp_injective e.injective

/-- Forced relations from four large squares: given `4 ≤ r < n`, positive
nonincreasing side lengths `s`, and a packing `(x, y)` in `[0, L]^2` with `L < thresh`,
`Q_0 = [0, s 0]^2`, and clearing of (i) triples in `{0, 1, 2, 3}`, (ii) `{0, 1, j}` (`2 ≤ j ≤ r`),
and (iii) `{0, b, m}` and `{1, b, m}` (`b ∈ {2, 3}`, `4 ≤ m ≤ r`), after possibly interchanging
the coordinate axes (with zero square translation), one has `s 0 ≤ x' 1`, `y' 1 < s 0`, and
distinct `p, c ∈ {2, 3}` satisfying all forced overlap, ordering, and pinning relations, plus
floor-lowering of `Q_1` when `r + 1 = n`. -/
theorem forced_relations_of_cornered {n r : ℕ} (hr : 4 ≤ r) (hrn : r < n)
    {s x y : Fin n → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_anti : Antitone s) (hs_pos : ∀ i : Fin n, 0 < s i)
    (hx0 : x ⟨0, by omega⟩ = 0) (hy0 : y ⟨0, by omega⟩ = 0)
    (hclear4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      thresh ≤ s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩ + s ⟨c.1, by omega⟩)
    (hclear01 : ∀ j : Fin n, 2 ≤ j.1 → j.1 ≤ r →
      thresh ≤ s ⟨0, by omega⟩ + s ⟨1, by omega⟩ + s j)
    (hclear_bm : ∀ b : Fin 4, (b = 2 ∨ b = 3) → ∀ m : Fin n, 4 ≤ m.1 → m.1 ≤ r →
      thresh ≤ s ⟨0, by omega⟩ + s ⟨b.1, by omega⟩ + s m ∧
        thresh ≤ s ⟨1, by omega⟩ + s ⟨b.1, by omega⟩ + s m) :
    ∃ x' y' : Fin n → ℝ,
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      IsAxisParallelSquarePacking s L x' y' ∧
      x' ⟨0, by omega⟩ = 0 ∧ y' ⟨0, by omega⟩ = 0 ∧
      s ⟨0, by omega⟩ ≤ x' ⟨1, by omega⟩ ∧ y' ⟨1, by omega⟩ < s ⟨0, by omega⟩ ∧
      ∃ p c : Fin 4, (p = 2 ∨ p = 3) ∧ (c = 2 ∨ c = 3) ∧ p ≠ c ∧
        IsXOverlap s x' ⟨0, by omega⟩ ⟨p.1, by omega⟩ ∧
        IsXOverlap s x' ⟨1, by omega⟩ ⟨c.1, by omega⟩ ∧
        y' ⟨1, by omega⟩ + s ⟨1, by omega⟩ ≤ y' ⟨c.1, by omega⟩ ∧
        x' ⟨p.1, by omega⟩ + s ⟨p.1, by omega⟩ ≤ x' ⟨c.1, by omega⟩ ∧
        (∀ m : Fin n, 4 ≤ m.1 → m.1 ≤ r →
          IsXDisjoint s x' m ⟨p.1, by omega⟩ ∧ IsXDisjoint s x' m ⟨c.1, by omega⟩ ∧
          IsYOverlap s y' m ⟨p.1, by omega⟩ ∧ IsYOverlap s y' m ⟨c.1, by omega⟩ ∧
          s ⟨1, by omega⟩ ≤ y' m) ∧
        (r + 1 = n → IsAxisParallelSquarePacking s L x' (Function.update y' ⟨1, by omega⟩ 0)) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hpack_iff := isAxisParallelSquarePacking_iff.mp hpack
  rcases hpack_iff.2.2 i0 i1 (by simp [i0, i1, Fin.ext_iff]) (hs_pos i0) (hs_pos i1) with
    h | h | h | h
  · have hx1 : s i0 ≤ x i1 := by linarith [hx0]
    obtain ⟨hy1_lt, hex⟩ :=
      forced_relations_of_cornered_aux hr hrn hpack hL hs_anti hs_pos hx0 hy0 hx1
        hclear4 hclear01 hclear_bm
    exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, hpack, hx0, hy0, hx1, hy1_lt, hex⟩
  · obtain ⟨hx1_nn, _, _, _⟩ := hpack_iff.2.1 i1 (hs_pos i1); linarith [hs_pos i1]
  · have hy1 : s i0 ≤ y i1 := by linarith [hy0]
    obtain ⟨hx1_lt, hex⟩ :=
      forced_relations_of_cornered_aux hr hrn hpack.swap_axes hL hs_anti hs_pos hy0 hx0 hy1
        hclear4 hclear01 hclear_bm
    exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, hpack.swap_axes, hy0, hx0, hy1, hx1_lt, hex⟩
  · obtain ⟨_, _, hy1_nn, _⟩ := hpack_iff.2.1 i1 (hs_pos i1); linarith [hs_pos i1]

end ForcedCore

/-! ### Column lower bound -/

section ColumnBound

private lemma continuous_sum_finset {α : Type*} (I : Finset α) :
    Continuous (fun v : α → ℝ ↦ ∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a T ha ih =>
    rw [show (fun v : α → ℝ ↦ ∑ i ∈ insert a T, v i) = fun v ↦ v a + ∑ i ∈ T, v i
      from funext fun v ↦ Finset.sum_insert ha]
    exact (continuous_apply a).add ih

private lemma column_bound_aux {n : ℕ} (hn : 6 ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ decNonnegCone n) (hv_pos : ∀ i, 0 < v i) :
    min (v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨n - 1, by omega⟩)
        (v ⟨1, by omega⟩ + ∑ i : Fin n with 4 ≤ i.1, v i) ≤
      optSquareSide v := by
  obtain ⟨hv_anti, hv_nn⟩ := mem_decNonnegCone_iff.mp hv
  let D : ℝ := v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨n - 1, by omega⟩
  let P : ℝ := v ⟨1, by omega⟩ + ∑ i : Fin n with 4 ≤ i.1, v i
  let Z : ℝ := v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨n - 2, by omega⟩ + v ⟨n - 1, by omega⟩
  have hZ_bound : min D (min P Z) ≤ optSquareSide v := by
    by_contra hlt; push Not at hlt
    obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hv_nn
    let thresh := min D (min P Z)
    have hL : optSquareSide v < thresh := hlt
    have hv_ge3 : ∀ i : Fin 4, v ⟨3, by omega⟩ ≤ v ⟨i.1, by omega⟩ := fun i ↦
      hv_anti (Fin.le_iff_val_le_val.mpr (show i.1 ≤ 3 by have := i.isLt; omega))
    have hv_gen : ∀ j : Fin n, v ⟨n - 1, by omega⟩ ≤ v j := fun j ↦
      hv_anti (Fin.le_iff_val_le_val.mpr (show j.1 ≤ n - 1 by have := j.isLt; omega))
    have hclear4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        thresh ≤ v ⟨a.1, by omega⟩ + v ⟨b.1, by omega⟩ + v ⟨c.1, by omega⟩ := by
      intro a b c hab hac hbc
      have ha4 := a.isLt; have hb4 := b.isLt; have hc4 := c.isLt
      have h1 : a.1 ≤ 1 ∨ b.1 ≤ 1 ∨ c.1 ≤ 1 := by omega
      have h3n : v ⟨n - 1, by omega⟩ ≤ v ⟨3, by omega⟩ := hv_gen ⟨3, by omega⟩
      refine (min_le_left _ _).trans ?_
      rcases h1 with ha1 | hb1 | hc1
      · have hle := hv_anti
          (Fin.le_iff_val_le_val.mpr ha1 : (⟨a.1, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩)
        linarith [hv_ge3 b, hv_ge3 c]
      · have hle := hv_anti
          (Fin.le_iff_val_le_val.mpr hb1 : (⟨b.1, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩)
        linarith [hv_ge3 a, hv_ge3 c]
      · have hle := hv_anti
          (Fin.le_iff_val_le_val.mpr hc1 : (⟨c.1, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩)
        linarith [hv_ge3 a, hv_ge3 b]
    have h01_le : v ⟨1, by omega⟩ ≤ v ⟨0, by omega⟩ :=
      hv_anti (Fin.le_iff_val_le_val.mpr (show (0 : ℕ) ≤ 1 by decide))
    have hclear0 : ∀ b : Fin 4, b ≠ 0 → ∀ j : Fin n, j.1 ≠ 0 → j.1 ≠ b.1 →
        thresh ≤ v ⟨0, by omega⟩ + v ⟨b.1, by omega⟩ + v j := fun b _ j _ _ ↦
      (min_le_left _ _).trans (by dsimp [D]; linarith [hv_ge3 b, hv_gen j])
    obtain ⟨x1, y1, hpack1, hx0, hy0⟩ :=
      exists_cornered_packing_of_windowpane (by omega) hpack hL hv_pos hclear4 hclear0
    have hclear01 : ∀ j : Fin n, 2 ≤ j.1 → j.1 ≤ n - 1 →
        thresh ≤ v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v j := fun j _ _ ↦
      (min_le_left _ _).trans (by
        have := hv_anti (Fin.le_iff_val_le_val.mpr (show (0 : ℕ) ≤ 3 by decide) :
          (⟨0, by omega⟩ : Fin n) ≤ ⟨3, by omega⟩)
        dsimp [D]; linarith [hv_gen j])
    have hclear_bm : ∀ b : Fin 4, (b = 2 ∨ b = 3) → ∀ m : Fin n, 4 ≤ m.1 → m.1 ≤ n - 1 →
        thresh ≤ v ⟨0, by omega⟩ + v ⟨b.1, by omega⟩ + v m ∧
          thresh ≤ v ⟨1, by omega⟩ + v ⟨b.1, by omega⟩ + v m := fun b _ m _ _ ↦
      ⟨(min_le_left _ _).trans (by dsimp [D]; linarith [hv_ge3 b, hv_gen m]),
       (min_le_left _ _).trans (by dsimp [D]; linarith [hv_ge3 b, hv_gen m])⟩
    obtain ⟨x', y', _, _, _, _, _, _, p, c, hp_23, hc_23, hpc, _, _, _, hpc_x, hm_props, hlow⟩ :=
      forced_relations_of_cornered (n := n) (r := n - 1) (by omega) (by omega)
        hpack1 hL hv_anti hv_pos hx0 hy0 hclear4 hclear01 hclear_bm
    have hpack_low := hlow (by omega)
    by_cases hex_xdisj : ∃ i j : Fin n, 4 ≤ i.1 ∧ 4 ≤ j.1 ∧ i ≠ j ∧ IsXDisjoint v x' i j
    · obtain ⟨i, j, hi4, hj4, hij, hij_x⟩ := hex_xdisj
      have hip : (⟨p.1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
        have : p.1 = i.1 := congrArg Fin.val h; have := p.isLt; omega
      have hic : (⟨c.1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
        have : c.1 = i.1 := congrArg Fin.val h; have := c.isLt; omega
      have hjp : (⟨p.1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have : p.1 = j.1 := congrArg Fin.val h; have := p.isLt; omega
      have hjc : (⟨c.1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have : c.1 = j.1 := congrArg Fin.val h; have := c.isLt; omega
      have hpc_ne : (⟨p.1, by omega⟩ : Fin n) ≠ ⟨c.1, by omega⟩ := fun h ↦
        hpc (Fin.ext (by simpa using congrArg Fin.val h))
      have hi_props := hm_props i hi4 (by have := i.isLt; omega)
      have hj_props := hm_props j hj4 (by have := j.isLt; omega)
      have hpc_ge : v ⟨2, by omega⟩ + v ⟨3, by omega⟩ ≤ v ⟨p.1, by omega⟩ + v ⟨c.1, by omega⟩ := by
        rcases hp_23 with rfl | rfl <;> rcases hc_23 with rfl | rfl <;>
          first | exact (hpc rfl).elim | exact le_rfl | exact le_of_eq (add_comm _ _)
      have hij_ge : v ⟨n - 2, by omega⟩ + v ⟨n - 1, by omega⟩ ≤ v i + v j := by
        have : i.1 < n := i.isLt; have : j.1 < n := j.isLt
        rcases lt_or_gt_of_ne hij with hltij | hgtij
        · have hi_le : i.1 ≤ n - 2 := by have : i.1 < j.1 := hltij; omega
          have hj_le : j.1 ≤ n - 1 := by omega
          exact add_le_add
            (hv_anti (Fin.le_iff_val_le_val.mpr hi_le : i ≤ ⟨n - 2, by omega⟩))
            (hv_anti (Fin.le_iff_val_le_val.mpr hj_le : j ≤ ⟨n - 1, by omega⟩))
        · have hj_le : j.1 ≤ n - 2 := by have : j.1 < i.1 := hgtij; omega
          have hi_le : i.1 ≤ n - 1 := by omega
          linarith [hv_anti (Fin.le_iff_val_le_val.mpr hj_le : j ≤ ⟨n - 2, by omega⟩),
            hv_anti (Fin.le_iff_val_le_val.mpr hi_le : i ≤ ⟨n - 1, by omega⟩)]
      have hZle : thresh ≤ Z := (min_le_right _ _).trans (min_le_right _ _)
      exact not_quad_xDisjoint hpack_low hL hpc_ne hip hjp hic hjc hij
        (hv_pos _) (hv_pos _) (hv_pos i) (hv_pos j) (by dsimp [Z] at hZle; linarith)
        (xDisj_left hpc_x) hi_props.1.symm hj_props.1.symm hi_props.2.1.symm hj_props.2.1.symm hij_x
    · push Not at hex_xdisj
      let I : Finset (Fin n) := insert ⟨1, by omega⟩ (Finset.univ.filter fun i : Fin n ↦ 4 ≤ i.1)
      have h1_notMem : (⟨1, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ 4 ≤ i.1) :=
        by simp
      have hsum := sum_le_of_yDisjoint hpack_low (I := I) (fun _ _ ↦ hv_nn _)
        fun u hu w hw huw _ _ ↦ by
          simp only [I, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
          rcases hu with rfl | hu4 <;> rcases hw with rfl | hw4
          · exact (huw rfl).elim
          · have hw1 : w ≠ ⟨1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            refine yDisj_below ?_
            simp only [Function.update_self, zero_add, Function.update_of_ne hw1]
            exact (hm_props w hw4 (by have := w.isLt; omega)).2.2.2.2
          · have hu1 : u ≠ ⟨1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            refine yDisj_above ?_
            simp only [Function.update_self, zero_add, Function.update_of_ne hu1]
            exact (hm_props u hu4 (by have := u.isLt; omega)).2.2.2.2
          · exact isYDisjoint_of_isXOverlap hpack_low huw (hv_pos u) (hv_pos w)
              (isXOverlap_iff_not_isXDisjoint.mpr (hex_xdisj u w hu4 hw4 huw))
      have hsum_eq : ∑ u ∈ I, v u = P := Finset.sum_insert h1_notMem
      have hPle : thresh ≤ P := (min_le_right _ _).trans (min_le_left _ _)
      linarith
  by_cases hle01 : min D P ≤ v ⟨0, by omega⟩ + v ⟨1, by omega⟩
  · exact hle01.trans (add_le_optSquareSide_two (by omega) hv_nn)
  · push Not at hle01
    have h01_lt_D : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ < D := lt_of_lt_of_le hle01 (min_le_left _ _)
    have h10 := hv_anti (Fin.le_iff_val_le_val.mpr (show (0 : ℕ) ≤ 1 by decide) :
      (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩)
    have h32 := hv_anti (Fin.le_iff_val_le_val.mpr (show (2 : ℕ) ≤ 3 by decide) :
      (⟨2, by omega⟩ : Fin n) ≤ ⟨3, by omega⟩)
    have hn12 := hv_anti (Fin.le_iff_val_le_val.mpr (show n - 2 ≤ n - 1 by omega) :
      (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
    have hD_lt_Z : D < Z := by dsimp [D, Z] at h01_lt_D ⊢; linarith
    have heq_min : min D (min P Z) = min D P := by
      rw [min_left_comm, min_eq_left hD_lt_Z.le, min_comm]
    rwa [← heq_min]

/-- Column lower bound on `decNonnegCone n`: for `6 ≤ n` and
`v ∈ decNonnegCone n`, `min (v 1 + v 3 + v (n - 1)) (v 1 + ∑_{i ≥ 4} v i) ≤ optSquareSide v`. -/
theorem column_bound_optSquareSide {n : ℕ} (hn : 6 ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ decNonnegCone n) :
    min (v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨n - 1, by omega⟩)
        (v ⟨1, by omega⟩ + ∑ i : Fin n with 4 ≤ i.1, v i) ≤
      optSquareSide v := by
  let i1 : Fin n := ⟨1, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  have hcont : ContinuousOn
      (fun w : Fin n → ℝ ↦ min (w i1 + w i3 + w in1) (w i1 + ∑ i : Fin n with 4 ≤ i.1, w i))
      (decNonnegCone n) :=
    ((((continuous_apply i1).add (continuous_apply i3)).add (continuous_apply in1)).min
      ((continuous_apply i1).add (continuous_sum_finset _))).continuousOn
  exact le_optSquareSide_of_pos hcont (fun _ hw hw_pos ↦ column_bound_aux hn hw hw_pos) v hv

/-- Column lower bound for the `n`-term truncation side `optSideN n s` on `ell2DecCone`. -/
theorem column_bound_optSideN {n : ℕ} (hn : 6 ≤ n) {s : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) :
    min (s 1 + s 3 + s (n - 1)) (s 1 + ∑ i ∈ Finset.Ico 4 n, s i) ≤ optSideN n s := by
  have h1 := column_bound_optSquareSide hn (prefixVec_mem_decNonnegCone n hs)
  rw [← optSideN_eq_optSquareSide_prefixVec] at h1
  have hsum : (∑ i : Fin n with 4 ≤ i.1, prefixVec n (s : ℕ → ℝ) i) =
      ∑ i ∈ Finset.Ico 4 n, s i :=
    Finset.sum_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      (fun i _ ↦ prefixVec_apply n (s : ℕ → ℝ) i)
  rw [hsum] at h1
  simpa only [prefixVec_apply] using h1

/-- Column lower bound for the infinite optimal side `optSideStar s` on `ell2DecCone`. -/
theorem column_bound_optSideStar {n : ℕ} (hn : 6 ≤ n) {s : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) :
    min (s 1 + s 3 + s (n - 1)) (s 1 + ∑ i ∈ Finset.Ico 4 n, s i) ≤ optSideStar s :=
  (column_bound_optSideN hn hs).trans (optSideN_le_optSideStar hs)

end ColumnBound

/-! ### Corner frames -/

section CornerFrame

/-- The right arm `ℛ = {i ∈ {1, ..., m} | s 0 ≤ x i}` of a corner frame. -/
@[expose] noncomputable def rightArm {m : ℕ} (s x : Fin (m + 1) → ℝ) : Finset (Fin (m + 1)) := by
  classical exact Finset.univ.filter fun i ↦ i ≠ 0 ∧ s 0 ≤ x i

theorem rightArm_def {m : ℕ} (s x : Fin (m + 1) → ℝ) :
    rightArm s x = by classical exact Finset.univ.filter fun i ↦ i ≠ 0 ∧ s 0 ≤ x i := rfl

@[grind =]
theorem mem_rightArm_iff {m : ℕ} {s x : Fin (m + 1) → ℝ} {i : Fin (m + 1)} :
    i ∈ rightArm s x ↔ i ≠ 0 ∧ s 0 ≤ x i := by
  classical simp [rightArm]

/-- The upper arm `𝒰 = {i ∈ {1, ..., m} | s 0 ≤ y i}` of a corner frame. -/
@[expose] noncomputable def upperArm {m : ℕ} (s y : Fin (m + 1) → ℝ) : Finset (Fin (m + 1)) := by
  classical exact Finset.univ.filter fun i ↦ i ≠ 0 ∧ s 0 ≤ y i

theorem upperArm_def {m : ℕ} (s y : Fin (m + 1) → ℝ) :
    upperArm s y = by classical exact Finset.univ.filter fun i ↦ i ≠ 0 ∧ s 0 ≤ y i := rfl

@[grind =]
theorem mem_upperArm_iff {m : ℕ} {s y : Fin (m + 1) → ℝ} {i : Fin (m + 1)} :
    i ∈ upperArm s y ↔ i ≠ 0 ∧ s 0 ≤ y i := by
  classical simp [upperArm]

private lemma arms_cover_of_cornered {m : ℕ} {s x y : Fin (m + 1) → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hs_pos : ∀ i, 0 < s i)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    rightArm s x ∪ upperArm s y = Finset.univ.erase 0 := by
  have hpack_iff := isAxisParallelSquarePacking_iff.mp hpack
  ext i
  simp only [Finset.mem_union, mem_rightArm_iff, mem_upperArm_iff, Finset.mem_erase,
    Finset.mem_univ, and_true]
  refine ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi, fun hi ↦ ?_⟩
  rcases hpack_iff.2.2 0 i hi.symm (hs_pos 0) (hs_pos i) with h | h | h | h
  · exact Or.inl ⟨hi, by linarith⟩
  · linarith [(hpack_iff.2.1 i (hs_pos i)).1, hs_pos i]
  · exact Or.inr ⟨hi, by linarith⟩
  · linarith [(hpack_iff.2.1 i (hs_pos i)).2.2.1, hs_pos i]

private lemma rightArm_chain_of_cornered {m : ℕ} {s x y : Fin (m + 1) → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i, 0 < s i) (hx0 : x 0 = 0)
    (hclear : ∀ a b : Fin (m + 1), a ≠ 0 → b ≠ 0 → a ≠ b → thresh ≤ s 0 + s a + s b) :
    ∀ i ∈ rightArm s x, ∀ j ∈ rightArm s x, i ≠ j →
      IsXOverlap s x i j ∧ IsYDisjoint s y i j := by
  intro i hi j hj hij
  obtain ⟨hi0, hxi⟩ := mem_rightArm_iff.mp hi
  obtain ⟨hj0, hxj⟩ := mem_rightArm_iff.mp hj
  have hxov : IsXOverlap s x i j := isXOverlap_iff_not_isXDisjoint.mpr fun hxd ↦
    not_triple_xDisjoint hpack hL hi0.symm hj0.symm hij (hs_pos 0) (hs_pos i) (hs_pos j)
      (hclear i j hi0 hj0 hij) (xDisj_left (by linarith)) (xDisj_left (by linarith)) hxd
  exact ⟨hxov, isYDisjoint_of_isXOverlap hpack hij (hs_pos i) (hs_pos j) hxov⟩

/-- Corner-frame decomposition when `Q_0 = [0, s 0]^2`: if `L < thresh` and
every triple `{0, a, b}` clears `thresh`, then `rightArm s x ∪ upperArm s y = Finset.univ.erase 0`,
`rightArm s x` is pairwise x-overlapping and y-disjoint, `upperArm s y` is pairwise y-overlapping
and x-disjoint, and `(rightArm s x ∩ upperArm s y).card ≤ 1`. -/
theorem frame_of_already_cornered {m : ℕ} {s x y : Fin (m + 1) → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin (m + 1), 0 < s i)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hclear : ∀ a b : Fin (m + 1), a ≠ 0 → b ≠ 0 → a ≠ b → thresh ≤ s 0 + s a + s b) :
    rightArm s x ∪ upperArm s y = Finset.univ.erase 0 ∧
      (∀ i ∈ rightArm s x, ∀ j ∈ rightArm s x, i ≠ j →
        IsXOverlap s x i j ∧ IsYDisjoint s y i j) ∧
      (∀ i ∈ upperArm s y, ∀ j ∈ upperArm s y, i ≠ j →
        IsYOverlap s y i j ∧ IsXDisjoint s x i j) ∧
      (rightArm s x ∩ upperArm s y).card ≤ 1 := by
  have hR := rightArm_chain_of_cornered hpack hL hs_pos hx0 hclear
  have hU := rightArm_chain_of_cornered hpack.swap_axes hL hs_pos hy0 hclear
  refine ⟨arms_cover_of_cornered hpack hs_pos hx0 hy0, hR, hU,
    Finset.card_le_one.mpr fun i hi j hj ↦ ?_⟩
  by_contra hij
  obtain ⟨hir, hiu⟩ := Finset.mem_inter.mp hi; obtain ⟨hjr, hju⟩ := Finset.mem_inter.mp hj
  exact isXOverlap_iff_not_isXDisjoint.mp (hR i hir j hjr hij).1 (hU i hiu j hju hij).2

/-- Reflecting `[0, L]^2` when `Q_0` already lies at one of the four corners `(0 | L - s 0,
0 | L - s 0)` places `Q_0` at `[0, s 0]^2` with zero relative square translation and establishes
the full corner-frame decomposition. -/
theorem exists_reflected_frame_of_corner {m : ℕ} {s x y : Fin (m + 1) → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin (m + 1), 0 < s i)
    (hx0 : x 0 = 0 ∨ x 0 = L - s 0) (hy0 : y 0 = 0 ∨ y 0 = L - s 0)
    (hclear : ∀ a b : Fin (m + 1), a ≠ 0 → b ≠ 0 → a ≠ b → thresh ≤ s 0 + s a + s b) :
    ∃ x' y' : Fin (m + 1) → ℝ,
      (x' = x ∨ x' = fun i ↦ L - x i - s i) ∧
      (y' = y ∨ y' = fun i ↦ L - y i - s i) ∧
      IsAxisParallelSquarePacking s L x' y' ∧
      x' 0 = 0 ∧ y' 0 = 0 ∧
      rightArm s x' ∪ upperArm s y' = Finset.univ.erase 0 ∧
      (∀ i ∈ rightArm s x', ∀ j ∈ rightArm s x', i ≠ j →
        IsXOverlap s x' i j ∧ IsYDisjoint s y' i j) ∧
      (∀ i ∈ upperArm s y', ∀ j ∈ upperArm s y', i ≠ j →
        IsYOverlap s y' i j ∧ IsXDisjoint s x' i j) ∧
      (rightArm s x' ∩ upperArm s y').card ≤ 1 := by
  obtain ⟨x', hx'_ch, hx'_0, hpack_x⟩ :
      ∃ x' : Fin (m + 1) → ℝ, (x' = x ∨ x' = fun i ↦ L - x i - s i) ∧ x' 0 = 0 ∧
        IsAxisParallelSquarePacking s L x' y := by
    rcases hx0 with hx0 | hxL
    · exact ⟨x, Or.inl rfl, hx0, hpack⟩
    · exact ⟨fun i ↦ L - x i - s i, Or.inr rfl, by linarith, hpack.reflect_x⟩
  obtain ⟨y', hy'_ch, hy'_0, hpack_xy⟩ :
      ∃ y' : Fin (m + 1) → ℝ, (y' = y ∨ y' = fun i ↦ L - y i - s i) ∧ y' 0 = 0 ∧
        IsAxisParallelSquarePacking s L x' y' := by
    rcases hy0 with hy0 | hyL
    · exact ⟨y, Or.inl rfl, hy0, hpack_x⟩
    · exact ⟨fun i ↦ L - y i - s i, Or.inr rfl, by linarith, hpack_x.reflect_y⟩
  exact ⟨x', y', hx'_ch, hy'_ch, hpack_xy, hx'_0, hy'_0,
    frame_of_already_cornered hpack_xy hL hs_pos hx'_0 hy'_0 hclear⟩

private lemma exists_wall_x_of_clearing {m : ℕ} {s x y : Fin (m + 1) → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin (m + 1), 0 < s i)
    (hclear : ∀ a b : Fin (m + 1), a ≠ 0 → b ≠ 0 → a ≠ b → thresh ≤ s 0 + s a + s b) :
    ∃ cx : ℝ, (cx = 0 ∨ cx = L - s 0) ∧
      IsAxisParallelSquarePacking s L (Function.update x 0 cx) y ∧
      ((x 0 = 0 ∨ x 0 = L - s 0) → cx = x 0) := by
  by_cases hcorner : x 0 = 0 ∨ x 0 = L - s 0
  · exact ⟨x 0, hcorner, by rwa [Function.update_eq_self], fun _ ↦ rfl⟩
  · by_cases hleft : ∃ a : Fin (m + 1), a ≠ 0 ∧ x a + s a ≤ x 0 ∧ IsYOverlap s y a 0
    · obtain ⟨a, ha0, hax, _⟩ := hleft
      refine ⟨L - s 0, Or.inr rfl, slide_x_to_top hpack 0 fun b hb0 _ hbx ↦ ?_,
        fun hc ↦ (hcorner hc).elim⟩
      refine isYDisjoint_of_not_isYOverlap fun _ ↦ ?_
      have hab : a ≠ b := fun heq ↦ by subst heq; linarith [hs_pos 0]
      exact not_triple_xDisjoint hpack hL ha0.symm hb0.symm hab
        (hs_pos 0) (hs_pos a) (hs_pos b) (hclear a b ha0 hb0 hab)
        (xDisj_right hax) (xDisj_left hbx) (xDisj_left (by linarith [hs_pos 0]))
    · exact ⟨0, Or.inl rfl, slide_x_to_zero hpack 0 fun a ha0 _ hax ↦
        isYDisjoint_of_not_isYOverlap fun hay ↦ hleft ⟨a, ha0, hax, hay⟩,
        fun hc ↦ (hcorner hc).elim⟩

/-- Fixed-other-squares prefix corner translation: given `m ≤ N` and a
packing of `Q_0, ..., Q_N` in `[0, L]^2` with `L < thresh` such that every triple in `{0, ..., m}`
containing `0` clears `thresh`, restricting to `Q_0, ..., Q_m` allows translating `Q_0` to a corner
`(cx, cy) ∈ {0, L - s 0}^2` while `Q_1, ..., Q_m` remain fixed (and leaving `x 0` or `y 0`
unchanged if it already lies at `0` or `L - s 0`). -/
theorem exists_corner_translation_of_prefix_clearing {N m : ℕ} (hm : m ≤ N)
    {s x y : Fin (N + 1) → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin (m + 1), 0 < s ⟨i.1, by omega⟩)
    (hclear : ∀ a b : Fin (m + 1), a ≠ 0 → b ≠ 0 → a ≠ b →
      thresh ≤ s 0 + s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩) :
    ∃ cx cy : ℝ,
      (cx = 0 ∨ cx = L - s 0) ∧
      (cy = 0 ∨ cy = L - s 0) ∧
      IsAxisParallelSquarePacking
        (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) L
        (Function.update (fun i : Fin (m + 1) ↦ x ⟨i.1, by omega⟩) 0 cx)
        (Function.update (fun i : Fin (m + 1) ↦ y ⟨i.1, by omega⟩) 0 cy) ∧
      ((x 0 = 0 ∨ x 0 = L - s 0) → cx = x 0) ∧
      ((y 0 = 0 ∨ y 0 = L - s 0) → cy = y 0) := by
  let f : Fin (m + 1) → Fin (N + 1) := fun i ↦ ⟨i.1, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using h)
  have hpack_sub := hpack.comp_injective hf
  obtain ⟨cx, hcx, hpack1, hcx_fix⟩ := exists_wall_x_of_clearing hpack_sub hL hs_pos hclear
  obtain ⟨cy, hcy, hpack2, hcy_fix⟩ :=
    exists_wall_x_of_clearing hpack1.swap_axes hL hs_pos hclear
  exact ⟨cx, cy, hcx, hcy, hpack2.swap_axes, hcx_fix, hcy_fix⟩

/-- Full corner-frame reduction: given `m ≤ N` and a packing of
`Q_0, ..., Q_N` in `[0, L]^2` with `L < thresh` such that every triple in `{0, ..., m}` containing
`0` clears `thresh`, restricting to the `(m + 1)`-prefix, translating `Q_0` to a corner with
`Q_1, ..., Q_m` fixed, and reflecting `[0, L]^2` yields a packing `(x', y')` of the `(m + 1)`-prefix
in `[0, L]^2` with `x' 0 = 0`, `y' 0 = 0`, and all corner-frame arm properties. -/
theorem exists_cornered_frame_of_clearing {N m : ℕ} (hm : m ≤ N)
    {s x y : Fin (N + 1) → ℝ} {L thresh : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hL : L < thresh)
    (hs_pos : ∀ i : Fin (m + 1), 0 < s ⟨i.1, by omega⟩)
    (hclear : ∀ a b : Fin (m + 1), a ≠ 0 → b ≠ 0 → a ≠ b →
      thresh ≤ s 0 + s ⟨a.1, by omega⟩ + s ⟨b.1, by omega⟩) :
    ∃ x' y' : Fin (m + 1) → ℝ,
      IsAxisParallelSquarePacking (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) L x' y' ∧
      x' 0 = 0 ∧ y' 0 = 0 ∧
      rightArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) x' ∪
        upperArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) y' = Finset.univ.erase 0 ∧
      (∀ i ∈ rightArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) x',
        ∀ j ∈ rightArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) x', i ≠ j →
          IsXOverlap (fun k : Fin (m + 1) ↦ s ⟨k.1, by omega⟩) x' i j ∧
            IsYDisjoint (fun k : Fin (m + 1) ↦ s ⟨k.1, by omega⟩) y' i j) ∧
      (∀ i ∈ upperArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) y',
        ∀ j ∈ upperArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) y', i ≠ j →
          IsYOverlap (fun k : Fin (m + 1) ↦ s ⟨k.1, by omega⟩) y' i j ∧
            IsXDisjoint (fun k : Fin (m + 1) ↦ s ⟨k.1, by omega⟩) x' i j) ∧
      (rightArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) x' ∩
        upperArm (fun i : Fin (m + 1) ↦ s ⟨i.1, by omega⟩) y').card ≤ 1 := by
  obtain ⟨cx, cy, hcx, hcy, hpack_c, _, _⟩ :=
    exists_corner_translation_of_prefix_clearing hm hpack hL hs_pos hclear
  have hcx' : Function.update (fun i : Fin (m + 1) ↦ x ⟨i.1, by omega⟩) 0 cx 0 = 0 ∨
      Function.update (fun i : Fin (m + 1) ↦ x ⟨i.1, by omega⟩) 0 cx 0 = L - s 0 := by
    simpa only [Function.update_self] using hcx
  have hcy' : Function.update (fun i : Fin (m + 1) ↦ y ⟨i.1, by omega⟩) 0 cy 0 = 0 ∨
      Function.update (fun i : Fin (m + 1) ↦ y ⟨i.1, by omega⟩) 0 cy 0 = L - s 0 := by
    simpa only [Function.update_self] using hcy
  obtain ⟨x', y', _, _, hpack', hx'0, hy'0, hframe⟩ :=
    exists_reflected_frame_of_corner hpack_c hL hs_pos hcx' hcy' hclear
  exact ⟨x', y', hpack', hx'0, hy'0, hframe⟩

end CornerFrame

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness for `windowpane_of_four_clearing` on `Fin 4`:
`v = (9, 8, 7, 6) ∈ strictDecPosCone 4` packs in `[0, 20]^2` with every 3-square sum at least
`21 > 20`, inducing fixed-point-free column and row involutions, whereas threshold `22` fails. -/
private theorem windowpane_four_witness :
    let v : Fin 4 → ℝ := ![9, 8, 7, 6]
    let x : Fin 4 → ℝ := ![3, 12, 0, 14]
    let y : Fin 4 → ℝ := ![3, 0, 12, 12]
    v ∈ strictDecPosCone 4 ∧
      IsAxisParallelSquarePacking v 20 x y ∧
      (∃ col row : Fin 4 → Fin 4,
        (∀ i, col (col i) = i ∧ col i ≠ i) ∧
        (∀ i, row (row i) = i ∧ row i ≠ i) ∧
        (∀ i, col i ≠ row i) ∧
        (∀ i, IsXOverlap v x i (col i)) ∧
        (∀ i, IsYOverlap v y i (row i))) ∧
      ¬ (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → 22 ≤ v a + v b + v c) := by
  intro v x y
  have hv_val : ∀ i : Fin 4, v i = (match i with | 0 => 9 | 1 => 8 | 2 => 7 | 3 => 6) :=
    fun i ↦ by fin_cases i <;> simp [v]
  have hx_val : ∀ i : Fin 4, x i = (match i with | 0 => 3 | 1 => 12 | 2 => 0 | 3 => 14) :=
    fun i ↦ by fin_cases i <;> simp [x]
  have hy_val : ∀ i : Fin 4, y i = (match i with | 0 => 3 | 1 => 0 | 2 => 12 | 3 => 12) :=
    fun i ↦ by fin_cases i <;> simp [y]
  have hv_strict : v ∈ strictDecPosCone 4 := by
    rw [mem_strictDecPosCone_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> norm_num
    · fin_cases i <;> norm_num [v]
  have hpack : IsAxisParallelSquarePacking v 20 x y := by
    rw [isAxisParallelSquarePacking_iff]
    refine ⟨by norm_num, fun i _ ↦ ?_, fun i j hij _ _ ↦ ?_⟩
    · simp only [hv_val, hx_val, hy_val]; fin_cases i <;> norm_num
    · fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [hv_val, hx_val, hy_val]
      all_goals first
        | exact absurd rfl hij
        | (left; linarith)
        | (right; left; linarith)
        | (right; right; left; linarith)
        | (right; right; right; linarith)
  have hclear21 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → 21 ≤ v a + v b + v c := by
    intro a b c hab hac hbc; simp only [hv_val]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | norm_num
  obtain ⟨col, row, hc1, hr1, hcr, hcov, hrov, _, _⟩ :=
    windowpane_of_four_clearing le_rfl hpack (by norm_num : (20 : ℝ) < 21)
      (fun i ↦ (mem_strictDecPosCone_iff.mp hv_strict).2 i) hclear21
  refine ⟨hv_strict, hpack, ⟨col, row, hc1, hr1, hcr, hcov, hrov⟩, fun h22 ↦ ?_⟩
  have hbad := h22 1 2 3 (by decide) (by decide) (by decide)
  norm_num [v] at hbad

/-- Concrete non-vacuity witness for `column_bound_optSquareSide` on `Fin 6`: for
`v = (20, 19, 15, 14, 13, 12) ∈ strictDecPosCone 6`, the column lower bound evaluates to
`44 > v 0 + v 1 = 39` and equals the exact optimal side `optSquareSide v = 44`. -/
private theorem column_bound_six_witness :
    let v : Fin 6 → ℝ := ![20, 19, 15, 14, 13, 12]
    v ∈ strictDecPosCone 6 ∧
      min (v 1 + v 3 + v 5) (v 1 + ∑ i : Fin 6 with 4 ≤ i.1, v i) = 44 ∧
      optSquareSide v = 44 := by
  intro v
  have hv_val : ∀ i : Fin 6,
      v i = (match i with | 0 => 20 | 1 => 19 | 2 => 15 | 3 => 14 | 4 => 13 | 5 => 12) :=
    fun i ↦ by fin_cases i <;> simp [v]
  have hv_strict : v ∈ strictDecPosCone 6 := by
    rw [mem_strictDecPosCone_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> norm_num
    · fin_cases i <;> norm_num [v]
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ 4 ≤ i.1) = {4, 5} := by
    ext i; fin_cases i <;> decide
  have hmin : min (v 1 + v 3 + v 5) (v 1 + ∑ i : Fin 6 with 4 ≤ i.1, v i) = 44 := by
    rw [hfilt, Finset.sum_pair (by decide)]; norm_num [v]
  have hlow := column_bound_optSquareSide (n := 6) le_rfl
    (strictDecPosCone_subset_decNonnegCone 6 hv_strict)
  have h1 : v ⟨1, by decide⟩ = v 1 := rfl
  have h3 : v ⟨3, by decide⟩ = v 3 := rfl
  have h5 : v ⟨6 - 1, by decide⟩ = v 5 := rfl
  rw [h1, h3, h5, hmin] at hlow
  let x : Fin 6 → ℝ := ![0, 25, 0, 15, 31, 32]
  let y : Fin 6 → ℝ := ![0, 0, 29, 30, 31, 19]
  have hx_val : ∀ i : Fin 6,
      x i = (match i with | 0 => 0 | 1 => 25 | 2 => 0 | 3 => 15 | 4 => 31 | 5 => 32) :=
    fun i ↦ by fin_cases i <;> simp [x]
  have hy_val : ∀ i : Fin 6,
      y i = (match i with | 0 => 0 | 1 => 0 | 2 => 29 | 3 => 30 | 4 => 31 | 5 => 19) :=
    fun i ↦ by fin_cases i <;> simp [y]
  have hpack : IsAxisParallelSquarePacking v 44 x y := by
    rw [isAxisParallelSquarePacking_iff]
    refine ⟨by norm_num, fun i _ ↦ ?_, fun i j hij _ _ ↦ ?_⟩
    · simp only [hv_val, hx_val, hy_val]; fin_cases i <;> norm_num
    · fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [hv_val, hx_val, hy_val]
      all_goals first
        | exact absurd rfl hij
        | (left; linarith)
        | (right; left; linarith)
        | (right; right; left; linarith)
        | (right; right; right; linarith)
  have hupp : optSquareSide v ≤ 44 :=
    optSquareSide_le_of_hasAxisParallelSquarePacking
      (hasAxisParallelSquarePacking_iff.mpr ⟨x, y, hpack⟩)
  exact ⟨hv_strict, hmin, le_antisymm hupp hlow⟩

end Witnesses

end PaperLib.EuclideanGeometry
