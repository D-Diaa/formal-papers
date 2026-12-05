module

public import PaperLib.Combinatorics.Young.DoubledPartition

/-!
# Durfee Squares, Frobenius Arm–Leg Coordinates, and Near-Balanced Young Diagrams

Foundational combinatorics of Durfee squares (`YoungDiagram.durfeeLen`), Frobenius arm and leg
sequences (`YoungDiagram.frobArm`, `YoungDiagram.frobLeg`), bijective Frobenius reconstruction of
Young diagrams (`YoungDiagram.ofFrobenius`, `YoungDiagram.equivFrobenius`), and near-balanced
Young diagrams (`YoungDiagram.IsNearBalanced`, `YoungDiagram.balancedHookCount`) following
Fischer–Konvalinka.

## Main declarations

- `YoungDiagram.durfeeLen`, `YoungDiagram.frobArm`, `YoungDiagram.frobLeg`: Durfee square side
  length and Frobenius arm/leg sequences `Fin μ.durfeeLen → ℕ`.
- `YoungDiagram.ofFrobenius`, `YoungDiagram.equivFrobenius`: bijective Frobenius reconstruction of
  Young diagrams, together with the cell-sum decomposition
  `YoungDiagram.card_eq_durfeeLen_add_sum_frobArm_add_frobLeg`.
- `YoungDiagram.IsNearBalanced`, `YoungDiagram.balancedHookCount`: near-balanced Young diagrams
  (`a_i = b_i ∨ a_i = b_i + 1`) and the balanced-hook count exponent identity
  `YoungDiagram.durfeeLen_add_sum_frobLeg_sub_frobArm_eq_balancedHookCount`.
-/

public section

namespace YoungDiagram

/-! ### Durfee square, Frobenius arm/leg notation, and near-balanced Young diagrams -/

/-- The Durfee square side length `durfeeLen μ` of a Young diagram `μ`, counting the diagonal cells
`(i, i) ∈ μ` (equivalently `i < μ.rowLen i`). -/
def durfeeLen (μ : YoungDiagram) : ℕ := (μ.cells.filter fun c ↦ c.1 = c.2).card

theorem durfeeLen_def (μ : YoungDiagram) :
    μ.durfeeLen = (μ.cells.filter fun c ↦ c.1 = c.2).card := (rfl)

/-- The diagonal indices of `μ` form the initial interval `Finset.range μ.durfeeLen`. -/
theorem filter_range_lt_rowLen_eq_range_durfeeLen (μ : YoungDiagram) {N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    (Finset.range N).filter (fun i ↦ i < μ.rowLen i) = Finset.range μ.durfeeLen := by
  let S := (Finset.range N).filter fun i ↦ i < μ.rowLen i
  have hcard : μ.durfeeLen = S.card := by
    rw [durfeeLen_def]
    refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) fun i hi ↦ ?_
    · rcases Finset.mem_filter.mp hc with ⟨hmem, heq⟩; rw [mem_cells] at hmem
      have hiN : c.1 < N := (lt_colLen_zero_of_mem hmem).trans_le hN
      have hcc : (c.1, c.1) ∈ μ := by rcases c with ⟨r, s⟩; dsimp at heq ⊢; subst heq; exact hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, mem_iff_lt_rowLen.mp hcc⟩
    · exact Prod.ext h ((Finset.mem_filter.mp hc₁).2.symm.trans
        (h.trans (Finset.mem_filter.mp hc₂).2))
    · exact ⟨(i, i), Finset.mem_filter.mpr
        ⟨(mem_cells (i, i)).mpr (mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hi).2), rfl⟩, rfl⟩
  rw [hcard]
  refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by rw [Finset.card_range])
  rw [Finset.mem_range]; by_contra hge
  have hsub : Finset.range (i + 1) ⊆ S := fun k hk ↦ by
    have hki := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases Finset.mem_filter.mp hi with ⟨hiN, hir⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hki.trans_lt (Finset.mem_range.mp hiN)),
      hki.trans_lt (hir.trans_le (μ.rowLen_anti k i hki))⟩
  have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega

/-- A diagonal cell `(i, i)` lies in `μ` if and only if `i < μ.durfeeLen`. -/
@[simp, grind =] theorem diag_mem_iff_lt_durfeeLen {μ : YoungDiagram} {i : ℕ} :
    (i, i) ∈ μ ↔ i < μ.durfeeLen := by
  have hmem := Finset.ext_iff.mp
    (μ.filter_range_lt_rowLen_eq_range_durfeeLen (N := max (μ.colLen 0) (i + 1))
      (le_max_left _ _)) i
  simp only [Finset.mem_filter, Finset.mem_range] at hmem; rw [mem_iff_lt_rowLen, ← hmem]
  exact ⟨fun hi ↦ ⟨lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _), hi⟩, And.right⟩

/-- Row-length characterization of `durfeeLen`: `i < μ.durfeeLen ↔ i < μ.rowLen i`. -/
theorem lt_durfeeLen_iff_lt_rowLen {μ : YoungDiagram} {i : ℕ} :
    i < μ.durfeeLen ↔ i < μ.rowLen i := by rw [← diag_mem_iff_lt_durfeeLen, mem_iff_lt_rowLen]

/-- Column-length characterization of `durfeeLen`: `i < μ.durfeeLen ↔ i < μ.colLen i`. -/
theorem lt_durfeeLen_iff_lt_colLen {μ : YoungDiagram} {i : ℕ} :
    i < μ.durfeeLen ↔ i < μ.colLen i := by rw [← diag_mem_iff_lt_durfeeLen, mem_iff_lt_colLen]

@[simp] theorem durfeeLen_bot : (⊥ : YoungDiagram).durfeeLen = 0 := by
  rw [durfeeLen_def, cells_bot, Finset.filter_empty, Finset.card_empty]

@[simp] theorem durfeeLen_eq_zero_iff {μ : YoungDiagram} : μ.durfeeLen = 0 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ durfeeLen_bot⟩
  ext ⟨i, j⟩; refine ⟨fun hmem ↦ ?_, fun hmem ↦ absurd hmem (notMem_bot _)⟩
  have := diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hmem); omega

@[simp] theorem durfeeLen_transpose (μ : YoungDiagram) : μ.transpose.durfeeLen = μ.durfeeLen := by
  have hle : ∀ ν : YoungDiagram, ν.transpose.durfeeLen ≤ ν.durfeeLen := fun ν ↦ by
    by_contra h; push Not at h
    have hmem : (ν.durfeeLen, ν.durfeeLen) ∈ ν.transpose := diag_mem_iff_lt_durfeeLen.mpr h
    rw [mem_transpose] at hmem; have := diag_mem_iff_lt_durfeeLen.mp hmem; omega
  exact le_antisymm (hle μ) (by simpa using hle μ.transpose)

theorem durfeeLen_le_rowLen_zero (μ : YoungDiagram) : μ.durfeeLen ≤ μ.rowLen 0 := by
  rcases Nat.eq_zero_or_pos μ.durfeeLen with h0 | hpos; · omega
  have hlt := lt_durfeeLen_iff_lt_rowLen.mp (Nat.sub_lt hpos Nat.one_pos)
  have := μ.rowLen_anti 0 (μ.durfeeLen - 1) (Nat.zero_le _); omega

theorem durfeeLen_le_colLen_zero (μ : YoungDiagram) : μ.durfeeLen ≤ μ.colLen 0 := by
  simpa using μ.transpose.durfeeLen_le_rowLen_zero

theorem durfeeLen_mono {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.durfeeLen ≤ ν.durfeeLen := by
  rcases Nat.eq_zero_or_pos μ.durfeeLen with h0 | hpos; · omega
  have := diag_mem_iff_lt_durfeeLen.mp
    (h (diag_mem_iff_lt_durfeeLen.mpr (Nat.sub_lt hpos Nat.one_pos))); omega

/-- The `i`-th Frobenius arm length `a_i(μ) = μ.rowLen i - (i + 1)` for `i : Fin μ.durfeeLen`. -/
def frobArm (μ : YoungDiagram) (i : Fin μ.durfeeLen) : ℕ := μ.rowLen i.val - (i.val + 1)

theorem frobArm_def (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobArm i = μ.rowLen i.val - (i.val + 1) := (rfl)

@[simp, grind =] theorem frobArm_apply (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobArm i = μ.rowLen i.val - (i.val + 1) := (rfl)

/-- The `i`-th Frobenius leg length `b_i(μ) = μ.colLen i - (i + 1)` for `i : Fin μ.durfeeLen`. -/
def frobLeg (μ : YoungDiagram) (i : Fin μ.durfeeLen) : ℕ := μ.colLen i.val - (i.val + 1)

theorem frobLeg_def (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobLeg i = μ.colLen i.val - (i.val + 1) := (rfl)

@[simp, grind =] theorem frobLeg_apply (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobLeg i = μ.colLen i.val - (i.val + 1) := (rfl)

theorem frobArm_add_succ (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobArm i + (i.val + 1) = μ.rowLen i.val := by
  have := lt_durfeeLen_iff_lt_rowLen.mp i.isLt; rw [frobArm_def]; omega

theorem frobLeg_add_succ (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobLeg i + (i.val + 1) = μ.colLen i.val := by
  have := lt_durfeeLen_iff_lt_colLen.mp i.isLt; rw [frobLeg_def]; omega

theorem strictAnti_frobArm (μ : YoungDiagram) : StrictAnti μ.frobArm := fun i j hij ↦ by
  have hle := μ.rowLen_anti i.val j.val (show i.val < j.val from hij).le
  have := μ.frobArm_add_succ i; have := μ.frobArm_add_succ j; omega

theorem strictAnti_frobLeg (μ : YoungDiagram) : StrictAnti μ.frobLeg := fun i j hij ↦ by
  have hle := μ.colLen_anti i.val j.val (show i.val < j.val from hij).le
  have := μ.frobLeg_add_succ i; have := μ.frobLeg_add_succ j; omega

theorem frobArm_transpose (μ : YoungDiagram) (i : Fin μ.transpose.durfeeLen) :
    μ.transpose.frobArm i = μ.frobLeg (i.cast (durfeeLen_transpose μ)) := by simp

theorem frobLeg_transpose (μ : YoungDiagram) (i : Fin μ.transpose.durfeeLen) :
    μ.transpose.frobLeg i = μ.frobArm (i.cast (durfeeLen_transpose μ)) := by simp

/-- Cell-count decomposition of `μ` into its Durfee cells, Frobenius arms, and Frobenius legs:
`μ.card = μ.durfeeLen + ∑ i, (μ.frobArm i + μ.frobLeg i)`. -/
theorem card_eq_durfeeLen_add_sum_frobArm_add_frobLeg (μ : YoungDiagram) :
    μ.card = μ.durfeeLen + ∑ i : Fin μ.durfeeLen, (μ.frobArm i + μ.frobLeg i) := by
  let Above := μ.cells.filter fun c ↦ c.1 ≤ c.2
  let Below := μ.cells.filter fun c ↦ c.2 < c.1
  have hunion : Above ∪ Below = μ.cells := by
    ext c; simp only [Above, Below, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hc ↦ (le_or_gt c.1 c.2).imp (⟨hc, ·⟩) (⟨hc, ·⟩)⟩
  have hdisj : Disjoint Above Below := Finset.disjoint_left.mpr fun c ha hb ↦
    not_lt_of_ge (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hAbove : Above.card = ∑ i : Fin μ.durfeeLen, (μ.frobArm i + 1) := by
    have hmaps : ∀ c ∈ Above, c.1 ∈ Finset.range μ.durfeeLen := fun c hc ↦ by
      rcases Finset.mem_filter.mp hc with ⟨hmem, hle⟩; rw [mem_cells] at hmem
      exact Finset.mem_range.mpr (diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem le_rfl hle hmem))
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfib : (Above.filter fun c ↦ c.1 = i.val) =
        (Finset.Ico i.val (μ.rowLen i.val)).image (fun j ↦ (i.val, j)) := by
      ext ⟨r, s⟩; simp only [Above, Finset.mem_filter, mem_cells, mem_iff_lt_rowLen,
        Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hrs, hle⟩, hr⟩ ↦ ⟨s, ⟨hr ▸ hle, hr ▸ hrs⟩, hr.symm, rfl⟩,
        fun ⟨j, ⟨hij, hjr⟩, hr, hs⟩ ↦ ⟨⟨hr ▸ hs ▸ hjr, hr ▸ hs ▸ hij⟩, hr.symm⟩⟩
    rw [hfib, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico]
    have := μ.frobArm_add_succ i; omega
  have hBelow : Below.card = ∑ i : Fin μ.durfeeLen, μ.frobLeg i := by
    have hmaps : ∀ c ∈ Below, c.2 ∈ Finset.range μ.durfeeLen := fun c hc ↦ by
      rcases Finset.mem_filter.mp hc with ⟨hmem, hlt⟩; rw [mem_cells] at hmem
      exact Finset.mem_range.mpr (diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem hlt.le le_rfl hmem))
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfib : (Below.filter fun c ↦ c.2 = j.val) =
        (Finset.Ico (j.val + 1) (μ.colLen j.val)).image (fun i ↦ (i, j.val)) := by
      ext ⟨r, s⟩; simp only [Below, Finset.mem_filter, mem_cells, mem_iff_lt_colLen,
        Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hrs, hlt⟩, hs⟩ ↦ ⟨r, ⟨hs ▸ hlt, hs ▸ hrs⟩, rfl, hs.symm⟩,
        fun ⟨i, ⟨hji, hic⟩, hr, hs⟩ ↦ ⟨⟨hr ▸ hs ▸ hic, hr ▸ hs ▸ hji⟩, hs.symm⟩⟩
    rw [hfib, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Ico]
    have := μ.frobLeg_add_succ j; omega
  rw [YoungDiagram.card, ← hunion, Finset.card_union_of_disjoint hdisj, hAbove, hBelow,
    ← Finset.sum_add_distrib]
  have h1 : ∑ i : Fin μ.durfeeLen, (μ.frobArm i + 1 + μ.frobLeg i) =
      (∑ _i : Fin μ.durfeeLen, 1) + ∑ i : Fin μ.durfeeLen, (μ.frobArm i + μ.frobLeg i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by omega
  rw [h1, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

private theorem strictAnti_add_val_le {l : ℕ} {f : Fin l → ℕ} (hf : StrictAnti f)
    {u v : Fin l} (huv : u.val ≤ v.val) : f v + v.val ≤ f u + u.val := by
  rcases eq_or_lt_of_le huv with heq | hlt; · exact Fin.ext heq ▸ le_rfl
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hstep : ∀ m : ℕ, (hm : u.val + m < l) → f ⟨u.val + m, hm⟩ + (u.val + m) ≤ f u + u.val := by
    intro m; induction m with
    | zero =>
      intro hm; rw [show (⟨u.val + 0, hm⟩ : Fin l) = u from Fin.ext (Nat.add_zero u.val)]; omega
    | succ m ih =>
      intro hm; have hm' : u.val + m < l := by omega
      have hfa := hf (show (⟨u.val + m, hm'⟩ : Fin l) < ⟨u.val + (m + 1), hm⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      have hih := ih hm'; omega
  have hv_eq : v = ⟨u.val + (d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hv_eq]; have := hstep (d + 1) (by omega); omega

private theorem strictAnti_ge_sub {l : ℕ} {f : Fin l → ℕ} (hf : StrictAnti f) (u : Fin l) :
    l - 1 - u.val ≤ f u := by
  have hle := strictAnti_add_val_le hf (u := u)
    (v := ⟨l - 1, Nat.sub_lt (Nat.zero_lt_of_lt u.isLt) Nat.one_pos⟩) (Nat.le_sub_one_of_lt u.isLt)
  dsimp at hle; omega

/-- Reconstructed cell finset from Durfee size `l` and Frobenius arm/leg sequences
`a, b : Fin l → ℕ`. -/
def frobCells {l : ℕ} (a b : Fin l → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun k : Fin l ↦
    ((Finset.Ico k.val (a k + k.val + 1)).image fun j ↦ (k.val, j)) ∪
      ((Finset.Ico (k.val + 1) (b k + k.val + 1)).image fun i ↦ (i, k.val))

theorem mem_frobCells_iff {l : ℕ} {a b : Fin l → ℕ} {i j : ℕ} :
    (i, j) ∈ frobCells a b ↔
      (if i ≤ j then ∃ hi : i < l, j < a ⟨i, hi⟩ + i + 1
       else ∃ hj : j < l, i < b ⟨j, hj⟩ + j + 1) := by
  simp only [frobCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  split_ifs with hij
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ⟨⟨i, hi⟩, Or.inl ⟨j, ⟨hij, hj⟩, rfl, rfl⟩⟩⟩
    rcases hk with ⟨j', ⟨_, hja⟩, rfl, rfl⟩ | ⟨i', ⟨hki, _⟩, rfl, rfl⟩
    · exact ⟨k.isLt, hja⟩
    · omega
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hj, hi⟩ ↦
      ⟨⟨j, hj⟩, Or.inr ⟨i, ⟨by dsimp; omega, by simpa using hi⟩, rfl, rfl⟩⟩⟩
    rcases hk with ⟨j', ⟨hkj, _⟩, rfl, rfl⟩ | ⟨i', ⟨_, hib⟩, rfl, rfl⟩
    · omega
    · exact ⟨k.isLt, hib⟩

/-- Reconstruction of a Young diagram from its Frobenius notation
`(a_0, …, a_{l-1} | b_0, …, b_{l-1})` for strictly decreasing sequences `a, b : Fin l → ℕ`. -/
def ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a) (hb : StrictAnti b) :
    YoungDiagram where
  cells := frobCells a b
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hmem
    rw [Finset.mem_coe, mem_frobCells_iff] at hmem ⊢
    split_ifs at hmem with h₂ <;> split_ifs with h₁
    · rcases hmem with ⟨hi₂, hj₂⟩; have hi₁ : i₁ < l := hi.trans_lt hi₂
      have hle := strictAnti_add_val_le ha (u := ⟨i₁, hi₁⟩) (v := ⟨i₂, hi₂⟩) hi
      dsimp at hle; exact ⟨hi₁, by omega⟩
    · rcases hmem with ⟨hi₂, _⟩; have hj₁ : j₁ < l := (not_le.mp h₁).trans (hi.trans_lt hi₂)
      have hge := strictAnti_ge_sub hb ⟨j₁, hj₁⟩; dsimp at hge; exact ⟨hj₁, by omega⟩
    · rcases hmem with ⟨hj₂, _⟩; have hi₁ : i₁ < l := h₁.trans_lt (hj.trans_lt hj₂)
      have hge := strictAnti_ge_sub ha ⟨i₁, hi₁⟩; dsimp at hge; exact ⟨hi₁, by omega⟩
    · rcases hmem with ⟨hj₂, hi₂⟩; have hj₁ : j₁ < l := hj.trans_lt hj₂
      have hle := strictAnti_add_val_le hb (u := ⟨j₁, hj₁⟩) (v := ⟨j₂, hj₂⟩) hj
      dsimp at hle; exact ⟨hj₁, by omega⟩

theorem mem_ofFrobenius_iff {l : ℕ} {a b : Fin l → ℕ} {ha : StrictAnti a} {hb : StrictAnti b}
    {i j : ℕ} :
    (i, j) ∈ ofFrobenius a b ha hb ↔
      (if i ≤ j then ∃ hi : i < l, j < a ⟨i, hi⟩ + i + 1
       else ∃ hj : j < l, i < b ⟨j, hj⟩ + j + 1) := mem_frobCells_iff

@[simp] theorem durfeeLen_ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) : (ofFrobenius a b ha hb).durfeeLen = l := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hmem := (mem_ofFrobenius_iff.mp (diag_mem_iff_lt_durfeeLen.mpr hgt))
    rw [ite_eq_left le_rfl] at hmem; rcases hmem with ⟨hl, _⟩; omega
  · rcases Nat.eq_zero_or_pos l with rfl | hpos; · exact Nat.zero_le _
    have hmem : (l - 1, l - 1) ∈ ofFrobenius a b ha hb := by
      rw [mem_ofFrobenius_iff, ite_eq_left le_rfl]; exact ⟨Nat.sub_lt hpos Nat.one_pos, by omega⟩
    have := diag_mem_iff_lt_durfeeLen.mp hmem; omega

@[simp] theorem rowLen_ofFrobenius_of_lt {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (i : Fin l) :
    (ofFrobenius a b ha hb).rowLen i.val = a i + i.val + 1 := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hmem := mem_ofFrobenius_iff.mp (mem_iff_lt_rowLen.mpr hgt)
    rw [ite_eq_left (by omega)] at hmem; rcases hmem with ⟨hi, hj⟩
    rw [show (⟨i.val, hi⟩ : Fin l) = i from Fin.ext rfl] at hj; omega
  · refine le_rowLen_of_forall_mem fun j hj ↦ ?_; rw [mem_ofFrobenius_iff]; split_ifs with hij
    · exact ⟨i.isLt, by simpa only [Fin.eta] using hj⟩
    · have hjl : j < l := (not_le.mp hij).trans i.isLt
      have hge := strictAnti_ge_sub hb ⟨j, hjl⟩; dsimp at hge; exact ⟨hjl, by omega⟩

@[simp] theorem colLen_ofFrobenius_of_lt {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (j : Fin l) :
    (ofFrobenius a b ha hb).colLen j.val = b j + j.val + 1 := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hmem := mem_ofFrobenius_iff.mp (mem_iff_lt_colLen.mpr hgt)
    split_ifs at hmem with hij; · omega
    rcases hmem with ⟨hj, hi⟩; rw [show (⟨j.val, hj⟩ : Fin l) = j from Fin.ext rfl] at hi; omega
  · by_contra hlt; push Not at hlt
    have hmem : (b j + j.val, j.val) ∈ ofFrobenius a b ha hb := by
      rw [mem_ofFrobenius_iff]; split_ifs with hij
      · have hb0 : b j = 0 := by omega
        exact ⟨by simp [hb0, j.isLt], by simp [hb0]⟩
      · exact ⟨j.isLt, by simp only [Fin.eta]; omega⟩
    have := mem_iff_lt_colLen.mp hmem; omega

@[simp] theorem ofFrobenius_frobArm_frobLeg (μ : YoungDiagram) :
    ofFrobenius μ.frobArm μ.frobLeg μ.strictAnti_frobArm μ.strictAnti_frobLeg = μ := by
  ext ⟨i, j⟩; rw [mem_cells, mem_cells, mem_ofFrobenius_iff]; split_ifs with hij
  · refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · rw [frobArm_apply] at hj; dsimp at hj
      have := lt_durfeeLen_iff_lt_rowLen.mp hi; exact mem_iff_lt_rowLen.mpr (by omega)
    · have hi : i < μ.durfeeLen := diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem le_rfl hij hmem)
      have hj := mem_iff_lt_rowLen.mp hmem; have hfa := μ.frobArm_add_succ ⟨i, hi⟩
      dsimp at hfa; exact ⟨hi, by omega⟩
  · refine ⟨fun ⟨hj, hi⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · rw [frobLeg_apply] at hi; dsimp at hi
      have := lt_durfeeLen_iff_lt_colLen.mp hj; exact mem_iff_lt_colLen.mpr (by omega)
    · have hj : j < μ.durfeeLen :=
        diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem (not_le.mp hij).le le_rfl hmem)
      have hi := mem_iff_lt_colLen.mp hmem; have hfl := μ.frobLeg_add_succ ⟨j, hj⟩
      dsimp at hfl; exact ⟨hj, by omega⟩

theorem frobArm_ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (i : Fin (ofFrobenius a b ha hb).durfeeLen) :
    (ofFrobenius a b ha hb).frobArm i = a (i.cast (durfeeLen_ofFrobenius a b ha hb)) := by
  rw [frobArm_apply]
  have hr := rowLen_ofFrobenius_of_lt a b ha hb (i.cast (durfeeLen_ofFrobenius a b ha hb))
  rw [Fin.val_cast] at hr; omega

theorem frobLeg_ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (j : Fin (ofFrobenius a b ha hb).durfeeLen) :
    (ofFrobenius a b ha hb).frobLeg j = b (j.cast (durfeeLen_ofFrobenius a b ha hb)) := by
  rw [frobLeg_apply]
  have hc := colLen_ofFrobenius_of_lt a b ha hb (j.cast (durfeeLen_ofFrobenius a b ha hb))
  rw [Fin.val_cast] at hc; omega

private theorem ofFrobenius_right_invAux {l d : ℕ} (a b : Fin l → ℕ)
    (arm leg : Fin d → ℕ) (ha : StrictAnti a) (hb : StrictAnti b)
    (harm_anti : StrictAnti arm) (hleg_anti : StrictAnti leg)
    (hd : d = l) (harm : ∀ i : Fin d, arm i = a (i.cast hd))
    (hleg : ∀ j : Fin d, leg j = b (j.cast hd)) :
    (⟨d, ⟨(arm, leg), harm_anti, hleg_anti⟩⟩ :
      Σ k : ℕ, {p : (Fin k → ℕ) × (Fin k → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}) =
    ⟨l, ⟨(a, b), ha, hb⟩⟩ := by
  subst hd
  exact congrArg (Sigma.mk d) (Subtype.ext (Prod.ext
    (funext fun i ↦ by simpa using harm i) (funext fun j ↦ by simpa using hleg j)))

/-- Canonical bijection between Young diagrams and Frobenius arm/leg data
`Σ l : ℕ, {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}`. -/
def equivFrobenius :
    YoungDiagram ≃ Σ l : ℕ, {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2} where
  toFun μ := ⟨μ.durfeeLen, ⟨(μ.frobArm, μ.frobLeg), μ.strictAnti_frobArm, μ.strictAnti_frobLeg⟩⟩
  invFun x := ofFrobenius x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
  left_inv := ofFrobenius_frobArm_frobLeg
  right_inv := fun ⟨_, ⟨⟨a, b⟩, ha, hb⟩⟩ ↦
    ofFrobenius_right_invAux a b (ofFrobenius a b ha hb).frobArm (ofFrobenius a b ha hb).frobLeg
      ha hb (ofFrobenius a b ha hb).strictAnti_frobArm (ofFrobenius a b ha hb).strictAnti_frobLeg
      (durfeeLen_ofFrobenius a b ha hb)
      (frobArm_ofFrobenius a b ha hb) (frobLeg_ofFrobenius a b ha hb)

@[simp] theorem equivFrobenius_fst (μ : YoungDiagram) : (equivFrobenius μ).1 = μ.durfeeLen := by
  rfl

@[simp] theorem equivFrobenius_symm_apply
    (x : Σ l : ℕ, {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}) :
    equivFrobenius.symm x = ofFrobenius x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by rfl

/-- A Young diagram `μ` is **near-balanced** (Fischer–Konvalinka) if for every diagonal cell
`i : Fin μ.durfeeLen`, its Frobenius arm `a_i` equals either `b_i` or `b_i + 1`. -/
def IsNearBalanced (μ : YoungDiagram) : Prop :=
  ∀ i : Fin μ.durfeeLen, μ.frobArm i = μ.frobLeg i ∨ μ.frobArm i = μ.frobLeg i + 1

@[simp, grind =] theorem isNearBalanced_iff {μ : YoungDiagram} :
    μ.IsNearBalanced ↔
      ∀ i : Fin μ.durfeeLen, μ.frobArm i = μ.frobLeg i ∨ μ.frobArm i = μ.frobLeg i + 1 := Iff.rfl

/-- Row/column length characterization of `IsNearBalanced` across diagonal cells `(i, i) ∈ μ`. -/
theorem isNearBalanced_iff_rowLen_colLen {μ : YoungDiagram} :
    μ.IsNearBalanced ↔
      ∀ i : ℕ, (i, i) ∈ μ → μ.rowLen i = μ.colLen i ∨ μ.rowLen i = μ.colLen i + 1 := by
  rw [isNearBalanced_iff]; refine ⟨fun h i hmem ↦ ?_, fun h i ↦ ?_⟩
  · have hi : i < μ.durfeeLen := diag_mem_iff_lt_durfeeLen.mp hmem
    have ha := μ.frobArm_add_succ ⟨i, hi⟩; have hb := μ.frobLeg_add_succ ⟨i, hi⟩
    dsimp at ha hb; rcases h ⟨i, hi⟩ with heq | heq <;> omega
  · have ha := μ.frobArm_add_succ i; have hb := μ.frobLeg_add_succ i
    rcases h i.val (diag_mem_iff_lt_durfeeLen.mpr i.isLt) with heq | heq <;> omega

/-- Constructive decidability of `YoungDiagram.IsNearBalanced`. -/
instance instDecidableIsNearBalanced (μ : YoungDiagram) : Decidable μ.IsNearBalanced :=
  decidable_of_iff _ isNearBalanced_iff.symm

/-- The empty Young diagram is near-balanced. -/
theorem isNearBalanced_bot : (⊥ : YoungDiagram).IsNearBalanced := fun i ↦
  Fin.elim0 (durfeeLen_bot ▸ i)

/-- Every self-conjugate Young diagram (`μ.transpose = μ`) is near-balanced. -/
theorem isNearBalanced_of_transpose_eq {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    μ.IsNearBalanced := fun i ↦ Or.inl <| by
  rw [frobArm_apply, frobLeg_apply]
  have hcol : μ.colLen i.val = μ.rowLen i.val := by
    simpa [rowLen_transpose] using congrArg (fun ν : YoungDiagram ↦ ν.rowLen i.val) hμ
  rw [hcol]

/-- The number of diagonal cells `i : Fin μ.durfeeLen` of `μ` having a balanced hook
(`μ.frobArm i = μ.frobLeg i`). -/
def balancedHookCount (μ : YoungDiagram) : ℕ :=
  (Finset.univ.filter fun i : Fin μ.durfeeLen ↦ μ.frobArm i = μ.frobLeg i).card

theorem balancedHookCount_def (μ : YoungDiagram) :
    μ.balancedHookCount =
      (Finset.univ.filter fun i : Fin μ.durfeeLen ↦ μ.frobArm i = μ.frobLeg i).card := (rfl)

@[simp] theorem balancedHookCount_bot : (⊥ : YoungDiagram).balancedHookCount = 0 := by
  rw [balancedHookCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i ↦ Fin.elim0 (durfeeLen_bot ▸ i)

theorem balancedHookCount_le_durfeeLen (μ : YoungDiagram) :
    μ.balancedHookCount ≤ μ.durfeeLen :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin μ.durfeeLen)

/-- For a near-balanced Young diagram `μ`, the Fischer–Konvalinka Frobenius weight exponent
`l + ∑_{i=0}^{l-1} (b_i - a_i)` in `ℤ` equals `μ.balancedHookCount`. -/
theorem durfeeLen_add_sum_frobLeg_sub_frobArm_eq_balancedHookCount {μ : YoungDiagram}
    (hμ : μ.IsNearBalanced) :
    (μ.durfeeLen : ℤ) + ∑ i : Fin μ.durfeeLen, ((μ.frobLeg i : ℤ) - (μ.frobArm i : ℤ)) =
      (μ.balancedHookCount : ℤ) := by
  have hl : (μ.durfeeLen : ℤ) = ∑ _i : Fin μ.durfeeLen, (1 : ℤ) := by simp
  rw [hl, ← Finset.sum_add_distrib, balancedHookCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hμ i with heq | heq
  · rw [ite_eq_left heq, heq]; simp
  · rw [ite_eq_right (by omega : μ.frobArm i ≠ μ.frobLeg i), heq]; push_cast; ring

/-- Positive non-vacuity witness for `IsNearBalanced`: the partition `(3, 2)` has Durfee size `2`,
Frobenius arms `(2, 0)`, Frobenius legs `(1, 0)`, is near-balanced (and not self-conjugate), and
has `balancedHookCount = 1`. -/
theorem exists_isNearBalanced :
    ∃ μ : YoungDiagram, μ ≠ ⊥ ∧ μ.transpose ≠ μ ∧ μ.IsNearBalanced ∧ μ.durfeeLen = 2 ∧
      μ.balancedHookCount = 1 := by
  let a : Fin 2 → ℕ := ![2, 0]; let b : Fin 2 → ℕ := ![1, 0]
  have ha : StrictAnti a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hb : StrictAnti b := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have hr0 : (ofFrobenius a b ha hb).rowLen 0 = 3 := rowLen_ofFrobenius_of_lt a b ha hb 0
  have hc0 : (ofFrobenius a b ha hb).colLen 0 = 2 := colLen_ofFrobenius_of_lt a b ha hb 0
  refine ⟨ofFrobenius a b ha hb, fun hbot ↦ by rw [hbot, rowLen_bot] at hr0; omega,
    fun htr ↦ by
      have := congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) htr
      rw [rowLen_transpose, hc0, hr0] at this; omega,
    fun i ↦ ?_, durfeeLen_ofFrobenius a b ha hb, ?_⟩
  · rw [frobArm_ofFrobenius, frobLeg_ofFrobenius]
    rcases i.cast (durfeeLen_ofFrobenius a b ha hb) with ⟨_ | _ | k, hk⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
    · omega
  · rw [balancedHookCount_def]
    let hd := durfeeLen_ofFrobenius a b ha hb
    have hbij :
        (Finset.univ.filter fun i : Fin (ofFrobenius a b ha hb).durfeeLen ↦
          (ofFrobenius a b ha hb).frobArm i = (ofFrobenius a b ha hb).frobLeg i).card =
        (Finset.univ.filter fun j : Fin 2 ↦ a j = b j).card :=
      Finset.card_bij (fun i _ ↦ i.cast hd)
        (fun i hi ↦ by
          rcases Finset.mem_filter.mp hi with ⟨_, heq⟩
          rw [frobArm_ofFrobenius, frobLeg_ofFrobenius] at heq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        (fun _ _ _ _ h ↦ (Fin.cast_injective hd) h)
        fun j hj ↦ ⟨j.cast hd.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
    rw [hbij]; decide

/-- Negative non-vacuity witness for `IsNearBalanced`: the `1 × 3` single-row Young diagram `(3)`
has Frobenius arm `2` and leg `0`, hence is not near-balanced. -/
theorem exists_not_isNearBalanced : ∃ μ : YoungDiagram, ¬ μ.IsNearBalanced := by
  let a : Fin 1 → ℕ := ![2]; let b : Fin 1 → ℕ := ![0]
  have ha : StrictAnti a := Subsingleton.strictAnti _
  have hb : StrictAnti b := Subsingleton.strictAnti _
  refine ⟨ofFrobenius a b ha hb, fun hnb ↦ ?_⟩
  have h := hnb ((0 : Fin 1).cast (durfeeLen_ofFrobenius a b ha hb).symm)
  simp only [frobArm_ofFrobenius, frobLeg_ofFrobenius, Fin.cast_cast, Fin.cast_eq_self] at h
  dsimp [a, b] at h; omega

end YoungDiagram


end
