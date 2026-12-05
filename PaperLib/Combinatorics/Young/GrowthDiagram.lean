module

public import TauCeti.Combinatorics.Young.Addable

/-!
# Growth Diagrams, Fomin's Local Rules, and Boundary Bijection

This module develops Fomin's growth diagrams on left-justified, bottom-justified, hole-free cell
arrangements `C : YoungDiagram` (where `(r, c) ∈ C` indexes row `r` from the bottom and column
`c` from the left):

1. **Cell arrangements, corners, and top-right boundary (`YoungDiagram.IsGridVertex`,
   `YoungDiagram.boundaryStep`, `YoungDiagram.boundaryWalk`)**: characterization of grid vertices
   of `C`, the injective top-right boundary walk from `(C.colLen 0, 0)` to `(0, C.rowLen 0)`,
   and exact indexing of boundary vertices.
2. **Rook fillings and growth-diagram axioms (`YoungDiagram.RookFilling`,
   `YoungDiagram.IsStepCover`, `YoungDiagram.IsGrowthC1`, `YoungDiagram.IsGrowthC2`,
   `YoungDiagram.IsBoundaryEmpty`)**: non-attacking placements of crosses on `C` (at most one
   cross per row and per column) and the growth-diagram conditions **(C1)** and **(C2)**.
3. **Forward and backward local rules (`YoungDiagram.forwardCell`, `YoungDiagram.backwardCell`)**:
   computable implementation of Fomin's forward local rules **(F1)–(F6)** and backward local rules
   **(B1)–(B6)**, together with their exact square-level bijection and cardinality identities.
4. **Fomin's boundary bijection (`YoungDiagram.IsBoundaryLabeling`,
   `YoungDiagram.rookFillingEquivBoundary`)**: construction of the forward and backward growth
   diagrams (`YoungDiagram.forwardCorner`, `YoungDiagram.backwardCorner`), verification of **(C1)**
   and **(C2)**, the canonical bijection between rook fillings of `C` and valid top-right boundary
   labelings `(⊥ = λ⁰, λ¹, …, λᵏ = ⊥)`, and the strict-step characterizations in terms of crosses
   in the corresponding columns and rows (Theorem 1).
5. **Concrete witnesses**: Krattenthaler's Figure 2 example on `[5, 3, 3, 2, 2, 1]` and nontrivial
   `2 × 2` rook-filling separation witnesses.

## Main declarations

- `YoungDiagram.IsStepCover`, `YoungDiagram.IsGridVertex`, `YoungDiagram.boundaryStep`,
  `YoungDiagram.boundaryWalk`, `YoungDiagram.boundaryIdx_lt`: step covers, cell-arrangement
  corners, and top-right boundary walk.
- `YoungDiagram.RookFilling`, `YoungDiagram.IsBoundaryEmpty`, `YoungDiagram.IsGrowthC1`,
  `YoungDiagram.IsGrowthC2`: rook fillings and growth-diagram axioms **(C1)**–**(C2)**.
- `YoungDiagram.forwardCell`, `YoungDiagram.backwardCell`: forward local rules **(F1)–(F6)** and
  backward local rules **(B1)–(B6)**.
- `YoungDiagram.forwardCorner`, `YoungDiagram.backwardCorner`, `YoungDiagram.backwardCrosses`,
  `YoungDiagram.IsBoundaryLabeling`, `YoungDiagram.rookFillingEquivBoundary`,
  `YoungDiagram.rookFillingEquivBoundary_step_horiz_lt_iff`,
  `YoungDiagram.rookFillingEquivBoundary_step_vert_lt_iff`: global growth diagrams and Fomin's
  boundary bijection (Theorem 1).
-/

@[expose] public section

namespace YoungDiagram

/-! ### Step Covers and Grid Geometry of Cell Arrangements -/

/-- One-step cover relation in Young's lattice: `ρ ≤ μ` and `μ` has at most one more cell than `ρ`
(so either `μ = ρ` or `μ` is obtained by adding a single addable cell to `ρ`). -/
def IsStepCover (ρ μ : YoungDiagram) : Prop :=
  ρ ≤ μ ∧ μ.card ≤ ρ.card + 1

theorem isStepCover_def (ρ μ : YoungDiagram) :
    IsStepCover ρ μ ↔ ρ ≤ μ ∧ μ.card ≤ ρ.card + 1 := Iff.rfl

@[simp] theorem isStepCover_self (ρ : YoungDiagram) : IsStepCover ρ ρ := ⟨le_rfl, Nat.le_succ _⟩

theorem IsStepCover.le {ρ μ : YoungDiagram} (h : IsStepCover ρ μ) : ρ ≤ μ := h.1

theorem IsStepCover.card_le {ρ μ : YoungDiagram} (h : IsStepCover ρ μ) : μ.card ≤ ρ.card + 1 := h.2

theorem IsStepCover.eq_or_card_eq_succ {ρ μ : YoungDiagram} (h : IsStepCover ρ μ) :
    μ = ρ ∨ μ.card = ρ.card + 1 := by
  have hle : ρ.card ≤ μ.card := Finset.card_le_card h.1
  rcases Nat.eq_or_lt_of_le hle with hcard | hlt
  · exact Or.inl (YoungDiagram.ext (Finset.eq_of_subset_of_card_le h.1 hcard.symm.le).symm)
  · exact Or.inr (by have := h.2; omega)

theorem IsStepCover.card_eq_succ_of_ne {ρ μ : YoungDiagram} (h : IsStepCover ρ μ)
    (hne : ρ ≠ μ) : μ.card = ρ.card + 1 := h.eq_or_card_eq_succ.resolve_left hne.symm

private theorem lt_rowLen_zero_of_mem (C : YoungDiagram) {r c : ℕ} (h : (r, c) ∈ C) :
    c < C.rowLen 0 := mem_iff_lt_rowLen.mp (C.up_left_mem (Nat.zero_le r) le_rfl h)

private theorem sdiff_insert_notMem {α : Type*} [DecidableEq α] (s : Finset α) {a : α}
    (ha : a ∉ s) : insert a s \ s = {a} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hns⟩ ↦ hx.resolve_right hns, by rintro rfl; exact ⟨Or.inl rfl, ha⟩⟩

private theorem sdiff_eq_singleton_of_stepCover {ρ μ : YoungDiagram} (h : IsStepCover ρ μ)
    (hne : ρ ≠ μ) : ∃ c, μ.cells \ ρ.cells = {c} ∧ ρ.IsAddable c ∧ μ = ρ.addCell c ∧
      μ.IsCorner c ∧ ρ = μ.erase c := by
  have hcard : (μ.cells \ ρ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset h.1]; change μ.card - ρ.card = 1
    have := h.card_eq_succ_of_ne hne; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hcμ : c ∈ μ := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
  have hcρ : c ∉ ρ := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).2
  have hmemρ : ∀ d ∈ μ, d ≠ c → d ∈ ρ := fun d hd hne' ↦ by
    by_contra hdρ; exact hne' (Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hd, hdρ⟩))
  have hc_add : ρ.IsAddable c := (isAddable_def ρ c).mpr ⟨hcρ, fun d hdc ↦
    hmemρ d (μ.isLowerSet hdc.le hcμ) hdc.ne⟩
  have hμ_eq : μ = ρ.addCell c := by
    ext d; rw [mem_cells, mem_cells, hc_add.mem_addCell_iff]
    exact ⟨fun hd ↦ by_cases (fun hdc : d = c ↦ Or.inr hdc) (fun hne' ↦ Or.inl (hmemρ d hd hne')),
      fun hd ↦ hd.elim (fun h' ↦ h.1 h') (fun h' ↦ h' ▸ hcμ)⟩
  exact ⟨c, hc, hc_add, hμ_eq, hμ_eq ▸ hc_add.isCorner_addCell, by rw [hμ_eq, hc_add.erase_addCell]⟩

theorem IsAddable.isStepCover_addCell {ρ : YoungDiagram} {c : ℕ × ℕ} (hc : ρ.IsAddable c) :
    IsStepCover ρ (ρ.addCell c) := ⟨le_addCell ρ c, by rw [hc.card_addCell]⟩

theorem IsCorner.isStepCover_erase {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c) :
    IsStepCover (μ.erase c) μ := ⟨erase_le μ c, by rw [← hc.card_erase]⟩

/-- A grid point `p = (r, c)` (with row `r` from the bottom and column `c` from the left) is a
**corner vertex** of the cell arrangement `C` when `p = (0, 0)` or `p` is one of the four corners
of a cell in `C`. -/
def IsGridVertex (C : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  match p.1 with
  | 0 => p.2 ≤ C.rowLen 0
  | r + 1 => r < C.colLen 0 ∧ p.2 ≤ C.rowLen r

theorem isGridVertex_def (C : YoungDiagram) (p : ℕ × ℕ) :
    IsGridVertex C p ↔
      (p.1 = 0 ∧ p.2 ≤ C.rowLen 0) ∨ (∃ r < C.colLen 0, p.1 = r + 1 ∧ p.2 ≤ C.rowLen r) := by
  cases h : p.1 with | zero => simp [IsGridVertex, h] | succ r => simp [IsGridVertex, h]

@[simp] theorem isGridVertex_zero_left (C : YoungDiagram) (c : ℕ) :
    IsGridVertex C (0, c) ↔ c ≤ C.rowLen 0 := Iff.rfl

@[simp] theorem isGridVertex_succ_left (C : YoungDiagram) (r c : ℕ) :
    IsGridVertex C (r + 1, c) ↔ r < C.colLen 0 ∧ c ≤ C.rowLen r := Iff.rfl

instance instDecidableIsGridVertex (C : YoungDiagram) (p : ℕ × ℕ) :
    Decidable (IsGridVertex C p) := by
  cases h : p.1 with
  | zero => exact decidable_of_iff (p.2 ≤ C.rowLen 0) (by simp [IsGridVertex, h])
  | succ r =>
    exact decidable_of_iff (r < C.colLen 0 ∧ p.2 ≤ C.rowLen r) (by simp [IsGridVertex, h])

theorem isGridVertex_of_mem (C : YoungDiagram) {r c : ℕ} (h : (r, c) ∈ C) :
    IsGridVertex C (r, c) := by
  cases r with
  | zero => exact (mem_iff_lt_rowLen.mp h).le
  | succ r => exact ⟨(lt_colLen_zero_of_mem h).trans' (Nat.lt_succ_self r),
      (mem_iff_lt_rowLen.mp h).le.trans (C.rowLen_anti r (r + 1) (Nat.le_succ r))⟩

theorem isGridVertex_right_of_mem (C : YoungDiagram) {r c : ℕ} (h : (r, c) ∈ C) :
    IsGridVertex C (r, c + 1) := by
  cases r with
  | zero => exact mem_iff_lt_rowLen.mp h
  | succ r => exact ⟨(lt_colLen_zero_of_mem h).trans' (Nat.lt_succ_self r),
      (mem_iff_lt_rowLen.mp h).trans_le (C.rowLen_anti r (r + 1) (Nat.le_succ r))⟩

theorem isGridVertex_top_of_mem (C : YoungDiagram) {r c : ℕ} (h : (r, c) ∈ C) :
    IsGridVertex C (r + 1, c) := ⟨lt_colLen_zero_of_mem h, (mem_iff_lt_rowLen.mp h).le⟩

theorem isGridVertex_top_right_of_mem (C : YoungDiagram) {r c : ℕ} (h : (r, c) ∈ C) :
    IsGridVertex C (r + 1, c + 1) := ⟨lt_colLen_zero_of_mem h, mem_iff_lt_rowLen.mp h⟩

theorem IsGridVertex.fst_le (C : YoungDiagram) {p : ℕ × ℕ} (hp : IsGridVertex C p) :
    p.1 ≤ C.colLen 0 := by
  rcases p with ⟨_ | r, c⟩
  · exact Nat.zero_le _
  · exact ((isGridVertex_succ_left C r c).mp hp).1

theorem IsGridVertex.snd_le (C : YoungDiagram) {p : ℕ × ℕ} (hp : IsGridVertex C p) :
    p.2 ≤ C.rowLen 0 := by
  rcases p with ⟨_ | r, c⟩
  · exact (isGridVertex_zero_left C c).mp hp
  · exact ((isGridVertex_succ_left C r c).mp hp).2.trans (C.rowLen_anti 0 r (Nat.zero_le _))

theorem mem_of_isGridVertex_succ_succ (C : YoungDiagram) {r c : ℕ}
    (h : IsGridVertex C (r + 1, c + 1)) : (r, c) ∈ C :=
  mem_iff_lt_rowLen.mpr ((isGridVertex_succ_left C r (c + 1)).mp h).2

/-- One step along the top-right boundary of `C` starting from `(C.colLen 0, 0)`. -/
def boundaryStep (C : YoungDiagram) (p : ℕ × ℕ) : ℕ × ℕ :=
  match p.1 with
  | 0 => p
  | r + 1 => if p.2 < C.rowLen r then (r + 1, p.2 + 1) else (r, p.2)

/-- The `i`-th vertex along the top-right boundary of `C`, walking from `(C.colLen 0, 0)` at
`i = 0` to `(0, C.rowLen 0)` at `i = C.colLen 0 + C.rowLen 0`. -/
def boundaryWalk (C : YoungDiagram) (i : Fin (C.colLen 0 + C.rowLen 0 + 1)) : ℕ × ℕ :=
  (boundaryStep C)^[i.val] (C.colLen 0, 0)

@[simp]
theorem boundaryWalk_zero (C : YoungDiagram) : boundaryWalk C 0 = (C.colLen 0, 0) := rfl

private theorem boundaryStep_iter_invariants (C : YoungDiagram) :
    ∀ i ≤ C.colLen 0 + C.rowLen 0,
      ((boundaryStep C)^[i] (C.colLen 0, 0)).2 ≤ C.rowLen 0 ∧
      ((boundaryStep C)^[i] (C.colLen 0, 0)).1 ≤ C.colLen 0 ∧
      ((boundaryStep C)^[i] (C.colLen 0, 0)).2 + C.colLen 0 =
        ((boundaryStep C)^[i] (C.colLen 0, 0)).1 + i ∧
      IsGridVertex C ((boundaryStep C)^[i] (C.colLen 0, 0)) ∧
      (boundaryStep C)^[i] (C.colLen 0, 0) ∉ C ∧
      (((boundaryStep C)^[i] (C.colLen 0, 0)).1 = 0 →
        ((boundaryStep C)^[i] (C.colLen 0, 0)).2 = C.rowLen 0) := by
  intro i hi
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨Nat.zero_le _, le_rfl, by simp, ?_, ?_, fun h0 ↦ ?_⟩
    · cases hH : C.colLen 0 with
      | zero => exact (isGridVertex_zero_left C 0).mpr (Nat.zero_le _)
      | succ r =>
        exact (isGridVertex_succ_left C r 0).mpr
          ⟨by rw [hH]; exact Nat.lt_succ_self _, Nat.zero_le _⟩
    · rw [mem_iff_lt_colLen]; exact Nat.lt_irrefl _
    · by_contra hne
      have hlt0 := lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero (Ne.symm hne)))
      have h0' : C.colLen 0 = 0 := h0
      rw [h0'] at hlt0
      exact Nat.lt_irrefl 0 hlt0
  | succ i ih =>
    obtain ⟨hc_le, hr_le, hsum, hv, hnot, hbot⟩ := ih (Nat.le_of_succ_le hi)
    rw [Function.iterate_succ_apply']
    rcases hp : (boundaryStep C)^[i] (C.colLen 0, 0) with ⟨_ | r, c⟩
    · rw [hp] at hsum hbot
      have hpw := hbot rfl
      dsimp only at hsum hpw
      omega
    · simp only [hp] at hc_le hr_le hsum hv hnot
      have hvr : r < C.colLen 0 ∧ c ≤ C.rowLen r := (isGridVertex_succ_left C r c).mp hv
      dsimp only [boundaryStep]
      by_cases hlt : c < C.rowLen r
      · simp only [hlt, ↓reduceIte]
        refine ⟨hlt.trans_le (C.rowLen_anti 0 r (Nat.zero_le _)), hr_le, by omega,
          (isGridVertex_succ_left C r (c + 1)).mpr ⟨hvr.1, hlt⟩, fun hmem ↦ hnot ?_,
          fun h0 ↦ by omega⟩
        exact C.up_left_mem le_rfl (Nat.le_succ _) hmem
      · simp only [hlt, ↓reduceIte]
        have hpeq : c = C.rowLen r := by omega
        refine ⟨hc_le, by omega, by omega, ?_, ?_, fun hr0 ↦ by rw [hpeq, hr0]⟩
        · cases r with
          | zero => exact (isGridVertex_zero_left C c).mpr hc_le
          | succ r' =>
            exact (isGridVertex_succ_left C r' c).mpr
              ⟨by omega, hvr.2.trans (C.rowLen_anti r' (r' + 1) (Nat.le_succ _))⟩
        · rw [mem_iff_lt_rowLen, hpeq]; exact Nat.lt_irrefl _

theorem boundaryWalk_isGridVertex (C : YoungDiagram)
    (i : Fin (C.colLen 0 + C.rowLen 0 + 1)) : IsGridVertex C (boundaryWalk C i) :=
  (boundaryStep_iter_invariants C i.val (Nat.lt_succ_iff.mp i.isLt)).2.2.2.1

theorem boundaryWalk_notMem (C : YoungDiagram)
    (i : Fin (C.colLen 0 + C.rowLen 0 + 1)) : boundaryWalk C i ∉ C :=
  (boundaryStep_iter_invariants C i.val (Nat.lt_succ_iff.mp i.isLt)).2.2.2.2.1

theorem boundaryWalk_index_eq (C : YoungDiagram)
    (i : Fin (C.colLen 0 + C.rowLen 0 + 1)) :
    (boundaryWalk C i).2 + (C.colLen 0 - (boundaryWalk C i).1) = i.val := by
  have h := boundaryStep_iter_invariants C i.val (Nat.lt_succ_iff.mp i.isLt)
  change _ ∧ (boundaryWalk C i).1 ≤ C.colLen 0 ∧
    (boundaryWalk C i).2 + C.colLen 0 = (boundaryWalk C i).1 + i.val ∧ _ at h
  omega

@[simp]
theorem boundaryWalk_last (C : YoungDiagram) :
    boundaryWalk C (Fin.last (C.colLen 0 + C.rowLen 0)) = (0, C.rowLen 0) := by
  have h := boundaryStep_iter_invariants C (C.colLen 0 + C.rowLen 0) le_rfl
  change (boundaryWalk C (Fin.last _)).2 ≤ C.rowLen 0 ∧
    (boundaryWalk C (Fin.last _)).1 ≤ C.colLen 0 ∧
    (boundaryWalk C (Fin.last _)).2 + C.colLen 0 =
      (boundaryWalk C (Fin.last _)).1 + (C.colLen 0 + C.rowLen 0) ∧
    _ ∧ _ ∧ ((boundaryWalk C (Fin.last _)).1 = 0 →
      (boundaryWalk C (Fin.last _)).2 = C.rowLen 0) at h
  have h1 : (boundaryWalk C (Fin.last (C.colLen 0 + C.rowLen 0))).1 = 0 := by omega
  exact Prod.ext h1 (h.2.2.2.2.2 h1)

theorem boundaryWalk_step_cases (C : YoungDiagram) (i : Fin (C.colLen 0 + C.rowLen 0)) :
    ((boundaryWalk C i.succ).1 = (boundaryWalk C i.castSucc).1 ∧
        (boundaryWalk C i.succ).2 = (boundaryWalk C i.castSucc).2 + 1 ∧
        boundaryWalk C i.castSucc ∉ C ∧
        ∀ r, (boundaryWalk C i.castSucc).1 = r + 1 →
          (boundaryWalk C i.castSucc).2 < C.rowLen r) ∨
      ((boundaryWalk C i.castSucc).1 = (boundaryWalk C i.succ).1 + 1 ∧
        (boundaryWalk C i.succ).2 = (boundaryWalk C i.castSucc).2 ∧
        (boundaryWalk C i.succ).2 = C.rowLen (boundaryWalk C i.succ).1) := by
  have h := boundaryStep_iter_invariants C i.val (Nat.le_of_lt i.isLt)
  have hstep : boundaryWalk C i.succ = boundaryStep C (boundaryWalk C i.castSucc) := by
    simp only [boundaryWalk, Fin.val_succ, Function.iterate_succ_apply']; rfl
  rw [hstep]
  rcases hbw : boundaryWalk C i.castSucc with ⟨_ | r, c⟩
  · exfalso
    have hbw' : (boundaryStep C)^[i.val] (C.colLen 0, 0) = (0, c) := hbw
    have ⟨_, _, hsum, _, _, hbot⟩ := h
    rw [hbw'] at hbot hsum
    have hpw := hbot rfl
    dsimp only at hsum hpw
    omega
  · have hbw' : (boundaryStep C)^[i.val] (C.colLen 0, 0) = (r + 1, c) := hbw
    simp only [hbw'] at h
    have hvr : r < C.colLen 0 ∧ c ≤ C.rowLen r := (isGridVertex_succ_left C r c).mp h.2.2.2.1
    by_cases hlt : c < C.rowLen r
    · left
      refine ⟨by simp [boundaryStep, hlt], by simp [boundaryStep, hlt],
        h.2.2.2.2.1, fun r' hr' ↦ ?_⟩
      have : r = r' := by simp at hr'; omega
      rw [← this]; simp [hlt]
    · right
      refine ⟨by simp [boundaryStep, hlt], by simp [boundaryStep, hlt], ?_⟩
      simp [boundaryStep, hlt]; omega

theorem boundaryWalk_injective (C : YoungDiagram) :
    Function.Injective (boundaryWalk C) := fun i j hij ↦
  Fin.ext (by rw [← boundaryWalk_index_eq C i, ← boundaryWalk_index_eq C j, hij])

theorem boundaryIdx_lt (C : YoungDiagram) {p : ℕ × ℕ}
    (hv : IsGridVertex C p) :
    p.2 + C.colLen 0 - p.1 < C.colLen 0 + C.rowLen 0 + 1 := by
  have h2 := hv.snd_le C; omega

theorem boundaryWalk_boundaryIdx (C : YoungDiagram) {p : ℕ × ℕ}
    (hv : IsGridVertex C p) (hnot : p ∉ C) :
    boundaryWalk C ⟨p.2 + C.colLen 0 - p.1, boundaryIdx_lt C hv⟩ = p := by
  set k : Fin (C.colLen 0 + C.rowLen 0 + 1) :=
    ⟨p.2 + C.colLen 0 - p.1, boundaryIdx_lt C hv⟩
  have hq_idx := boundaryWalk_index_eq C k
  have hq_not := boundaryWalk_notMem C k
  have hq_v := boundaryWalk_isGridVertex C k
  have hp1 := hv.fst_le C; have hq1 := hq_v.fst_le C
  have hsum : (boundaryWalk C k).2 + (C.colLen 0 - (boundaryWalk C k).1) =
      p.2 + (C.colLen 0 - p.1) := by rw [hq_idx]; dsimp [k]; omega
  have hr_eq : (boundaryWalk C k).1 = p.1 := by
    rcases lt_trichotomy (boundaryWalk C k).1 p.1 with hlt | heq | hgt
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.1 ≠ 0)
      have hpr : p.2 ≤ C.rowLen r :=
        ((isGridVertex_succ_left C r p.2).mp (by simpa [IsGridVertex, hr] using hv)).2
      exact absurd (mem_iff_lt_rowLen.mpr ((by omega : (boundaryWalk C k).2 < p.2).trans_le
        (hpr.trans (C.rowLen_anti (boundaryWalk C k).1 r (by omega))))) hq_not
    · exact heq
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (boundaryWalk C k).1 ≠ 0)
      have hqr : (boundaryWalk C k).2 ≤ C.rowLen r :=
        ((isGridVertex_succ_left C r (boundaryWalk C k).2).mp
          (by simpa [IsGridVertex, hr] using hq_v)).2
      exact absurd (mem_iff_lt_rowLen.mpr ((by omega : p.2 < (boundaryWalk C k).2).trans_le
        (hqr.trans (C.rowLen_anti p.1 r (by omega))))) hnot
  exact Prod.ext hr_eq (by omega)

theorem boundaryWalk_step_horiz_colLen (C : YoungDiagram) (i : Fin (C.colLen 0 + C.rowLen 0))
    (hhor : (boundaryWalk C i.succ).2 = (boundaryWalk C i.castSucc).2 + 1) :
    (boundaryWalk C i.castSucc).1 = C.colLen (boundaryWalk C i.castSucc).2 ∧
      (boundaryWalk C i.castSucc).2 < C.rowLen 0 := by
  rcases boundaryWalk_step_cases C i with ⟨_, _, hnot, hlt⟩ | ⟨_, h2, _⟩
  · have hinv := boundaryStep_iter_invariants C i.val (Nat.le_of_lt i.isLt)
    rcases hbw : boundaryWalk C i.castSucc with ⟨_ | r, c⟩
    · have hbw' : (boundaryStep C)^[i.val] (C.colLen 0, 0) = (0, c) := hbw
      have ⟨_, _, hsum, _, _, hbot⟩ := hinv
      rw [hbw'] at hbot hsum
      have hpw := hbot rfl
      dsimp only at hsum hpw; omega
    · have hmem : (r, c) ∈ C := mem_iff_lt_rowLen.mpr (by simpa [hbw] using hlt r (by simp [hbw]))
      have hle1 : r + 1 ≤ C.colLen c := mem_iff_lt_colLen.mp hmem
      have hle2 : C.colLen c ≤ r + 1 :=
        not_lt.mp fun hc ↦ hnot (by rw [hbw]; exact mem_iff_lt_colLen.mpr hc)
      dsimp only; exact ⟨by omega, lt_rowLen_zero_of_mem C hmem⟩
  · omega

theorem boundaryWalk_step_vert_rowLen (C : YoungDiagram) (i : Fin (C.colLen 0 + C.rowLen 0))
    (hver : (boundaryWalk C i.succ).2 ≠ (boundaryWalk C i.castSucc).2 + 1) :
    (boundaryWalk C i.castSucc).1 = (boundaryWalk C i.succ).1 + 1 ∧
      (boundaryWalk C i.succ).2 = (boundaryWalk C i.castSucc).2 ∧
      (boundaryWalk C i.succ).2 = C.rowLen (boundaryWalk C i.succ).1 ∧
      (boundaryWalk C i.succ).1 < C.colLen 0 := by
  rcases boundaryWalk_step_cases C i with ⟨_, h2, _⟩ | ⟨h1, h2, h3⟩
  · exact absurd h2 hver
  · have := (boundaryWalk_isGridVertex C i.castSucc).fst_le C; exact ⟨h1, h2, h3, by omega⟩

/-! ### Rook Fillings and Growth Diagram Axioms (C1)–(C2) -/

/-- A **rook filling** of a cell arrangement `C : YoungDiagram`: a set of crosses in `C` with
at most one cross in each row and at most one cross in each column. -/
@[ext]
structure RookFilling (C : YoungDiagram) where
  /-- The set of cells containing a cross. -/
  crosses : Finset (ℕ × ℕ)
  /-- Every cross lies in a cell of `C`. -/
  mem_cell : ∀ ⦃p : ℕ × ℕ⦄, p ∈ crosses → p ∈ C
  /-- Every row contains at most one cross. -/
  row_inj : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ crosses → q ∈ crosses → p.1 = q.1 → p = q
  /-- Every column contains at most one cross. -/
  col_inj : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ crosses → q ∈ crosses → p.2 = q.2 → p = q

namespace RookFilling

/-- The empty rook filling of `C`. -/
def empty (C : YoungDiagram) : RookFilling C where
  crosses := ∅
  mem_cell _ hp := absurd hp (Finset.notMem_empty _)
  row_inj _ _ hp := absurd hp (Finset.notMem_empty _)
  col_inj _ _ hp := absurd hp (Finset.notMem_empty _)

@[simp]
theorem crosses_empty (C : YoungDiagram) : (empty C).crosses = ∅ := rfl

instance instInhabited (C : YoungDiagram) : Inhabited (RookFilling C) := ⟨empty C⟩

instance instDecidableEq (C : YoungDiagram) : DecidableEq (RookFilling C) :=
  fun F G ↦ decidable_of_iff (F.crosses = G.crosses)
    ⟨fun h ↦ RookFilling.ext h, fun h ↦ congrArg RookFilling.crosses h⟩

instance instFintype (C : YoungDiagram) : Fintype (RookFilling C) :=
  let sub : Finset (Finset (ℕ × ℕ)) :=
    C.cells.powerset.filter fun X ↦
      (∀ p ∈ X, ∀ q ∈ X, p.1 = q.1 → p = q) ∧ (∀ p ∈ X, ∀ q ∈ X, p.2 = q.2 → p = q)
  Fintype.ofEquiv { X // X ∈ sub }
    { toFun X :=
        { crosses := X.1
          mem_cell _ hp := Finset.mem_powerset.mp (Finset.mem_filter.mp X.2).1 hp
          row_inj _ _ hp hq h1 := (Finset.mem_filter.mp X.2).2.1 _ hp _ hq h1
          col_inj _ _ hp hq h2 := (Finset.mem_filter.mp X.2).2.2 _ hp _ hq h2 }
      invFun F := ⟨F.crosses, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr fun _ hp ↦ F.mem_cell hp,
          fun _ hp _ hq ↦ F.row_inj hp hq, fun _ hp _ hq ↦ F.col_inj hp hq⟩⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := RookFilling.ext rfl }

end RookFilling

/-- Empty-boundary condition for a corner labeling `g : ℕ × ℕ → YoungDiagram` on `C`. -/
def IsBoundaryEmpty (C : YoungDiagram) (g : ℕ × ℕ → YoungDiagram) : Prop :=
  (∀ c ≤ C.rowLen 0, g (0, c) = ⊥) ∧ (∀ r ≤ C.colLen 0, g (r, 0) = ⊥)

theorem isBoundaryEmpty_def (C : YoungDiagram) (g : ℕ × ℕ → YoungDiagram) :
    IsBoundaryEmpty C g ↔ (∀ c ≤ C.rowLen 0, g (0, c) = ⊥) ∧ (∀ r ≤ C.colLen 0, g (r, 0) = ⊥) :=
  Iff.rfl

/-- Condition **(C1)** of a growth diagram on `C`. -/
def IsGrowthC1 (C : YoungDiagram) (g : ℕ × ℕ → YoungDiagram) : Prop :=
  (∀ r c, IsGridVertex C (r, c + 1) → IsStepCover (g (r, c)) (g (r, c + 1))) ∧
  (∀ r c, IsGridVertex C (r + 1, c) → IsStepCover (g (r, c)) (g (r + 1, c)))

theorem isGrowthC1_def (C : YoungDiagram) (g : ℕ × ℕ → YoungDiagram) :
    IsGrowthC1 C g ↔
      (∀ r c, IsGridVertex C (r, c + 1) → IsStepCover (g (r, c)) (g (r, c + 1))) ∧
      (∀ r c, IsGridVertex C (r + 1, c) → IsStepCover (g (r, c)) (g (r + 1, c))) :=
  Iff.rfl

/-- Condition **(C2)** of a growth diagram for `(C, F)`. -/
def IsGrowthC2 (C : YoungDiagram) (F : RookFilling C) (g : ℕ × ℕ → YoungDiagram) : Prop :=
  (∀ r c, IsGridVertex C (r, c + 1) →
    (g (r, c) = g (r, c + 1) ↔
      (∀ r' < r, (r', c) ∉ F.crosses) ∧
        (∀ r', r = r' + 1 → g (r', c) = g (r', c + 1)))) ∧
  (∀ r c, IsGridVertex C (r + 1, c) →
    (g (r, c) = g (r + 1, c) ↔
      (∀ c' < c, (r, c') ∉ F.crosses) ∧
        (∀ c', c = c' + 1 → g (r, c') = g (r + 1, c'))))

theorem isGrowthC2_def (C : YoungDiagram) (F : RookFilling C) (g : ℕ × ℕ → YoungDiagram) :
    IsGrowthC2 C F g ↔
      (∀ r c, IsGridVertex C (r, c + 1) →
        (g (r, c) = g (r, c + 1) ↔
          (∀ r' < r, (r', c) ∉ F.crosses) ∧
            (∀ r', r = r' + 1 → g (r', c) = g (r', c + 1)))) ∧
      (∀ r c, IsGridVertex C (r + 1, c) →
        (g (r, c) = g (r + 1, c) ↔
          (∀ c' < c, (r, c') ∉ F.crosses) ∧
            (∀ c', c = c' + 1 → g (r, c') = g (r + 1, c')))) :=
  Iff.rfl

/-! ### Forward (F1)–(F6) and Backward (B1)–(B6) Local Rules -/

/-- **Forward local rule `(F1)`–`(F6)`** for a single cell with bottom-left `ρ`, bottom-right `μ`,
top-left `ν`, and cross indicator `hasX`: computes the top-right partition `λ`. -/
def forwardCell (hasX : Bool) (ρ μ ν : YoungDiagram) : YoungDiagram :=
  if ρ.cells = μ.cells ∧ ρ.cells = ν.cells then
    if hasX then ρ.addCell (0, ρ.rowLen 0) else ρ
  else if ρ.cells = μ.cells then
    ν
  else if ρ.cells = ν.cells then
    μ
  else if μ.cells ≠ ν.cells then
    μ ⊔ ν
  else
    let k := (μ.cells \ ρ.cells).sum Prod.fst
    μ.addCell (k + 1, μ.rowLen (k + 1))

/-- **Backward local rule `(B1)`–`(B6)`** for a single cell with top-right `lam`, bottom-right `μ`,
and top-left `ν`: reconstructs the bottom-left partition `ρ` and cross indicator `hasX`. -/
def backwardCell (lam μ ν : YoungDiagram) : YoungDiagram × Bool :=
  if lam.cells = μ.cells ∧ lam.cells = ν.cells then
    (lam, false)
  else if lam.cells = μ.cells then
    (ν, false)
  else if lam.cells = ν.cells then
    (μ, false)
  else if μ.cells ≠ ν.cells then
    (μ ⊓ ν, false)
  else
    match (lam.cells \ μ.cells).sum Prod.fst with
    | 0 => (μ, true)
    | k + 1 => (μ.erase (k, μ.rowLen k - 1), false)

@[simp]
theorem forwardCell_self_false (ρ : YoungDiagram) : forwardCell false ρ ρ ρ = ρ := by
  simp [forwardCell]

@[simp]
theorem backwardCell_self (lam : YoungDiagram) : backwardCell lam lam lam = (lam, false) := by
  simp [backwardCell]

theorem forwardCell_symm (hasX : Bool) (ρ μ ν : YoungDiagram) :
    forwardCell hasX ρ ν μ = forwardCell hasX ρ μ ν := by
  dsimp only [forwardCell]
  by_cases hμ : ρ = μ <;> by_cases hν : ρ = ν
  · subst hμ hν; rfl
  · subst hμ; have hne : ρ.cells ≠ ν.cells := fun h ↦ hν (YoungDiagram.ext h); simp [hne]
  · subst hν; have hne : ρ.cells ≠ μ.cells := fun h ↦ hμ (YoungDiagram.ext h); simp [hne]
  · have h1 : ρ.cells ≠ μ.cells := fun h ↦ hμ (YoungDiagram.ext h)
    have h2 : ρ.cells ≠ ν.cells := fun h ↦ hν (YoungDiagram.ext h)
    by_cases hmn : μ = ν
    · subst hmn; simp [h1]
    · have h3 : μ.cells ≠ ν.cells := fun h ↦ hmn (YoungDiagram.ext h)
      simp [h1, h2, h3, Ne.symm h3, sup_comm]

theorem backwardCell_symm (lam μ ν : YoungDiagram) :
    backwardCell lam ν μ = backwardCell lam μ ν := by
  dsimp only [backwardCell]
  by_cases hμ : lam = μ <;> by_cases hν : lam = ν
  · subst hμ hν; rfl
  · subst hμ; have hne : lam.cells ≠ ν.cells := fun h ↦ hν (YoungDiagram.ext h); simp [hne]
  · subst hν; have hne : lam.cells ≠ μ.cells := fun h ↦ hμ (YoungDiagram.ext h); simp [hne]
  · have h1 : lam.cells ≠ μ.cells := fun h ↦ hμ (YoungDiagram.ext h)
    have h2 : lam.cells ≠ ν.cells := fun h ↦ hν (YoungDiagram.ext h)
    by_cases hmn : μ = ν
    · subst hmn; simp [h1]
    · have h3 : μ.cells ≠ ν.cells := fun h ↦ hmn (YoungDiagram.ext h)
      simp [h1, h2, h3, Ne.symm h3, inf_comm]

private theorem addCell_sdiff_eq_add_row_succ {ρ μ : YoungDiagram}
    (hμ : IsStepCover ρ μ) (hne : ρ ≠ μ) :
    let k := (μ.cells \ ρ.cells).sum Prod.fst
    μ.IsAddable (k + 1, μ.rowLen (k + 1)) ∧
      ((μ.addCell (k + 1, μ.rowLen (k + 1))).cells \ μ.cells).sum Prod.fst = k + 1 := by
  obtain ⟨c, hc_sdiff, hc_add, hμ_eq, -, -⟩ := sdiff_eq_singleton_of_stepCover hμ hne
  have hk : (μ.cells \ ρ.cells).sum Prod.fst = c.1 := by rw [hc_sdiff, Finset.sum_singleton]
  dsimp only
  rw [hk]
  have hrow_k : μ.rowLen c.1 = ρ.rowLen c.1 + 1 := by rw [hμ_eq, hc_add.rowLen_addCell]; simp
  have hrow_k1 : μ.rowLen (c.1 + 1) = ρ.rowLen (c.1 + 1) := by
    rw [hμ_eq, hc_add.rowLen_addCell]; simp
  have hlt : μ.rowLen (c.1 + 1) < μ.rowLen c.1 := by
    rw [hrow_k, hrow_k1]; exact Nat.lt_succ_of_le (ρ.rowLen_anti c.1 (c.1 + 1) (Nat.le_succ c.1))
  have hadd : μ.IsAddable (c.1 + 1, μ.rowLen (c.1 + 1)) :=
    isAddable_iff_rowLen.mpr ⟨rfl, fun i' hi' ↦ by
      have : i' = c.1 := by omega
      rw [this]; exact hlt⟩
  refine ⟨hadd, ?_⟩
  rw [hadd.cells_addCell_eq_insert, sdiff_insert_notMem _ (by simpa using hadd.notMem),
    Finset.sum_singleton]

private theorem isAddable_zero_rowLen (ρ : YoungDiagram) : ρ.IsAddable (0, ρ.rowLen 0) :=
  isAddable_iff_rowLen.mpr ⟨rfl, fun _ h ↦ by omega⟩

private theorem forwardCell_step_aux {hasX : Bool} {ρ μ ν : YoungDiagram}
    (hμ : IsStepCover ρ μ) (hν : IsStepCover ρ ν) (hX : hasX = true → ρ = μ ∧ ρ = ν) :
    let lam := forwardCell hasX ρ μ ν
    IsStepCover μ lam ∧ IsStepCover ν lam ∧
      (lam = ν ↔ ρ = μ ∧ hasX = false) ∧ (lam = μ ↔ ρ = ν ∧ hasX = false) ∧
      backwardCell lam μ ν = (ρ, hasX) ∧
      lam.card - ν.card = μ.card - ρ.card + (if hasX then 1 else 0) := by
  dsimp only
  by_cases hrm : ρ = μ <;> by_cases hrn : ρ = ν
  · subst hrm hrn
    cases hasX with
    | false => simp [forwardCell, backwardCell]
    | true =>
      have h0 := isAddable_zero_rowLen ρ
      set lam := ρ.addCell (0, ρ.rowLen 0)
      have hne : ρ ≠ lam := fun h ↦ by
        have hm := mem_addCell_self ρ (0, ρ.rowLen 0)
        change (0, ρ.rowLen 0) ∈ lam at hm
        rw [← h] at hm
        exact h0.notMem hm
      have hne_c : lam.cells ≠ ρ.cells := fun h ↦ hne (YoungDiagram.ext h.symm)
      have hsdiff : lam.cells \ ρ.cells = {(0, ρ.rowLen 0)} := by
        simp only [lam, h0.cells_addCell_eq_insert]
        exact sdiff_insert_notMem _ (by simpa using h0.notMem)
      have hlam_eq : forwardCell true ρ ρ ρ = lam := by simp [forwardCell, lam]
      rw [hlam_eq]
      refine ⟨h0.isStepCover_addCell, h0.isStepCover_addCell, ?_, ?_, ?_, ?_⟩
      · simp [hne.symm]
      · simp [hne.symm]
      · simp [backwardCell, hne_c, hsdiff]
      · simp [lam, h0.card_addCell]
  · have hXf : hasX = false := by
      cases hasX with | false => rfl | true => exact absurd (hX rfl).2 hrn
    subst hXf hrm
    have hne_c : ρ.cells ≠ ν.cells := fun h ↦ hrn (YoungDiagram.ext h)
    have hlam : forwardCell false ρ ρ ν = ν := by simp [forwardCell, hne_c]
    rw [hlam]
    refine ⟨hν, isStepCover_self ν, by simp, ⟨fun h ↦ absurd h.symm hrn, by simp [hrn]⟩,
      by simp [backwardCell, Ne.symm hne_c], by simp⟩
  · have hXf : hasX = false := by
      cases hasX with | false => rfl | true => exact absurd (hX rfl).1 hrm
    subst hXf hrn
    have hne_c : ρ.cells ≠ μ.cells := fun h ↦ hrm (YoungDiagram.ext h)
    have hlam : forwardCell false ρ μ ρ = μ := by simp [forwardCell, hne_c]
    rw [hlam]
    refine ⟨isStepCover_self μ, hμ, ⟨fun h ↦ absurd h.symm hrm, by simp [hrm]⟩, by simp,
      by simp [backwardCell, Ne.symm hne_c], by simp⟩
  · have hXf : hasX = false := by
      cases hasX with | false => rfl | true => exact absurd (hX rfl).1 hrm
    subst hXf
    have hrm_c : ρ.cells ≠ μ.cells := fun h ↦ hrm (YoungDiagram.ext h)
    have hrn_c : ρ.cells ≠ ν.cells := fun h ↦ hrn (YoungDiagram.ext h)
    obtain ⟨c₁, hc1_sdiff, hc1_add, hμ_eq, _, hρ_eq1⟩ := sdiff_eq_singleton_of_stepCover hμ hrm
    obtain ⟨c₂, _, hc2_add, hν_eq, _, _⟩ := sdiff_eq_singleton_of_stepCover hν hrn
    by_cases hmn : μ = ν
    · subst hmn
      have hlam : forwardCell false ρ μ μ =
          μ.addCell ((μ.cells \ ρ.cells).sum Prod.fst + 1,
            μ.rowLen ((μ.cells \ ρ.cells).sum Prod.fst + 1)) := by simp [forwardCell, hrm_c]
      obtain ⟨hadd, hsum⟩ := addCell_sdiff_eq_add_row_succ hμ hrm
      set lam := μ.addCell ((μ.cells \ ρ.cells).sum Prod.fst + 1,
        μ.rowLen ((μ.cells \ ρ.cells).sum Prod.fst + 1))
      have hne : lam ≠ μ := fun h ↦ by
        have hm := mem_addCell_self μ ((μ.cells \ ρ.cells).sum Prod.fst + 1,
          μ.rowLen ((μ.cells \ ρ.cells).sum Prod.fst + 1))
        change _ ∈ lam at hm; rw [h] at hm; exact hadd.notMem hm
      have hne_c : lam.cells ≠ μ.cells := fun h ↦ hne (YoungDiagram.ext h)
      have hc1_row : μ.rowLen c₁.1 - 1 = c₁.2 := by
        have := hc1_add.snd_eq_rowLen
        have h2 := hc1_add.rowLen_addCell c₁.1; rw [← hμ_eq] at h2; simp at h2; omega
      rw [hlam]
      refine ⟨hadd.isStepCover_addCell, hadd.isStepCover_addCell,
        ⟨fun h ↦ absurd h hne, by simp [hrm]⟩, ⟨fun h ↦ absurd h hne, by simp [hrm]⟩, ?_, ?_⟩
      · have hk : (μ.cells \ ρ.cells).sum Prod.fst = c₁.1 := by
          rw [hc1_sdiff, Finset.sum_singleton]
        simp only [backwardCell, hne_c, false_and, ↓reduceIte, ne_eq, not_true_eq_false, hsum]
        rw [hk, hc1_row]
        exact congrArg (·, false) hρ_eq1.symm
      · rw [hadd.card_addCell, hμ.card_eq_succ_of_ne hrm]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    · have hmn_c : μ.cells ≠ ν.cells := fun h ↦ hmn (YoungDiagram.ext h)
      have hlam : forwardCell false ρ μ ν = μ ⊔ ν := by
        simp [forwardCell, hrm_c, hrn_c, hmn_c]
      have hc12 : c₁ ≠ c₂ := fun h ↦ hmn (by rw [hμ_eq, hν_eq, h])
      have hc1_nmem_ν : c₁ ∉ ν := by
        rw [hν_eq, hc2_add.mem_addCell_iff]; exact fun h ↦ h.elim hc1_add.notMem hc12
      have hc2_nmem_μ : c₂ ∉ μ := by
        rw [hμ_eq, hc1_add.mem_addCell_iff]; exact fun h ↦ h.elim hc2_add.notMem hc12.symm
      have hc1_add_ν : ν.IsAddable c₁ := (isAddable_def ν c₁).mpr
        ⟨hc1_nmem_ν, fun d hd ↦ hν.1 (hc1_add.mem_of_lt hd)⟩
      have hc2_add_μ : μ.IsAddable c₂ := (isAddable_def μ c₂).mpr
        ⟨hc2_nmem_μ, fun d hd ↦ hμ.1 (hc2_add.mem_of_lt hd)⟩
      have hsup_μ : μ ⊔ ν = μ.addCell c₂ := by
        ext d; simp only [mem_cells, mem_sup, hc2_add_μ.mem_addCell_iff, hν_eq,
          hc2_add.mem_addCell_iff]
        exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.imp_left fun hd ↦ hμ.1 hd,
          fun h ↦ h.elim Or.inl fun h' ↦ Or.inr (Or.inr h')⟩
      have hsup_ν : μ ⊔ ν = ν.addCell c₁ := by
        ext d; simp only [mem_cells, mem_sup, hc1_add_ν.mem_addCell_iff, hμ_eq,
          hc1_add.mem_addCell_iff]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun hd ↦ Or.inl (hν.1 hd)) Or.inr) Or.inl,
          fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (Or.inr h')⟩
      have hne_μ : μ ⊔ ν ≠ μ := fun h ↦ hc2_nmem_μ (h ▸ mem_sup.mpr (Or.inr (hν_eq ▸
        mem_addCell_self ρ c₂)))
      have hne_ν : μ ⊔ ν ≠ ν := fun h ↦ hc1_nmem_ν (h ▸ mem_sup.mpr (Or.inl (hμ_eq ▸
        mem_addCell_self ρ c₁)))
      have hne_μ_c : (μ ⊔ ν).cells ≠ μ.cells := fun h ↦ hne_μ (YoungDiagram.ext h)
      have hne_ν_c : (μ ⊔ ν).cells ≠ ν.cells := fun h ↦ hne_ν (YoungDiagram.ext h)
      have hinf_eq : μ ⊓ ν = ρ := by
        ext d; simp only [mem_cells, mem_inf, hμ_eq, hc1_add.mem_addCell_iff, hν_eq,
          hc2_add.mem_addCell_iff]
        refine ⟨?_, fun hd ↦ ⟨Or.inl hd, Or.inl hd⟩⟩
        rintro ⟨hd1 | rfl, hd2 | rfl⟩
        · exact hd1
        · exact absurd hd1 hc2_add.notMem
        · exact absurd hd2 hc1_add.notMem
        · exact absurd rfl hc12
      rw [hlam]
      refine ⟨hsup_μ ▸ hc2_add_μ.isStepCover_addCell, hsup_ν ▸ hc1_add_ν.isStepCover_addCell,
        ⟨fun h ↦ absurd h hne_ν, by simp [hrm]⟩, ⟨fun h ↦ absurd h hne_μ, by simp [hrn]⟩, ?_, ?_⟩
      · simp only [backwardCell, hne_μ_c, hne_ν_c, hmn_c, false_and, ↓reduceIte, ne_eq,
          not_false_eq_true, hinf_eq]
      · rw [hsup_ν, hc1_add_ν.card_addCell, hμ.card_eq_succ_of_ne hrm, hν.card_eq_succ_of_ne hrn]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

private theorem backwardCell_step_aux {lam μ ν : YoungDiagram}
    (hμ : IsStepCover μ lam) (hν : IsStepCover ν lam) :
    IsStepCover (backwardCell lam μ ν).1 μ ∧ IsStepCover (backwardCell lam μ ν).1 ν ∧
      ((backwardCell lam μ ν).2 = true →
        (backwardCell lam μ ν).1 = μ ∧ (backwardCell lam μ ν).1 = ν) ∧
      (lam = ν ↔ (backwardCell lam μ ν).1 = μ ∧ (backwardCell lam μ ν).2 = false) ∧
      (lam = μ ↔ (backwardCell lam μ ν).1 = ν ∧ (backwardCell lam μ ν).2 = false) ∧
      forwardCell (backwardCell lam μ ν).2 (backwardCell lam μ ν).1 μ ν = lam ∧
      lam.card - ν.card =
        μ.card - (backwardCell lam μ ν).1.card + (if (backwardCell lam μ ν).2 then 1 else 0) := by
  by_cases hlm : lam = μ <;> by_cases hln : lam = ν
  · subst hlm hln; simp [backwardCell, forwardCell]
  · subst hlm
    have hln_c : lam.cells ≠ ν.cells := fun h ↦ hln (YoungDiagram.ext h)
    have hb : backwardCell lam lam ν = (ν, false) := by
      simp [backwardCell, hln_c]
    rw [hb]
    refine ⟨hν, isStepCover_self ν, fun h ↦ absurd h Bool.false_ne_true,
      ⟨fun h ↦ absurd h hln, fun h ↦ absurd h.1.symm hln⟩, by simp,
      by simp [forwardCell, Ne.symm hln_c], by simp⟩
  · subst hln
    have hlm_c : lam.cells ≠ μ.cells := fun h ↦ hlm (YoungDiagram.ext h)
    have hb : backwardCell lam μ lam = (μ, false) := by
      simp [backwardCell, hlm_c]
    rw [hb]
    refine ⟨isStepCover_self μ, hμ, fun h ↦ absurd h Bool.false_ne_true, by simp,
      ⟨fun h ↦ absurd h hlm, fun h ↦ absurd h.1.symm hlm⟩,
      by simp [forwardCell, Ne.symm hlm_c], by simp⟩
  · have hlm_c : lam.cells ≠ μ.cells := fun h ↦ hlm (YoungDiagram.ext h)
    have hln_c : lam.cells ≠ ν.cells := fun h ↦ hln (YoungDiagram.ext h)
    obtain ⟨c₁, hc1_sdiff, hc1_add, hlam_eq1, hc1_cor, hμ_eq⟩ :=
      sdiff_eq_singleton_of_stepCover hμ (Ne.symm hlm)
    obtain ⟨c₂, _, hc2_add, hlam_eq2, hc2_cor, hν_eq⟩ :=
      sdiff_eq_singleton_of_stepCover hν (Ne.symm hln)
    by_cases hmn : μ = ν
    · subst hmn
      have hb0 : backwardCell lam μ μ =
          match (lam.cells \ μ.cells).sum Prod.fst with
          | 0 => (μ, true)
          | k + 1 => (μ.erase (k, μ.rowLen k - 1), false) := by simp [backwardCell, hlm_c]
      rw [hb0, hc1_sdiff, Finset.sum_singleton]
      cases hc1 : c₁.1 with
      | zero =>
        have hc1_eq : c₁ = (0, μ.rowLen 0) :=
          Prod.ext hc1 (by rw [hc1_add.snd_eq_rowLen, hc1])
        refine ⟨isStepCover_self μ, isStepCover_self μ, fun _ ↦ ⟨rfl, rfl⟩,
          ⟨fun h ↦ absurd h hlm, by simp⟩, ⟨fun h ↦ absurd h hlm, by simp⟩, ?_, ?_⟩
        · simp [forwardCell, hlam_eq1, hc1_eq]
        · rw [hlam_eq1, hc1_add.card_addCell]; simp
      | succ k =>
        dsimp only
        have hlt_row : c₁.2 < μ.rowLen k := (isAddable_iff_rowLen.mp hc1_add).2 k (by omega)
        have he_mem : (k, μ.rowLen k - 1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
        have he_right : (k, (μ.rowLen k - 1) + 1) ∉ μ := by
          rw [Nat.sub_add_cancel (by omega : 0 < μ.rowLen k), mem_iff_lt_rowLen]
          exact Nat.lt_irrefl _
        have he_below : (k + 1, μ.rowLen k - 1) ∉ μ := by
          rw [mem_iff_lt_rowLen]; have := hc1_add.snd_eq_rowLen; rw [hc1] at this; omega
        have he_cor : μ.IsCorner (k, μ.rowLen k - 1) :=
          (isCorner_def μ _).mpr ⟨he_mem, he_right, he_below⟩
        set ρ := μ.erase (k, μ.rowLen k - 1)
        have hρ_ne : ρ ≠ μ := fun h ↦ by
          have hm : (k, μ.rowLen k - 1) ∈ ρ := by rw [h]; exact he_mem
          exact notMem_erase hm
        have hρ_ne_c : ρ.cells ≠ μ.cells := fun h ↦ hρ_ne (YoungDiagram.ext h)
        have hsdiff_ρ : μ.cells \ ρ.cells = {(k, μ.rowLen k - 1)} := by
          ext d
          simp only [Finset.mem_sdiff, mem_cells, he_cor.mem_erase_iff, Finset.mem_singleton, ρ]
          exact ⟨fun ⟨hd, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨hd, hne⟩,
            by rintro rfl; exact ⟨he_mem, fun ⟨_, hne⟩ ↦ hne rfl⟩⟩
        have hc1_eq : c₁ = (k + 1, μ.rowLen (k + 1)) :=
          Prod.ext hc1 (by rw [hc1_add.snd_eq_rowLen, hc1])
        refine ⟨he_cor.isStepCover_erase, he_cor.isStepCover_erase,
          fun h ↦ absurd h Bool.false_ne_true,
          ⟨fun h ↦ absurd h hlm, fun ⟨h, _⟩ ↦ absurd h hρ_ne⟩,
          ⟨fun h ↦ absurd h hlm, fun ⟨h, _⟩ ↦ absurd h hρ_ne⟩, ?_, ?_⟩
        · simp only [forwardCell, hρ_ne_c, false_and, ↓reduceIte, ne_eq, not_true_eq_false,
            hsdiff_ρ, Finset.sum_singleton]
          rw [hlam_eq1, hc1_eq]
        · rw [hlam_eq1, hc1_add.card_addCell, ← he_cor.card_erase]
          dsimp only [ρ]; simp
    · have hmn_c : μ.cells ≠ ν.cells := fun h ↦ hmn (YoungDiagram.ext h)
      have hb : backwardCell lam μ ν = (μ ⊓ ν, false) := by simp [backwardCell, hlm_c, hln_c, hmn_c]
      rw [hb]
      have hc12 : c₁ ≠ c₂ := fun h ↦ hmn (by rw [hμ_eq, hν_eq, h])
      have hc1_mem_ν : c₁ ∈ ν := by
        rw [hν_eq, hc2_cor.mem_erase_iff]; exact ⟨hlam_eq1 ▸ mem_addCell_self μ c₁, hc12⟩
      have hc2_mem_μ : c₂ ∈ μ := by
        rw [hμ_eq, hc1_cor.mem_erase_iff]; exact ⟨hlam_eq2 ▸ mem_addCell_self ν c₂, hc12.symm⟩
      have hc1_cor_ν : ν.IsCorner c₁ := (isCorner_def ν c₁).mpr
        ⟨hc1_mem_ν, fun h ↦ hc1_cor.right_notMem (hν.1 h), fun h ↦ hc1_cor.below_notMem (hν.1 h)⟩
      have hc2_cor_μ : μ.IsCorner c₂ := (isCorner_def μ c₂).mpr
        ⟨hc2_mem_μ, fun h ↦ hc2_cor.right_notMem (hμ.1 h), fun h ↦ hc2_cor.below_notMem (hμ.1 h)⟩
      have hinf_μ : μ ⊓ ν = μ.erase c₂ := by
        ext d; rw [mem_cells, mem_cells, mem_inf, hc2_cor_μ.mem_erase_iff, hμ_eq,
          hc1_cor.mem_erase_iff, hν_eq, hc2_cor.mem_erase_iff]
        exact ⟨fun ⟨⟨hd, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨⟨hd, h1⟩, h2⟩, fun ⟨⟨hd, h1⟩, h2⟩ ↦ ⟨⟨hd, h1⟩, ⟨hd, h2⟩⟩⟩
      have hinf_ν : μ ⊓ ν = ν.erase c₁ := by
        ext d; rw [mem_cells, mem_cells, mem_inf, hc1_cor_ν.mem_erase_iff, hμ_eq,
          hc1_cor.mem_erase_iff, hν_eq, hc2_cor.mem_erase_iff]
        exact ⟨fun ⟨⟨hd, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨⟨hd, h2⟩, h1⟩, fun ⟨⟨hd, h2⟩, h1⟩ ↦ ⟨⟨hd, h1⟩, ⟨hd, h2⟩⟩⟩
      have hne_inf_μ : μ ⊓ ν ≠ μ := fun h ↦ notMem_erase (hinf_μ ▸ h ▸ hc2_mem_μ)
      have hne_inf_ν : μ ⊓ ν ≠ ν := fun h ↦ notMem_erase (hinf_ν ▸ h ▸ hc1_mem_ν)
      have hne_inf_μ_c : (μ ⊓ ν).cells ≠ μ.cells := fun h ↦ hne_inf_μ (YoungDiagram.ext h)
      have hne_inf_ν_c : (μ ⊓ ν).cells ≠ ν.cells := fun h ↦ hne_inf_ν (YoungDiagram.ext h)
      have hsup_eq : μ ⊔ ν = lam := by
        ext d; simp only [mem_cells, mem_sup, hμ_eq, hc1_cor.mem_erase_iff, hν_eq,
          hc2_cor.mem_erase_iff]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hd ↦ ?_⟩
        by_cases hd1 : d = c₁
        · exact Or.inr ⟨hd, hd1 ▸ hc12⟩
        · exact Or.inl ⟨hd, hd1⟩
      refine ⟨hinf_μ ▸ hc2_cor_μ.isStepCover_erase, hinf_ν ▸ hc1_cor_ν.isStepCover_erase,
        fun h ↦ absurd h Bool.false_ne_true,
        ⟨fun h ↦ absurd h hln, fun h ↦ absurd h.1 hne_inf_μ⟩,
        ⟨fun h ↦ absurd h hlm, fun h ↦ absurd h.1 hne_inf_ν⟩, ?_, ?_⟩
      · simp only [forwardCell, hne_inf_μ_c, hne_inf_ν_c, hmn_c, false_and, ↓reduceIte, ne_eq,
          not_false_eq_true, hsup_eq]
      · have hcard1 : lam.card = μ.card + 1 := by rw [hlam_eq1, hc1_add.card_addCell]
        have hcard2 : lam.card = ν.card + 1 := by rw [hlam_eq2, hc2_add.card_addCell]
        dsimp only; rw [hinf_μ, ← hc2_cor_μ.card_erase]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

theorem forwardCell_isStepCover_left {hasX : Bool} {ρ μ ν : YoungDiagram}
    (hμ : IsStepCover ρ μ) (hν : IsStepCover ρ ν) (hX : hasX = true → ρ = μ ∧ ρ = ν) :
    IsStepCover μ (forwardCell hasX ρ μ ν) := (forwardCell_step_aux hμ hν hX).1

theorem forwardCell_isStepCover_top {hasX : Bool} {ρ μ ν : YoungDiagram}
    (hμ : IsStepCover ρ μ) (hν : IsStepCover ρ ν) (hX : hasX = true → ρ = μ ∧ ρ = ν) :
    IsStepCover ν (forwardCell hasX ρ μ ν) := (forwardCell_step_aux hμ hν hX).2.1

theorem backwardCell_forwardCell {hasX : Bool} {ρ μ ν : YoungDiagram}
    (hμ : IsStepCover ρ μ) (hν : IsStepCover ρ ν) (hX : hasX = true → ρ = μ ∧ ρ = ν) :
    backwardCell (forwardCell hasX ρ μ ν) μ ν = (ρ, hasX) :=
  (forwardCell_step_aux hμ hν hX).2.2.2.2.1

theorem forwardCell_backwardCell {lam μ ν : YoungDiagram}
    (hμ : IsStepCover μ lam) (hν : IsStepCover ν lam) :
    forwardCell (backwardCell lam μ ν).2 (backwardCell lam μ ν).1 μ ν = lam :=
  (backwardCell_step_aux hμ hν).2.2.2.2.2.1

/-! ### Forward and Backward Growth Diagrams and Theorem 1 -/

/-- The forward growth diagram generated by a set of crosses `X : Finset (ℕ × ℕ)` with empty
partitions `⊥` on the bottom (`r = 0`) and left (`c = 0`) boundaries. -/
def forwardCorner (X : Finset (ℕ × ℕ)) : ℕ → ℕ → YoungDiagram
  | 0, _ => ⊥
  | _, 0 => ⊥
  | r + 1, c + 1 =>
    forwardCell (decide ((r, c) ∈ X))
      (forwardCorner X r c) (forwardCorner X r (c + 1)) (forwardCorner X (r + 1) c)
termination_by r c => r + c

@[simp]
theorem forwardCorner_zero_left (X : Finset (ℕ × ℕ)) (c : ℕ) :
    forwardCorner X 0 c = ⊥ := by cases c <;> simp [forwardCorner]

@[simp]
theorem forwardCorner_zero_right (X : Finset (ℕ × ℕ)) (r : ℕ) :
    forwardCorner X r 0 = ⊥ := by cases r <;> simp [forwardCorner]

theorem forwardCorner_succ_succ (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    forwardCorner X (r + 1) (c + 1) =
      forwardCell (decide ((r, c) ∈ X))
        (forwardCorner X r c) (forwardCorner X r (c + 1)) (forwardCorner X (r + 1) c) := by
  simp [forwardCorner]

private theorem forwardCorner_invariants (X : Finset (ℕ × ℕ))
    (hrow : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.1 = q.1 → p = q)
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q) :
    ∀ n r c, r + c = n →
      (c = 0 ∨ IsStepCover (forwardCorner X r (c - 1)) (forwardCorner X r c)) ∧
      (r = 0 ∨ IsStepCover (forwardCorner X (r - 1) c) (forwardCorner X r c)) ∧
      (∀ c' < c, c' = c - 1 →
        (forwardCorner X r c' = forwardCorner X r (c' + 1) ↔ ∀ r' < r, (r', c') ∉ X)) ∧
      (∀ r' < r, r' = r - 1 →
        (forwardCorner X r' c = forwardCorner X (r' + 1) c ↔ ∀ c' < c, (r', c') ∉ X)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r c _
    cases r with
    | zero =>
      refine ⟨?_, Or.inl rfl, fun c' _ _ ↦ by simp,
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      cases c with | zero => exact Or.inl rfl | succ _ => exact Or.inr (by simp)
    | succ r =>
      cases c with
      | zero =>
        refine ⟨Or.inl rfl, Or.inr (by simp), fun _ h ↦ absurd h (Nat.not_lt_zero _),
          fun r' hr' _ ↦ by simp⟩
      | succ c =>
        have hbot := ih (r + (c + 1)) (by omega) r (c + 1) rfl
        have hleft := ih ((r + 1) + c) (by omega) (r + 1) c rfl
        have hμ : IsStepCover (forwardCorner X r c) (forwardCorner X r (c + 1)) :=
          hbot.1.resolve_left (by omega)
        have hν : IsStepCover (forwardCorner X r c) (forwardCorner X (r + 1) c) :=
          hleft.2.1.resolve_left (by omega)
        have hbot_eq := hbot.2.2.1 c (Nat.lt_succ_self c) rfl
        have hleft_eq := hleft.2.2.2 r (Nat.lt_succ_self r) rfl
        have hX : decide ((r, c) ∈ X) = true →
            forwardCorner X r c = forwardCorner X r (c + 1) ∧
            forwardCorner X r c = forwardCorner X (r + 1) c := fun hm ↦ by
          have hm' := decide_eq_true_eq.mp hm
          exact ⟨hbot_eq.mpr fun r' hr' h' ↦ by have := congrArg Prod.fst (hcol h' hm' rfl); omega,
            hleft_eq.mpr fun c' hc' h' ↦ by have := congrArg Prod.snd (hrow h' hm' rfl); omega⟩
        have hsq := forwardCell_step_aux hμ hν hX
        rw [← forwardCorner_succ_succ] at hsq
        refine ⟨Or.inr hsq.2.1, Or.inr hsq.1, ?_, ?_⟩
        · intro c' _ hcc'; obtain rfl : c' = c := by omega
          rw [eq_comm, hsq.2.2.1, hbot_eq]
          simp only [decide_eq_false_iff_not]
          exact ⟨fun ⟨h1, h2⟩ r' hr' ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr').elim (h1 r') (· ▸ h2),
            fun hall ↦ ⟨fun r' hr' ↦ hall r' (Nat.lt_succ_of_lt hr'), hall r (Nat.lt_succ_self r)⟩⟩
        · intro r' _ hrr'; obtain rfl : r' = r := by omega
          rw [eq_comm, hsq.2.2.2.1, hleft_eq]
          simp only [decide_eq_false_iff_not]
          exact ⟨fun ⟨h1, h2⟩ c' hc' ↦ (Nat.lt_succ_iff_lt_or_eq.mp hc').elim (h1 c') (· ▸ h2),
            fun hall ↦ ⟨fun c' hc' ↦ hall c' (Nat.lt_succ_of_lt hc'), hall c (Nat.lt_succ_self c)⟩⟩

theorem forwardCorner_isBoundaryEmpty (C : YoungDiagram) (X : Finset (ℕ × ℕ)) :
    IsBoundaryEmpty C (fun p ↦ forwardCorner X p.1 p.2) :=
  ⟨fun _ _ ↦ forwardCorner_zero_left X _, fun _ _ ↦ forwardCorner_zero_right X _⟩

theorem forwardCorner_isGrowthC1 (C : YoungDiagram) (F : RookFilling C) :
    IsGrowthC1 C (fun p ↦ forwardCorner F.crosses p.1 p.2) := by
  have hinv := forwardCorner_invariants F.crosses F.row_inj F.col_inj
  exact ⟨fun r c _ ↦ by simpa using (hinv (r + (c + 1)) r (c + 1) rfl).1.resolve_left (by omega),
    fun r c _ ↦ by simpa using (hinv ((r + 1) + c) (r + 1) c rfl).2.1.resolve_left (by omega)⟩

theorem forwardCorner_isGrowthC2 (C : YoungDiagram) (F : RookFilling C) :
    IsGrowthC2 C F (fun p ↦ forwardCorner F.crosses p.1 p.2) := by
  have hinv := forwardCorner_invariants F.crosses F.row_inj F.col_inj
  refine ⟨fun r c _ ↦ ?_, fun r c _ ↦ ?_⟩
  · rw [(hinv (r + (c + 1)) r (c + 1) rfl).2.2.1 c (Nat.lt_succ_self c) rfl]
    exact ⟨fun hall ↦ ⟨hall, fun r' hr' ↦ by
      subst hr'
      exact ((hinv (r' + (c + 1)) r' (c + 1) rfl).2.2.1 c (Nat.lt_succ_self c) rfl).mpr
        fun r'' hr'' ↦ hall r'' (Nat.lt_succ_of_lt hr'')⟩, And.left⟩
  · rw [(hinv ((r + 1) + c) (r + 1) c rfl).2.2.2 r (Nat.lt_succ_self r) rfl]
    exact ⟨fun hall ↦ ⟨hall, fun c' hc' ↦ by
      subst hc'
      exact ((hinv ((r + 1) + c') (r + 1) c' rfl).2.2.2 r (Nat.lt_succ_self r) rfl).mpr
        fun c'' hc'' ↦ hall c'' (Nat.lt_succ_of_lt hc'')⟩, And.left⟩

/-- Predicate that `seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram` is a valid
top-right boundary labeling of the cell arrangement `C`. -/
def IsBoundaryLabeling (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram) : Prop :=
  seq 0 = ⊥ ∧ seq (Fin.last (C.colLen 0 + C.rowLen 0)) = ⊥ ∧
    ∀ i : Fin (C.colLen 0 + C.rowLen 0),
      if (boundaryWalk C i.succ).2 = (boundaryWalk C i.castSucc).2 + 1 then
        IsStepCover (seq i.castSucc) (seq i.succ)
      else
        IsStepCover (seq i.succ) (seq i.castSucc)

theorem isBoundaryLabeling_def (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram) :
    IsBoundaryLabeling C seq ↔
      seq 0 = ⊥ ∧ seq (Fin.last (C.colLen 0 + C.rowLen 0)) = ⊥ ∧
        ∀ i : Fin (C.colLen 0 + C.rowLen 0),
          if (boundaryWalk C i.succ).2 = (boundaryWalk C i.castSucc).2 + 1 then
            IsStepCover (seq i.castSucc) (seq i.succ)
          else
            IsStepCover (seq i.succ) (seq i.castSucc) :=
  Iff.rfl

theorem forwardCorner_boundary_isBoundaryLabeling (C : YoungDiagram) (F : RookFilling C) :
    IsBoundaryLabeling C (fun i ↦
      forwardCorner F.crosses (boundaryWalk C i).1 (boundaryWalk C i).2) := by
  have hC1 := forwardCorner_isGrowthC1 C F
  refine ⟨by simp [boundaryWalk_zero], by simp [boundaryWalk_last], fun i ↦ ?_⟩
  split_ifs with hhor
  · have h1 := (boundaryWalk_step_cases C i).elim (fun h ↦ h.1) fun h ↦ absurd h.2.1 (by omega)
    have hv : IsGridVertex C ((boundaryWalk C i.castSucc).1, (boundaryWalk C i.castSucc).2 + 1) :=
      by rw [← h1, ← hhor]; exact boundaryWalk_isGridVertex C i.succ
    simpa [← h1, ← hhor] using hC1.1 _ _ hv
  · have hver := boundaryWalk_step_vert_rowLen C i hhor
    have hv : IsGridVertex C ((boundaryWalk C i.succ).1 + 1, (boundaryWalk C i.succ).2) :=
      by rw [← hver.1, hver.2.1]; exact boundaryWalk_isGridVertex C i.castSucc
    simpa [← hver.1, hver.2.1] using hC1.2 _ _ hv

/-- The backward growth diagram reconstructed from a top-right boundary labeling `seq` of `C`. -/
def backwardCorner (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram) (r c : ℕ) : YoungDiagram :=
  if h : (r, c) ∈ C then
    (backwardCell (backwardCorner C seq (r + 1) (c + 1))
      (backwardCorner C seq r (c + 1)) (backwardCorner C seq (r + 1) c)).1
  else if hv : IsGridVertex C (r, c) then
    seq ⟨c + C.colLen 0 - r, boundaryIdx_lt C hv⟩
  else
    ⊥
termination_by C.colLen 0 + C.rowLen 0 - (r + c)
decreasing_by
  · have := lt_colLen_zero_of_mem h; have := lt_rowLen_zero_of_mem C h; omega
  · have := lt_colLen_zero_of_mem h; have := lt_rowLen_zero_of_mem C h; omega
  · have := lt_colLen_zero_of_mem h; have := lt_rowLen_zero_of_mem C h; omega

/-- The cross indicator reconstructed at cell `(r, c)` by backward local rules `(B1)`–`(B6)`. -/
def backwardHasX (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram) (r c : ℕ) : Bool :=
  if (r, c) ∈ C then
    (backwardCell (backwardCorner C seq (r + 1) (c + 1))
      (backwardCorner C seq r (c + 1)) (backwardCorner C seq (r + 1) c)).2
  else
    false

/-- The finset of crosses in `C` reconstructed from a boundary labeling `seq`. -/
def backwardCrosses (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram) : Finset (ℕ × ℕ) :=
  C.cells.filter fun p ↦ backwardHasX C seq p.1 p.2

@[simp]
theorem mem_backwardCrosses {C : YoungDiagram}
    {seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram} {p : ℕ × ℕ} :
    p ∈ backwardCrosses C seq ↔ p ∈ C ∧ backwardHasX C seq p.1 p.2 = true := by
  simp [backwardCrosses]

private theorem backwardCorner_mem_eq (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram) {r c : ℕ} (hmem : (r, c) ∈ C) :
    backwardCorner C seq r c = (backwardCell (backwardCorner C seq (r + 1) (c + 1))
        (backwardCorner C seq r (c + 1)) (backwardCorner C seq (r + 1) c)).1 ∧
      backwardHasX C seq r c = (backwardCell (backwardCorner C seq (r + 1) (c + 1))
        (backwardCorner C seq r (c + 1)) (backwardCorner C seq (r + 1) c)).2 :=
  ⟨by rw [backwardCorner]; simp only [hmem, ↓reduceDIte],
    by rw [backwardHasX]; simp only [hmem, ↓reduceIte]⟩

private theorem backwardCorner_notMem (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    {r c : ℕ} (hv : IsGridVertex C (r, c)) (hnot : (r, c) ∉ C) :
    backwardCorner C seq r c = seq ⟨c + C.colLen 0 - r, boundaryIdx_lt C hv⟩ := by
  rw [backwardCorner]; simp only [hnot, hv, ↓reduceDIte]

private theorem backwardCorner_boundaryWalk (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (i : Fin (C.colLen 0 + C.rowLen 0 + 1)) :
    backwardCorner C seq (boundaryWalk C i).1 (boundaryWalk C i).2 = seq i := by
  have hv : IsGridVertex C ((boundaryWalk C i).1, (boundaryWalk C i).2) :=
    boundaryWalk_isGridVertex C i
  have hnot : ((boundaryWalk C i).1, (boundaryWalk C i).2) ∉ C := boundaryWalk_notMem C i
  rw [backwardCorner_notMem C seq hv hnot]
  congr 1
  exact Fin.ext (by dsimp only; have := boundaryWalk_index_eq C i; have := hv.fst_le C; omega)

private theorem backwardCorner_cell_invariants (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) :
    ∀ m r c, (r, c) ∈ C → C.colLen 0 + C.rowLen 0 - (r + c) = m →
      IsStepCover (backwardCorner C seq r c) (backwardCorner C seq r (c + 1)) ∧
      IsStepCover (backwardCorner C seq r c) (backwardCorner C seq (r + 1) c) ∧
      IsStepCover (backwardCorner C seq r (c + 1)) (backwardCorner C seq (r + 1) (c + 1)) ∧
      IsStepCover (backwardCorner C seq (r + 1) c) (backwardCorner C seq (r + 1) (c + 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r c hmem _
    have hr_lt := lt_colLen_zero_of_mem hmem
    have hc_lt := lt_rowLen_zero_of_mem C hmem
    have hright : IsStepCover (backwardCorner C seq r (c + 1))
        (backwardCorner C seq (r + 1) (c + 1)) := by
      by_cases hrc : (r, c + 1) ∈ C
      · exact (ih (C.colLen 0 + C.rowLen 0 - (r + (c + 1))) (by omega) r (c + 1) hrc rfl).2.1
      · have htop_not : (r + 1, c + 1) ∉ C := fun h ↦ hrc (C.up_left_mem (Nat.le_succ _) le_rfl h)
        have hv1 := isGridVertex_right_of_mem C hmem
        have hv2 := isGridVertex_top_right_of_mem C hmem
        have hidx1 := boundaryWalk_boundaryIdx C hv2 htop_not
        let k : Fin (C.colLen 0 + C.rowLen 0) := ⟨c + 1 + C.colLen 0 - (r + 1), by omega⟩
        have hk_succ : k.succ = ⟨c + 1 + C.colLen 0 - r, boundaryIdx_lt C hv1⟩ :=
          Fin.ext (by dsimp [k]; omega)
        have hrow_eq : C.rowLen r = c + 1 := by
          have := mem_iff_lt_rowLen.mp hmem; have := mt mem_iff_lt_rowLen.mpr hrc; omega
        have hnot_hor : (boundaryWalk C k.succ).2 ≠ (boundaryWalk C k.castSucc).2 + 1 := by
          have hstep : boundaryWalk C k.succ = boundaryStep C (boundaryWalk C k.castSucc) := by
            simp only [boundaryWalk, Fin.val_succ, Function.iterate_succ_apply']; rfl
          have hbw : boundaryWalk C k.castSucc = (r + 1, c + 1) := hidx1
          rw [hstep, hbw]; simp [boundaryStep, hrow_eq]
        have hcov := hseq.2.2 k
        simp only [hnot_hor, ↓reduceIte] at hcov
        rw [hk_succ] at hcov
        rwa [backwardCorner_notMem C seq hv1 hrc, backwardCorner_notMem C seq hv2 htop_not]
    have htop : IsStepCover (backwardCorner C seq (r + 1) c)
        (backwardCorner C seq (r + 1) (c + 1)) := by
      by_cases hrc : (r + 1, c) ∈ C
      · exact (ih (C.colLen 0 + C.rowLen 0 - ((r + 1) + c)) (by omega) (r + 1) c hrc rfl).1
      · have htr_not : (r + 1, c + 1) ∉ C := fun h ↦ hrc (C.up_left_mem le_rfl (Nat.le_succ _) h)
        have hv1 := isGridVertex_top_of_mem C hmem
        have hv2 := isGridVertex_top_right_of_mem C hmem
        have hidx1 := boundaryWalk_boundaryIdx C hv1 hrc
        let k : Fin (C.colLen 0 + C.rowLen 0) := ⟨c + C.colLen 0 - (r + 1), by omega⟩
        have hk_succ : k.succ = ⟨c + 1 + C.colLen 0 - (r + 1), boundaryIdx_lt C hv2⟩ :=
          Fin.ext (by dsimp [k]; omega)
        have hlt_r : c < C.rowLen r := mem_iff_lt_rowLen.mp hmem
        have hhor : (boundaryWalk C k.succ).2 = (boundaryWalk C k.castSucc).2 + 1 := by
          have hstep : boundaryWalk C k.succ = boundaryStep C (boundaryWalk C k.castSucc) := by
            simp only [boundaryWalk, Fin.val_succ, Function.iterate_succ_apply']; rfl
          have hbw : boundaryWalk C k.castSucc = (r + 1, c) := hidx1
          rw [hstep, hbw]; simp [boundaryStep, hlt_r]
        have hcov := hseq.2.2 k
        simp only [hhor, ↓reduceIte] at hcov
        rw [hk_succ] at hcov
        rwa [backwardCorner_notMem C seq hv1 hrc, backwardCorner_notMem C seq hv2 htr_not]
    have hsq := backwardCell_step_aux hright htop
    rw [← (backwardCorner_mem_eq C seq hmem).1] at hsq
    exact ⟨hsq.1, hsq.2.1, hright, htop⟩

private theorem backwardCorner_zero_left_eq_bot (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) : ∀ c ≤ C.rowLen 0, backwardCorner C seq 0 c = ⊥ := by
  intro c hc; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
  induction d generalizing c with
  | zero =>
    have hce : c = C.rowLen 0 := by omega
    subst hce; simpa [boundaryWalk_last, hseq.2.1] using
      backwardCorner_boundaryWalk C seq (Fin.last (C.colLen 0 + C.rowLen 0))
  | succ d ih =>
    have hmem : (0, c) ∈ C := mem_iff_lt_rowLen.mpr (by omega)
    exact le_bot_iff.mp ((backwardCorner_cell_invariants C seq hseq _ 0 c hmem rfl).1.1.trans_eq
      (ih (c + 1) (by omega) (by omega)))

private theorem backwardCorner_zero_right_eq_bot (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) : ∀ r ≤ C.colLen 0, backwardCorner C seq r 0 = ⊥ := by
  intro r hr; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
  induction d generalizing r with
  | zero =>
    have hre : r = C.colLen 0 := by omega
    subst hre; simpa [boundaryWalk_zero, hseq.1] using backwardCorner_boundaryWalk C seq 0
  | succ d ih =>
    have hmem : (r, 0) ∈ C := mem_iff_lt_colLen.mpr (by omega)
    exact le_bot_iff.mp ((backwardCorner_cell_invariants C seq hseq _ r 0 hmem rfl).2.1.1.trans_eq
      (ih (r + 1) (by omega) (by omega)))

private theorem backwardCorner_col_card_diff (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) {c : ℕ} (hc : c < C.rowLen 0) :
    ∀ r ≤ C.colLen c,
      (backwardCorner C seq r (c + 1)).card - (backwardCorner C seq r c).card =
        ∑ r' ∈ Finset.range r, if backwardHasX C seq r' c then 1 else 0 := by
  intro r hr; induction r with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, backwardCorner_zero_left_eq_bot C seq hseq c hc.le,
      backwardCorner_zero_left_eq_bot C seq hseq (c + 1) hc, Nat.sub_self]
  | succ r ih =>
    have hmem : (r, c) ∈ C := mem_iff_lt_colLen.mpr hr
    have inv := backwardCorner_cell_invariants C seq hseq _ r c hmem rfl
    have hcard := (backwardCell_step_aux inv.2.2.1 inv.2.2.2).2.2.2.2.2.2
    obtain ⟨hbc_eq, hx_eq⟩ := backwardCorner_mem_eq C seq hmem
    rw [← hbc_eq, ← hx_eq] at hcard
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hr), hcard]

private theorem backwardCorner_row_card_diff (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) {r : ℕ} (hr : r < C.colLen 0) :
    ∀ c ≤ C.rowLen r,
      (backwardCorner C seq (r + 1) c).card - (backwardCorner C seq r c).card =
        ∑ c' ∈ Finset.range c, if backwardHasX C seq r c' then 1 else 0 := by
  intro c hc; induction c with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, backwardCorner_zero_right_eq_bot C seq hseq r hr.le,
      backwardCorner_zero_right_eq_bot C seq hseq (r + 1) hr, Nat.sub_self]
  | succ c ih =>
    have hmem : (r, c) ∈ C := mem_iff_lt_rowLen.mpr hc
    have inv := backwardCorner_cell_invariants C seq hseq _ r c hmem rfl
    have hcard := (backwardCell_step_aux inv.2.2.2 inv.2.2.1).2.2.2.2.2.2
    rw [backwardCell_symm] at hcard
    obtain ⟨hbc_eq, hx_eq⟩ := backwardCorner_mem_eq C seq hmem
    rw [← hbc_eq, ← hx_eq] at hcard
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hc), hcard]

private theorem eq_of_bool_sum_le_one {n a b : ℕ} {f : ℕ → Bool}
    (ha : a < n) (hb : b < n) (hfa : f a = true) (hfb : f b = true)
    (hle : (∑ i ∈ Finset.range n, if f i then 1 else 0) ≤ 1) : a = b := by
  by_contra hne
  have hpair : ({a, b} : Finset ℕ) ⊆ Finset.range n := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr ha
    · exact Finset.mem_range.mpr ((Finset.mem_singleton.mp hx) ▸ hb)
  have h2 := Finset.sum_le_sum_of_subset (f := fun i ↦ if f i then 1 else 0) hpair
  rw [Finset.sum_pair hne, hfa, hfb] at h2
  simp only [↓reduceIte] at h2
  omega

/-- Constructs a `RookFilling C` from any valid top-right boundary labeling `seq` of `C`. -/
def rookFillingOfBoundary (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) : RookFilling C where
  crosses := backwardCrosses C seq
  mem_cell _ hp := (mem_backwardCrosses.mp hp).1
  row_inj p q hp hq hr := by
    obtain ⟨hpC, hpX⟩ := mem_backwardCrosses.mp hp
    obtain ⟨hqC, hqX⟩ := mem_backwardCrosses.mp hq
    have hr0 := lt_colLen_zero_of_mem hpC
    have hsum := backwardCorner_row_card_diff C seq hseq hr0 (C.rowLen p.1) le_rfl
    have hlt_p : p.2 < C.rowLen p.1 := mem_iff_lt_rowLen.mp hpC
    have hlt_q : q.2 < C.rowLen p.1 := hr ▸ mem_iff_lt_rowLen.mp hqC
    have hpos : 0 < C.rowLen p.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_p
    have hcov := (backwardCorner_cell_invariants C seq hseq _ p.1 (C.rowLen p.1 - 1)
      (mem_iff_lt_rowLen.mpr (by omega)) rfl).2.2.1
    rw [Nat.sub_add_cancel hpos] at hcov
    have hle1 : (∑ c' ∈ Finset.range (C.rowLen p.1),
        if backwardHasX C seq p.1 c' then 1 else 0) ≤ 1 := by
      rw [← hsum]; have := hcov.card_le; omega
    exact Prod.ext hr (eq_of_bool_sum_le_one hlt_p hlt_q hpX (hr ▸ hqX) hle1)
  col_inj p q hp hq hc := by
    obtain ⟨hpC, hpX⟩ := mem_backwardCrosses.mp hp
    obtain ⟨hqC, hqX⟩ := mem_backwardCrosses.mp hq
    have hc0 := lt_rowLen_zero_of_mem C hpC
    have hsum := backwardCorner_col_card_diff C seq hseq hc0 (C.colLen p.2) le_rfl
    have hlt_p : p.1 < C.colLen p.2 := mem_iff_lt_colLen.mp hpC
    have hlt_q : q.1 < C.colLen p.2 := hc ▸ mem_iff_lt_colLen.mp hqC
    have hpos : 0 < C.colLen p.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_p
    have hcov := (backwardCorner_cell_invariants C seq hseq _ (C.colLen p.2 - 1) p.2
      (mem_iff_lt_colLen.mpr (by omega)) rfl).2.2.2
    rw [Nat.sub_add_cancel hpos] at hcov
    have hle1 : (∑ r' ∈ Finset.range (C.colLen p.2),
        if backwardHasX C seq r' p.2 then 1 else 0) ≤ 1 := by
      rw [← hsum]; have := hcov.card_le; omega
    exact Prod.ext (eq_of_bool_sum_le_one hlt_p hlt_q hpX (hc ▸ hqX) hle1) hc

theorem backwardCorner_eq_forwardCorner (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) :
    ∀ n r c, r + c = n → IsGridVertex C (r, c) →
      backwardCorner C seq r c = forwardCorner (backwardCrosses C seq) r c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r c _ hv
    cases r with
    | zero =>
      rw [forwardCorner_zero_left, backwardCorner_zero_left_eq_bot C seq hseq c
        ((isGridVertex_zero_left C c).mp hv)]
    | succ r =>
      cases c with
      | zero =>
        rw [forwardCorner_zero_right, backwardCorner_zero_right_eq_bot C seq hseq (r + 1)
          (hv.fst_le C)]
      | succ c =>
        have hmem : (r, c) ∈ C := mem_of_isGridVertex_succ_succ C hv
        have ih0 := ih (r + c) (by omega) r c rfl (isGridVertex_of_mem C hmem)
        have ih1 := ih (r + (c + 1)) (by omega) r (c + 1) rfl (isGridVertex_right_of_mem C hmem)
        have ih2 := ih ((r + 1) + c) (by omega) (r + 1) c rfl (isGridVertex_top_of_mem C hmem)
        have inv := backwardCorner_cell_invariants C seq hseq _ r c hmem rfl
        have hfwd := forwardCell_backwardCell inv.2.2.1 inv.2.2.2
        obtain ⟨hbc_eq, hx_eq⟩ := backwardCorner_mem_eq C seq hmem
        have hx_dec : decide ((r, c) ∈ backwardCrosses C seq) = backwardHasX C seq r c := by
          cases hb : backwardHasX C seq r c <;> simp [mem_backwardCrosses, hmem, hb]
        rw [forwardCorner_succ_succ, hx_dec, ← ih0, ← ih1, ← ih2]
        rw [← hbc_eq, ← hx_eq] at hfwd
        exact hfwd.symm

private theorem backwardCell_forwardCorner_cell (C : YoungDiagram) (F : RookFilling C)
    {r c : ℕ} (hmem : (r, c) ∈ C) :
    backwardCell (forwardCorner F.crosses (r + 1) (c + 1))
      (forwardCorner F.crosses r (c + 1)) (forwardCorner F.crosses (r + 1) c) =
      (forwardCorner F.crosses r c, decide ((r, c) ∈ F.crosses)) := by
  have hC1 := forwardCorner_isGrowthC1 C F
  have hinv := forwardCorner_invariants F.crosses F.row_inj F.col_inj
  have hbot := hC1.1 r c (isGridVertex_right_of_mem C hmem)
  have hleft := hC1.2 r c (isGridVertex_top_of_mem C hmem)
  have hbot_eq := (hinv (r + (c + 1)) r (c + 1) rfl).2.2.1 c (Nat.lt_succ_self c) rfl
  have hleft_eq := (hinv ((r + 1) + c) (r + 1) c rfl).2.2.2 r (Nat.lt_succ_self r) rfl
  have hX : decide ((r, c) ∈ F.crosses) = true →
      forwardCorner F.crosses r c = forwardCorner F.crosses r (c + 1) ∧
      forwardCorner F.crosses r c = forwardCorner F.crosses (r + 1) c := fun hx ↦ by
    have hm := decide_eq_true_eq.mp hx
    exact ⟨hbot_eq.mpr fun r' hr' hf ↦ by have := congrArg Prod.fst (F.col_inj hf hm rfl); omega,
      hleft_eq.mpr fun c' hc' hf ↦ by have := congrArg Prod.snd (F.row_inj hf hm rfl); omega⟩
  rw [forwardCorner_succ_succ]
  exact backwardCell_forwardCell hbot hleft hX

private theorem backwardCorner_forwardCorner (C : YoungDiagram) (F : RookFilling C) :
    ∀ m r c, IsGridVertex C (r, c) → C.colLen 0 + C.rowLen 0 - (r + c) = m →
      backwardCorner C (fun i ↦
        forwardCorner F.crosses (boundaryWalk C i).1 (boundaryWalk C i).2) r c =
        forwardCorner F.crosses r c := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r c hv _
    set seq := fun i ↦ forwardCorner F.crosses (boundaryWalk C i).1 (boundaryWalk C i).2
    by_cases hmem : (r, c) ∈ C
    · have ih0 := ih (C.colLen 0 + C.rowLen 0 - ((r + 1) + (c + 1)))
        (by have := lt_colLen_zero_of_mem hmem; have := lt_rowLen_zero_of_mem C hmem; omega)
        (r + 1) (c + 1) (isGridVertex_top_right_of_mem C hmem) rfl
      have ih1 := ih (C.colLen 0 + C.rowLen 0 - (r + (c + 1)))
        (by have := lt_colLen_zero_of_mem hmem; have := lt_rowLen_zero_of_mem C hmem; omega)
        r (c + 1) (isGridVertex_right_of_mem C hmem) rfl
      have ih2 := ih (C.colLen 0 + C.rowLen 0 - ((r + 1) + c))
        (by have := lt_colLen_zero_of_mem hmem; have := lt_rowLen_zero_of_mem C hmem; omega)
        (r + 1) c (isGridVertex_top_of_mem C hmem) rfl
      rw [(backwardCorner_mem_eq C seq hmem).1, ih0, ih1, ih2,
        backwardCell_forwardCorner_cell C F hmem]
    · rw [backwardCorner_notMem C seq hv hmem]
      dsimp only [seq]
      rw [boundaryWalk_boundaryIdx C hv hmem]

theorem backwardCrosses_forwardCorner (C : YoungDiagram) (F : RookFilling C) :
    backwardCrosses C (fun i ↦
      forwardCorner F.crosses (boundaryWalk C i).1 (boundaryWalk C i).2) = F.crosses := by
  set seq := fun i ↦ forwardCorner F.crosses (boundaryWalk C i).1 (boundaryWalk C i).2
  ext ⟨r, c⟩
  rw [mem_backwardCrosses]
  have hbx : ∀ hmem : (r, c) ∈ C,
      backwardHasX C seq r c = decide ((r, c) ∈ F.crosses) := fun hmem ↦ by
    rw [(backwardCorner_mem_eq C seq hmem).2,
      backwardCorner_forwardCorner C F _ (r + 1) (c + 1) (isGridVertex_top_right_of_mem C hmem) rfl,
      backwardCorner_forwardCorner C F _ r (c + 1) (isGridVertex_right_of_mem C hmem) rfl,
      backwardCorner_forwardCorner C F _ (r + 1) c (isGridVertex_top_of_mem C hmem) rfl,
      backwardCell_forwardCorner_cell C F hmem]
  exact ⟨fun ⟨hmem, h⟩ ↦ decide_eq_true_eq.mp ((hbx hmem).symm.trans h),
    fun hmemF ↦ ⟨F.mem_cell hmemF, (hbx (F.mem_cell hmemF)).trans (decide_eq_true_eq.mpr hmemF)⟩⟩

/-- **Fomin's growth-diagram bijection (Theorem 1)**: rook fillings of `C` correspond bijectively
to valid top-right boundary labelings of `C`. -/
def rookFillingEquivBoundary (C : YoungDiagram) :
    RookFilling C ≃ { seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram //
      IsBoundaryLabeling C seq } where
  toFun F :=
    ⟨fun i ↦ forwardCorner F.crosses (boundaryWalk C i).1 (boundaryWalk C i).2,
      forwardCorner_boundary_isBoundaryLabeling C F⟩
  invFun s := rookFillingOfBoundary C s.1 s.2
  left_inv F := RookFilling.ext (backwardCrosses_forwardCorner C F)
  right_inv s := Subtype.ext (funext fun i ↦ by
    change forwardCorner (backwardCrosses C s.1) (boundaryWalk C i).1 (boundaryWalk C i).2 = s.1 i
    have hv : IsGridVertex C ((boundaryWalk C i).1, (boundaryWalk C i).2) :=
      boundaryWalk_isGridVertex C i
    rw [← backwardCorner_eq_forwardCorner C s.1 s.2 _ _ _ rfl hv,
      backwardCorner_boundaryWalk])

@[simp]
theorem rookFillingEquivBoundary_apply (C : YoungDiagram) (F : RookFilling C)
    (i : Fin (C.colLen 0 + C.rowLen 0 + 1)) :
    (rookFillingEquivBoundary C F).1 i =
      forwardCorner F.crosses (boundaryWalk C i).1 (boundaryWalk C i).2 := rfl

/-- Along a horizontal boundary step `i` above column `c`, the boundary label strictly increases
iff column `c` contains a cross of `F`. -/
theorem rookFillingEquivBoundary_step_horiz_lt_iff (C : YoungDiagram) (F : RookFilling C)
    (i : Fin (C.colLen 0 + C.rowLen 0))
    (hhor : (boundaryWalk C i.succ).2 = (boundaryWalk C i.castSucc).2 + 1) :
    (rookFillingEquivBoundary C F).1 i.castSucc < (rookFillingEquivBoundary C F).1 i.succ ↔
      ∃ r < C.colLen (boundaryWalk C i.castSucc).2,
        (r, (boundaryWalk C i.castSucc).2) ∈ F.crosses := by
  have h1 := (boundaryWalk_step_cases C i).elim (fun h ↦ h.1) fun h ↦ absurd h.2.1 (by omega)
  have hcol := boundaryWalk_step_horiz_colLen C i hhor
  have hv : IsGridVertex C ((boundaryWalk C i.castSucc).1, (boundaryWalk C i.castSucc).2 + 1) :=
    by rw [← h1, ← hhor]; exact boundaryWalk_isGridVertex C i.succ
  have hcov := (forwardCorner_isGrowthC1 C F).1 _ _ hv
  have heq := (forwardCorner_invariants F.crosses F.row_inj F.col_inj
    ((boundaryWalk C i.castSucc).1 + ((boundaryWalk C i.castSucc).2 + 1))
    (boundaryWalk C i.castSucc).1 ((boundaryWalk C i.castSucc).2 + 1) rfl).2.2.1
    (boundaryWalk C i.castSucc).2 (Nat.lt_succ_self _) rfl
  simp only [rookFillingEquivBoundary_apply]
  rw [h1, hhor]
  exact ⟨fun hlt ↦ by_contra fun hno ↦ hlt.ne (heq.mpr fun r' hr' ↦
      by push Not at hno; exact hno r' (hcol.1 ▸ hr')),
    fun ⟨r, hr, hrm⟩ ↦ lt_of_le_of_ne hcov.1 fun heq' ↦ heq.mp heq' r (hcol.1.symm ▸ hr) hrm⟩

/-- Along a vertical boundary step `i` to the right of row `r`, the boundary label strictly
decreases iff row `r` contains a cross of `F`. -/
theorem rookFillingEquivBoundary_step_vert_lt_iff (C : YoungDiagram) (F : RookFilling C)
    (i : Fin (C.colLen 0 + C.rowLen 0))
    (hver : (boundaryWalk C i.succ).2 ≠ (boundaryWalk C i.castSucc).2 + 1) :
    (rookFillingEquivBoundary C F).1 i.succ < (rookFillingEquivBoundary C F).1 i.castSucc ↔
      ∃ c < C.rowLen (boundaryWalk C i.succ).1,
        ((boundaryWalk C i.succ).1, c) ∈ F.crosses := by
  have hst := boundaryWalk_step_vert_rowLen C i hver
  have hv : IsGridVertex C ((boundaryWalk C i.succ).1 + 1, (boundaryWalk C i.succ).2) :=
    by rw [← hst.1, hst.2.1]; exact boundaryWalk_isGridVertex C i.castSucc
  have hcov := (forwardCorner_isGrowthC1 C F).2 _ _ hv
  have heq := (forwardCorner_invariants F.crosses F.row_inj F.col_inj
    (((boundaryWalk C i.succ).1 + 1) + (boundaryWalk C i.succ).2)
    ((boundaryWalk C i.succ).1 + 1) (boundaryWalk C i.succ).2 rfl).2.2.2
    (boundaryWalk C i.succ).1 (Nat.lt_succ_self _) rfl
  simp only [rookFillingEquivBoundary_apply]
  rw [hst.1, ← hst.2.1]
  exact ⟨fun hlt ↦ by_contra fun hno ↦ hlt.ne (heq.mpr fun c' hc' ↦
      by push Not at hno; exact hno c' (hst.2.2.1 ▸ hc')),
    fun ⟨c, hc, hcm⟩ ↦ lt_of_le_of_ne hcov.1 fun heq' ↦ heq.mp heq' c (hst.2.2.1.symm ▸ hc) hcm⟩

/-! ### Concrete Non-Vacuity and Figure Witnesses -/

private theorem forwardCorner_bot_of_forall_notMem (X : Finset (ℕ × ℕ)) :
    ∀ r c, (∀ r' < r, ∀ c' < c, (r', c') ∉ X) → forwardCorner X r c = ⊥
  | 0, _, _ => forwardCorner_zero_left X _
  | _, 0, _ => forwardCorner_zero_right X _
  | r + 1, c + 1, h => by
    rw [forwardCorner_succ_succ,
      forwardCorner_bot_of_forall_notMem X r c fun r' hr c' hc ↦ h r' (by omega) c' (by omega),
      forwardCorner_bot_of_forall_notMem X r (c + 1) fun r' hr c' hc ↦ h r' (by omega) c' hc,
      forwardCorner_bot_of_forall_notMem X (r + 1) c fun r' hr c' hc ↦ h r' hr c' (by omega)]
    simp [h r (Nat.lt_succ_self r) c (Nat.lt_succ_self c)]

/-- Concrete verification of Krattenthaler's growth diagram example (`[5, 3, 3, 2, 2, 1]` with
crosses at `(0, 4)`, `(1, 1)`, `(3, 0)`): its corner `(4, 2)` carries the partition `(1, 1)`, its
corner `(1, 5)` carries `(1)`, and its boundary labeling round-trips through
`rookFillingEquivBoundary`. -/
theorem krattenthaler_witness :
    let C : YoungDiagram := ofRowLens [5, 3, 3, 2, 2, 1] (by decide)
    let F : RookFilling C :=
      { crosses := {(0, 4), (1, 1), (3, 0)}
        mem_cell p hp := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> simp [C, mem_ofRowLens]
        row_inj p q hp hq h1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first | rfl | (simp at h1)
        col_inj p q hp hq h2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first | rfl | (simp at h2) }
    (forwardCorner F.crosses 4 2).rowLens = [1, 1] ∧
      (forwardCorner F.crosses 1 5).rowLens = [1] ∧
      (rookFillingEquivBoundary C).symm (rookFillingEquivBoundary C F) = F := by
  intro C F
  set X := F.crosses
  have h0 : (⊥ : YoungDiagram).IsAddable (0, 0) := by simpa using isAddable_zero_rowLen ⊥
  have hr0 : ((⊥ : YoungDiagram).addCell (0, 0)).rowLen 0 = 1 := by
    rw [h0.rowLen_addCell]; simp
  have h1a : ((⊥ : YoungDiagram).addCell (0, 0)).IsAddable (1, 0) :=
    isAddable_iff_rowLen.mpr ⟨by rw [h0.rowLen_addCell]; simp, fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [hr0]; exact Nat.zero_lt_one⟩
  have h1 : (⊥ : YoungDiagram).addCell (0, 0) = ofRowLens [1] (by decide) :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [← getD_rowLens (ofRowLens [1] _), rowLens_ofRowLens_eq_self (by decide),
        h0.rowLen_addCell]
      cases i <;> simp)
  have h11 : ((⊥ : YoungDiagram).addCell (0, 0)).addCell (1, 0) =
      ofRowLens [1, 1] (by decide) :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [← getD_rowLens (ofRowLens [1, 1] _), rowLens_ofRowLens_eq_self (by decide),
        h1a.rowLen_addCell, h0.rowLen_addCell]
      rcases i with _ | _ | i <;> simp)
  have h14 : forwardCorner X 1 4 = ⊥ :=
    forwardCorner_bot_of_forall_notMem X 1 4 fun r' hr c' hc ↦ by simp [X, F]; omega
  have h15 : forwardCorner X 1 5 = (⊥ : YoungDiagram).addCell (0, 0) := by
    rw [forwardCorner_succ_succ, h14, forwardCorner_zero_left, forwardCorner_zero_left]
    simp [X, F, forwardCell]
  have h21 : forwardCorner X 2 1 = ⊥ :=
    forwardCorner_bot_of_forall_notMem X 2 1 fun r' hr c' hc ↦ by simp [X, F]; omega
  have h31 : forwardCorner X 3 1 = ⊥ :=
    forwardCorner_bot_of_forall_notMem X 3 1 fun r' hr c' hc ↦ by simp [X, F]; omega
  have h41 : forwardCorner X 4 1 = (⊥ : YoungDiagram).addCell (0, 0) := by
    rw [forwardCorner_succ_succ, h31, forwardCorner_zero_right]; simp [X, F, forwardCell]
  have h22 : forwardCorner X 2 2 = (⊥ : YoungDiagram).addCell (0, 0) := by
    rw [forwardCorner_succ_succ, h21,
      forwardCorner_bot_of_forall_notMem X 1 1 fun r' hr c' hc ↦ by simp [X, F]; omega,
      forwardCorner_bot_of_forall_notMem X 1 2 fun r' hr c' hc ↦ by simp [X, F]; omega]
    simp [X, F, forwardCell]
  have hbot_c : (⊥ : YoungDiagram).cells = ∅ := rfl
  have hcells : ((⊥ : YoungDiagram).addCell (0, 0)).cells = {(0, 0)} := by
    simp [h0.cells_addCell_eq_insert, hbot_c]
  have hne : (∅ : Finset (ℕ × ℕ)) ≠ {(0, 0)} := Ne.symm (Finset.singleton_ne_empty _)
  have h32 : forwardCorner X 3 2 = (⊥ : YoungDiagram).addCell (0, 0) := by
    rw [forwardCorner_succ_succ, h21, h22, h31]
    have hnot : decide ((2, 1) ∈ X) = false := by decide
    rw [hnot]; simp only [forwardCell, hbot_c, hcells, hne, false_and, ↓reduceIte]
  have h42 : forwardCorner X 4 2 = ((⊥ : YoungDiagram).addCell (0, 0)).addCell (1, 0) := by
    rw [forwardCorner_succ_succ, h31, h32, h41]
    have hlen : ((⊥ : YoungDiagram).addCell (0, 0)).rowLen 1 = 0 := by
      rw [h0.rowLen_addCell]; simp
    have hnot : decide ((3, 1) ∈ X) = false := by decide
    rw [hnot]; simp only [forwardCell, hbot_c, hcells, hne, and_self, ↓reduceIte, ne_eq,
      not_true_eq_false, Finset.sdiff_empty, Finset.sum_singleton, Nat.zero_add, hlen]
  refine ⟨?_, ?_, (rookFillingEquivBoundary C).left_inv F⟩
  · rw [h42, h11, rowLens_ofRowLens_eq_self (by decide)]
  · rw [h15, h1, rowLens_ofRowLens_eq_self (by decide)]

/-- Nontriviality and negative witnesses on the `2 × 2` cell arrangement: two distinct rook
fillings exist, while a non-empty-endpoint sequence fails `IsBoundaryLabeling`. -/
theorem twoByTwo_witnesses :
    let box2 : YoungDiagram := ofRowLens [2, 2] (by decide)
    Nontrivial (RookFilling box2) ∧
      ¬ IsBoundaryLabeling box2 (fun _ ↦ ofRowLens [1] (by decide)) := by
  intro box2
  refine ⟨⟨⟨RookFilling.empty box2, ⟨{(0, 0), (1, 1)}, fun p hp ↦ ?_, fun p q hp hq h1 ↦ ?_,
    fun p q hp hq h2 ↦ ?_⟩, fun h ↦ ?_⟩⟩, fun h ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [box2, mem_ofRowLens]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | rfl | (simp at h1)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | rfl | (simp at h2)
  · have hmem := congrArg RookFilling.crosses h
    simp only [RookFilling.crosses_empty] at hmem
    exact Finset.notMem_empty (0, 0) (hmem ▸ Finset.mem_insert_self _ _)
  · have h0 := congrArg YoungDiagram.card h.1
    have hbot : (⊥ : YoungDiagram).card = 0 := Finset.card_empty
    rw [← sum_rowLens_eq_card, rowLens_ofRowLens_eq_self (by decide), hbot] at h0
    simp at h0

end YoungDiagram
