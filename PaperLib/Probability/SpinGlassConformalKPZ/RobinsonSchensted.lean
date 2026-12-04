module
public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth
/-!
# Semistandard Young Tableaux, Schensted Row Insertion, and the RSK Correspondence
Pure-formalization under standard Lean axioms of semistandard Young tableaux (`SSYT`),
Gelfand–Tsetlin interlacing,
Schensted row bumping/unbumping, the RSK bijection (`rskEquiv`), and Schensted's first-row theorem
identifying $\lambda_1$ with `directedLastPassageTime`. -/
@[expose] public section
open Finset Function
open List (pairwise_cons pairwise_append pairwise_singleton pairwise_replicate pairwise_iff_getElem
  pairwise_flatMap pairwise_lt_finRange getElem_set_self getElem_set_of_ne getElem_append_left
  getElem_append_right getElem_of_mem getElem_mem getElem_dropLast getElem_finRange getElem_take
  getElem_drop length_append length_singleton length_set length_cons length_dropLast length_nil
  length_flatMap length_replicate length_ofFn length_filter_le count_append count_singleton
  count_cons count_replicate count_flatMap sublist_append_iff sublist_append_left
  sublist_append_right sublist_nil dropLast_sublist dropLast_append_getLast flatMap_append
  flatMap_singleton map_append map_replicate map_flatMap finRange mem_finRange mem_append
  mem_replicate mem_flatMap getLast_eq_getElem getLast_mem getLast?_eq_some_getLast
  getLast?_eq_none_iff filter_eq_nil_iff)
namespace ProbabilityTheory
/-! ### 1. Semistandard Young Tableaux and Gelfand–Tsetlin Interlacing -/
section SSYT
/-- A semistandard Young tableau with at most `N` rows and entries in `Fin K`: each row is
weakly increasing and each column is strictly increasing. -/
@[ext] structure SSYT (K N : ℕ) where
  /-- The rows of the tableau, indexed by `Fin N`. -/
  rows : Fin N → List (Fin K)
  /-- Each row is weakly increasing. -/
  row_sorted : ∀ i : Fin N, (rows i).Pairwise (· ≤ ·)
  /-- Columns are strictly increasing from top to bottom. -/
  col_strict : ∀ (i j : Fin N), i < j → ∀ (c : ℕ) (hcj : c < (rows j).length),
    ∃ (hci : c < (rows i).length), (rows i)[c]'hci < (rows j)[c]'hcj
instance (K N : ℕ) : DecidableEq (SSYT K N) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.rows = T₂.rows) ⟨SSYT.ext, congrArg SSYT.rows⟩
private lemma update_restore {α β : Type*} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    update (update f k v) k (f k) = f :=
  funext fun i ↦ if hi : i = k then (by subst hi; simp) else (by simp [update_of_ne hi])
/-- Column-strict domination between two rows `r` (above) and `s` (below). -/
def RowColStrict {K : ℕ} (r s : List (Fin K)) : Prop :=
  ∀ (c : ℕ) (hcs : c < s.length), ∃ (hcr : c < r.length), r[c]'hcr < s[c]'hcs
lemma RowColStrict.trans {K : ℕ} {r s t : List (Fin K)}
    (hrs : RowColStrict r s) (hst : RowColStrict s t) : RowColStrict r t := fun c hct ↦
  let ⟨hcs, hst'⟩ := hst c hct; let ⟨hcr, hrs'⟩ := hrs c hcs; ⟨hcr, lt_trans hrs' hst'⟩
lemma rowColStrict_of_adj {K N : ℕ} {rows : Fin N → List (Fin K)}
    (hadj : ∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (rows ⟨m, by omega⟩) (rows ⟨m + 1, hm⟩)) :
    ∀ (i j : Fin N), i < j → RowColStrict (rows i) (rows j) := fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
  induction b with | zero => exact absurd hab (by simp [Fin.lt_def]) | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (show a < b + 1 from hab)) with rfl | hlt
    exacts [hadj a hb, (ih (by omega) (Fin.mk_lt_mk.mpr hlt)).trans (hadj b hb)]
lemma pairwise_update {K N : ℕ} {rows : Fin N → List (Fin K)}
    (hsort : ∀ i : Fin N, (rows i).Pairwise (· ≤ ·)) (k : Fin N) (r' : List (Fin K))
    (hr' : r'.Pairwise (· ≤ ·)) : ∀ i : Fin N, (update rows k r' i).Pairwise (· ≤ ·) :=
  fun i ↦ if hi : i = k then (by subst hi; simpa using hr')
    else (by rw [update_of_ne hi]; exact hsort i)
lemma rowColStrict_update {K N : ℕ} {rows : Fin N → List (Fin K)}
    (hadj : ∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (rows ⟨m, by omega⟩) (rows ⟨m + 1, hm⟩))
    (k : Fin N) (r' : List (Fin K))
    (hbelow : ∀ hk : k.1 + 1 < N, RowColStrict r' (rows ⟨k.1 + 1, hk⟩))
    (habove : ∀ hk : 0 < k.1, RowColStrict (rows ⟨k.1 - 1, by omega⟩) r') :
    ∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (update rows k r' ⟨m, by omega⟩)
      (update rows k r' ⟨m + 1, hm⟩) := fun m hm ↦ by
  by_cases hm1 : (⟨m, by omega⟩ : Fin N) = k
  · have hne2 : (⟨m + 1, hm⟩ : Fin N) ≠ k := fun h ↦ by
      have := congrArg Fin.val (hm1.trans h.symm); dsimp at this; omega
    have hv : m = k.1 := congrArg Fin.val hm1; rw [hm1, update_self, update_of_ne hne2]
    simpa [hv] using hbelow (by omega)
  · by_cases hm2 : (⟨m + 1, hm⟩ : Fin N) = k
    · have hv : m + 1 = k.1 := congrArg Fin.val hm2; rw [update_of_ne hm1, hm2, update_self]
      simpa [show k.1 - 1 = m by omega] using habove (by omega)
    · rw [update_of_ne hm1, update_of_ne hm2]; exact hadj m hm
/-- The empty semistandard Young tableau with `N` empty rows. -/
def SSYT.empty (K N : ℕ) : SSYT K N :=
  ⟨fun _ ↦ [], fun _ ↦ List.Pairwise.nil, fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
@[simp] lemma SSYT.empty_rows (K N : ℕ) (i : Fin N) : (SSYT.empty K N).rows i = [] := rfl
/-- The partition shape $\lambda(T) : \mathrm{Fin}\, N \to \mathbb{N}$ of `T`. -/
def SSYT.shape {K N : ℕ} (T : SSYT K N) : Fin N → ℕ := fun i ↦ (T.rows i).length
lemma SSYT.shape_def {K N : ℕ} (T : SSYT K N) (i : Fin N) : T.shape i = (T.rows i).length := rfl
@[simp] lemma SSYT.empty_shape (K N : ℕ) : (SSYT.empty K N).shape = 0 := rfl
/-- The total number of boxes $|T| = \sum_i \lambda_i(T)$ in `T`. -/
def SSYT.weight {K N : ℕ} (T : SSYT K N) : ℕ := ∑ i : Fin N, (T.rows i).length
lemma SSYT.weight_eq_sum_shape {K N : ℕ} (T : SSYT K N) : T.weight = ∑ i : Fin N, T.shape i := rfl
@[simp] lemma SSYT.empty_weight (K N : ℕ) : (SSYT.empty K N).weight = 0 := by simp [SSYT.weight]
/-- The number of occurrences of entry `a : Fin K` in `T`. -/
def SSYT.entryCount {K N : ℕ} (T : SSYT K N) (a : Fin K) : ℕ := ∑ i : Fin N, (T.rows i).count a
@[simp] lemma SSYT.empty_entryCount (K N) (a : Fin K) : (SSYT.empty K N).entryCount a = 0 := by
  simp [SSYT.entryCount]
/-- The Gelfand–Tsetlin subshape $\lambda^{(k)}(T)$ counting entries `< k` in each row of `T`. -/
def SSYT.subShape {K N : ℕ} (T : SSYT K N) (k : ℕ) : Fin N → ℕ :=
  fun i ↦ ((T.rows i).filter (fun x : Fin K ↦ decide (x.1 < k))).length
lemma SSYT.subShape_def {K N : ℕ} (T : SSYT K N) (k : ℕ) (i : Fin N) :
    T.subShape k i = ((T.rows i).filter (fun x : Fin K ↦ decide (x.1 < k))).length := rfl
@[simp] lemma SSYT.empty_subShape (K N k : ℕ) : (SSYT.empty K N).subShape k = 0 := rfl
@[simp] lemma SSYT.subShape_zero {K N} (T : SSYT K N) (i : Fin N) : T.subShape 0 i = 0 := by
  simp [SSYT.subShape_def]
@[simp] lemma SSYT.subShape_self {K N} (T : SSYT K N) (i : Fin N) : T.subShape K i = T.shape i := by
  simp only [SSYT.subShape_def, SSYT.shape_def,
    List.filter_eq_self.mpr fun (x : Fin K) _ ↦ decide_eq_true x.2]
private lemma pairwise_le_getElem {α : Type*} [Preorder α] {l : List α}
    (hl : l.Pairwise (· ≤ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    l[i]'(Nat.lt_of_le_of_lt hij hj) ≤ l[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | h; exacts [le_rfl, (pairwise_iff_getElem.mp hl) i j _ hj h]
/-- Row lengths of a semistandard Young tableau are nonincreasing. -/
theorem SSYT.shape_antitone {K N : ℕ} (T : SSYT K N) : Antitone T.shape := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
  rcases Nat.eq_zero_or_pos (T.rows j).length with h0 | hpos; · simp [SSYT.shape_def, h0]
  obtain ⟨hci, _⟩ := T.col_strict i j hlt ((T.rows j).length - 1) (by omega)
  simp only [SSYT.shape_def]; omega
/-- Every entry in row `i` of a semistandard Young tableau has value at least `i`. -/
theorem SSYT.le_val_of_getElem {K N : ℕ} (T : SSYT K N) :
    ∀ (i : Fin N) (c : ℕ) (hc : c < (T.rows i).length), i.1 ≤ ((T.rows i)[c]'hc).1 :=
  fun ⟨m, hm⟩ ↦ by induction m with | zero => exact fun _ _ ↦ Nat.zero_le _ | succ m ih =>
    intro c hc
    obtain ⟨hc', hs⟩ := T.col_strict ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega)) c hc
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (by omega) c hc') hs)
lemma SSYT.le_val_of_mem {K N : ℕ} (T : SSYT K N) (i : Fin N) {x : Fin K} (hx : x ∈ T.rows i) :
    i.1 ≤ x.1 := let ⟨c, hc, h⟩ := getElem_of_mem hx; h ▸ T.le_val_of_getElem i c hc
lemma SSYT.rows_eq_nil_of_le {K N : ℕ} (T : SSYT K N) {i : Fin N} (hi : K ≤ i.1) :
    T.rows i = [] := by cases h : T.rows i with
  | nil => rfl | cons x _ => have := T.le_val_of_mem i (h ▸ List.mem_cons_self); omega
/-- Summing entry counts over all values in `Fin K` yields the total weight of `T`. -/
theorem SSYT.sum_entryCount {K N : ℕ} (T : SSYT K N) : ∑ a : Fin K, T.entryCount a = T.weight := by
  simp only [SSYT.entryCount, SSYT.weight]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  induction T.rows i with | nil => simp | cons x xs ih =>
    simp only [count_cons, length_cons, sum_add_distrib, ih, beq_iff_eq, sum_ite_eq, mem_univ,
      ↓reduceIte]
private lemma filter_lt_iff_of_pairwise {K : ℕ} {l : List (Fin K)} (hl : l.Pairwise (· ≤ ·))
    (k : ℕ) : ∀ (c : ℕ) (hc : c < l.length),
      (l[c]'hc).1 < k ↔ c < (l.filter (fun x : Fin K ↦ decide (x.1 < k))).length := by
  induction l with | nil => intro c hc; simp at hc | cons a xs ih =>
    have ⟨ha, hxs⟩ := pairwise_cons.mp hl; intro c hc; by_cases hak : a.1 < k
    · simp only [List.filter_cons, decide_eq_true hak, ↓reduceIte, length_cons]
      cases c with
      | zero => simp [hak]
      | succ c' => simpa using ih hxs c' (Nat.lt_of_succ_lt_succ hc)
    · have hnil : xs.filter (fun x : Fin K ↦ decide (x.1 < k)) = [] :=
        filter_eq_nil_iff.mpr fun b hb ↦ by
          have : a.1 ≤ b.1 := ha b hb; simp [decide_eq_false (by omega : ¬ b.1 < k)]
      simp only [List.filter_cons, decide_eq_false hak, Bool.false_eq_true, ↓reduceIte, hnil,
        length_nil, Nat.not_lt_zero, iff_false]
      cases c with | zero => exact hak | succ c' =>
        have : a.1 ≤ (xs[c']'(Nat.lt_of_succ_lt_succ hc)).1 := ha _ (getElem_mem _)
        simp only [List.getElem_cons_succ]; omega
lemma SSYT.getElem_lt_iff_lt_subShape {K N : ℕ} (T : SSYT K N) (k : ℕ) (i : Fin N) (c : ℕ)
    (hc : c < (T.rows i).length) : ((T.rows i)[c]'hc).1 < k ↔ c < T.subShape k i :=
  filter_lt_iff_of_pairwise (T.row_sorted i) k c hc
lemma SSYT.subShape_mono {K N : ℕ} (T : SSYT K N) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin N) :
    T.subShape k₁ i ≤ T.subShape k₂ i := by
  by_contra hlt; have hlen : T.subShape k₁ i ≤ (T.rows i).length := length_filter_le _ _
  have h1 := (T.getElem_lt_iff_lt_subShape k₁ i _ (by omega)).mpr (Nat.lt_of_not_ge hlt)
  exact Nat.lt_irrefl _ ((T.getElem_lt_iff_lt_subShape k₂ i _ (by omega)).mp (by omega))
/-- Gelfand–Tsetlin interlacing: for `i < j`, $\lambda^{(k+1)}_j(T) \le \lambda^{(k)}_i(T)$. -/
theorem SSYT.subShape_interlace {K N : ℕ} (T : SSYT K N) (k : ℕ) {i j : Fin N} (hij : i < j) :
    T.subShape (k + 1) j ≤ T.subShape k i := by
  by_contra hgt; have hlenj : T.subShape (k + 1) j ≤ (T.rows j).length := length_filter_le _ _
  obtain ⟨hci, hs⟩ := T.col_strict i j hij (T.subShape k i) (by omega)
  have hltj := (T.getElem_lt_iff_lt_subShape (k + 1) j _ (by omega)).mpr (Nat.lt_of_not_ge hgt)
  have hlti : ((T.rows i)[T.subShape k i]'hci).1 < k := lt_of_lt_of_le hs (by omega)
  exact Nat.lt_irrefl _ ((T.getElem_lt_iff_lt_subShape k i _ hci).mp hlti)
lemma SSYT.subShape_succ_sub {K N : ℕ} (T : SSYT K N) (a : Fin K) (i : Fin N) :
    T.subShape (a.1 + 1) i - T.subShape a.1 i = (T.rows i).count a := by
  suffices hadd : T.subShape a.1 i + (T.rows i).count a = T.subShape (a.1 + 1) i by omega
  simp only [SSYT.subShape_def]; induction T.rows i with | nil => simp | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, count_cons]; by_cases hlt : x.1 < a.1
    · have hne : x ≠ a := fun h ↦ by subst h; omega
      simp only [decide_eq_true hlt, decide_eq_true (by omega : x.1 < a.1 + 1), beq_false_of_ne hne,
        ↓reduceIte, length_cons, Bool.false_eq_true]; omega
    · by_cases heq : x = a
      · subst heq; simp only [decide_eq_false (Nat.lt_irrefl _),
          decide_eq_true (Nat.lt_succ_self _), beq_self_eq_true, ↓reduceIte, length_cons,
          Bool.false_eq_true]; omega
      · have hgt : ¬ x.1 < a.1 + 1 := fun h ↦ heq (Fin.ext (by omega))
        simp only [decide_eq_false hlt, decide_eq_false hgt, beq_false_of_ne heq,
          Bool.false_eq_true, ↓reduceIte]; omega
/-- A semistandard Young tableau is uniquely determined by its `subShape` sequence. -/
theorem SSYT.ext_of_subShape {K N : ℕ} {T₁ T₂ : SSYT K N}
    (h : ∀ k : ℕ, T₁.subShape k = T₂.subShape k) : T₁ = T₂ := by
  apply SSYT.ext; funext i; have hlen : (T₁.rows i).length = (T₂.rows i).length := by
    simpa [SSYT.subShape_self, SSYT.shape_def] using congrFun (h K) i
  refine List.ext_getElem hlen fun c h₁ h₂ ↦ Fin.ext ?_
  have hiff : ∀ k, ((T₁.rows i)[c]'h₁).1 < k ↔ ((T₂.rows i)[c]'h₂).1 < k := fun k ↦ by
    rw [T₁.getElem_lt_iff_lt_subShape, T₂.getElem_lt_iff_lt_subShape, congrFun (h k) i]
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  exacts [Nat.lt_irrefl _ ((hiff _).mp hlt), Nat.lt_irrefl _ ((hiff _).mpr hgt)]
/-- Computable `Fintype` instance on semistandard Young tableaux of a fixed shape `sh`. -/
instance SSYT.fintypeOfShape (K N : ℕ) (sh : Fin N → ℕ) :
    Fintype { T : SSYT K N // T.shape = sh } := by
  let P : ((i : Fin N) → Fin (sh i) → Fin K) → Prop := fun a ↦
    (∀ (i : Fin N) (c₁ c₂ : Fin (sh i)), c₁ < c₂ → a i c₁ ≤ a i c₂) ∧
    (∀ (i j : Fin N), i < j → ∀ (c : Fin (sh j)),
      if hc : c.1 < sh i then a i ⟨c.1, hc⟩ < a j c else False)
  have _ : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
  refine Fintype.ofEquiv { a : (i : Fin N) → Fin (sh i) → Fin K // P a }
    { toFun := fun a ↦ ⟨⟨fun i ↦ List.ofFn (a.1 i), fun i ↦ pairwise_iff_getElem.mpr
        fun c₁ c₂ h₁ h₂ hlt ↦ by
          simp only [length_ofFn] at h₁ h₂; simpa using a.2.1 i ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ hlt,
        fun i j hij c hcj ↦ by simp only [length_ofFn] at hcj; have h := a.2.2 i j hij ⟨c, hcj⟩
                               split_ifs at h with hi; exact ⟨by simpa using hi, by simpa using h⟩⟩,
        funext fun i ↦ by simp [SSYT.shape_def]⟩
      invFun := fun T ↦
        have hlen : ∀ i, (T.1.rows i).length = sh i := fun i ↦ congrFun T.2 i
        ⟨fun i c ↦ (T.1.rows i)[c.1]'(by rw [hlen i]; exact c.2),
         ⟨fun i c₁ c₂ hlt ↦ (pairwise_iff_getElem.mp (T.1.row_sorted i)) c₁.1 c₂.1 _ _ hlt,
          fun i j hij c ↦ by
            obtain ⟨hci, hlt⟩ := T.1.col_strict i j hij c.1 (by rw [hlen j]; exact c.2)
            simpa [show c.1 < sh i by rw [← hlen i]; exact hci] using hlt⟩⟩
      left_inv := fun _ ↦ by apply Subtype.ext; funext i c; simp
      right_inv := fun T ↦ by
        apply Subtype.ext; apply SSYT.ext; funext i; have h := congrFun T.2 i
        rw [SSYT.shape_def] at h; exact List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp }
end SSYT
/-! ### 2. Single-Row Schensted Bumping and Reverse Bumping -/
section RowBumping
/-- Schensted single-row bump: replace the leftmost entry of `r` strictly greater than `x`
with `x` (returning `some y`), or append `x` at the end (returning `none`). -/
def rowBump {K : ℕ} (x : Fin K) : List (Fin K) → List (Fin K) × Option (Fin K)
  | [] => ([x], none)
  | y :: ys => if x < y then (x :: ys, some y) else let r := rowBump x ys; (y :: r.1, r.2)
/-- The column index where `rowBump x r` places `x` (`< r.length` on bump, `r.length` on append). -/
def bumpPos {K : ℕ} (x : Fin K) : List (Fin K) → ℕ
  | [] => 0 | y :: ys => if x < y then 0 else bumpPos x ys + 1
/-- Reverse Schensted single-row bump: replace the rightmost entry of `r` strictly smaller
than `b` with `b`, returning `(r', some x)`, or `(r, none)` if none exists. -/
def rowUnbump {K : ℕ} (b : Fin K) : List (Fin K) → List (Fin K) × Option (Fin K)
  | [] => ([], none)
  | y :: ys => match rowUnbump b ys with
    | (ys', some x) => (y :: ys', some x)
    | (_, none) => if y < b then (b :: ys, some y) else (y :: ys, none)
@[simp] lemma rowBump_nil {K : ℕ} (x : Fin K) : rowBump x [] = ([x], none) := rfl
@[simp] lemma bumpPos_nil {K : ℕ} (x : Fin K) : bumpPos x [] = 0 := rfl
@[simp] lemma rowUnbump_nil {K : ℕ} (b : Fin K) : rowUnbump b [] = ([], none) := rfl
lemma rowBump_none_spec {K : ℕ} {x : Fin K} {r : List (Fin K)} (h : (rowBump x r).2 = none) :
    (rowBump x r).1 = r ++ [x] ∧ bumpPos x r = r.length ∧ ∀ y ∈ r, y ≤ x := by
  induction r with | nil => simp | cons y ys ih =>
    simp only [rowBump] at h ⊢; by_cases hxy : x < y; · simp [hxy] at h
    simp only [hxy, ↓reduceIte] at h ⊢; obtain ⟨hr, hp, hle⟩ := ih h
    simp only [bumpPos, hxy, ↓reduceIte, List.cons_append, length_cons]
    exact ⟨congrArg (y :: ·) hr, by omega,
      fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ le_of_not_gt hxy) (hle z)⟩
lemma rowBump_of_forall_le {K : ℕ} {x : Fin K} {r : List (Fin K)} (h : ∀ y ∈ r, y ≤ x) :
    rowBump x r = (r ++ [x], none) := by
  induction r with | nil => simp | cons y ys ih =>
    simp [rowBump, not_lt.mpr (h y List.mem_cons_self),
      ih fun z hz ↦ h z (List.mem_cons_of_mem y hz)]
lemma rowBump_some_spec {K : ℕ} {x b : Fin K} {r : List (Fin K)} (h : (rowBump x r).2 = some b) :
    ∃ hp : bumpPos x r < r.length,
      (∀ (c : ℕ) (hc : c < bumpPos x r), r[c]'(Nat.lt_trans hc hp) ≤ x) ∧
      r[bumpPos x r]'hp = b ∧ x < b ∧ (rowBump x r).1 = r.set (bumpPos x r) x := by
  induction r with | nil => simp at h | cons y ys ih =>
    simp only [rowBump] at h ⊢; split_ifs at h with hxy
    · cases h; exact ⟨by simp [bumpPos, hxy], fun c hc ↦ by simp [bumpPos, hxy] at hc,
        by simp [bumpPos, hxy], hxy, by simp [bumpPos, hxy]⟩
    · obtain ⟨hp, hle, hget, hxb, hset⟩ := ih h
      refine ⟨by simp only [bumpPos, hxy, ↓reduceIte, length_cons]; omega, fun c hc ↦ ?_,
        by simp [bumpPos, hxy, hget], hxb, by simp [bumpPos, hxy, hset]⟩
      simp only [bumpPos, hxy, ↓reduceIte] at hc
      cases c with | zero => exact le_of_not_gt hxy | succ c' => exact hle c' (by omega)
private lemma rowBump_lt_of_some {K : ℕ} {x b : Fin K} {r : List (Fin K)}
    (h : (rowBump x r).2 = some b) : x < b := (rowBump_some_spec h).2.2.2.1
lemma rowBump_pairwise {K : ℕ} {x : Fin K} {r : List (Fin K)} (hr : r.Pairwise (· ≤ ·)) :
    (rowBump x r).1.Pairwise (· ≤ ·) := by
  induction r with | nil => simp | cons y ys ih =>
    have ⟨hy, hys⟩ := pairwise_cons.mp hr; simp only [rowBump]; split_ifs with hxy
    · exact pairwise_cons.mpr ⟨fun z hz ↦ le_trans (le_of_lt hxy) (hy z hz), hys⟩
    · refine pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hys⟩; cases hb : (rowBump x ys).2 with
      | none => rw [(rowBump_none_spec hb).1] at hz
                exact (mem_append.mp hz).elim (hy z) fun m ↦ (List.mem_singleton.mp m) ▸ by omega
      | some b => obtain ⟨_, _, _, _, hset⟩ := rowBump_some_spec hb; rw [hset] at hz
                  exact (List.mem_or_eq_of_mem_set hz).elim (hy z) (· ▸ le_of_not_gt hxy)
lemma rowBump_length_ge {K : ℕ} (x : Fin K) (r : List (Fin K)) :
    r.length ≤ (rowBump x r).1.length := by cases h : (rowBump x r).2 with
  | none => rw [(rowBump_none_spec h).1]; simp
  | some b => obtain ⟨_, _, _, _, hset⟩ := rowBump_some_spec h; rw [hset, length_set]
lemma rowBump_getElem_le {K : ℕ} (x : Fin K) (r : List (Fin K)) (c : ℕ) (hc : c < r.length) :
    (rowBump x r).1[c]'(Nat.lt_of_lt_of_le hc (rowBump_length_ge x r)) ≤ r[c]'hc := by
  cases h : (rowBump x r).2 with
  | none => simp only [(rowBump_none_spec h).1, getElem_append_left hc, le_rfl]
  | some b =>
    obtain ⟨_, _, hget, hxb, hset⟩ := rowBump_some_spec h; simp only [hset]
    exact if hcp : c = bumpPos x r then (by subst hcp; simp [hget, le_of_lt hxb])
      else (by rw [getElem_set_of_ne (Ne.symm hcp)])
lemma rowBump_count_none {K : ℕ} {x : Fin K} {r : List (Fin K)}
    (h : (rowBump x r).2 = none) (a : Fin K) :
    (rowBump x r).1.count a = r.count a + if a = x then 1 else 0 := by
  rw [(rowBump_none_spec h).1, count_append, count_singleton]
  exact if ha : a = x then (by subst ha; simp) else (by simp [ha, beq_false_of_ne (Ne.symm ha)])
lemma rowBump_count_some {K : ℕ} {x b : Fin K} {r : List (Fin K)}
    (h : (rowBump x r).2 = some b) (a : Fin K) :
    (rowBump x r).1.count a + (if a = b then 1 else 0) = r.count a + (if a = x then 1 else 0) := by
  induction r with | nil => simp at h | cons y ys ih =>
    simp only [rowBump] at h ⊢; split_ifs at h with hxy
    · cases h; simp only [hxy, ↓reduceIte, count_cons, beq_iff_eq]
      by_cases h1 : a = x <;> by_cases h2 : a = b <;> simp_all [Ne.symm]
    · simp only [hxy, ↓reduceIte, count_cons]; have := ih h; omega
lemma rowBump_colStrict_of_le {K : ℕ} {x : Fin K} {r s : List (Fin K)} (hcol : RowColStrict r s) :
    RowColStrict (rowBump x r).1 s := fun c hcs ↦ let ⟨hcr, h⟩ := hcol c hcs
  ⟨Nat.lt_of_lt_of_le hcr (rowBump_length_ge x r), lt_of_le_of_lt (rowBump_getElem_le x r c hcr) h⟩
lemma rowBump_colStrict_and_bumpPos {K : ℕ} {x b : Fin K} {r s : List (Fin K)}
    (hcol : RowColStrict r s) (h : (rowBump x r).2 = some b) :
    bumpPos b s ≤ bumpPos x r ∧ RowColStrict (rowBump x r).1 (rowBump b s).1 := by
  obtain ⟨hp, hle_r, hget_r, hxb, hset_r⟩ := rowBump_some_spec h
  have hlen_r : (rowBump x r).1.length = r.length := by rw [hset_r, length_set]
  have hlt_at : ∀ (q : ℕ) (hq : q ≤ bumpPos x r), (rowBump x r).1[q]'(by omega) < b := fun q hq ↦ by
    simp only [hset_r]; exact if heq : q = bumpPos x r then (by simp [heq, hxb])
      else (by rw [getElem_set_of_ne (Ne.symm heq)]; exact lt_of_le_of_lt (hle_r q (by omega)) hxb)
  cases hs : (rowBump b s).2 with
  | none =>
    obtain ⟨hs_eq, _, hle_s⟩ := rowBump_none_spec hs; have hsp : s.length ≤ bumpPos x r := by
      by_contra hlt; obtain ⟨_, hs'⟩ := hcol (bumpPos x r) (Nat.lt_of_not_ge hlt)
      rw [hget_r] at hs'; exact not_le_of_gt hs' (hle_s _ (getElem_mem _))
    refine ⟨by omega, fun c hc ↦ ?_⟩; have hlt : c < s.length + 1 := by simpa [hs_eq] using hc
    by_cases hcs : c < s.length
    · obtain ⟨hcr, hs'⟩ := hcol c hcs; refine ⟨by omega, ?_⟩
      simp only [hs_eq, getElem_append_left hcs]
      exact lt_of_le_of_lt (rowBump_getElem_le x r c hcr) hs'
    · have hce : c = s.length := (by omega); refine ⟨by omega, ?_⟩
      simp only [hs_eq, hce, getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      exact hlt_at s.length hsp
  | some b' =>
    obtain ⟨hq, hle_s, _, _, hset_s⟩ := rowBump_some_spec hs
    have hqp : bumpPos b s ≤ bumpPos x r := by
      by_contra hlt; obtain ⟨_, hs'⟩ := hcol (bumpPos x r) (Nat.lt_trans (Nat.lt_of_not_ge hlt) hq)
      rw [hget_r] at hs'; exact not_le_of_gt hs' (hle_s (bumpPos x r) (Nat.lt_of_not_ge hlt))
    refine ⟨hqp, fun c hc ↦ ?_⟩; have hcs : c < s.length := by simpa [hset_s] using hc
    obtain ⟨hcr, hs'⟩ := hcol c hcs; refine ⟨by omega, ?_⟩
    by_cases hcq : c = bumpPos b s
    · subst hcq; simp only [hset_s, getElem_set_self]; exact hlt_at (bumpPos b s) hqp
    · simp only [hset_s, getElem_set_of_ne (Ne.symm hcq)]
      exact lt_of_le_of_lt (rowBump_getElem_le x r c hcr) hs'
private lemma rowBump_two_le {K : ℕ} {r r₁ r₂ : List (Fin K)} {x₁ x₂ b₁ b₂ : Fin K}
    (hr : r.Pairwise (· ≤ ·)) (hle : x₁ ≤ x₂) (h₁ : rowBump x₁ r = (r₁, some b₁))
    (h₂ : rowBump x₂ r₁ = (r₂, some b₂)) : b₁ ≤ b₂ := by
  let p₁ := bumpPos x₁ r; let p₂ := bumpPos x₂ r₁
  obtain ⟨hp₁, hle₁, hget₁, _, hset₁⟩ := rowBump_some_spec (by rw [h₁])
  have hr₁ : r₁ = r.set p₁ x₁ := by rw [← hset₁, h₁]
  obtain ⟨hp₂, _, hget₂, hxb₂, _⟩ := rowBump_some_spec (by rw [h₂])
  have hp₂_r : p₂ < r.length := by rw [← length_set (i := p₁) (a := x₁), ← hr₁]; exact hp₂
  have hlt : p₁ < p₂ := by
    by_contra hnot
    have hle' : (r.set p₁ x₁)[p₂]'(by simp [hp₂_r]) ≤ x₂ :=
      if e : p₂ = p₁ then (by simp [e, hle])
      else (by rw [getElem_set_of_ne (Ne.symm e)]; exact le_trans (hle₁ _ (by omega)) hle)
    have hg : (r.set p₁ x₁)[p₂]'(by simp [hp₂_r]) = b₂ := by rw [← hget₂]; congr 1; exact hr₁.symm
    rw [hg] at hle'; exact not_lt_of_ge hle' hxb₂
  have hb₂ : b₂ = r[p₂]'hp₂_r := by
    rw [← hget₂, show r₁[p₂]'hp₂ = (r.set p₁ x₁)[p₂]'(by simp [hp₂_r]) from by congr 1,
      getElem_set_of_ne (ne_of_lt hlt)]
  rw [← hget₁, hb₂]; exact pairwise_le_getElem hr (le_of_lt hlt) hp₂_r
private lemma rowBump_two_lt {K : ℕ} {r r₁ : List (Fin K)} {x₁ x₂ : Fin K} {ob₁ : Option (Fin K)}
    (hlt : x₂ < x₁) (h₁ : rowBump x₁ r = (r₁, ob₁)) :
    ∃ (r₂ : List (Fin K)) (b₂ : Fin K), rowBump x₂ r₁ = (r₂, some b₂) ∧
      ∀ b₁, ob₁ = some b₁ → b₂ < b₁ := by
  let p₁ := bumpPos x₁ r
  have hmem : x₁ ∈ r₁ := by cases ob₁ with
    | none => rw [show r₁ = r ++ [x₁] by
        have := (rowBump_none_spec (by rw [h₁])).1; rw [h₁] at this; exact this]; simp
    | some b₁ =>
      obtain ⟨hp₁, _, _, _, hs₁⟩ := rowBump_some_spec (by rw [h₁])
      rw [show r₁ = r.set p₁ x₁ by rw [← hs₁, h₁]]
      exact List.mem_iff_getElem.mpr ⟨p₁, by rw [length_set]; exact hp₁, getElem_set_self _⟩
  rcases h₂ : rowBump x₂ r₁ with ⟨r₂, none | b₂⟩
  · exact absurd ((rowBump_none_spec (by rw [h₂])).2.2 x₁ hmem) (not_le_of_gt hlt)
  · let p₂ := bumpPos x₂ r₁; obtain ⟨hp₂, hle₂, hget₂, _, _⟩ := rowBump_some_spec (by rw [h₂])
    refine ⟨r₂, b₂, rfl, fun b₁ hob ↦ ?_⟩; subst hob
    obtain ⟨hp₁, hle₁, _, hxb₁, hs₁⟩ := rowBump_some_spec (by rw [h₁])
    have hr₁ : r₁ = r.set p₁ x₁ := by rw [← hs₁, h₁]
    have hlen₁ : r₁.length = r.length := by rw [hr₁, length_set]
    have hpos : p₂ ≤ p₁ := by
      by_contra hnot; have hle' := hle₂ p₁ (Nat.lt_of_not_ge hnot)
      have h1 : r₁[p₁]'(by omega) = (r.set p₁ x₁)[p₁]'(by rw [length_set]; exact hp₁) := by congr 1
      rw [h1, getElem_set_self] at hle'; exact not_lt_of_ge hle' hlt
    rw [← hget₂, show r₁[p₂]'hp₂ = (r.set p₁ x₁)[p₂]'(by rw [length_set]; omega) from by congr 1]
    exact if e : p₂ = p₁ then (by simp [e, hxb₁])
      else (by rw [getElem_set_of_ne (Ne.symm e)]; exact lt_of_le_of_lt (hle₁ _ (by omega)) hxb₁)
lemma rowUnbump_none_iff {K : ℕ} (b : Fin K) (r : List (Fin K)) :
    (rowUnbump b r).2 = none ↔ ∀ y ∈ r, b ≤ y := by
  induction r with | nil => simp | cons y ys ih =>
    simp only [rowUnbump]; rcases h : rowUnbump b ys with ⟨ys', none | x⟩
    · have hys := ih.mp (by rw [h]); split_ifs with hyb
      · exact ⟨by simp, fun hall ↦ absurd (hall y List.mem_cons_self) (not_le_of_gt hyb)⟩
      · exact ⟨fun _ z hz ↦ (List.mem_cons.mp hz).elim (· ▸ le_of_not_gt hyb) (hys z), fun _ ↦ rfl⟩
    · exact ⟨by simp, fun hall ↦ by
        have := ih.mpr fun z hz ↦ hall z (List.mem_cons_of_mem y hz); rw [h] at this; simp at this⟩
lemma rowUnbump_some_spec {K : ℕ} {b x : Fin K} {r : List (Fin K)}
    (h : (rowUnbump b r).2 = some x) :
    ∃ (p : ℕ) (hp : p < r.length), r[p]'hp = x ∧ x < b ∧
      (∀ (c : ℕ) (hc : c < r.length), p < c → b ≤ r[c]'hc) ∧ (rowUnbump b r).1 = r.set p b := by
  induction r with | nil => simp at h | cons y ys ih =>
    simp only [rowUnbump] at h ⊢
    rcases hys : rowUnbump b ys with ⟨ys', none | x'⟩ <;> rw [hys] at h
    · simp only at h; split_ifs at h with hyb; cases h
      have hys_ge := (rowUnbump_none_iff b ys).mp (by rw [hys])
      refine ⟨0, by simp, by simp, hyb, fun c hc h0 ↦ ?_, by simp [hyb]⟩
      cases c with | zero => omega | succ c' => exact hys_ge _ (getElem_mem _)
    · simp only at h; cases h; obtain ⟨p, hp, hget, hxb, hge, hset⟩ := ih (by rw [hys])
      refine ⟨p + 1, by simp only [length_cons]; omega, by simp [hget], hxb, fun c hc hpc ↦ ?_,
        by simp [← hset, hys]⟩
      cases c with | zero => omega | succ c' => exact hge c' (Nat.lt_of_succ_lt_succ hc) (by omega)
lemma rowUnbump_pairwise {K : ℕ} {b x : Fin K} {r : List (Fin K)}
    (hr : r.Pairwise (· ≤ ·)) (h : (rowUnbump b r).2 = some x) :
    (rowUnbump b r).1.Pairwise (· ≤ ·) := by
  obtain ⟨p, hp, hget, hxb, hge, hset⟩ := rowUnbump_some_spec h
  rw [hset, pairwise_iff_getElem]; intro i j hi hj hij; have hj' : j < r.length := by simpa using hj
  by_cases hip : i = p
  · subst hip; rw [getElem_set_self, getElem_set_of_ne (ne_of_lt hij)]; exact hge j hj' hij
  · rw [getElem_set_of_ne (Ne.symm hip)]; by_cases hjp : j = p
    · subst hjp; rw [getElem_set_self]; have hle := pairwise_le_getElem hr (le_of_lt hij) hp
      rw [hget] at hle; exact le_trans hle (le_of_lt hxb)
    · rw [getElem_set_of_ne (Ne.symm hjp)]; exact pairwise_le_getElem hr (le_of_lt hij) hj'
/-- Reverse bumping undoes a single-row bump whenever an element was bumped out. -/
theorem rowUnbump_rowBump {K : ℕ} {x b : Fin K} {r : List (Fin K)}
    (hr : r.Pairwise (· ≤ ·)) (h : (rowBump x r).2 = some b) :
    rowUnbump b (rowBump x r).1 = (r, some x) := by
  induction r with | nil => simp at h | cons y ys ih =>
    have ⟨hy, hys⟩ := pairwise_cons.mp hr; simp only [rowBump] at h ⊢; split_ifs at h with hxy
    · cases h; simp only [hxy, ↓reduceIte, rowUnbump]
      have hnone := (rowUnbump_none_iff b ys).mpr hy
      rcases hys' : rowUnbump b ys with ⟨ys', ob⟩; rw [hys'] at hnone; cases hnone; simp
    · simp only [hxy, ↓reduceIte, rowUnbump]; rw [ih hys h]
/-- Forward bumping undoes a single-row reverse bump. -/
theorem rowBump_rowUnbump {K : ℕ} {b x : Fin K} {r : List (Fin K)}
    (hr : r.Pairwise (· ≤ ·)) (h : (rowUnbump b r).2 = some x) :
    rowBump x (rowUnbump b r).1 = (r, some b) := by
  induction r with | nil => simp at h | cons y ys ih =>
    have ⟨hy, hys⟩ := pairwise_cons.mp hr; simp only [rowUnbump] at h ⊢
    rcases hys' : rowUnbump b ys with ⟨ys', none | x'⟩ <;> rw [hys'] at h
    · simp only at h; split_ifs at h with hyb; cases h; simp [rowBump, hyb]
    · simp only at h; cases h; have ih' := ih hys (by rw [hys']); rw [hys'] at ih'
      obtain ⟨p, hp, hget, _, _, _⟩ := rowUnbump_some_spec (by rw [hys'])
      simp [rowBump, not_lt.mpr (hy x (hget ▸ getElem_mem hp)), ih']
end RowBumping
/-! ### 3. Full Tableau Insertion, Reverse Insertion, and the Row Bumping Lemma -/
section TableauInsertion
private lemma fin_mk_ne {N a b : ℕ} {ha : a < N} {hb : b < N} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun heq ↦ h (congrArg Fin.val heq)
/-- Remove the outer corner at the end of row `endRow` of `T`. -/
def SSYT.popLast {K N : ℕ} (T : SSYT K N) (endRow : Fin N)
    (hcorner : ∀ j : Fin N, endRow < j → T.shape j < T.shape endRow) : SSYT K N where
  rows := update T.rows endRow (T.rows endRow).dropLast
  row_sorted := pairwise_update T.row_sorted endRow _
    ((T.row_sorted endRow).sublist (dropLast_sublist _))
  col_strict := rowColStrict_of_adj (rowColStrict_update
    (fun m hm ↦ T.col_strict ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega))) endRow _
    (fun hk1 c hcs ↦ by
      have hlt : (T.rows ⟨endRow.1 + 1, hk1⟩).length < (T.rows endRow).length :=
        hcorner ⟨endRow.1 + 1, hk1⟩ (Fin.lt_def.mpr (Nat.lt_succ_self endRow.1))
      obtain ⟨_, hs⟩ := T.col_strict endRow ⟨endRow.1 + 1, hk1⟩
        (Fin.lt_def.mpr (Nat.lt_succ_self endRow.1)) c hcs
      exact ⟨by rw [length_dropLast]; omega, by simpa [getElem_dropLast] using hs⟩)
    (fun hk0 c hcs ↦ by
      obtain ⟨hcr, hs⟩ := T.col_strict ⟨endRow.1 - 1, by omega⟩ endRow
        (Fin.lt_def.mpr (Nat.sub_lt hk0 Nat.one_pos)) c
        (Nat.lt_of_lt_of_le hcs (by rw [length_dropLast]; omega))
      exact ⟨hcr, by simpa [getElem_dropLast] using hs⟩))
lemma SSYT.popLast_shape {K N : ℕ} (T : SSYT K N) (endRow : Fin N)
    (hcorner : ∀ j : Fin N, endRow < j → T.shape j < T.shape endRow) (i : Fin N) :
    (T.popLast endRow hcorner).shape i = if i = endRow then T.shape i - 1 else T.shape i := by
  simp only [SSYT.popLast, SSYT.shape_def]
  exact if hi : i = endRow then (by subst hi; simp) else (by simp [hi])
/-- Recursive Schensted insertion of `x` starting at row `k`, returning `(rows', endRow)`. -/
def insertRows {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ) (x : Fin N) :
    (Fin N → List (Fin N)) × Fin N :=
  if hk : k < N then match rowBump x (rows ⟨k, hk⟩) with
    | (r', none) => (update rows ⟨k, hk⟩ r', ⟨k, hk⟩)
    | (r', some b) => insertRows (update rows ⟨k, hk⟩ r') (k + 1) b
  else (rows, x)
termination_by N - k
/-- Recursive reverse Schensted insertion pushing `b` upward from row `k` to row `0`. -/
def uninsertRows {N : ℕ} (rows : Fin N → List (Fin N)) : ℕ → Fin N → (Fin N → List (Fin N)) × Fin N
  | 0, b => (rows, b)
  | k + 1, b => if hk : k < N then match rowUnbump b (rows ⟨k, hk⟩) with
      | (r', some x) => uninsertRows (update rows ⟨k, hk⟩ r') k x
      | (_, none) => (rows, b)
    else (rows, b)
private lemma insertRows_of_none {N : ℕ} {rows : Fin N → List (Fin N)} {k : ℕ} (hk : k < N)
    {x : Fin N} {r' : List (Fin N)} (h : rowBump x (rows ⟨k, hk⟩) = (r', none)) :
    insertRows rows k x = (update rows ⟨k, hk⟩ r', ⟨k, hk⟩) := by unfold insertRows; simp [hk, h]
private lemma insertRows_of_some {N : ℕ} {rows : Fin N → List (Fin N)} {k : ℕ} (hk : k < N)
    {x b : Fin N} {r' : List (Fin N)} (h : rowBump x (rows ⟨k, hk⟩) = (r', some b)) :
    insertRows rows k x = insertRows (update rows ⟨k, hk⟩ r') (k + 1) b := by
  conv_lhs => unfold insertRows
  simp [hk, h]
lemma insertRows_spec {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ) (x : Fin N) (hx : k ≤ x.1) :
    let res := insertRows rows k x; k ≤ res.2.1 ∧ (∀ i : Fin N, i.1 < k → res.1 i = rows i) ∧
    (∀ i : Fin N, (res.1 i).length = if i = res.2 then (rows i).length + 1 else (rows i).length) ∧
    (∀ a : Fin N, (∑ i : Fin N, (res.1 i).count a) =
      (∑ i : Fin N, (rows i).count a) + if a = x then 1 else 0) := by
  have hk : k < N := Nat.lt_of_le_of_lt hx x.2; have hsum : ∀ (r' : List (Fin N)) (a : Fin N),
      (∑ i : Fin N, (update rows ⟨k, hk⟩ r' i).count a) + (rows ⟨k, hk⟩).count a =
        (∑ i : Fin N, (rows i).count a) + r'.count a := fun r' a ↦ by
    rw [← add_sum_erase _ _ (mem_univ (⟨k, hk⟩ : Fin N)),
      ← add_sum_erase _ (fun i ↦ (rows i).count a) (mem_univ (⟨k, hk⟩ : Fin N)),
      sum_congr rfl fun i hi ↦ by rw [update_of_ne (ne_of_mem_erase hi)], update_self]; omega
  rcases h : rowBump x (rows ⟨k, hk⟩) with ⟨r', none | b⟩
  · have hnone : (rowBump x (rows ⟨k, hk⟩)).2 = none := by rw [h]
    have hr' : r' = (rowBump x (rows ⟨k, hk⟩)).1 := (by rw [h]); rw [insertRows_of_none hk h]
    refine ⟨le_rfl, fun i hi ↦ update_of_ne (fun e ↦ by subst e; dsimp at hi; omega) _ _,
      fun i ↦ if hi : i = ⟨k, hk⟩ then (by subst hi; simp [hr', (rowBump_none_spec hnone).1])
        else (by simp [hi]),
      fun a ↦ by dsimp only; have := hsum r' a; have hc := rowBump_count_none hnone a
                 rw [← hr'] at hc; omega⟩
  · have hsome : (rowBump x (rows ⟨k, hk⟩)).2 = some b := by rw [h]
    have hr' : r' = (rowBump x (rows ⟨k, hk⟩)).1 := by rw [h]
    have hxb := rowBump_lt_of_some hsome; rw [insertRows_of_some hk h]
    obtain ⟨hge, hlt, hlen, hcnt⟩ := insertRows_spec (update rows ⟨k, hk⟩ r') (k + 1) b (by omega)
    refine ⟨by omega, fun i hi ↦ by
        rw [hlt i (by omega), update_of_ne (fun e ↦ by subst e; dsimp at hi; omega)],
      fun i ↦ by rw [hlen i]; exact if hi : i = ⟨k, hk⟩
        then (by subst hi; obtain ⟨_, _, _, _, hs⟩ := rowBump_some_spec hsome; simp [hr', hs])
        else (by simp [update_of_ne hi]),
      fun a ↦ by rw [hcnt a]; have := hsum r' a; have hc := rowBump_count_some hsome a
                 rw [← hr'] at hc; omega⟩
termination_by N - k
lemma insertRows_valid {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ) (x : Fin N) (hx : k ≤ x.1)
    (hsort : ∀ i : Fin N, (rows i).Pairwise (· ≤ ·))
    (hadj : ∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (rows ⟨m, by omega⟩) (rows ⟨m + 1, hm⟩))
    (hprev : ∀ (_ : 0 < k), RowColStrict (rows ⟨k - 1, by omega⟩)
      (rowBump x (rows ⟨k, Nat.lt_of_le_of_lt hx x.2⟩)).1) :
    let res := insertRows rows k x; (∀ i : Fin N, (res.1 i).Pairwise (· ≤ ·)) ∧
    (∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (res.1 ⟨m, by omega⟩) (res.1 ⟨m + 1, hm⟩)) := by
  have hk : k < N := Nat.lt_of_le_of_lt hx x.2
  have hupd_s := pairwise_update hsort ⟨k, hk⟩ _ (rowBump_pairwise (x := x) (hsort ⟨k, hk⟩))
  have hupd_a := rowColStrict_update hadj ⟨k, hk⟩ (rowBump x (rows ⟨k, hk⟩)).1
    (fun hk1 ↦ rowBump_colStrict_of_le (hadj k hk1)) hprev
  rcases h : rowBump x (rows ⟨k, hk⟩) with ⟨r', none | b⟩
  · have hr' : r' = (rowBump x (rows ⟨k, hk⟩)).1 := (by rw [h])
    rw [insertRows_of_none hk h, hr']; exact ⟨hupd_s, hupd_a⟩
  · have hsome : (rowBump x (rows ⟨k, hk⟩)).2 = some b := by rw [h]
    have hr' : r' = (rowBump x (rows ⟨k, hk⟩)).1 := by rw [h]
    have hxb := rowBump_lt_of_some hsome; rw [insertRows_of_some hk h, hr']
    refine insertRows_valid _ (k + 1) b (by omega) hupd_s hupd_a fun _ ↦ ?_
    simp only [Nat.add_sub_cancel, update_self, update_of_ne (fin_mk_ne (by omega : k + 1 ≠ k))]
    exact (rowBump_colStrict_and_bumpPos (hadj k (by omega)) hsome).2
termination_by N - k
/-- Schensted row insertion of `x : Fin N` into `T : SSYT N N`. -/
def SSYT.insert {N : ℕ} (T : SSYT N N) (x : Fin N) : SSYT N N × Fin N :=
  let res := insertRows T.rows 0 x
  have hval := insertRows_valid T.rows 0 x (Nat.zero_le _) T.row_sorted
    (fun m hm ↦ T.col_strict ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega)))
    (fun h0 ↦ absurd h0 (Nat.lt_irrefl 0))
  ({ rows := res.1, row_sorted := hval.1, col_strict := rowColStrict_of_adj hval.2 }, res.2)
theorem SSYT.insert_shape {N : ℕ} (T : SSYT N N) (x : Fin N) (i : Fin N) :
    (T.insert x).1.shape i = if i = (T.insert x).2 then T.shape i + 1 else T.shape i :=
  (insertRows_spec T.rows 0 x (Nat.zero_le _)).2.2.1 i
theorem SSYT.insert_weight {N : ℕ} (T : SSYT N N) (x : Fin N) :
    (T.insert x).1.weight = T.weight + 1 := by
  simp only [SSYT.weight_eq_sum_shape, SSYT.insert_shape]; set k := (T.insert x).2
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (fun i ↦ T.shape i) (mem_univ k),
    sum_congr rfl (g := fun i ↦ T.shape i) fun i hi ↦ by simp [ne_of_mem_erase hi]]
  simp only [↓reduceIte]; omega
theorem SSYT.insert_entryCount {N : ℕ} (T : SSYT N N) (x a : Fin N) :
    (T.insert x).1.entryCount a = T.entryCount a + if a = x then 1 else 0 :=
  (insertRows_spec T.rows 0 x (Nat.zero_le _)).2.2.2 a
theorem SSYT.insert_row_zero {N : ℕ} (T : SSYT N N) (x : Fin N) :
    (T.insert x).1.rows ⟨0, Nat.zero_lt_of_lt x.2⟩ =
      (rowBump x (T.rows ⟨0, Nat.zero_lt_of_lt x.2⟩)).1 := by
  change (insertRows T.rows 0 x).1 _ = _
  rcases h : rowBump x (T.rows ⟨0, Nat.zero_lt_of_lt x.2⟩) with ⟨r', none | b⟩
  · rw [insertRows_of_none (Nat.zero_lt_of_lt x.2) h]; simp
  · have hxb := rowBump_lt_of_some (by rw [h]); rw [insertRows_of_some (Nat.zero_lt_of_lt x.2) h,
      (insertRows_spec _ 1 b (by omega)).2.1 ⟨0, Nat.zero_lt_of_lt x.2⟩ (by simp), update_self]
private lemma uninsertRows_insertRows {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ) (x : Fin N)
    (hx : k ≤ x.1) (hsort : ∀ i : Fin N, k ≤ i.1 → (rows i).Pairwise (· ≤ ·)) :
    let res := insertRows rows k x; ∃ (hne : res.1 res.2 ≠ []),
      uninsertRows (update res.1 res.2 (res.1 res.2).dropLast) res.2.1 ((res.1 res.2).getLast hne) =
        uninsertRows rows k x := by
  have hk : k < N := Nat.lt_of_le_of_lt hx x.2
  rcases h : rowBump x (rows ⟨k, hk⟩) with ⟨r', none | b⟩
  · have hr' : r' = rows ⟨k, hk⟩ ++ [x] := by
      have h1 := (rowBump_none_spec (by rw [h])).1; rw [h] at h1; exact h1
    rw [insertRows_of_none hk h]; refine ⟨by simp [hr'], ?_⟩; dsimp only
    rw [show (update rows ⟨k, hk⟩ r' ⟨k, hk⟩).dropLast = rows ⟨k, hk⟩ by simp [hr'],
      update_restore]; simp [hr']
  · have hsome : (rowBump x (rows ⟨k, hk⟩)).2 = some b := by rw [h]
    have hr' : r' = (rowBump x (rows ⟨k, hk⟩)).1 := by rw [h]
    have hxb := rowBump_lt_of_some hsome; rw [insertRows_of_some hk h]
    obtain ⟨hne, ih⟩ := uninsertRows_insertRows (update rows ⟨k, hk⟩ r') (k + 1) b (by omega)
      fun i hi ↦ by rw [update_of_ne (fun e ↦ by subst e; dsimp at hi; omega)]
                    exact hsort i (by omega)
    refine ⟨hne, ?_⟩; rw [ih]; simp only [uninsertRows, hk, ↓reduceDIte, update_self]
    rw [show rowUnbump b r' = (rows ⟨k, hk⟩, some x) by
      rw [hr']; exact rowUnbump_rowBump (hsort ⟨k, hk⟩ le_rfl) hsome]
    dsimp only; rw [update_restore]
termination_by N - k
lemma uninsertRows_valid_and_inv {N : ℕ} (k : ℕ) (hk : k < N) (cur : Fin N → List (Fin N))
    (b : Fin N) (hsort : ∀ i : Fin N, (cur i).Pairwise (· ≤ ·))
    (hadj : ∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (cur ⟨m, by omega⟩) (cur ⟨m + 1, hm⟩))
    (hbelow : ∀ (_ : 0 < k), ∃ (q : ℕ) (hq : q < (cur ⟨k - 1, by omega⟩).length),
      (cur ⟨k - 1, by omega⟩)[q]'hq < b ∧
      ∀ (c : ℕ) (hc : c < (cur ⟨k, hk⟩).length), q ≤ c → b < (cur ⟨k, hk⟩)[c]'hc) :
    let res := uninsertRows cur k b; (∀ i : Fin N, (res.1 i).Pairwise (· ≤ ·)) ∧
    (∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (res.1 ⟨m, by omega⟩) (res.1 ⟨m + 1, hm⟩)) ∧
    (∀ i : Fin N, (res.1 i).length = (cur i).length) ∧
    insertRows res.1 0 res.2 = insertRows cur k b := by
  induction k generalizing cur b with | zero => exact ⟨hsort, hadj, fun _ ↦ rfl, rfl⟩ | succ k ih =>
    have hk' : k < N := by omega
    obtain ⟨q, hq, hq_lt, hq_gt⟩ := hbelow (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hq hq_lt
    have hnot : (rowUnbump b (cur ⟨k, hk'⟩)).2 ≠ none := fun hn ↦
      not_le_of_gt hq_lt ((rowUnbump_none_iff b _).mp hn _ (getElem_mem _))
    rcases hunb : rowUnbump b (cur ⟨k, hk'⟩) with ⟨r', none | x⟩
    · rw [hunb] at hnot; exact absurd rfl hnot
    · have hsome : (rowUnbump b (cur ⟨k, hk'⟩)).2 = some x := by rw [hunb]
      have hr' : r' = (rowUnbump b (cur ⟨k, hk'⟩)).1 := by rw [hunb]
      obtain ⟨p, hp, hget_p, hxb, hge_p, hset_p⟩ := rowUnbump_some_spec hsome
      have hqp : q ≤ p := by by_contra h; exact not_le_of_gt hq_lt (hge_p q hq (by omega))
      let cur' := update cur ⟨k, hk'⟩ r'; have hsort' := pairwise_update hsort ⟨k, hk'⟩ r'
        (by rw [hr']; exact rowUnbump_pairwise (hsort ⟨k, hk'⟩) hsome)
      have hadj_p : ∀ (hk0 : 0 < k), RowColStrict (cur ⟨k - 1, by omega⟩) (cur ⟨k, hk'⟩) :=
        fun hk0 ↦ by simpa [show k - 1 + 1 = k by omega] using hadj (k - 1) (by omega)
      have hadj' := rowColStrict_update hadj ⟨k, hk'⟩ r'
        (fun hk1 c hcs ↦ by
          obtain ⟨hcr, hs⟩ := hadj k hk1 c hcs
          refine ⟨by rw [hr', hset_p, length_set]; exact hcr, ?_⟩; simp only [hr', hset_p]
          exact if hcp : c = p then (by simp [hcp, hq_gt p (hcp ▸ hcs) hqp])
            else (by rw [getElem_set_of_ne (Ne.symm hcp)]; exact hs))
        (fun hk0 c hcs ↦ by
          rw [hr', hset_p, length_set] at hcs; obtain ⟨hcr, hs⟩ := hadj_p hk0 c hcs
          refine ⟨hcr, ?_⟩; simp only [hr', hset_p]
          exact if hcp : c = p then (by
            have hs' : (cur ⟨k - 1, by omega⟩)[p]'(hcp ▸ hcr) < (cur ⟨k, hk'⟩)[p]'hp := by
              simpa [hcp] using hs
            simp only [hcp, getElem_set_self]; exact lt_trans (hget_p ▸ hs') hxb)
          else (by rw [getElem_set_of_ne (Ne.symm hcp)]; exact hs))
      have hbelow' : ∀ (_ : 0 < k), ∃ (q' : ℕ) (hq' : q' < (cur' ⟨k - 1, by omega⟩).length),
          (cur' ⟨k - 1, by omega⟩)[q']'hq' < x ∧
          ∀ (c : ℕ) (hc : c < (cur' ⟨k, hk'⟩).length), q' ≤ c → x < (cur' ⟨k, hk'⟩)[c]'hc :=
        fun hk0 ↦ by
          obtain ⟨hp_p, hs_p⟩ := hadj_p hk0 p hp
          have hne_p := fin_mk_ne (ha := (by omega : k - 1 < N)) (hb := hk') (by omega : k - 1 ≠ k)
          refine ⟨p, by simpa [cur', update_of_ne hne_p] using hp_p,
            by simp only [cur', update_of_ne hne_p]; rwa [hget_p] at hs_p, fun c hc hpc ↦ ?_⟩
          simp only [cur', update_self, hr', hset_p] at hc ⊢
          exact if hcp : c = p then (by simp [hcp, hxb])
            else (by rw [getElem_set_of_ne (Ne.symm hcp)]
                     exact lt_of_lt_of_le hxb (hge_p c (by simpa using hc) (by omega)))
      obtain ⟨hs, ha, hlen, hinv⟩ := ih hk' cur' x hsort' hadj' hbelow'
      rw [show uninsertRows cur (k + 1) b = uninsertRows cur' k x by
        simp [uninsertRows, hk', hunb, cur']]
      refine ⟨hs, ha, fun i ↦ by rw [hlen i]; exact if hi : i = ⟨k, hk'⟩
          then (by subst hi; simp [cur', hr', hset_p]) else (by simp [cur', update_of_ne hi]), ?_⟩
      have hrb : rowBump x (cur' ⟨k, hk'⟩) = (cur ⟨k, hk'⟩, some b) := by
        simp only [cur', update_self, hr']; exact rowBump_rowUnbump (hsort ⟨k, hk'⟩) hsome
      rw [hinv, insertRows_of_some hk' hrb, update_restore]
lemma uninsert_core {N : ℕ} (T : SSYT N N) (k : Fin N) (hne : T.rows k ≠ [])
    (hc : ∀ j : Fin N, k < j → T.shape j < T.shape k) :
    let cur := (T.popLast k hc).rows; let res := uninsertRows cur k.1 ((T.rows k).getLast hne)
    (∀ i : Fin N, (res.1 i).Pairwise (· ≤ ·)) ∧
    (∀ (m : ℕ) (hm : m + 1 < N), RowColStrict (res.1 ⟨m, by omega⟩) (res.1 ⟨m + 1, hm⟩)) ∧
    (∀ i : Fin N, (res.1 i).length = (cur i).length) ∧
    insertRows res.1 0 res.2 = insertRows cur k.1 ((T.rows k).getLast hne) := by
  let P' := T.popLast k hc; have hlen := List.length_pos_iff.mpr hne
  refine uninsertRows_valid_and_inv k.1 k.2 P'.rows ((T.rows k).getLast hne) P'.row_sorted
    (fun m hm ↦ P'.col_strict ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega))) fun hk0 ↦ ?_
  have hnep : (⟨k.1 - 1, by omega⟩ : Fin N) ≠ k := fin_mk_ne (by omega)
  obtain ⟨hq, hs⟩ := T.col_strict ⟨k.1 - 1, by omega⟩ k (Fin.mk_lt_mk.mpr (by omega))
    ((T.rows k).length - 1) (by omega)
  refine ⟨(T.rows k).length - 1, by simpa [P', SSYT.popLast, update_of_ne hnep] using hq,
    by simp only [P', SSYT.popLast, update_of_ne hnep, getLast_eq_getElem]; exact hs,
    fun c hc' _ ↦ by simp only [P', SSYT.popLast, update_self, length_dropLast] at hc'; omega⟩
/-- Reverse Schensted insertion removing the outer corner at the end of row `endRow` of `T`. -/
def SSYT.uninsert {N : ℕ} (T : SSYT N N) (endRow : Fin N) (hne : T.rows endRow ≠ [])
    (hcorner : ∀ j : Fin N, endRow < j → T.shape j < T.shape endRow) : SSYT N N × Fin N :=
  let res := uninsertRows (T.popLast endRow hcorner).rows endRow.1 ((T.rows endRow).getLast hne)
  have hval := uninsert_core T endRow hne hcorner
  ({ rows := res.1, row_sorted := hval.1, col_strict := rowColStrict_of_adj hval.2.1 }, res.2)
theorem SSYT.uninsert_shape {N : ℕ} (T : SSYT N N) (k : Fin N) (hne : T.rows k ≠ [])
    (hc : ∀ j : Fin N, k < j → T.shape j < T.shape k) (i : Fin N) :
    (T.uninsert k hne hc).1.shape i = if i = k then T.shape i - 1 else T.shape i :=
  ((uninsert_core T k hne hc).2.2.1 i).trans (T.popLast_shape k hc i)
lemma SSYT.insert_isOuterCorner {N : ℕ} (T : SSYT N N) (x : Fin N) :
    ((T.insert x).1.rows (T.insert x).2 ≠ []) ∧ (∀ j : Fin N, (T.insert x).2 < j →
      (T.insert x).1.shape j < (T.insert x).1.shape (T.insert x).2) :=
  ⟨fun h ↦ by have := T.insert_shape x (T.insert x).2; simp [SSYT.shape_def, h] at this,
    fun j hj ↦ by
      rw [T.insert_shape x j, T.insert_shape x (T.insert x).2]
      simp only [ne_of_gt hj, ↓reduceIte]; have := T.shape_antitone (le_of_lt hj); omega⟩
/-- Reverse insertion is a left inverse to row insertion. -/
theorem SSYT.uninsert_insert {N : ℕ} (T : SSYT N N) (x : Fin N) :
    let res := T.insert x; let hc := T.insert_isOuterCorner x
    res.1.uninsert res.2 hc.1 hc.2 = (T, x) := by
  dsimp only [SSYT.uninsert, SSYT.popLast]; let r := T.insert x
  obtain ⟨_, hunb⟩ := uninsertRows_insertRows T.rows 0 x (Nat.zero_le _) (fun i _ ↦ T.row_sorted i)
  have hp : uninsertRows (update r.1.rows r.2 (r.1.rows r.2).dropLast) r.2.1
      ((r.1.rows r.2).getLast (T.insert_isOuterCorner x).1) = (T.rows, x) := by
    simpa [r, SSYT.insert, uninsertRows] using hunb
  have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; exact Prod.ext (SSYT.ext h1) h2
/-- Row insertion is a left inverse to reverse insertion at any outer corner. -/
theorem SSYT.insert_uninsert {N : ℕ} (T : SSYT N N) (endRow : Fin N) (hne : T.rows endRow ≠ [])
    (hcorner : ∀ j : Fin N, endRow < j → T.shape j < T.shape endRow) :
    let res := T.uninsert endRow hne hcorner; res.1.insert res.2 = (T, endRow) := by
  dsimp only [SSYT.insert, SSYT.uninsert]
  let b := (T.rows endRow).getLast hne; let cur := (T.popLast endRow hcorner).rows
  have hle : ∀ y ∈ (T.rows endRow).dropLast, y ≤ b := fun y hy ↦ by
    obtain ⟨c, hc, rfl⟩ := getElem_of_mem hy; rw [length_dropLast] at hc; rw [getElem_dropLast]
    have := List.length_pos_iff.mpr hne; simpa [b, getLast_eq_getElem] using
      pairwise_le_getElem (T.row_sorted endRow) (by omega : c ≤ _ - 1) (by omega)
  have hrb : rowBump b (cur endRow) = (T.rows endRow, none) := by
    simp only [cur, SSYT.popLast, update_self]
    rw [rowBump_of_forall_le hle, dropLast_append_getLast hne]
  have hins : insertRows cur endRow.1 b = (T.rows, endRow) := by
    rw [insertRows_of_none endRow.2 hrb]; exact Prod.ext (update_restore T.rows endRow _) rfl
  have hp := (uninsert_core T endRow hne hcorner).2.2.2.trans hins
  have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; exact Prod.ext (SSYT.ext h1) h2
private lemma insertRows_endCol_le_bumpPos {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ) (x : Fin N)
    (hx : k ≤ x.1) (hadj : ∀ (m : ℕ) (hm : m + 1 < N), k ≤ m →
      RowColStrict (rows ⟨m, by omega⟩) (rows ⟨m + 1, hm⟩)) :
    (rows (insertRows rows k x).2).length ≤ bumpPos x (rows ⟨k, Nat.lt_of_le_of_lt hx x.2⟩) := by
  have hk : k < N := Nat.lt_of_le_of_lt hx x.2
  rcases h : rowBump x (rows ⟨k, hk⟩) with ⟨r', none | b⟩
  · rw [insertRows_of_none hk h, (rowBump_none_spec (by rw [h])).2.1]
  · have hsome : (rowBump x (rows ⟨k, hk⟩)).2 = some b := by rw [h]
    have hxb := rowBump_lt_of_some hsome; rw [insertRows_of_some hk h]
    let rows1 := update rows ⟨k, hk⟩ r'
    have hih := insertRows_endCol_le_bumpPos rows1 (k + 1) b (by omega) fun m hm hkm ↦ by
      simp only [rows1, update_of_ne (fin_mk_ne (by omega : m ≠ k)),
        update_of_ne (fin_mk_ne (by omega : m + 1 ≠ k))]; exact hadj m hm (by omega)
    have hge := (insertRows_spec rows1 (k + 1) b (by omega)).1
    have hne : (insertRows rows1 (k + 1) b).2 ≠ ⟨k, hk⟩ := fun e ↦ by rw [e] at hge; simp at hge
    rw [show rows1 _ = rows _ from update_of_ne hne _ _,
      show rows1 ⟨k + 1, by omega⟩ = rows ⟨k + 1, by omega⟩ from
        update_of_ne (fin_mk_ne (by omega)) _ _] at hih
    exact le_trans hih (rowBump_colStrict_and_bumpPos (hadj k (by omega) le_rfl) hsome).1
termination_by N - k
private lemma insertRows_congr_ge {N : ℕ} {rows₁ rows₂ : Fin N → List (Fin N)} (k : ℕ) (x : Fin N)
    (hx : k ≤ x.1) (heq : ∀ i : Fin N, k ≤ i.1 → rows₁ i = rows₂ i) :
    (insertRows rows₁ k x).2 = (insertRows rows₂ k x).2 ∧
    ∀ i : Fin N, k ≤ i.1 → (insertRows rows₁ k x).1 i = (insertRows rows₂ k x).1 i := by
  have hk : k < N := Nat.lt_of_le_of_lt hx x.2
  rcases h : rowBump x (rows₂ ⟨k, hk⟩) with ⟨r', none | b⟩
  · have h₁ : rowBump x (rows₁ ⟨k, hk⟩) = (r', none) := by rw [heq ⟨k, hk⟩ le_rfl, h]
    rw [insertRows_of_none hk h₁, insertRows_of_none hk h]
    exact ⟨rfl, fun i hi ↦ if hik : i = ⟨k, hk⟩ then (by subst hik; simp)
      else (by simp [update_of_ne hik, heq i hi])⟩
  · have h₁ : rowBump x (rows₁ ⟨k, hk⟩) = (r', some b) := by rw [heq ⟨k, hk⟩ le_rfl, h]
    have hxb := rowBump_lt_of_some (by rw [h])
    rw [insertRows_of_some hk h₁, insertRows_of_some hk h]
    obtain ⟨hend, hrest⟩ := insertRows_congr_ge (k + 1) b (by omega)
      (rows₁ := update rows₁ ⟨k, hk⟩ r') (rows₂ := update rows₂ ⟨k, hk⟩ r') fun i hi ↦ by
        have hne : i ≠ ⟨k, hk⟩ := fun h' ↦ by subst h'; dsimp at hi; omega
        simp [update_of_ne hne, heq i (by omega)]
    refine ⟨hend, fun i hi ↦ ?_⟩; by_cases hik : i = ⟨k, hk⟩
    · subst hik; rw [(insertRows_spec _ (k + 1) b (by omega)).2.1 ⟨k, hk⟩ (by simp),
        (insertRows_spec _ (k + 1) b (by omega)).2.1 ⟨k, hk⟩ (by simp)]; simp
    · exact hrest i (by have : i.1 ≠ k := fun h' ↦ hik (Fin.ext h'); omega)
termination_by N - k
private lemma insertRows_two_some_reduce {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ)
    {x₁ x₂ b₁ b₂ : Fin N} (hx₁ : k ≤ x₁.1) (hx₂ : k ≤ x₂.1) {r₁ r₂ : List (Fin N)}
    (h₁ : rowBump x₁ (rows ⟨k, Nat.lt_of_le_of_lt hx₁ x₁.2⟩) = (r₁, some b₁))
    (h₂ : rowBump x₂ r₁ = (r₂, some b₂)) :
    let res₁ := insertRows rows k x₁; let res₂ := insertRows res₁.1 k x₂
    let sub₁ := insertRows rows (k + 1) b₁; let sub₂ := insertRows sub₁.1 (k + 1) b₂
    res₁.2 = sub₁.2 ∧ res₂.2 = sub₂.2 ∧ res₁.1 res₂.2 = sub₁.1 sub₂.2 := by
  have hk : k < N := Nat.lt_of_le_of_lt hx₁ x₁.2
  have hxb₁ := rowBump_lt_of_some (by rw [h₁]); have hxb₂ := rowBump_lt_of_some (by rw [h₂])
  dsimp only; have hres₁ := insertRows_of_some hk h₁
  have hres₁_k : (insertRows rows k x₁).1 ⟨k, hk⟩ = r₁ := by
    rw [hres₁, (insertRows_spec _ (k + 1) b₁ (by omega)).2.1 ⟨k, hk⟩ (by simp), update_self]
  have hres₂ := insertRows_of_some (rows := (insertRows rows k x₁).1) hk (by rw [hres₁_k, h₂])
  have hc₁ := insertRows_congr_ge (k + 1) b₁ (by omega) (rows₁ := update rows ⟨k, hk⟩ r₁)
    (rows₂ := rows) fun i hi ↦ update_of_ne (fun h' ↦ by subst h'; dsimp at hi; omega) _ _
  have hc₂ := insertRows_congr_ge (k + 1) b₂ (by omega)
    (rows₁ := update (insertRows rows k x₁).1 ⟨k, hk⟩ r₂)
    (rows₂ := (insertRows rows (k + 1) b₁).1) fun i hi ↦ by
      rw [update_of_ne (fun h' ↦ by subst h'; dsimp at hi; omega), hres₁]; exact hc₁.2 i hi
  rw [hres₂, hc₂.1, hres₁]; exact ⟨hc₁.1, rfl, hc₁.2 _ (insertRows_spec _ (k + 1) b₂ (by omega)).1⟩
private lemma insertRows_rowBumping_le {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ) (x₁ x₂ : Fin N)
    (hx₁ : k ≤ x₁.1) (hx₂ : k ≤ x₂.1) (hle : x₁ ≤ x₂)
    (hsort : ∀ i : Fin N, k ≤ i.1 → (rows i).Pairwise (· ≤ ·))
    (hadj : ∀ (m : ℕ) (hm : m + 1 < N), k ≤ m →
      RowColStrict (rows ⟨m, by omega⟩) (rows ⟨m + 1, hm⟩)) :
    let res₁ := insertRows rows k x₁; let res₂ := insertRows res₁.1 k x₂
    res₂.2 ≤ res₁.2 ∧ (rows res₁.2).length < (res₁.1 res₂.2).length := by
  have hk : k < N := Nat.lt_of_le_of_lt hx₁ x₁.2; dsimp only
  rcases h₁ : rowBump x₁ (rows ⟨k, hk⟩) with ⟨r₁, none | b₁⟩
  · obtain ⟨hr₁_eq, _, hle_r⟩ := rowBump_none_spec (by rw [h₁])
    have hr₁ : r₁ = rows ⟨k, hk⟩ ++ [x₁] := by rw [← hr₁_eq, h₁]
    have hrb₂ : rowBump x₂ r₁ = (r₁ ++ [x₂], none) := rowBump_of_forall_le fun y hy ↦ by
      rw [hr₁] at hy; exact (mem_append.mp hy).elim (fun m ↦ le_trans (hle_r y m) hle)
        (fun m ↦ (List.mem_singleton.mp m) ▸ hle)
    rw [insertRows_of_none hk h₁, insertRows_of_none hk (by simpa using hrb₂)]; simp [hr₁]
  · have hsome₁ : (rowBump x₁ (rows ⟨k, hk⟩)).2 = some b₁ := by rw [h₁]
    have hxb₁ := rowBump_lt_of_some hsome₁; have hres₁_eq := insertRows_of_some hk h₁
    have hres₁_k : (insertRows rows k x₁).1 ⟨k, hk⟩ = r₁ := by
      rw [hres₁_eq, (insertRows_spec _ (k + 1) b₁ (by omega)).2.1 ⟨k, hk⟩ (by simp), update_self]
    rcases h₂ : rowBump x₂ r₁ with ⟨r₂, none | b₂⟩
    · rw [insertRows_of_none hk (by rw [hres₁_k, h₂])]
      have hge₁ : k + 1 ≤ (insertRows rows k x₁).2.1 := by
        rw [hres₁_eq]; exact (insertRows_spec _ (k + 1) b₁ (by omega)).1
      have hend_le := insertRows_endCol_le_bumpPos rows k x₁ hx₁ hadj
      obtain ⟨hp₁, _, _, _, hset₁⟩ := rowBump_some_spec hsome₁
      have hlen_r₁ : r₁.length = (rows ⟨k, hk⟩).length := by
        rw [show r₁ = (rowBump x₁ (rows ⟨k, hk⟩)).1 by rw [h₁], hset₁, length_set]
      exact ⟨Fin.le_def.mpr (by dsimp; omega), by rw [hres₁_k, hlen_r₁]; omega⟩
    · have hb₁_le := rowBump_two_le (hsort ⟨k, hk⟩ le_rfl) hle h₁ h₂
      have hxb₂ := rowBump_lt_of_some (by rw [h₂])
      obtain ⟨hr1, hr2, hrc⟩ := insertRows_two_some_reduce rows k hx₁ hx₂ h₁ h₂
      obtain ⟨hih_r, hih_c⟩ := insertRows_rowBumping_le rows (k + 1) b₁ b₂ (by omega) (by omega)
        hb₁_le (fun i hi ↦ hsort i (by omega)) (fun m hm hkm ↦ hadj m hm (by omega))
      rw [hrc, hr1, hr2]; exact ⟨hih_r, hih_c⟩
termination_by N - k
private lemma insertRows_rowBumping_lt {N : ℕ} (rows : Fin N → List (Fin N)) (k : ℕ) (x₁ x₂ : Fin N)
    (hx₁ : k ≤ x₁.1) (hx₂ : k ≤ x₂.1) (hlt : x₂ < x₁) :
    (insertRows rows k x₁).2 < (insertRows (insertRows rows k x₁).1 k x₂).2 := by
  have hk : k < N := Nat.lt_of_le_of_lt hx₁ x₁.2
  rcases h₁ : rowBump x₁ (rows ⟨k, hk⟩) with ⟨r₁, none | b₁⟩
  · obtain ⟨r₂, b₂, h₂, _⟩ := rowBump_two_lt hlt h₁; have hxb₂ := rowBump_lt_of_some (by rw [h₂])
    rw [insertRows_of_none hk h₁]
    have hge₂ : k + 1 ≤ (insertRows (update rows ⟨k, hk⟩ r₁) k x₂).2.1 := by
      rw [insertRows_of_some hk (by simpa using h₂)]
      exact (insertRows_spec _ (k + 1) b₂ (by omega)).1
    exact Fin.lt_def.mpr (by dsimp; omega)
  · obtain ⟨r₂, b₂, h₂, hlt_b⟩ := rowBump_two_lt hlt h₁
    have hxb₁ := rowBump_lt_of_some (by rw [h₁]); have hxb₂ := rowBump_lt_of_some (by rw [h₂])
    obtain ⟨hr1, hr2, _⟩ := insertRows_two_some_reduce rows k hx₁ hx₂ h₁ h₂; rw [hr1, hr2]
    exact insertRows_rowBumping_lt rows (k + 1) b₁ b₂ (by omega) (by omega) (hlt_b b₁ rfl)
termination_by N - k
/-- Row Bumping Lemma (`x₁ ≤ x₂`): second new box lies weakly above and strictly right of first. -/
theorem SSYT.insert_rowBumping_le {N : ℕ} (T : SSYT N N) {x₁ x₂ : Fin N} (hle : x₁ ≤ x₂) :
    let res₁ := T.insert x₁; let res₂ := res₁.1.insert x₂
    res₂.2 ≤ res₁.2 ∧ T.shape res₁.2 < res₁.1.shape res₂.2 :=
  insertRows_rowBumping_le T.rows 0 x₁ x₂ (Nat.zero_le _) (Nat.zero_le _) hle
    (fun i _ ↦ T.row_sorted i)
    (fun m hm _ ↦ T.col_strict ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega)))
/-- Row Bumping Lemma (`x₂ < x₁`): the second new box lies strictly below the first. -/
theorem SSYT.insert_rowBumping_lt {N : ℕ} (T : SSYT N N) {x₁ x₂ : Fin N} (hlt : x₂ < x₁) :
    let res₁ := T.insert x₁; let res₂ := res₁.1.insert x₂; res₁.2 < res₂.2 :=
  insertRows_rowBumping_lt T.rows 0 x₁ x₂ (Nat.zero_le _) (Nat.zero_le _) hlt
end TableauInsertion
/-! ### 4. The Robinson–Schensted–Knuth (RSK) Bijection -/
section RSK
/-- Lexicographic order key `r * N + c` on pairs `(r, c) : Fin M × Fin N`. -/
def lexKey {M N : ℕ} (p : Fin M × Fin N) : ℕ := p.1.1 * N + p.2.1
private lemma lexKey_le_iff {M N : ℕ} (a b : Fin M × Fin N) :
    lexKey a ≤ lexKey b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by
  simp only [lexKey, Fin.lt_def, Fin.le_def, Fin.ext_iff]; have := a.2.2; have := b.2.2
  refine ⟨fun h ↦ if h1 : a.1.1 < b.1.1 then Or.inl h1 else if h2 : a.1.1 = b.1.1
      then Or.inr ⟨h2, by nlinarith⟩
      else absurd (Nat.mul_le_mul_right N (show b.1.1 + 1 ≤ a.1.1 by omega)) (by nlinarith),
    fun h ↦ h.elim (fun hlt ↦ by
      have := Nat.mul_le_mul_right N (show a.1.1 + 1 ≤ b.1.1 from hlt); nlinarith)
      fun ⟨_, _⟩ ↦ by nlinarith⟩
private lemma lexKey_inj {M N : ℕ} {a b : Fin M × Fin N} (h : lexKey a = lexKey b) : a = b := by
  rcases (lexKey_le_iff a b).mp h.le with h1 | ⟨e, l⟩ <;>
    rcases (lexKey_le_iff b a).mp h.symm.le with h2 | ⟨e2, g⟩
  exacts [absurd (lt_trans h1 h2) (lt_irrefl _), absurd (e2 ▸ h1) (lt_irrefl _),
    absurd (e ▸ h2) (lt_irrefl _), Prod.ext e (le_antisymm l g)]
private lemma pairwise_lex_eq_of_count {M N : ℕ} {w₁ w₂ : List (Fin M × Fin N)}
    (h₁ : w₁.Pairwise (fun a b ↦ lexKey a ≤ lexKey b))
    (h₂ : w₂.Pairwise (fun a b ↦ lexKey a ≤ lexKey b))
    (hc : ∀ p, w₁.count p = w₂.count p) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => rfl | cons b _ => have := hc b; simp at this
  | cons a as ih => cases w₂ with | nil => have := hc a; simp at this | cons b bs =>
    have ⟨ha, has⟩ := pairwise_cons.mp h₁; have ⟨hb, hbs⟩ := pairwise_cons.mp h₂
    have hab : lexKey a ≤ lexKey b := by
      rcases List.mem_cons.mp (List.count_pos_iff.mp (by rw [hc b]; simp)) with rfl | hm
      exacts [le_rfl, ha b hm]
    have hba : lexKey b ≤ lexKey a := by
      rcases List.mem_cons.mp (List.count_pos_iff.mp (by rw [← hc a]; simp)) with rfl | hm
      exacts [le_rfl, hb a hm]
    cases lexKey_inj (le_antisymm hab hba); exact congrArg (a :: ·) (ih has hbs fun p ↦ by
      have := hc p; simp only [count_cons] at this; omega)
/-- Expand a matrix `A : Fin M → Fin N → ℕ` into its lexicographically sorted biword. -/
def matrixToBiword {M N : ℕ} (A : Fin M → Fin N → ℕ) : List (Fin M × Fin N) :=
  (finRange M).flatMap fun r ↦ (finRange N).flatMap fun c ↦ List.replicate (A r c) (r, c)
lemma matrixToBiword_pairwise {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    (matrixToBiword A).Pairwise (fun a b ↦ lexKey a ≤ lexKey b) := by
  rw [matrixToBiword, pairwise_flatMap]
  refine ⟨fun r _ ↦ pairwise_flatMap.mpr ⟨fun c _ ↦ pairwise_replicate.mpr (Or.inr le_rfl),
      (pairwise_lt_finRange N).imp fun hlt x hx y hy ↦ by
        rw [mem_replicate] at hx hy; rw [hx.2, hy.2]
        exact (lexKey_le_iff _ _).mpr (Or.inr ⟨rfl, le_of_lt hlt⟩)⟩,
    (pairwise_lt_finRange M).imp fun hlt x hx y hy ↦ by
      simp only [mem_flatMap, mem_replicate] at hx hy
      obtain ⟨_, _, _, rfl⟩ := hx; obtain ⟨_, _, _, rfl⟩ := hy
      exact (lexKey_le_iff _ _).mpr (Or.inl hlt)⟩
private lemma matrixToBiword_count {M N : ℕ} (A : Fin M → Fin N → ℕ) (r : Fin M) (c : Fin N) :
    (matrixToBiword A).count (r, c) = A r c := by
  simp only [matrixToBiword, count_flatMap, comp_apply, ← Fin.sum_univ_def]
  have hi : ∀ r' : Fin M, (∑ c' : Fin N, (List.replicate (A r' c') (r', c')).count (r, c)) =
      if r' = r then A r c else 0 := fun r' ↦ if hr : r' = r then (by
      subst hr; simp only [↓reduceIte, count_replicate, beq_iff_eq, Prod.mk.injEq, true_and]
      have h1 : ∀ c' : Fin N, (if c' = c then A r' c' else 0) = if c' = c then A r' c else 0 :=
        fun c' ↦ by split_ifs with h <;> simp [h]
      simp_rw [h1]; rw [sum_ite_eq']; simp)
    else (by simp only [hr, ↓reduceIte]
             exact sum_eq_zero fun c' _ ↦ by simp [count_replicate, beq_iff_eq, Prod.mk.injEq, hr])
  simp_rw [hi]; rw [sum_ite_eq']; simp
private lemma matrixToBiword_length {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    (matrixToBiword A).length = ∑ r : Fin M, ∑ c : Fin N, A r c := by
  simp only [matrixToBiword, length_flatMap, length_replicate, ← Fin.sum_univ_def]
/-- Single RSK insertion step updating `(P, Qrows)`. -/
def rskStep {M N : ℕ} (st : SSYT N N × (Fin N → List (Fin M))) (rc : Fin M × Fin N) :
    SSYT N N × (Fin N → List (Fin M)) :=
  let ins := st.1.insert rc.2; (ins.1, update st.2 ins.2 (st.2 ins.2 ++ [rc.1]))
/-- Forward RSK fold on a biword `w`, producing `(P, Qrows)`. -/
def rskFold {M N : ℕ} (w : List (Fin M × Fin N)) : SSYT N N × (Fin N → List (Fin M)) :=
  w.foldl rskStep (SSYT.empty N N, fun _ ↦ [])
private lemma rskFold_concat {M N : ℕ} (w : List (Fin M × Fin N)) (rc : Fin M × Fin N) :
    rskFold (w ++ [rc]) = rskStep (rskFold w) rc := List.foldl_concat _ _ _ _
lemma rskFold_counts {M N : ℕ} (w : List (Fin M × Fin N)) :
    (∀ i : Fin N, ((rskFold w).2 i).length = (rskFold w).1.shape i) ∧
    (rskFold w).1.weight = w.length ∧
    (∀ c : Fin N, (rskFold w).1.entryCount c = (w.map Prod.snd).count c) ∧
    (∀ r : Fin M, (∑ i : Fin N, ((rskFold w).2 i).count r) = (w.map Prod.fst).count r) := by
  refine List.reverseRecOn w ⟨fun _ ↦ rfl, by simp [rskFold], fun _ ↦ by simp [rskFold],
    fun _ ↦ by simp [rskFold]⟩ fun w rc ⟨hsh, hwt, hP, hQ⟩ ↦ ?_
  rw [rskFold_concat]; dsimp only [rskStep]
  refine ⟨fun i ↦ by rw [SSYT.insert_shape]; exact if hi : i = ((rskFold w).1.insert rc.2).2
      then (by subst hi; simp [hsh]) else (by simp [hi, hsh]),
    by rw [SSYT.insert_weight, hwt]; simp, fun c ↦ by
      rw [SSYT.insert_entryCount, hP c, map_append, List.map_singleton, count_append,
        count_singleton]
      exact if h : c = rc.2 then (by subst h; simp) else (by simp [h, beq_false_of_ne (Ne.symm h)]),
    fun r ↦ ?_⟩
  set k := ((rskFold w).1.insert rc.2).2; rw [← add_sum_erase _ _ (mem_univ k),
    sum_congr rfl fun i hi ↦ by rw [update_of_ne (ne_of_mem_erase hi)], update_self, count_append,
    count_singleton, map_append, List.map_singleton, count_append, count_singleton]
  have hq := hQ r; rw [← add_sum_erase _ (fun i ↦ ((rskFold w).2 i).count r) (mem_univ k)] at hq
  omega
lemma rskFold_valid {M N : ℕ} (w : List (Fin M × Fin N))
    (hw : w.Pairwise (fun a b ↦ lexKey a ≤ lexKey b)) :
    let Q := (rskFold w).2; (∀ i : Fin N, (Q i).Pairwise (· ≤ ·)) ∧
    (∀ (i j : Fin N), i < j → RowColStrict (Q i) (Q j)) ∧
    (∀ (w₀ : List (Fin M × Fin N)) (r₀ : Fin M) (c₀ : Fin N), w = w₀ ++ [(r₀, c₀)] →
      let endRow := ((rskFold w₀).1.insert c₀).2; let col₀ := (rskFold w₀).1.shape endRow
      (∀ i : Fin N, ∀ x ∈ Q i, x ≤ r₀) ∧
      (∀ (i : Fin N) c (hc : c < (Q i).length), (Q i)[c]'hc = r₀ → c ≤ col₀ ∧ endRow ≤ i)) := by
  revert hw; refine List.reverseRecOn w (fun _ ↦ ⟨fun _ ↦ List.Pairwise.nil,
    fun _ _ _ _ hc ↦ absurd hc (Nat.not_lt_zero _), fun _ _ _ heq ↦ by simp at heq⟩)
    fun w ⟨r, c⟩ ih hw ↦ ?_
  have hw_p := pairwise_append.mp hw; obtain ⟨hsort, hcol, hlast⟩ := ih hw_p.1
  have hsh := (rskFold_counts w).1; let P₀ := (rskFold w).1; let Q₀ := (rskFold w).2
  let ins := P₀.insert c; have hstep : rskFold (w ++ [(r, c)]) =
    (ins.1, update Q₀ ins.2 (Q₀ ins.2 ++ [r])) := rskFold_concat w (r, c)
  have hbound : (∀ i : Fin N, ∀ x ∈ Q₀ i, x ≤ r) ∧
      (∀ (i : Fin N) (col : ℕ) (hc : col < (Q₀ i).length),
        (Q₀ i)[col]'hc = r → col < P₀.shape ins.2 ∧ ins.2 ≤ i) := by
    by_cases hw0 : w = []
    · subst hw0; exact ⟨fun _ _ h ↦ by simp [Q₀, rskFold] at h,
        fun _ _ h _ ↦ by simp [Q₀, rskFold] at h⟩
    · have hweq := (dropLast_append_getLast hw0).symm
      rcases hgl : w.getLast hw0 with ⟨r₀, c₀⟩; rw [hgl] at hweq
      obtain ⟨hle₀, hmax₀⟩ := hlast w.dropLast r₀ c₀ hweq
      have hlex := hw_p.2.2 (r₀, c₀) (by rw [hweq]; simp) (r, c) (by simp)
      rcases (lexKey_le_iff _ _).mp hlex with hlt | ⟨rfl, hcle⟩
      · exact ⟨fun i x hx ↦ le_trans (hle₀ i x hx) (le_of_lt hlt),
          fun i col hc heq ↦ absurd (heq ▸ hle₀ i _ (getElem_mem hc)) (not_le_of_gt hlt)⟩
      · have hP₀ : P₀ = ((rskFold w.dropLast).1.insert c₀).1 := by
          conv_lhs => dsimp only [P₀]; rw [hweq, rskFold_concat]
          rfl
        have hrb := SSYT.insert_rowBumping_le (rskFold w.dropLast).1 hcle
        have hrle : ins.2 ≤ ((rskFold w.dropLast).1.insert c₀).2 := by simpa [ins, hP₀] using hrb.1
        have hclt : (rskFold w.dropLast).1.shape ((rskFold w.dropLast).1.insert c₀).2 <
            P₀.shape ins.2 := by simpa [ins, hP₀] using hrb.2
        exact ⟨hle₀, fun i col hc heq ↦ let ⟨hc0, hi0⟩ := hmax₀ i col hc heq
          ⟨lt_of_le_of_lt hc0 hclt, le_trans hrle hi0⟩⟩
  rw [hstep]; dsimp only
  refine ⟨pairwise_update hsort ins.2 _ (pairwise_append.mpr ⟨hsort ins.2, pairwise_singleton _ _,
      fun x hx _ hy ↦ (List.mem_singleton.mp hy) ▸ hbound.1 ins.2 x hx⟩),
    fun i j hij col hcj ↦ ?_, fun w₀ r₀ c₀ heq ↦ ?_⟩
  · by_cases hj : j = ins.2
    · subst hj; simp only [update_of_ne (ne_of_lt hij), update_self] at hcj ⊢
      rw [length_append, length_singleton] at hcj; by_cases hlt : col < (Q₀ ins.2).length
      · obtain ⟨hci, hs⟩ := hcol i ins.2 hij col hlt
        exact ⟨hci, by simpa [getElem_append_left hlt] using hs⟩
      · have hceq : col = (Q₀ ins.2).length := (by omega); have hci : col < (Q₀ i).length := by
          rw [hsh ins.2] at hceq; rw [hsh i]; have ha := ins.1.shape_antitone (le_of_lt hij)
          rw [P₀.insert_shape c i, P₀.insert_shape c ins.2] at ha
          simp only [ne_of_lt hij, ↓reduceIte, ins] at ha; dsimp only [ins, P₀] at ha hceq ⊢; omega
        refine ⟨hci, ?_⟩
        rw [show (Q₀ ins.2 ++ [r])[col]'(by rw [length_append, length_singleton]; omega) = r by
          simp [hceq]]
        rcases eq_or_lt_of_le (hbound.1 i _ (getElem_mem hci)) with heq | hlt'
        · exfalso; have hltc := (hbound.2 i col hci heq).1; rw [hsh ins.2] at hceq
          dsimp only [P₀] at hltc; omega
        · exact hlt'
    · simp only [update_of_ne hj] at hcj ⊢; obtain ⟨hci, hs⟩ := hcol i j hij col hcj
      by_cases hi : i = ins.2
      · subst hi; simp only [update_self]; exact ⟨by dsimp only [Q₀]; rw [length_append]; omega,
          by dsimp only [Q₀]; rw [getElem_append_left hci]; exact hs⟩
      · simp only [update_of_ne hi]; exact ⟨hci, hs⟩
  · cases List.append_inj_right' heq rfl; cases List.append_inj_left' heq rfl
    refine ⟨fun i x hx ↦ if hi : i = ins.2 then (by
        subst hi; simp only [update_self, mem_append, List.mem_singleton] at hx
        exact hx.elim (hbound.1 ins.2 x) (· ▸ le_rfl))
      else (by rw [update_of_ne hi] at hx; exact hbound.1 i x hx), fun i col hc hval ↦ ?_⟩
    by_cases hi : i = ins.2
    · subst hi; simp only [update_self] at hc hval; by_cases hlt : col < (Q₀ ins.2).length
      · rw [getElem_append_left hlt] at hval; exact ⟨le_of_lt (hbound.2 _ col hlt hval).1, le_rfl⟩
      · rw [length_append, length_singleton, hsh ins.2] at hc
        exact ⟨by dsimp only [ins, P₀] at hc ⊢; omega, le_rfl⟩
    · simp only [update_of_ne hi] at hc hval; have h := hbound.2 i col hc hval
      exact ⟨le_of_lt h.1, h.2⟩
/-- Find `(r, i)`: maximal last entry `r` of `rows` and first row `i` attaining it. -/
def findMaxLast {M N : ℕ} (rows : Fin N → List (Fin M)) : List (Fin N) → Option (Fin M × Fin N)
  | [] => none
  | i :: is => match (rows i).getLast? with
    | none => findMaxLast rows is
    | some x => match findMaxLast rows is with
      | none => some (x, i)
      | some (y, j) => if x < y then some (y, j) else some (x, i)
private lemma findMaxLast_none_iff {M N : ℕ} (rows : Fin N → List (Fin M)) (l : List (Fin N)) :
    findMaxLast rows l = none ↔ ∀ i ∈ l, rows i = [] := by
  induction l with | nil => simp [findMaxLast] | cons i is ih =>
    simp only [findMaxLast]; cases h : (rows i).getLast? with
    | none => have hnil := getLast?_eq_none_iff.mp h; rw [ih]
              exact ⟨fun ha j hj ↦ (List.mem_cons.mp hj).elim (· ▸ hnil) (ha j),
                fun ha j hj ↦ ha j (List.mem_cons_of_mem i hj)⟩
    | some x => have hne : rows i ≠ [] := fun hnil ↦ by simp [hnil] at h
                cases findMaxLast rows is with
                | none => exact ⟨by simp, fun ha ↦ absurd (ha i List.mem_cons_self) hne⟩
                | some yj => rcases yj with ⟨y, j⟩; dsimp only; split_ifs <;>
                             exact ⟨by simp, fun ha ↦ absurd (ha i List.mem_cons_self) hne⟩
private lemma findMaxLast_some_aux {M N : ℕ} (rows : Fin N → List (Fin M)) {l : List (Fin N)}
    (hl : l.Pairwise (· < ·)) {r : Fin M} {i : Fin N} (h : findMaxLast rows l = some (r, i)) :
    i ∈ l ∧ (rows i).getLast? = some r ∧ (∀ j ∈ l, ∀ y, (rows j).getLast? = some y → y ≤ r) ∧
    (∀ j ∈ l, (rows j).getLast? = some r → i ≤ j) := by
  induction l generalizing r i with | nil => simp [findMaxLast] at h | cons a as ih =>
    have ⟨ha, has⟩ := pairwise_cons.mp hl; simp only [findMaxLast] at h
    cases ha_l : (rows a).getLast? with
    | none => rw [ha_l] at h; obtain ⟨hm, hl', hmax, hmin⟩ := ih has h
              exact ⟨List.mem_cons_of_mem a hm, hl',
                fun j hj y hy ↦ (List.mem_cons.mp hj).elim (fun e ↦ by subst e; simp [ha_l] at hy)
                  (hmax j · y hy), fun j hj hr ↦ (List.mem_cons.mp hj).elim
                  (fun e ↦ by subst e; simp [ha_l] at hr) (hmin j · hr)⟩
    | some x => rw [ha_l] at h; cases hrest : findMaxLast rows as with
      | none => rw [hrest] at h; cases h; have hnil := (findMaxLast_none_iff rows as).mp hrest
                exact ⟨List.mem_cons_self, ha_l, fun j hj y hy ↦ (List.mem_cons.mp hj).elim
                  (fun e ↦ by subst e; rw [ha_l] at hy; cases hy; exact le_rfl)
                  (fun m ↦ by rw [hnil j m] at hy; simp at hy), fun j hj _ ↦
                  (List.mem_cons.mp hj).elim (· ▸ le_rfl) (fun m ↦ le_of_lt (ha j m))⟩
      | some yj =>
        rcases yj with ⟨y, j⟩; rw [hrest] at h; obtain ⟨hm, hl', hmax, hmin⟩ := ih has hrest
        by_cases hxy : x < y <;> simp only [hxy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        · rcases h with ⟨rfl, rfl⟩; exact ⟨List.mem_cons_of_mem a hm, hl',
            fun k hk z hz ↦ (List.mem_cons.mp hk).elim (fun e ↦ by
              subst e; rw [ha_l] at hz; cases hz; exact le_of_lt hxy) (hmax k · z hz),
            fun k hk hr ↦ (List.mem_cons.mp hk).elim (fun e ↦ by
              subst e; rw [ha_l] at hr; cases hr; exact absurd hxy (lt_irrefl _)) (hmin k · hr)⟩
        · rcases h with ⟨rfl, rfl⟩; exact ⟨List.mem_cons_self, ha_l,
            fun k hk z hz ↦ (List.mem_cons.mp hk).elim
              (fun e ↦ by subst e; rw [ha_l] at hz; cases hz; exact le_rfl)
              (fun m ↦ le_trans (hmax k m z hz) (le_of_not_gt hxy)),
            fun k hk _ ↦ (List.mem_cons.mp hk).elim (· ▸ le_rfl) (fun m ↦ le_of_lt (ha k m))⟩
private lemma row_le_getLast {K : ℕ} {l : List (Fin K)} (hl : l.Pairwise (· ≤ ·))
    {x r : Fin K} (hlast : l.getLast? = some r) (hx : x ∈ l) : x ≤ r := by
  have hne : l ≠ [] := fun hnil ↦ by simp [hnil] at hlast
  obtain ⟨c, hc, rfl⟩ := getElem_of_mem hx; have := List.length_pos_iff.mpr hne
  have hrl := Option.some.inj ((getLast?_eq_some_getLast hne).symm.trans hlast)
  rw [← hrl, getLast_eq_getElem hne]; exact pairwise_le_getElem hl (by omega) (by omega)
lemma findMaxLast_spec {M N : ℕ} (Q : SSYT M N) {r : Fin M} {i : Fin N}
    (h : findMaxLast Q.rows (finRange N) = some (r, i)) :
    ∃ (hne : Q.rows i ≠ []), (Q.rows i).getLast hne = r ∧
      (∀ j : Fin N, ∀ y ∈ Q.rows j, y ≤ r) ∧ (∀ j : Fin N, r ∈ Q.rows j → i ≤ j) ∧
      (∀ j : Fin N, i < j → Q.shape j < Q.shape i) := by
  obtain ⟨_, hlast, hmax, hmin⟩ := findMaxLast_some_aux Q.rows (pairwise_lt_finRange N) h
  have hne : Q.rows i ≠ [] := fun hnil ↦ by simp [hnil] at hlast
  have hgl : (Q.rows i).getLast hne = r :=
    Option.some.inj ((getLast?_eq_some_getLast hne).symm.trans hlast)
  have hall : ∀ j : Fin N, ∀ y ∈ Q.rows j, y ≤ r := fun j y hy ↦ by
    have hj := List.ne_nil_of_mem hy
    exact le_trans (row_le_getLast (Q.row_sorted j) (getLast?_eq_some_getLast hj) hy)
      (hmax j (mem_finRange j) _ (getLast?_eq_some_getLast hj))
  refine ⟨hne, hgl, hall, fun j hr ↦ by
      have hj := List.ne_nil_of_mem hr
      have h1 := row_le_getLast (Q.row_sorted j) (getLast?_eq_some_getLast hj) hr
      have h2 := hmax j (mem_finRange j) _ (getLast?_eq_some_getLast hj)
      exact hmin j (mem_finRange j) (by rw [getLast?_eq_some_getLast hj, le_antisymm h2 h1]),
    fun j hij ↦ by
      by_contra hnot; have hle : (Q.rows i).length ≤ (Q.rows j).length := by
        simp only [SSYT.shape_def] at hnot; omega
      have := List.length_pos_iff.mpr hne
      obtain ⟨_, hs⟩ := Q.col_strict i j hij ((Q.rows i).length - 1) (by omega)
      rw [← getLast_eq_getElem hne, hgl] at hs; exact not_le_of_gt hs (hall j _ (getElem_mem _))⟩
private lemma findMaxLast_eq_of_spec {M N : ℕ} (Q : SSYT M N) {r : Fin M} {i : Fin N}
    (hlast : (Q.rows i).getLast? = some r) (hall : ∀ j : Fin N, ∀ y ∈ Q.rows j, y ≤ r)
    (hmin : ∀ j : Fin N, r ∈ Q.rows j → i ≤ j) : findMaxLast Q.rows (finRange N) = some (r, i) := by
  have hne : Q.rows i ≠ [] := fun hnil ↦ by simp [hnil] at hlast
  have hmem : r ∈ Q.rows i :=
    Option.some.inj ((getLast?_eq_some_getLast hne).symm.trans hlast) ▸ getLast_mem hne
  cases hf : findMaxLast Q.rows (finRange N) with
  | none => exact absurd ((findMaxLast_none_iff Q.rows _).mp hf i (mem_finRange i)) hne
  | some p => rcases p with ⟨r', i'⟩; obtain ⟨hne', hgl', hall', hmin', _⟩ := findMaxLast_spec Q hf
              cases le_antisymm (hall i' _ (hgl' ▸ getLast_mem hne')) (hall' i _ hmem)
              cases le_antisymm (hmin' i hmem) (hmin i' (hgl' ▸ getLast_mem hne')); rfl
lemma SSYT.weight_uninsert_lt {N : ℕ} (P : SSYT N N) (endRow : Fin N) (hne : P.rows endRow ≠ [])
    (hcorner : ∀ j : Fin N, endRow < j → P.shape j < P.shape endRow) :
    (P.uninsert endRow hne hcorner).1.weight < P.weight := by
  have h1 := (P.uninsert endRow hne hcorner).1.insert_weight (P.uninsert endRow hne hcorner).2
  have h2 := congrArg Prod.fst (P.insert_uninsert endRow hne hcorner); dsimp only at h2
  rw [h2] at h1; omega
lemma rows_ne_nil_of_shape {M N : ℕ} {P : SSYT N N} {Q : SSYT M N} (hsh : P.shape = Q.shape)
    {i : Fin N} (hneQ : Q.rows i ≠ []) : P.rows i ≠ [] := fun hnil ↦
  hneQ (List.eq_nil_of_length_eq_zero
    (by have := congrFun hsh i; simp [SSYT.shape_def, hnil] at this; exact this.symm))
/-- Reverse RSK correspondence: recursively peel the maximal recording entry `r` from `Q` and
reverse-insert the corresponding outer corner of `P` to reconstruct the biword. -/
def rskToBiword {M N : ℕ} (P : SSYT N N) (Q : SSYT M N) (hsh : P.shape = Q.shape) :
    List (Fin M × Fin N) := match h : findMaxLast Q.rows (finRange N) with
  | none => []
  | some (r, i) =>
    have hspec := findMaxLast_spec Q h; have hneP := rows_ne_nil_of_shape hsh hspec.1
    have hcorP : ∀ j, i < j → P.shape j < P.shape i := fun j hj ↦ hsh ▸ hspec.2.2.2.2 j hj
    let Q' := Q.popLast i hspec.2.2.2.2; let resP := P.uninsert i hneP hcorP
    have hsh' : resP.1.shape = Q'.shape := funext fun j ↦ by
      rw [P.uninsert_shape i hneP hcorP j, Q.popLast_shape i hspec.2.2.2.2 j, hsh]
    have hwt_lt : resP.1.weight < P.weight := P.weight_uninsert_lt i hneP hcorP
    rskToBiword resP.1 Q' hsh' ++ [(r, resP.2)]
termination_by P.weight
private lemma rskToBiword_none {M N : ℕ} (P : SSYT N N) (Q : SSYT M N) (hsh : P.shape = Q.shape)
    (hf : findMaxLast Q.rows (finRange N) = none) : rskToBiword P Q hsh = [] := by
  unfold rskToBiword; split; · rfl
  · rename_i r i h; rw [hf] at h; cases h
private lemma rskToBiword_some {M N : ℕ} (P : SSYT N N) (Q : SSYT M N) (hsh : P.shape = Q.shape)
    {r : Fin M} {i : Fin N} (hf : findMaxLast Q.rows (finRange N) = some (r, i)) :
    let hspec := findMaxLast_spec Q hf; let hneP := rows_ne_nil_of_shape hsh hspec.1
    let hcorP : ∀ j, i < j → P.shape j < P.shape i := fun j hj ↦ hsh ▸ hspec.2.2.2.2 j hj
    let Q' := Q.popLast i hspec.2.2.2.2; let resP := P.uninsert i hneP hcorP
    rskToBiword P Q hsh = rskToBiword resP.1 Q' (funext fun j ↦ by
      rw [P.uninsert_shape i hneP hcorP j, Q.popLast_shape i hspec.2.2.2.2 j, hsh]) ++
      [(r, resP.2)] := by
  dsimp only; conv_lhs => unfold rskToBiword
  split; · rename_i h; rw [hf] at h; cases h
  · rename_i r' i' h; cases Option.some.inj (h.symm.trans hf); rfl
private lemma rskToBiword_rskFold {M N : ℕ} (w : List (Fin M × Fin N))
    (hw : w.Pairwise (fun a b ↦ lexKey a ≤ lexKey b)) :
    let res := rskFold w; let hval := rskFold_valid w hw
    rskToBiword res.1 ⟨res.2, hval.1, hval.2.1⟩
      (funext fun i ↦ ((rskFold_counts w).1 i).symm) = w := by
  revert hw; refine List.reverseRecOn w
    (fun _ ↦ rskToBiword_none _ _ _ ((findMaxLast_none_iff _ _).mpr fun _ _ ↦ rfl))
    fun w ⟨r, c⟩ ih hw ↦ ?_
  dsimp only; have hwp := pairwise_append.mp hw; have ih' := ih hwp.1
  let res₀ := rskFold w; let hval₀ := rskFold_valid w hwp.1
  let Q₀ : SSYT M N := ⟨res₀.2, hval₀.1, hval₀.2.1⟩
  let res := rskFold (w ++ [(r, c)]); let hval := rskFold_valid (w ++ [(r, c)]) hw
  let Q : SSYT M N := ⟨res.2, hval.1, hval.2.1⟩; let k := (res₀.1.insert c).2
  have hstep : res = ((res₀.1.insert c).1, update res₀.2 k (res₀.2 k ++ [r])) :=
    rskFold_concat w (r, c)
  have hmax := hval.2.2 w r c rfl
  have hf : findMaxLast Q.rows (finRange N) = some (r, k) := findMaxLast_eq_of_spec Q
    (by change (res.2 k).getLast? = some r; rw [hstep]; simp [k]) hmax.1
    (fun j hj ↦ let ⟨col, hcol, hget⟩ := getElem_of_mem hj; (hmax.2 j col hcol hget).2)
  rw [rskToBiword_some res.1 Q _ hf]
  have hQ' : Q.popLast k (findMaxLast_spec Q hf).2.2.2.2 = Q₀ := SSYT.ext <| funext fun i ↦ by
    change update res.2 k (res.2 k).dropLast i = res₀.2 i; rw [hstep]; dsimp only
    exact if hi : i = k then (by subst hi; simp [k]) else (by simp [k, update_of_ne hi])
  have hPu : ∀ (hne1 : res.1.rows k ≠ []) (hcor1 : ∀ j, k < j → res.1.shape j < res.1.shape k),
      res.1.uninsert k hne1 hcor1 = (res₀.1, c) :=
    (show ∀ (P1 : SSYT N N), P1 = (res₀.1.insert c).1 → ∀ hne1 hcor1,
        P1.uninsert k hne1 hcor1 = (res₀.1, c)
      from by rintro _ rfl _ _; exact res₀.1.uninsert_insert c) res.1 (congrArg Prod.fst hstep)
  rw [congrArg Prod.snd (hPu _ _)]; congr 1
  exact (show ∀ (P' : SSYT N N) (Q' : SSYT M N) (hsh' : P'.shape = Q'.shape),
    P' = res₀.1 → Q' = Q₀ → rskToBiword P' Q' hsh' = w from by rintro _ _ _ rfl rfl; exact ih')
    _ _ _ (congrArg Prod.fst (hPu _ _)) hQ'
private lemma rskFold_rskToBiword {M N : ℕ} :
    ∀ (n : ℕ) (P : SSYT N N) (Q : SSYT M N) (hsh : P.shape = Q.shape), P.weight = n →
      rskFold (rskToBiword P Q hsh) = (P, Q.rows) ∧
      (rskToBiword P Q hsh).Pairwise (fun a b ↦ lexKey a ≤ lexKey b) := fun n ↦
  Nat.strongRecOn n fun n ih P Q hsh hwt ↦ by cases hf : findMaxLast Q.rows (finRange N) with
  | none =>
    have hnilQ : ∀ i, Q.rows i = [] :=
      fun i ↦ (findMaxLast_none_iff Q.rows _).mp hf i (mem_finRange i)
    have hnilP : ∀ i, P.rows i = [] :=
      fun i ↦ by have := congrFun hsh i; simpa [SSYT.shape_def, hnilQ i] using this
    rw [rskToBiword_none P Q hsh hf]; exact ⟨Prod.ext (SSYT.ext (funext fun i ↦ (hnilP i).symm))
      (funext fun i ↦ (hnilQ i).symm), List.Pairwise.nil⟩
  | some ri =>
    rcases ri with ⟨r, i⟩; have hspec := findMaxLast_spec Q hf
    have hneP := rows_ne_nil_of_shape hsh hspec.1
    have hcorP : ∀ j, i < j → P.shape j < P.shape i := fun j hj ↦ hsh ▸ hspec.2.2.2.2 j hj
    let Q' := Q.popLast i hspec.2.2.2.2; let resP := P.uninsert i hneP hcorP
    have hsh' : resP.1.shape = Q'.shape := funext fun j ↦ by
      rw [P.uninsert_shape i hneP hcorP j, Q.popLast_shape i hspec.2.2.2.2 j, hsh]
    obtain ⟨hfold', hpair'⟩ :=
      ih resP.1.weight (hwt ▸ P.weight_uninsert_lt i hneP hcorP) resP.1 Q' hsh' rfl
    have hins : resP.1.insert resP.2 = (P, i) := P.insert_uninsert i hneP hcorP
    have hQrows : update Q'.rows i (Q'.rows i ++ [r]) = Q.rows := funext fun j ↦
      if hj : j = i then (by subst hj; simp only [update_self, Q', SSYT.popLast, ← hspec.2.1]
                             exact dropLast_append_getLast hspec.1)
      else (by simp [update_of_ne hj, Q', SSYT.popLast])
    have htb : rskToBiword P Q hsh = rskToBiword resP.1 Q' hsh' ++ [(r, resP.2)] :=
      rskToBiword_some P Q hsh hf
    rw [htb, rskFold_concat, hfold']; refine ⟨by simp only [rskStep, hins, hQrows],
      pairwise_append.mpr ⟨hpair', pairwise_singleton _ _, ?_⟩⟩
    intro a ha _ hb; rw [List.mem_singleton.mp hb]; set w' := rskToBiword resP.1 Q' hsh'
    have hne_w' := List.ne_nil_of_mem ha; have hw'_eq := (dropLast_append_getLast hne_w').symm
    rcases hgl : w'.getLast hne_w' with ⟨r', c'⟩; rw [hgl] at hw'_eq
    have ha_le : lexKey a ≤ lexKey (r', c') := (mem_append.mp (hw'_eq ▸ ha)).elim
      (fun hm ↦ (pairwise_append.mp (hw'_eq ▸ hpair')).2.2 a hm (r', c') (by simp))
      (fun hm ↦ (List.mem_singleton.mp hm) ▸ le_rfl)
    refine le_trans ha_le ((lexKey_le_iff _ _).mpr ?_)
    have hstep' : rskFold w' = rskStep (rskFold w'.dropLast) (r', c') := by
      conv_lhs => rw [hw'_eq]
      exact rskFold_concat w'.dropLast (r', c')
    let P'' := (rskFold w'.dropLast).1; let i' := (P''.insert c').2
    have hP'_eq : resP.1 = (P''.insert c').1 := by
      have h := congrArg Prod.fst (hfold'.symm.trans hstep'); exact h
    have hr'_Q' : r' ∈ Q'.rows i' := by
      have hq : Q'.rows i' = (rskStep (rskFold w'.dropLast) (r', c')).2 i' :=
        congrFun (congrArg Prod.snd (hfold'.symm.trans hstep')) i'
      rw [hq]; simp [rskStep, i', P'']
    have hr'_Q : r' ∈ Q.rows i' := if hi' : i' = i then (by
        rw [hi'] at hr'_Q' ⊢
        exact (dropLast_sublist _).subset (by simpa [Q', SSYT.popLast] using hr'_Q'))
      else (by simpa [Q', SSYT.popLast, update_of_ne hi'] using hr'_Q')
    rcases lt_or_eq_of_le (hspec.2.2.1 i' r' hr'_Q) with hlt | rfl; · exact Or.inl hlt
    refine Or.inr ⟨rfl, ?_⟩; by_contra hnot
    have hrb := SSYT.insert_rowBumping_lt P'' (lt_of_not_ge hnot)
    have hi_eq : ((P''.insert c').1.insert resP.2).2 = i := by rw [← hP'_eq, hins]
    exact not_le_of_gt (by simpa [i', hi_eq] using hrb) (hspec.2.2.2.1 i' hr'_Q)
/-- The Robinson–Schensted–Knuth (RSK) bijection between `M × N` nonnegative integer matrices
and pairs `(P, Q)` of semistandard Young tableaux of identical shape. -/
def rskEquiv (M N : ℕ) :
    (Fin M → Fin N → ℕ) ≃ { PQ : SSYT N N × SSYT M N // PQ.1.shape = PQ.2.shape } where
  toFun A := let w := matrixToBiword A; let res := rskFold w
    let hval := rskFold_valid w (matrixToBiword_pairwise A)
    ⟨(res.1, ⟨res.2, hval.1, hval.2.1⟩), funext fun i ↦ ((rskFold_counts w).1 i).symm⟩
  invFun PQ := fun r c ↦ (rskToBiword PQ.1.1 PQ.1.2 PQ.2).count (r, c)
  left_inv A := funext fun r ↦ funext fun c ↦ by
    dsimp only
    rw [rskToBiword_rskFold (matrixToBiword A) (matrixToBiword_pairwise A), matrixToBiword_count]
  right_inv PQ := by
    apply Subtype.ext
    obtain ⟨hfold, hpair⟩ := rskFold_rskToBiword PQ.1.1.weight PQ.1.1 PQ.1.2 PQ.2 rfl
    have hw : matrixToBiword (fun r c ↦ (rskToBiword PQ.1.1 PQ.1.2 PQ.2).count (r, c)) =
        rskToBiword PQ.1.1 PQ.1.2 PQ.2 :=
      pairwise_lex_eq_of_count (matrixToBiword_pairwise _) hpair fun p ↦
        matrixToBiword_count _ p.1 p.2
    have h1 := congrArg Prod.fst hfold; have h2 := congrArg Prod.snd hfold
    dsimp only; simp only [hw]; exact Prod.ext h1 (SSYT.ext h2)
/-- The weight of the RSK tableaux equals the sum of all matrix entries. -/
theorem rskEquiv_weight {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    (rskEquiv M N A).1.1.weight = ∑ r : Fin M, ∑ c : Fin N, A r c := by
  change (rskFold (matrixToBiword A)).1.weight = _
  rw [(rskFold_counts (matrixToBiword A)).2.1, matrixToBiword_length]
/-- Entry count of column index `c` in `P` equals the `c`-th column sum of `A`. -/
theorem rskEquiv_P_entryCount {M N : ℕ} (A : Fin M → Fin N → ℕ) (c : Fin N) :
    (rskEquiv M N A).1.1.entryCount c = ∑ r : Fin M, A r c := by
  change (rskFold (matrixToBiword A)).1.entryCount c = _
  rw [(rskFold_counts (matrixToBiword A)).2.2.1 c]
  simp only [matrixToBiword, map_flatMap, count_flatMap, comp_apply, ← Fin.sum_univ_def]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_congr rfl fun c' _ ↦ show ((List.replicate (A r c') (r, c')).map Prod.snd).count c =
      if c' = c then A r c else 0 by rw [map_replicate, count_replicate]; exact if heq : c' = c
      then (by subst heq; simp) else (by simp [heq, beq_false_of_ne heq]), sum_ite_eq']; simp
/-- Entry count of row index `r` in `Q` equals the `r`-th row sum of `A`. -/
theorem rskEquiv_Q_entryCount {M N : ℕ} (A : Fin M → Fin N → ℕ) (r : Fin M) :
    (rskEquiv M N A).1.2.entryCount r = ∑ c : Fin N, A r c := by
  change (∑ i : Fin N, ((rskFold (matrixToBiword A)).2 i).count r) = _
  rw [(rskFold_counts (matrixToBiword A)).2.2.2 r]
  simp only [matrixToBiword, map_flatMap, count_flatMap, comp_apply, ← Fin.sum_univ_def]
  have h : ∀ r' : Fin M, (∑ c : Fin N, ((List.replicate (A r' c) (r', c)).map Prod.fst).count r) =
      if r' = r then ∑ c : Fin N, A r c else 0 := fun r' ↦ by
    by_cases heq : r' = r; · subst heq; simp [map_replicate]
    simp only [heq, ↓reduceIte]
    exact sum_eq_zero fun c _ ↦ by simp [map_replicate, count_replicate, beq_false_of_ne heq]
  simp_rw [h]; rw [sum_ite_eq']; simp
/-- RSK sends the zero matrix to the pair of empty tableaux. -/
theorem rskEquiv_zero (M N : ℕ) : (rskEquiv M N 0).1 = (SSYT.empty N N, SSYT.empty M N) := by
  have hw : matrixToBiword (0 : Fin M → Fin N → ℕ) = [] := by simp [matrixToBiword]
  exact Prod.ext (by change (rskFold (matrixToBiword 0)).1 = _; rw [hw]; rfl)
    (SSYT.ext (by change (rskFold (matrixToBiword 0)).2 = _; rw [hw]; rfl))
/-- Bijection between the RSK fiber over a fixed shape `sh` and pairs of SSYTs of shape `sh`. -/
def rskFiberEquiv (M N : ℕ) (sh : Fin N → ℕ) :
    { A : Fin M → Fin N → ℕ // (rskEquiv M N A).1.1.shape = sh } ≃
      { T : SSYT N N // T.shape = sh } × { T : SSYT M N // T.shape = sh } where
  toFun A := (⟨(rskEquiv M N A.1).1.1, A.2⟩,
    ⟨(rskEquiv M N A.1).1.2, (rskEquiv M N A.1).2.symm.trans A.2⟩)
  invFun PQ := ⟨(rskEquiv M N).symm ⟨(PQ.1.1, PQ.2.1), PQ.1.2.trans PQ.2.2.symm⟩, by simp [PQ.1.2]⟩
  left_inv A := Subtype.ext ((rskEquiv M N).left_inv A.1)
  right_inv PQ := by apply Prod.ext <;> (apply Subtype.ext; simp)
instance rskFiberFintype (M N : ℕ) (sh : Fin N → ℕ) :
    Fintype { A : Fin M → Fin N → ℕ // (rskEquiv M N A).1.1.shape = sh } :=
  Fintype.ofEquiv _ (rskFiberEquiv M N sh).symm
/-- Number of matrices with RSK shape `sh` equals the product of SSYT counts of shape `sh`. -/
theorem card_rskFiber (M N : ℕ) (sh : Fin N → ℕ) :
    Fintype.card { A : Fin M → Fin N → ℕ // (rskEquiv M N A).1.1.shape = sh } =
      Fintype.card { T : SSYT N N // T.shape = sh } *
        Fintype.card { T : SSYT M N // T.shape = sh } :=
  (Fintype.card_congr (rskFiberEquiv M N sh)).trans (Fintype.card_prod _ _)
end RSK
/-! ### 5. Schensted's First-Row Theorem and Directed Last-Passage Percolation -/
section SchenstedFirstRow
/-- Single-row Schensted bumping fold on a word `u : List (Fin N)` (the first row of `P`). -/
def row0Fold {N : ℕ} (u : List (Fin N)) : List (Fin N) := u.foldl (fun r x ↦ (rowBump x r).1) []
private lemma row0Fold_concat {N : ℕ} (u : List (Fin N)) (x : Fin N) :
    row0Fold (u ++ [x]) = (rowBump x (row0Fold u)).1 := List.foldl_concat _ _ _ _
private lemma rskFold_row_zero {M N : ℕ} (hN : 0 < N) (w : List (Fin M × Fin N)) :
    (rskFold w).1.rows ⟨0, hN⟩ = row0Fold (w.map Prod.snd) :=
  List.reverseRecOn w rfl fun w rc ih ↦ by
    rw [rskFold_concat, rskStep, SSYT.insert_row_zero, ih, map_append, List.map_singleton,
      row0Fold_concat]
private lemma row0Fold_pairwise {N : ℕ} (u : List (Fin N)) : (row0Fold u).Pairwise (· ≤ ·) :=
  List.reverseRecOn u List.Pairwise.nil fun _ _ h ↦ row0Fold_concat _ _ ▸ rowBump_pairwise h
private lemma row0Fold_patience {N : ℕ} (u : List (Fin N)) :
    ∀ (p : ℕ) (v : Fin N), (∃ hp : p < (row0Fold u).length, (row0Fold u)[p]'hp ≤ v) ↔
      ∃ s : List (Fin N), s.Sublist u ∧ s.Pairwise (· ≤ ·) ∧ s.length = p + 1 ∧ ∀ y ∈ s, y ≤ v := by
  refine List.reverseRecOn u (fun p v ↦ by
    simp only [row0Fold, List.foldl_nil, length_nil, Nat.not_lt_zero]; exact ⟨fun ⟨h, _⟩ ↦ h.elim,
      fun ⟨s, hs, _, hl, _⟩ ↦ by rw [sublist_nil.mp hs] at hl; simp at hl⟩) fun u x ih p v ↦ ?_
  rw [row0Fold_concat]; let r := row0Fold u; let r' := (rowBump x r).1; let bp := bumpPos x r
  have hr_s := row0Fold_pairwise u; have hr'_s : r'.Pairwise (· ≤ ·) := rowBump_pairwise hr_s
  have hspec : ∃ (hpos : bp < r'.length), r'[bp]'hpos = x ∧
      (∀ q < bp, ∃ hqr : q < r.length, r[q]'hqr ≤ x) ∧
      (∀ c (hc : c < r'.length), c ≠ bp → ∃ hcr : c < r.length, r'[c]'hc = r[c]'hcr) ∧
      (∀ q (hq : q < r.length), r[q]'hq ≤ x → q < bp) := by
    cases hb : (rowBump x r).2 with
    | none => obtain ⟨hr', hbp, hle⟩ := rowBump_none_spec hb
              refine ⟨by simp [r', hr', bp, hbp], by simp [r', hr', bp, hbp],
                fun q hq ↦ ⟨by omega, hle _ (getElem_mem _)⟩, fun c hc hne ↦ by
                  have hcr : c < r.length := by
                    simp only [r', hr', length_append, length_singleton] at hc; omega
                  exact ⟨hcr, by simp [r', hr', getElem_append_left hcr]⟩, fun _ _ _ ↦ by omega⟩
    | some b => obtain ⟨hbp, hle, hget, hxb, hset⟩ := rowBump_some_spec hb
                refine ⟨by simp [r', hset, bp, hbp], by simp [r', hset, bp],
                  fun q hq ↦ ⟨by omega, hle q hq⟩, fun c hc hne ↦ ⟨by simpa [r', hset] using hc,
                    by simp only [r', hset]; exact getElem_set_of_ne (Ne.symm hne) _ _⟩,
                  fun q hq hqx ↦ by
                    by_contra hnot; have := pairwise_le_getElem hr_s (Nat.le_of_not_lt hnot) hq
                    rw [hget] at this; exact not_lt_of_ge (le_trans this hqx) hxb⟩
  obtain ⟨hpos_lt, hpos_val, hlt_pos, hne_pos, hle_lt⟩ := hspec; constructor
  · rintro ⟨hp, hpv⟩; by_cases heq : p = bp
    · subst heq; have hxv : x ≤ v := hpos_val ▸ hpv; cases hbp : bp with
      | zero => exact ⟨[x], sublist_append_right u [x], pairwise_singleton _ _, rfl,
          fun y hy ↦ (List.mem_singleton.mp hy) ▸ hxv⟩
      | succ q => obtain ⟨hqr, hqx⟩ := hlt_pos q (by omega)
                  obtain ⟨s₀, h1, h2, h3, h4⟩ := (ih q x).mp ⟨hqr, hqx⟩
                  exact ⟨s₀ ++ [x], h1.append (List.Sublist.refl [x]), pairwise_append.mpr ⟨h2,
                    pairwise_singleton _ _, fun y hy _ hz ↦ (List.mem_singleton.mp hz) ▸ h4 y hy⟩,
                    by simp [h3], fun y hy ↦ (mem_append.mp hy).elim (fun m ↦ le_trans (h4 y m) hxv)
                      (fun m ↦ (List.mem_singleton.mp m) ▸ hxv)⟩
    · obtain ⟨hpr, hreq⟩ := hne_pos p hp heq
      obtain ⟨s, h1, h2, h3, h4⟩ := (ih p v).mp ⟨hpr, hreq ▸ hpv⟩
      exact ⟨s, h1.trans (sublist_append_left u [x]), h2, h3, h4⟩
  · rintro ⟨s, hs_sub, hs_sort, hs_len, hs_le⟩
    obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := sublist_append_iff.mp hs_sub
    have hs₂_c : s₂ = [] ∨ s₂ = [x] := by cases hs₂ with
      | cons _ h => exact Or.inl (sublist_nil.mp h)
      | cons_cons _ h => exact Or.inr (congrArg (x :: ·) (sublist_nil.mp h))
    rcases hs₂_c with rfl | rfl
    · rw [List.append_nil] at hs_sort hs_len hs_le
      obtain ⟨hpr, hrpv⟩ := (ih p v).mpr ⟨s₁, hs₁, hs_sort, hs_len, hs_le⟩
      exact ⟨Nat.lt_of_lt_of_le hpr (rowBump_length_ge x r),
        le_trans (rowBump_getElem_le x r p hpr) hrpv⟩
    · have hxv : x ≤ v := hs_le x (by simp); cases p with
      | zero => exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hpos_lt, le_trans
          (by simpa [hpos_val] using pairwise_le_getElem hr'_s (Nat.zero_le _) hpos_lt) hxv⟩
      | succ q =>
        have hpair := pairwise_append.mp hs_sort; obtain ⟨hqr, hqx⟩ := (ih q x).mpr
          ⟨s₁, hs₁, hpair.1, by simp at hs_len; omega, fun y hy ↦ hpair.2.2 y hy x (by simp)⟩
        have hqp := hle_lt q hqr hqx; exact ⟨Nat.lt_of_le_of_lt hqp hpos_lt,
          le_trans (by simpa [hpos_val] using pairwise_le_getElem hr'_s hqp hpos_lt) hxv⟩
private lemma row0Fold_subLen_iff {N : ℕ} (u : List (Fin N)) (n k : ℕ) (hn : n ≤ N) :
    k ≤ ((row0Fold u).filter (fun x : Fin N ↦ decide (x.1 < n))).length ↔
    ∃ s : List (Fin N), s.Sublist u ∧ s.Pairwise (· ≤ ·) ∧ s.length = k ∧ ∀ y ∈ s, y.1 < n := by
  cases k with
  | zero => exact ⟨fun _ ↦ ⟨[], List.nil_sublist u, List.Pairwise.nil, rfl,
      fun _ h ↦ by simp at h⟩, fun _ ↦ Nat.zero_le _⟩
  | succ p => cases n with
    | zero => exact ⟨by simp, fun ⟨s, _, _, hl, hlt⟩ ↦ by cases s with
        | nil => simp at hl | cons y _ => exact absurd (hlt y List.mem_cons_self) (by omega)⟩
    | succ n' =>
      have hlen := length_filter_le (fun x : Fin N ↦ decide (x.1 < n' + 1)) (row0Fold u)
      refine ⟨fun hle ↦ ?_, fun ⟨s, h1, h2, h3, h4⟩ ↦ ?_⟩
      · have hp : p < (row0Fold u).length := (by omega)
        have hlt := (filter_lt_iff_of_pairwise (row0Fold_pairwise u) (n' + 1) p hp).mpr (by omega)
        obtain ⟨s, h1, h2, h3, h4⟩ :=
          (row0Fold_patience u p ⟨n', by omega⟩).mp ⟨hp, Fin.le_def.mpr (by dsimp; omega)⟩
        exact ⟨s, h1, h2, h3, fun y hy ↦ by have : y.1 ≤ n' := h4 y hy; omega⟩
      · obtain ⟨hp, hle_f⟩ := (row0Fold_patience u p ⟨n', by omega⟩).mpr
          ⟨s, h1, h2, h3, fun y hy ↦ Fin.le_def.mpr (by have := h4 y hy; dsimp; omega)⟩
        have := (filter_lt_iff_of_pairwise (row0Fold_pairwise u) (n' + 1) p hp).mp
          (by have : ((row0Fold u)[p]'hp).1 ≤ n' := hle_f; omega); omega
private def rowWord {N : ℕ} (f : Fin N → ℕ) : List (Fin N) :=
  (finRange N).flatMap fun c ↦ List.replicate (f c) c
private def prefixWord {M N : ℕ} (A : Fin M → Fin N → ℕ) (m : ℕ) : List (Fin N) :=
  ((finRange M).take m).flatMap fun r ↦ rowWord (A r)
private lemma prefixWord_full {M N : ℕ} (A : Fin M → Fin N → ℕ) :
    prefixWord A M = (matrixToBiword A).map Prod.snd := by
  simp only [prefixWord, matrixToBiword, rowWord,
    List.take_of_length_le (by simp : (finRange M).length ≤ M), map_flatMap]
  congr 1; funext r; congr 1; funext c; simp [map_replicate]
private lemma rowWord_split {N : ℕ} (f : Fin N → ℕ) {n : ℕ} (hn : n < N) :
    ∃ (l₁ l₂ : List (Fin N)), rowWord f = l₁ ++ List.replicate (f ⟨n, hn⟩) ⟨n, hn⟩ ++ l₂ ∧
      (∀ y ∈ l₁, y.1 < n) ∧ (∀ y ∈ l₂, n < y.1) := by
  refine ⟨((finRange N).take n).flatMap fun c ↦ List.replicate (f c) c,
    ((finRange N).drop (n + 1)).flatMap fun c ↦ List.replicate (f c) c, ?_, ?_, ?_⟩
  · have htake : (finRange N).take (n + 1) = (finRange N).take n ++ [⟨n, hn⟩] := by
      have h1 := List.take_succ_eq_append_getElem (l := finRange N) (i := n) (by simpa using hn)
      simpa [getElem_finRange] using h1
    have hfr := htake ▸ (List.take_append_drop (n + 1) (finRange N)).symm
    conv_lhs => rw [rowWord, hfr]
    simp [flatMap_append]
  · intro y hy; simp only [mem_flatMap, mem_replicate] at hy; obtain ⟨c, hc, _, rfl⟩ := hy
    obtain ⟨k, hk, hget⟩ := getElem_of_mem hc; rw [List.length_take, List.length_finRange] at hk
    rw [getElem_take] at hget; simp only [getElem_finRange] at hget; rw [← hget]; dsimp; omega
  · intro y hy; simp only [mem_flatMap, mem_replicate] at hy; obtain ⟨c, hc, _, rfl⟩ := hy
    obtain ⟨k, _, hget⟩ := getElem_of_mem hc; rw [getElem_drop] at hget
    simp only [getElem_finRange] at hget; rw [← hget]; dsimp; omega
private lemma sublist_of_sublist_append_disj {α : Type*} {s l₁ l₂ : List α}
    (hsub : s.Sublist (l₁ ++ l₂)) (hdisj : ∀ x ∈ s, x ∉ l₂) : s.Sublist l₁ := by
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := sublist_append_iff.mp hsub
  cases s₂ with | nil => simpa using h₁ | cons y _ =>
    exact absurd (h₂.subset List.mem_cons_self) (hdisj y (by simp))
private lemma prefixWord_dp {M N : ℕ} (A : Fin M → Fin N → ℕ) {m n : ℕ} (hm : m < M) (hn : n < N) :
    let D := fun i j ↦ ((row0Fold (prefixWord A i)).filter (fun x ↦ decide (x.1 < j))).length
    D (m + 1) (n + 1) = max (D m (n + 1)) (D (m + 1) n) + A ⟨m, hm⟩ ⟨n, hn⟩ := by
  intro D; obtain ⟨l₁, l₂, hsplit, hl₁, hl₂⟩ := rowWord_split (A ⟨m, hm⟩) hn
  have hpw : prefixWord A (m + 1) =
      prefixWord A m ++ l₁ ++ List.replicate (A ⟨m, hm⟩ ⟨n, hn⟩) ⟨n, hn⟩ ++ l₂ := by
    have hsucc : prefixWord A (m + 1) = prefixWord A m ++ rowWord (A ⟨m, hm⟩) := by
      simp only [prefixWord]
      rw [List.take_succ_eq_append_getElem (by simpa using hm), flatMap_append, flatMap_singleton]
      simp
    rw [hsucc, hsplit]; simp [List.append_assoc]
  have happ : ∀ (s : List (Fin N)), s.Sublist (prefixWord A m ++ l₁) → s.Pairwise (· ≤ ·) →
      (∀ y ∈ s, y.1 < n + 1) → s.length + A ⟨m, hm⟩ ⟨n, hn⟩ ≤ D (m + 1) (n + 1) :=
    fun s hsub hsort hlt ↦ (row0Fold_subLen_iff (prefixWord A (m + 1)) (n + 1) _ (by omega)).mpr
      ⟨s ++ List.replicate (A ⟨m, hm⟩ ⟨n, hn⟩) ⟨n, hn⟩,
        by rw [hpw]; exact (hsub.append (List.Sublist.refl _)).trans (sublist_append_left _ l₂),
        pairwise_append.mpr ⟨hsort, pairwise_replicate.mpr (Or.inr le_rfl), fun y hy z hz ↦ by
          rw [(mem_replicate.mp hz).2]; exact Fin.le_def.mpr (by have := hlt y hy; dsimp; omega)⟩,
        by simp, fun y hy ↦ (mem_append.mp hy).elim (hlt y)
          (fun m ↦ by rw [(mem_replicate.mp m).2]; simp)⟩
  apply le_antisymm
  · obtain ⟨s, hsub, hsort, hlen, hlt⟩ :=
      (row0Fold_subLen_iff (prefixWord A (m + 1)) (n + 1) (D (m + 1) (n + 1)) (by omega)).mp le_rfl
    rw [hpw] at hsub; have hno := sublist_of_sublist_append_disj hsub fun y hy h ↦ by
      have := hlt y hy; have := hl₂ y h; omega
    obtain ⟨s₁₂, s_eq, rfl, hs₁₂, hs_eq⟩ := sublist_append_iff.mp hno
    have hleq : s_eq.length ≤ A ⟨m, hm⟩ ⟨n, hn⟩ := by simpa using hs_eq.length_le
    obtain ⟨sp, sl, rfl, hsp, hsl⟩ := sublist_append_iff.mp hs₁₂
    have hs12 := (pairwise_append.mp hsort).1
    have hbd : (sp ++ sl).length ≤ max (D m (n + 1)) (D (m + 1) n) := by cases hnil : sl with
      | nil => rw [List.append_nil]; exact le_trans ((row0Fold_subLen_iff (prefixWord A m) (n + 1)
          sp.length (by omega)).mpr ⟨sp, hsp, by simpa [hnil] using hs12, rfl,
          fun y hy ↦ hlt y (by simp [hy])⟩) (le_max_left _ _)
      | cons y ys => have hsub' : (sp ++ y :: ys).Sublist (prefixWord A (m + 1)) := by
                       rw [hpw]; exact (hsp.append (hnil ▸ hsl)).trans
                         ((sublist_append_left _ _).trans (sublist_append_left _ _))
                     refine le_trans ((row0Fold_subLen_iff (prefixWord A (m + 1)) n
                       (sp ++ y :: ys).length (by omega)).mpr ⟨sp ++ y :: ys, hsub',
                         by simpa [hnil] using hs12, rfl, fun z hz ↦ ?_⟩) (le_max_right _ _)
                     have hy_lt := hl₁ y (hsl.subset (by simp [hnil]))
                     exact (mem_append.mp hz).elim (fun hzp ↦ Nat.lt_of_le_of_lt
                       ((pairwise_append.mp (hnil ▸ hs12)).2.2 z hzp y List.mem_cons_self) hy_lt)
                       (fun hzl ↦ hl₁ z (hsl.subset (by simpa [hnil] using hzl)))
    rw [← hlen, length_append]; omega
  · have hleft : D m (n + 1) + A ⟨m, hm⟩ ⟨n, hn⟩ ≤ D (m + 1) (n + 1) := by
      obtain ⟨s, h1, h2, h3, h4⟩ := (row0Fold_subLen_iff (prefixWord A m) (n + 1) _ (by omega)).mp
        le_rfl
      dsimp only [D]; rw [← h3]; exact happ s (h1.trans (sublist_append_left _ l₁)) h2 h4
    have hright : D (m + 1) n + A ⟨m, hm⟩ ⟨n, hn⟩ ≤ D (m + 1) (n + 1) := by
      obtain ⟨s, h1, h2, h3, h4⟩ := (row0Fold_subLen_iff (prefixWord A (m + 1)) n _ (by omega)).mp
        le_rfl
      rw [hpw] at h1; have hpre := sublist_of_sublist_append_disj
        (sublist_of_sublist_append_disj h1 fun y hy h ↦ by have := h4 y hy; have := hl₂ y h; omega)
        fun y hy h ↦ by have := h4 y hy; rw [(mem_replicate.mp h).2] at this; dsimp at this; omega
      dsimp only [D]; rw [← h3]; exact happ s hpre h2 fun y hy ↦ Nat.lt_succ_of_lt (h4 y hy)
    exact (le_total (D m (n + 1)) (D (m + 1) n)).elim (fun h ↦ by rw [max_eq_right h]; exact hright)
      (fun h ↦ by rw [max_eq_left h]; exact hleft)
/-- Schensted's first-row theorem: the length of the first row of the RSK insertion tableau
equals the directed last-passage percolation time `directedLastPassageTime` of the matrix `A`. -/
theorem rskEquiv_firstRow_eq_directedLastPassageTime {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (A : Fin M → Fin N → ℕ) :
    (((rskEquiv M N A).1.1.shape ⟨0, hN⟩ : ℕ) : ℝ) =
      directedLastPassageTime (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ M then if hj : 1 ≤ j ∧ j ≤ N then
        (A ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ : ℝ) else 0 else 0) M N := by
  let W : ℕ → ℕ → ℝ := fun i j ↦ if hi : 1 ≤ i ∧ i ≤ M then if hj : 1 ≤ j ∧ j ≤ N then
      (A ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ : ℝ) else 0 else 0
  let D : ℕ → ℕ → ℕ :=
    fun i j ↦ ((row0Fold (prefixWord A i)).filter (fun x : Fin N ↦ decide (x.1 < j))).length
  have hW : ∀ (m n : ℕ) (hm : m < M) (hn : n < N), W (m + 1) (n + 1) = (A ⟨m, hm⟩ ⟨n, hn⟩ : ℝ) :=
    fun m n hm hn ↦ by simp [W, show 1 ≤ m + 1 ∧ m + 1 ≤ M by omega,
      show 1 ≤ n + 1 ∧ n + 1 ≤ N by omega]
  have hDP : ∀ m ≤ M, ∀ n ≤ N, (D m n : ℝ) = directedLastPassageTime W m n := by
    intro m; induction m with | zero => intro _ n _; simp [D, prefixWord, row0Fold] | succ m ihm =>
      intro hm n; induction n with | zero => intro _; simp [D] | succ n ihn =>
        intro hn; have hrec := prefixWord_dp A (by omega : m < M) (by omega : n < N)
        dsimp only at hrec; have hR : (D (m + 1) (n + 1) : ℝ) = max (D m (n + 1) : ℝ)
            (D (m + 1) n : ℝ) + (A ⟨m, by omega⟩ ⟨n, by omega⟩ : ℝ) := by exact_mod_cast hrec
        rw [hR, ihm (by omega) (n + 1) hn, ihn (by omega), ← hW m n (by omega) (by omega)]
        cases m with
        | zero => cases n with | zero => simp | succ n' => simp [← ihn (by omega)]
        | succ m' => cases n with | succ n' => simp | zero => simp [← ihm (by omega) 1 hn]
  have _ := hM; rw [← hDP M le_rfl N le_rfl]; congr 1
  change ((rskFold (matrixToBiword A)).1.rows ⟨0, hN⟩).length = D M N
  rw [rskFold_row_zero hN, ← prefixWord_full]; dsimp only [D]
  rw [List.filter_eq_self.mpr fun (x : Fin N) _ ↦ decide_eq_true x.2]
end SchenstedFirstRow
end ProbabilityTheory
