module

public import PaperLib.NumberTheory.Additive.GeneralizedZeckendorf.Defs

/-!
# Leading Blocks and Interval Partitions for Generalized Zeckendorf Expansions

Combinatorial and interval-partition infrastructure for leading blocks of generalized Zeckendorf
expansions associated with a principal maximal block $L = (a_1, \dots, a_N)$, formalized under
standard Lean axioms:

- `PaperLib.GeneralizedZeckendorf.leadingBlock` ($\mathrm{LB}_s^{\mathcal{H}}(n)$) of length
  $\max(s, N)$.
- `PaperLib.GeneralizedZeckendorf.blockSet` ($\mathcal{H}_s$), ordered lexicographically with
  cardinality $H_{s+1} - H_s$, consecutive convolution steps, and maximal prefix $\Theta|_s$.
- `PaperLib.GeneralizedZeckendorf.exclusiveBlock` ($\mathbf{b}_{\ell+1}$) and successor map
  `PaperLib.GeneralizedZeckendorf.succBlock` ($\widetilde{\mathbf{b}}$).
- Prefix and $\mathbb{N}$-interval characterizations
  `PaperLib.GeneralizedZeckendorf.leadingBlock_eq_some_iff_prefix` and
  `PaperLib.GeneralizedZeckendorf.leadingBlock_eq_some_iff_convList_Ico`.

## Main definitions

- `PaperLib.GeneralizedZeckendorf.leadingBlock`, `PaperLib.GeneralizedZeckendorf.blockSet`,
  `PaperLib.GeneralizedZeckendorf.exclusiveBlock`, `PaperLib.GeneralizedZeckendorf.succBlock`

## Main results

- `PaperLib.GeneralizedZeckendorf.mem_blockSet_iff`,
  `PaperLib.GeneralizedZeckendorf.pairwise_lt_blockSet`,
  `PaperLib.GeneralizedZeckendorf.lt_exclusiveBlock_of_mem_blockSet`,
  `PaperLib.GeneralizedZeckendorf.lt_succBlock`
- `PaperLib.GeneralizedZeckendorf.leadingBlock_eq_some_iff_prefix`,
  `PaperLib.GeneralizedZeckendorf.leadingBlock_eq_some_iff_convList_Ico`,
  `PaperLib.GeneralizedZeckendorf.leadingBlock_eq_some_iff_convList_Ico_of_le`

## References

* Verner E. Hoggatt, *Generalized Zeckendorf Theorem*, The Fibonacci Quarterly **10** (1972),
  no. 1, 89–93, `doi:10.1080/00150517.1972.12430972`.
* Peter J. Grabner, Robert F. Tichy, István Nemes, and Attila Pethő, *Generalized Zeckendorf
  expansions*, Applied Mathematics Letters **7** (1994), no. 2, 25–28,
  `doi:10.1016/0893-9659(94)90025-6`.
* Steven J. Miller and Yinghui Wang, *From Fibonacci numbers to central limit type theorems*,
  Journal of Combinatorial Theory, Series A **119** (2012), no. 7, 1398–1413,
  `doi:10.1016/j.jcta.2012.03.014`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and Its
  Applications **90**, Cambridge University Press, Cambridge, 2002,
  `doi:10.1017/cbo9781107326019`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, Oxford, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
-/

public section

namespace PaperLib.GeneralizedZeckendorf

/-! ### Private list and periodicity helpers -/

private lemma periodicSeq_add_mul_length {L : List ℕ} (hL : L ≠ []) (q : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : periodicSeq L (q * L.length + k) = periodicSeq L k := by
  induction q with | zero => simp | succ q ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, periodicSeq_add_length hL (by omega), ih]

private lemma truncList_periodic_add_mul {L : List ℕ} (hL : L ≠ []) (q m : ℕ) :
    truncList (periodicSeq L) (q * L.length + m) =
      truncList (periodicSeq L) (q * L.length) ++ truncList (periodicSeq L) m := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_truncList] at hi; rw [getElem_truncList]
  rcases lt_or_ge i (q * L.length) with h | h
  · rw [List.getElem_append_left (by simpa), getElem_truncList]
  · rw [List.getElem_append_right (by simpa), getElem_truncList, show i + 1 = q * L.length +
      (i - q * L.length + 1) by omega, periodicSeq_add_mul_length hL q (by omega)]; simp

private lemma truncList_periodic_mul_length {L : List ℕ} (hL : L ≠ []) {q : ℕ} (hq : 1 ≤ q) :
    truncList (periodicSeq L) (q * L.length) = truncList (periodicSeq L) (q * L.length - 1) ++
      [L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hL) zero_lt_one)] := by
  have hpos := List.length_pos_iff.mpr hL; obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show (q' + 1) * L.length = (q' * L.length + L.length - 1) + 1 by
      rw [Nat.add_mul, Nat.one_mul]; omega, truncList_succ,
    show q' * L.length + L.length - 1 + 1 = q' * L.length + L.length by omega,
    periodicSeq_add_mul_length hL q' hpos, periodicSeq_of_pos hL hpos]
  simp [Nat.mod_eq_of_lt (Nat.sub_lt hpos zero_lt_one)]

private lemma truncList_periodic_of_le {L : List ℕ} {s : ℕ} (hs : s ≤ L.length) :
    truncList (periodicSeq L) s = L.take s := by
  rcases eq_or_ne L [] with rfl | hL
  · simp [Nat.le_zero.mp (by simpa using hs)]
  · refine List.ext_getElem (by simp [hs]) fun i hi _ ↦ ?_
    simp only [length_truncList] at hi
    rw [getElem_truncList, List.getElem_take, periodicSeq_succ_mod hL i]
    simp [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hs)]

private lemma truncList_succ' (Q : ℕ → ℕ) (m : ℕ) :
    truncList Q (m + 1) = Q 1 :: truncList (fun k ↦ Q (k + 1)) m := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; rw [getElem_truncList]
  rcases i with _ | i <;> simp

private lemma list_lt_append_of_length_eq {u v w₁ w₂ : List ℕ}
    (hl : u.length = v.length) (h : u < v) : u ++ w₁ < v ++ w₂ := by
  induction h with | nil => simp at hl | rel h0 => exact .rel h0 | cons _ ih =>
    exact .cons (ih (by simpa using hl))

private lemma list_lt_append_left : ∀ {u v w : List ℕ}, v < w → u ++ v < u ++ w
  | [], _, _, h => h | _ :: _, _, _, h => .cons (list_lt_append_left h)

private lemma list_le_append_left {u w₁ w₂ : List ℕ} (h : w₁ ≤ w₂) : u ++ w₁ ≤ u ++ w₂ := by
  rw [← not_lt] at h ⊢; intro hlt; apply h
  induction u with
  | nil => simpa using hlt
  | cons _ _ ih =>
    cases hlt with | rel h0 => exact False.elim (lt_irrefl _ h0) | cons t => exact ih t

private lemma replicate_zero_le : ∀ w : List ℕ, List.replicate w.length 0 ≤ w
  | [] => by simp | _ :: t => by
    rw [← not_lt, List.length_cons, List.replicate_succ]; intro hlt
    cases hlt with | rel => omega | cons ht => exact not_lt.mpr (replicate_zero_le t) ht

private lemma replicate_zero_lt_of_last_pos {w : List ℕ} (hw : w ≠ [])
    (hlast : 0 < w.getLast hw) : List.replicate w.length 0 < w := by
  refine lt_of_le_of_ne (replicate_zero_le w) fun heq ↦ ?_
  have hl : w.length - 1 < w.length := Nat.sub_lt (List.length_pos_iff.mpr hw) zero_lt_one
  have hg := congrArg (fun l ↦ l[w.length - 1]?) heq
  rw [List.getElem?_eq_getElem (by simp [hl]), List.getElem?_eq_getElem hl,
    List.getElem_replicate, ← List.getLast_eq_getElem hw] at hg; simp at hg; omega

private lemma take_le_of_le {u v : List ℕ} (hl : u.length = v.length) (h : u ≤ v) (s : ℕ) :
    u.take s ≤ v.take s := by
  rw [← not_lt] at h ⊢; intro hlt; apply h
  conv_lhs => rw [← List.take_append_drop s v]
  conv_rhs => rw [← List.take_append_drop s u]
  exact list_lt_append_of_length_eq (by simp [hl]) hlt

private lemma isGenZeckendorfCirc_of {L ε : List ℕ} (h : IsGenZeckendorf L ε) :
    IsGenZeckendorfCirc L ε :=
  ((isGenZeckendorf_iff L ε).mp h).1

private lemma isGenZeckendorf_truncList_periodic {L : List ℕ} (hL : IsPrincipalBlock L)
    {s : ℕ} (hs : 1 ≤ s) : IsGenZeckendorf L (truncList (periodicSeq L) s) := by
  refine (isGenZeckendorf_iff _ _).mpr ⟨isGenZeckendorfCirc_periodic hL s, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [truncList_succ', isCoeffFn_cons,
    periodicSeq_succ_mod (List.length_pos_iff.mp hL.pos_length) 0]
  simpa using hL.head_pos

private lemma take_le_truncList_periodic_of_gz {L ε : List ℕ} (hL : IsPrincipalBlock L)
    (hε : IsGenZeckendorfCirc L ε) {s : ℕ} (hle : s ≤ ε.length) :
    ε.take s ≤ truncList (periodicSeq L) s := by
  have ht : (ε.take s).length = s := by simp [hle]
  have hle_c : convList (ε.take s) (fundamentalSeq L) ≤
      convList (truncList (periodicSeq L) s) (fundamentalSeq L) := by
    have := convList_lt_fundamentalSeq_succ (hε.take s)
    have := convList_periodicPrefix_add_one hL s
    rw [ht] at *; omega
  exact not_lt.mp fun hgt ↦ not_le_of_gt ((convList_lt_iff (isGenZeckendorfCirc_periodic hL s)
    (hε.take s) (by simp [ht])).mpr hgt) hle_c

/-! ### 1. Leading blocks `leadingBlock` -/

/-- Leading block $\mathrm{LB}_s^{\mathcal{H}}(n)$ of length `max s L.length`, or `none`. -/
noncomputable def leadingBlock (L : List ℕ) (s n : ℕ) : Option (List ℕ) :=
  if IsPrincipalBlock L ∧ 1 ≤ s ∧ 1 ≤ n ∧ s ≤ (genZeckRep L n).length then
    if L.length ≤ s then some ((genZeckRep L n).take s)
    else some ((genZeckRep L n).take s ++ List.replicate (L.length - s) 0)
  else none

/-- Definitional unfolding of `leadingBlock`. -/
theorem leadingBlock_def (L : List ℕ) (s n : ℕ) : leadingBlock L s n =
    if IsPrincipalBlock L ∧ 1 ≤ s ∧ 1 ≤ n ∧ s ≤ (genZeckRep L n).length then
      if L.length ≤ s then some ((genZeckRep L n).take s)
      else some ((genZeckRep L n).take s ++ List.replicate (L.length - s) 0)
    else none := by rfl

/-- `leadingBlock L 0 n` is `none`. -/
@[simp] theorem leadingBlock_zero_left (L : List ℕ) (n : ℕ) : leadingBlock L 0 n = none := by
  simp [leadingBlock_def]

/-- `leadingBlock L s 0` is `none`. -/
@[simp] theorem leadingBlock_zero_right (L : List ℕ) (s : ℕ) : leadingBlock L s 0 = none := by
  simp [leadingBlock_def]

/-- Characterization of `leadingBlock L s n = none`. -/
theorem leadingBlock_eq_none_iff (L : List ℕ) (s n : ℕ) : leadingBlock L s n = none ↔
    ¬ (IsPrincipalBlock L ∧ 1 ≤ s ∧ 1 ≤ n ∧ s ≤ (genZeckRep L n).length) := by
  rw [leadingBlock_def]; split_ifs <;> simp [*]

/-- When `s` exceeds `(genZeckRep L n).length`, `leadingBlock L s n` is `none`. -/
theorem leadingBlock_eq_none_of_lt {L : List ℕ} {s n : ℕ} (hs : (genZeckRep L n).length < s) :
    leadingBlock L s n = none := (leadingBlock_eq_none_iff L s n).mpr fun h ↦ by omega

/-- Formula for `leadingBlock L s n` when `L.length ≤ s ≤ (genZeckRep L n).length`. -/
theorem leadingBlock_eq_some_of_le {L : List ℕ} (hL : IsPrincipalBlock L) {s n : ℕ}
    (hn : 1 ≤ n) (hsN : L.length ≤ s) (hle : s ≤ (genZeckRep L n).length) :
    leadingBlock L s n = some ((genZeckRep L n).take s) := by
  have hs1 : 1 ≤ s := by have := hL.pos_length; omega
  simp only [leadingBlock_def, hL, hs1, hn, hle, hsN, and_self, ↓reduceIte]

/-- Formula for `leadingBlock L s n` when `1 ≤ s < L.length` and `s ≤ (genZeckRep L n).length`. -/
theorem leadingBlock_eq_some_of_lt {L : List ℕ} (hL : IsPrincipalBlock L) {s n : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ n) (hsN : s < L.length) (hle : s ≤ (genZeckRep L n).length) :
    leadingBlock L s n = some ((genZeckRep L n).take s ++ List.replicate (L.length - s) 0) := by
  simp only [leadingBlock_def, hL, hs, hn, hle, not_le_of_gt hsN, and_self, ↓reduceIte]

private lemma leadingBlock_spec {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : leadingBlock L s n = some b) :
    IsPrincipalBlock L ∧ 1 ≤ s ∧ 1 ≤ n ∧ s ≤ (genZeckRep L n).length := by
  by_contra h; simp [leadingBlock_def, h] at hb

/-- Every block returned by `leadingBlock L s n` belongs to `ℋ`. -/
theorem isGenZeckendorf_of_leadingBlock_eq_some {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : leadingBlock L s n = some b) : IsGenZeckendorf L b := by
  obtain ⟨hL, hs, hn, _⟩ := leadingBlock_spec hb
  have ht := (isGenZeckendorf_genZeckRep hL hn).take hs
  rw [leadingBlock_def] at hb; split_ifs at hb <;> cases hb; exacts [ht, ht.append_replicate_zero _]

/-- Every block returned by `leadingBlock L s n` has length `max s L.length`. -/
theorem length_of_leadingBlock_eq_some {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : leadingBlock L s n = some b) : b.length = max s L.length := by
  obtain ⟨_, _, _, hle⟩ := leadingBlock_spec hb
  rw [leadingBlock_def] at hb; split_ifs at hb with _ h2 <;> cases hb
  · simp [hle, Nat.max_eq_left h2]
  · simp only [List.length_append, List.length_take, List.length_replicate, min_eq_left hle]; omega

/-- Taking the first `s` entries of `leadingBlock L s n` recovers `(genZeckRep L n).take s`. -/
theorem take_of_leadingBlock_eq_some {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : leadingBlock L s n = some b) : b.take s = (genZeckRep L n).take s := by
  obtain ⟨_, _, _, hle⟩ := leadingBlock_spec hb
  rw [leadingBlock_def] at hb; split_ifs at hb <;> cases hb; · simp
  · rw [List.take_append_of_le_length (by simp [hle]), List.take_take, min_self]

/-! ### 2. Ordered leading block list `blockSet` -/

/-- Lexicographically ordered list $\mathcal{H}_s$ of leading blocks of length `max s L.length`. -/
noncomputable def blockSet (L : List ℕ) (s : ℕ) : List (List ℕ) :=
  if IsPrincipalBlock L ∧ 1 ≤ s then
    (List.range (fundamentalSeq L (s + 1) - fundamentalSeq L s)).map fun k ↦
      let b := genZeckRep L (fundamentalSeq L s + k)
      if L.length ≤ s then b else b ++ List.replicate (L.length - s) 0
  else []

/-- Definitional unfolding of `blockSet`. -/
theorem blockSet_def (L : List ℕ) (s : ℕ) : blockSet L s = if IsPrincipalBlock L ∧ 1 ≤ s then
    (List.range (fundamentalSeq L (s + 1) - fundamentalSeq L s)).map fun k ↦
      let b := genZeckRep L (fundamentalSeq L s + k)
      if L.length ≤ s then b else b ++ List.replicate (L.length - s) 0
  else [] := by rfl

/-- `blockSet L 0` is `[]`. -/
@[simp] theorem blockSet_zero (L : List ℕ) : blockSet L 0 = [] := by simp [blockSet_def]

/-- Length of `blockSet L s` is `H_{s+1} - H_s`. -/
@[simp] theorem length_blockSet {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ} (hs : 1 ≤ s) :
    (blockSet L s).length = fundamentalSeq L (s + 1) - fundamentalSeq L s := by
  simp [blockSet_def, hL, hs]

/-- When `IsPrincipalBlock L` and `1 ≤ s`, `blockSet L s` is nonempty. -/
theorem blockSet_ne_nil {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ} (hs : 1 ≤ s) :
    blockSet L s ≠ [] := by
  have := fundamentalSeq_lt_succ hL hs; rw [← List.length_pos_iff, length_blockSet hL hs]; omega

private lemma blockSet_spec_of_mem {L : List ℕ} {s : ℕ} {b : List ℕ} (hb : b ∈ blockSet L s) :
    IsPrincipalBlock L ∧ 1 ≤ s := by by_contra h; simp [blockSet_def, h] at hb

private lemma genZeckRep_blockSet_spec {L : List ℕ} (hL : IsPrincipalBlock L) {s k : ℕ}
    (hs : 1 ≤ s) (hk : k < fundamentalSeq L (s + 1) - fundamentalSeq L s) :
    IsGenZeckendorf L (genZeckRep L (fundamentalSeq L s + k)) ∧
      (genZeckRep L (fundamentalSeq L s + k)).length = s ∧
      convList (genZeckRep L (fundamentalSeq L s + k)) (fundamentalSeq L) =
        fundamentalSeq L s + k := by
  have h1 : 1 ≤ fundamentalSeq L s + k := (one_le_fundamentalSeq hL hs).trans (Nat.le_add_right _ _)
  exact ⟨isGenZeckendorf_genZeckRep hL h1,
    length_genZeckRep_of_mem_Ico hL hs ⟨Nat.le_add_right _ _, by omega⟩, convList_genZeckRep hL h1⟩

private lemma getElem_blockSet_take {L : List ℕ} (hL : IsPrincipalBlock L) {s i : ℕ}
    (hs : 1 ≤ s) (hi : i < (blockSet L s).length) :
    (blockSet L s)[i].take s = genZeckRep L (fundamentalSeq L s + i) := by
  have hlen := length_blockSet hL hs
  obtain ⟨_, hl, _⟩ := genZeckRep_blockSet_spec hL hs (k := i) (by omega)
  simp only [blockSet_def, hL, hs, and_self, ↓reduceIte, List.getElem_map, List.getElem_range]
  split_ifs; · simp [hl]
  · rw [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le]

private lemma mem_blockSet_elim {L : List ℕ} {s : ℕ} {b : List ℕ} (hb : b ∈ blockSet L s) :
    IsPrincipalBlock L ∧ 1 ≤ s ∧ ∃ k < fundamentalSeq L (s + 1) - fundamentalSeq L s,
      let r := genZeckRep L (fundamentalSeq L s + k)
      IsGenZeckendorf L r ∧ r.length = s ∧ convList r (fundamentalSeq L) = fundamentalSeq L s + k ∧
        (if L.length ≤ s then r else r ++ List.replicate (L.length - s) 0) = b := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb
  simp only [blockSet_def, hL, hs, and_self, ↓reduceIte, List.mem_map, List.mem_range] at hb
  obtain ⟨k, hk, rfl⟩ := hb; let sp := genZeckRep_blockSet_spec hL hs hk
  exact ⟨hL, hs, k, hk, sp.1, sp.2.1, sp.2.2, rfl⟩

/-- Every block in `blockSet L s` belongs to `ℋ`. -/
theorem isGenZeckendorf_of_mem_blockSet {L : List ℕ} {s : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) : IsGenZeckendorf L b := by
  obtain ⟨_, _, _, _, hgz, _, _, rfl⟩ := mem_blockSet_elim hb
  split_ifs; exacts [hgz, hgz.append_replicate_zero _]

/-- Every block in `blockSet L s` has length `max s L.length`. -/
theorem length_of_mem_blockSet {L : List ℕ} {s : ℕ} {b : List ℕ} (hb : b ∈ blockSet L s) :
    b.length = max s L.length := by
  obtain ⟨_, _, _, _, _, hlen, _, rfl⟩ := mem_blockSet_elim hb
  split_ifs with hsN; · simp [hlen, Nat.max_eq_left hsN]
  · simp only [List.length_append, List.length_replicate, hlen]; omega

/-- Characterization of membership in `blockSet L s`. -/
theorem mem_blockSet_iff {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ} (hs : 1 ≤ s)
    {b : List ℕ} : b ∈ blockSet L s ↔ IsGenZeckendorf L b ∧ b.length = max s L.length ∧
      b = b.take s ++ List.replicate (L.length - s) 0 := by
  constructor
  · intro hb; refine ⟨isGenZeckendorf_of_mem_blockSet hb, length_of_mem_blockSet hb, ?_⟩
    obtain ⟨_, _, _, _, _, hlen, _, rfl⟩ := mem_blockSet_elim hb
    split_ifs with hsN; · simp [Nat.sub_eq_zero_of_le hsN, hlen]
    · simp [List.take_append_of_le_length hlen.ge, hlen]
  · rintro ⟨hgz, hlen, hpad⟩
    have ht : (b.take s).length = s := by simp [hlen ▸ le_max_left s L.length]
    have hgz_take := hgz.take hs
    have hgz_circ := isGenZeckendorfCirc_of hgz_take
    have hge := (isGenZeckendorf_iff_fundamentalSeq_le hL hs hgz_circ ht).mp hgz_take
    have hlt := convList_lt_fundamentalSeq_succ hgz_circ; rw [ht] at hlt
    let k := convList (b.take s) (fundamentalSeq L) - fundamentalSeq L s
    have hrep : genZeckRep L (fundamentalSeq L s + k) = b.take s := (genZeckRep_eq_iff hL
      ((one_le_fundamentalSeq hL hs).trans (Nat.le_add_right _ _))).mpr ⟨hgz_take, by omega⟩
    simp only [blockSet_def, hL, hs, and_self, ↓reduceIte, List.mem_map, List.mem_range]
    refine ⟨k, by omega, ?_⟩; rw [hrep]; split_ifs with hsN
    · simpa [show L.length - s = 0 by omega] using hpad.symm
    · exact hpad.symm

/-- `blockSet L s` consists precisely of all values attained by `leadingBlock L s n`. -/
theorem mem_blockSet_iff_exists_leadingBlock {L : List ℕ} {s : ℕ} {b : List ℕ} :
    b ∈ blockSet L s ↔ ∃ n : ℕ, leadingBlock L s n = some b := by
  constructor
  · intro hb; obtain ⟨hL, hs, k, _, _, hl, _, rfl⟩ := mem_blockSet_elim hb
    have h1 : 1 ≤ fundamentalSeq L s + k :=
      (one_le_fundamentalSeq hL hs).trans (Nat.le_add_right _ _)
    refine ⟨fundamentalSeq L s + k, ?_⟩; split_ifs with hsN
    · rw [leadingBlock_eq_some_of_le hL h1 hsN hl.ge, List.take_of_length_le hl.le]
    · rw [leadingBlock_eq_some_of_lt hL hs h1 (not_le.mp hsN) hl.ge, List.take_of_length_le hl.le]
  · rintro ⟨n, hn⟩; obtain ⟨hL, hs, _, _⟩ := leadingBlock_spec hn
    refine (mem_blockSet_iff hL hs).mpr ⟨isGenZeckendorf_of_leadingBlock_eq_some hn,
      length_of_leadingBlock_eq_some hn, ?_⟩
    have htake := take_of_leadingBlock_eq_some hn
    rw [leadingBlock_def] at hn; split_ifs at hn with _ hsN <;> cases hn
    · simp [Nat.sub_eq_zero_of_le hsN, htake]
    · simp [htake]

private lemma mem_blockSet_take_spec {L : List ℕ} {s : ℕ} {b : List ℕ} (hb : b ∈ blockSet L s) :
    IsPrincipalBlock L ∧ 1 ≤ s ∧ IsGenZeckendorf L (b.take s) ∧ (b.take s).length = s := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb; obtain ⟨hgz, hl, _⟩ := (mem_blockSet_iff hL hs).mp hb
  exact ⟨hL, hs, hgz.take hs, by simp [hl ▸ le_max_left s L.length]⟩

/-- The list `blockSet L s` is strictly increasing in the lexicographical order `<`. -/
theorem pairwise_lt_blockSet (L : List ℕ) (s : ℕ) : (blockSet L s).Pairwise (· < ·) := by
  by_cases h : IsPrincipalBlock L ∧ 1 ≤ s
  · obtain ⟨hL, hs⟩ := h; rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hlen := length_blockSet hL hs
    obtain ⟨hi_gz, hi_len, hi_c⟩ := genZeckRep_blockSet_spec hL hs (k := i) (by omega)
    obtain ⟨hj_gz, hj_len, hj_c⟩ := genZeckRep_blockSet_spec hL hs (k := j) (by omega)
    have hlt := (convList_lt_iff (isGenZeckendorfCirc_of hi_gz) (isGenZeckendorfCirc_of hj_gz)
      (hi_len.trans hj_len.symm)).mp (by rw [hi_c, hj_c]; omega)
    simp only [blockSet_def, hL, hs, and_self, ↓reduceIte, List.getElem_map, List.getElem_range]
    split_ifs; exacts [hlt, list_lt_append_of_length_eq (hi_len.trans hj_len.symm) hlt]
  · simp [blockSet_def, h]

/-- Consecutive elements of `blockSet L s` increase the `s`-prefix convolution by `1`. -/
theorem convList_take_succ_of_blockSet {L : List ℕ} {s i : ℕ}
    (hi : i + 1 < (blockSet L s).length) :
    convList ((blockSet L s)[i].take s) (fundamentalSeq L) + 1 =
      convList ((blockSet L s)[i + 1].take s) (fundamentalSeq L) := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem (List.getElem_mem hi)
  have hlen := length_blockSet hL hs
  rw [getElem_blockSet_take hL hs (Nat.lt_of_succ_lt hi), getElem_blockSet_take hL hs hi,
    (genZeckRep_blockSet_spec hL hs (by omega)).2.2,
    (genZeckRep_blockSet_spec hL hs (by omega)).2.2]; omega

/-- The `s`-prefix of the last element of `blockSet L s` is `truncList (periodicSeq L) s`. -/
theorem blockSet_last_take {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ} (hs : 1 ≤ s) :
    ((blockSet L s).getLast (blockSet_ne_nil hL hs)).take s = truncList (periodicSeq L) s := by
  have := fundamentalSeq_lt_succ hL hs
  have hl : 0 < (blockSet L s).length := by rw [length_blockSet hL hs]; omega
  rw [List.getLast_eq_getElem, getElem_blockSet_take hL hs (Nat.sub_lt hl zero_lt_one),
    length_blockSet hL hs, show fundamentalSeq L s + (fundamentalSeq L (s + 1) -
      fundamentalSeq L s - 1) = fundamentalSeq L (s + 1) - 1 by omega]
  have h1 : 1 ≤ fundamentalSeq L (s + 1) - 1 := by have := one_le_fundamentalSeq hL hs; omega
  refine (genZeckRep_eq_iff hL h1).mpr ⟨isGenZeckendorf_truncList_periodic hL hs, ?_⟩
  have := convList_periodicPrefix_add_one hL s; omega

/-! ### 3. Exclusive terminal block `exclusiveBlock` -/

/-- Exclusive terminal block $\mathbf{b}_{\ell+1}$ of length `max s L.length`. -/
def exclusiveBlock (L : List ℕ) (s : ℕ) : List ℕ :=
  if h : IsPrincipalBlock L ∧ 1 ≤ s then
    if s < L.length then
      L.take (L.length - 1) ++ [1 + L[L.length - 1]'(Nat.sub_lt h.1.pos_length zero_lt_one)]
    else truncList (periodicSeq L) ((s / L.length) * L.length - 1) ++
      [1 + L[L.length - 1]'(Nat.sub_lt h.1.pos_length zero_lt_one)] ++
      List.replicate (s % L.length) 0
  else []

/-- Definitional unfolding of `exclusiveBlock`. -/
theorem exclusiveBlock_def (L : List ℕ) (s : ℕ) : exclusiveBlock L s =
    if h : IsPrincipalBlock L ∧ 1 ≤ s then
      if s < L.length then
        L.take (L.length - 1) ++ [1 + L[L.length - 1]'(Nat.sub_lt h.1.pos_length zero_lt_one)]
      else truncList (periodicSeq L) ((s / L.length) * L.length - 1) ++
        [1 + L[L.length - 1]'(Nat.sub_lt h.1.pos_length zero_lt_one)] ++
        List.replicate (s % L.length) 0
    else [] := by rfl

private lemma exclusiveBlock_of_lt {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ}
    (hs : 1 ≤ s) (hsN : s < L.length) : exclusiveBlock L s = L.take (L.length - 1) ++
      [1 + L[L.length - 1]'(Nat.sub_lt hL.pos_length zero_lt_one)] := by
  simp only [exclusiveBlock_def, hL, hs, hsN, and_self, ↓reduceDIte, ↓reduceIte]

private lemma exclusiveBlock_of_le {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ}
    (hsN : L.length ≤ s) :
    exclusiveBlock L s = truncList (periodicSeq L) ((s / L.length) * L.length - 1) ++
      [1 + L[L.length - 1]'(Nat.sub_lt hL.pos_length zero_lt_one)] ++
      List.replicate (s % L.length) 0 := by
  have hs : 1 ≤ s := by have := hL.pos_length; omega
  simp only [exclusiveBlock_def, hL, hs, not_lt_of_ge hsN, and_self, ↓reduceDIte, ↓reduceIte]

/-- `exclusiveBlock L 0` is `[]`. -/
@[simp] theorem exclusiveBlock_zero (L : List ℕ) : exclusiveBlock L 0 = [] := by
  simp [exclusiveBlock_def]

/-- Length of `exclusiveBlock L s` is `max s L.length`. -/
@[simp] theorem length_exclusiveBlock {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ}
    (hs : 1 ≤ s) : (exclusiveBlock L s).length = max s L.length := by
  have hpos := hL.pos_length; rcases lt_or_ge s L.length with hsN | hsN
  · rw [exclusiveBlock_of_lt hL hs hsN]; simp; omega
  · have hmul : 1 ≤ (s / L.length) * L.length := Nat.mul_pos (Nat.div_pos hsN hpos) hpos
    rw [exclusiveBlock_of_le hL hsN]; simp only [List.length_append, length_truncList,
      List.length_singleton, List.length_replicate]; have := Nat.div_add_mod' s L.length; omega

/-- `exclusiveBlock L s` is a coefficient function (`head > 0`). -/
theorem isCoeffFn_exclusiveBlock {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ} (hs : 1 ≤ s) :
    IsCoeffFn (exclusiveBlock L s) := by
  have hpos := hL.pos_length; have htwo := hL.two_le_length
  have hLne : L ≠ [] := List.length_pos_iff.mp hpos
  rcases lt_or_ge s L.length with hsN | hsN
  · have hlen : 0 < (L.take (L.length - 1)).length := by simp; omega
    rw [exclusiveBlock_of_lt hL hs hsN]; cases htake : L.take (L.length - 1) with
    | nil => simp [htake] at hlen
    | cons a t =>
      have hg := congrArg (fun l ↦ l[0]?) htake
      have h0 : 0 < L.length - 1 := by omega
      have ha : a = L[0]'hpos := by
        simpa [List.getElem?_eq_getElem hpos, List.getElem?_take, h0] using hg.symm
      rw [List.cons_append, isCoeffFn_cons, ha]; exact hL.head_pos
  · have hmul : 1 ≤ (s / L.length) * L.length - 1 := Nat.le_sub_of_add_le
      (le_trans htwo (Nat.le_mul_of_pos_left _ (Nat.div_pos hsN hpos)))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hmul
    rw [exclusiveBlock_of_le hL hsN, hk, truncList_succ', List.cons_append, List.cons_append,
      isCoeffFn_cons, periodicSeq_succ_mod hLne 0]
    simpa [Nat.mod_eq_of_lt hpos] using hL.head_pos

private lemma convList_periodicBlock_step_append_zero {L : List ℕ} (hL : IsPrincipalBlock L)
    {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    convList (truncList (periodicSeq L) (q * L.length - 1) ++
        [1 + L[L.length - 1]'(Nat.sub_lt hL.pos_length zero_lt_one)] ++ List.replicate m 0)
        (fundamentalSeq L) = fundamentalSeq L (q * L.length + m + 1) := by
  have hLne : L ≠ [] := List.length_pos_iff.mp hL.pos_length
  rw [convList_append_replicate_zero, convList_concat]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc, Nat.cast_id]
  have hnorm : convList (truncList (periodicSeq L) (q * L.length - 1))
          (fun k ↦ fundamentalSeq L (k + (1 + m))) + (fundamentalSeq L (1 + m) +
            L[L.length - 1]'(Nat.sub_lt hL.pos_length zero_lt_one) * fundamentalSeq L (1 + m)) =
        convList (truncList (periodicSeq L) (q * L.length)) (fun k ↦ fundamentalSeq L (k + m)) +
          fundamentalSeq L (m + 1) := by
    rw [truncList_periodic_mul_length hLne hq, convList_concat]; simp only [Nat.cast_id, add_assoc]
    rw [show (fun k ↦ fundamentalSeq L (k + (1 + m))) =
        (fun k ↦ fundamentalSeq L (k + 1 + m)) by ext k; ring_nf, add_comm 1 m]; omega
  have hca := convList_append (truncList (periodicSeq L) (q * L.length))
    (truncList (periodicSeq L) m) (fundamentalSeq L); rw [length_truncList] at hca
  rw [hnorm, ← convList_periodicPrefix_add_one hL m, ← add_assoc, ← hca,
    ← truncList_periodic_add_mul hLne q m, convList_periodicPrefix_add_one hL, ← add_assoc]

/-- Padding `exclusiveBlock L s` with `r` trailing zeros gives `H_{max s L.length + r + 1}`. -/
theorem convList_exclusiveBlock_append_replicate_zero {L : List ℕ} (hL : IsPrincipalBlock L)
    {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    convList (exclusiveBlock L s ++ List.replicate r 0) (fundamentalSeq L) =
      fundamentalSeq L (max s L.length + r + 1) := by
  rcases lt_or_ge s L.length with hsN | hsN
  · have htake : L.take (L.length - 1) = truncList (periodicSeq L) (1 * L.length - 1) := by
      simpa using (truncList_periodic_of_le (Nat.sub_le L.length 1)).symm
    rw [exclusiveBlock_of_lt hL hs hsN, htake, convList_periodicBlock_step_append_zero hL le_rfl r,
      Nat.one_mul, Nat.max_eq_right hsN.le]
  · rw [exclusiveBlock_of_le hL hsN, List.append_assoc, List.append_assoc, ← List.replicate_add,
      ← List.append_assoc, convList_periodicBlock_step_append_zero hL
        (Nat.div_pos hsN hL.pos_length) (s % L.length + r), ← add_assoc,
      Nat.div_add_mod' s L.length, Nat.max_eq_left hsN]

/-- When `L.length ≤ s`, `convList (exclusiveBlock L s) (fundamentalSeq L) = H_{s+1}`. -/
theorem convList_exclusiveBlock_of_le {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ}
    (hsN : L.length ≤ s) :
    convList (exclusiveBlock L s) (fundamentalSeq L) = fundamentalSeq L (s + 1) := by
  have hs : 1 ≤ s := by have := hL.pos_length; omega
  simpa [Nat.max_eq_left hsN] using convList_exclusiveBlock_append_replicate_zero hL hs 0

/-- When `1 ≤ s < L.length`, `convList (exclusiveBlock L s) (fundamentalSeq L) = H_{L.length+1}`.
-/
theorem convList_exclusiveBlock_of_lt {L : List ℕ} (hL : IsPrincipalBlock L) {s : ℕ}
    (hs : 1 ≤ s) (hsN : s < L.length) :
    convList (exclusiveBlock L s) (fundamentalSeq L) = fundamentalSeq L (L.length + 1) := by
  simpa [Nat.max_eq_right hsN.le] using convList_exclusiveBlock_append_replicate_zero hL hs 0

/-- Every block in `blockSet L s` is strictly smaller lexicographically than `exclusiveBlock L s`.
-/
theorem lt_exclusiveBlock_of_mem_blockSet {L : List ℕ} {s : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) : b < exclusiveBlock L s := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb
  obtain ⟨hgz, hlen, hpad⟩ := (mem_blockSet_iff hL hs).mp hb
  have hpos := hL.pos_length; have hLne : L ≠ [] := List.length_pos_iff.mp hpos
  by_cases hsN : L.length ≤ s
  · have hb_len : b.length = s := by rw [hlen, Nat.max_eq_left hsN]
    have hle_per : b ≤ truncList (periodicSeq L) s := by
      rw [← List.take_of_length_le hb_len.le]
      exact take_le_truncList_periodic_of_gz hL (isGenZeckendorfCirc_of hgz) hb_len.ge
    have hsplit : truncList (periodicSeq L) s =
        truncList (periodicSeq L) ((s / L.length) * L.length - 1) ++
          ([L[L.length - 1]'(Nat.sub_lt hpos zero_lt_one)] ++
            truncList (periodicSeq L) (s % L.length)) := by
      conv_lhs => rw [← Nat.div_add_mod' s L.length]
      rw [truncList_periodic_add_mul hLne, truncList_periodic_mul_length hLne
        (Nat.div_pos hsN hpos), List.append_assoc]
    refine lt_of_le_of_lt hle_per ?_; rw [hsplit, exclusiveBlock_of_le hL hsN, List.append_assoc]
    exact list_lt_append_left (List.Lex.rel (by omega))
  · have hs_lt : s < L.length := lt_of_not_ge hsN
    have hle_take : b.take s ≤ L.take s := by
      rw [← truncList_periodic_of_le hs_lt.le]
      exact take_le_truncList_periodic_of_gz hL (isGenZeckendorfCirc_of hgz)
        (by rw [hlen]; exact le_max_left _ _)
    have hsplit_L : L.take (L.length - 1) = L.take s ++ (L.drop s).take (L.length - 1 - s) := by
      rw [← List.take_append_drop s (L.take (L.length - 1)), List.take_take,
        min_eq_left (by omega), List.drop_take]
    rw [exclusiveBlock_of_lt hL hs hs_lt, hsplit_L, List.append_assoc, hpad]
    rcases lt_or_eq_of_le hle_take with hlt | heq
    · exact list_lt_append_of_length_eq (by simp [hlen, hs_lt.le]) hlt
    · rw [heq]; refine list_lt_append_left ?_
      let w := (L.drop s).take (L.length - 1 - s) ++
        [1 + L[L.length - 1]'(Nat.sub_lt hpos zero_lt_one)]
      have hw_len : w.length = L.length - s := by simp [w]; omega
      have hw_ne : w ≠ [] := by simp [w]
      simpa [hw_len] using replicate_zero_lt_of_last_pos hw_ne (by simp [w])

/-! ### 4. Successor block `succBlock` -/

/-- Successor block $\widetilde{\mathbf{b}}$ of `b` in $\mathcal{H}_s \cup \{\mathbf{b}_{\ell+1}\}$.
-/
noncomputable def succBlock (L : List ℕ) (s : ℕ) (b : List ℕ) : List ℕ :=
  if IsPrincipalBlock L ∧ 1 ≤ s then
    let v := convList (b.take s) (fundamentalSeq L) + 1
    if v = fundamentalSeq L (s + 1) then exclusiveBlock L s
    else let next := genZeckRep L v
      if L.length ≤ s then next else next ++ List.replicate (L.length - s) 0
  else []

/-- Definitional unfolding of `succBlock`. -/
theorem succBlock_def (L : List ℕ) (s : ℕ) (b : List ℕ) : succBlock L s b =
    if IsPrincipalBlock L ∧ 1 ≤ s then
      let v := convList (b.take s) (fundamentalSeq L) + 1
      if v = fundamentalSeq L (s + 1) then exclusiveBlock L s
      else let next := genZeckRep L v
        if L.length ≤ s then next else next ++ List.replicate (L.length - s) 0
    else [] := by rfl

/-- `succBlock L 0 b` is `[]`. -/
@[simp] theorem succBlock_zero (L : List ℕ) (b : List ℕ) : succBlock L 0 b = [] := by
  simp [succBlock_def]

private lemma convList_take_add_one_eq_iff {L : List ℕ} {s : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) : convList (b.take s) (fundamentalSeq L) + 1 =
      fundamentalSeq L (s + 1) ↔ b.take s = truncList (periodicSeq L) s := by
  obtain ⟨hL, _, hgz, ht⟩ := mem_blockSet_take_spec hb
  rw [← convList_periodicPrefix_add_one hL s, add_left_inj]
  exact convList_eq_iff (isGenZeckendorfCirc_of hgz) (isGenZeckendorfCirc_periodic hL s)
    (by simp [ht])

private lemma succBlock_next_spec {L : List ℕ} {s : ℕ} {b : List ℕ} (hb : b ∈ blockSet L s)
    (hne : convList (b.take s) (fundamentalSeq L) + 1 ≠ fundamentalSeq L (s + 1)) :
    let v := convList (b.take s) (fundamentalSeq L) + 1
    IsGenZeckendorf L (genZeckRep L v) ∧ (genZeckRep L v).length = s ∧
      convList (genZeckRep L v) (fundamentalSeq L) = v := by
  obtain ⟨hL, hs, hgz, ht⟩ := mem_blockSet_take_spec hb
  have hgz_circ := isGenZeckendorfCirc_of hgz
  have hge := (isGenZeckendorf_iff_fundamentalSeq_le hL hs hgz_circ ht).mp hgz
  have hlt := convList_lt_fundamentalSeq_succ hgz_circ; rw [ht] at hlt
  have hIco : convList (b.take s) (fundamentalSeq L) + 1 ∈
      Set.Ico (fundamentalSeq L s) (fundamentalSeq L (s + 1)) :=
    ⟨Nat.le_succ_of_le hge, lt_of_le_of_ne (Nat.succ_le_of_lt hlt) hne⟩
  have h1 : 1 ≤ convList (b.take s) (fundamentalSeq L) + 1 :=
    (one_le_fundamentalSeq hL hs).trans hIco.1
  exact ⟨isGenZeckendorf_genZeckRep hL h1, length_genZeckRep_of_mem_Ico hL hs hIco,
    convList_genZeckRep hL h1⟩

/-- Length of `succBlock L s b` for `b ∈ blockSet L s` is `max s L.length`. -/
@[simp] theorem length_succBlock {L : List ℕ} {s : ℕ} {b : List ℕ} (hb : b ∈ blockSet L s) :
    (succBlock L s b).length = max s L.length := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb
  simp only [succBlock_def, hL, hs, and_self, ↓reduceIte]; split_ifs with htop hsN
  · exact length_exclusiveBlock hL hs
  · simp [(succBlock_next_spec hb htop).2.1, Nat.max_eq_left hsN]
  · simp only [List.length_append, List.length_replicate, (succBlock_next_spec hb htop).2.1]; omega

/-- When `b ∈ blockSet L s` is non-maximal, `succBlock L s b` belongs to `blockSet L s`. -/
theorem succBlock_mem_blockSet_of_ne_max {L : List ℕ} {s : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hmax : b.take s ≠ truncList (periodicSeq L) s) :
    succBlock L s b ∈ blockSet L s := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb
  have hne := mt (convList_take_add_one_eq_iff hb).mp hmax
  obtain ⟨hgz, hlen, _⟩ := succBlock_next_spec hb hne
  simp only [succBlock_def, hL, hs, and_self, ↓reduceIte, hne]
  refine (mem_blockSet_iff hL hs).mpr ⟨?_, ?_, ?_⟩
  · split_ifs; exacts [hgz, hgz.append_replicate_zero _]
  · split_ifs with hsN; · simp [hlen, Nat.max_eq_left hsN]
    · simp only [List.length_append, List.length_replicate, hlen]; omega
  · split_ifs with hsN; · simp [Nat.sub_eq_zero_of_le hsN, hlen]
    · simp [List.take_append_of_le_length hlen.ge, hlen]

/-- For `b ∈ blockSet L s`, `succBlock L s b = exclusiveBlock L s` iff `b` is maximal. -/
theorem succBlock_eq_exclusiveBlock_iff {L : List ℕ} {s : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) :
    succBlock L s b = exclusiveBlock L s ↔ b.take s = truncList (periodicSeq L) s := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb; constructor
  · intro heq; by_contra hmax; exact ne_of_lt
      (lt_exclusiveBlock_of_mem_blockSet (succBlock_mem_blockSet_of_ne_max hb hmax)) heq
  · intro hmax; simp [succBlock_def, hL, hs, (convList_take_add_one_eq_iff hb).mpr hmax]

/-- For non-maximal `b ∈ blockSet L s`, `(succBlock L s b).take s` increases `convList` by `1`. -/
theorem convList_take_succBlock_of_ne_max {L : List ℕ} {s : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hmax : b.take s ≠ truncList (periodicSeq L) s) :
    convList ((succBlock L s b).take s) (fundamentalSeq L) =
      convList (b.take s) (fundamentalSeq L) + 1 := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb
  have hne := mt (convList_take_add_one_eq_iff hb).mp hmax
  obtain ⟨_, hlen, hconv⟩ := succBlock_next_spec hb hne
  simp only [succBlock_def, hL, hs, and_self, ↓reduceIte, hne]; split_ifs
  · rw [List.take_of_length_le hlen.le, hconv]
  · rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le, hconv]

/-- Every block `b ∈ blockSet L s` is strictly smaller lexicographically than `succBlock L s b`. -/
theorem lt_succBlock {L : List ℕ} {s : ℕ} {b : List ℕ} (hb : b ∈ blockSet L s) :
    b < succBlock L s b := by
  by_cases hmax : b.take s = truncList (periodicSeq L) s
  · rw [(succBlock_eq_exclusiveBlock_iff hb).mpr hmax]; exact lt_exclusiveBlock_of_mem_blockSet hb
  · obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb
    obtain ⟨_, _, hpad⟩ := (mem_blockSet_iff hL hs).mp hb
    obtain ⟨_, _, hpad'⟩ := (mem_blockSet_iff hL hs).mp (succBlock_mem_blockSet_of_ne_max hb hmax)
    obtain ⟨_, _, hgz, ht1⟩ := mem_blockSet_take_spec hb
    obtain ⟨_, _, hgz', ht2⟩ := mem_blockSet_take_spec (succBlock_mem_blockSet_of_ne_max hb hmax)
    have hlt_take := (convList_lt_iff (isGenZeckendorfCirc_of hgz) (isGenZeckendorfCirc_of hgz')
      (ht1.trans ht2.symm)).mp (by rw [convList_take_succBlock_of_ne_max hb hmax]; omega)
    conv_lhs => rw [hpad]
    conv_rhs => rw [hpad']
    exact list_lt_append_of_length_eq (ht1.trans ht2.symm) hlt_take

/-- Padding the successor of the maximal block to `m ≥ max s L.length` evaluates to `H_{m+1}`. -/
theorem convList_succBlock_append_replicate_zero_of_max {L : List ℕ} {s m : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hmax : b.take s = truncList (periodicSeq L) s)
    (hm : max s L.length ≤ m) :
    convList (succBlock L s b ++ List.replicate (m - max s L.length) 0) (fundamentalSeq L) =
      fundamentalSeq L (m + 1) := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb
  rw [(succBlock_eq_exclusiveBlock_iff hb).mpr hmax,
    convList_exclusiveBlock_append_replicate_zero hL hs]; congr 1; omega

/-- Padding `succBlock L s b` to `m ≥ max s L.length` evaluates to at most `H_{m+1}`. -/
theorem convList_succBlock_append_replicate_zero_le {L : List ℕ} {s m : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hm : max s L.length ≤ m) :
    convList (succBlock L s b ++ List.replicate (m - max s L.length) 0) (fundamentalSeq L) ≤
      fundamentalSeq L (m + 1) := by
  by_cases hmax : b.take s = truncList (periodicSeq L) s
  · exact (convList_succBlock_append_replicate_zero_of_max hb hmax hm).le
  · have hb' := succBlock_mem_blockSet_of_ne_max hb hmax
    have hgz := (isGenZeckendorf_of_mem_blockSet hb').append_replicate_zero (m - max s L.length)
    have hlen : (succBlock L s b ++ List.replicate (m - max s L.length) 0).length = m := by
      rw [List.length_append, length_succBlock hb, List.length_replicate]; omega
    have hlt := convList_lt_fundamentalSeq_succ (isGenZeckendorfCirc_of hgz)
    rw [hlen] at hlt; exact hlt.le

/-! ### 5. Prefix and interval partition characterizations -/

private lemma append_replicate_zero_le_iff {p ε : List ℕ} {s : ℕ}
    (hp : p.length = s) (hle : s ≤ ε.length) :
    p ++ List.replicate (ε.length - s) 0 ≤ ε ↔ p ≤ ε.take s := by
  have ht : (ε.take s).length = s := by rw [List.length_take, min_eq_left hle]
  constructor
  · intro h; simpa [List.take_append_of_le_length hp.ge, List.take_of_length_le hp.le] using
      take_le_of_le (by simp [hp, hle]) h s
  · intro h; conv_rhs => rw [← List.take_append_drop s ε]
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (list_lt_append_of_length_eq (hp.trans ht.symm) hlt).le
    · refine list_le_append_left ?_; simpa [List.length_drop] using replicate_zero_le (ε.drop s)

private lemma convList_pad_le_iff {L : List ℕ} (hL : IsPrincipalBlock L) {s n : ℕ}
    (hn : 1 ≤ n) (hle : s ≤ (genZeckRep L n).length) {p : List ℕ}
    (hp_gz : IsGenZeckendorf L p) (hp_len : p.length = s) :
    convList (p ++ List.replicate ((genZeckRep L n).length - s) 0) (fundamentalSeq L) ≤ n ↔
      p ≤ (genZeckRep L n).take s := by
  set ε := genZeckRep L n; let u := p ++ List.replicate (ε.length - s) 0
  have hε_gz := isGenZeckendorf_genZeckRep hL hn; have hε_conv := convList_genZeckRep hL hn
  have hconv : convList u (fundamentalSeq L) ≤ convList ε (fundamentalSeq L) ↔ u ≤ ε := by
    rw [← not_lt, ← not_lt]
    exact not_congr (convList_lt_iff (isGenZeckendorfCirc_of hε_gz)
      (isGenZeckendorfCirc_of (hp_gz.append_replicate_zero _)) (by simp [u, hp_len, hle]))
  rw [← hε_conv, hconv, append_replicate_zero_le_iff hp_len hle]

/-- For `n ≥ 1`, `s ≤ (genZeckRep L n).length`, and `b ∈ blockSet L s`,
`leadingBlock L s n = some b` iff `(genZeckRep L n).take s = b.take s`. -/
theorem leadingBlock_eq_some_iff_prefix {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hn : 1 ≤ n) (hle : s ≤ (genZeckRep L n).length) :
    leadingBlock L s n = some b ↔ (genZeckRep L n).take s = b.take s := by
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb; obtain ⟨_, _, hpad⟩ := (mem_blockSet_iff hL hs).mp hb
  constructor
  · exact fun hlb ↦ (take_of_leadingBlock_eq_some hlb).symm
  · intro hpre; by_cases hsN : L.length ≤ s
    · rw [leadingBlock_eq_some_of_le hL hn hsN hle, hpre]
      simpa [show L.length - s = 0 by omega] using congrArg some hpad.symm
    · rw [leadingBlock_eq_some_of_lt hL hs hn (lt_of_not_ge hsN) hle, hpre]
      exact congrArg some hpad.symm

/-- Exact $\mathbb{N}$-interval characterization of `leadingBlock L s n = some b` for `n ≥ 1`,
`s ≤ (genZeckRep L n).length`, and `b ∈ blockSet L s`. -/
theorem leadingBlock_eq_some_iff_convList_Ico {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hn : 1 ≤ n) (hle : s ≤ (genZeckRep L n).length) :
    leadingBlock L s n = some b ↔ n ∈ Set.Ico
      (convList (b.take s ++ List.replicate ((genZeckRep L n).length - s) 0) (fundamentalSeq L))
      (if b.take s = truncList (periodicSeq L) s then
        fundamentalSeq L ((genZeckRep L n).length + 1)
       else convList ((succBlock L s b).take s ++
          List.replicate ((genZeckRep L n).length - s) 0) (fundamentalSeq L)) := by
  obtain ⟨hL, hs, hgz, hb_len⟩ := mem_blockSet_take_spec hb
  have hε_gz := isGenZeckendorf_genZeckRep hL hn; have hε_conv := convList_genZeckRep hL hn
  have hε_circ := isGenZeckendorfCirc_of hε_gz
  have hε_len : ((genZeckRep L n).take s).length = s := by rw [List.length_take, min_eq_left hle]
  rw [leadingBlock_eq_some_iff_prefix hb hn hle, Set.mem_Ico,
    convList_pad_le_iff hL hn hle hgz hb_len]
  split_ifs with hmax
  · have hle_max : (genZeckRep L n).take s ≤ b.take s := by
      rw [hmax]; exact take_le_truncList_periodic_of_gz hL hε_circ hle
    have htop : n < fundamentalSeq L ((genZeckRep L n).length + 1) := by
      simpa [hε_conv] using convList_lt_fundamentalSeq_succ hε_circ
    exact ⟨fun hpre ↦ ⟨by rw [hpre], htop⟩, fun ⟨hlo, _⟩ ↦ le_antisymm hle_max hlo⟩
  · obtain ⟨_, _, hgz', hb'_len⟩ :=
      mem_blockSet_take_spec (succBlock_mem_blockSet_of_ne_max hb hmax)
    rw [← not_le, convList_pad_le_iff hL hn hle hgz' hb'_len, not_le]
    have hconv_b' := convList_take_succBlock_of_ne_max hb hmax
    have hgz_circ := isGenZeckendorfCirc_of hgz
    have hgz'_circ := isGenZeckendorfCirc_of hgz'
    have hε_take_circ := isGenZeckendorfCirc_of (hε_gz.take hs)
    have hlt_b' := (convList_lt_iff hgz_circ hgz'_circ (hb_len.trans hb'_len.symm)).mp (by omega)
    constructor
    · intro hpre; exact ⟨by rw [hpre], hpre ▸ hlt_b'⟩
    · rintro ⟨hlo, hhi⟩
      have hlt1 := (convList_lt_iff hε_take_circ hgz'_circ (hε_len.trans hb'_len.symm)).mpr hhi
      have hge1 := not_lt.mp fun hlt ↦ not_le_of_gt
        ((convList_lt_iff hε_take_circ hgz_circ (hε_len.trans hb_len.symm)).mp hlt) hlo
      exact (convList_eq_iff hε_take_circ hgz_circ (hε_len.trans hb_len.symm)).mp (by omega)

/-- Interval characterization of `leadingBlock L s n = some b` for non-maximal `b`. -/
theorem leadingBlock_eq_some_iff_convList_Ico_of_ne_max {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hmax : b.take s ≠ truncList (periodicSeq L) s)
    (hn : 1 ≤ n) (hle : s ≤ (genZeckRep L n).length) :
    leadingBlock L s n = some b ↔ n ∈ Set.Ico
      (convList (b.take s ++ List.replicate ((genZeckRep L n).length - s) 0) (fundamentalSeq L))
      (convList ((succBlock L s b).take s ++ List.replicate ((genZeckRep L n).length - s) 0)
        (fundamentalSeq L)) := by
  simpa [hmax] using leadingBlock_eq_some_iff_convList_Ico hb hn hle

/-- Interval characterization of `leadingBlock L s n = some b` for maximal `b`. -/
theorem leadingBlock_eq_some_iff_convList_Ico_of_max {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hmax : b.take s = truncList (periodicSeq L) s)
    (hn : 1 ≤ n) (hle : s ≤ (genZeckRep L n).length) :
    leadingBlock L s n = some b ↔ n ∈ Set.Ico
      (convList (b.take s ++ List.replicate ((genZeckRep L n).length - s) 0) (fundamentalSeq L))
      (fundamentalSeq L ((genZeckRep L n).length + 1)) := by
  simpa [hmax] using leadingBlock_eq_some_iff_convList_Ico hb hn hle

/-- Uniform interval characterization of `leadingBlock L s n = some b` when
`max s L.length ≤ (genZeckRep L n).length`. -/
theorem leadingBlock_eq_some_iff_convList_Ico_of_le {L : List ℕ} {s n : ℕ} {b : List ℕ}
    (hb : b ∈ blockSet L s) (hn : 1 ≤ n) (hle : max s L.length ≤ (genZeckRep L n).length) :
    leadingBlock L s n = some b ↔ n ∈ Set.Ico
      (convList (b.take s ++ List.replicate ((genZeckRep L n).length - s) 0) (fundamentalSeq L))
      (convList (succBlock L s b ++
        List.replicate ((genZeckRep L n).length - max s L.length) 0) (fundamentalSeq L)) := by
  rw [leadingBlock_eq_some_iff_convList_Ico hb hn ((le_max_left s L.length).trans hle)]
  obtain ⟨hL, hs⟩ := blockSet_spec_of_mem hb; split_ifs with hmax
  · rw [convList_succBlock_append_replicate_zero_of_max hb hmax hle]
  · obtain ⟨_, _, hpad⟩ := (mem_blockSet_iff hL hs).mp (succBlock_mem_blockSet_of_ne_max hb hmax)
    have hrep : succBlock L s b ++ List.replicate ((genZeckRep L n).length - max s L.length) 0 =
        (succBlock L s b).take s ++ List.replicate ((genZeckRep L n).length - s) 0 := by
      conv_lhs => rw [hpad, List.append_assoc, ← List.replicate_add]
      congr 2; omega
    rw [hrep]

end PaperLib.GeneralizedZeckendorf
