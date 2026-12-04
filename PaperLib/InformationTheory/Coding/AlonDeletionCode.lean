module

public import PaperLib.InformationTheory.Coding.Insdel
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deletion Codes, Insdel Equivalence, and Unconditional Single-Deletion Bounds

This module formalizes $k$-deletion codes over an arbitrary alphabet
(`PaperLib.Set.IsDeletionCode`), proves Levenshtein's longest-common-subsequence characterization
and equivalence between $k$-deletion codes and $k$-insdel-correcting codes
(`PaperLib.Set.isDeletionCode_iff_lcsLength`, `PaperLib.Set.isDeletionCode_iff_isInsdelCorrecting`),
establishes that every binary Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is a $1$-deletion and
$1$-insdel-correcting code (`PaperLib.isDeletionCode_vtCode`, `PaperLib.isInsdelCorrecting_vtCode`),
derives the unconditional $k = 1$ pigeonhole and logarithmic lower bounds under standard Lean
axioms (`PaperLib.Set.exists_isDeletionCode_one_card_ge`,
`PaperLib.Set.exists_isDeletionCode_one_log_bound`), and establishes the $n \le k$ subsingleton
collapse and $k = n$ sharpness counterexample (`PaperLib.Set.card_le_one_of_isDeletionCode_of_le`,
`PaperLib.Set.not_exists_isDeletionCode_self_card_ge_two_pow_div`).

## Main definitions

* `PaperLib.Set.IsDeletionCode`: $k$-deletion codes $C \subseteq \alpha^n$ in which no two
  distinct codewords share a common subsequence of length $n - k$.

## Main results

* `PaperLib.Set.IsDeletionCode.subset`, `PaperLib.Set.isDeletionCode_zero`,
  `PaperLib.Set.IsDeletionCode.mono`: subcode inheritance, $0$-deletion triviality, and deletion
  radius monotonicity.
* `PaperLib.Set.isDeletionCode_iff_lcsLength`, `PaperLib.Set.IsDeletionCode.isInsdelCorrecting`,
  `PaperLib.Set.isDeletionCode_iff_isInsdelCorrecting`: Levenshtein's LCS characterization and
  equivalence with $k$-insdel-correcting codes for $k \le n$.
* `PaperLib.isDeletionCode_vtCode`, `PaperLib.isInsdelCorrecting_vtCode`: every
  Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is a $1$-deletion and $1$-insdel-correcting code.
* `PaperLib.Set.exists_isDeletionCode_one_card_ge`,
  `PaperLib.Set.exists_isDeletionCode_one_log_bound`: unconditional $k = 1$ binary deletion code
  existence bounds $|C| \ge 2^n / (n + 1)$ and $|C| \ge \frac{1}{2} 2^n \log n / n^2$ proved under
  standard Lean axioms.
* `PaperLib.Set.card_le_one_of_isDeletionCode_of_le`,
  `PaperLib.Set.not_exists_isDeletionCode_self_card_ge_two_pow_div`: subsingleton collapse
  $|C| \le 1$ when $n \le k$ and sharpness of $k < n$.

## References

* N. Alon, G. Bourla, B. Graham, X. He, and N. Kravitz, *Logarithmically Larger Deletion Codes of
  All Distances*, IEEE Trans. Inform. Theory **70**(1) (2024), 125–130,
  doi:10.1109/tit.2023.3304565.
* V. I. Levenshteĭn, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Doklady **10** (1965), 707–710, Zbl 0149.15905.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, 1977, ISBN 0-444-85193-3, Zbl 0369.94008.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  ISBN 0-521-84504-1, doi:10.1017/cbo9780511808968.
-/

public section

open scoped Finset List

namespace PaperLib

/-! ### Deletion codes and Levenshtein's insdel equivalence -/

section DeletionCodes

namespace Set

variable {n : ℕ} {α : Type*}

/-- A block code $C \subseteq \alpha^n$ is a *$k$-deletion code* if no two distinct codewords
$c, c' \in C$ share a common subsequence $y \in \alpha^*$ of length $n - k$. -/
@[expose]
def IsDeletionCode (C : _root_.Set (Fin n → α)) (k : ℕ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, ∀ y : _root_.List α,
    y.length = n - k → y <+ _root_.List.ofFn c → y <+ _root_.List.ofFn c' → c = c'

/-- Subcodes of $k$-deletion codes remain $k$-deletion codes. -/
theorem IsDeletionCode.subset {C₁ C₂ : _root_.Set (Fin n → α)} {k : ℕ} (hsub : C₁ ⊆ C₂)
    (h : IsDeletionCode C₂ k) : IsDeletionCode C₁ k :=
  fun c hc c' hc' y hlen h₁ h₂ ↦ h c (hsub hc) c' (hsub hc') y hlen h₁ h₂

/-- Every code $C \subseteq \alpha^n$ is a $0$-deletion code. -/
@[simp]
theorem isDeletionCode_zero (C : _root_.Set (Fin n → α)) : IsDeletionCode C 0 := by
  intro c _ c' _ y hlen h₁ h₂
  rw [Nat.sub_zero] at hlen
  have heq₁ : y = _root_.List.ofFn c :=
    h₁.eq_of_length (hlen.trans (_root_.List.length_ofFn (f := c)).symm)
  have heq₂ : y = _root_.List.ofFn c' :=
    h₂.eq_of_length (hlen.trans (_root_.List.length_ofFn (f := c')).symm)
  exact _root_.List.ofFn_inj.mp (heq₁.symm.trans heq₂)

/-- Monotonicity of deletion codes in the deletion radius: if $k_1 \le k_2$ and $C$ is a
$k_2$-deletion code, then $C$ is a $k_1$-deletion code. -/
theorem IsDeletionCode.mono {C : _root_.Set (Fin n → α)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsDeletionCode C k₂) : IsDeletionCode C k₁ := by
  intro c hc c' hc' y hlen h₁ h₂
  refine h c hc c' hc' (y.take (n - k₂)) ?_
    ((_root_.List.take_sublist (n - k₂) y).trans h₁)
    ((_root_.List.take_sublist (n - k₂) y).trans h₂)
  rw [_root_.List.length_take, hlen]
  omega

/-- **Levenshtein's LCS characterization of $k$-deletion codes**: for $k \le n$, a code
$C \subseteq \alpha^n$ is a $k$-deletion code if and only if
$\mathrm{LCS}(c, c') + k + 1 \le n$ for all distinct codewords $c, c' \in C$. -/
theorem isDeletionCode_iff_lcsLength [DecidableEq α] {C : _root_.Set (Fin n → α)} {k : ℕ}
    (hkn : k ≤ n) :
    IsDeletionCode C k ↔
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        _root_.List.lcsLength (_root_.List.ofFn c) (_root_.List.ofFn c') + k + 1 ≤ n := by
  constructor
  · intro hC c hc c' hc' hne
    by_contra hgt
    obtain ⟨w, hw₁, hw₂, hlen⟩ :=
      _root_.List.exists_sublist_length_eq_lcsLength
        (_root_.List.ofFn c) (_root_.List.ofFn c')
    have htake_len : (w.take (n - k)).length = n - k := by
      rw [_root_.List.length_take]
      omega
    exact hne (hC c hc c' hc' (w.take (n - k)) htake_len
      ((_root_.List.take_sublist (n - k) w).trans hw₁)
      ((_root_.List.take_sublist (n - k) w).trans hw₂))
  · intro hlcs c hc c' hc' y hlen h₁ h₂
    by_contra hne
    have hle := _root_.List.length_le_lcsLength_of_sublist h₁ h₂
    have hbound := hlcs c hc c' hc' hne
    omega

/-- Every $k$-deletion code $C \subseteq \alpha^n$ is $k$-insdel-correcting. -/
theorem IsDeletionCode.isInsdelCorrecting {C : _root_.Set (Fin n → α)} {k : ℕ}
    (hC : IsDeletionCode C k) : PaperLib.Set.IsInsdelCorrecting C k := by
  classical
  rcases le_or_gt k n with hkn | hnk
  · exact PaperLib.Set.isInsdelCorrecting_iff_lcsLength.mpr
      ((isDeletionCode_iff_lcsLength hkn).mp hC)
  · intro c hc c' hc' _ _ _
    exact hC c hc c' hc' [] (by simp; omega)
      (_root_.List.nil_sublist _) (_root_.List.nil_sublist _)

/-- **Levenshtein's equivalence**: for $k \le n$, a code $C \subseteq \alpha^n$ is a $k$-deletion
code if and only if $C$ is $k$-insdel-correcting. -/
theorem isDeletionCode_iff_isInsdelCorrecting {C : _root_.Set (Fin n → α)} {k : ℕ} (hkn : k ≤ n) :
    IsDeletionCode C k ↔ PaperLib.Set.IsInsdelCorrecting C k := by
  classical
  exact (isDeletionCode_iff_lcsLength hkn).trans
    PaperLib.Set.isInsdelCorrecting_iff_lcsLength.symm

end Set

end DeletionCodes

/-! ### Varshamov–Tenengolts single-deletion codes and unconditional $k = 1$ bounds -/

section VarshamovTenengoltsDeletion

private lemma orderEmb_succ_eq_succAbove' {m : ℕ} (ι : Fin m ↪o Fin (m + 1)) :
    ∃ d : Fin (m + 1), ∀ i : Fin m, ι i = d.succAbove i := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = m := by simp [s]
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard, Nat.add_sub_cancel_left]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨d, fun i ↦ ?_⟩
  have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
    intro j
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h1 : d ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j)
    have h2 : d ∈ Finset.univ \ s := hd ▸ Finset.mem_singleton_self d
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have heq := Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono
  have hi := congrFun heq i
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb, Fin.succAboveOrderEmb_apply] at hi
  exact hi

private lemma exists_ofFn_deleteAt_of_sublist {m : ℕ} {α : Type*}
    {x : Fin (m + 1) → α} {y : _root_.List α} (hlen : y.length = m)
    (hsub : y <+ _root_.List.ofFn x) :
    ∃ d : Fin (m + 1), y = _root_.List.ofFn (TauCeti.deleteAt x d) := by
  obtain ⟨e, he⟩ := _root_.List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let ι : Fin m ↪o Fin (m + 1) :=
    (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans
      (e.trans (Fin.castOrderIso (_root_.List.length_ofFn (f := x))).toOrderEmbedding)
  obtain ⟨d, hd⟩ := orderEmb_succ_eq_succAbove' ι
  refine ⟨d, _root_.List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
  have hget := he ⟨i, hi₁⟩
  rw [_root_.List.get_eq_getElem, _root_.List.get_eq_getElem, _root_.List.getElem_ofFn] at hget
  rw [_root_.List.getElem_ofFn]
  have hidx : (⟨(e ⟨i, hi₁⟩).val,
      Nat.lt_of_lt_of_eq (e ⟨i, hi₁⟩).isLt (_root_.List.length_ofFn (f := x))⟩ : Fin (m + 1)) =
      ι ⟨i, hlen ▸ hi₁⟩ :=
    Fin.ext rfl
  exact hget.trans (congrArg x (hidx.trans (hd ⟨i, hlen ▸ hi₁⟩)))

/-- Every classical Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is a $1$-deletion code. -/
theorem isDeletionCode_vtCode (n : ℕ) (a : ZMod (n + 1)) :
    PaperLib.Set.IsDeletionCode (TauCeti.vtCode n a) 1 := by
  intro c hc c' hc' y hlen h₁ h₂
  cases n with
  | zero => exact Subsingleton.elim c c'
  | succ m =>
    rw [Nat.add_sub_cancel] at hlen
    obtain ⟨d₁, hd₁⟩ := exists_ofFn_deleteAt_of_sublist hlen h₁
    obtain ⟨d₂, hd₂⟩ := exists_ofFn_deleteAt_of_sublist hlen h₂
    have hdel : TauCeti.deleteAt c d₁ = TauCeti.deleteAt c' d₂ :=
      _root_.List.ofFn_inj.mp (hd₁.symm.trans hd₂)
    exact TauCeti.vtCode_single_deletion_unique hc hc' hdel

/-- Every classical Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is $1$-insdel-correcting. -/
theorem isInsdelCorrecting_vtCode (n : ℕ) (a : ZMod (n + 1)) :
    PaperLib.Set.IsInsdelCorrecting (TauCeti.vtCode n a) 1 :=
  (isDeletionCode_vtCode n a).isInsdelCorrecting

namespace Set

private def boolToZMod2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i ↦ if x i then 1 else 0

private lemma boolToZMod2_injective (n : ℕ) :
    Function.Injective (boolToZMod2 (n := n)) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy i
  simp only [boolToZMod2] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

private lemma ofFn_boolToZMod2 {n : ℕ} (x : Fin n → Bool) :
    _root_.List.ofFn (boolToZMod2 x) =
      (_root_.List.ofFn x).map (fun b : Bool ↦ if b then (1 : ZMod 2) else 0) :=
  _root_.List.ext_getElem (by simp) fun i _ _ ↦ by simp [boolToZMod2]

private def vtBoolFinset (n : ℕ) (a : ZMod (n + 1)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x : Fin n → Bool ↦
    (TauCeti.vtSyndrome 1 (boolToZMod2 x) : ZMod (n + 1)) = a

private lemma isDeletionCode_vtBoolFinset (n : ℕ) (a : ZMod (n + 1)) :
    IsDeletionCode (vtBoolFinset n a : _root_.Set (Fin n → Bool)) 1 := by
  intro c hc c' hc' y hlen h₁ h₂
  have hc_vt : boolToZMod2 c ∈ TauCeti.vtCode n a := by
    simpa [vtBoolFinset] using hc
  have hc'_vt : boolToZMod2 c' ∈ TauCeti.vtCode n a := by
    simpa [vtBoolFinset] using hc'
  let f : Bool → ZMod 2 := fun b ↦ if b then 1 else 0
  have hmap_len : (y.map f).length = n - 1 := by simp [hlen]
  have hmap₁ : y.map f <+ _root_.List.ofFn (boolToZMod2 c) := by
    rw [ofFn_boolToZMod2]
    exact h₁.map f
  have hmap₂ : y.map f <+ _root_.List.ofFn (boolToZMod2 c') := by
    rw [ofFn_boolToZMod2]
    exact h₂.map f
  exact boolToZMod2_injective n
    (PaperLib.isDeletionCode_vtCode n a (boolToZMod2 c) hc_vt (boolToZMod2 c') hc'_vt
      (y.map f) hmap_len hmap₁ hmap₂)

/-- **Unconditional $k = 1$ pigeonhole bound**: for every block length $n \in \mathbb{N}$, there
exists a binary $1$-deletion code $C \subseteq \{0, 1\}^n$ of cardinality at least
$2^n / (n + 1)$. -/
theorem exists_isDeletionCode_one_card_ge (n : ℕ) :
    ∃ C : Finset (Fin n → Bool),
      IsDeletionCode (C : _root_.Set (Fin n → Bool)) 1 ∧
        (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (#C : ℝ) := by
  have hsum : (∑ a : ZMod (n + 1), #(vtBoolFinset n a)) = 2 ^ n := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (ZMod (n + 1))))
      (g := fun x : Fin n → Bool ↦ (TauCeti.vtSyndrome 1 (boolToZMod2 x) : ZMod (n + 1)))
    simpa [vtBoolFinset, Fintype.card_pi, Fintype.card_bool] using hfib
  by_contra! hlt
  have hlt' : ∀ a ∈ (Finset.univ : Finset (ZMod (n + 1))),
      (#(vtBoolFinset n a) : ℝ) < (2 : ℝ) ^ n / ((n : ℝ) + 1) :=
    fun a _ ↦ hlt (vtBoolFinset n a) (isDeletionCode_vtBoolFinset n a)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt'
  have hsum_lhs : (∑ a : ZMod (n + 1), (#(vtBoolFinset n a) : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast hsum
  have hn_pos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsum_rhs : (∑ _a : ZMod (n + 1), (2 : ℝ) ^ n / ((n : ℝ) + 1)) = (2 : ℝ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ hn_pos]
  linarith

/-- **Unconditional $k = 1$ Alon–Bourla–Graham–He–Kravitz logarithmic lower bound**: for every
block length $n \ge 1$, there exists a binary $1$-deletion code $C \subseteq \{0, 1\}^n$ satisfying
$|C| \ge \frac{1}{2} \frac{2^n \log n}{n^2}$. -/
theorem exists_isDeletionCode_one_log_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Finset (Fin n → Bool),
      IsDeletionCode (C : _root_.Set (Fin n → Bool)) 1 ∧
        (1 / 2 : ℝ) * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤ (#C : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_one_card_ge n
  refine ⟨C, hC, le_trans ?_ hcard⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hstep1 :
      (1 / 2 : ℝ) * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ n * (n : ℝ) / (n : ℝ) ^ 2) := by
    gcongr
  have hstep2 :
      (1 / 2 : ℝ) * ((2 : ℝ) ^ n * (n : ℝ) / (n : ℝ) ^ 2) =
        (2 : ℝ) ^ n / (2 * (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hstep3 : (2 : ℝ) ^ n / (2 * (n : ℝ)) ≤ (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
    have hadd_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hadd_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    exact div_le_div_of_nonneg_left (by positivity) hadd_pos hadd_le
  linarith

/-! ### Degeneracy for $n \le k$ and $k = n$ sharpness counterexample -/

/-- Whenever $n \le k$, every finite $k$-deletion code $C \subseteq \alpha^n$ has cardinality at
most $1$, because the empty word $[]$ of length $0 = n - k$ is a common subsequence of every pair
of codewords. -/
theorem card_le_one_of_isDeletionCode_of_le {n k : ℕ} {α : Type*} (hnk : n ≤ k)
    {C : Finset (Fin n → α)} (hC : IsDeletionCode (C : _root_.Set (Fin n → α)) k) :
    #C ≤ 1 := by
  rw [Finset.card_le_one]
  intro c hc c' hc'
  exact hC c hc c' hc' [] (by simp; omega)
    (_root_.List.nil_sublist _) (_root_.List.nil_sublist _)

private lemma add_one_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc m + 1 + 1 ≤ (m + 1) + (m + 1) := by omega
      _ < 2 ^ m + 2 ^ m := Nat.add_lt_add ih ih
      _ = 2 ^ (m + 1) := by ring

/-- **Sharpness counterexample at $k = n$**: for every $n \ge 2$, when the deletion radius $k$ is
allowed to equal the block length $n$, no binary $n$-deletion code $C \subseteq \{0, 1\}^n$ can
have cardinality at least $2^n / (n + 1) > 1$. -/
theorem not_exists_isDeletionCode_self_card_ge_two_pow_div {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ C : Finset (Fin n → Bool),
      IsDeletionCode (C : _root_.Set (Fin n → Bool)) n ∧
        (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (#C : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  have hle1 : (#C : ℝ) ≤ 1 := by
    exact_mod_cast card_le_one_of_isDeletionCode_of_le le_rfl hC
  have hlt_nat : n + 1 < 2 ^ n := add_one_lt_two_pow hn
  have hlt_real : (n : ℝ) + 1 < (2 : ℝ) ^ n := by exact_mod_cast hlt_nat
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgt1 : (1 : ℝ) < (2 : ℝ) ^ n / ((n : ℝ) + 1) := ( one_lt_div hpos ).mpr hlt_real
  linarith

end Set

end VarshamovTenengoltsDeletion

end PaperLib
