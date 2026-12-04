module

public import PaperLib.InformationTheory.Coding.AlonDeletionCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparseIndep
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alon–Bourla–Graham–He–Kravitz Deletion Code Existence Theorem

This module proves the Alon–Bourla–Graham–He–Kravitz (2024) binary $k$-deletion code lower
bound for all $k \ge 2$ (`Set.alonBourlaGrahamHeKravitz_deletionCode_exists`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with base-case,
hypothesis-sharpness, and unified $k \ge 1$ consequences.

## Main declarations

1. **Unconditional theorems under standard Lean axioms (`propext`, `Classical.choice`,
   `Quot.sound`)**:
   * `Set.alonDeletionCodeBound_base_one`: unconditional $k = 1$ verification via binary
     Varshamov–Tenengolts codes.
   * `Set.exists_isDeletionCode_singleton`: non-degenerate singleton $k$-deletion code witness
     for all $n, k \in \mathbb{N}$.
   * `Set.not_alonDeletionCodeBound_zero`: sharpness of $1 \le k$, refuting
     `Set.AlonDeletionCodeBound 0`.
   * `Set.not_alonDeletionCode_linear_bound_of_le`: sharpness of $k < n$, refuting the linear
     lower bound $|C| \ge 2^n / (n + 1)$ whenever $2 \le n \le k$.
2. **Alon–Bourla–Graham–He–Kravitz main existence theorem ($k \ge 2$)**:
   * `Set.alonBourlaGrahamHeKravitz_deletionCode_exists`: Alon–Bourla–Graham–He–Kravitz (2024,
     Theorem 1) existence of binary $k$-deletion codes of size at least
     $c_k \, 2^n \log n / n^{2 k}$ for all $k \ge 2$ and $n \ge 1$, proved deterministically via
     non-periodic word pruning, a well-separated chunk-gap potential argument bounding triangles in
     the confusability graph, and Bollobás's locally sparse independence theorem.
3. **Corollaries for all deletion radii `k ≥ 1`**:
   * `Set.alonDeletionCodeBound_of_one_le`: full $k \ge 1$ verification of
     `Set.AlonDeletionCodeBound k`.
   * `Set.alonBourlaGrahamHeKravitz_deletionCode_card_ge`: binary $k$-deletion code lower bound
     for all $k \ge 1$.
   * `Set.alonBourlaGrahamHeKravitz_insdelCorrecting_card_ge`: binary $k$-insdel-correcting code
     lower bound for all $k \ge 1$.

## Formalization Notes

None.
-/

public section

open scoped Finset List

namespace Set

/-! ### Unconditional base cases and hypothesis sharpness -/

section BaseAndSharpness

/-- **Alon–Bourla–Graham–He–Kravitz existence bound predicate for binary $k$-deletion codes**:
for deletion radius $k$, there exists a constant $c > 0$ such that for every block length
$n \ge 1$, there exists a binary $k$-deletion code $C \subseteq \{0, 1\}^n$ of cardinality
$|C| \ge c \, \frac{2^n \log n}{n^{2 k}}$. -/
@[expose]
def AlonDeletionCodeBound (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n →
      ∃ C : Finset (Fin n → Bool),
        PaperLib.Set.IsDeletionCode (C : Set (Fin n → Bool)) k ∧
          c * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k)) ≤ (#C : ℝ)

/-- Unconditional verification of `Set.AlonDeletionCodeBound` at $k = 1$ via binary
Varshamov–Tenengolts single-deletion codes (`PaperLib.Set.exists_isDeletionCode_one_log_bound`). -/
theorem alonDeletionCodeBound_base_one : AlonDeletionCodeBound 1 :=
  ⟨1 / 2, by norm_num, fun n hn ↦ by
    simpa using PaperLib.Set.exists_isDeletionCode_one_log_bound n hn⟩

/-- For every block length $n$ and deletion radius $k$, the singleton binary code
$\{\mathbf{0}\}$ consisting of the all-false word is a $k$-deletion code of cardinality $1$. -/
theorem exists_isDeletionCode_singleton (n k : ℕ) :
    ∃ C : Finset (Fin n → Bool),
      PaperLib.Set.IsDeletionCode (C : Set (Fin n → Bool)) k ∧ #C = 1 := by
  refine ⟨{fun _ ↦ false}, ?_, Finset.card_singleton _⟩
  intro c hc c' hc' _ _ _ _
  rw [Finset.mem_coe, Finset.mem_singleton] at hc hc'
  exact hc.trans hc'.symm

/-- **Sharpness of `1 ≤ k` in `Set.AlonDeletionCodeBound`**: at deletion radius $k = 0$, the
denominator $n^{2 k} = 1$ fails to offset the $\log n$ factor, so `Set.AlonDeletionCodeBound 0`
is false. -/
theorem not_alonDeletionCodeBound_zero : ¬ AlonDeletionCodeBound 0 := by
  rintro ⟨c, hc_pos, hC_ex⟩
  let n : ℕ := Nat.ceil (Real.exp (2 / c)) + 2
  obtain ⟨C, _, hcard⟩ := hC_ex n (by omega)
  have hC_le : (#C : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Finset.card_le_univ C).trans_eq (by simp)
  have hexp_lt : Real.exp (2 / c) < (n : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp (2 / c))
    have hn_eq : (n : ℝ) = (Nat.ceil (Real.exp (2 / c)) : ℝ) + 2 := by dsimp [n]; push_cast; rfl
    linarith
  have hlog_gt : 2 / c < Real.log (n : ℝ) := by
    rw [← Real.log_exp (2 / c)]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hmul_gt : (2 : ℝ) < c * Real.log (n : ℝ) := by
    simpa [mul_div_cancel₀ _ hc_pos.ne'] using mul_lt_mul_of_pos_left hlog_gt hc_pos
  have h2 := mul_lt_mul_of_pos_right hmul_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  rw [Nat.mul_zero, pow_zero, div_one] at hcard; linarith

/-- **Sharpness of `k < n` for linear deletion-code lower bounds**: whenever $2 \le n \le k$,
every $k$-deletion code in $\{0, 1\}^n$ is an $n$-deletion code and therefore has cardinality at
most $1 < 2^n / (n + 1)$, so no binary $k$-deletion code can attain size $2^n / (n + 1)$. -/
theorem not_alonDeletionCode_linear_bound_of_le {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k) :
    ¬ ∃ C : Finset (Fin n → Bool),
      PaperLib.Set.IsDeletionCode (C : Set (Fin n → Bool)) k ∧
        (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (#C : ℝ) :=
  fun ⟨C, hC, hbound⟩ ↦
    PaperLib.Set.not_exists_isDeletionCode_self_card_ge_two_pow_div hn ⟨C, hC.mono hnk, hbound⟩

end BaseAndSharpness

/-! ### Alon–Bourla–Graham–He–Kravitz existence theorem (`k ≥ 2`) -/

section ABGHKProof

open _root_.Finset

private abbrev natDist (a b : ℕ) : ℕ := a - b + (b - a)

private lemma exists_orderEmbedding_of_sublist_ofFn {α : Type*} {m n : ℕ}
    {w : List α} {x : Fin n → α} (hw : w <+ List.ofFn x) (hm : m ≤ w.length) :
    ∃ I : Fin m ↪o Fin n, ∀ r : Fin m, x (I r) = w[r.val] := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  let I : Fin m ↪o Fin n :=
    (Fin.castLEOrderEmb hm).trans
      (e.trans (Fin.castOrderIso List.length_ofFn).toOrderEmbedding)
  refine ⟨I, fun r ↦ ?_⟩
  have hget := he (Fin.castLE hm r)
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hget
  have hidx : I r = ⟨(e (Fin.castLE hm r)).val,
      Nat.lt_of_lt_of_eq (e (Fin.castLE hm r)).isLt List.length_ofFn⟩ := Fin.ext rfl
  rw [hidx]
  exact hget.symm

private lemma strictMono_fin_bounds {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g)
    (i : Fin m) : i.1 ≤ (g i).1 ∧ (g i).1 ≤ i.1 + (n - m) := by
  have hlb : ∀ j : ℕ, ∀ hj : j < m, j ≤ (g ⟨j, hj⟩).1 := fun j ↦ by
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.lt_of_succ_lt hj)
      have h2 := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j) :
        (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m) < ⟨j + 1, hj⟩)
      omega
  have hub : ∀ d j : ℕ, ∀ hj : j < m, d = m - 1 - j → (g ⟨j, hj⟩).1 + d ≤ n - 1 := fun d ↦ by
    induction d with
    | zero => intro j hj _; have := (g ⟨j, hj⟩).isLt; omega
    | succ d ih =>
      intro j hj hd
      have hnext := ih (j + 1) (by omega) (by omega)
      have hlt := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j) :
        (⟨j, hj⟩ : Fin m) < ⟨j + 1, by omega⟩)
      omega
  have h1m : m - 1 < m := Nat.sub_lt i.pos Nat.zero_lt_one
  have h1 : i.1 ≤ (g i).1 := by simpa using hlb i.1 i.isLt
  have h2 : (g i).1 + (m - 1 - i.1) ≤ n - 1 := by
    simpa using hub (m - 1 - i.1) i.1 i.isLt rfl
  have hm1 := hlb (m - 1) h1m
  have hl := (g ⟨m - 1, h1m⟩).isLt
  omega

private lemma strictMono_sub_mono {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) : (f r₁).1 - r₁.1 ≤ (f r₂).1 - r₂.1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hr)
  induction d generalizing r₂ with
  | zero => obtain rfl : r₁ = r₂ := Fin.ext (by omega); exact le_rfl
  | succ d ih =>
    let mid : Fin m := ⟨r₁.1 + d, by omega⟩
    have h1 : (f r₁).1 - r₁.1 ≤ (f mid).1 - mid.1 :=
      ih (Fin.mk_le_mk.mpr (Nat.le_add_right _ _)) rfl
    have hlt : (f mid).1 < (f r₂).1 := hf (Fin.mk_lt_mk.mpr (by omega))
    dsimp [mid] at h1 hlt; omega

private lemma orderEmbOfFin_filter_lt_card {n m : ℕ} {S : Finset (Fin n)} (hS : #S = m)
    (r : Fin m) : #(S.filter fun j : Fin n ↦ j < S.orderEmbOfFin hS r) = r.1 := by
  have heq : (S.filter fun j : Fin n ↦ j < S.orderEmbOfFin hS r) =
      (Finset.univ : Finset (Fin r.1)).image
        fun t : Fin r.1 ↦ S.orderEmbOfFin hS ⟨t.1, by omega⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjS, hjlt⟩
      have hj_range : j ∈ _root_.Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact hjS
      obtain ⟨s, hs⟩ := hj_range
      rw [← hs] at hjlt
      exact ⟨⟨s.1, (S.orderEmbOfFin hS).lt_iff_lt.mp hjlt⟩, hs⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS _,
        (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr t.isLt)⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦
    Fin.ext (Fin.mk.inj ((S.orderEmbOfFin hS).injective h))]
  simp

private lemma orderEmbOfFin_apply_filter_lt {n m : ℕ} {S : Finset (Fin n)} (hS : #S = m)
    {p : Fin n} (hp : p ∈ S) (hlt : #(S.filter fun j : Fin n ↦ j < p) < m) :
    S.orderEmbOfFin hS ⟨#(S.filter fun j : Fin n ↦ j < p), hlt⟩ = p := by
  have hp_range : p ∈ _root_.Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]; exact hp
  obtain ⟨r, hr⟩ := hp_range
  have hr_eq : r = ⟨#(S.filter fun j : Fin n ↦ j < p), hlt⟩ :=
    Fin.ext (by dsimp; rw [← hr, orderEmbOfFin_filter_lt_card hS r])
  rw [← hr_eq, hr]

private lemma filter_lt_card_lt_of_mem {n : ℕ} {S : Finset (Fin n)} {p : Fin n} (hp : p ∈ S) :
    #(S.filter fun j : Fin n ↦ j < p) < #S :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
    lt_irrefl p (Finset.mem_filter.mp (hsub hp)).2⟩

private lemma orderEmbOfFin_compl_val_eq_add_filter_lt {n m : ℕ} {S : Finset (Fin n)}
    (hSc : #(Sᶜ) = m) (r : Fin m) :
    (Sᶜ.orderEmbOfFin hSc r).1 =
      r.1 + #(S.filter fun j : Fin n ↦ j < Sᶜ.orderEmbOfFin hSc r) := by
  let q := Sᶜ.orderEmbOfFin hSc r
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < q
  have hT_eq : T = (Finset.univ : Finset (Fin q.1)).image fun t : Fin q.1 ↦ ⟨t.1, by omega⟩ := by
    ext j
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ by subst ht; exact t.isLt⟩
  have hT_card : #T = q.1 := by
    rw [hT_eq, Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h)]
    simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun j : Fin n ↦ j ∈ Sᶜ)
  have h1 : (T.filter fun j : Fin n ↦ j ∈ Sᶜ) = Sᶜ.filter fun j : Fin n ↦ j < q := by
    ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have h2 : (T.filter fun j : Fin n ↦ ¬ j ∈ Sᶜ) = S.filter fun j : Fin n ↦ j < q := by
    ext j
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]; tauto
  rw [h1, h2, hT_card, orderEmbOfFin_filter_lt_card hSc r] at hsplit
  exact hsplit.symm

private lemma filter_Ico_card_eq_ite_of_subset_singleton {n : ℕ} (S : Finset (Fin n))
    {p₁ p₂ e : Fin n} (hp : p₁ ≤ p₂) (hsub : ∀ u ∈ S, p₁ ≤ u → u < p₂ → u = e)
    (he₁ : p₁ ≤ e) (he₂ : e < p₂) :
    #(S.filter fun j : Fin n ↦ j < p₂) =
      #(S.filter fun j : Fin n ↦ j < p₁) + if e ∈ S then 1 else 0 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S.filter fun j : Fin n ↦ j < p₂) (fun j : Fin n ↦ j < p₁)
  have hleft : ((S.filter fun j : Fin n ↦ j < p₂).filter fun j : Fin n ↦ j < p₁) =
      S.filter fun j : Fin n ↦ j < p₁ := by
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, lt_of_lt_of_le h.2 hp⟩, h.2⟩⟩
  have hright : ((S.filter fun j : Fin n ↦ j < p₂).filter fun j : Fin n ↦ ¬ j < p₁) =
      if e ∈ S then {e} else ∅ := by
    split_ifs with heS <;> ext j <;> simp only [Finset.mem_filter, not_lt, Finset.mem_singleton,
      Finset.notMem_empty]
    · exact ⟨fun h ↦ hsub j h.1.1 h.2 h.1.2, fun h ↦ h ▸ ⟨⟨heS, he₂⟩, he₁⟩⟩
    · simp only [iff_false, not_and]; intro h h1; exact heS ((hsub j h.1 h1 h.2) ▸ h.1)
  rw [← hpart, hleft, hright]
  split_ifs <;> simp

private def reconWord {n k : ℕ} (_hk : k ≤ n) (x : Fin n → Bool) (D I : Finset (Fin n))
    (hD : #D = k) (hI : #I = k) (fill : Fin k → Bool) (pos : Fin n) : Bool :=
  if h : pos ∈ I then
    fill ⟨#(I.filter fun j ↦ j < pos), by rw [← hI]; exact filter_lt_card_lt_of_mem h⟩
  else
    have hDc : #(Dᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hD]
    have hIc : #(Iᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
    x (Dᶜ.orderEmbOfFin hDc
      ⟨#(Iᶜ.filter fun j ↦ j < pos),
        by rw [← hIc]; exact filter_lt_card_lt_of_mem (Finset.mem_compl.mpr h)⟩)

private lemma reconWord_apply_orderEmb {n k : ℕ} (hk : k ≤ n) (x : Fin n → Bool)
    (D I : Finset (Fin n)) (hD : #D = k) (hI : #I = k) (fill : Fin k → Bool)
    (hDc : #(Dᶜ) = n - k) (hIc : #(Iᶜ) = n - k) (r : Fin (n - k)) :
    reconWord hk x D I hD hI fill (Iᶜ.orderEmbOfFin hIc r) = x (Dᶜ.orderEmbOfFin hDc r) := by
  have hnot : Iᶜ.orderEmbOfFin hIc r ∉ I :=
    Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc r)
  simp only [reconWord, hnot, ↓reduceDIte]
  exact congrArg (fun idx ↦ x (Dᶜ.orderEmbOfFin hDc idx))
    (Fin.ext (orderEmbOfFin_filter_lt_card hIc r))

private lemma exists_reconWord_of_lcsLength {n k : ℕ} (hk : k ≤ n) (x y : Fin n → Bool)
    (hlcs : n - k ≤ List.lcsLength (List.ofFn x) (List.ofFn y)) :
    ∃ (D I : Finset (Fin n)) (hD : #D = k) (hI : #I = k) (fill : Fin k → Bool),
      reconWord hk x D I hD hI fill = y := by
  obtain ⟨w, hwx, hwy, hlen⟩ := List.exists_sublist_length_eq_lcsLength (List.ofFn x) (List.ofFn y)
  obtain ⟨σ, hσ⟩ := exists_orderEmbedding_of_sublist_ofFn (m := n - k) hwx (hlen ▸ hlcs)
  obtain ⟨τ, hτ⟩ := exists_orderEmbedding_of_sublist_ofFn (m := n - k) hwy (hlen ▸ hlcs)
  let D : Finset (Fin n) := (Finset.univ.image σ)ᶜ
  let I : Finset (Fin n) := (Finset.univ.image τ)ᶜ
  have hDc : #(Dᶜ) = n - k := by
    dsimp [D]; rw [compl_compl, Finset.card_image_of_injective _ σ.injective]; simp
  have hIc : #(Iᶜ) = n - k := by
    dsimp [I]; rw [compl_compl, Finset.card_image_of_injective _ τ.injective]; simp
  have hD_le : #D ≤ n := by simpa using Finset.card_le_univ D
  have hI_le : #I ≤ n := by simpa using Finset.card_le_univ I
  have hD : #D = k := by have hc := Finset.card_compl D; rw [hDc, Fintype.card_fin] at hc; omega
  have hI : #I = k := by have hc := Finset.card_compl I; rw [hIc, Fintype.card_fin] at hc; omega
  let fill : Fin k → Bool := fun j ↦ y (I.orderEmbOfFin hI j)
  refine ⟨D, I, hD, hI, fill, funext fun pos ↦ ?_⟩
  by_cases hpos : pos ∈ I
  · simp only [reconWord, hpos, ↓reduceDIte, fill]
    rw [orderEmbOfFin_apply_filter_lt hI hpos]
  · have hpos_img : pos ∈ Finset.univ.image τ := by simpa [I] using Finset.mem_compl.mpr hpos
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hpos_img
    have hτ_eq : τ = Iᶜ.orderEmbOfFin hIc := Finset.orderEmbOfFin_unique' hIc fun r ↦ by
      dsimp [I]; rw [compl_compl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hσ_eq : σ = Dᶜ.orderEmbOfFin hDc := Finset.orderEmbOfFin_unique' hDc fun r ↦ by
      dsimp [D]; rw [compl_compl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hre := reconWord_apply_orderEmb hk x D I hD hI fill hDc hIc r
    rw [← hτ_eq] at hre
    rw [hre, ← hσ_eq, hσ r, hτ r]

private def delGraph (n k : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := x ≠ y ∧ n - k ≤ List.lcsLength (List.ofFn x) (List.ofFn y)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [List.lcsLength_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma two_pow_mul_choose_le_two_mul_pow {k n : ℕ} (hk : 1 ≤ k) :
    2 ^ k * n.choose k ≤ 2 * n ^ k := by
  have h2f : ∀ {m : ℕ}, 1 ≤ m → 2 ^ m ≤ 2 * m.factorial := fun {m} hm ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h1 | hm2
      · have : m = 0 := by omega
        subst this; decide
      · have ih' := ih (by omega)
        calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          _ ≤ (m + 1) * (2 * m.factorial) := Nat.mul_le_mul (by omega) ih'
          _ = 2 * (m + 1).factorial := by rw [Nat.factorial_succ]; ring
  calc 2 ^ k * n.choose k ≤ (2 * k.factorial) * n.choose k := Nat.mul_le_mul_right _ (h2f hk)
    _ = 2 * (k.factorial * n.choose k) := by ring
    _ = 2 * n.descFactorial k := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow n k)

private lemma degree_delGraph_le {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (x : Fin n → Bool) :
    let _ := Classical.decRel (delGraph n k).Adj
    (delGraph n k).degree x ≤ 2 * n ^ (2 * k) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  let C := ({D : Finset (Fin n) // D ∈ P}) × ({I : Finset (Fin n) // I ∈ P}) × (Fin k → Bool)
  let f : C → Fin n → Bool := fun c ↦
    reconWord hk x c.1.1 c.2.1.1 (Finset.mem_powersetCard.mp c.1.2).2
      (Finset.mem_powersetCard.mp c.2.1.2).2 c.2.2
  have hsub : (delGraph n k).neighborFinset x ⊆ (Finset.univ : Finset C).image f := fun y hy ↦ by
    have hadj : (delGraph n k).Adj x y := (SimpleGraph.mem_neighborFinset _ x y).mp hy
    obtain ⟨D, I, hD, hI, fill, hrec⟩ := exists_reconWord_of_lcsLength hk x y hadj.2
    exact Finset.mem_image.mpr ⟨⟨⟨D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hD⟩⟩,
      ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩⟩, fill⟩, Finset.mem_univ _, hrec⟩
  calc (delGraph n k).degree x = #((delGraph n k).neighborFinset x) :=
        ((delGraph n k).card_neighborFinset_eq_degree x).symm
    _ ≤ #((Finset.univ : Finset C).image f) := Finset.card_le_card hsub
    _ ≤ Fintype.card C := Finset.card_image_le.trans (by simp)
    _ = n.choose k * (n.choose k * 2 ^ k) := by
        simp [C, P, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    _ = n.choose k * (2 ^ k * n.choose k) := by ring
    _ ≤ n ^ k * (2 * n ^ k) :=
        Nat.mul_le_mul (Nat.choose_le_pow n k) (two_pow_mul_choose_le_two_mul_pow hk1)
    _ = 2 * n ^ (2 * k) := by rw [← mul_assoc, mul_comm (n ^ k) 2, mul_assoc, ← pow_add, ← two_mul]

private def IsNonPeriodicWord (n k L : ℕ) (x : Fin n → Bool) : Prop :=
  ∀ a s : ℕ, 1 ≤ s → s ≤ 3 * k → a + L + s ≤ n →
    ∃ t < L, ∃ h1 : a + t < n, ∃ h2 : a + t + s < n,
      x ⟨a + t, h1⟩ ≠ x ⟨a + t + s, h2⟩

private noncomputable def goodWords (n k L : ℕ) : Finset (Fin n → Bool) :=
  let _ := Classical.decPred (IsNonPeriodicWord n k L)
  Finset.univ.filter fun x ↦ IsNonPeriodicWord n k L x

private lemma card_filter_Ico_fin {n l r : ℕ} (hlr : l ≤ r) (hrn : r ≤ n) :
    #(Finset.univ.filter fun q : Fin n ↦ l ≤ q.1 ∧ q.1 < r) = r - l := by
  have heq : (Finset.univ.filter fun q : Fin n ↦ l ≤ q.1 ∧ q.1 < r) =
      (Finset.univ : Finset (Fin (r - l))).image fun t ↦ ⟨l + t.1, by omega⟩ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨q.1 - l, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨t, ht⟩ ↦ by subst ht; exact ⟨Nat.le_add_right _ _, by have := t.isLt; dsimp; omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ huv ↦
    Fin.ext (by have := Fin.mk.inj huv; omega)]
  simp

private lemma reconSrc_step {n k : ℕ} (hk : k ≤ n) (x : Fin n → Bool)
    (D I : Finset (Fin n)) (hD : #D = k) (hI : #I = k) (fill : Fin k → Bool)
    {q : Fin n} (hq : q ∉ I) :
    let hDc : #(Dᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hD]
    let hIc : #(Iᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
    let idx := #(Iᶜ.filter fun s ↦ s < q)
    let p := Dᶜ.orderEmbOfFin hDc ⟨idx, by
      rw [← hIc]; exact filter_lt_card_lt_of_mem (Finset.mem_compl.mpr hq)⟩
    p.1 = idx + #(D.filter fun s ↦ s < p) ∧
    q.1 = idx + #(I.filter fun s ↦ s < q) ∧
    #(D.filter fun s ↦ s < p) ≤ k ∧ #(I.filter fun s ↦ s < q) ≤ k ∧
    reconWord hk x D I hD hI fill q = x p := by
  intro hDc hIc idx p
  have hp_val := orderEmbOfFin_compl_val_eq_add_filter_lt hDc
    ⟨idx, by rw [← hIc]; exact filter_lt_card_lt_of_mem (Finset.mem_compl.mpr hq)⟩
  have hq_val := orderEmbOfFin_compl_val_eq_add_filter_lt hIc
    ⟨idx, by rw [← hIc]; exact filter_lt_card_lt_of_mem (Finset.mem_compl.mpr hq)⟩
  rw [orderEmbOfFin_apply_filter_lt hIc (Finset.mem_compl.mpr hq)] at hq_val
  have hre := reconWord_apply_orderEmb hk x D I hD hI fill hDc hIc
    ⟨idx, by rw [← hIc]; exact filter_lt_card_lt_of_mem (Finset.mem_compl.mpr hq)⟩
  rw [orderEmbOfFin_apply_filter_lt hIc (Finset.mem_compl.mpr hq)] at hre
  exact ⟨hp_val, hq_val, (Finset.card_le_card (Finset.filter_subset _ _)).trans hD.le,
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hI.le, hre⟩

private lemma card_periodic_filter_le {n a s L : ℕ} (hs : 1 ≤ s) (hbound : a + L + s ≤ n) :
    let _ := Classical.decPred fun x : Fin n → Bool ↦
      ∀ t < L, ∃ h1 : a + t < n, ∃ h2 : a + t + s < n, x ⟨a + t, h1⟩ = x ⟨a + t + s, h2⟩
    #(Finset.univ.filter fun x : Fin n → Bool ↦
      ∀ t < L, ∃ h1 : a + t < n, ∃ h2 : a + t + s < n, x ⟨a + t, h1⟩ = x ⟨a + t + s, h2⟩) ≤
      2 ^ (n - L) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a + s ≤ i.1 ∧ i.1 < a + L + s
  let R : Finset (Fin n) := Pᶜ
  have hP_card : #P = L := by
    rw [show #P = a + L + s - (a + s) from card_filter_Ico_fin (by omega) hbound]; omega
  have hR_card : #R = n - L := by
    dsimp [R]; rw [Finset.card_compl, Fintype.card_fin, hP_card]
  let φ : (Fin n → Bool) → ({i : Fin n // i ∈ R} → Bool) := fun x i ↦ x i.1
  have hinj :
      _root_.Set.InjOn φ
        ((Finset.univ.filter fun x : Fin n → Bool ↦
          ∀ t < L, ∃ h1 : a + t < n, ∃ h2 : a + t + s < n,
            x ⟨a + t, h1⟩ = x ⟨a + t + s, h2⟩) : _root_.Set (Fin n → Bool)) := by
    intro x hx x' hx' hφ
    rw [Finset.mem_coe, Finset.mem_filter] at hx hx'
    have hrec : ∀ idx : ℕ, ∀ h : idx < n, x ⟨idx, h⟩ = x' ⟨idx, h⟩ := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
        intro h
        by_cases hwin : a + s ≤ idx ∧ idx < a + L + s
        · let t := idx - (a + s)
          have htL : t < L := by dsimp [t]; omega
          obtain ⟨h1, h2, hx_eq⟩ := hx.2 t htL
          obtain ⟨h1', h2', hx'_eq⟩ := hx'.2 t htL
          have h1e : (⟨a + t, h1⟩ : Fin n) = ⟨a + t, h1'⟩ := rfl
          have h2e : (⟨a + t + s, h2⟩ : Fin n) = ⟨idx, h⟩ := Fin.ext (by dsimp [t]; omega)
          have h2e' : (⟨a + t + s, h2'⟩ : Fin n) = ⟨idx, h⟩ := Fin.ext (by dsimp [t]; omega)
          have hih := ih (a + t) (by dsimp [t]; omega) h1
          rw [← h2e, ← hx_eq, hih, h1e, hx'_eq, h2e']
        · have hiR : (⟨idx, h⟩ : Fin n) ∈ R := by
            dsimp [R, P]; rw [Finset.mem_compl, Finset.mem_filter]; exact fun hbad ↦ hwin hbad.2
          exact congrFun hφ ⟨⟨idx, h⟩, hiR⟩
    ext ⟨i, hi⟩; exact hrec i hi
  calc _ ≤ #(Finset.univ : Finset ({i : Fin n // i ∈ R} → Bool)) := by
        convert Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 2 ^ (n - L) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hR_card]

private lemma card_goodWords_ge {n k L : ℕ} (hn : 1 ≤ n) (hL : L ≤ n) (hpow : 6 * k * n ≤ 2 ^ L) :
    2 ^ (n - 1) ≤ #(goodWords n k L) := by
  classical
  let Bad := fun a s : ℕ ↦ Finset.univ.filter fun x : Fin n → Bool ↦
    ∀ t < L, ∃ h1 : a + t < n, ∃ h2 : a + t + s < n, x ⟨a + t, h1⟩ = x ⟨a + t + s, h2⟩
  let Cover : Finset (Fin n → Bool) := (Finset.range n).biUnion fun a ↦
    (Finset.Icc 1 (3 * k)).biUnion fun s ↦ if a + L + s ≤ n then Bad a s else ∅
  have hsub : Finset.univ \ goodWords n k L ⊆ Cover := by
    intro x hx; rw [Finset.mem_sdiff, goodWords, Finset.mem_filter] at hx
    have hnot : ¬ IsNonPeriodicWord n k L x := fun hnp ↦ hx.2 ⟨Finset.mem_univ _, hnp⟩
    dsimp [IsNonPeriodicWord] at hnot; push Not at hnot
    obtain ⟨a, s, hs1, hs3, hbound, hper⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_Icc.mpr ⟨hs1, hs3⟩, ?_⟩⟩
    simp only [hbound, ↓reduceIte, Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun t ht ↦ ⟨by omega, by omega, hper t ht (by omega) (by omega)⟩
  have hCover : #Cover ≤ 3 * k * n * 2 ^ (n - L) := by
    calc #Cover ≤ ∑ a ∈ Finset.range n,
          ∑ s ∈ Finset.Icc 1 (3 * k), #(if a + L + s ≤ n then Bad a s else ∅) :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun a _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ _a ∈ Finset.range n, ∑ _s ∈ Finset.Icc 1 (3 * k), 2 ^ (n - L) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
          split_ifs with hb
          · convert card_periodic_filter_le (Finset.mem_Icc.mp hs).1 hb
          · simp
      _ = 3 * k * n * 2 ^ (n - L) := by simp [Finset.sum_const, smul_eq_mul]; ring
  have htwice : 2 * #(Finset.univ \ goodWords n k L) ≤ 2 ^ n := by
    calc
      2 * #(Finset.univ \ goodWords n k L) ≤ 2 * #Cover :=
        Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      _ ≤ 2 * (3 * k * n * 2 ^ (n - L)) := Nat.mul_le_mul_left 2 hCover
      _ = (6 * k * n) * 2 ^ (n - L) := by ring
      _ ≤ 2 ^ L * 2 ^ (n - L) := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hL]
  have hcompl := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (goodWords n k L))
  have huniv : #(Finset.univ : Finset (Fin n → Bool)) = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have htwo_pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

private lemma recon_anchor_shift {n k L d rStart : ℕ} (hk : 2 ≤ k) (hk_le : k ≤ n)
    (hL_pos : 1 ≤ L) (hd : 3 * k ≤ d)
    (x : Fin n → Bool) {D I : Finset (Fin n)} (hD : #D = k) (hI : #I = k)
    (hDc : #Dᶜ = n - k) (hIc : #Iᶜ = n - k) (fill : Fin k → Bool)
    {a b : ℕ} (_hab_n : b ≤ n)
    (hD_out : ∀ u ∈ D, u.1 ≤ a ∨ b ≤ u.1) (hI_out : ∀ u ∈ I, u.1 ≤ a ∨ b ≤ u.1)
    (γ : Fin (n - k) ↪o Fin n) (hrStart : rStart + L < n - k)
    (hγ_bd : ∀ (t : ℕ) (_ht : t ≤ L), a + d ≤ (γ ⟨rStart + t, by omega⟩).1 ∧
      (γ ⟨rStart + t, by omega⟩).1 < b - d)
    (hγ_step : ∀ (t : ℕ) (_ht : t ≤ L),
      (γ ⟨rStart + t, by omega⟩).1 = (γ ⟨rStart, by omega⟩).1 + t) :
    ∃ p : Fin n,
      a + (d - k) ≤ p.1 ∧ p.1 < b - (d - k) ∧ p.1 + L < b - (d - k) ∧
      p.1 = #(Iᶜ.filter fun s ↦ s < γ ⟨rStart, by omega⟩) + #(D.filter fun s ↦ s < p) ∧
      (γ ⟨rStart, by omega⟩).1 =
        #(Iᶜ.filter fun s ↦ s < γ ⟨rStart, by omega⟩) +
          #(I.filter fun s ↦ s < γ ⟨rStart, by omega⟩) ∧
      ∀ (t : ℕ) (_ht : t < L), ∃ hp : p.1 + t < n,
        reconWord hk_le x D I hD hI fill (γ ⟨rStart + t, by omega⟩) = x ⟨p.1 + t, hp⟩ := by
  have hfil_eq : ∀ (S : Finset (Fin n)), (∀ u ∈ S, u.1 ≤ a ∨ b ≤ u.1) →
      ∀ u₁ u₂ : Fin n, a < u₁.1 → u₁ ≤ u₂ → u₂.1 < b →
        #(S.filter fun s ↦ s < u₂) = #(S.filter fun s ↦ s < u₁) := fun S hS u₁ u₂ hu₁ hle hu₂ ↦ by
    congr 1; ext s; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hs, hsu⟩; refine ⟨hs, Fin.lt_def.mpr ?_⟩
      rcases hS s hs with hs_le | hs_ge
      · exact lt_of_le_of_lt hs_le hu₁
      · exact absurd (lt_of_lt_of_le (Fin.lt_def.mp hsu) (le_trans hu₂.le hs_ge)) (lt_irrefl _)
    · rintro ⟨hs, hsu⟩; exact ⟨hs, lt_of_lt_of_le hsu hle⟩
  have hr₀_not_I : γ ⟨rStart, by omega⟩ ∉ I := fun hmem ↦ by
    have hbd0 := hγ_bd 0 (Nat.zero_le L)
    simp only [Nat.add_zero] at hbd0
    rcases hI_out _ hmem with hle | hge <;> omega
  have hs₀ := reconSrc_step hk_le x D I hD hI fill hr₀_not_I
  let p : Fin n := Dᶜ.orderEmbOfFin hDc
    ⟨#(Iᶜ.filter fun s ↦ s < γ ⟨rStart, by omega⟩),
      (filter_lt_card_lt_of_mem (Finset.mem_compl.mpr hr₀_not_I)).trans_eq hIc⟩
  have hp1 : p.1 =
      #(Iᶜ.filter fun s ↦ s < γ ⟨rStart, by omega⟩) + #(D.filter fun s ↦ s < p) := hs₀.1
  have hγ0_val : (γ ⟨rStart, by omega⟩).1 =
      #(Iᶜ.filter fun s ↦ s < γ ⟨rStart, by omega⟩) +
        #(I.filter fun s ↦ s < γ ⟨rStart, by omega⟩) := hs₀.2.1
  have hDp_le : #(D.filter fun s ↦ s < p) ≤ k := hs₀.2.2.1
  have hI0_le : #(I.filter fun s ↦ s < γ ⟨rStart, by omega⟩) ≤ k := hs₀.2.2.2.1
  have hγ₀ := hγ_bd 0 (Nat.zero_le L)
  simp only [Nat.add_zero] at hγ₀
  have hγL := hγ_bd L le_rfl; have hstL := hγ_step L le_rfl
  have hp_lt_bd : p.1 < b - (d - k) := by omega
  have hp_ge_bd : a + (d - k) ≤ p.1 := by omega
  have hpL : p.1 + L < b - (d - k) := by omega
  refine ⟨p, hp_ge_bd, hp_lt_bd, hpL, hp1, hγ0_val, fun t ht ↦ ?_⟩
  have hrt_not_I : γ ⟨rStart + t, by omega⟩ ∉ I := fun hmem ↦ by
    have := hγ_bd t ht.le; rcases hI_out _ hmem with hle | hge <;> omega
  have hst := reconSrc_step hk_le x D I hD hI fill hrt_not_I
  let pt : Fin n := Dᶜ.orderEmbOfFin hDc
    ⟨#(Iᶜ.filter fun s ↦ s < γ ⟨rStart + t, by omega⟩),
      (filter_lt_card_lt_of_mem (Finset.mem_compl.mpr hrt_not_I)).trans_eq hIc⟩
  have hpt1 : pt.1 =
      #(Iᶜ.filter fun s ↦ s < γ ⟨rStart + t, by omega⟩) + #(D.filter fun s ↦ s < pt) := hst.1
  have hγt_val : (γ ⟨rStart + t, by omega⟩).1 =
      #(Iᶜ.filter fun s ↦ s < γ ⟨rStart + t, by omega⟩) +
        #(I.filter fun s ↦ s < γ ⟨rStart + t, by omega⟩) := hst.2.1
  have hDpt_le : #(D.filter fun s ↦ s < pt) ≤ k := hst.2.2.1
  have hIt_le : #(I.filter fun s ↦ s < γ ⟨rStart + t, by omega⟩) ≤ k := hst.2.2.2.1
  have hγt := hγ_bd t ht.le
  have hpt_bd : a + (d - k) ≤ pt.1 ∧ pt.1 < b - (d - k) := by constructor <;> omega
  have hγ_le : γ ⟨rStart, by omega⟩ ≤ γ ⟨rStart + t, by omega⟩ :=
    γ.monotone (Fin.mk_le_mk.mpr (by omega))
  have hp_le : p ≤ pt := (Dᶜ.orderEmbOfFin hDc).monotone
    (Fin.mk_le_mk.mpr (Finset.card_le_card fun s hs ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hs).1, lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hγ_le⟩))
  have hfd := hfil_eq D hD_out p pt (by omega) hp_le (by omega)
  have hfi := hfil_eq I hI_out (γ ⟨rStart, by omega⟩) (γ ⟨rStart + t, by omega⟩)
    (by omega) hγ_le (by omega)
  have hst_t := hγ_step t ht.le
  have hpt_eq : pt.1 = p.1 + t := by omega
  refine ⟨by omega, ?_⟩
  rw [show (⟨p.1 + t, by omega⟩ : Fin n) = pt from Fin.ext hpt_eq.symm]
  exact hst.2.2.2.2

private lemma chunkGap_contradiction {n k L : ℕ} (hk : 2 ≤ k) (hL_pos : 1 ≤ L)
    {M : ℕ} (hM_eq : M = (2 * k + 1) * L + 12 * k) (_h2M : 2 * M ≤ n) (hk_le : k ≤ n)
    {x : Fin n → Bool} (hx_np : IsNonPeriodicWord n k L x)
    {D_y I_y D_z I_z : Finset (Fin n)}
    (hDy : #D_y = k) (hIy : #I_y = k) (hDz : #D_z = k) (hIz : #I_z = k)
    (hdisj_DI_y : Disjoint D_y I_y) (hdisj_D_yz : Disjoint D_y D_z)
    (hdisj_DI_yz : Disjoint D_y I_z) (hdisj_ID_yz : Disjoint I_y D_z)
    (hdisj_I_yz : Disjoint I_y I_z) (hdisj_DI_z : Disjoint D_z I_z)
    (hbdry : ∀ u ∈ D_y ∪ I_y ∪ D_z ∪ I_z, M ≤ u.1 ∧ u.1 + M ≤ n)
    (hsep : ∀ u ∈ D_y ∪ I_y ∪ D_z ∪ I_z, ∀ v ∈ D_y ∪ I_y ∪ D_z ∪ I_z,
      u ≠ v → M ≤ natDist u.1 v.1)
    (fill_y fill_z : Fin k → Bool) :
    ¬ (n - k ≤ List.lcsLength
      (List.ofFn (reconWord hk_le x D_y I_y hDy hIy fill_y))
      (List.ofFn (reconWord hk_le x D_z I_z hDz hIz fill_z))) := by
  intro hlcs
  let y := reconWord hk_le x D_y I_y hDy hIy fill_y
  let z := reconWord hk_le x D_z I_z hDz hIz fill_z
  have hDy_c : #(D_yᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hDy]
  have hIy_c : #(I_yᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hIy]
  have hDz_c : #(D_zᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hDz]
  have hIz_c : #(I_zᶜ) = n - k := by rw [Finset.card_compl, Fintype.card_fin, hIz]
  obtain ⟨w, hwy, hwz, hlen⟩ := List.exists_sublist_length_eq_lcsLength (List.ofFn y) (List.ofFn z)
  obtain ⟨α, hα⟩ := exists_orderEmbedding_of_sublist_ofFn (m := n - k) hwy (hlen ▸ hlcs)
  obtain ⟨β, hβ⟩ := exists_orderEmbedding_of_sublist_ofFn (m := n - k) hwz (hlen ▸ hlcs)
  have hαβ : ∀ r : Fin (n - k), y (α r) = z (β r) := fun r ↦ (hα r).trans (hβ r).symm
  let pot : Fin (n - k) → ℕ := fun r ↦ ((α r).1 - r.1) + ((β r).1 - r.1)
  have hpot_le : ∀ r : Fin (n - k), pot r ≤ 2 * k := fun r ↦ by
    have hba := strictMono_fin_bounds α.strictMono r
    have hbb := strictMono_fin_bounds β.strictMono r
    dsimp [pot]; omega
  have hpot_mono : ∀ r₁ r₂ : Fin (n - k), r₁ ≤ r₂ → pot r₁ ≤ pot r₂ := fun r₁ r₂ hr ↦
    Nat.add_le_add (strictMono_sub_mono α.strictMono hr) (strictMono_sub_mono β.strictMono hr)
  let E : Finset (Fin n) := D_y ∪ I_y ∪ D_z ∪ I_z
  have hE_card : #E = 4 * k := by
    dsimp [E]
    have h12 : #(D_y ∪ I_y) = 2 * k := by
      rw [Finset.card_union_of_disjoint hdisj_DI_y, hDy, hIy]; ring
    have hdisj_12_3 : Disjoint (D_y ∪ I_y) D_z :=
      Finset.disjoint_union_left.mpr ⟨hdisj_D_yz, hdisj_ID_yz⟩
    have hdisj_123_4 : Disjoint (D_y ∪ I_y ∪ D_z) I_z :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_DI_yz, hdisj_I_yz⟩,
        hdisj_DI_z⟩
    rw [Finset.card_union_of_disjoint hdisj_123_4, Finset.card_union_of_disjoint hdisj_12_3,
      h12, hDz, hIz]; ring
  let e : Fin (4 * k) ↪o Fin n := E.orderEmbOfFin hE_card
  let leftEnd : Fin (4 * k + 1) → ℕ := fun j ↦
    if h : j.1 = 0 then 0 else (e ⟨j.1 - 1, by omega⟩).1
  let rightEnd : Fin (4 * k + 1) → ℕ := fun j ↦
    if h : j.1 = 4 * k then n else (e ⟨j.1, by omega⟩).1
  have hgap : ∀ j : Fin (4 * k + 1), leftEnd j + M ≤ rightEnd j := fun j ↦ by
    dsimp only [leftEnd, rightEnd]
    split_ifs with h0 h4k h4k'
    · omega
    · have := (hbdry (e ⟨j.1, by omega⟩) (Finset.orderEmbOfFin_mem E hE_card _)).1; omega
    · exact (hbdry (e ⟨j.1 - 1, by omega⟩) (Finset.orderEmbOfFin_mem E hE_card _)).2
    · let u : Fin (4 * k) := ⟨j.1 - 1, by omega⟩
      let v : Fin (4 * k) := ⟨j.1, by omega⟩
      have huv : u.1 < v.1 := by dsimp [u, v]; omega
      have hlt : e u < e v := e.strictMono (Fin.mk_lt_mk.mpr huv)
      have hd : M ≤ natDist (e u).1 (e v).1 := hsep (e u) (Finset.orderEmbOfFin_mem E hE_card u)
        (e v) (Finset.orderEmbOfFin_mem E hE_card v) hlt.ne
      have hv : (e u).1 < (e v).1 := hlt
      change (e u).1 + M ≤ (e v).1
      dsimp [natDist] at hd; omega
  have hE_out : ∀ j : Fin (4 * k + 1), ∀ u ∈ E, u.1 ≤ leftEnd j ∨ rightEnd j ≤ u.1 := by
    intro j u hu
    have hu_range : u ∈ _root_.Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hu
    obtain ⟨m, rfl⟩ := hu_range
    dsimp [leftEnd, rightEnd]; split_ifs with h0 h4k
    · right; omega
    · right; exact e.monotone (Fin.mk_le_mk.mpr (by omega) : ⟨j.1, by omega⟩ ≤ m)
    · left; exact e.monotone (Fin.mk_le_mk.mpr (by omega) : m ≤ ⟨j.1 - 1, by omega⟩)
    · by_cases hm : m.1 < j.1
      · left; exact e.monotone (Fin.mk_le_mk.mpr (by omega) : m ≤ ⟨j.1 - 1, by omega⟩)
      · right; exact e.monotone (Fin.mk_le_mk.mpr (by omega) : ⟨j.1, by omega⟩ ≤ m)
  have hchunk : ∀ j : Fin (4 * k + 1), ∃ (r : Fin (n - k)) (p : Fin n),
      leftEnd j + 4 * k ≤ (α r).1 ∧ (α r).1 + 4 * k < rightEnd j ∧
      leftEnd j + 3 * k ≤ (β r).1 ∧ (β r).1 + 3 * k < rightEnd j ∧
      leftEnd j + 2 * k ≤ p.1 ∧ p.1 + 2 * k < rightEnd j ∧
      p.1 = #(I_yᶜ.filter fun t ↦ t < α r) + #(D_y.filter fun t ↦ t < p) ∧
      (α r).1 = #(I_yᶜ.filter fun t ↦ t < α r) + #(I_y.filter fun t ↦ t < α r) ∧
      p.1 = #(I_zᶜ.filter fun t ↦ t < β r) + #(D_z.filter fun t ↦ t < p) ∧
      (β r).1 = #(I_zᶜ.filter fun t ↦ t < β r) + #(I_z.filter fun t ↦ t < β r) := by
    intro j
    let a := leftEnd j
    let b := rightEnd j
    have hab : a + M ≤ b := hgap j
    let Rj : Finset (Fin (n - k)) :=
      Finset.univ.filter fun r ↦ a + 4 * k ≤ (α r).1 ∧ (α r).1 < b - 4 * k
    let Jfin : Finset (Fin n) :=
      Finset.univ.filter fun q : Fin n ↦ a + 4 * k ≤ q.1 ∧ q.1 < b - 4 * k
    have hb_le_n : b ≤ n := by
      dsimp [b, rightEnd]; split_ifs
      · exact le_rfl
      · exact (e _).isLt.le
    have hJfin_card : #Jfin = b - a - 8 * k := by
      have hc := card_filter_Ico_fin (n := n) (l := a + 4 * k) (r := b - 4 * k)
        (by omega) (by omega)
      dsimp [Jfin]; rw [hc]; omega
    have hJfin_sub : Jfin ⊆ Rj.image α ∪ (Finset.univ.image α)ᶜ := fun q hq ↦ by
      by_cases hq_im : q ∈ Finset.univ.image α
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hq_im
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hq_im)
    have hα_compl : #((Finset.univ.image α)ᶜ) = k := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ α.injective]; simp
      omega
    have hRj_ge : (2 * k + 1) * L + 3 * k ≤ #Rj := by
      have hc := (Finset.card_le_card hJfin_sub).trans (Finset.card_union_le _ _)
      have hi := Finset.card_image_le (s := Rj) (f := α)
      rw [hJfin_card, hα_compl] at hc; omega
    have hRj_ne : Rj.Nonempty := Finset.card_pos.mp (by omega)
    let r₀ := Rj.min' hRj_ne
    let rmax := Rj.max' hRj_ne
    have hr₀_mem : r₀ ∈ Rj := Finset.min'_mem Rj hRj_ne
    have hrmax_mem : rmax ∈ Rj := Finset.max'_mem Rj hRj_ne
    have hRj_span : Rj.card ≤ rmax.1 - r₀.1 + 1 := by
      have hsub_ic : Rj ⊆ Finset.univ.filter fun r : Fin (n - k) ↦ r₀.1 ≤ r.1 ∧ r.1 < rmax.1 + 1 :=
        fun r hr ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.min'_le Rj r hr, Nat.lt_succ_of_le (Finset.le_max' Rj r hr)⟩
      have hc := (Finset.card_le_card hsub_ic).trans_eq
        (card_filter_Ico_fin (Nat.le_succ_of_le (Finset.min'_le Rj rmax hrmax_mem)) rmax.isLt)
      omega
    have hr₀_top : r₀.1 + (2 * k + 1) * L < n - k := by have := hrmax_mem; have := rmax.isLt; omega
    have hmul_lt : ∀ m ≤ 2 * k + 1, r₀.1 + m * L < n - k := fun m hm ↦
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right L hm) _) hr₀_top
    have hflat_pt : ∃ i₀ : Fin (2 * k + 1),
        pot ⟨r₀.1 + i₀.1 * L, hmul_lt i₀.1 i₀.isLt.le⟩ =
          pot ⟨r₀.1 + (i₀.1 + 1) * L, hmul_lt (i₀.1 + 1) i₀.isLt⟩ := by
      by_contra! hne_step
      have hstep_ge : ∀ i : ℕ, (hi_le : i ≤ 2 * k + 1) →
          i ≤ pot ⟨r₀.1 + i * L, hmul_lt i hi_le⟩ := fun i ↦ by
        induction i with
        | zero => intro _; exact Nat.zero_le _
        | succ i ih =>
          intro hi_le
          have hih := ih (by omega)
          have hmono := hpot_mono ⟨r₀.1 + i * L, hmul_lt i (by omega)⟩
            ⟨r₀.1 + (i + 1) * L, hmul_lt (i + 1) hi_le⟩
            (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_succ i)) _))
          have hne_i : pot ⟨r₀.1 + i * L, hmul_lt i (by omega)⟩ ≠
              pot ⟨r₀.1 + (i + 1) * L, hmul_lt (i + 1) hi_le⟩ := hne_step ⟨i, by omega⟩
          omega
      have := hstep_ge (2 * k + 1) le_rfl
      have := hpot_le ⟨r₀.1 + (2 * k + 1) * L, hr₀_top⟩
      omega
    obtain ⟨i₀, hi₀_flat⟩ := hflat_pt
    let rStart := r₀.1 + i₀.1 * L
    have hrStart_in : ∀ u ≤ L, rStart + u ≤ rmax.1 := fun u hu ↦ by
      have hiL : i₀.1 * L + L ≤ (2 * k + 1) * L := by
        calc i₀.1 * L + L = (i₀.1 + 1) * L := by ring
          _ ≤ (2 * k + 1) * L := Nat.mul_le_mul_right L i₀.isLt
      dsimp [rStart]; omega
    have hrStart_lt : rStart + L < n - k := by have := hrStart_in L le_rfl; have := rmax.isLt; omega
    have hrStart_u : ∀ {u}, u ≤ L → rStart + u < n - k := fun hu ↦
      lt_of_le_of_lt (Nat.add_le_add_left hu _) hrStart_lt
    have hrStart_mem : ∀ u ≤ L, ∀ h : rStart + u < n - k, (⟨rStart + u, h⟩ : Fin (n - k)) ∈ Rj := by
      intro u hu h
      have hα₁ : (α r₀).1 ≤ (α ⟨rStart + u, h⟩).1 := α.monotone <| Fin.le_def.mpr <| by
        dsimp [rStart]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      have hα₂ : (α ⟨rStart + u, h⟩).1 ≤ (α rmax).1 :=
        α.monotone (Fin.mk_le_mk.mpr (hrStart_in u hu))
      have hm₁ := (Finset.mem_filter.mp hr₀_mem).2
      have hm₂ := (Finset.mem_filter.mp hrmax_mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hstep_αβ : ∀ (u : ℕ) (hu : u ≤ L),
        (α ⟨rStart + u, hrStart_u hu⟩).1 = (α ⟨rStart, hrStart_u (Nat.zero_le L)⟩).1 + u ∧
        (β ⟨rStart + u, hrStart_u hu⟩).1 = (β ⟨rStart, hrStart_u (Nat.zero_le L)⟩).1 + u :=
      fun u ↦ by
      induction u with
      | zero => intro _; simp
      | succ u ih =>
        intro hu
        obtain ⟨ihα, ihβ⟩ := ih (by omega)
        let q0 : Fin (n - k) := ⟨rStart, hrStart_u (Nat.zero_le L)⟩
        let qL : Fin (n - k) := ⟨r₀.1 + (i₀.1 + 1) * L, hmul_lt _ i₀.isLt⟩
        let qu : Fin (n - k) := ⟨rStart + u, hrStart_u (by omega)⟩
        let qu1 : Fin (n - k) := ⟨rStart + u + 1, hrStart_u hu⟩
        have h2 : rStart + (u + 1) ≤ r₀.1 + (i₀.1 + 1) * L := by
          dsimp [rStart]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hpot_flat : pot q0 = pot qL := hi₀_flat
        have hpot1 := hpot_mono q0 qu (Fin.mk_le_mk.mpr (by omega))
        have hpot2 := hpot_mono qu qu1 (Fin.mk_le_mk.mpr (by omega))
        have hpot3 := hpot_mono qu1 qL (Fin.mk_le_mk.mpr h2)
        have hltα : (α qu).1 < (α qu1).1 := α.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hltβ : (β qu).1 < (β qu1).1 := β.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hbαu := (strictMono_fin_bounds α.strictMono qu).1
        have hbαu1 := (strictMono_fin_bounds α.strictMono qu1).1
        have hbβu := (strictMono_fin_bounds β.strictMono qu).1
        have hbβu1 := (strictMono_fin_bounds β.strictMono qu1).1
        have hqu1 : qu1.1 = qu.1 + 1 := rfl; have hαu : (α qu).1 = (α q0).1 + u := ihα
        have hβu : (β qu).1 = (β q0).1 + u := ihβ
        change (α qu1).1 = (α q0).1 + (u + 1) ∧ (β qu1).1 = (β q0).1 + (u + 1)
        dsimp [pot] at hpot_flat hpot1 hpot2 hpot3; omega
    have hα_bd : ∀ (t : ℕ) (ht : t ≤ L), a + 4 * k ≤ (α ⟨rStart + t, hrStart_u ht⟩).1 ∧
        (α ⟨rStart + t, hrStart_u ht⟩).1 < b - 4 * k := fun t ht ↦
      (Finset.mem_filter.mp (hrStart_mem t ht (hrStart_u ht))).2
    have hβ_bd : ∀ (t : ℕ) (ht : t ≤ L), a + 3 * k ≤ (β ⟨rStart + t, hrStart_u ht⟩).1 ∧
        (β ⟨rStart + t, hrStart_u ht⟩).1 < b - 3 * k := fun t ht ↦ by
      have ha := hα_bd t ht
      have hba := strictMono_fin_bounds α.strictMono ⟨rStart + t, hrStart_u ht⟩
      have hbb := strictMono_fin_bounds β.strictMono ⟨rStart + t, hrStart_u ht⟩
      omega
    obtain ⟨p, hp_ge, hp_lt, hpL, hp_val, hα_val, hpy⟩ := recon_anchor_shift hk hk_le hL_pos
      (by omega : 3 * k ≤ 4 * k) x hDy hIy hDy_c hIy_c fill_y hb_le_n
      (fun u hu ↦ hE_out j u (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hu))))
      (fun u hu ↦ hE_out j u (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hu))))
      α hrStart_lt hα_bd (fun t ht ↦ (hstep_αβ t ht).1)
    obtain ⟨q, hq_ge, hq_lt, hqL, hq_val, hβ_val, hqz⟩ := recon_anchor_shift hk hk_le hL_pos
      le_rfl x hDz hIz hDz_c hIz_c fill_z hb_le_n
      (fun u hu ↦ hE_out j u (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
      (fun u hu ↦ hE_out j u (Finset.mem_union_right _ hu))
      β hrStart_lt hβ_bd (fun t ht ↦ (hstep_αβ t ht).2)
    let rj : Fin (n - k) := ⟨rStart, by omega⟩
    change p.1 = #(I_yᶜ.filter fun s ↦ s < α rj) + #(D_y.filter fun s ↦ s < p) at hp_val
    change (α rj).1 = #(I_yᶜ.filter fun s ↦ s < α rj) + #(I_y.filter fun s ↦ s < α rj) at hα_val
    change q.1 = #(I_zᶜ.filter fun s ↦ s < β rj) + #(D_z.filter fun s ↦ s < q) at hq_val
    change (β rj).1 = #(I_zᶜ.filter fun s ↦ s < β rj) + #(I_z.filter fun s ↦ s < β rj) at hβ_val
    have hαj := hα_bd 0 (Nat.zero_le L); have hβj := hβ_bd 0 (Nat.zero_le L)
    have hD_y_le : #(D_y.filter fun s ↦ s < p) ≤ k := (Finset.card_filter_le _ _).trans hDy.le
    have hI_y_le : #(I_y.filter fun s ↦ s < α rj) ≤ k := (Finset.card_filter_le _ _).trans hIy.le
    have hD_z_le : #(D_z.filter fun s ↦ s < q) ≤ k := (Finset.card_filter_le _ _).trans hDz.le
    have hI_z_le : #(I_z.filter fun s ↦ s < β rj) ≤ k := (Finset.card_filter_le _ _).trans hIz.le
    have hba := strictMono_fin_bounds α.strictMono rj
    have hbb := strictMono_fin_bounds β.strictMono rj
    have hpy_bd : p.1 ≤ (α rj).1 + k ∧ (α rj).1 ≤ p.1 + k := by omega
    have hqz_bd : q.1 ≤ (β rj).1 + k ∧ (β rj).1 ≤ q.1 + k := by omega
    have hpq_diff : natDist p.1 q.1 ≤ 3 * k := by dsimp [natDist]; omega
    have hmatch : ∀ t < L, ∃ h1 : p.1 + t < n, ∃ h2 : q.1 + t < n,
        x ⟨p.1 + t, h1⟩ = x ⟨q.1 + t, h2⟩ := fun t ht ↦ by
      obtain ⟨hp1, hpy_eq⟩ := hpy t ht
      obtain ⟨hq2, hqz_eq⟩ := hqz t ht
      exact ⟨hp1, hq2, hpy_eq.symm.trans ((hαβ ⟨rStart + t, by omega⟩).trans hqz_eq)⟩
    have hpq_eq : p = q := by
      rcases le_total p.1 q.1 with hpq | hqp
      · by_cases hs0 : q.1 - p.1 = 0
        · exact Fin.ext (by omega)
        · obtain ⟨t, htL, h1, h2, hneq⟩ := hx_np p.1 (q.1 - p.1) (by omega)
            (by dsimp [natDist] at hpq_diff; omega) (by omega)
          obtain ⟨_, h2', heq⟩ := hmatch t htL
          exact absurd heq (by rwa [show (⟨p.1 + t + (q.1 - p.1), h2⟩ : Fin n) = ⟨q.1 + t, h2'⟩ from
            Fin.ext (by dsimp; omega)] at hneq)
      · by_cases hs0 : p.1 - q.1 = 0
        · exact Fin.ext (by omega)
        · obtain ⟨t, htL, h1, h2, hneq⟩ := hx_np q.1 (p.1 - q.1) (by omega)
            (by dsimp [natDist] at hpq_diff; omega) (by omega)
          obtain ⟨h1', _, heq⟩ := hmatch t htL
          exact absurd heq.symm (by rwa [show (⟨q.1 + t + (p.1 - q.1), h2⟩ : Fin n) = ⟨p.1 + t, h1'⟩
            from Fin.ext (by dsimp; omega)] at hneq)
    rw [hpq_eq] at hp_val hp_ge hp_lt
    change a + 4 * k ≤ (α rj).1 ∧ (α rj).1 < b - 4 * k at hαj
    change a + 3 * k ≤ (β rj).1 ∧ (β rj).1 < b - 3 * k at hβj
    dsimp [a, b] at hαj hβj hq_ge hq_lt ⊢
    exact ⟨rj, q, hαj.1, by omega, hβj.1, by omega, by omega, by omega,
      hp_val, hα_val, hq_val, hβ_val⟩
  choose r_seq p_seq hr_seq using hchunk
  have hstep_pot : ∀ j : Fin (4 * k), pot (r_seq j.castSucc) + 1 ≤ pot (r_seq j.succ) := fun j ↦ by
    let j0 := j.castSucc; let j1 := j.succ
    obtain ⟨h0α1, h0α2, h0β1, h0β2, h0p1, h0p2, h0py, h0ay, h0pz, h0bz⟩ := hr_seq j0
    obtain ⟨h1α1, h1α2, h1β1, h1β2, h1p1, h1p2, h1py, h1ay, h1pz, h1bz⟩ := hr_seq j1
    have hbend : rightEnd j0 = (e j).1 ∧ leftEnd j1 = (e j).1 := by
      dsimp only [j0, j1, leftEnd, rightEnd]
      split_ifs <;> (dsimp [j0, j1] at *; omega)
    let ej : Fin n := e j
    have hej_E : ej ∈ E := Finset.orderEmbOfFin_mem E hE_card j
    have hsub_pt : ∀ f0 f1 : Fin n, leftEnd j0 < f0.1 → f1.1 < rightEnd j1 →
        ∀ u ∈ E, f0 ≤ u → u < f1 → u = ej := fun f0 f1 hf0 hf1 u hu h1u h2u ↦ by
      rcases hE_out j0 u hu with hla | hrb
      · exfalso; exact not_le_of_gt (lt_of_lt_of_le hf0 (Fin.le_def.mp h1u)) hla
      · rcases hE_out j1 u hu with hlb | hra
        · exact Fin.ext (by omega)
        · exfalso; exact not_le_of_gt (lt_trans (Fin.lt_def.mp h2u) hf1) hra
    have hDy_step := filter_Ico_card_eq_ite_of_subset_singleton D_y (Fin.le_def.mpr (by omega))
      (fun u hu ↦ hsub_pt (p_seq j0) (p_seq j1) (by omega) (by omega) u
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu))))
      (Fin.le_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    have hIy_step := filter_Ico_card_eq_ite_of_subset_singleton I_y (Fin.le_def.mpr (by omega))
      (fun u hu ↦ hsub_pt (α (r_seq j0)) (α (r_seq j1)) (by omega) (by omega) u
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu))))
      (Fin.le_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    have hDz_step := filter_Ico_card_eq_ite_of_subset_singleton D_z (Fin.le_def.mpr (by omega))
      (fun u hu ↦ hsub_pt (p_seq j0) (p_seq j1) (by omega) (by omega) u
        (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
      (Fin.le_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    have hIz_step := filter_Ico_card_eq_ite_of_subset_singleton I_z (Fin.le_def.mpr (by omega))
      (fun u hu ↦ hsub_pt (β (r_seq j0)) (β (r_seq j1)) (by omega) (by omega) u
        (Finset.mem_union_right _ hu))
      (Fin.le_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    have hr01 : r_seq j0 ≤ r_seq j1 := (α.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))).le
    have hr01_val : (r_seq j0).1 ≤ (r_seq j1).1 := hr01
    have hp01 : (p_seq j0).1 ≤ (p_seq j1).1 := by omega
    have hα01 : (α (r_seq j0)).1 ≤ (α (r_seq j1)).1 := by omega
    have hβ01 : (β (r_seq j0)).1 ≤ (β (r_seq j1)).1 := by omega
    have hα_sub := strictMono_sub_mono α.strictMono hr01
    have hβ_sub := strictMono_sub_mono β.strictMono hr01
    have hα0 := (strictMono_fin_bounds α.strictMono (r_seq j0)).1
    have hα1 := (strictMono_fin_bounds α.strictMono (r_seq j1)).1
    have hβ0 := (strictMono_fin_bounds β.strictMono (r_seq j0)).1
    have hβ1 := (strictMono_fin_bounds β.strictMono (r_seq j1)).1
    have hy_lin : (p_seq j1).1 + (α (r_seq j0)).1 +
        #(I_y.filter fun j ↦ j < α (r_seq j1)) + #(D_y.filter fun j ↦ j < p_seq j0) =
        (p_seq j0).1 + (α (r_seq j1)).1 +
          #(I_y.filter fun j ↦ j < α (r_seq j0)) + #(D_y.filter fun j ↦ j < p_seq j1) := by
      omega
    have hz_lin : (p_seq j1).1 + (β (r_seq j0)).1 +
        #(I_z.filter fun j ↦ j < β (r_seq j1)) + #(D_z.filter fun j ↦ j < p_seq j0) =
        (p_seq j0).1 + (β (r_seq j1)).1 +
          #(I_z.filter fun j ↦ j < β (r_seq j0)) + #(D_z.filter fun j ↦ j < p_seq j1) := by
      omega
    change pot (r_seq j0) + 1 ≤ pot (r_seq j1)
    dsimp [pot]; simp only [E, Finset.mem_union] at hej_E
    rcases hej_E with ((hdy | hiy) | hdz) | hiz
    · simp only [hdy, Finset.disjoint_left.mp hdisj_DI_y hdy,
        Finset.disjoint_left.mp hdisj_D_yz hdy, Finset.disjoint_left.mp hdisj_DI_yz hdy,
        ↓reduceIte] at hDy_step hIy_step hDz_step hIz_step
      omega
    · simp only [Finset.disjoint_right.mp hdisj_DI_y hiy, hiy,
        Finset.disjoint_left.mp hdisj_ID_yz hiy, Finset.disjoint_left.mp hdisj_I_yz hiy,
        ↓reduceIte] at hDy_step hIy_step hDz_step hIz_step
      omega
    · simp only [Finset.disjoint_right.mp hdisj_D_yz hdz,
        Finset.disjoint_right.mp hdisj_ID_yz hdz, hdz, Finset.disjoint_left.mp hdisj_DI_z hdz,
        ↓reduceIte] at hDy_step hIy_step hDz_step hIz_step
      omega
    · simp only [Finset.disjoint_right.mp hdisj_DI_yz hiz,
        Finset.disjoint_right.mp hdisj_I_yz hiz, Finset.disjoint_right.mp hdisj_DI_z hiz, hiz,
        ↓reduceIte] at hDy_step hIy_step hDz_step hIz_step
      omega
  have hwalk : ∀ m : ℕ, (hm : m ≤ 4 * k) → m ≤ pot (r_seq ⟨m, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      exact le_trans (Nat.succ_le_succ (ih (by omega))) (hstep_pot ⟨m, by omega⟩)
  have h4k := hwalk (4 * k) le_rfl
  have h2k := hpot_le (r_seq ⟨4 * k, by omega⟩)
  omega

private lemma card_powersetCard_mem_le {n k : ℕ} (_hk : 1 ≤ k) (_hn : 1 ≤ n) (u : Fin n) :
    #(((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S ↦ u ∈ S) ≤ n ^ (k - 1) := by
  let f : Finset (Fin n) → Finset (Fin n) := fun S ↦ S.erase u
  have himg : (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S ↦ u ∈ S).image f ⊆
      (Finset.univ : Finset (Fin n)).powersetCard (k - 1) := fun _ hT ↦ by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
  have hinj : _root_.Set.InjOn f ((((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun S ↦ u ∈ S) : _root_.Set (Finset (Fin n))) := fun S₁ hS₁ S₂ hS₂ hfeq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
    calc S₁ = insert u (f S₁) := (Finset.insert_erase hS₁.2).symm
      _ = insert u (f S₂) := by rw [hfeq]
      _ = S₂ := Finset.insert_erase hS₂.2
  calc #(((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S ↦ u ∈ S)
      = #((((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S ↦ u ∈ S).image f) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #((Finset.univ : Finset (Fin n)).powersetCard (k - 1)) := Finset.card_le_card himg
    _ = n.choose (k - 1) := by simp
    _ ≤ n ^ (k - 1) := Nat.choose_le_pow n (k - 1)

private lemma card_powersetCard_pair_le {n k : ℕ} (hk : 2 ≤ k) (_hn : 1 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    #(((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S ↦ u ∈ S ∧ v ∈ S) ≤
      n ^ (k - 2) := by
  let f : Finset (Fin n) → Finset (Fin n) := fun S ↦ (S.erase u).erase v
  have himg : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun S ↦ u ∈ S ∧ v ∈ S).image f ⊆ (Finset.univ : Finset (Fin n)).powersetCard (k - 2) := by
    intro T hT; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩),
      Finset.card_erase_of_mem hS.2.1, hS.1.2]; omega
  have hinj : _root_.Set.InjOn f ((((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun S ↦ u ∈ S ∧ v ∈ S) : _root_.Set (Finset (Fin n))) := fun S₁ hS₁ S₂ hS₂ hfeq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
    have hv₁ : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
    have hv₂ : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
    calc S₁ = insert u (insert v (f S₁)) := by
          rw [Finset.insert_erase hv₁, Finset.insert_erase hS₁.2.1]
      _ = insert u (insert v (f S₂)) := by rw [hfeq]
      _ = S₂ := by rw [Finset.insert_erase hv₂, Finset.insert_erase hS₂.2.1]
  calc #(((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S ↦ u ∈ S ∧ v ∈ S)
      = #((((Finset.univ : Finset (Fin n)).powersetCard k).filter
          fun S ↦ u ∈ S ∧ v ∈ S).image f) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #((Finset.univ : Finset (Fin n)).powersetCard (k - 2)) := Finset.card_le_card himg
    _ = n.choose (k - 2) := by simp
    _ ≤ n ^ (k - 2) := Nat.choose_le_pow n (k - 2)

private lemma card_fin4_compl2 (r₁ r₂ : Fin 4) (h : r₁ ≠ r₂) :
    Fintype.card {i : Fin 4 // i ≠ r₁ ∧ i ≠ r₂} = 2 := by
  fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl h | decide

private lemma card_badQuads_le {n k M : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let P := (Finset.univ : Finset (Fin n)).powersetCard k
    let Q := {A : Finset (Fin n) // A ∈ P}
    let _ := Classical.decPred fun S : Fin 4 → Q ↦
      ¬ ((∀ r u, u ∈ (S r).1 → M ≤ u.1 ∧ u.1 + M ≤ n) ∧
         (∀ r₁ r₂ u v, u ∈ (S r₁).1 → v ∈ (S r₂).1 →
           (r₁ ≠ r₂ ∨ u ≠ v) → M ≤ natDist u.1 v.1))
    #(Finset.univ.filter fun S : Fin 4 → Q ↦
      ¬ ((∀ r u, u ∈ (S r).1 → M ≤ u.1 ∧ u.1 + M ≤ n) ∧
         (∀ r₁ r₂ u v, u ∈ (S r₁).1 → v ∈ (S r₂).1 →
           (r₁ ≠ r₂ ∨ u ≠ v) → M ≤ natDist u.1 v.1))) ≤
      48 * M * n ^ (4 * k - 1) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard k; let Q := {A : Finset (Fin n) // A ∈ P}
  have hQ_le : Fintype.card Q ≤ n ^ k := by
    rw [Fintype.card_coe]
    simp only [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow n k
  let BdrySet : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.1 < M ∨ n - M ≤ u.1
  have hBdrySet : #BdrySet ≤ 2 * M := by
    let B1 : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 0 ≤ u.1 ∧ u.1 < min M n
    let B2 : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ n - M ≤ u.1 ∧ u.1 < n
    have hB1 : #B1 ≤ M := by
      rw [show #B1 = min M n - 0 from card_filter_Ico_fin (Nat.zero_le _) (Nat.min_le_right _ _)]
      omega
    have hB2 : #B2 ≤ M := by
      rw [show #B2 = n - (n - M) from card_filter_Ico_fin (Nat.sub_le n M) le_rfl]; omega
    have hsub : BdrySet ⊆ B1 ∪ B2 := fun u hu ↦ by
      have := u.isLt
      rcases (Finset.mem_filter.mp hu).2 with h1 | h2
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, this⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (by omega))
  let closeBall : Fin n → Finset (Fin n) := fun a ↦
    Finset.univ.filter fun b : Fin n ↦ natDist a.1 b.1 < M
  have hcloseBall : ∀ a : Fin n, #(closeBall a) ≤ 2 * M := fun a ↦ by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have : closeBall a = ∅ := by ext b; simp [closeBall]
      simp [this]
    · let lo := if M ≤ a.1 then a.1 + 1 - M else 0
      let hi := min (a.1 + M) n
      have ha_lt := a.isLt
      have hsub : closeBall a ⊆ Finset.univ.filter fun b : Fin n ↦ lo ≤ b.1 ∧ b.1 < hi := by
        intro b hb
        have hd := (Finset.mem_filter.mp hb).2
        have hb_lt := b.isLt
        dsimp [natDist] at hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp [lo]; split_ifs <;> omega
        · dsimp [hi]; omega
      have hlo_hi : lo ≤ hi := by dsimp [lo, hi]; split_ifs <;> omega
      have hhi_n : hi ≤ n := Nat.min_le_right _ _
      have hcard := (Finset.card_le_card hsub).trans_eq (card_filter_Ico_fin hlo_hi hhi_n)
      dsimp [lo, hi] at hcard; split_ifs at hcard <;> omega
  have hfiberSingle : ∀ (p : Finset (Fin n) → Prop) [DecidablePred p] (b e : ℕ),
      #(P.filter p) ≤ n ^ b → b + k * 3 = e →
      ∀ r : Fin 4, #(Finset.univ.filter fun S : Fin 4 → Q ↦ p (S r).1) ≤ n ^ e :=
    fun p _ b e hp hbe r ↦ by
      let F := Finset.univ.filter fun S : Fin 4 → Q ↦ p (S r).1
      let Pm := P.filter p
      let C := {A : Finset (Fin n) // A ∈ Pm} × (Fin 3 → Q)
      let φ : {S : Fin 4 → Q // S ∈ F} → C := fun S ↦
        (⟨(S.1 r).1, Finset.mem_filter.mpr ⟨(S.1 r).2, (Finset.mem_filter.mp S.2).2⟩⟩,
          fun i ↦ S.1 (r.succAbove i))
      have hinj : Function.Injective φ := fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ hφ ↦ by
        refine Subtype.ext (funext fun i ↦ ?_)
        by_cases hir : i = r
        · subst hir; exact Subtype.ext (congrArg (fun x : C ↦ x.1.1) hφ)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir; exact congrFun (congrArg Prod.snd hφ) j
      have hcard := Fintype.card_le_of_injective φ hinj
      rw [Fintype.card_coe] at hcard
      have hPm : Fintype.card {A : Finset (Fin n) // A ∈ Pm} = #(P.filter p) := by
        dsimp [Pm]; convert Fintype.card_coe (P.filter p)
      calc #F ≤ Fintype.card C := hcard
        _ = #(P.filter p) * (Fintype.card Q) ^ 3 := by
          simp [C, Fintype.card_prod, Fintype.card_fin, hPm]
        _ ≤ n ^ b * (n ^ k) ^ 3 := Nat.mul_le_mul hp (Nat.pow_le_pow_left hQ_le 3)
        _ = n ^ e := by rw [← pow_mul, ← pow_add, hbe]
  let fiberBdry : Fin 4 → Fin n → Finset (Fin 4 → Q) := fun r u ↦
    Finset.univ.filter fun S : Fin 4 → Q ↦ u ∈ (S r).1
  have hfiberBdry : ∀ r u, #(fiberBdry r u) ≤ n ^ (4 * k - 1) := fun r u ↦
    hfiberSingle (fun A ↦ u ∈ A) (k - 1) (4 * k - 1)
      (card_powersetCard_mem_le (by omega) hn u) (by omega) r
  let fiberSame : Fin 4 → Fin n × Fin n → Finset (Fin 4 → Q) := fun r ab ↦
    Finset.univ.filter fun S : Fin 4 → Q ↦ ab.1 ∈ (S r).1 ∧ ab.2 ∈ (S r).1
  have hfiberSame : ∀ r ab, ab.1 ≠ ab.2 → #(fiberSame r ab) ≤ n ^ (4 * k - 2) := fun r ab hne ↦
    hfiberSingle (fun A ↦ ab.1 ∈ A ∧ ab.2 ∈ A) (k - 2) (4 * k - 2)
      (card_powersetCard_pair_le hk hn hne) (by omega) r
  let fiberDiff : Fin 4 → Fin 4 → Fin n × Fin n → Finset (Fin 4 → Q) := fun r₁ r₂ ab ↦
    Finset.univ.filter fun S : Fin 4 → Q ↦ ab.1 ∈ (S r₁).1 ∧ ab.2 ∈ (S r₂).1
  have hfiberDiff : ∀ r₁ r₂ ab, r₁ ≠ r₂ → #(fiberDiff r₁ r₂ ab) ≤ n ^ (4 * k - 2) :=
    fun r₁ r₂ ab hne ↦ by
    let Pa := P.filter fun A ↦ ab.1 ∈ A
    let Pb := P.filter fun A ↦ ab.2 ∈ A
    let e := Fintype.equivFinOfCardEq (card_fin4_compl2 r₁ r₂ hne)
    let C := {A : Finset (Fin n) // A ∈ Pa} × {B : Finset (Fin n) // B ∈ Pb} × (Fin 2 → Q)
    have hPa : Fintype.card {A : Finset (Fin n) // A ∈ Pa} ≤ n ^ (k - 1) := by
      rw [Fintype.card_coe]; exact card_powersetCard_mem_le (by omega) hn ab.1
    have hPb : Fintype.card {B : Finset (Fin n) // B ∈ Pb} ≤ n ^ (k - 1) := by
      rw [Fintype.card_coe]; exact card_powersetCard_mem_le (by omega) hn ab.2
    let φ : {S : Fin 4 → Q // S ∈ fiberDiff r₁ r₂ ab} → C := fun S ↦
      (⟨(S.1 r₁).1, Finset.mem_filter.mpr ⟨(S.1 r₁).2, (Finset.mem_filter.mp S.2).2.1⟩⟩,
       ⟨(S.1 r₂).1, Finset.mem_filter.mpr ⟨(S.1 r₂).2, (Finset.mem_filter.mp S.2).2.2⟩⟩,
       fun t ↦ S.1 (e.symm t).1)
    have hinj : Function.Injective φ := fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ hφ ↦ by
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi1 : i = r₁
      · subst hi1; exact Subtype.ext (congrArg (fun p : C ↦ p.1.1) hφ)
      · by_cases hi2 : i = r₂
        · subst hi2; exact Subtype.ext (congrArg (fun p : C ↦ p.2.1.1) hφ)
        · simpa [φ] using congrFun (congrArg (fun p : C ↦ p.2.2) hφ) (e ⟨i, hi1, hi2⟩)
    have hcard := Fintype.card_le_of_injective φ hinj
    rw [Fintype.card_coe] at hcard
    calc #(fiberDiff r₁ r₂ ab) ≤ Fintype.card C := hcard
      _ = Fintype.card {A : Finset (Fin n) // A ∈ Pa} *
          (Fintype.card {B : Finset (Fin n) // B ∈ Pb} * (Fintype.card Q) ^ 2) := by
        simp [C, Fintype.card_prod, Fintype.card_fin]
      _ ≤ n ^ (k - 1) * (n ^ (k - 1) * (n ^ k) ^ 2) :=
        Nat.mul_le_mul hPa (Nat.mul_le_mul hPb (Nat.pow_le_pow_left hQ_le 2))
      _ = n ^ (4 * k - 2) := by
        rw [← pow_mul, ← pow_add, ← pow_add, show k - 1 + (k - 1 + k * 2) = 4 * k - 2 by omega]
  let closePairs : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun a ↦ (closeBall a).map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hclosePairs : #closePairs ≤ n * (2 * M) := by
    calc #closePairs ≤ ∑ a : Fin n, #((closeBall a).map _) := Finset.card_biUnion_le
      _ = ∑ a : Fin n, #(closeBall a) := Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
      _ ≤ ∑ _a : Fin n, (2 * M) := Finset.sum_le_sum fun a _ ↦ hcloseBall a
      _ = n * (2 * M) := by simp
  let badBdry := (Finset.univ : Finset (Fin 4)).biUnion fun r ↦ BdrySet.biUnion (fiberBdry r)
  let badSame := (Finset.univ : Finset (Fin 4)).biUnion fun r ↦
    (closePairs.filter fun ab ↦ ab.1 ≠ ab.2).biUnion (fiberSame r)
  let badDiff := ((Finset.univ : Finset (Fin 4)).product Finset.univ |>.filter
    fun rr ↦ rr.1 ≠ rr.2).biUnion fun rr ↦ closePairs.biUnion (fiberDiff rr.1 rr.2)
  have hsub : (Finset.univ.filter fun S : Fin 4 → Q ↦
      ¬ ((∀ r u, u ∈ (S r).1 → M ≤ u.1 ∧ u.1 + M ≤ n) ∧
         (∀ r₁ r₂ u v, u ∈ (S r₁).1 → v ∈ (S r₂).1 →
           (r₁ ≠ r₂ ∨ u ≠ v) → M ≤ natDist u.1 v.1))) ⊆ badBdry ∪ badSame ∪ badDiff := by
    intro S hS; have hnot := (Finset.mem_filter.mp hS).2
    by_cases h1 : ∀ r u, u ∈ (S r).1 → M ≤ u.1 ∧ u.1 + M ≤ n
    · push Not at hnot
      obtain ⟨r₁, r₂, u, v, hu, hv, hne, hdist⟩ := hnot h1
      have huv_cl : (u, v) ∈ closePairs := Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩, rfl⟩⟩
      by_cases hrr : r₁ = r₂
      · subst hrr
        have huv_ne : u ≠ v := hne.resolve_left fun h ↦ h rfl
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨r₁, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(u, v),
            Finset.mem_filter.mpr ⟨huv_cl, huv_ne⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(r₁, r₂),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hrr⟩,
          Finset.mem_biUnion.mpr ⟨(u, v), huv_cl,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩⟩⟩)
    · push Not at h1; obtain ⟨r, u, hu, hbu⟩ := h1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩⟩))
  have hbadBdry : #badBdry ≤ 8 * M * n ^ (4 * k - 1) := by
    calc #badBdry ≤ ∑ r : Fin 4, ∑ u ∈ BdrySet, #(fiberBdry r u) :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ _r : Fin 4, ∑ _u ∈ BdrySet, n ^ (4 * k - 1) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u _ ↦ hfiberBdry r u
      _ = 4 * (#BdrySet * n ^ (4 * k - 1)) := by simp
      _ ≤ 4 * ((2 * M) * n ^ (4 * k - 1)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hBdrySet)
      _ = 8 * M * n ^ (4 * k - 1) := by ring
  have hpow_shift : n * n ^ (4 * k - 2) = n ^ (4 * k - 1) := by
    rw [mul_comm, ← pow_succ, show 4 * k - 2 + 1 = 4 * k - 1 by omega]
  have hbadSame : #badSame ≤ 8 * M * n ^ (4 * k - 1) := by
    calc #badSame ≤ ∑ r : Fin 4, ∑ ab ∈ closePairs.filter (fun p ↦ p.1 ≠ p.2), #(fiberSame r ab) :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ _r : Fin 4, ∑ _ab ∈ closePairs.filter (fun p ↦ p.1 ≠ p.2), n ^ (4 * k - 2) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun ab hab ↦
            hfiberSame r ab (Finset.mem_filter.mp hab).2
      _ ≤ 4 * (#closePairs * n ^ (4 * k - 2)) := by
          simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
      _ ≤ 4 * ((n * (2 * M)) * n ^ (4 * k - 2)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hclosePairs)
      _ = 8 * M * (n * n ^ (4 * k - 2)) := by ring
      _ = 8 * M * n ^ (4 * k - 1) := by rw [hpow_shift]
  have hbadDiff : #badDiff ≤ 32 * M * n ^ (4 * k - 1) := by
    let rrPairs := (Finset.univ : Finset (Fin 4)).product Finset.univ |>.filter fun rr ↦ rr.1 ≠ rr.2
    have hrr : #rrPairs ≤ 16 := (Finset.card_filter_le _ _).trans (by simp)
    calc #badDiff ≤ ∑ rr ∈ rrPairs, ∑ ab ∈ closePairs, #(fiberDiff rr.1 rr.2 ab) :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ rr ∈ rrPairs, ∑ _ab ∈ closePairs, n ^ (4 * k - 2) :=
          Finset.sum_le_sum fun rr hrr_mem ↦ Finset.sum_le_sum fun ab _ ↦
            hfiberDiff rr.1 rr.2 ab (Finset.mem_filter.mp hrr_mem).2
      _ = #rrPairs * (#closePairs * n ^ (4 * k - 2)) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ 16 * ((n * (2 * M)) * n ^ (4 * k - 2)) :=
          Nat.mul_le_mul hrr (Nat.mul_le_mul_right _ hclosePairs)
      _ = 32 * M * (n * n ^ (4 * k - 2)) := by ring
      _ = 32 * M * n ^ (4 * k - 1) := by rw [hpow_shift]
  calc _ ≤ #(badBdry ∪ badSame ∪ badDiff) := by
        convert Finset.card_le_card hsub
    _ ≤ #badBdry + #badSame + #badDiff :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 8 * M * n ^ (4 * k - 1) + 8 * M * n ^ (4 * k - 1) + 32 * M * n ^ (4 * k - 1) := by omega
    _ = 48 * M * n ^ (4 * k - 1) := by ring

private lemma card_cliqueFinset_three_delGraph_le {n k L : ℕ} (hk : 2 ≤ k) (hL_pos : 1 ≤ L)
    {M : ℕ} (hM_eq : M = (2 * k + 1) * L + 12 * k) (h2M : 2 * M ≤ n) :
    let H := (delGraph n k).induce (goodWords n k L : _root_.Set (Fin n → Bool))
    let _ := Classical.decRel H.Adj
    #(H.cliqueFinset 3) ≤ #(goodWords n k L) * (4 ^ k * 48 * M * n ^ (4 * k - 1)) := by
  classical
  intro H
  have hk_le : k ≤ n := by omega
  have hn : 1 ≤ n := by omega
  let P := (Finset.univ : Finset (Fin n)).powersetCard k; let Q := {A : Finset (Fin n) // A ∈ P}
  let BadQ : Finset (Fin 4 → Q) := Finset.univ.filter fun S : Fin 4 → Q ↦
    ¬ ((∀ r u, u ∈ (S r).1 → M ≤ u.1 ∧ u.1 + M ≤ n) ∧
       (∀ r₁ r₂ u v, u ∈ (S r₁).1 → v ∈ (S r₂).1 →
         (r₁ ≠ r₂ ∨ u ≠ v) → M ≤ natDist u.1 v.1))
  let Fills := (Fin k → Bool) × (Fin k → Bool)
  let hper : ∀ v : ↥(goodWords n k L : _root_.Set (Fin n → Bool)),
      #((H.neighborFinset v ×ˢ H.neighborFinset v).filter fun p ↦ H.Adj p.1 p.2) ≤
        4 ^ k * 48 * M * n ^ (4 * k - 1) := by
    intro v
    let x := v.1
    let φ : (Fin 4 → Q) × Fills → (Fin n → Bool) × (Fin n → Bool) := fun ⟨S, fl⟩ ↦
      (reconWord hk_le x (S 0).1 (S 1).1 (Finset.mem_powersetCard.mp (S 0).2).2
        (Finset.mem_powersetCard.mp (S 1).2).2 fl.1,
       reconWord hk_le x (S 2).1 (S 3).1 (Finset.mem_powersetCard.mp (S 2).2).2
        (Finset.mem_powersetCard.mp (S 3).2).2 fl.2)
    let pairs := (H.neighborFinset v ×ˢ H.neighborFinset v).filter fun p ↦ H.Adj p.1 p.2
    let lift := fun p : ↥(goodWords n k L : _root_.Set (Fin n → Bool)) ×
        ↥(goodWords n k L : _root_.Set (Fin n → Bool)) ↦ (p.1.1, p.2.1)
    have hsub_lift : pairs.image lift ⊆ (BadQ ×ˢ (Finset.univ : Finset Fills)).image φ := by
      intro yz hyz; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyz
      rw [Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset] at hp
      obtain ⟨Dy, Iy, hDy, hIy, fy, hrecy⟩ := exists_reconWord_of_lcsLength hk_le x p.1.1 hp.1.1.2
      obtain ⟨Dz, Iz, hDz, hIz, fz, hrecz⟩ := exists_reconWord_of_lcsLength hk_le x p.2.1 hp.1.2.2
      let S : Fin 4 → Q := fun
        | 0 => ⟨Dy, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDy⟩⟩
        | 1 => ⟨Iy, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIy⟩⟩
        | 2 => ⟨Dz, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDz⟩⟩
        | 3 => ⟨Iz, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIz⟩⟩
      have hS_bad : S ∈ BadQ := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun ⟨hbd, hsp⟩ ↦ ?_⟩
        have hdisj : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → Disjoint (S r₁).1 (S r₂).1 := fun r₁ r₂ hrr ↦
          Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
            have := hsp r₁ r₂ u u hu1 hu2 (Or.inl hrr); dsimp [natDist] at this; omega
        have hmemS : ∀ u ∈ Dy ∪ Iy ∪ Dz ∪ Iz, ∃ r : Fin 4, u ∈ (S r).1 := fun u hu ↦ by
          simp only [Finset.mem_union] at hu
          rcases hu with ((h | h) | h) | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
        exact chunkGap_contradiction hk hL_pos hM_eq h2M hk_le
          (by simpa [goodWords] using (Finset.mem_filter.mp v.2).2) hDy hIy hDz hIz
          (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 0 3 (by decide))
          (hdisj 1 2 (by decide)) (hdisj 1 3 (by decide)) (hdisj 2 3 (by decide))
          (fun u hu ↦ let ⟨r, hr⟩ := hmemS u hu; hbd r u hr)
          (fun u hu v hv huv ↦ let ⟨ru, hru⟩ := hmemS u hu; let ⟨rv, hrv⟩ := hmemS v hv
            hsp ru rv u v hru hrv (Or.inr huv))
          fy fz (by rw [hrecy, hrecz]; exact hp.2.2)
      refine Finset.mem_image.mpr ⟨⟨S, (fy, fz)⟩,
        Finset.mem_product.mpr ⟨hS_bad, Finset.mem_univ _⟩, ?_⟩
      dsimp only [φ, S, lift]
      exact Prod.ext hrecy hrecz
    have hinj_lift : _root_.Set.InjOn lift (pairs : _root_.Set _) := fun _ _ _ _ heq ↦
      Prod.ext (Subtype.ext (Prod.ext_iff.mp heq).1) (Subtype.ext (Prod.ext_iff.mp heq).2)
    calc #pairs = #(pairs.image lift) := (Finset.card_image_of_injOn hinj_lift).symm
      _ ≤ #((BadQ ×ˢ (Finset.univ : Finset Fills)).image φ) := Finset.card_le_card hsub_lift
      _ ≤ #(BadQ ×ˢ (Finset.univ : Finset Fills)) := Finset.card_image_le
      _ = #BadQ * 4 ^ k := by
          simp only [Finset.card_product, Finset.card_univ, Fills, Fintype.card_prod,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rw [← mul_pow]; norm_num
      _ ≤ (48 * M * n ^ (4 * k - 1)) * 4 ^ k :=
          Nat.mul_le_mul_right _ (by convert card_badQuads_le hk hn)
      _ = 4 ^ k * 48 * M * n ^ (4 * k - 1) := by ring
  let triCover : Finset (Finset ↥(goodWords n k L : _root_.Set (Fin n → Bool))) :=
    Finset.univ.biUnion fun x ↦
      ((H.neighborFinset x ×ˢ H.neighborFinset x).filter fun p ↦ H.Adj p.1 p.2).image
        fun p ↦ {x, p.1, p.2}
  have htri_sub : H.cliqueFinset 3 ⊆ triCover := fun T hT ↦ by
    have hTn := H.mem_cliqueFinset_iff.mp hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTn.card_eq
    have hcl := hTn.isClique
    have hmemx : x ∈ ({x, y, z} : Finset _) := by simp only [Finset.mem_insert, true_or]
    have hmemy : y ∈ ({x, y, z} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have hmemz : z ∈ ({x, y, z} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(y, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(H.mem_neighborFinset x y).mpr (hcl hmemx hmemy hxy),
         (H.mem_neighborFinset x z).mpr (hcl hmemx hmemz hxz)⟩,
        hcl hmemy hmemz hyz⟩, rfl⟩⟩
  calc #(H.cliqueFinset 3) ≤ #triCover := Finset.card_le_card htri_sub
    _ ≤ ∑ x : ↥(goodWords n k L : _root_.Set (Fin n → Bool)),
          #((H.neighborFinset x ×ˢ H.neighborFinset x).filter fun p ↦ H.Adj p.1 p.2) :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    _ ≤ ∑ _x : ↥(goodWords n k L : _root_.Set (Fin n → Bool)),
          (4 ^ k * 48 * M * n ^ (4 * k - 1)) :=
        Finset.sum_le_sum fun x _ ↦ hper x
    _ = #(goodWords n k L) * (4 ^ k * 48 * M * n ^ (4 * k - 1)) := by
        have hcoe : Fintype.card ↥(goodWords n k L : _root_.Set (Fin n → Bool)) =
            #(goodWords n k L) := (Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩,
          fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_coe _)
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcoe]

private lemma pow_four_le_two_pow_sub_one : ∀ {m : ℕ}, 18 ≤ m → m ^ 4 ≤ 2 ^ (m - 1)
  | m, hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hz : ((m + 1 : ℕ) : ℤ) ^ 4 ≤ 2 * (m : ℤ) ^ 4 := by
        rcases (by omega : (0 : ℤ) ≤ m - 5 ∧ (0 : ℤ) ≤ m - 7 ∧ (0 : ℤ) ≤ m - 1) with ⟨h5, h7, h1⟩
        have hpos : 0 ≤ ((m : ℤ) - 5) * (m : ℤ) ^ 3 + ((m : ℤ) - 7) * (m : ℤ) ^ 2 +
            ((m : ℤ) - 5) * (m : ℤ) + ((m : ℤ) - 1) := by positivity
        linarith [show 2 * (m : ℤ) ^ 4 - ((m + 1 : ℕ) : ℤ) ^ 4 = ((m : ℤ) - 5) * (m : ℤ) ^ 3 +
          ((m : ℤ) - 7) * (m : ℤ) ^ 2 + ((m : ℤ) - 5) * (m : ℤ) + ((m : ℤ) - 1) by push_cast; ring]
      calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := by exact_mod_cast hz
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ ((m + 1) - 1) := by rw [show (m + 1) - 1 = (m - 1) + 1 by omega, pow_succ']

end ABGHKProof

/-! ### Alon–Bourla–Graham–He–Kravitz theorem (`k ≥ 2`) -/

section Pillar

/-- **Alon–Bourla–Graham–He–Kravitz deletion-code existence theorem** (`k ≥ 2`): for every
integer deletion radius $k \ge 2$, there exists a constant $c > 0$ (depending on $k$) such that
for every block length $n \ge 1$, there exists a binary $k$-deletion code
$C \subseteq \{0, 1\}^n$ satisfying $|C| \ge c \, \frac{2^n \log n}{n^{2 k}}$.

Citation: N. Alon, G. Bourla, B. Graham, X. He, and N. Kravitz, "Logarithmically Larger
Deletion Codes of All Distances", *IEEE Trans. Inform. Theory* **70**(1) (2024), 125–130,
Theorem 1. -/
theorem alonBourlaGrahamHeKravitz_deletionCode_exists (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ C : Finset (Fin n → Bool),
          PaperLib.Set.IsDeletionCode (C : Set (Fin n → Bool)) k ∧
            c * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k)) ≤ (#C : ℝ) := by
  classical
  let clog6 := Nat.clog 2 (6 * k + 2)
  let Ak := 4 ^ k * 48 * 4 * (2 * k + 1)
  let Bk := 4 ^ k * 48 * ((2 * k + 1) * (2 * clog6 + 8) + 12 * k)
  let N0 := max (2 ^ 18) ((Ak + Bk + 1) ^ 4)
  let c : ℝ := min (1 / 160 : ℝ) (1 / ((2 : ℝ) ^ N0 * (N0 : ℝ)))
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < (N0 : ℝ) := by positivity
    exact lt_min (by norm_num) (by positivity)
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  by_cases hn_lt : n < N0
  · obtain ⟨C, hC_del, hC_card⟩ := exists_isDeletionCode_singleton n k
    refine ⟨C, hC_del, ?_⟩; rw [hC_card, Nat.cast_one]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
    have hden : (1 : ℝ) ≤ (n : ℝ) ^ (2 * k) := one_le_pow₀ (by exact_mod_cast hn)
    have hnum : (2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ N0 * (N0 : ℝ) :=
      (div_le_self (by positivity) hden).trans (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) hn_lt.le) (hlog_le.trans (by exact_mod_cast hn_lt.le))
        hlog_nn (by positivity))
    calc c * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k))
        ≤ (1 / ((2 : ℝ) ^ N0 * (N0 : ℝ))) * ((2 : ℝ) ^ N0 * (N0 : ℝ)) :=
          mul_le_mul (min_le_right _ _) hnum (by positivity) (by positivity)
      _ = 1 := div_mul_cancel₀ 1 (by positivity)
  · have hn_big : 2 ^ 18 ≤ n := (le_max_left _ _).trans (not_lt.mp hn_lt)
    have hn_AB : (Ak + Bk + 1) ^ 4 ≤ n := (le_max_right _ _).trans (not_lt.mp hn_lt)
    let m := Nat.clog 2 n
    have hm18 : 18 ≤ m := by
      by_contra hlt
      have : 2 ^ 18 ≤ 2 ^ 17 := (hn_big.trans (Nat.le_pow_clog (by decide : 1 < 2) n)).trans
        (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 17))
      exact absurd this (by decide)
    have hm4_lt : m ^ 4 < n := (pow_four_le_two_pow_sub_one hm18).trans_lt
      (by simpa [m, Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n))
    let L := 4 * m + 2 * clog6 + 8; let M := (2 * k + 1) * L + 12 * k
    have hM_val : 4 ^ k * 48 * M = Ak * m + Bk := by dsimp [M, L, Ak, Bk]; ring
    have h48M_sq : (4 ^ k * 48 * M) ^ 2 ≤ 16 * n := (Nat.pow_le_pow_iff_left two_ne_zero).mp <| by
      have hABm : Ak * m + Bk ≤ (Ak + Bk) * m := by
        rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right Bk (by omega)) _
      rw [hM_val]
      calc ((Ak * m + Bk) ^ 2) ^ 2 = (Ak * m + Bk) ^ 4 := by ring
        _ ≤ ((Ak + Bk) * m) ^ 4 := Nat.pow_le_pow_left hABm 4
        _ = (Ak + Bk) ^ 4 * m ^ 4 := by rw [mul_pow]
        _ ≤ n * n := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 4).trans hn_AB) hm4_lt.le
        _ ≤ (16 * n) ^ 2 := by rw [← sq]; exact Nat.pow_le_pow_left (by omega) 2
    have hM_lin : 2 * M ≤ n := (Nat.pow_le_pow_iff_left two_ne_zero).mp <| by
      have hk4 : 2 ≤ 4 ^ k * 48 := (by decide : 2 ≤ 4 ^ 2).trans
        ((Nat.pow_le_pow_right (by decide) hk).trans (Nat.le_mul_of_pos_right _ (by decide)))
      calc (2 * M) ^ 2 ≤ (4 ^ k * 48 * M) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right M hk4) 2
        _ ≤ 16 * n := h48M_sq
        _ ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n (by omega)
    have hLm : L ≤ M := le_trans (Nat.le_mul_of_pos_left L (by omega)) (Nat.le_add_right _ _)
    have hL_le : L ≤ n := hLm.trans (by omega)
    have h6kn_pow : 6 * k * n ≤ 2 ^ L := by
      calc 6 * k * n ≤ (6 * k + 2) * n := Nat.mul_le_mul_right n (by omega)
        _ ≤ 2 ^ clog6 * 2 ^ m := Nat.mul_le_mul
            (Nat.le_pow_clog (by decide : 1 < 2) (6 * k + 2))
            (Nat.le_pow_clog (by decide : 1 < 2) n)
        _ ≤ 2 ^ (2 * clog6) * 2 ^ (4 * m) := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 2 ^ L := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
    have hL_pos : 1 ≤ L := by dsimp [L]; omega
    have hV_ge : 2 ^ (n - 1) ≤ #(goodWords n k L) := card_goodWords_ge hn hL_le h6kn_pow
    let V := ↥(goodWords n k L : Set (Fin n → Bool))
    let H := (delGraph n k).induce (goodWords n k L : Set (Fin n → Bool))
    let Δ := 2 * n ^ (2 * k); have hΔ : 1 ≤ Δ := Nat.succ_le_of_lt (by dsimp [Δ]; positivity)
    have hdeg : ∀ v : V, H.degree v ≤ Δ := fun v ↦ by
      have hsub : (H.neighborFinset v).image Subtype.val ⊆ (delGraph n k).neighborFinset v.1 :=
        fun _ hw ↦ let ⟨_, hu, h⟩ := Finset.mem_image.mp hw; h ▸
          (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset H v _).mp hu)
      calc H.degree v = #(H.neighborFinset v) := (H.card_neighborFinset_eq_degree v).symm
        _ = #((H.neighborFinset v).image Subtype.val) :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ #((delGraph n k).neighborFinset v.1) := Finset.card_le_card hsub
        _ = (delGraph n k).degree v.1 := (delGraph n k).card_neighborFinset_eq_degree v.1
        _ ≤ Δ := degree_delGraph_le (by omega) (by omega) v.1
    have htri := card_cliqueFinset_three_delGraph_le hk hL_pos (rfl : M = _) hM_lin
    let K3 : ℝ := ((4 ^ k * 48 * M * n ^ (4 * k - 1) : ℕ) : ℝ)
    have hK3_ge1 : (1 : ℝ) ≤ K3 := by
      have hM0 : 0 < M := by dsimp [M]; omega
      have hpos : 0 < 4 ^ k * 48 * M * n ^ (4 * k - 1) := by positivity
      dsimp [K3]; exact_mod_cast Nat.succ_le_of_lt hpos
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have hV1 : 1 ≤ Fintype.card V := by
        dsimp [V]; rw [Fintype.card_coe]; exact (Nat.one_le_pow _ _ (by decide)).trans hV_ge
      exact_mod_cast hV1
    let T : ℝ := (Fintype.card V : ℝ) * K3
    have hT : (#(H.cliqueFinset 3) : ℝ) ≤ T := by
      dsimp [T, K3]; exact_mod_cast (by dsimp [V]; rw [Fintype.card_coe]; convert htri :
        #(H.cliqueFinset 3) ≤ Fintype.card V * (4 ^ k * 48 * M * n ^ (4 * k - 1)))
    have hVT : (Fintype.card V : ℝ) ≤ T := by
      simpa [T] using le_mul_of_one_le_right hV_pos.le hK3_ge1
    have hindep := SimpleGraph.indepNum_ge_of_cliqueFinset_three_le hΔ hdeg hT hVT
    have hlog_ineq : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        Real.log (Δ : ℝ) - (1 / 2 : ℝ) * Real.log (T / (Fintype.card V : ℝ)) := by
      rw [show T / (Fintype.card V : ℝ) = K3 by dsimp [T]; exact mul_div_cancel_left₀ _ hV_pos.ne']
      have hnat_log : (4 ^ k * 48 * M * n ^ (4 * k - 1)) ^ 2 * n ≤ Δ ^ 4 := by
        calc (4 ^ k * 48 * M * n ^ (4 * k - 1)) ^ 2 * n
            = (4 ^ k * 48 * M) ^ 2 * (n ^ (2 * (4 * k - 1)) * n) := by rw [mul_pow, ← pow_mul]; ring
          _ = (4 ^ k * 48 * M) ^ 2 * n ^ (8 * k - 1) := by
              rw [← pow_succ, show 2 * (4 * k - 1) + 1 = 8 * k - 1 by omega]
          _ ≤ (16 * n) * n ^ (8 * k - 1) := Nat.mul_le_mul_right _ h48M_sq
          _ = 16 * n ^ (8 * k) := by
              rw [mul_assoc, ← pow_succ', show (8 * k - 1) + 1 = 8 * k by omega]
          _ = Δ ^ 4 := by
              dsimp [Δ]; rw [mul_pow, ← pow_mul, show 2 * k * 4 = 8 * k by ring]; norm_num
      have hK3_pos : 0 < K3 := by linarith
      have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hll := Real.log_le_log (by positivity : 0 < K3 ^ 2 * (n : ℝ))
        (by dsimp [K3]; exact_mod_cast hnat_log : K3 ^ 2 * (n : ℝ) ≤ (Δ : ℝ) ^ 4)
      rw [Real.log_mul (by positivity) hn_rpos.ne', Real.log_pow, Real.log_pow] at hll
      push_cast at hll; linarith
    obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
    let C : Finset (Fin n → Bool) := I.image Subtype.val
    refine ⟨C, ?_, ?_⟩
    · rw [PaperLib.Set.isDeletionCode_iff_lcsLength (by omega : k ≤ n)]
      intro c₁ hc₁ c₂ hc₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc₁; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc₂
      have hnadj : ¬ H.Adj a b := hI.isIndepSet ha hb fun h ↦ hne (congrArg Subtype.val h)
      change ¬ (delGraph n k).Adj a.1 b.1 at hnadj
      simp only [delGraph] at hnadj; push Not at hnadj; have := hnadj hne; omega
    · have hC_card : (#C : ℝ) = (H.indepNum : ℝ) :=
        by exact_mod_cast (Finset.card_image_of_injective _ Subtype.val_injective).trans hI.card_eq
      have hV_real : (2 : ℝ) ^ (n - 1) ≤ (Fintype.card V : ℝ) :=
        by dsimp [V]; rw [Fintype.card_coe]; exact_mod_cast hV_ge
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have h2pow : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n / 2 := by
        rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ, Nat.sub_add_cancel hn]
      rw [hC_card]
      calc c * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k))
          ≤ (1 / 160 : ℝ) * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = (2 : ℝ) ^ (n - 1) / (10 * (Δ : ℝ)) * ((1 / 4 : ℝ) * Real.log (n : ℝ)) := by
            dsimp [Δ]; rw [h2pow]; push_cast; field_simp; ring
        _ ≤ (Fintype.card V : ℝ) / (10 * (Δ : ℝ)) *
              (Real.log (Δ : ℝ) - (1 / 2 : ℝ) * Real.log (T / (Fintype.card V : ℝ))) :=
            mul_le_mul (div_le_div_of_nonneg_right hV_real (by positivity)) hlog_ineq
              (by positivity) (by positivity)
        _ ≤ (H.indepNum : ℝ) := hindep

end Pillar

/-! ### Corollaries for all deletion radii `k ≥ 1` -/

section Corollaries

/-- Verification of `Set.AlonDeletionCodeBound` for every deletion radius $k \ge 1$, combining
the unconditional Varshamov–Tenengolts bound at $k = 1$ with the
Alon–Bourla–Graham–He–Kravitz theorem for $k \ge 2$. -/
theorem alonDeletionCodeBound_of_one_le (k : ℕ) (hk : 1 ≤ k) :
    AlonDeletionCodeBound k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact alonDeletionCodeBound_base_one
  · exact alonBourlaGrahamHeKravitz_deletionCode_exists k hk2

/-- **Alon–Bourla–Graham–He–Kravitz lower bound for binary $k$-deletion codes** ($k \ge 1$):
for every integer $k \ge 1$, there exists $c > 0$ such that for every $n \ge 1$, there exists a
binary $k$-deletion code $C \subseteq \{0, 1\}^n$ with
$|C| \ge c \, \frac{2^n \log n}{n^{2 k}}$. -/
theorem alonBourlaGrahamHeKravitz_deletionCode_card_ge (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ C : Finset (Fin n → Bool),
          PaperLib.Set.IsDeletionCode (C : Set (Fin n → Bool)) k ∧
            c * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k)) ≤ (#C : ℝ) :=
  alonDeletionCodeBound_of_one_le k hk

/-- **Alon–Bourla–Graham–He–Kravitz lower bound for binary $k$-insdel-correcting codes**
($k \ge 1$): for every integer $k \ge 1$, there exists $c > 0$ such that for every $n \ge 1$,
there exists a binary $k$-insdel-correcting code $C \subseteq \{0, 1\}^n$ with
$|C| \ge c \, \frac{2^n \log n}{n^{2 k}}$. -/
theorem alonBourlaGrahamHeKravitz_insdelCorrecting_card_ge (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ C : Finset (Fin n → Bool),
          PaperLib.Set.IsInsdelCorrecting (C : Set (Fin n → Bool)) k ∧
            c * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ (2 * k)) ≤ (#C : ℝ) := by
  obtain ⟨c, hc_pos, hC_ex⟩ := alonBourlaGrahamHeKravitz_deletionCode_card_ge k hk
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  obtain ⟨C, hC_del, hC_card⟩ := hC_ex n hn
  exact ⟨C, hC_del.isInsdelCorrecting, hC_card⟩

end Corollaries

end Set
