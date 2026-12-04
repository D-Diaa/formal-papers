module

public import PaperLib.NumberTheory.Padics.LacunaryPhi.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hou's Four-Case Reduction and Well-Founded Termination

This module formalizes Hou's four-case reduction identity for the multivariable lacunary series
$H_{b_1,\dots,b_r}(X)$ and proves well-founded lexicographic termination of the reduction to a
finite $\mathbb{Z}[X]$-linear combination of $p$-coprime series
$H_{a_1,\dots,a_s}(X)$ ($p \nmid a_i$).
Combined with `PaperLib.PowerSeries.lacunaryPhi_pow_eq_sum_lacunaryH`, this expresses every power
$\Phi_p(X)^K$ as $K!\,H_{1,\dots,1}(X)$ plus a $\mathbb{Z}[X]$-linear combination of shorter
$p$-coprime $H$-series.

## Main declarations

- `PaperLib.PowerSeries.hou_step_middle`, `PaperLib.PowerSeries.hou_step_head`,
  `PaperLib.PowerSeries.hou_step_tail`, `PaperLib.PowerSeries.hou_step_singleton`: Hou's four-case
  reduction identities over any commutative ring $R$.
- `PaperLib.PowerSeries.houReduce`: computable reduction algorithm turning any `b : List ℕ+` into
  a list of pairs `(q, a) : ℤ[X] × List ℕ+` with each `a` $p$-coprime, `a.length ≤ b.length`, and
  `(a.map PNat.val).sum ≤ (b.map PNat.val).sum`.
- `PaperLib.PowerSeries.lacunaryH_eq_sum_houReduce`,
  `PaperLib.PowerSeries.exists_lacunaryH_eq_sum_coprime`: representation of every $H_b(X)$ as a
  finite $R[X]$-linear combination of $p$-coprime $H$-series obeying the length and index-sum
  bounds.
- `PaperLib.PowerSeries.lacunaryPhi_pow_eq_factorial_mul_add_sum_coprime`: decomposition of
  $\Phi_p(X)^K$ as $K!\,H_{1,\dots,1}(X)$ plus a finite $R[X]$-linear combination of
  $p$-coprime $H$-series of length strictly less than $K$.
-/

public section

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section HouStep

private def zipPowSum (p : ℕ) (b : List ℕ+) (ns : List ℕ) : ℕ :=
  (List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k) b ns).sum

private lemma zipPowSum_nil (p : ℕ) : zipPowSum p [] [] = 0 := rfl

private lemma zipPowSum_cons (p : ℕ) (c : ℕ+) (b : List ℕ+) (k : ℕ) (ns : List ℕ) :
    zipPowSum p (c :: b) (k :: ns) = (c : ℕ) * p ^ k + zipPowSum p b ns := rfl

private lemma zipPowSum_append (p : ℕ) {b₁ b₂ : List ℕ+} {n₁ n₂ : List ℕ}
    (h1 : b₁.length = n₁.length) :
    zipPowSum p (b₁ ++ b₂) (n₁ ++ n₂) = zipPowSum p b₁ n₁ + zipPowSum p b₂ n₂ := by
  simp [zipPowSum, List.zipWith_append h1, List.sum_append]

private lemma zipPowSum_ofFn (p : ℕ) (b : List ℕ+) (n : Fin b.length → ℕ) :
    zipPowSum p b (List.ofFn n) = ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i := by
  have hzip : List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k) b (List.ofFn n) =
      List.ofFn fun i : Fin b.length ↦ (b[i] : ℕ) * p ^ n i := by
    refine List.ext_getElem (by simp [List.length_zipWith]) fun i hi1 hi2 ↦ ?_
    simp
  rw [zipPowSum, hzip, List.sum_ofFn]

private def LacunaryListSol (p M : ℕ) (b : List ℕ+) :=
  {ns : List ℕ //
    ns.length = b.length ∧ ns.Pairwise (· > ·) ∧ zipPowSum p b ns = M}

private lemma lacunaryListSol_equiv (p M : ℕ) (b : List ℕ+) :
    Nonempty ({n : Fin b.length → ℕ //
      (∀ i j : Fin b.length, i < j → n j < n i) ∧
        ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M} ≃ LacunaryListSol p M b) := by
  refine ⟨⟨?toFun, ?invFun, ?left, ?right⟩⟩
  · rintro ⟨n, hdec, hsum⟩
    refine ⟨List.ofFn n, List.length_ofFn, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hdec ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij
    · rw [zipPowSum_ofFn, hsum]
  · rintro ⟨ns, hlen, hpair, hsum⟩
    refine ⟨fun i ↦ ns[i.1]'(hlen.symm ▸ i.isLt), ?_, ?_⟩
    · intro i j hij
      exact List.pairwise_iff_getElem.1 hpair i.1 j.1 (hlen.symm ▸ i.isLt)
        (hlen.symm ▸ j.isLt) hij
    · have hof : List.ofFn (fun i : Fin b.length ↦ ns[i.1]'(hlen.symm ▸ i.isLt)) = ns := by
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp
      rw [← zipPowSum_ofFn, hof, hsum]
  · rintro ⟨n, _⟩
    apply Subtype.ext
    ext i
    simp
  · rintro ⟨ns, hlen, _⟩
    apply Subtype.ext
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp

private lemma lacunaryListSol_finite {p : ℕ} (hp : 1 < p) (M : ℕ) (b : List ℕ+) :
    Finite (LacunaryListSol p M b) := by
  obtain ⟨e⟩ := lacunaryListSol_equiv p M b
  have hfin : Finite {n : Fin b.length → ℕ //
      (∀ i j : Fin b.length, i < j → n j < n i) ∧
        ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M} := by
    have hlt : ∀ n : Fin b.length → ℕ,
        ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M → ∀ i : Fin b.length, n i < M + 1 := by
      intro n hsum i
      have h1 := Nat.lt_pow_self hp (n := n i)
      have h2 : p ^ n i ≤ (b[i] : ℕ) * p ^ n i := Nat.le_mul_of_pos_left _ b[i].pos
      have h3 : (b[i] : ℕ) * p ^ n i ≤ ∑ k : Fin b.length, (b[k] : ℕ) * p ^ n k :=
        Finset.single_le_sum (f := fun k : Fin b.length ↦ (b[k] : ℕ) * p ^ n k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    let f : {n : Fin b.length → ℕ //
        (∀ i j : Fin b.length, i < j → n j < n i) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M} → (Fin b.length → Fin (M + 1)) :=
      fun n i ↦ ⟨n.1 i, hlt n.1 n.2.2 i⟩
    refine Finite.of_injective f fun n₁ n₂ hn ↦ Subtype.ext (funext fun i ↦ ?_)
    exact congrArg (fun g : Fin b.length → Fin (M + 1) ↦ (g i : ℕ)) hn
  exact Finite.of_equiv _ e

private lemma card_lacunaryListSol {p : ℕ} (hp : 1 < p) (M : ℕ) (b : List ℕ+) :
    Nat.card (LacunaryListSol p M b) = lacunaryHCount p M b := by
  obtain ⟨e⟩ := lacunaryListSol_equiv p M b
  rw [← Nat.card_congr e, lacunaryHCount_eq_card_nat hp M b]

private def HouMidListSet (p M : ℕ) (pre suf : List ℕ+) (b' : ℕ+) :=
  {t : List ℕ × ℕ × List ℕ //
    t.1.length = pre.length ∧
    t.2.2.length = suf.length ∧
    t.1.Pairwise (· > ·) ∧
    t.2.2.Pairwise (· > ·) ∧
    (∀ e ∈ t.1, t.2.1 ≤ e) ∧
    (∀ e ∈ t.2.2, e < t.2.1) ∧
    zipPowSum p pre t.1 + (b' : ℕ) * p ^ t.2.1 + zipPowSum p suf t.2.2 = M}

private lemma pairwise_append_of_gt {l₁ l₂ : List ℕ} (h1 : l₁.Pairwise (· > ·))
    (h2 : l₂.Pairwise (· > ·)) (hcross : ∀ a ∈ l₁, ∀ b ∈ l₂, a > b) :
    (l₁ ++ l₂).Pairwise (· > ·) :=
  List.pairwise_append.2 ⟨h1, h2, hcross⟩

private lemma list_split_at_len {α : Type*} (l : List α) (k : ℕ) (hk : k + 1 ≤ l.length) :
    l = l.take k ++ [l[k]'(by omega)] ++ l.drop (k + 1) := by
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons (by omega)]
  simp

private lemma houMidList_equiv_nil_pre (p M : ℕ) (b' : ℕ+) (suf : List ℕ+) :
    Nonempty (HouMidListSet p M [] suf b' ≃ LacunaryListSol p M (b' :: suf)) := by
  refine ⟨⟨?toFun, ?invFun, ?left, ?right⟩⟩
  · rintro ⟨⟨np, m, ns⟩, hnp_len, hns_len, _, hns_dec, _, hms, hsum⟩
    obtain rfl : np = [] := List.eq_nil_of_length_eq_zero hnp_len
    refine ⟨m :: ns, by simp [hns_len], List.pairwise_cons.2 ⟨fun e he ↦ hms e he, hns_dec⟩, ?_⟩
    rw [zipPowSum_cons]
    rw [zipPowSum_nil, zero_add] at hsum
    exact hsum
  · rintro ⟨ns, hlen, hpair, hsum⟩
    cases ns with
    | nil => simp at hlen
    | cons m ns' =>
      obtain ⟨hm_gt, hns'_dec⟩ := List.pairwise_cons.1 hpair
      refine ⟨⟨[], m, ns'⟩, rfl, by simpa using hlen, List.Pairwise.nil, hns'_dec,
        fun _ h ↦ by simp at h, fun e he ↦ hm_gt e he, ?_⟩
      rw [zipPowSum_nil, zero_add]
      rw [zipPowSum_cons] at hsum
      exact hsum
  · rintro ⟨⟨np, m, ns⟩, hnp_len, _⟩
    obtain rfl : np = [] := List.eq_nil_of_length_eq_zero hnp_len
    rfl
  · rintro ⟨ns, hlen, _⟩
    cases ns with
    | nil => simp at hlen
    | cons m ns' => rfl

private def houSnocToFun (p M : ℕ) (pre' : List ℕ+) (a b' : ℕ+) (suf : List ℕ+)
    (x : HouMidListSet p M (pre' ++ [a]) suf b') :
    LacunaryListSol p M (pre' ++ [a, b'] ++ suf) ⊕
      LacunaryListSol p M (pre' ++ [a + b'] ++ suf) := by
  rcases x with ⟨⟨np, m, ns⟩, hnp_len, hns_len, hnp_dec, hns_dec, hpm, hms, hsum⟩
  dsimp only at hnp_len hns_len hnp_dec hns_dec hpm hms hsum
  have hne : np ≠ [] := fun h ↦ by simp [h] at hnp_len
  let np' := np.dropLast
  let k := np.getLast hne
  have hnp_eq : np = np' ++ [k] := (List.dropLast_append_getLast hne).symm
  rw [hnp_eq] at hnp_len hnp_dec hpm hsum
  have hnp'_len : np'.length = pre'.length := by simpa using hnp_len
  have hnp'_dec : np'.Pairwise (· > ·) := (List.pairwise_append.1 hnp_dec).1
  have hnp'_gt_k : ∀ e ∈ np', e > k :=
    fun e he ↦ (List.pairwise_append.1 hnp_dec).2.2 e he k (by simp)
  have hk_ge_m : m ≤ k := hpm k (by simp)
  have hsum' : zipPowSum p pre' np' + (a : ℕ) * p ^ k + (b' : ℕ) * p ^ m +
      zipPowSum p suf ns = M := by
    rw [zipPowSum_append p hnp'_len.symm, zipPowSum_cons, zipPowSum_nil, add_zero] at hsum
    omega
  by_cases hgt : m < k
  · refine Sum.inl ⟨np' ++ [k, m] ++ ns, by simp [hnp'_len, hns_len], ?_, ?_⟩
    · refine pairwise_append_of_gt ?_ hns_dec ?_
      · refine pairwise_append_of_gt hnp'_dec (by simp [hgt]) fun e he u hu ↦ ?_
        rcases List.mem_cons.1 hu with rfl | hu'
        · exact hnp'_gt_k e he
        · obtain rfl : u = m := by simpa using hu'
          exact lt_trans hgt (hnp'_gt_k e he)
      · intro e he u hu
        have hm_u : m > u := hms u hu
        rcases List.mem_append.1 he with he' | he'
        · exact lt_trans hm_u (lt_trans hgt (hnp'_gt_k e he'))
        · rcases List.mem_cons.1 he' with rfl | he''
          · exact lt_trans hm_u hgt
          · obtain rfl : e = m := by simpa using he''
            exact hm_u
    · rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp'_len.symm]
      simp only [List.cons_append, List.nil_append, zipPowSum_cons]
      omega
  · have hkm : k = m := by omega
    refine Sum.inr ⟨np' ++ [m] ++ ns, by simp [hnp'_len, hns_len], ?_, ?_⟩
    · refine pairwise_append_of_gt ?_ hns_dec ?_
      · exact pairwise_append_of_gt hnp'_dec (List.pairwise_singleton _ _)
          fun e he u hu ↦ by
            obtain rfl : u = m := by simpa using hu
            rw [← hkm]
            exact hnp'_gt_k e he
      · intro e he u hu
        rcases List.mem_append.1 he with he' | he'
        · exact lt_trans (hms u hu) (hkm ▸ hnp'_gt_k e he')
        · obtain rfl : e = m := by simpa using he'
          exact hms u hu
    · rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp'_len.symm]
      simp only [List.cons_append, List.nil_append, zipPowSum_cons, PNat.add_coe]
      rw [hkm] at hsum'
      nlinarith

private def houSnocInvFun (p M : ℕ) (pre' : List ℕ+) (a b' : ℕ+) (suf : List ℕ+)
    (y : LacunaryListSol p M (pre' ++ [a, b'] ++ suf) ⊕
      LacunaryListSol p M (pre' ++ [a + b'] ++ suf)) :
    HouMidListSet p M (pre' ++ [a]) suf b' := by
  rcases y with ⟨l, hlen, hpair, hsum⟩ | ⟨l, hlen, hpair, hsum⟩
  · have hl_len : pre'.length + 2 ≤ l.length := by rw [hlen]; simp
    let np' := l.take pre'.length
    let k := l[pre'.length]'(by omega)
    let m := l[pre'.length + 1]'(by omega)
    let ns := l.drop (pre'.length + 2)
    have hl_split : l = np' ++ [k, m] ++ ns := by
      have h1 := list_split_at_len l pre'.length (by omega)
      have h2 : l.drop (pre'.length + 1) = m :: ns := List.drop_eq_getElem_cons (by omega)
      rw [h1, h2]
      simp [np', k, m, ns]
    have hnp'_len : np'.length = pre'.length := List.length_take_of_le (by omega)
    have hns_len : ns.length = suf.length := by
      simp only [ns, List.length_drop, hlen, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hl_split] at hpair hsum
    have hp1 := (List.pairwise_append.1 hpair).1
    have hns_dec := (List.pairwise_append.1 hpair).2.1
    have hcross1 := (List.pairwise_append.1 hpair).2.2
    have hnp'_dec := (List.pairwise_append.1 hp1).1
    have hkm_dec := (List.pairwise_append.1 hp1).2.1
    have hcross2 := (List.pairwise_append.1 hp1).2.2
    have hmk : m < k := by simpa using hkm_dec
    have hnp_dec : (np' ++ [k]).Pairwise (· > ·) :=
      pairwise_append_of_gt hnp'_dec (List.pairwise_singleton _ _) fun e he u hu ↦ by
        obtain rfl : u = k := by simpa using hu
        exact hcross2 e he k (by simp)
    refine ⟨⟨np' ++ [k], m, ns⟩, by simp [hnp'_len], hns_len, hnp_dec, hns_dec, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he' | he'
      · exact (lt_trans hmk (hcross2 e he' k (by simp))).le
      · obtain rfl : e = k := by simpa using he'
        exact hmk.le
    · intro u hu
      exact hcross1 m (by simp) u hu
    · rw [zipPowSum_append p hnp'_len.symm, zipPowSum_cons, zipPowSum_nil, add_zero]
      rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp'_len.symm] at hsum
      simp only [List.cons_append, List.nil_append, zipPowSum_cons] at hsum
      dsimp only
      omega
  · have hl_len : pre'.length + 1 ≤ l.length := by rw [hlen]; simp
    let np' := l.take pre'.length
    let m := l[pre'.length]'(by omega)
    let ns := l.drop (pre'.length + 1)
    have hl_split : l = np' ++ [m] ++ ns := list_split_at_len l pre'.length (by omega)
    have hnp'_len : np'.length = pre'.length := List.length_take_of_le (by omega)
    have hns_len : ns.length = suf.length := by
      simp only [ns, List.length_drop, hlen, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hl_split] at hpair hsum
    have hp1 := (List.pairwise_append.1 hpair).1
    have hns_dec := (List.pairwise_append.1 hpair).2.1
    have hcross1 := (List.pairwise_append.1 hpair).2.2
    have hnp'_dec := (List.pairwise_append.1 hp1).1
    have hcross2 := (List.pairwise_append.1 hp1).2.2
    have hnp_dec : (np' ++ [m]).Pairwise (· > ·) :=
      pairwise_append_of_gt hnp'_dec (List.pairwise_singleton _ _) hcross2
    refine ⟨⟨np' ++ [m], m, ns⟩, by simp [hnp'_len], hns_len, hnp_dec, hns_dec, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he' | he'
      · exact (hcross2 e he' m (by simp)).le
      · obtain rfl : e = m := by simpa using he'
        exact le_rfl
    · intro u hu
      exact hcross1 m (by simp) u hu
    · rw [zipPowSum_append p hnp'_len.symm, zipPowSum_cons, zipPowSum_nil, add_zero]
      rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp'_len.symm] at hsum
      simp only [List.cons_append, List.nil_append, zipPowSum_cons, PNat.add_coe] at hsum
      dsimp only
      nlinarith

private lemma houMidList_equiv_snoc_pre (p M : ℕ) (pre' : List ℕ+) (a b' : ℕ+) (suf : List ℕ+) :
    Nonempty (HouMidListSet p M (pre' ++ [a]) suf b' ≃
      LacunaryListSol p M (pre' ++ [a, b'] ++ suf) ⊕
        LacunaryListSol p M (pre' ++ [a + b'] ++ suf)) := by
  refine ⟨⟨houSnocToFun p M pre' a b' suf, houSnocInvFun p M pre' a b' suf, ?left, ?right⟩⟩
  · rintro ⟨⟨np, m, ns⟩, hnp_len, hns_len, hnp_dec, hns_dec, hpm, hms, hsum⟩
    dsimp only at hnp_len hns_len hpm
    have hne : np ≠ [] := fun h ↦ by simp [h] at hnp_len
    let np' := np.dropLast
    let k := np.getLast hne
    have hnp_eq : np = np' ++ [k] := (List.dropLast_append_getLast hne).symm
    have hnp'_len : np'.length = pre'.length := by simp [np', hnp_len]
    unfold houSnocToFun
    dsimp only
    split_ifs with hgt
    · unfold houSnocInvFun
      apply Subtype.ext
      dsimp only
      have ht : (np' ++ [k, m] ++ ns).take pre'.length = np' := by
        simp [List.append_assoc, List.take_left', hnp'_len]
      have hd : (np' ++ [k, m] ++ ns).drop (pre'.length + 2) = ns := by
        have : (np' ++ [k, m]).length = pre'.length + 2 := by simp [hnp'_len]
        rw [← this, List.drop_left]
      have hk : (np' ++ [k, m] ++ ns)[pre'.length]'(by simp [hnp'_len]) = k := by
        simp [List.append_assoc, List.getElem_append_right, hnp'_len]
      have hm : (np' ++ [k, m] ++ ns)[pre'.length + 1]'(by simp [hnp'_len]) = m := by
        simp [List.append_assoc, List.getElem_append_right, hnp'_len]
      rw [ht, hd, hk, hm]
      exact Prod.ext hnp_eq.symm rfl
    · unfold houSnocInvFun
      have hk_mem : k ∈ np := List.getLast_mem hne
      have hk_ge_m : m ≤ k := hpm k hk_mem
      have hkm : k = m := by omega
      apply Subtype.ext
      dsimp only
      have ht : (np' ++ [m] ++ ns).take pre'.length = np' := by
        simp [List.append_assoc, List.take_left', hnp'_len]
      have hd : (np' ++ [m] ++ ns).drop (pre'.length + 1) = ns := by
        have : (np' ++ [m]).length = pre'.length + 1 := by simp [hnp'_len]
        rw [← this, List.drop_left]
      have hk : (np' ++ [m] ++ ns)[pre'.length]'(by simp [hnp'_len]) = m := by
        simp [List.append_assoc, List.getElem_append_right, hnp'_len]
      rw [ht, hd, hk, ← hkm]
      exact Prod.ext hnp_eq.symm rfl
  · rintro (⟨l, hlen, hpair, hsum⟩ | ⟨l, hlen, hpair, hsum⟩)
    · have hl_len : pre'.length + 2 ≤ l.length := by rw [hlen]; simp
      let np' := l.take pre'.length
      let k := l[pre'.length]'(by omega)
      let m := l[pre'.length + 1]'(by omega)
      let ns := l.drop (pre'.length + 2)
      have hl_split : l = np' ++ [k, m] ++ ns := by
        have h1 := list_split_at_len l pre'.length (by omega)
        have h2 : l.drop (pre'.length + 1) = m :: ns := List.drop_eq_getElem_cons (by omega)
        rw [h1, h2]
        simp [np', k, m, ns]
      have hnp'_len : np'.length = pre'.length := List.length_take_of_le (by omega)
      have hmk : m < k := by
        rw [List.pairwise_iff_getElem] at hpair
        exact hpair pre'.length (pre'.length + 1) (by omega) (by omega) (by omega)
      unfold houSnocInvFun houSnocToFun
      dsimp only
      split_ifs with hlt
      · congr 1
        apply Subtype.ext
        dsimp only
        have hdrop : (np' ++ [k]).dropLast = np' := by simp
        have hlast : (np' ++ [k]).getLast (by simp) = k := by simp
        rw [hdrop, hlast]
        exact hl_split.symm
      · have hlast : (np' ++ [k]).getLast (by simp) = k := by simp
        rw [hlast] at hlt
        exact absurd hmk hlt
    · have hl_len : pre'.length + 1 ≤ l.length := by rw [hlen]; simp
      let np' := l.take pre'.length
      let m := l[pre'.length]'(by omega)
      let ns := l.drop (pre'.length + 1)
      have hl_split : l = np' ++ [m] ++ ns := list_split_at_len l pre'.length (by omega)
      unfold houSnocInvFun houSnocToFun
      dsimp only
      split_ifs with hlt
      · have hlast : (np' ++ [m]).getLast (by simp) = m := by simp
        rw [hlast] at hlt
        exact absurd hlt (lt_irrefl m)
      · congr 1
        apply Subtype.ext
        dsimp only
        have hdrop : (np' ++ [m]).dropLast = np' := by simp
        rw [hdrop]
        exact hl_split.symm

private lemma houMidList_equiv_nil_suf (p M : ℕ) (pre : List ℕ+) (pb' b' : ℕ+)
    (hpb' : (pb' : ℕ) = p * (b' : ℕ)) :
    Nonempty (HouMidListSet p M pre [] b' ≃
      LacunaryListSol p M (pre ++ [pb']) ⊕
        { _np : LacunaryListSol p (M - (b' : ℕ)) pre // (b' : ℕ) ≤ M }) := by
  refine ⟨⟨?toFun, ?invFun, ?left, ?right⟩⟩
  · rintro ⟨⟨np, m, ns⟩, hnp_len, hns_len, hnp_dec, _, hpm, _, hsum⟩
    dsimp only at hnp_len hns_len hnp_dec hpm hsum
    obtain rfl : ns = [] := List.eq_nil_of_length_eq_zero hns_len
    rw [zipPowSum_nil, add_zero] at hsum
    by_cases hm0 : 0 < m
    · refine Sum.inl ⟨np ++ [m - 1], by simp [hnp_len], ?_, ?_⟩
      · refine pairwise_append_of_gt hnp_dec (List.pairwise_singleton _ _) fun e he u hu ↦ ?_
        obtain rfl : u = m - 1 := by simpa using hu
        have := hpm e he
        omega
      · rw [zipPowSum_append p hnp_len.symm, zipPowSum_cons, zipPowSum_nil, add_zero, hpb']
        have hm1 : m = (m - 1) + 1 := by omega
        nth_rw 1 [hm1] at hsum
        rw [pow_succ'] at hsum
        linarith
    · have hm_eq0 : m = 0 := by omega
      subst hm_eq0
      rw [pow_zero, mul_one] at hsum
      refine Sum.inr ⟨⟨np, hnp_len, hnp_dec, by omega⟩, by omega⟩
  · rintro (⟨l, hlen, hpair, hsum⟩ | ⟨⟨np, hlen, hpair, hsum⟩, hle⟩)
    · have hl_len : l.length = pre.length + 1 := by rw [hlen]; simp
      let np := l.take pre.length
      let k := l[pre.length]'(by omega)
      have hl_split : l = np ++ [k] := by
        have h1 := list_split_at_len l pre.length (by omega)
        have hdrop : l.drop (pre.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop, List.append_nil] at h1
        exact h1
      have hnp_len : np.length = pre.length := List.length_take_of_le (by omega)
      rw [hl_split] at hpair hsum
      have hnp_dec := (List.pairwise_append.1 hpair).1
      have hcross := (List.pairwise_append.1 hpair).2.2
      refine ⟨⟨np, k + 1, []⟩, hnp_len, rfl, hnp_dec, List.Pairwise.nil, ?_, ?_, ?_⟩
      · intro e he
        exact hcross e he k (by simp)
      · intro _ h; simp at h
      · rw [zipPowSum_nil, add_zero]
        rw [zipPowSum_append p hnp_len.symm, zipPowSum_cons, zipPowSum_nil, add_zero, hpb'] at hsum
        rw [pow_succ']
        linarith
    · refine ⟨⟨np, 0, []⟩, hlen, rfl, hpair, List.Pairwise.nil, fun _ _ ↦ Nat.zero_le _,
        fun _ h ↦ by simp at h, ?_⟩
      dsimp only
      rw [zipPowSum_nil, add_zero, pow_zero, mul_one]
      omega
  · rintro ⟨⟨np, m, ns⟩, hnp_len, hns_len, hnp_dec, _, hpm, _, hsum⟩
    dsimp only at hnp_len hns_len
    obtain rfl : ns = [] := List.eq_nil_of_length_eq_zero hns_len
    dsimp only
    split_ifs with hm0
    · apply Subtype.ext
      have ht : (np ++ [m - 1]).take pre.length = np := by simp [List.take_left', hnp_len]
      have hk : (np ++ [m - 1])[pre.length]'(by simp [hnp_len]) = m - 1 := by
        simp [List.getElem_append_right, hnp_len]
      have hm1 : (m - 1) + 1 = m := by omega
      simp [ht, hk, hm1]
    · have hm_eq0 : m = 0 := by omega
      subst hm_eq0
      rfl
  · rintro (⟨l, hlen, hpair, hsum⟩ | ⟨⟨np, hlen, hpair, hsum⟩, hle⟩)
    · have hl_len : l.length = pre.length + 1 := by rw [hlen]; simp
      let np := l.take pre.length
      let k := l[pre.length]'(by omega)
      have hl_split : l = np ++ [k] := by
        have h1 := list_split_at_len l pre.length (by omega)
        have hdrop : l.drop (pre.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop, List.append_nil] at h1
        exact h1
      dsimp only
      split_ifs with hpos
      · congr 1
        apply Subtype.ext
        have hm1 : l[pre.length] + 1 - 1 = l[pre.length] := by omega
        change np ++ [l[pre.length] + 1 - 1] = l
        rw [hm1]
        exact hl_split.symm
      · exact absurd (Nat.succ_pos k) hpos
    · dsimp only
      split_ifs with hpos
      · exact absurd hpos (lt_irrefl 0)
      · rfl

private def houConsToFun (p M : ℕ) (pre : List ℕ+) (pb' b' c : ℕ+) (suf' : List ℕ+)
    (hpb' : (pb' : ℕ) = p * (b' : ℕ))
    (x : HouMidListSet p M pre (c :: suf') b') :
    LacunaryListSol p M (pre ++ [pb', c] ++ suf') ⊕
      LacunaryListSol p M (pre ++ [pb' + c] ++ suf') := by
  rcases x with ⟨⟨np, m, ns⟩, hnp_len, hns_len, hnp_dec, hns_dec, hpm, hms, hsum⟩
  dsimp only at hnp_len hns_len hnp_dec hns_dec hpm hms hsum
  cases ns with
  | nil => simp at hns_len
  | cons k ns' =>
    have hns'_len : ns'.length = suf'.length := by simpa using hns_len
    obtain ⟨hk_gt, hns'_dec⟩ := List.pairwise_cons.1 hns_dec
    have hkm : k < m := hms k List.mem_cons_self
    rw [zipPowSum_cons] at hsum
    by_cases hgt : k + 1 < m
    · refine Sum.inl ⟨np ++ [m - 1, k] ++ ns', by simp [hnp_len, hns'_len], ?_, ?_⟩
      · refine pairwise_append_of_gt ?_ hns'_dec ?_
        · refine pairwise_append_of_gt hnp_dec (by simp [show m - 1 > k by omega])
            fun e he u hu ↦ ?_
          have hme := hpm e he
          rcases List.mem_cons.1 hu with rfl | hu'
          · omega
          · obtain rfl : u = k := by simpa using hu'
            omega
        · intro e he u hu
          have hku := hk_gt u hu
          rcases List.mem_append.1 he with he' | he'
          · have := hpm e he'; omega
          · rcases List.mem_cons.1 he' with rfl | he''
            · omega
            · obtain rfl : e = k := by simpa using he''
              exact hku
      · rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp_len.symm]
        simp only [List.cons_append, List.nil_append, zipPowSum_cons, hpb']
        have hm1 : m = (m - 1) + 1 := by omega
        nth_rw 1 [hm1] at hsum
        rw [pow_succ'] at hsum
        linarith
    · have hmk : m = k + 1 := by omega
      refine Sum.inr ⟨np ++ [k] ++ ns', by simp [hnp_len, hns'_len], ?_, ?_⟩
      · refine pairwise_append_of_gt ?_ hns'_dec ?_
        · exact pairwise_append_of_gt hnp_dec (List.pairwise_singleton _ _)
            fun e he u hu ↦ by
              obtain rfl : u = k := by simpa using hu
              have := hpm e he
              omega
        · intro e he u hu
          rcases List.mem_append.1 he with he' | he'
          · have := hpm e he'
            exact lt_trans (hk_gt u hu) (by omega)
          · obtain rfl : e = k := by simpa using he'
            exact hk_gt u hu
      · rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp_len.symm]
        simp only [List.cons_append, List.nil_append, zipPowSum_cons, PNat.add_coe, hpb']
        rw [hmk, pow_succ'] at hsum
        linarith

private def houConsInvFun (p M : ℕ) (pre : List ℕ+) (pb' b' c : ℕ+) (suf' : List ℕ+)
    (hpb' : (pb' : ℕ) = p * (b' : ℕ))
    (y : LacunaryListSol p M (pre ++ [pb', c] ++ suf') ⊕
      LacunaryListSol p M (pre ++ [pb' + c] ++ suf')) :
    HouMidListSet p M pre (c :: suf') b' := by
  rcases y with ⟨l, hlen, hpair, hsum⟩ | ⟨l, hlen, hpair, hsum⟩
  · have hl_len : pre.length + 2 ≤ l.length := by rw [hlen]; simp
    let np := l.take pre.length
    let k' := l[pre.length]'(by omega)
    let k := l[pre.length + 1]'(by omega)
    let ns' := l.drop (pre.length + 2)
    have hl_split : l = np ++ [k', k] ++ ns' := by
      have h1 := list_split_at_len l pre.length (by omega)
      have h2 : l.drop (pre.length + 1) = k :: ns' := List.drop_eq_getElem_cons (by omega)
      rw [h1, h2]
      simp [np, k', k, ns']
    have hnp_len : np.length = pre.length := List.length_take_of_le (by omega)
    have hns'_len : ns'.length = suf'.length := by
      simp only [ns', List.length_drop, hlen, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hl_split] at hpair hsum
    have hp1 := (List.pairwise_append.1 hpair).1
    have hns'_dec := (List.pairwise_append.1 hpair).2.1
    have hcross1 := (List.pairwise_append.1 hpair).2.2
    have hnp_dec := (List.pairwise_append.1 hp1).1
    have hk'k_dec := (List.pairwise_append.1 hp1).2.1
    have hcross2 := (List.pairwise_append.1 hp1).2.2
    have hkk' : k < k' := by simpa using hk'k_dec
    have hns_dec : (k :: ns').Pairwise (· > ·) :=
      List.pairwise_cons.2 ⟨fun u hu ↦ hcross1 k (by simp) u hu, hns'_dec⟩
    refine ⟨⟨np, k' + 1, k :: ns'⟩, hnp_len, by simp [hns'_len], hnp_dec, hns_dec, ?_, ?_, ?_⟩
    · intro e he
      exact hcross2 e he k' (by simp)
    · intro u hu
      dsimp only
      rcases List.mem_cons.1 hu with rfl | hu'
      · omega
      · exact lt_trans (hcross1 k (by simp) u hu') (by omega)
    · rw [zipPowSum_cons, pow_succ']
      rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp_len.symm] at hsum
      simp only [List.cons_append, List.nil_append, zipPowSum_cons, hpb'] at hsum
      dsimp only
      linarith
  · have hl_len : pre.length + 1 ≤ l.length := by rw [hlen]; simp
    let np := l.take pre.length
    let k := l[pre.length]'(by omega)
    let ns' := l.drop (pre.length + 1)
    have hl_split : l = np ++ [k] ++ ns' := list_split_at_len l pre.length (by omega)
    have hnp_len : np.length = pre.length := List.length_take_of_le (by omega)
    have hns'_len : ns'.length = suf'.length := by
      simp only [ns', List.length_drop, hlen, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hl_split] at hpair hsum
    have hp1 := (List.pairwise_append.1 hpair).1
    have hns'_dec := (List.pairwise_append.1 hpair).2.1
    have hcross1 := (List.pairwise_append.1 hpair).2.2
    have hnp_dec := (List.pairwise_append.1 hp1).1
    have hcross2 := (List.pairwise_append.1 hp1).2.2
    have hns_dec : (k :: ns').Pairwise (· > ·) :=
      List.pairwise_cons.2 ⟨fun u hu ↦ hcross1 k (by simp) u hu, hns'_dec⟩
    refine ⟨⟨np, k + 1, k :: ns'⟩, hnp_len, by simp [hns'_len], hnp_dec, hns_dec, ?_, ?_, ?_⟩
    · intro e he
      exact hcross2 e he k (by simp)
    · intro u hu
      dsimp only
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact Nat.lt_succ_self k
      · exact lt_trans (hcross1 k (by simp) u hu') (Nat.lt_succ_self k)
    · rw [zipPowSum_cons, pow_succ']
      rw [List.append_assoc, List.append_assoc, zipPowSum_append p hnp_len.symm] at hsum
      simp only [List.cons_append, List.nil_append, zipPowSum_cons, PNat.add_coe, hpb'] at hsum
      dsimp only
      linarith

private lemma houMidList_equiv_cons_suf (p M : ℕ) (pre : List ℕ+) (pb' b' c : ℕ+)
    (suf' : List ℕ+) (hpb' : (pb' : ℕ) = p * (b' : ℕ)) :
    Nonempty (HouMidListSet p M pre (c :: suf') b' ≃
      LacunaryListSol p M (pre ++ [pb', c] ++ suf') ⊕
        LacunaryListSol p M (pre ++ [pb' + c] ++ suf')) := by
  refine ⟨⟨houConsToFun p M pre pb' b' c suf' hpb',
    houConsInvFun p M pre pb' b' c suf' hpb', ?left, ?right⟩⟩
  · rintro ⟨⟨np, m, ns⟩, hnp_len, hns_len, hnp_dec, hns_dec, hpm, hms, hsum⟩
    dsimp only at hnp_len hns_len hms
    cases ns with
    | nil => simp at hns_len
    | cons k ns' =>
      unfold houConsToFun
      dsimp only
      split_ifs with hgt
      · unfold houConsInvFun
        apply Subtype.ext
        dsimp only
        have ht : (np ++ [m - 1, k] ++ ns').take pre.length = np := by
          simp [List.append_assoc, List.take_left', hnp_len]
        have hk' : (np ++ [m - 1, k] ++ ns')[pre.length]'(by simp [hnp_len]) = m - 1 := by
          simp [List.append_assoc, List.getElem_append_right, hnp_len]
        have hk : (np ++ [m - 1, k] ++ ns')[pre.length + 1]'(by simp [hnp_len]) = k := by
          simp [List.append_assoc, List.getElem_append_right, hnp_len]
        have hd : (np ++ [m - 1, k] ++ ns').drop (pre.length + 2) = ns' := by
          have hlen2 : (np ++ [m - 1, k]).length = pre.length + 2 := by simp [hnp_len]
          rw [← hlen2, List.drop_left]
        rw [ht, hk', hk, hd]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only
        omega
      · unfold houConsInvFun
        have hkm : k < m := hms k List.mem_cons_self
        have _hmk : m = k + 1 := by omega
        apply Subtype.ext
        dsimp only
        have ht : (np ++ [k] ++ ns').take pre.length = np := by
          simp [List.append_assoc, List.take_left', hnp_len]
        have hk : (np ++ [k] ++ ns')[pre.length]'(by simp [hnp_len]) = k := by
          simp [List.append_assoc, List.getElem_append_right, hnp_len]
        have hd : (np ++ [k] ++ ns').drop (pre.length + 1) = ns' := by
          have hlen1 : (np ++ [k]).length = pre.length + 1 := by simp [hnp_len]
          rw [← hlen1, List.drop_left]
        rw [ht, hk, hd]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only
        omega
  · rintro (⟨l, hlen, hpair, hsum⟩ | ⟨l, hlen, hpair, hsum⟩)
    · have hl_len : pre.length + 2 ≤ l.length := by rw [hlen]; simp
      let np := l.take pre.length
      let k' := l[pre.length]'(by omega)
      let k := l[pre.length + 1]'(by omega)
      let ns' := l.drop (pre.length + 2)
      have hl_split : l = np ++ [k', k] ++ ns' := by
        have h1 := list_split_at_len l pre.length (by omega)
        have h2 : l.drop (pre.length + 1) = k :: ns' := List.drop_eq_getElem_cons (by omega)
        rw [h1, h2]
        simp [np, k', k, ns']
      have hkk' : k < k' := by
        rw [List.pairwise_iff_getElem] at hpair
        exact hpair pre.length (pre.length + 1) (by omega) (by omega) (by omega)
      unfold houConsInvFun houConsToFun
      dsimp only
      split_ifs with hlt
      · congr 1
        apply Subtype.ext
        have hm1 : k' + 1 - 1 = k' := by omega
        change np ++ [k' + 1 - 1, k] ++ ns' = l
        rw [hm1]
        exact hl_split.symm
      · exact absurd (by omega : k + 1 < k' + 1) hlt
    · have hl_len : pre.length + 1 ≤ l.length := by rw [hlen]; simp
      let np := l.take pre.length
      let k := l[pre.length]'(by omega)
      let ns' := l.drop (pre.length + 1)
      have hl_split : l = np ++ [k] ++ ns' := list_split_at_len l pre.length (by omega)
      unfold houConsInvFun houConsToFun
      dsimp only
      split_ifs with hlt
      · exact absurd hlt (lt_irrefl (k + 1))
      · congr 1
        apply Subtype.ext
        exact hl_split.symm

private lemma card_sub_of_le {α : Type*} (P : Prop) [Decidable P] :
    Nat.card { _x : α // P } = if P then Nat.card α else 0 := by
  split_ifs with hP
  · exact Nat.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, hP⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · let _ : IsEmpty { _x : α // P } := ⟨fun x ↦ hP x.2⟩
    simp

private lemma hou_left_card_nil {p : ℕ} (hp : 1 < p) (M : ℕ) (suf : List ℕ+) (b' : ℕ+) :
    Nat.card (HouMidListSet p M [] suf b') = lacunaryHCount p M (b' :: suf) := by
  obtain ⟨e⟩ := houMidList_equiv_nil_pre p M b' suf
  rw [Nat.card_congr e, card_lacunaryListSol hp]

private lemma hou_left_card_snoc {p : ℕ} (hp : 1 < p) (M : ℕ) (pre' : List ℕ+)
    (a b' : ℕ+) (suf : List ℕ+) :
    Nat.card (HouMidListSet p M (pre' ++ [a]) suf b') =
      lacunaryHCount p M (pre' ++ [a, b'] ++ suf) +
        lacunaryHCount p M (pre' ++ [a + b'] ++ suf) := by
  obtain ⟨e⟩ := houMidList_equiv_snoc_pre p M pre' a b' suf
  have hfin1 := lacunaryListSol_finite hp M (pre' ++ [a, b'] ++ suf)
  have hfin2 := lacunaryListSol_finite hp M (pre' ++ [a + b'] ++ suf)
  rw [Nat.card_congr e, Nat.card_sum, card_lacunaryListSol hp, card_lacunaryListSol hp]

private lemma hou_right_card {p : ℕ} (hp : 1 < p) (M : ℕ) (pre suf : List ℕ+) (pb' b' : ℕ+)
    (hpb' : (pb' : ℕ) = p * (b' : ℕ)) :
    Nat.card (HouMidListSet p M pre suf b') =
      match suf with
      | [] =>
        lacunaryHCount p M (pre ++ [pb']) +
          if (b' : ℕ) ≤ M then lacunaryHCount p (M - (b' : ℕ)) pre else 0
      | c :: suf' =>
        lacunaryHCount p M (pre ++ [pb', c] ++ suf') +
          lacunaryHCount p M (pre ++ [pb' + c] ++ suf') := by
  classical
  cases suf with
  | nil =>
    obtain ⟨e⟩ := houMidList_equiv_nil_suf p M pre pb' b' hpb'
    have hfin1 := lacunaryListSol_finite hp M (pre ++ [pb'])
    let _ := lacunaryListSol_finite hp (M - (b' : ℕ)) pre
    have hfin2 : Finite {_np : LacunaryListSol p (M - (b' : ℕ)) pre // (b' : ℕ) ≤ M} :=
      Subtype.finite
    rw [Nat.card_congr e, Nat.card_sum, card_lacunaryListSol hp,
      card_sub_of_le (α := LacunaryListSol p (M - (b' : ℕ)) pre) ((b' : ℕ) ≤ M),
      card_lacunaryListSol hp]
  | cons c suf' =>
    obtain ⟨e⟩ := houMidList_equiv_cons_suf p M pre pb' b' c suf' hpb'
    have hfin1 := lacunaryListSol_finite hp M (pre ++ [pb', c] ++ suf')
    have hfin2 := lacunaryListSol_finite hp M (pre ++ [pb' + c] ++ suf')
    rw [Nat.card_congr e, Nat.card_sum, card_lacunaryListSol hp, card_lacunaryListSol hp]

private lemma houMidList_finite {p : ℕ} (hp : 1 < p) (M : ℕ) (pre suf : List ℕ+) (b' : ℕ+) :
    Finite (HouMidListSet p M pre suf b') := by
  cases suf with
  | nil =>
    let pb' : ℕ+ := ⟨p * (b' : ℕ), Nat.mul_pos (zero_lt_one.trans hp) b'.pos⟩
    obtain ⟨e⟩ := houMidList_equiv_nil_suf p M pre pb' b' rfl
    have hfin1 := lacunaryListSol_finite hp M (pre ++ [pb'])
    have hfin2 : Finite {_np : LacunaryListSol p (M - (b' : ℕ)) pre // (b' : ℕ) ≤ M} := by
      let _ := lacunaryListSol_finite hp (M - (b' : ℕ)) pre
      exact Subtype.finite
    exact Finite.of_equiv _ e.symm
  | cons c suf' =>
    let pb' : ℕ+ := ⟨p * (b' : ℕ), Nat.mul_pos (zero_lt_one.trans hp) b'.pos⟩
    obtain ⟨e⟩ := houMidList_equiv_cons_suf p M pre pb' b' c suf' rfl
    have hfin1 := lacunaryListSol_finite hp M (pre ++ [pb', c] ++ suf')
    have hfin2 := lacunaryListSol_finite hp M (pre ++ [pb' + c] ++ suf')
    exact Finite.of_equiv _ e.symm

/-- **Hou's reduction identity, Case 4 ($1 = h = r$)**: for `1 < p`, `pb' = p * b'`, and any
commutative ring `R`, $H_{[p b']}(X) = H_{[b']}(X) - X^{b'}$. -/
theorem hou_step_singleton {p : ℕ} (hp : 1 < p) {pb' b' : ℕ+} (hpb' : (pb' : ℕ) = p * (b' : ℕ))
    (R : Type*) [CommRing R] :
    lacunaryH p [pb'] R = lacunaryH p [b'] R - (X : R⟦X⟧) ^ (b' : ℕ) := by
  have hZ : lacunaryH p [pb'] ℤ + (X : ℤ⟦X⟧) ^ (b' : ℕ) = lacunaryH p [b'] ℤ := by
    ext M
    rw [map_add, coeff_lacunaryH, coeff_lacunaryH, coeff_X_pow]
    have h1 := hou_left_card_nil hp M [] b'
    have h2 := hou_right_card hp M [] [] pb' b' hpb'
    dsimp only at h1 h2
    have hcard : lacunaryHCount p M [b'] =
        lacunaryHCount p M [pb'] + if (b' : ℕ) ≤ M then lacunaryHCount p (M - (b' : ℕ)) [] else 0 :=
      h1.symm.trans h2
    have hnil_eq : (if (b' : ℕ) ≤ M then lacunaryHCount p (M - (b' : ℕ)) [] else 0) =
        if M = (b' : ℕ) then 1 else 0 := by
      have hnil_c (k : ℕ) : lacunaryHCount p k [] = if k = 0 then 1 else 0 := by
        have hz := congrArg (coeff k) (lacunaryH_nil p ℕ)
        rw [coeff_lacunaryH, coeff_one] at hz
        simpa [eq_comm] using hz
      by_cases hm : M = (b' : ℕ)
      · subst hm
        simp [hnil_c 0]
      · by_cases hle : (b' : ℕ) ≤ M
        · have hne0 : M - (b' : ℕ) ≠ 0 := by omega
          simp [hle, hm, hnil_c (M - (b' : ℕ)), hne0]
        · simp [hle, hm]
    rw [hnil_eq] at hcard
    exact_mod_cast hcard.symm
  have hsub : lacunaryH p [pb'] ℤ = lacunaryH p [b'] ℤ - (X : ℤ⟦X⟧) ^ (b' : ℕ) :=
    eq_sub_of_add_eq hZ
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hsub
  simpa using hR

/-- **Hou's reduction identity, Case 2 ($1 = h < r$)**: for `1 < p`, `pb' = p * b'`, any
nonempty suffix `c :: suf'`, and any commutative ring `R`,
$H_{p b', c, \dots}(X) = H_{b', c, \dots}(X) - H_{p b' + c, \dots}(X)$. -/
theorem hou_step_head {p : ℕ} (hp : 1 < p) {pb' b' : ℕ+} (hpb' : (pb' : ℕ) = p * (b' : ℕ))
    (c : ℕ+) (suf' : List ℕ+) (R : Type*) [CommRing R] :
    lacunaryH p ([pb', c] ++ suf') R =
      lacunaryH p ([b', c] ++ suf') R - lacunaryH p ([pb' + c] ++ suf') R := by
  have hZ : lacunaryH p ([pb', c] ++ suf') ℤ + lacunaryH p ([pb' + c] ++ suf') ℤ =
      lacunaryH p ([b', c] ++ suf') ℤ := by
    ext M
    rw [map_add, coeff_lacunaryH, coeff_lacunaryH, coeff_lacunaryH]
    have h1 := hou_left_card_nil hp M (c :: suf') b'
    have h2 := hou_right_card hp M [] (c :: suf') pb' b' hpb'
    dsimp only at h1 h2
    have hcard : lacunaryHCount p M ([b', c] ++ suf') =
        lacunaryHCount p M ([pb', c] ++ suf') + lacunaryHCount p M ([pb' + c] ++ suf') :=
      h1.symm.trans h2
    exact_mod_cast hcard.symm
  have hsub : lacunaryH p ([pb', c] ++ suf') ℤ =
      lacunaryH p ([b', c] ++ suf') ℤ - lacunaryH p ([pb' + c] ++ suf') ℤ :=
    eq_sub_of_add_eq hZ
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hsub
  simpa using hR

/-- **Hou's reduction identity, Case 3 ($1 < h = r$)**: for `1 < p`, `pb' = p * b'`, any
nonempty prefix `pre' ++ [a]`, and any commutative ring `R`,
$H_{\dots, a, p b'}(X) = H_{\dots, a, b'}(X) + H_{\dots, a + b'}(X) - X^{b'} H_{\dots, a}(X)$. -/
theorem hou_step_tail {p : ℕ} (hp : 1 < p) (pre' : List ℕ+) (a : ℕ+) {pb' b' : ℕ+}
    (hpb' : (pb' : ℕ) = p * (b' : ℕ)) (R : Type*) [CommRing R] :
    lacunaryH p (pre' ++ [a, pb']) R =
      lacunaryH p (pre' ++ [a, b']) R + lacunaryH p (pre' ++ [a + b']) R -
        (X : R⟦X⟧) ^ (b' : ℕ) * lacunaryH p (pre' ++ [a]) R := by
  have hZ : lacunaryH p (pre' ++ [a, pb']) ℤ + (X : ℤ⟦X⟧) ^ (b' : ℕ) * lacunaryH p (pre' ++ [a]) ℤ =
      lacunaryH p (pre' ++ [a, b']) ℤ + lacunaryH p (pre' ++ [a + b']) ℤ := by
    ext M
    rw [map_add, map_add, coeff_lacunaryH, coeff_lacunaryH, coeff_lacunaryH]
    have hX : coeff M ((X : ℤ⟦X⟧) ^ (b' : ℕ) * lacunaryH p (pre' ++ [a]) ℤ) =
        if (b' : ℕ) ≤ M then (lacunaryHCount p (M - (b' : ℕ)) (pre' ++ [a]) : ℤ) else 0 := by
      rw [mul_comm, coeff_mul_X_pow']
      split_ifs <;> simp
    rw [hX]
    have h1 := hou_left_card_snoc hp M pre' a b' []
    have h2 := hou_right_card hp M (pre' ++ [a]) [] pb' b' hpb'
    dsimp only at h1 h2
    have hcard : lacunaryHCount p M (pre' ++ [a, b']) + lacunaryHCount p M (pre' ++ [a + b']) =
        lacunaryHCount p M (pre' ++ [a, pb']) +
          if (b' : ℕ) ≤ M then lacunaryHCount p (M - (b' : ℕ)) (pre' ++ [a]) else 0 := by
      simpa [List.append_assoc] using h1.symm.trans h2
    split_ifs at hcard ⊢
    · exact_mod_cast hcard.symm
    · rw [add_zero] at hcard
      exact_mod_cast hcard.symm
  have hsub : lacunaryH p (pre' ++ [a, pb']) ℤ =
      lacunaryH p (pre' ++ [a, b']) ℤ + lacunaryH p (pre' ++ [a + b']) ℤ -
        (X : ℤ⟦X⟧) ^ (b' : ℕ) * lacunaryH p (pre' ++ [a]) ℤ :=
    eq_sub_of_add_eq hZ
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hsub
  simpa using hR

/-- **Hou's reduction identity, Case 1 ($1 < h < r$)**: for `1 < p`, `pb' = p * b'`, any
nonempty prefix `pre' ++ [a]` and suffix `c :: suf'`, and any commutative ring `R`,
$H_{\dots, a, p b', c, \dots}(X) = H_{\dots, a, b', c, \dots}(X) + H_{\dots, a + b', c, \dots}(X) -
H_{\dots, a, p b' + c, \dots}(X)$. -/
theorem hou_step_middle {p : ℕ} (hp : 1 < p) (pre' : List ℕ+) (a : ℕ+) {pb' b' : ℕ+}
    (hpb' : (pb' : ℕ) = p * (b' : ℕ)) (c : ℕ+) (suf' : List ℕ+) (R : Type*) [CommRing R] :
    lacunaryH p (pre' ++ [a, pb', c] ++ suf') R =
      lacunaryH p (pre' ++ [a, b', c] ++ suf') R +
        lacunaryH p (pre' ++ [a + b', c] ++ suf') R -
        lacunaryH p (pre' ++ [a, pb' + c] ++ suf') R := by
  have hZ : lacunaryH p (pre' ++ [a, pb', c] ++ suf') ℤ +
        lacunaryH p (pre' ++ [a, pb' + c] ++ suf') ℤ =
      lacunaryH p (pre' ++ [a, b', c] ++ suf') ℤ +
        lacunaryH p (pre' ++ [a + b', c] ++ suf') ℤ := by
    ext M
    rw [map_add, map_add, coeff_lacunaryH, coeff_lacunaryH, coeff_lacunaryH, coeff_lacunaryH]
    have h1 := hou_left_card_snoc hp M pre' a b' (c :: suf')
    have h2 := hou_right_card hp M (pre' ++ [a]) (c :: suf') pb' b' hpb'
    dsimp only at h1 h2
    have hcard : lacunaryHCount p M (pre' ++ [a, b', c] ++ suf') +
          lacunaryHCount p M (pre' ++ [a + b', c] ++ suf') =
        lacunaryHCount p M (pre' ++ [a, pb', c] ++ suf') +
          lacunaryHCount p M (pre' ++ [a, pb' + c] ++ suf') := by
      simpa [List.append_assoc] using h1.symm.trans h2
    exact_mod_cast hcard.symm
  have hsub : lacunaryH p (pre' ++ [a, pb', c] ++ suf') ℤ =
      lacunaryH p (pre' ++ [a, b', c] ++ suf') ℤ +
        lacunaryH p (pre' ++ [a + b', c] ++ suf') ℤ -
        lacunaryH p (pre' ++ [a, pb' + c] ++ suf') ℤ :=
    eq_sub_of_add_eq hZ
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hsub
  simpa using hR

end HouStep

section HouTermination

/-- Sum of the positive integer entries of a list `b : List ℕ+`. -/
def pnatValSum (b : List ℕ+) : ℕ :=
  (b.map PNat.val).sum

/-- Unfolding lemma for `PaperLib.PowerSeries.pnatValSum`. -/
theorem pnatValSum_def (b : List ℕ+) : pnatValSum b = (b.map PNat.val).sum := by
  rfl

/-- `PaperLib.PowerSeries.pnatValSum` of the empty list is `0`. -/
@[simp]
theorem pnatValSum_nil : pnatValSum [] = 0 := by
  rfl

/-- `PaperLib.PowerSeries.pnatValSum` of a cons list. -/
@[simp]
theorem pnatValSum_cons (a : ℕ+) (b : List ℕ+) :
    pnatValSum (a :: b) = (a : ℕ) + pnatValSum b := by
  simp [pnatValSum]

/-- `PaperLib.PowerSeries.pnatValSum` distributes over list append. -/
@[simp]
theorem pnatValSum_append (b₁ b₂ : List ℕ+) :
    pnatValSum (b₁ ++ b₂) = pnatValSum b₁ + pnatValSum b₂ := by
  simp [pnatValSum]

private lemma length_le_pnatValSum (b : List ℕ+) : b.length ≤ pnatValSum b := by
  induction b with
  | nil => simp
  | cons x xs ih =>
    have hx : 1 ≤ (x : ℕ) := x.pos
    simp only [List.length_cons, pnatValSum_cons]
    omega

private lemma eq_replicate_one_of_length_eq_pnatValSum {b : List ℕ+}
    (h : b.length = pnatValSum b) : b = List.replicate b.length (1 : ℕ+) := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    have hx : 1 ≤ (x : ℕ) := x.pos
    have hxs : xs.length ≤ pnatValSum xs := length_le_pnatValSum xs
    simp only [List.length_cons, pnatValSum_cons] at h
    have hx1 : x = 1 := PNat.coe_injective (by simp only [PNat.one_coe]; omega)
    have hxs_eq : xs.length = pnatValSum xs := by omega
    rw [hx1, List.length_cons, List.replicate_succ]
    exact congrArg (1 :: ·) (ih hxs_eq)

/-- Finds the first entry of `b : List ℕ+` divisible by `p`, returning `some ⟨(pre, y, suf), ...⟩`
with `b = pre ++ [y] ++ suf` and `p ∣ y`, or `none` if all entries are coprime to `p`. -/
def splitFirstDvd (p : ℕ) : (b : List ℕ+) →
    Option { t : List ℕ+ × ℕ+ × List ℕ+ // b = t.1 ++ [t.2.1] ++ t.2.2 ∧ p ∣ (t.2.1 : ℕ) }
  | [] => none
  | x :: xs =>
    if hx : p ∣ (x : ℕ) then
      some ⟨([], x, xs), rfl, hx⟩
    else
      match splitFirstDvd p xs with
      | none => none
      | some ⟨(pre, y, suf), hxs, hy⟩ =>
        some ⟨(x :: pre, y, suf), by simp [hxs], hy⟩

private lemma splitFirstDvd_none {p : ℕ} {b : List ℕ+}
    (h : splitFirstDvd p b = none) : ∀ x ∈ b, ¬ p ∣ (x : ℕ) := by
  induction b with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    by_cases hy : p ∣ (y : ℕ)
    · simp [splitFirstDvd, hy] at h
    · simp only [splitFirstDvd, hy, ↓reduceDIte] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact hy
      · refine ih ?_ x hmem
        cases hs : splitFirstDvd p ys
        · rfl
        · rw [hs] at h; cases h

/-- Splits `l : List ℕ+` into `PSum.inl ⟨hl⟩` when `l = []`, or
`PSum.inr ⟨(init, last), hl⟩` when `l = init ++ [last]`. -/
def splitLastPNat : (l : List ℕ+) →
    PSum (PLift (l = [])) { t : List ℕ+ × ℕ+ // l = t.1 ++ [t.2] }
  | [] => PSum.inl ⟨rfl⟩
  | x :: xs =>
    match splitLastPNat xs with
    | PSum.inl ⟨hxs⟩ => PSum.inr ⟨([], x), by simp [hxs]⟩
    | PSum.inr ⟨(pre', a), hxs⟩ => PSum.inr ⟨(x :: pre', a), by simp [hxs]⟩

/-- Scales every polynomial coefficient in `l : List (ℤ[X] × List ℕ+)` by `c : ℤ[X]`. -/
noncomputable def scalePolyList (c : Polynomial ℤ) (l : List (Polynomial ℤ × List ℕ+)) :
    List (Polynomial ℤ × List ℕ+) :=
  l.map fun qa ↦ (c * qa.1, qa.2)

private lemma mem_scalePolyList {c : Polynomial ℤ} {l : List (Polynomial ℤ × List ℕ+)}
    {q : Polynomial ℤ} {a : List ℕ+} (h : (q, a) ∈ scalePolyList c l) :
    ∃ q', (q', a) ∈ l ∧ q = c * q' := by
  rw [scalePolyList, List.mem_map] at h
  obtain ⟨⟨q', a'⟩, hmem, heq⟩ := h
  cases heq
  exact ⟨q', hmem, rfl⟩

private lemma eval_scalePolyList {c : Polynomial ℤ} {l : List (Polynomial ℤ × List ℕ+)}
    {p : ℕ} (R : Type*) [CommRing R] :
    ((scalePolyList c l).map fun qa ↦
        ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) * lacunaryH p qa.2 R).sum =
      ((c.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) *
        (l.map fun qa ↦
          ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) * lacunaryH p qa.2 R).sum := by
  induction l with
  | nil => simp [scalePolyList]
  | cons hd tl ih =>
    simp only [scalePolyList, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Polynomial.map_mul, Polynomial.coe_mul]
    ring

/-- Computable well-founded Hou reduction of `b : List ℕ+` into a list of pairs `(q, a)` where
`q : ℤ[X]` and `a : List ℕ+` is $p$-coprime, satisfying `a.length ≤ b.length` and
`pnatValSum a ≤ pnatValSum b`. -/
noncomputable def houReduce (p : ℕ) (hp : 1 < p) (b : List ℕ+) :
    List (Polynomial ℤ × List ℕ+) :=
  match splitFirstDvd p b with
  | none => [(1, b)]
  | some ⟨(pre, pb', suf), hb_eq, hdvd⟩ =>
    let b' : ℕ+ := ⟨(pb' : ℕ) / p,
      Nat.div_pos (Nat.le_of_dvd pb'.pos hdvd) (zero_lt_one.trans hp)⟩
    have hpb' : (pb' : ℕ) = p * (b' : ℕ) := (Nat.mul_div_cancel' hdvd).symm
    have _hb'_pos : 0 < (b' : ℕ) := b'.pos
    have hsum_b : pnatValSum b = pnatValSum pre + p * (b' : ℕ) + pnatValSum suf := by
      rw [hb_eq]
      simp [hpb', add_assoc]
    have hlen_b : b.length = pre.length + 1 + suf.length := by
      rw [hb_eq]; simp; omega
    match splitLastPNat pre, suf with
    | PSum.inl ⟨hpre_nil⟩, [] =>
      houReduce p hp [b'] ++ [(-(Polynomial.X : Polynomial ℤ) ^ (b' : ℕ), [])]
    | PSum.inl ⟨_hpre_nil⟩, c :: suf' =>
      houReduce p hp ([b', c] ++ suf') ++
        scalePolyList (-1) (houReduce p hp ([pb' + c] ++ suf'))
    | PSum.inr ⟨(pre', a), _hpre_eq⟩, [] =>
      houReduce p hp (pre' ++ [a, b']) ++
        houReduce p hp (pre' ++ [a + b']) ++
        scalePolyList (-(Polynomial.X : Polynomial ℤ) ^ (b' : ℕ)) (houReduce p hp (pre' ++ [a]))
    | PSum.inr ⟨(pre', a), _hpre_eq⟩, c :: suf' =>
      houReduce p hp (pre' ++ [a, b', c] ++ suf') ++
        houReduce p hp (pre' ++ [a + b', c] ++ suf') ++
        scalePolyList (-1) (houReduce p hp (pre' ++ [a, pb' + c] ++ suf'))
termination_by (pnatValSum b, b.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by
      simp only [hpre_nil, pnatValSum_nil, zero_add, add_zero] at hsum_b
      change pnatValSum [b'] < pnatValSum b
      simp only [pnatValSum_cons, pnatValSum_nil, add_zero]
      nlinarith)
  · exact Prod.Lex.left _ _ (by
      simp only [_hpre_nil, pnatValSum_nil, zero_add, pnatValSum_cons] at hsum_b
      change pnatValSum ([b', c] ++ suf') < pnatValSum b
      simp only [List.cons_append, pnatValSum_cons, pnatValSum_append, pnatValSum_nil]
      nlinarith)
  · have hsum_eq : pnatValSum ([pb' + c] ++ suf') = pnatValSum b := by
      simp only [_hpre_nil, pnatValSum_nil, zero_add, pnatValSum_cons] at hsum_b
      simp only [List.cons_append, List.nil_append, pnatValSum_cons, PNat.add_coe, hpb', hsum_b]
      omega
    rw [hsum_eq]; exact Prod.Lex.right _ (by
      simp only [_hpre_nil, List.length_nil, zero_add, List.length_cons] at hlen_b
      rw [hlen_b]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  · exact Prod.Lex.left _ _ (by
      simp only [_hpre_eq, pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero] at hsum_b
      change pnatValSum (pre' ++ [a, b']) < pnatValSum b
      simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
  · exact Prod.Lex.left _ _ (by
      simp only [_hpre_eq, pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero] at hsum_b
      change pnatValSum (pre' ++ [a + b']) < pnatValSum b
      simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
      nlinarith)
  · exact Prod.Lex.left _ _ (by
      simp only [_hpre_eq, pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero] at hsum_b
      simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
  · exact Prod.Lex.left _ _ (by
      simp only [_hpre_eq, pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero] at hsum_b
      change pnatValSum (pre' ++ [a, b', c] ++ suf') < pnatValSum b
      simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
  · exact Prod.Lex.left _ _ (by
      simp only [_hpre_eq, pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero] at hsum_b
      change pnatValSum (pre' ++ [a + b', c] ++ suf') < pnatValSum b
      simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
      nlinarith)
  · have hsum_eq : pnatValSum (pre' ++ [a, pb' + c] ++ suf') = pnatValSum b := by
      simp only [_hpre_eq, pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero] at hsum_b
      simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe,
        hpb', hsum_b]; omega
    rw [hsum_eq]; exact Prod.Lex.right _ (by
      simp only [_hpre_eq, List.length_append, List.length_cons] at hlen_b
      rw [hlen_b]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)

private lemma houReduce_mem_props {p : ℕ} (hp : 1 < p) (b : List ℕ+) :
    ∀ qa ∈ houReduce p hp b,
      (∀ x ∈ qa.2, ¬ p ∣ (x : ℕ)) ∧
        qa.2.length ≤ b.length ∧ pnatValSum qa.2 ≤ pnatValSum b := by
  refine (InvImage.wf (fun x : List ℕ+ ↦ (pnatValSum x, x.length))
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)).induction
    (C := fun b ↦ ∀ qa ∈ houReduce p hp b,
      (∀ x ∈ qa.2, ¬ p ∣ (x : ℕ)) ∧ qa.2.length ≤ b.length ∧ pnatValSum qa.2 ≤ pnatValSum b) b ?_
  intro b ih qa hqa
  rw [houReduce] at hqa
  cases hsplit : splitFirstDvd p b with
  | none =>
    rw [hsplit, List.mem_singleton] at hqa; subst hqa
    exact ⟨splitFirstDvd_none hsplit, le_rfl, le_rfl⟩
  | some s =>
    rcases s with ⟨⟨pre, pb', suf⟩, hb_eq, hdvd⟩
    rw [hsplit] at hqa; dsimp only at hqa
    set b' : ℕ+ := ⟨(pb' : ℕ) / p,
      Nat.div_pos (Nat.le_of_dvd pb'.pos hdvd) (zero_lt_one.trans hp)⟩
    have hpb' : (pb' : ℕ) = p * (b' : ℕ) := (Nat.mul_div_cancel' hdvd).symm
    have hb'_pos : 0 < (b' : ℕ) := b'.pos
    have hsum_b : pnatValSum b = pnatValSum pre + p * (b' : ℕ) + pnatValSum suf := by
      rw [hb_eq]; simp [hpb', add_assoc]
    have hlen_b : b.length = pre.length + 1 + suf.length := by rw [hb_eq]; simp; omega
    cases hpre : splitLastPNat pre with
    | inl hnl =>
      rcases hnl with ⟨hpre_nil⟩
      cases suf with
      | nil =>
        rw [hpre] at hqa; dsimp only at hqa; rw [List.mem_append, List.mem_singleton] at hqa
        have hlt : Prod.Lex (· < ·) (· < ·) (pnatValSum [b'], [b'].length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [hpre_nil, pnatValSum_nil, zero_add, add_zero] at hsum_b
          simp only [pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
        rcases hqa with h1 | rfl
        · obtain ⟨hcop, hlen, hsum⟩ := ih [b'] hlt qa h1
          exact ⟨hcop, hlen.trans (by simp [hlen_b]), hsum.trans (by
            simp only [pnatValSum_cons, pnatValSum_nil, add_zero, hsum_b]; nlinarith)⟩
        · exact ⟨(fun x hx ↦ by cases hx), by simp, by simp⟩
      | cons c suf' =>
        rw [hpre] at hqa; dsimp only at hqa; rw [List.mem_append] at hqa
        rcases hqa with h1 | h2
        · have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum ([b', c] ++ suf'), ([b', c] ++ suf').length)
              (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
            simp only [hpre_nil, pnatValSum_nil, zero_add, pnatValSum_cons] at hsum_b
            simp only [List.cons_append, pnatValSum_cons, pnatValSum_append, pnatValSum_nil]
            nlinarith)
          obtain ⟨hcop, hlen, hsum⟩ := ih ([b', c] ++ suf') hlt qa h1
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_nil]), hsum.trans (by
            simp only [List.cons_append, pnatValSum_cons, pnatValSum_append, hsum_b, hpre_nil,
              pnatValSum_nil, zero_add]; nlinarith)⟩
        · have hsum_eq : pnatValSum ([pb' + c] ++ suf') = pnatValSum b := by
            simp only [hpre_nil, pnatValSum_nil, zero_add, pnatValSum_cons] at hsum_b
            simp only [List.cons_append, List.nil_append, pnatValSum_cons, PNat.add_coe, hpb',
              hsum_b]; omega
          have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum ([pb' + c] ++ suf'), ([pb' + c] ++ suf').length)
              (pnatValSum b, b.length) := by
            rw [hsum_eq]; exact Prod.Lex.right _ (by
              simp only [hpre_nil, List.length_nil, zero_add, List.length_cons] at hlen_b
              rw [hlen_b]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          obtain ⟨q', hmem, _⟩ := mem_scalePolyList h2
          obtain ⟨hcop, hlen, hsum⟩ := ih ([pb' + c] ++ suf') hlt (q', qa.2) hmem
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_nil]), hsum.trans hsum_eq.le⟩
    | inr hnr =>
      rcases hnr with ⟨⟨pre', a⟩, hpre_eq⟩
      have hsum_b' : pnatValSum b = pnatValSum pre' + (a : ℕ) + p * (b' : ℕ) + pnatValSum suf := by
        simpa [hpre_eq, pnatValSum_append, add_assoc] using hsum_b
      cases suf with
      | nil =>
        rw [hpre] at hqa; dsimp only at hqa; rw [List.mem_append, List.mem_append] at hqa
        simp only [pnatValSum_nil, add_zero] at hsum_b'
        rcases hqa with (h1 | h2) | h3
        · have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum (pre' ++ [a, b']), (pre' ++ [a, b']).length)
              (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
          obtain ⟨hcop, hlen, hsum⟩ := ih (pre' ++ [a, b']) hlt qa h1
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_eq]), hsum.trans (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)⟩
        · have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum (pre' ++ [a + b']), (pre' ++ [a + b']).length)
              (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
            nlinarith)
          obtain ⟨hcop, hlen, hsum⟩ := ih (pre' ++ [a + b']) hlt qa h2
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_eq]), hsum.trans (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
            nlinarith)⟩
        · have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum (pre' ++ [a]), (pre' ++ [a]).length)
              (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
          obtain ⟨q', hmem, _⟩ := mem_scalePolyList h3
          obtain ⟨hcop, hlen, hsum⟩ := ih (pre' ++ [a]) hlt (q', qa.2) hmem
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_eq]), hsum.trans (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; omega)⟩
      | cons c suf' =>
        rw [hpre] at hqa; dsimp only at hqa; rw [List.mem_append, List.mem_append] at hqa
        simp only [pnatValSum_cons] at hsum_b'
        rcases hqa with (h1 | h2) | h3
        · have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum (pre' ++ [a, b', c] ++ suf'), (pre' ++ [a, b', c] ++ suf').length)
              (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
          obtain ⟨hcop, hlen, hsum⟩ := ih (pre' ++ [a, b', c] ++ suf') hlt qa h1
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_eq]; omega), hsum.trans (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)⟩
        · have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum (pre' ++ [a + b', c] ++ suf'), (pre' ++ [a + b', c] ++ suf').length)
              (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
            nlinarith)
          obtain ⟨hcop, hlen, hsum⟩ := ih (pre' ++ [a + b', c] ++ suf') hlt qa h2
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_eq]; omega), hsum.trans (by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
            nlinarith)⟩
        · have hsum_eq : pnatValSum (pre' ++ [a, pb' + c] ++ suf') = pnatValSum b := by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe,
              hpb', hsum_b']; omega
          have hlt : Prod.Lex (· < ·) (· < ·)
              (pnatValSum (pre' ++ [a, pb' + c] ++ suf'), (pre' ++ [a, pb' + c] ++ suf').length)
              (pnatValSum b, b.length) := by
            rw [hsum_eq]; exact Prod.Lex.right _ (by
              simp only [hpre_eq, List.length_append, List.length_cons] at hlen_b
              rw [hlen_b]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          obtain ⟨q', hmem, _⟩ := mem_scalePolyList h3
          obtain ⟨hcop, hlen, hsum⟩ := ih (pre' ++ [a, pb' + c] ++ suf') hlt (q', qa.2) hmem
          exact ⟨hcop, hlen.trans (by simp [hlen_b, hpre_eq]; omega), hsum.trans hsum_eq.le⟩

/-- Every tuple `a` emitted by `PaperLib.PowerSeries.houReduce` has all entries coprime to `p`. -/
theorem houReduce_coprime {p : ℕ} (hp : 1 < p) (b : List ℕ+) {q : Polynomial ℤ} {a : List ℕ+}
    (h : (q, a) ∈ houReduce p hp b) : ∀ x ∈ a, ¬ p ∣ (x : ℕ) :=
  (houReduce_mem_props hp b (q, a) h).1

/-- Every tuple `a` emitted by `PaperLib.PowerSeries.houReduce` has length at most `b.length`. -/
theorem houReduce_length_le {p : ℕ} (hp : 1 < p) (b : List ℕ+) {q : Polynomial ℤ} {a : List ℕ+}
    (h : (q, a) ∈ houReduce p hp b) : a.length ≤ b.length :=
  (houReduce_mem_props hp b (q, a) h).2.1

/-- Every tuple `a` emitted by `PaperLib.PowerSeries.houReduce` has entry sum at most
`pnatValSum b`. -/
theorem houReduce_sum_le {p : ℕ} (hp : 1 < p) (b : List ℕ+) {q : Polynomial ℤ} {a : List ℕ+}
    (h : (q, a) ∈ houReduce p hp b) : pnatValSum a ≤ pnatValSum b :=
  (houReduce_mem_props hp b (q, a) h).2.2

private lemma lacunaryH_eq_sum_houReduce_int {p : ℕ} (hp : 1 < p) (b : List ℕ+) :
    lacunaryH p b ℤ =
      ((houReduce p hp b).map fun qa ↦ (qa.1 : ℤ⟦X⟧) * lacunaryH p qa.2 ℤ).sum := by
  have hmap_int : ∀ q : Polynomial ℤ, q.map (Int.castRingHom ℤ) = q := fun q ↦ by ext; simp
  refine (InvImage.wf (fun x : List ℕ+ ↦ (pnatValSum x, x.length))
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)).induction
    (C := fun b ↦ lacunaryH p b ℤ =
      ((houReduce p hp b).map fun qa ↦ (qa.1 : ℤ⟦X⟧) * lacunaryH p qa.2 ℤ).sum) b ?_
  intro b ih; conv_rhs => rw [houReduce]
  cases hsplit : splitFirstDvd p b with
  | none => simp
  | some s =>
    rcases s with ⟨⟨pre, pb', suf⟩, hb_eq, hdvd⟩; dsimp only
    set b' : ℕ+ := ⟨(pb' : ℕ) / p,
      Nat.div_pos (Nat.le_of_dvd pb'.pos hdvd) (zero_lt_one.trans hp)⟩
    have hpb' : (pb' : ℕ) = p * (b' : ℕ) := (Nat.mul_div_cancel' hdvd).symm
    have hb'_pos : 0 < (b' : ℕ) := b'.pos
    have hsum_b : pnatValSum b = pnatValSum pre + p * (b' : ℕ) + pnatValSum suf := by
      rw [hb_eq]; simp [hpb', add_assoc]
    have hlen_b : b.length = pre.length + 1 + suf.length := by rw [hb_eq]; simp; omega
    cases hpre : splitLastPNat pre with
    | inl hnl =>
      rcases hnl with ⟨hpre_nil⟩
      cases suf with
      | nil =>
        have hb_eq' : b = [pb'] := by simpa [hpre_nil] using hb_eq
        have hlt1 : Prod.Lex (· < ·) (· < ·) (pnatValSum [b'], [b'].length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [hpre_nil, pnatValSum_nil, zero_add, add_zero] at hsum_b
          simp only [pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
        conv_lhs => rw [hb_eq']
        rw [hou_step_singleton hp hpb' ℤ, ih [b'] hlt1]
        dsimp only [b']; simp [lacunaryH_nil, sub_eq_add_neg]
      | cons c suf' =>
        have hb_eq' : b = pb' :: c :: suf' := by simpa [hpre_nil] using hb_eq
        have hlt1 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum ([b', c] ++ suf'), ([b', c] ++ suf').length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [hpre_nil, pnatValSum_nil, zero_add, pnatValSum_cons] at hsum_b
          simp only [List.cons_append, pnatValSum_cons, pnatValSum_append, pnatValSum_nil]
          nlinarith)
        have hlt2 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum ([pb' + c] ++ suf'), ([pb' + c] ++ suf').length)
            (pnatValSum b, b.length) := by
          have hsum_eq : pnatValSum ([pb' + c] ++ suf') = pnatValSum b := by
            simp only [hpre_nil, pnatValSum_nil, zero_add, pnatValSum_cons] at hsum_b
            simp only [List.cons_append, List.nil_append, pnatValSum_cons, PNat.add_coe, hpb',
              hsum_b]; omega
          rw [hsum_eq]; exact Prod.Lex.right _ (by
            simp only [hpre_nil, List.length_nil, zero_add, List.length_cons] at hlen_b
            rw [hlen_b]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        have hstep := hou_step_head hp hpb' c suf' ℤ
        simp only [List.cons_append, List.nil_append] at hstep
        have ih1 := ih ([b', c] ++ suf') hlt1
        have ih2 := ih ([pb' + c] ++ suf') hlt2
        simp only [List.cons_append, List.nil_append] at ih1 ih2
        conv_lhs => rw [hb_eq']
        rw [hstep, ih1, ih2]
        dsimp only [b']
        rw [List.map_append, List.sum_append]
        have hsc := eval_scalePolyList (c := (-1 : Polynomial ℤ))
          (l := houReduce p hp ([pb' + c] ++ suf')) (p := p) ℤ
        simp only [hmap_int, List.cons_append, List.nil_append] at hsc ⊢
        rw [hsc]
        simp only [Polynomial.coe_neg, Polynomial.coe_one, neg_mul, one_mul, sub_eq_add_neg]
        rfl
    | inr hnr =>
      rcases hnr with ⟨⟨pre', a⟩, hpre_eq⟩
      have hsum_b' : pnatValSum b = pnatValSum pre' + (a : ℕ) + p * (b' : ℕ) + pnatValSum suf := by
        simpa [hpre_eq, pnatValSum_append, add_assoc] using hsum_b
      cases suf with
      | nil =>
        simp only [pnatValSum_nil, add_zero] at hsum_b'
        have hb_eq' : b = pre' ++ [a, pb'] := by simpa [hpre_eq, List.append_assoc] using hb_eq
        have hlt1 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum (pre' ++ [a, b']), (pre' ++ [a, b']).length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
        have hlt2 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum (pre' ++ [a + b']), (pre' ++ [a + b']).length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
          nlinarith)
        have hlt3 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum (pre' ++ [a]), (pre' ++ [a]).length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
        conv_lhs => rw [hb_eq']
        rw [hou_step_tail hp pre' a hpb' ℤ, ih _ hlt1, ih _ hlt2, ih _ hlt3,
          List.map_append, List.map_append, List.sum_append, List.sum_append]
        have hsc := eval_scalePolyList (c := -(Polynomial.X : Polynomial ℤ) ^ (b' : ℕ))
          (l := houReduce p hp (pre' ++ [a])) (p := p) ℤ
        simp only [hmap_int] at hsc; rw [hsc]; dsimp only [b']; simp [sub_eq_add_neg, add_assoc]
      | cons c suf' =>
        simp only [pnatValSum_cons] at hsum_b'
        have hb_eq' : b = pre' ++ [a, pb', c] ++ suf' := by
          simpa [hpre_eq, List.append_assoc] using hb_eq
        have hlt1 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum (pre' ++ [a, b', c] ++ suf'), (pre' ++ [a, b', c] ++ suf').length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero]; nlinarith)
        have hlt2 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum (pre' ++ [a + b', c] ++ suf'), (pre' ++ [a + b', c] ++ suf').length)
            (pnatValSum b, b.length) := Prod.Lex.left _ _ (by
          simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe]
          nlinarith)
        have hlt3 : Prod.Lex (· < ·) (· < ·)
            (pnatValSum (pre' ++ [a, pb' + c] ++ suf'), (pre' ++ [a, pb' + c] ++ suf').length)
            (pnatValSum b, b.length) := by
          have hsum_eq : pnatValSum (pre' ++ [a, pb' + c] ++ suf') = pnatValSum b := by
            simp only [pnatValSum_append, pnatValSum_cons, pnatValSum_nil, add_zero, PNat.add_coe,
              hpb', hsum_b']; omega
          rw [hsum_eq]; exact Prod.Lex.right _ (by
            simp only [hpre_eq, List.length_append, List.length_cons] at hlen_b
            rw [hlen_b]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        conv_lhs => rw [hb_eq']
        rw [hou_step_middle hp pre' a hpb' c suf' ℤ, ih _ hlt1, ih _ hlt2, ih _ hlt3,
          List.map_append, List.map_append, List.sum_append, List.sum_append]
        have hsc := eval_scalePolyList (c := (-1 : Polynomial ℤ))
          (l := houReduce p hp (pre' ++ [a, pb' + c] ++ suf')) (p := p) ℤ
        simp only [hmap_int] at hsc; rw [hsc]; dsimp only [b']
        simp [sub_eq_add_neg, add_assoc]

/-- **Hou reduction expansion**: for any `1 < p`, `b : List ℕ+`, and commutative ring `R`,
`PaperLib.PowerSeries.lacunaryH p b R` equals the `R[X]`-linear combination produced by
`PaperLib.PowerSeries.houReduce p hp b`. -/
theorem lacunaryH_eq_sum_houReduce {p : ℕ} (hp : 1 < p) (b : List ℕ+)
    (R : Type*) [CommRing R] :
    lacunaryH p b R =
      ((houReduce p hp b).map fun qa ↦
        ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) * lacunaryH p qa.2 R).sum := by
  have hZ := congrArg (PowerSeries.map (Int.castRingHom R)) (lacunaryH_eq_sum_houReduce_int hp b)
  rw [map_lacunaryH, map_list_sum] at hZ
  refine hZ.trans ?_; congr 1; rw [List.map_map]
  refine List.map_congr_left fun qa _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [map_mul, map_lacunaryH]; congr 1; ext n; simp

/-- **Existence of $p$-coprime reduction**: every `PaperLib.PowerSeries.lacunaryH p b R`
(for `1 < p`) is a finite $\mathbb{Z}[X]$-linear combination of $p$-coprime series
`PaperLib.PowerSeries.lacunaryH p a R` with `a.length ≤ b.length` and
`pnatValSum a ≤ pnatValSum b`. -/
theorem exists_lacunaryH_eq_sum_coprime {p : ℕ} (hp : 1 < p) (b : List ℕ+) :
    ∃ l : List (Polynomial ℤ × List ℕ+),
      (∀ qa ∈ l, (∀ x ∈ qa.2, ¬ p ∣ (x : ℕ)) ∧
        qa.2.length ≤ b.length ∧ pnatValSum qa.2 ≤ pnatValSum b) ∧
      ∀ (R : Type*) [CommRing R],
        lacunaryH p b R =
          (l.map fun qa ↦
            ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) *
              lacunaryH p qa.2 R).sum :=
  ⟨houReduce p hp b,
    fun _ hqa ↦ ⟨houReduce_coprime hp b hqa, houReduce_length_le hp b hqa,
      houReduce_sum_le hp b hqa⟩,
    fun R _ ↦ lacunaryH_eq_sum_houReduce hp b R⟩

private lemma list_multinomial_replicate_one (K : ℕ) :
    ((List.replicate K (1 : ℕ+)).map PNat.val).multinomial = K.factorial := by
  have hprod :=
    PaperLib.List.prod_factorial_mul_multinomial ((List.replicate K (1 : ℕ+)).map PNat.val)
  have hmap : ((List.replicate K (1 : ℕ+)).map PNat.val) = List.replicate K 1 := by
    simp [List.map_replicate]
  rw [hmap] at hprod ⊢
  have hfac : ((List.replicate K 1).map Nat.factorial).prod = 1 := by simp [List.map_replicate]
  have hsum : (List.replicate K 1).sum = K := by simp
  rw [hfac, one_mul, hsum] at hprod; exact hprod

/-- **$p$-coprime decomposition of $\Phi_p(X)^K$**: for `1 < p` and `K : ℕ`, there is a finite
list of pairs `(q, a)` with each `a` $p$-coprime, `a.length < K`, and `pnatValSum a ≤ K` such
that over every commutative ring `R`,
$\Phi_p(X)^K = K!\,H_{1,\dots,1}(X) + \sum_{(q, a)} q(X)\,H_a(X)$. -/
theorem lacunaryPhi_pow_eq_factorial_mul_add_sum_coprime {p : ℕ} (hp : 1 < p) (K : ℕ) :
    ∃ l : List (Polynomial ℤ × List ℕ+),
      (∀ qa ∈ l, (∀ x ∈ qa.2, ¬ p ∣ (x : ℕ)) ∧
        qa.2.length < K ∧ pnatValSum qa.2 ≤ K) ∧
      ∀ (R : Type*) [CommRing R],
        lacunaryPhi p R ^ K =
          (K.factorial : R⟦X⟧) * lacunaryH p (List.replicate K 1) R +
            (l.map fun qa ↦
              ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) *
                lacunaryH p qa.2 R).sum := by
  classical
  let rep := List.replicate K (1 : ℕ+)
  have hrep_mem : rep ∈ pnatCompositions K := by
    rw [mem_pnatCompositions]; simp [rep, List.map_replicate]
  let rest : Finset (List ℕ+) := (pnatCompositions K).erase rep
  let l : List (Polynomial ℤ × List ℕ+) :=
    (rest.toList.map fun b ↦
      scalePolyList ((b.map PNat.val).multinomial : Polynomial ℤ) (houReduce p hp b)).flatten
  refine ⟨l, ?_, ?_⟩
  · intro qa hqa
    simp only [l, List.mem_flatten, List.mem_map, Finset.mem_toList] at hqa
    obtain ⟨sub, ⟨b, hb_mem, rfl⟩, hmem⟩ := hqa
    obtain ⟨q', hmem', _⟩ := mem_scalePolyList hmem
    have hb_ne : b ≠ rep := (Finset.mem_erase.1 hb_mem).1
    have hb_comp : b ∈ pnatCompositions K := (Finset.mem_erase.1 hb_mem).2
    have hb_sum : pnatValSum b = K := mem_pnatCompositions.1 hb_comp
    have hlen_le : b.length ≤ K := hb_sum ▸ length_le_pnatValSum b
    have hlen_lt : b.length < K := by
      refine lt_of_le_of_ne hlen_le fun hlen_eq ↦ hb_ne ?_
      have heq := eq_replicate_one_of_length_eq_pnatValSum (hlen_eq.trans hb_sum.symm)
      rwa [hlen_eq] at heq
    exact ⟨houReduce_coprime hp b hmem',
      (houReduce_length_le hp b hmem').trans_lt hlen_lt,
      (houReduce_sum_le hp b hmem').trans hb_sum.le⟩
  · intro R _
    rw [lacunaryPhi_pow_eq_sum_lacunaryH hp K R]
    rw [← Finset.add_sum_erase (pnatCompositions K)
      (fun b ↦ (b.map PNat.val).multinomial • lacunaryH p b R) hrep_mem]
    congr 1
    · rw [list_multinomial_replicate_one, nsmul_eq_mul]
    · have hl_eval :
          (l.map fun qa ↦
              ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) *
                lacunaryH p qa.2 R).sum =
            ∑ b ∈ rest, (b.map PNat.val).multinomial • lacunaryH p b R := by
        dsimp only [l]; rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
        have hsum_eq :
            (rest.toList.map fun b ↦
              ((scalePolyList ((b.map PNat.val).multinomial : Polynomial ℤ)
                  (houReduce p hp b)).map fun qa ↦
                ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) *
                  lacunaryH p qa.2 R).sum).sum =
              (rest.toList.map fun b ↦
                (b.map PNat.val).multinomial • lacunaryH p b R).sum := by
          congr 1
          refine List.map_congr_left fun b _ ↦ ?_
          rw [eval_scalePolyList, ← lacunaryH_eq_sum_houReduce hp b R, nsmul_eq_mul]
          have hcast :
              ((((((b.map PNat.val).multinomial : Polynomial ℤ)).map (Int.castRingHom R) :
                  Polynomial R) : R⟦X⟧)) = ((b.map PNat.val).multinomial : R⟦X⟧) := by
            change Polynomial.coeToPowerSeries.ringHom
              (Polynomial.map (Int.castRingHom R) ((b.map PNat.val).multinomial : Polynomial ℤ)) =
              ((b.map PNat.val).multinomial : R⟦X⟧)
            rw [Polynomial.map_natCast, map_natCast]
          rw [hcast]
        calc
          _ = (rest.toList.map fun b ↦
                ((scalePolyList ((b.map PNat.val).multinomial : Polynomial ℤ)
                    (houReduce p hp b)).map fun qa ↦
                  ((qa.1.map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) *
                    lacunaryH p qa.2 R).sum).sum := rfl
          _ = (rest.toList.map fun b ↦
                (b.map PNat.val).multinomial • lacunaryH p b R).sum := hsum_eq
          _ = ∑ b ∈ rest, (b.map PNat.val).multinomial • lacunaryH p b R := by
            rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList rest, Multiset.map_coe,
              Multiset.sum_coe]
      exact hl_eval.symm

end HouTermination

end PaperLib.PowerSeries
