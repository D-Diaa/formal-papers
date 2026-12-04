module

public import PaperLib.Combinatorics.Additive.WeightedZeroSum.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Unit-Weighted Zero-Sum Constants and Extremal Sequences Modulo Odd Integers

Exact evaluations of the unit-weighted Davenport constant $D_{U(n)}(\mathbb{Z}/n\mathbb{Z}) =
\Omega(n) + 1$ and the unit-weighted consecutive zero-sum constant
$C_{U(n)}(\mathbb{Z}/n\mathbb{Z}) = 2^{\Omega(n)}$ for all odd integers $n \ge 1$, together with
divisibility-scaling extremal constructions, coprime-factorization sufficiency criteria, and the
complete recursive characterizations of $D$-extremal (Adhikari--Molla--Paul) and $C$-extremal
(Mondal--Paul--Paul) sequences for $U(n)$ modulo odd squarefree integers $n > 1$.

## Main declarations

* **Prime factor multiplicity bridges**: `Squarefree.cardFactors_eq_card_primeFactors`,
  `ArithmeticFunction.cardFactors_div_of_dvd`.
* **Unit-weighted zero-sum constants modulo odd integers**: `ZMod.weightedDavenportConst_unitSet`,
  `ZMod.weightedConsecZeroSumConst_unitSet`, `ZMod.weightedDavenportConst_unitSet_one`,
  `ZMod.weightedConsecZeroSumConst_unitSet_one`, `ZMod.weightedDavenportConst_unitSet_prime`,
  `ZMod.weightedConsecZeroSumConst_unitSet_prime`, `ZMod.weightedDavenportConst_unitSet_prime_pow`,
  `ZMod.weightedConsecZeroSumConst_unitSet_prime_pow`,
  `ZMod.weightedDavenportConst_unitSet_of_squarefree`,
  `ZMod.weightedConsecZeroSumConst_unitSet_of_squarefree`.
* **Recursive characterizations of unit-weighted extremal sequences**:
  `ZMod.isDExtremalSeq_unitSet_of_scaleDivAddMonoidHom`,
  `ZMod.isCExtremalSeq_unitSet_of_scaleDivAddMonoidHom`,
  `ZMod.isDExtremalSeq_unitSet_iff_of_coprime_div`, `ZMod.isDExtremalSeq_unitSet_of_coprime_div`,
  `ZMod.isDExtremalSeq_unitSet_of_coprime_div_castHom`,
  `ZMod.isCExtremalSeq_unitSet_iff_of_coprime_div`, `ZMod.isCExtremalSeq_unitSet_of_coprime_div`,
  `ZMod.isCExtremalSeq_unitSet_of_coprime_div_castHom`, `ZMod.isDExtremalSeq_unitSet_iff`,
  `ZMod.isDExtremalSeq_unitSet_iff_castHom`, `ZMod.isCExtremalSeq_unitSet_iff`,
  `ZMod.isCExtremalSeq_unitSet_iff_castHom`.
* **Base cases, composite witnesses, and squarefreeness sharpness**:
  `ZMod.isDExtremalSeq_unitSet_one_iff`, `ZMod.isCExtremalSeq_unitSet_one_iff`,
  `ZMod.isDExtremalSeq_unitSet_prime_iff`, `ZMod.isCExtremalSeq_unitSet_prime_iff`,
  `ZMod.unitExtremal_zmod_fifteen_witness`, `ZMod.unitExtremal_zmod_nine_sharpness`.
-/

public section

open scoped List

/-! ### 1. Prime factor multiplicity bridges -/

namespace Squarefree

/-- For any squarefree natural number $n$, the prime factor count with multiplicity
`ArithmeticFunction.cardFactors n` ($\Omega(n)$) equals the number of distinct prime divisors
`n.primeFactors.card` ($\omega(n)$). -/
theorem cardFactors_eq_card_primeFactors {n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.cardFactors n = n.primeFactors.card :=
  ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr
    hn).symm.trans ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors

end Squarefree

namespace ArithmeticFunction

/-- Dividing a nonzero natural number $n$ by a prime divisor $p \mid n$ decreases
`ArithmeticFunction.cardFactors` ($\Omega$) by $1$. -/
theorem cardFactors_div_of_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hdvd : p ∣ n) :
    cardFactors (n / p) + 1 = cardFactors n := by
  have hdiv_ne : n / p ≠ 0 := fun h0 ↦ hn (by rw [← Nat.div_mul_cancel hdvd, h0, zero_mul])
  calc
    cardFactors (n / p) + 1
        = cardFactors (n / p) + cardFactors p := by rw [cardFactors_apply_prime hp]
    _ = cardFactors (n / p * p) := (cardFactors_mul hdiv_ne hp.ne_zero).symm
    _ = cardFactors n := by rw [Nat.div_mul_cancel hdvd]

end ArithmeticFunction

/-! ### Private combinatorial and arithmetic helpers -/

private lemma odd_pos {n : ℕ} (hn : Odd n) : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega

private lemma squarefree_coprime_div {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime)
    (hdvd : p ∣ n) : p.Coprime (n / p) := by
  rw [hp.coprime_iff_not_dvd]; rintro ⟨k, hk⟩
  refine hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨k, ?_⟩))
  calc n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
    _ = p * p * k := by rw [hk, mul_assoc]

private lemma length_eq_length_filter_add {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.length = (L.filter p).length + (L.filter (fun x ↦ !p x)).length
  | [] => rfl
  | x :: L => by
    have ih := length_eq_length_filter_add p L
    cases hpx : p x <;> simp [List.filter, hpx, ih] <;> omega

private lemma perm_filter_append_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.Perm (L.filter p ++ L.filter (fun x ↦ !p x))
  | [] => List.Perm.nil
  | x :: L => by
    have ih := perm_filter_append_not p L
    cases hpx : p x with
    | false => simpa [List.filter, hpx] using (ih.cons x).trans List.perm_middle.symm
    | true => simpa [List.filter, hpx] using ih.cons x

private lemma exists_fin_ne_of_one_lt_length_filter {α : Type*} (b : α → Bool) :
    ∀ L : List α, 1 < (L.filter b).length →
      ∃ i j : Fin L.length, i ≠ j ∧ b L[i] = true ∧ b L[j] = true
  | [], h => by simp at h
  | x :: xs, h => by
    cases hbx : b x with
    | false =>
      obtain ⟨i, j, hij, hi, hj⟩ := exists_fin_ne_of_one_lt_length_filter b xs
        (by simpa [List.filter, hbx] using h)
      exact ⟨i.succ, j.succ, fun heq ↦ hij (Fin.succ_inj.mp heq), hi, hj⟩
    | true =>
      have hpos : 0 < (xs.filter b).length := by simpa [List.filter, hbx] using h
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (xs.filter b) (List.length_pos_iff.mp hpos)
      obtain ⟨hzxs, hbz⟩ := List.mem_filter.mp hz
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzxs
      exact ⟨0, ⟨k + 1, Nat.succ_lt_succ hk⟩, (Fin.succ_ne_zero ⟨k, hk⟩).symm, hbx, hbz⟩

private lemma infix_append_singleton_append {α : Type*} {S₁ S₂ W : List α} {y : α}
    (h : W <:+: S₁ ++ [y] ++ S₂) :
    W <:+: S₁ ∨ W <:+: S₂ ∨
      ∃ W₁ W₂ : List α, W = W₁ ++ [y] ++ W₂ ∧ W₁ <:+ S₁ ∧ W₂ <+: S₂ := by
  obtain ⟨L, R, hLR⟩ := h
  have hEq : (L ++ W) ++ R = S₁ ++ (y :: S₂) := by simpa [List.append_assoc] using hLR
  rcases List.append_eq_append_iff.mp hEq with ⟨U, rfl, -⟩ | ⟨V, hLW, hyS₂⟩
  · exact Or.inl ⟨L, U, by simp [List.append_assoc]⟩
  · cases V with
    | nil => exact Or.inl ⟨L, [], by simpa using hLW⟩
    | cons z V' =>
      simp only [List.cons_append, List.cons.injEq] at hyS₂; obtain ⟨rfl, rfl⟩ := hyS₂
      rcases List.append_eq_append_iff.mp hLW with ⟨W₁, rfl, hW⟩ | ⟨L', rfl, hyV'⟩
      · exact Or.inr (Or.inr ⟨W₁, V', by simpa [List.append_assoc] using hW, ⟨L, rfl⟩, ⟨R, rfl⟩⟩)
      · cases L' with
        | nil => exact Or.inr (Or.inr ⟨[], V', by simpa using hyV'.symm, ⟨S₁, by simp⟩, ⟨R, rfl⟩⟩)
        | cons u L'' =>
          simp only [List.cons_append, List.cons.injEq] at hyV'; obtain ⟨-, rfl⟩ := hyV'
          exact Or.inr (Or.inl ⟨L'', R, by simp [List.append_assoc]⟩)

namespace ZMod

private lemma not_isWeightedZeroSumSeq_unitSet_of_perm_cons {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hdvd : p ∣ n) {W U : List (ZMod n)} {y : ZMod n}
    (hperm : W.Perm (y :: U)) (hy : ¬ ((p : ZMod n) ∣ y))
    (hU : ∀ x ∈ U, (p : ZMod n) ∣ x) :
    ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) W := by
  intro hW
  let π := ZMod.castHom hdvd (ZMod p)
  have hWp : AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) ((y :: U).map π) := by
    rw [← image_castHom_unitSet hdvd]; exact (hW.perm hperm).map_ringHom π
  have hy0 : π y ≠ 0 := mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mpr hy
  have hfilt_eq : ((y :: U).map π).filter (· ≠ 0) = [π y] := by
    have hU0 : (U.map π).filter (· ≠ 0) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have hxz : π x = 0 := (natCast_dvd_iff_castHom_eq_zero hdvd x).mp (hU x hx)
      simp [hxz]
    rw [List.map_cons, List.filter_cons_of_pos (by simpa using hy0), hU0]
  have hsingle : AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) [π y] := by
    rw [← hfilt_eq]; exact hWp.filter_ne_zero (by rw [hfilt_eq]; exact List.cons_ne_nil _ _)
  obtain ⟨a, ha, hay⟩ := AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hsingle
  have hmul : a * π y = 0 := by simpa [smul_eq_mul] using hay
  exact hp.ne_one (zero_mem_unitSet_iff.mp
    (hmul ▸ mul_mem_unitSet ha ((mem_unitSet_prime_iff hp).mpr hy0)))

private lemma not_hasWeightedZeroSumSubseq_unitSet_of_perm_cons {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hdvd : p ∣ n) {S T : List (ZMod n)} {y : ZMod n}
    (hperm : S.Perm (y :: T)) (hy : ¬ ((p : ZMod n) ∣ y))
    (hT_dvd : ∀ x ∈ T, (p : ZMod n) ∣ x)
    (hT_not : ¬ AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) T) :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) S := by
  rw [hperm.hasWeightedZeroSumSubseq_iff_of_perm, AddCommMonoid.hasWeightedZeroSumSubseq_iff]
  rintro ⟨W, hWsub, hWwzs⟩
  cases hWsub with
  | cons _ hsub =>
    exact hT_not (AddCommMonoid.hasWeightedZeroSumSubseq_iff.mpr ⟨W, hsub, hWwzs⟩)
  | cons_cons _ hsub =>
    exact not_isWeightedZeroSumSeq_unitSet_of_perm_cons hp hdvd List.Perm.rfl hy
      (fun x hx ↦ hT_dvd x (hsub.subset hx)) hWwzs

private lemma not_hasWeightedZeroSumInfix_unitSet_append_singleton_append {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hdvd : p ∣ n) {S₁ S₂ : List (ZMod n)} {y : ZMod n}
    (hy : ¬ ((p : ZMod n) ∣ y))
    (hS₁_dvd : ∀ x ∈ S₁, (p : ZMod n) ∣ x) (hS₂_dvd : ∀ x ∈ S₂, (p : ZMod n) ∣ x)
    (hS₁_not : ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSet n) S₁)
    (hS₂_not : ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSet n) S₂) :
    ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSet n) (S₁ ++ [y] ++ S₂) := by
  rw [AddCommMonoid.hasWeightedZeroSumInfix_iff]
  rintro ⟨W, hWinf, hWwzs⟩
  rcases infix_append_singleton_append hWinf with h₁ | h₂ | ⟨W₁, W₂, rfl, hW₁, hW₂⟩
  · exact hS₁_not (AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨W, h₁, hWwzs⟩)
  · exact hS₂_not (AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨W, h₂, hWwzs⟩)
  · have hperm : (W₁ ++ [y] ++ W₂).Perm (y :: (W₁ ++ W₂)) := by
      rw [List.append_assoc]
      exact List.perm_middle
    refine not_isWeightedZeroSumSeq_unitSet_of_perm_cons hp hdvd hperm hy ?_ hWwzs
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hS₁_dvd x (hW₁.subset hx₁)
    · exact hS₂_dvd x (hW₂.subset hx₂)

private lemma exists_prime_dvd_length_filter_castHom_le_one {n : ℕ} (hn : Odd n) (hn1 : 1 < n)
    {S : List (ZMod n)} (hnot : ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S) :
    ∃ p : ℕ, p.Prime ∧ ∃ hdvd : p ∣ n,
      (S.filter (fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0))).length ≤ 1 := by
  by_contra! hall
  refine hnot (isWeightedZeroSumSeq_unitSet_of_forall_prime_not_dvd hn hn1 fun p hp hdvd ↦ ?_)
  obtain ⟨i, j, hij, hi, hj⟩ := exists_fin_ne_of_one_lt_length_filter _ S (hall p hp hdvd)
  exact ⟨i, j, hij, mt (natCast_dvd_iff_castHom_eq_zero hdvd S[i]).mp (of_decide_eq_true hi),
    mt (natCast_dvd_iff_castHom_eq_zero hdvd S[j]).mp (of_decide_eq_true hj)⟩

private lemma dvd_of_filter_castHom_length_eq_zero {n p : ℕ} (hdvd : p ∣ n) {B : List (ZMod n)}
    (hlen : (B.filter (fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0))).length = 0) :
    ∀ x ∈ B, (p : ZMod n) ∣ x := by
  have hempty := List.length_eq_zero_iff.mp hlen
  exact fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr
    (not_not.mp (mt decide_eq_true (List.filter_eq_nil_iff.mp hempty x hx)))

private lemma dvd_of_mem_filter_not_castHom {n p : ℕ} (hdvd : p ∣ n) (S : List (ZMod n)) :
    ∀ x ∈ S.filter (fun x ↦ !decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)),
      (p : ZMod n) ∣ x := by
  intro x hx
  have hbx : (!decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)) = true := (List.mem_filter.mp hx).2
  cases h : decide (ZMod.castHom hdvd (ZMod p) x ≠ 0) with
  | false => exact (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (not_not.mp (of_decide_eq_false h))
  | true => rw [h] at hbx; exact absurd hbx (by decide)

private lemma dvd_of_mem_map_scaleDiv {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (T : List (ZMod (n / d))) : ∀ x ∈ T.map (scaleDivAddMonoidHom hd), (d : ZMod n) ∣ x := by
  intro x hx; obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
  exact natCast_dvd_scaleDivAddMonoidHom hd z

private lemma prime_not_dvd_one_zmod {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) :
    ¬ ((p : ZMod n) ∣ (1 : ZMod n)) := by
  rw [natCast_dvd_iff_castHom_eq_zero hdvd, map_one]; have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero

/-! ### 2. Unit-weighted zero-sum constants modulo odd integers -/

/-- Exact evaluation of the unit-weighted Davenport constant modulo any odd integer $n \ge 1$:
$D_{U(n)}(\mathbb{Z}/n\mathbb{Z}) = \Omega(n) + 1$, where $\Omega(n)$ is
`ArithmeticFunction.cardFactors n`. -/
theorem weightedDavenportConst_unitSet {n : ℕ} (hn : Odd n) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (unitSet n) =
      ArithmeticFunction.cardFactors n + 1 := by
  suffices ∀ t n : ℕ, Odd n → ArithmeticFunction.cardFactors n = t →
      AddCommMonoid.weightedDavenportConst (ZMod n) (unitSet n) = t + 1 from
    this (ArithmeticFunction.cardFactors n) n hn rfl
  intro t
  induction t with
  | zero =>
    intro n hn ht
    have hn0 : 0 < n := odd_pos hn
    rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp ht with rfl | rfl
    · exact absurd rfl hn0.ne'
    · exact AddCommMonoid.weightedDavenportConst_eq_one_iff.mpr (zero_mem_unitSet_iff.mpr rfl)
  | succ t ih =>
    intro n hn ht
    have hn0 : 0 < n := odd_pos hn
    have : NeZero n := ⟨hn0.ne'⟩
    have hn1 : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    refine (AddCommMonoid.weightedDavenportConst_eq_iff (unitSet_nonempty n)).mpr
      ⟨by omega, ?_, ?_⟩
    · intro S hSlen
      by_contra hnot
      have hnwzs : ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S :=
        fun hwzs ↦ hnot hwzs.hasWeightedZeroSumSubseq
      obtain ⟨p, hp, hdvd, hflen⟩ :=
        exists_prime_dvd_length_filter_castHom_le_one hn hn1 hnwzs
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨(odd_pos hm_odd).ne'⟩
      have hmt : ArithmeticFunction.cardFactors (n / p) = t := by
        have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
        omega
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      let T : List (ZMod n) := S.filter (fun x ↦ !b x)
      have hTlen : t + 1 ≤ T.length := by
        have hsum := length_eq_length_filter_add b S
        change S.length = (S.filter b).length + T.length at hsum
        change (S.filter b).length ≤ 1 at hflen
        omega
      obtain ⟨T', hT'eq⟩ := exists_map_scaleDivAddMonoidHom hdvd
        (dvd_of_mem_filter_not_castHom hdvd S)
      have hT'len : AddCommMonoid.weightedDavenportConst (ZMod (n / p)) (unitSet (n / p)) ≤
          T'.length := by
        rw [ih (n / p) hm_odd hmt]
        have hlen_eq : T.length = T'.length := by
          change (S.filter (fun x ↦ !b x)).length = T'.length
          rw [hT'eq, List.length_map]
        omega
      have hT'sub : AddCommMonoid.HasWeightedZeroSumSubseq (unitSet (n / p)) T' :=
        AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le
          (unitSet_nonempty (n / p)) hT'len
      have hTsub : AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) T := by
        change AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) (S.filter (fun x ↦ !b x))
        rw [hT'eq, hasWeightedZeroSumSubseq_unitSet_map_scaleDivAddMonoidHom_iff hdvd]
        exact hT'sub
      exact hnot (hTsub.sublist (List.filter_sublist))
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1.ne'
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have hmt : ArithmeticFunction.cardFactors (n / p) = t := by
        have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
        omega
      have hlt : t < AddCommMonoid.weightedDavenportConst (ZMod (n / p)) (unitSet (n / p)) := by
        rw [ih (n / p) hm_odd hmt]
        omega
      obtain ⟨T', hT'len, hT'not⟩ :=
        AddCommMonoid.exists_not_hasWeightedZeroSumSubseq_of_lt_weightedDavenportConst hlt
      let T := T'.map (scaleDivAddMonoidHom hdvd)
      refine ⟨(1 : ZMod n) :: T, by simp [T, hT'len],
        not_hasWeightedZeroSumSubseq_unitSet_of_perm_cons hp hdvd List.Perm.rfl
          (prime_not_dvd_one_zmod hp hdvd) (dvd_of_mem_map_scaleDiv hdvd T') ?_⟩
      rwa [hasWeightedZeroSumSubseq_unitSet_map_scaleDivAddMonoidHom_iff hdvd]

/-- Exact evaluation of the unit-weighted consecutive zero-sum constant modulo any odd integer
$n \ge 1$: $C_{U(n)}(\mathbb{Z}/n\mathbb{Z}) = 2^{\Omega(n)}$, where $\Omega(n)$ is
`ArithmeticFunction.cardFactors n`. -/
theorem weightedConsecZeroSumConst_unitSet {n : ℕ} (hn : Odd n) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (unitSet n) =
      2 ^ ArithmeticFunction.cardFactors n := by
  suffices ∀ t n : ℕ, Odd n → ArithmeticFunction.cardFactors n = t →
      AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (unitSet n) = 2 ^ t from
    this (ArithmeticFunction.cardFactors n) n hn rfl
  intro t
  induction t with
  | zero =>
    intro n hn ht
    have hn0 : 0 < n := odd_pos hn
    rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp ht with rfl | rfl
    · exact absurd rfl hn0.ne'
    · exact AddCommMonoid.weightedConsecZeroSumConst_eq_one_iff.mpr (zero_mem_unitSet_iff.mpr rfl)
  | succ t ih =>
    intro n hn ht
    have hn0 : 0 < n := odd_pos hn
    have : NeZero n := ⟨hn0.ne'⟩
    have hn1 : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    have hpow_pos : 0 < 2 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by decide))
    refine (AddCommMonoid.weightedConsecZeroSumConst_eq_iff (unitSet_nonempty n)).mpr
      ⟨by positivity, ?_, ?_⟩
    · intro S hSlen
      by_contra hnot
      have hnwzs : ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S :=
        fun hwzs ↦ hnot hwzs.hasWeightedZeroSumInfix
      obtain ⟨p, hp, hdvd, hflen⟩ :=
        exists_prime_dvd_length_filter_castHom_le_one hn hn1 hnwzs
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have : NeZero (n / p) := ⟨(odd_pos hm_odd).ne'⟩
      have hmt : ArithmeticFunction.cardFactors (n / p) = t := by
        have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
        omega
      let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
      let B₁ := S.take (2 ^ t)
      let B₂ := S.drop (2 ^ t)
      have h2t : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
      have hf_sum : (B₁.filter b).length + (B₂.filter b).length ≤ 1 := by
        have h1 : (S.filter b).length ≤ 1 := hflen
        rwa [← List.take_append_drop (2 ^ t) S, List.filter_append, List.length_append] at h1
      have hexB : ∃ B : List (ZMod n), B <:+: S ∧ B.length = 2 ^ t ∧ (B.filter b).length = 0 := by
        by_cases hB₁0 : (B₁.filter b).length = 0
        · exact ⟨B₁, (List.take_prefix (2 ^ t) S).isInfix, by simp [B₁, hSlen, h2t], hB₁0⟩
        · exact ⟨B₂, (List.drop_suffix (2 ^ t) S).isInfix, by simp [B₂, hSlen, h2t], by omega⟩
      obtain ⟨B, hBinf, hBlen, hBf0⟩ := hexB
      obtain ⟨B', hB'eq⟩ := exists_map_scaleDivAddMonoidHom hdvd
        (dvd_of_filter_castHom_length_eq_zero hdvd hBf0)
      have hB'len : AddCommMonoid.weightedConsecZeroSumConst (ZMod (n / p)) (unitSet (n / p)) ≤
          B'.length := by
        rw [ih (n / p) hm_odd hmt]; have : B.length = B'.length := by simp [hB'eq]
        omega
      have hB'inf : AddCommMonoid.HasWeightedZeroSumInfix (unitSet (n / p)) B' :=
        AddCommMonoid.hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le
          (unitSet_nonempty (n / p)) hB'len
      have hB_wzs : AddCommMonoid.HasWeightedZeroSumInfix (unitSet n) B := by
        rw [hB'eq, hasWeightedZeroSumInfix_unitSet_map_scaleDivAddMonoidHom_iff hdvd]
        exact hB'inf
      exact hnot (hB_wzs.infix hBinf)
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1.ne'
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have hmt : ArithmeticFunction.cardFactors (n / p) = t := by
        have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
        omega
      have hlt : 2 ^ t - 1 <
          AddCommMonoid.weightedConsecZeroSumConst (ZMod (n / p)) (unitSet (n / p)) := by
        rw [ih (n / p) hm_odd hmt]; omega
      obtain ⟨T', hT'len, hT'not⟩ :=
        AddCommMonoid.exists_not_hasWeightedZeroSumInfix_of_lt_weightedConsecZeroSumConst hlt
      let T := T'.map (scaleDivAddMonoidHom hdvd)
      have hTnot : ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSet n) T := by
        rwa [hasWeightedZeroSumInfix_unitSet_map_scaleDivAddMonoidHom_iff hdvd]
      refine ⟨T ++ [(1 : ZMod n)] ++ T, ?_,
        not_hasWeightedZeroSumInfix_unitSet_append_singleton_append hp hdvd
          (prime_not_dvd_one_zmod hp hdvd) (dvd_of_mem_map_scaleDiv hdvd T')
          (dvd_of_mem_map_scaleDiv hdvd T') hTnot hTnot⟩
      have h2t : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
      simp only [List.length_append, List.length_singleton, List.length_map, T, hT'len, h2t]
      omega

/-- Modulo $1$, the unit-weighted Davenport constant equals $1$. -/
@[simp] theorem weightedDavenportConst_unitSet_one :
    AddCommMonoid.weightedDavenportConst (ZMod 1) (unitSet 1) = 1 := by
  simpa using weightedDavenportConst_unitSet odd_one

/-- Modulo $1$, the unit-weighted consecutive zero-sum constant equals $1$. -/
@[simp] theorem weightedConsecZeroSumConst_unitSet_one :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod 1) (unitSet 1) = 1 := by
  simpa using weightedConsecZeroSumConst_unitSet odd_one

/-- For every odd prime $p$, $D_{U(p)}(\mathbb{Z}/p\mathbb{Z}) = 2$. -/
theorem weightedDavenportConst_unitSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    AddCommMonoid.weightedDavenportConst (ZMod p) (unitSet p) = 2 := by
  rw [weightedDavenportConst_unitSet hodd, ArithmeticFunction.cardFactors_apply_prime hp]

/-- For every odd prime $p$, $C_{U(p)}(\mathbb{Z}/p\mathbb{Z}) = 2$. -/
theorem weightedConsecZeroSumConst_unitSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod p) (unitSet p) = 2 := by
  rw [weightedConsecZeroSumConst_unitSet hodd, ArithmeticFunction.cardFactors_apply_prime hp]
  rfl

/-- For every odd prime $p$ and $k \in \mathbb{N}$,
$D_{U(p^k)}(\mathbb{Z}/p^k\mathbb{Z}) = k + 1$. -/
theorem weightedDavenportConst_unitSet_prime_pow {p k : ℕ} (hp : p.Prime) (hodd : Odd p) :
    AddCommMonoid.weightedDavenportConst (ZMod (p ^ k)) (unitSet (p ^ k)) = k + 1 := by
  rw [weightedDavenportConst_unitSet hodd.pow, ArithmeticFunction.cardFactors_apply_prime_pow hp]

/-- For every odd prime $p$ and $k \in \mathbb{N}$,
$C_{U(p^k)}(\mathbb{Z}/p^k\mathbb{Z}) = 2^k$. -/
theorem weightedConsecZeroSumConst_unitSet_prime_pow {p k : ℕ} (hp : p.Prime) (hodd : Odd p) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod (p ^ k)) (unitSet (p ^ k)) = 2 ^ k := by
  rw [weightedConsecZeroSumConst_unitSet hodd.pow,
    ArithmeticFunction.cardFactors_apply_prime_pow hp]

/-- For every odd squarefree integer $n$,
$D_{U(n)}(\mathbb{Z}/n\mathbb{Z}) = |\mathrm{primeFactors}(n)| + 1$. -/
theorem weightedDavenportConst_unitSet_of_squarefree {n : ℕ} (hn : Odd n) (hsq : Squarefree n) :
    AddCommMonoid.weightedDavenportConst (ZMod n) (unitSet n) = n.primeFactors.card + 1 := by
  rw [weightedDavenportConst_unitSet hn, hsq.cardFactors_eq_card_primeFactors]

/-- For every odd squarefree integer $n$,
$C_{U(n)}(\mathbb{Z}/n\mathbb{Z}) = 2^{|\mathrm{primeFactors}(n)|}$. -/
theorem weightedConsecZeroSumConst_unitSet_of_squarefree {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod n) (unitSet n) = 2 ^ n.primeFactors.card := by
  rw [weightedConsecZeroSumConst_unitSet hn, hsq.cardFactors_eq_card_primeFactors]

/-! ### 3. Recursive characterizations of unit-weighted extremal sequences -/

/-- General divisibility-scaling construction of $D$-extremal sequences modulo any odd integer $n$
(requiring no coprimality between $p$ and $n / p$): if $p \mid n$ is prime, $p \nmid y$ in
$\mathbb{Z}/n\mathbb{Z}$, and $T$ is $D$-extremal for $U(n / p)$ in $\mathbb{Z}/(n / p)\mathbb{Z}$,
then any permutation of $y :: T.\mathrm{map}(\mu_p)$ is $D$-extremal for $U(n)$ in
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem isDExtremalSeq_unitSet_of_scaleDivAddMonoidHom {n p : ℕ} [NeZero n] (hn : Odd n)
    (hp : p.Prime) (hdvd : p ∣ n) {S : List (ZMod n)} {T : List (ZMod (n / p))} {y : ZMod n}
    (hperm : S.Perm (y :: T.map (scaleDivAddMonoidHom hdvd))) (hy : ¬ ((p : ZMod n) ∣ y))
    (hext : AddCommMonoid.IsDExtremalSeq (unitSet (n / p)) T) :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S := by
  rw [AddCommMonoid.isDExtremalSeq_iff] at hext ⊢
  obtain ⟨hlen, hnot⟩ := hext
  have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  rw [weightedDavenportConst_unitSet hm_odd] at hlen
  have hdiv := ArithmeticFunction.cardFactors_div_of_dvd (NeZero.ne n) hp hdvd
  refine ⟨?_, not_hasWeightedZeroSumSubseq_unitSet_of_perm_cons hp hdvd hperm hy
    (dvd_of_mem_map_scaleDiv hdvd T) ?_⟩
  · rw [weightedDavenportConst_unitSet hn, hperm.length_eq, List.length_cons, List.length_map]
    omega
  · rwa [hasWeightedZeroSumSubseq_unitSet_map_scaleDivAddMonoidHom_iff hdvd]

/-- General divisibility-scaling construction of $C$-extremal sequences modulo any odd integer $n$
(requiring no coprimality between $p$ and $n / p$): if $p \mid n$ is prime, $p \nmid y$ in
$\mathbb{Z}/n\mathbb{Z}$, and $T_1, T_2$ are $C$-extremal for $U(n / p)$ in
$\mathbb{Z}/(n / p)\mathbb{Z}$, then $T_1.\mathrm{map}(\mu_p) \mathbin{++} [y] \mathbin{++}
T_2.\mathrm{map}(\mu_p)$ is $C$-extremal for $U(n)$ in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem isCExtremalSeq_unitSet_of_scaleDivAddMonoidHom {n p : ℕ} [NeZero n] (hn : Odd n)
    (hp : p.Prime) (hdvd : p ∣ n) {S : List (ZMod n)} {T₁ T₂ : List (ZMod (n / p))} {y : ZMod n}
    (hS : S = T₁.map (scaleDivAddMonoidHom hdvd) ++ [y] ++ T₂.map (scaleDivAddMonoidHom hdvd))
    (hy : ¬ ((p : ZMod n) ∣ y))
    (hext₁ : AddCommMonoid.IsCExtremalSeq (unitSet (n / p)) T₁)
    (hext₂ : AddCommMonoid.IsCExtremalSeq (unitSet (n / p)) T₂) :
    AddCommMonoid.IsCExtremalSeq (unitSet n) S := by
  subst hS
  rw [AddCommMonoid.isCExtremalSeq_iff] at hext₁ hext₂ ⊢
  obtain ⟨hlen₁, hnot₁⟩ := hext₁; obtain ⟨hlen₂, hnot₂⟩ := hext₂
  have hm_odd : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  rw [weightedConsecZeroSumConst_unitSet hm_odd] at hlen₁ hlen₂
  have hdiv := ArithmeticFunction.cardFactors_div_of_dvd (NeZero.ne n) hp hdvd
  have hpow : 2 ^ ArithmeticFunction.cardFactors n =
      2 ^ ArithmeticFunction.cardFactors (n / p) +
        2 ^ ArithmeticFunction.cardFactors (n / p) := by rw [← hdiv]; ring
  refine ⟨?_, not_hasWeightedZeroSumInfix_unitSet_append_singleton_append hp hdvd hy
    (dvd_of_mem_map_scaleDiv hdvd T₁) (dvd_of_mem_map_scaleDiv hdvd T₂) ?_ ?_⟩
  · rw [weightedConsecZeroSumConst_unitSet hn, hpow]
    simp only [List.length_append, List.length_singleton, List.length_map]; omega
  · rwa [hasWeightedZeroSumInfix_unitSet_map_scaleDivAddMonoidHom_iff hdvd]
  · rwa [hasWeightedZeroSumInfix_unitSet_map_scaleDivAddMonoidHom_iff hdvd]

/-- Exact coprime-prime-divisor transfer (`iff`) for $D$-extremal sequences: when $n$ is odd,
$p \mid n$ is prime with $\gcd(p, n / p) = 1$, $S$ is a permutation of $y :: T$, $p \nmid y$, and
$p \mid x$ for all $x \in T$, $S$ is $D$-extremal for $U(n)$ in $\mathbb{Z}/n\mathbb{Z}$ if and
only if the reduction of $T$ modulo $n / p$ is $D$-extremal for $U(n / p)$ in
$\mathbb{Z}/(n / p)\mathbb{Z}$. -/
theorem isDExtremalSeq_unitSet_iff_of_coprime_div {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) (hcop : p.Coprime (n / p)) {S T : List (ZMod n)} {y : ZMod n}
    (hperm : S.Perm (y :: T)) (hy : ¬ ((p : ZMod n) ∣ y))
    (hT : ∀ x ∈ T, (p : ZMod n) ∣ x) :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S ↔
      AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
        (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
  have hn0 : 0 < n := odd_pos hn
  have : NeZero n := ⟨hn0.ne'⟩
  let hm := Nat.div_dvd_of_dvd hdvd
  let πm := ZMod.castHom hm (ZMod (n / p))
  have hm_odd : Odd (n / p) := hn.of_dvd_nat hm
  have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
  rw [hperm.isDExtremalSeq_iff, AddCommMonoid.isDExtremalSeq_iff,
    AddCommMonoid.isDExtremalSeq_iff, weightedDavenportConst_unitSet hn,
    weightedDavenportConst_unitSet hm_odd]
  refine ⟨fun ⟨hlen, hnot⟩ ↦ ⟨by simp only [List.length_cons, List.length_map] at hlen ⊢; omega,
    fun hsub ↦ ?_⟩,
    fun ⟨hlen, hnot⟩ ↦ ⟨by simp only [List.length_cons, List.length_map] at hlen ⊢; omega, ?_⟩⟩
  · have hTsub : AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) T :=
      hasWeightedZeroSumSubseq_of_dvd_div_of_coprime hdvd hcop hT
        (image_castHom_unitSet hm).symm.subset hsub
    exact hnot (hTsub.sublist (List.sublist_cons_self y T))
  · refine not_hasWeightedZeroSumSubseq_unitSet_of_perm_cons hp hdvd List.Perm.rfl hy hT
      fun hTsub ↦ hnot ?_
    rw [← image_castHom_unitSet hm]
    exact hTsub.map_ringHom πm

/-- Sufficiency of the recursive $D$-extremal decomposition under coprime prime factorization: if
$n$ is odd, $p \mid n$ is prime with $\gcd(p, n / p) = 1$, $S$ is a permutation of $y :: T$ with
$p \nmid y$ and $p \mid x$ for every $x \in T$, and the reduction of $T$ modulo $n / p$ is
$D$-extremal for $U(n / p)$, then $S$ is $D$-extremal for $U(n)$. -/
theorem isDExtremalSeq_unitSet_of_coprime_div {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) (hcop : p.Coprime (n / p)) {S T : List (ZMod n)} {y : ZMod n}
    (hperm : S.Perm (y :: T)) (hy : ¬ ((p : ZMod n) ∣ y))
    (hT : ∀ x ∈ T, (p : ZMod n) ∣ x)
    (hext : AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
      (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S :=
  (isDExtremalSeq_unitSet_iff_of_coprime_div hn hp hdvd hcop hperm hy hT).mpr hext

/-- `ZMod.castHom`-vanishing form of `ZMod.isDExtremalSeq_unitSet_of_coprime_div`. -/
theorem isDExtremalSeq_unitSet_of_coprime_div_castHom {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) (hcop : p.Coprime (n / p)) {S T : List (ZMod n)} {y : ZMod n}
    (hperm : S.Perm (y :: T)) (hy : ZMod.castHom hdvd (ZMod p) y ≠ 0)
    (hT : ∀ x ∈ T, ZMod.castHom hdvd (ZMod p) x = 0)
    (hext : AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
      (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S :=
  isDExtremalSeq_unitSet_of_coprime_div hn hp hdvd hcop hperm
    (mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mp hy)
    (fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (hT x hx)) hext

/-- Exact coprime-prime-divisor transfer (`iff`) for $C$-extremal sequences: when $n$ is odd,
$p \mid n$ is prime with $\gcd(p, n / p) = 1$, $S = S_1 \mathbin{++} [y] \mathbin{++} S_2$ with
$p \nmid y$ and $p \mid x$ for all $x \in S_1$ and $x \in S_2$, $S$ is $C$-extremal for $U(n)$ in
$\mathbb{Z}/n\mathbb{Z}$ if and only if the reductions of both $S_1$ and $S_2$ modulo $n / p$ are
$C$-extremal for $U(n / p)$ in $\mathbb{Z}/(n / p)\mathbb{Z}$. -/
theorem isCExtremalSeq_unitSet_iff_of_coprime_div {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) (hcop : p.Coprime (n / p)) {S S₁ S₂ : List (ZMod n)} {y : ZMod n}
    (hS : S = S₁ ++ [y] ++ S₂) (hy : ¬ ((p : ZMod n) ∣ y))
    (hS₁ : ∀ x ∈ S₁, (p : ZMod n) ∣ x) (hS₂ : ∀ x ∈ S₂, (p : ZMod n) ∣ x) :
    AddCommMonoid.IsCExtremalSeq (unitSet n) S ↔
      AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
          (S₁.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) ∧
        AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
          (S₂.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
  subst hS
  have hn0 : 0 < n := odd_pos hn
  have : NeZero n := ⟨hn0.ne'⟩
  let hm := Nat.div_dvd_of_dvd hdvd
  let πm := ZMod.castHom hm (ZMod (n / p))
  have hm_odd : Odd (n / p) := hn.of_dvd_nat hm
  have : NeZero (n / p) := ⟨(odd_pos hm_odd).ne'⟩
  have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
  let r := 2 ^ ArithmeticFunction.cardFactors (n / p)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hpow : 2 ^ ArithmeticFunction.cardFactors n = r + r := by
    dsimp only [r]
    rw [← hdiv]
    ring
  rw [AddCommMonoid.isCExtremalSeq_iff, AddCommMonoid.isCExtremalSeq_iff,
    AddCommMonoid.isCExtremalSeq_iff, weightedConsecZeroSumConst_unitSet hn,
    weightedConsecZeroSumConst_unitSet hm_odd, hpow]
  refine ⟨fun ⟨hlen, hnot⟩ ↦ ?_, fun ⟨⟨hlen₁, hnot₁⟩, ⟨hlen₂, hnot₂⟩⟩ ↦ ?_⟩
  · have hside : ∀ L : List (ZMod n), L <:+: S₁ ++ [y] ++ S₂ → (∀ x ∈ L, (p : ZMod n) ∣ x) →
        ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSet (n / p)) (L.map πm) ∧ L.length < r := by
      intro L hLinf hLdvd
      have hLnot : ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSet (n / p)) (L.map πm) :=
        fun hinf ↦ hnot ((hasWeightedZeroSumInfix_of_dvd_div_of_coprime hdvd hcop hLdvd
          (image_castHom_unitSet hm).symm.subset hinf).infix hLinf)
      refine ⟨hLnot, not_le.mp fun hge ↦ hLnot ?_⟩
      refine AddCommMonoid.hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le
        (unitSet_nonempty (n / p)) ?_
      rw [weightedConsecZeroSumConst_unitSet hm_odd, List.length_map]; exact hge
    obtain ⟨hnot₁, hle₁⟩ := hside S₁ ⟨[], [y] ++ S₂, by simp⟩ hS₁
    obtain ⟨hnot₂, hle₂⟩ := hside S₂ ⟨S₁ ++ [y], [], by simp [List.append_assoc]⟩ hS₂
    simp only [List.length_append, List.length_singleton, List.length_map] at hlen ⊢
    exact ⟨⟨by omega, hnot₁⟩, ⟨by omega, hnot₂⟩⟩
  · refine ⟨?_, not_hasWeightedZeroSumInfix_unitSet_append_singleton_append hp hdvd hy hS₁ hS₂
      (fun hinf ↦ hnot₁ ((image_castHom_unitSet hm) ▸ hinf.map_ringHom πm))
      (fun hinf ↦ hnot₂ ((image_castHom_unitSet hm) ▸ hinf.map_ringHom πm))⟩
    simp only [List.length_append, List.length_singleton, List.length_map] at hlen₁ hlen₂ ⊢
    omega

/-- Sufficiency of the recursive $C$-extremal decomposition under coprime prime factorization: if
$n$ is odd, $p \mid n$ is prime with $\gcd(p, n / p) = 1$, $S = S_1 \mathbin{++} [y] \mathbin{++}
S_2$ with $p \nmid y$ and $p \mid x$ for every $x \in S_1$ and $x \in S_2$, and the reductions of
both $S_1$ and $S_2$ modulo $n / p$ are $C$-extremal for $U(n / p)$, then $S$ is $C$-extremal for
$U(n)$. -/
theorem isCExtremalSeq_unitSet_of_coprime_div {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) (hcop : p.Coprime (n / p)) {S S₁ S₂ : List (ZMod n)} {y : ZMod n}
    (hS : S = S₁ ++ [y] ++ S₂) (hy : ¬ ((p : ZMod n) ∣ y))
    (hS₁ : ∀ x ∈ S₁, (p : ZMod n) ∣ x) (hS₂ : ∀ x ∈ S₂, (p : ZMod n) ∣ x)
    (hext₁ : AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
      (S₁.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))))
    (hext₂ : AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
      (S₂.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.IsCExtremalSeq (unitSet n) S :=
  (isCExtremalSeq_unitSet_iff_of_coprime_div hn hp hdvd hcop hS hy hS₁ hS₂).mpr ⟨hext₁, hext₂⟩

/-- `ZMod.castHom`-vanishing form of `ZMod.isCExtremalSeq_unitSet_of_coprime_div`. -/
theorem isCExtremalSeq_unitSet_of_coprime_div_castHom {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) (hcop : p.Coprime (n / p)) {S S₁ S₂ : List (ZMod n)} {y : ZMod n}
    (hS : S = S₁ ++ [y] ++ S₂) (hy : ZMod.castHom hdvd (ZMod p) y ≠ 0)
    (hS₁ : ∀ x ∈ S₁, ZMod.castHom hdvd (ZMod p) x = 0)
    (hS₂ : ∀ x ∈ S₂, ZMod.castHom hdvd (ZMod p) x = 0)
    (hext₁ : AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
      (S₁.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))))
    (hext₂ : AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
      (S₂.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p))))) :
    AddCommMonoid.IsCExtremalSeq (unitSet n) S :=
  isCExtremalSeq_unitSet_of_coprime_div hn hp hdvd hcop hS
    (mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mp hy)
    (fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (hS₁ x hx))
    (fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (hS₂ x hx)) hext₁ hext₂

/-- Adhikari--Molla--Paul recursive characterization of $D$-extremal sequences for $U(n)$ modulo an
odd squarefree integer $n > 1$: $S$ is $D$-extremal for $U(n)$ in $\mathbb{Z}/n\mathbb{Z}$ if and
only if there exist a prime divisor $p \mid n$, an element $y \in \mathbb{Z}/n\mathbb{Z}$ not
divisible by $p$, and a sequence $T$ of multiples of $p$ in $\mathbb{Z}/n\mathbb{Z}$ such that $S$
is a permutation of $y :: T$ and the reduction of $T$ modulo $n / p$ is $D$-extremal for
$U(n / p)$. -/
theorem isDExtremalSeq_unitSet_iff {n : ℕ} (hn : Odd n) (hsq : Squarefree n) (hn1 : 1 < n)
    {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S ↔
      ∃ p : ℕ, p.Prime ∧ ∃ hdvd : p ∣ n, ∃ y : ZMod n, ∃ T : List (ZMod n),
        S.Perm (y :: T) ∧ ¬ ((p : ZMod n) ∣ y) ∧ (∀ x ∈ T, (p : ZMod n) ∣ x) ∧
          AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
            (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
  refine ⟨fun hext ↦ ?_, fun ⟨p, hp, hdvd, y, T, hperm, hy, hT, hext⟩ ↦
    isDExtremalSeq_unitSet_of_coprime_div hn hp hdvd (squarefree_coprime_div hsq hp hdvd)
      hperm hy hT hext⟩
  have hn0 : 0 < n := odd_pos hn
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨hlen, hnot⟩ := AddCommMonoid.isDExtremalSeq_iff.mp hext
  rw [weightedDavenportConst_unitSet hn] at hlen
  have hnwzs : ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S :=
    fun hwzs ↦ hnot hwzs.hasWeightedZeroSumSubseq
  obtain ⟨p, hp, hdvd, hflen⟩ := exists_prime_dvd_length_filter_castHom_le_one hn hn1 hnwzs
  have hcop : p.Coprime (n / p) := squarefree_coprime_div hsq hp hdvd
  let hm := Nat.div_dvd_of_dvd hdvd
  let πm := ZMod.castHom hm (ZMod (n / p))
  have hm_odd : Odd (n / p) := hn.of_dvd_nat hm
  have : NeZero (n / p) := ⟨(odd_pos hm_odd).ne'⟩
  let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
  have hf_ne_zero : (S.filter b).length ≠ 0 := fun hf0 ↦ by
    have hSdvd : ∀ x ∈ S, (p : ZMod n) ∣ x := dvd_of_filter_castHom_length_eq_zero hdvd hf0
    have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
    have hsub : AddCommMonoid.HasWeightedZeroSumSubseq (unitSet (n / p)) (S.map πm) :=
      AddCommMonoid.hasWeightedZeroSumSubseq_of_weightedDavenportConst_le (unitSet_nonempty (n / p))
        (by rw [weightedDavenportConst_unitSet hm_odd, List.length_map]; omega)
    exact hnot (hasWeightedZeroSumSubseq_of_dvd_div_of_coprime hdvd hcop hSdvd
      (image_castHom_unitSet hm).symm.subset hsub)
  have hf_eq_one : (S.filter b).length = 1 := by change (S.filter b).length ≤ 1 at hflen; omega
  obtain ⟨y, hy_eq⟩ := List.length_eq_one_iff.mp hf_eq_one
  let T : List (ZMod n) := S.filter (fun x ↦ !b x)
  have hperm : S.Perm (y :: T) := by simpa [hy_eq, T] using perm_filter_append_not b S
  have hy : ¬ ((p : ZMod n) ∣ y) := by
    have hymem : y ∈ S.filter b := hy_eq ▸ List.mem_singleton_self y
    exact mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mp
      (of_decide_eq_true (List.mem_filter.mp hymem).2)
  have hT : ∀ x ∈ T, (p : ZMod n) ∣ x := dvd_of_mem_filter_not_castHom hdvd S
  exact ⟨p, hp, hdvd, y, T, hperm, hy, hT,
    (isDExtremalSeq_unitSet_iff_of_coprime_div hn hp hdvd hcop hperm hy hT).mp hext⟩

/-- `ZMod.castHom`-vanishing form of `ZMod.isDExtremalSeq_unitSet_iff`. -/
theorem isDExtremalSeq_unitSet_iff_castHom {n : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hn1 : 1 < n) {S : List (ZMod n)} :
    AddCommMonoid.IsDExtremalSeq (unitSet n) S ↔
      ∃ p : ℕ, p.Prime ∧ ∃ hdvd : p ∣ n, ∃ y : ZMod n, ∃ T : List (ZMod n),
        S.Perm (y :: T) ∧ ZMod.castHom hdvd (ZMod p) y ≠ 0 ∧
          (∀ x ∈ T, ZMod.castHom hdvd (ZMod p) x = 0) ∧
          AddCommMonoid.IsDExtremalSeq (unitSet (n / p))
            (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
  rw [isDExtremalSeq_unitSet_iff hn hsq hn1]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hdvd, y, T, hperm, hy, hT, hext⟩
    exact ⟨p, hp, hdvd, y, T, hperm, mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mpr hy,
      fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mp (hT x hx), hext⟩
  · rintro ⟨p, hp, hdvd, y, T, hperm, hy, hT, hext⟩
    exact ⟨p, hp, hdvd, y, T, hperm, mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mp hy,
      fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (hT x hx), hext⟩

/-- Mondal--Paul--Paul recursive characterization of $C$-extremal sequences for $U(n)$ modulo an
odd squarefree integer $n > 1$: $S$ is $C$-extremal for $U(n)$ in $\mathbb{Z}/n\mathbb{Z}$ if and
only if there exist a prime divisor $p \mid n$, an element $y \in \mathbb{Z}/n\mathbb{Z}$ not
divisible by $p$, and sequences $S_1, S_2$ of multiples of $p$ in $\mathbb{Z}/n\mathbb{Z}$ such
that $S = S_1 \mathbin{++} [y] \mathbin{++} S_2$ and the reductions of both $S_1$ and $S_2$ modulo
$n / p$ are $C$-extremal for $U(n / p)$. -/
theorem isCExtremalSeq_unitSet_iff {n : ℕ} (hn : Odd n) (hsq : Squarefree n) (hn1 : 1 < n)
    {S : List (ZMod n)} :
    AddCommMonoid.IsCExtremalSeq (unitSet n) S ↔
      ∃ p : ℕ, p.Prime ∧ ∃ hdvd : p ∣ n, ∃ y : ZMod n, ∃ S₁ S₂ : List (ZMod n),
        S = S₁ ++ [y] ++ S₂ ∧ ¬ ((p : ZMod n) ∣ y) ∧
          (∀ x ∈ S₁, (p : ZMod n) ∣ x) ∧ (∀ x ∈ S₂, (p : ZMod n) ∣ x) ∧
          AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
            (S₁.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) ∧
          AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
            (S₂.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
  refine ⟨fun hext ↦ ?_, fun ⟨p, hp, hdvd, y, S₁, S₂, hS, hy, hS₁, hS₂, hext₁, hext₂⟩ ↦
    isCExtremalSeq_unitSet_of_coprime_div hn hp hdvd (squarefree_coprime_div hsq hp hdvd)
      hS hy hS₁ hS₂ hext₁ hext₂⟩
  have hn0 : 0 < n := odd_pos hn
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨hlen, hnot⟩ := AddCommMonoid.isCExtremalSeq_iff.mp hext
  rw [weightedConsecZeroSumConst_unitSet hn] at hlen
  obtain ⟨p, hp, hdvd, hflen⟩ := exists_prime_dvd_length_filter_castHom_le_one hn hn1
    (fun hwzs ↦ hnot hwzs.hasWeightedZeroSumInfix)
  have hcop : p.Coprime (n / p) := squarefree_coprime_div hsq hp hdvd
  let hm := Nat.div_dvd_of_dvd hdvd
  let πm := ZMod.castHom hm (ZMod (n / p))
  have hm_odd : Odd (n / p) := hn.of_dvd_nat hm
  have : NeZero (n / p) := ⟨(odd_pos hm_odd).ne'⟩
  have hdiv := ArithmeticFunction.cardFactors_div_of_dvd hn0.ne' hp hdvd
  let r := 2 ^ ArithmeticFunction.cardFactors (n / p)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hpow : 2 ^ ArithmeticFunction.cardFactors n = r + r := by dsimp only [r]; rw [← hdiv]; ring
  have hSlen : S.length = (r - 1) + 1 + (r - 1) := by omega
  let S₁ := S.take (r - 1)
  let y := S[r - 1]'(by omega)
  let S₂ := S.drop r
  have htake_r : S₁ ++ [y] = S.take r := by
    have h1 : S.take ((r - 1) + 1) = S₁ ++ [y] := by simp [S₁, y]
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [hr_eq] at h1; exact h1.symm
  have hS_eq : S = S₁ ++ [y] ++ S₂ := by rw [htake_r]; exact (List.take_append_drop r S).symm
  have hS₁_len : S₁.length = r - 1 := by simp [S₁, hSlen]
  have hS₂_len : S₂.length = r - 1 := by simp only [S₂, List.length_drop, hSlen]; omega
  let b : ZMod n → Bool := fun x ↦ decide (ZMod.castHom hdvd (ZMod p) x ≠ 0)
  have hy : ¬ ((p : ZMod n) ∣ y) := by
    intro hy_dvd
    have hby : b y = false :=
      decide_eq_false (not_not.mpr ((natCast_dvd_iff_castHom_eq_zero hdvd y).mp hy_dvd))
    have hf_split : (S₁.filter b).length + (S₂.filter b).length ≤ 1 := by
      have h1 : (S.filter b).length ≤ 1 := hflen
      rw [hS_eq, List.filter_append, List.filter_append, List.length_append,
        List.length_append] at h1
      simpa [List.filter, hby] using h1
    have hexB : ∃ B : List (ZMod n), B <:+: S ∧ B.length = r ∧ (B.filter b).length = 0 := by
      by_cases hS₁0 : (S₁.filter b).length = 0
      · refine ⟨S₁ ++ [y], ⟨[], S₂, by simpa [List.append_assoc] using hS_eq.symm⟩,
          by simp [hS₁_len]; omega, ?_⟩
        rw [List.filter_append, List.filter_cons_of_neg (by simp [hby]), List.filter_nil,
          List.append_nil]; exact hS₁0
      · refine ⟨[y] ++ S₂, ⟨S₁, [], by simpa [List.append_assoc] using hS_eq.symm⟩,
          by simp [hS₂_len]; omega, ?_⟩
        rw [List.singleton_append, List.filter_cons_of_neg (by simp [hby])]; omega
    obtain ⟨B, hBinf, hBlen, hBf0⟩ := hexB
    have hBdvd : ∀ x ∈ B, (p : ZMod n) ∣ x := dvd_of_filter_castHom_length_eq_zero hdvd hBf0
    have hinf_m : AddCommMonoid.HasWeightedZeroSumInfix (unitSet (n / p)) (B.map πm) :=
      AddCommMonoid.hasWeightedZeroSumInfix_of_weightedConsecZeroSumConst_le
        (unitSet_nonempty (n / p))
        (by rw [weightedConsecZeroSumConst_unitSet hm_odd, List.length_map]; exact hBlen.symm.le)
    exact hnot ((hasWeightedZeroSumInfix_of_dvd_div_of_coprime hdvd hcop hBdvd
      (image_castHom_unitSet hm).symm.subset hinf_m).infix hBinf)
  have hby_true : b y = true :=
    decide_eq_true (mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mpr hy)
  have hf_zero : (S₁.filter b).length + 1 + (S₂.filter b).length ≤ 1 := by
    have h1 : (S.filter b).length ≤ 1 := hflen
    rw [hS_eq, List.filter_append, List.filter_append, List.length_append,
      List.length_append] at h1
    simpa [List.filter, hby_true] using h1
  have hf₁0 : (S₁.filter b).length = 0 := by omega
  have hf₂0 : (S₂.filter b).length = 0 := by omega
  have hS₁_dvd : ∀ x ∈ S₁, (p : ZMod n) ∣ x := dvd_of_filter_castHom_length_eq_zero hdvd hf₁0
  have hS₂_dvd : ∀ x ∈ S₂, (p : ZMod n) ∣ x := dvd_of_filter_castHom_length_eq_zero hdvd hf₂0
  obtain ⟨hext₁, hext₂⟩ :=
    (isCExtremalSeq_unitSet_iff_of_coprime_div hn hp hdvd hcop hS_eq hy hS₁_dvd hS₂_dvd).mp hext
  exact ⟨p, hp, hdvd, y, S₁, S₂, hS_eq, hy, hS₁_dvd, hS₂_dvd, hext₁, hext₂⟩

/-- `ZMod.castHom`-vanishing form of `ZMod.isCExtremalSeq_unitSet_iff`. -/
theorem isCExtremalSeq_unitSet_iff_castHom {n : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hn1 : 1 < n) {S : List (ZMod n)} :
    AddCommMonoid.IsCExtremalSeq (unitSet n) S ↔
      ∃ p : ℕ, p.Prime ∧ ∃ hdvd : p ∣ n, ∃ y : ZMod n, ∃ S₁ S₂ : List (ZMod n),
        S = S₁ ++ [y] ++ S₂ ∧ ZMod.castHom hdvd (ZMod p) y ≠ 0 ∧
          (∀ x ∈ S₁, ZMod.castHom hdvd (ZMod p) x = 0) ∧
          (∀ x ∈ S₂, ZMod.castHom hdvd (ZMod p) x = 0) ∧
          AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
            (S₁.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) ∧
          AddCommMonoid.IsCExtremalSeq (unitSet (n / p))
            (S₂.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)))) := by
  rw [isCExtremalSeq_unitSet_iff hn hsq hn1]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hdvd, y, S₁, S₂, hS, hy, hS₁, hS₂, hext₁, hext₂⟩
    exact ⟨p, hp, hdvd, y, S₁, S₂, hS, mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mpr hy,
      fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mp (hS₁ x hx),
      fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mp (hS₂ x hx), hext₁, hext₂⟩
  · rintro ⟨p, hp, hdvd, y, S₁, S₂, hS, hy, hS₁, hS₂, hext₁, hext₂⟩
    exact ⟨p, hp, hdvd, y, S₁, S₂, hS, mt (natCast_dvd_iff_castHom_eq_zero hdvd y).mp hy,
      fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (hS₁ x hx),
      fun x hx ↦ (natCast_dvd_iff_castHom_eq_zero hdvd x).mpr (hS₂ x hx), hext₁, hext₂⟩

/-! ### 4. Base cases, composite witnesses, and squarefreeness sharpness -/

/-- Modulo $1$, the empty list is the unique $D$-extremal sequence for $U(1)$. -/
@[simp] theorem isDExtremalSeq_unitSet_one_iff {S : List (ZMod 1)} :
    AddCommMonoid.IsDExtremalSeq (unitSet 1) S ↔ S = [] := by
  rw [AddCommMonoid.isDExtremalSeq_iff, weightedDavenportConst_unitSet_one]
  refine ⟨fun ⟨hlen, _⟩ ↦ List.length_eq_zero_iff.mp (by omega), ?_⟩
  rintro rfl
  exact ⟨rfl, AddCommMonoid.not_hasWeightedZeroSumSubseq_nil _⟩

/-- Modulo $1$, the empty list is the unique $C$-extremal sequence for $U(1)$. -/
@[simp] theorem isCExtremalSeq_unitSet_one_iff {S : List (ZMod 1)} :
    AddCommMonoid.IsCExtremalSeq (unitSet 1) S ↔ S = [] := by
  rw [AddCommMonoid.isCExtremalSeq_iff, weightedConsecZeroSumConst_unitSet_one]
  refine ⟨fun ⟨hlen, _⟩ ↦ List.length_eq_zero_iff.mp (by omega), ?_⟩
  rintro rfl
  exact ⟨rfl, AddCommMonoid.not_hasWeightedZeroSumInfix_nil _⟩

/-- Modulo an odd prime $p$, a sequence $S$ is $D$-extremal for $U(p)$ if and only if $S = [y]$
for some unit $y \in U(p)$. -/
theorem isDExtremalSeq_unitSet_prime_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (unitSet p) S ↔ ∃ y ∈ unitSet p, S = [y] := by
  rw [AddCommMonoid.isDExtremalSeq_iff, weightedDavenportConst_unitSet_prime hp hodd]
  refine ⟨fun ⟨hlen, hnot⟩ ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (by omega : S.length = 1)
    have hy0 : y ≠ 0 :=
      AddCommMonoid.ne_zero_of_mem_of_not_hasWeightedZeroSumSubseq (unitSet_nonempty p) hnot
        (List.mem_singleton_self y)
    exact ⟨y, (mem_unitSet_prime_iff hp).mpr hy0, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [AddCommMonoid.hasWeightedZeroSumSubseq_singleton_iff]
    rintro ⟨a, ha, hay⟩
    have h0 : (0 : ZMod p) ∈ unitSet p := by
      have hmul : a * y = 0 := by simpa [smul_eq_mul] using hay
      exact hmul ▸ mul_mem_unitSet ha hy
    exact hp.ne_one (zero_mem_unitSet_iff.mp h0)

/-- Modulo an odd prime $p$, a sequence $S$ is $C$-extremal for $U(p)$ if and only if $S = [y]$
for some unit $y \in U(p)$. -/
theorem isCExtremalSeq_unitSet_prime_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsCExtremalSeq (unitSet p) S ↔ ∃ y ∈ unitSet p, S = [y] := by
  rw [← isDExtremalSeq_unitSet_prime_iff hp hodd, AddCommMonoid.isCExtremalSeq_iff,
    AddCommMonoid.isDExtremalSeq_iff, weightedConsecZeroSumConst_unitSet_prime hp hodd,
    weightedDavenportConst_unitSet_prime hp hodd]
  refine and_congr_right fun hlen ↦ not_congr ?_
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (by omega : S.length = 1)
  simp

/-- Non-degenerate composite squarefree benchmark on $\mathbb{Z}/15\mathbb{Z}$ ($15 = 3 \cdot 5$):
$D_{U(15)}(\mathbb{Z}/15\mathbb{Z}) = 3$, $C_{U(15)}(\mathbb{Z}/15\mathbb{Z}) = 4$, $[1, 3]$ is
$D$-extremal for $U(15)$, $[3, 1, 3]$ is $C$-extremal for $U(15)$, and $[3, 3, 1]$ is not
$C$-extremal for $U(15)$. -/
theorem unitExtremal_zmod_fifteen_witness :
    AddCommMonoid.weightedDavenportConst (ZMod 15) (unitSet 15) = 3 ∧
      AddCommMonoid.weightedConsecZeroSumConst (ZMod 15) (unitSet 15) = 4 ∧
      AddCommMonoid.IsDExtremalSeq (unitSet 15) ([1, 3] : List (ZMod 15)) ∧
      AddCommMonoid.IsCExtremalSeq (unitSet 15) ([3, 1, 3] : List (ZMod 15)) ∧
      ¬ AddCommMonoid.IsCExtremalSeq (unitSet 15) ([3, 3, 1] : List (ZMod 15)) := by
  have hodd15 : Odd 15 := ⟨7, by norm_num⟩
  have hodd5 : Odd 5 := ⟨2, by norm_num⟩
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hdvd3 : 3 ∣ 15 := by decide
  have h3_dvd : ∀ x ∈ ([3] : List (ZMod 15)), (3 : ZMod 15) ∣ x :=
    fun _ hx ↦ List.mem_singleton.mp hx ▸ dvd_rfl
  have h5D : AddCommMonoid.IsDExtremalSeq (unitSet 5) ([3] : List (ZMod 5)) :=
    (isDExtremalSeq_unitSet_prime_iff hp5 hodd5).mpr ⟨3, by decide, rfl⟩
  have h5C : AddCommMonoid.IsCExtremalSeq (unitSet 5) ([3] : List (ZMod 5)) :=
    (isCExtremalSeq_unitSet_prime_iff hp5 hodd5).mpr ⟨3, by decide, rfl⟩
  have hcf : ArithmeticFunction.cardFactors 15 = 2 := by
    simpa [hp3, hp5] using ArithmeticFunction.cardFactors_mul (m := 3) (n := 5)
      (by decide) (by decide)
  have hmap5 : ([3] : List (ZMod 15)).map
      (ZMod.castHom (Nat.div_dvd_of_dvd hdvd3) (ZMod (15 / 3))) = ([3] : List (ZMod 5)) := by
    rw [List.map_singleton, map_ofNat]
  refine ⟨by rw [weightedDavenportConst_unitSet hodd15, hcf],
    by rw [weightedConsecZeroSumConst_unitSet hodd15, hcf]; rfl,
    isDExtremalSeq_unitSet_of_coprime_div hodd15 hp3 hdvd3 (by decide) List.Perm.rfl
      (prime_not_dvd_one_zmod hp3 hdvd3) h3_dvd (hmap5 ▸ h5D),
    isCExtremalSeq_unitSet_of_coprime_div hodd15 hp3 hdvd3 (by decide) rfl
      (prime_not_dvd_one_zmod hp3 hdvd3) h3_dvd h3_dvd (hmap5 ▸ h5C) (hmap5 ▸ h5C), ?_⟩
  rw [AddCommMonoid.isCExtremalSeq_iff]; rintro ⟨-, hnot⟩
  refine hnot (AddCommMonoid.hasWeightedZeroSumInfix_iff.mpr ⟨[3, 3], ⟨[], [1], rfl⟩, ?_⟩)
  exact AddCommMonoid.isWeightedZeroSumSeq_pair_iff.mpr
    ⟨1, one_mem_unitSet 15, 4, by decide, by decide⟩

/-- Sharpness of the `Squarefree` hypothesis in `ZMod.isDExtremalSeq_unitSet_iff`: on the odd
non-squarefree modulus $n = 9 = 3^2$, $[1, 3]$ is $D$-extremal for $U(9)$ (and $[3, 1, 3]$ is
$C$-extremal for $U(9)$), whereas reducing the multiple-of-$3$ tail $[3]$ along the quotient map
$\mathbb{Z}/9\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$ gives $[0]$, which is not $D$-extremal for
$U(3)$; in fact, no prime divisor $p \mid 9$ satisfies the quotient-reduction condition of
`ZMod.isDExtremalSeq_unitSet_iff` for $S = [1, 3]$. -/
theorem unitExtremal_zmod_nine_sharpness :
    ¬ Squarefree 9 ∧
      AddCommMonoid.IsDExtremalSeq (unitSet 9) ([1, 3] : List (ZMod 9)) ∧
      AddCommMonoid.IsCExtremalSeq (unitSet 9) ([3, 1, 3] : List (ZMod 9)) ∧
      ([3] : List (ZMod 9)).map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) = [0] ∧
      ¬ AddCommMonoid.IsDExtremalSeq (unitSet 3)
          (([3] : List (ZMod 9)).map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))) ∧
      ¬ (∃ p : ℕ, p.Prime ∧ ∃ hdvd : p ∣ 9, ∃ y : ZMod 9, ∃ T : List (ZMod 9),
          ([1, 3] : List (ZMod 9)).Perm (y :: T) ∧ ¬ ((p : ZMod 9) ∣ y) ∧
            (∀ x ∈ T, (p : ZMod 9) ∣ x) ∧
            AddCommMonoid.IsDExtremalSeq (unitSet (9 / p))
              (T.map (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (9 / p))))) := by
  have hodd9 : Odd 9 := ⟨4, by norm_num⟩
  have hodd3 : Odd 3 := ⟨1, by norm_num⟩
  have hp3 : Nat.Prime 3 := by decide
  have hdvd3 : 3 ∣ 9 := by decide
  have h3D : AddCommMonoid.IsDExtremalSeq (unitSet 3) ([1] : List (ZMod 3)) :=
    (isDExtremalSeq_unitSet_prime_iff hp3 hodd3).mpr ⟨1, one_mem_unitSet 3, rfl⟩
  have h3C : AddCommMonoid.IsCExtremalSeq (unitSet 3) ([1] : List (ZMod 3)) :=
    (isCExtremalSeq_unitSet_prime_iff hp3 hodd3).mpr ⟨1, one_mem_unitSet 3, rfl⟩
  have hmap_scale : ([1] : List (ZMod 3)).map (scaleDivAddMonoidHom hdvd3) =
      ([3] : List (ZMod 9)) := by rw [List.map_singleton, scaleDivAddMonoidHom_one]; rfl
  have hmap_cast : ([3] : List (ZMod 9)).map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) =
      [0] := by decide
  have hnot0 : ¬ AddCommMonoid.IsDExtremalSeq (unitSet 3) ([0] : List (ZMod 3)) := by
    rw [isDExtremalSeq_unitSet_prime_iff hp3 hodd3]; rintro ⟨y, hy, hy0⟩
    have h0 : y = 0 := by simpa using hy0.symm
    exact absurd (zero_mem_unitSet_iff.mp (h0 ▸ hy)) (by decide)
  refine ⟨fun hsq ↦ absurd (Nat.isUnit_iff.mp (hsq 3 ⟨1, by decide⟩)) (by decide),
    isDExtremalSeq_unitSet_of_scaleDivAddMonoidHom hodd9 hp3 hdvd3
      (T := ([1] : List (ZMod 3))) (y := 1) (by rw [hmap_scale])
      (prime_not_dvd_one_zmod hp3 hdvd3) h3D,
    isCExtremalSeq_unitSet_of_scaleDivAddMonoidHom hodd9 hp3 hdvd3
      (T₁ := ([1] : List (ZMod 3))) (T₂ := ([1] : List (ZMod 3))) (y := 1)
      (by rw [hmap_scale]; rfl) (prime_not_dvd_one_zmod hp3 hdvd3) h3C h3C,
    hmap_cast, hmap_cast ▸ hnot0, ?_⟩
  rintro ⟨p, hp, hdvd, y, T, hperm, -, hT, hext⟩
  have hp_eq : p = 3 :=
    (by decide : ∀ q ≤ 9, q.Prime → q ∣ 9 → q = 3) p (Nat.le_of_dvd (by decide) hdvd) hp hdvd
  subst hp_eq
  obtain ⟨x, rfl⟩ : ∃ x, T = [x] := List.length_eq_one_iff.mp (by
    have hlen := hperm.length_eq; simp at hlen; omega)
  have hx0 : ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod 3) x = 0 :=
    (natCast_dvd_iff_castHom_eq_zero (Nat.div_dvd_of_dvd hdvd) x).mp
      (hT x (List.mem_singleton_self x))
  rw [List.map_singleton] at hext
  exact hnot0 (hx0 ▸ hext)

end ZMod
