module

public import PaperLib.Combinatorics.PermutationPattern.StanleyWilf

import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.RSK

/-!
# Regev's Monotone Stanley–Wilf Limit

Regev's asymptotic formula `L(12⋯k) = L(k⋯21) = (k - 1)²` for the Stanley–Wilf growth rate of
monotone patterns. The upper bound `|S_n(12⋯k)| ≤ ((k - 1)²)^n` is proved via Patience-Sorting
level colorings and uniqueness of `12`-avoiding Ferrers-board transversals; the lower bound uses
Robinson–Schensted–Knuth on `q × (k - 1)` rectangles, the Frobenius–hook `β`-number identity, and
multinomial peak estimates.

## Main declarations

* `PatternPerm.card_avoidsPattern_increasingPerm_le`: explicit `((k - 1) ^ 2) ^ n` upper bound on
  `12⋯k`-avoiding permutations of length `n` for `k ≥ 2`.
* `PatternPerm.stanleyWilfLimit_increasingPerm`: `L(12⋯k) = (k - 1)²` for all `k ≥ 1`.
* `PatternPerm.stanleyWilfLimit_decreasingPerm`: `L(k⋯21) = (k - 1)²` for all `k ≥ 1`.
* `PatternPerm.regevMonotone_witnesses`: concrete evaluations for `increasingPerm` (`k = 1, 2, 3,
  4`) and `decreasingPerm 4`, together with the finite bound `|S_3(1234)| ≤ 729`.
-/

public section

namespace PatternPerm
section RegevMonotone

/-! ### 1. Upper bound via level colorings and `12`-avoiding transversals -/

private def endChains {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun S ↦ i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧ StrictMonoOn ω S)

private def endLen {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (endChains ω i).sup Finset.card

private lemma singleton_mem_endChains {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) :
    ({i} : Finset (Fin n)) ∈ endChains ω i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    Finset.mem_singleton_self i, fun x hx ↦ (Finset.mem_singleton.mp hx).le, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
  exact absurd hxy (lt_irrefl _)

private lemma one_le_endLen {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) : 1 ≤ endLen ω i := by
  have h := Finset.le_sup (f := Finset.card) (singleton_mem_endChains ω i)
  change (Finset.card {i} : ℕ) ≤ endLen ω i at h; simpa using h

private lemma endLen_le_pred_of_avoids_increasingPerm {n k : ℕ} (hk : 0 < k)
    {ω : Equiv.Perm (Fin n)} (hω : ω.AvoidsPattern (increasingPerm k hk)) (i : Fin n) :
    endLen ω i ≤ k - 1 := by
  obtain ⟨S, hS, hScard⟩ := Finset.exists_mem_eq_sup (endChains ω i)
    ⟨{i}, singleton_mem_endChains ω i⟩ Finset.card
  change endLen ω i = S.card at hScard; rw [hScard]; by_contra! hgt
  obtain ⟨T, hTS, hTk⟩ := Finset.exists_subset_card_eq (by omega : k ≤ S.card)
  have hTk' : T.card = (increasingPerm k hk).size := hTk.trans (size_increasingPerm k hk).symm
  have hmono : StrictMonoOn ω S := (Finset.mem_filter.mp hS).2.2.2
  let e : Fin (increasingPerm k hk).size ↪o Fin n := T.orderEmbOfFin hTk'
  refine hω ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding ω _).mpr ⟨e, fun a b ↦ ?_⟩)
  rw [perm_increasingPerm]; dsimp only
  have haS : e a ∈ S := hTS (Finset.orderEmbOfFin_mem T hTk' a)
  have hbS : e b ∈ S := hTS (Finset.orderEmbOfFin_mem T hTk' b)
  refine ⟨fun hlt ↦ ?_, fun hab ↦ hmono haS hbS (e.strictMono hab)⟩
  by_contra hle; rw [not_lt] at hle
  rcases eq_or_lt_of_le hle with rfl | hba
  · exact lt_irrefl _ hlt
  · exact hlt.asymm (hmono hbS haS (e.strictMono hba))

private lemma endLen_strict_step {n : ℕ} (ω : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hval : ω i < ω j) : endLen ω i + 1 ≤ endLen ω j := by
  obtain ⟨S, hS, hScard⟩ := Finset.exists_mem_eq_sup (endChains ω i)
    ⟨{i}, singleton_mem_endChains ω i⟩ Finset.card
  change endLen ω i = S.card at hScard; rw [hScard]
  obtain ⟨hiS, hle_i, hmono⟩ := (Finset.mem_filter.mp hS).2
  have hj_not : j ∉ S := fun hjS ↦ hij.not_ge (hle_i j hjS)
  have hins_mem : insert j S ∈ endChains ω j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.mem_insert_self j S, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact (hle_i x hxS).trans hij.le
    · rcases Finset.mem_insert.mp hx with rfl | hxS
      · rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact absurd hxy (lt_irrefl _)
        · exact absurd (hxy.trans_le (hle_i y hyS)) hij.not_gt
      · rcases Finset.mem_insert.mp hy with rfl | hyS
        · rcases eq_or_lt_of_le (hle_i x hxS) with rfl | hxi
          · exact hval
          · exact (hmono hxS hiS hxi).trans hval
        · exact hmono hxS hyS hxy
  have hsup := Finset.le_sup (f := Finset.card) hins_mem
  change (insert j S).card ≤ endLen ω j at hsup
  rwa [Finset.card_insert_of_notMem hj_not] at hsup

/-- **Monotone avoidance upper bound**: for every `k ≥ 2` and `n : ℕ`, the number of
`12⋯k`-avoiding permutations of `Fin n` is at most `((k - 1) ^ 2) ^ n`. -/
theorem card_avoidsPattern_increasingPerm_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern (increasingPerm k (by omega))} ≤
      ((k - 1) ^ 2) ^ n := by
  let c₁ (ω : {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern (increasingPerm k (by omega))})
      (i : Fin n) : Fin (k - 1) :=
    ⟨endLen ω.1 i - 1, by
      have h1 := one_le_endLen ω.1 i
      have h2 := endLen_le_pred_of_avoids_increasingPerm (by omega) ω.2 i; omega⟩
  let enc (ω : {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern (increasingPerm k (by omega))}) :
      (Fin n → Fin (k - 1)) × (Fin n → Fin (k - 1)) := (c₁ ω, fun y ↦ c₁ ω (ω.1.symm y))
  have hinj : Function.Injective enc := by
    intro ω₁ ω₂ henc; obtain ⟨hc1, hc2⟩ := Prod.mk.inj henc
    refine Subtype.ext (Equiv.ext fun x₀ ↦ ?_)
    let r := c₁ ω₁ x₀
    let I : Finset (Fin n) := Finset.univ.filter (fun i ↦ c₁ ω₁ i = r)
    let V : Finset (Fin n) := Finset.univ.filter (fun y ↦ c₁ ω₁ (ω₁.1.symm y) = r)
    have hI2 : ∀ i : Fin n, i ∈ I ↔ c₁ ω₂ i = r := fun i ↦ by simp [I, congrFun hc1 i]
    have hV2 : ∀ y : Fin n, y ∈ V ↔ c₁ ω₂ (ω₂.1.symm y) = r := fun y ↦ by
      simp [V, congrFun hc2 y]
    let f₁ : I ≃ V :=
      { toFun := fun x ↦ ⟨ω₁.1 x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [(Finset.mem_filter.mp x.2).2]⟩⟩
        invFun := fun y ↦ ⟨ω₁.1.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp y.2).2⟩⟩
        left_inv := fun x ↦ Subtype.ext (ω₁.1.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (ω₁.1.apply_symm_apply y.1) }
    let f₂ : I ≃ V :=
      { toFun := fun x ↦ ⟨ω₂.1 x.1, (hV2 _).mpr (by simpa using (hI2 x.1).mp x.2)⟩
        invFun := fun y ↦ ⟨ω₂.1.symm y.1, (hI2 _).mpr ((hV2 y.1).mp y.2)⟩
        left_inv := fun x ↦ Subtype.ext (ω₂.1.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (ω₂.1.apply_symm_apply y.1) }
    have hanti1 : Avoids12Transversal f₁ := fun x y hxy ↦ by
      change ω₁.1 y.1 < ω₁.1 x.1; by_contra hle; rw [not_lt] at hle
      have hlt : ω₁.1 x.1 < ω₁.1 y.1 :=
        lt_of_le_of_ne hle fun heq ↦ (Subtype.coe_lt_coe.mpr hxy).ne (ω₁.1.injective heq)
      have hstep := endLen_strict_step ω₁.1 hxy hlt
      have hx_eq := congrArg Fin.val ((Finset.mem_filter.mp x.2).2.trans
        (Finset.mem_filter.mp y.2).2.symm)
      have := one_le_endLen ω₁.1 x.1; have := one_le_endLen ω₁.1 y.1
      dsimp [c₁] at hx_eq; omega
    have hanti2 : Avoids12Transversal f₂ := fun x y hxy ↦ by
      change ω₂.1 y.1 < ω₂.1 x.1; by_contra hle; rw [not_lt] at hle
      have hlt : ω₂.1 x.1 < ω₂.1 y.1 :=
        lt_of_le_of_ne hle fun heq ↦ (Subtype.coe_lt_coe.mpr hxy).ne (ω₂.1.injective heq)
      have hstep := endLen_strict_step ω₂.1 hxy hlt
      have hx_eq := congrArg Fin.val (((hI2 x.1).mp x.2).trans ((hI2 y.1).mp y.2).symm)
      have := one_le_endLen ω₂.1 x.1; have := one_le_endLen ω₂.1 y.1
      dsimp [c₁] at hx_eq; omega
    let F : Fin n → Fin n → Prop := fun _ _ ↦ True
    have hF : IsFerrersBoard F := fun _ _ _ _ _ _ _ ↦ trivial
    have heq_f : f₁ = f₂ :=
      (eq_uniqueAvoids12Transversal hF ⟨f₁, fun _ ↦ trivial⟩ (fun _ ↦ trivial) hanti1).trans
        (eq_uniqueAvoids12Transversal hF ⟨f₁, fun _ ↦ trivial⟩ (fun _ ↦ trivial) hanti2).symm
    exact congrArg Subtype.val
      (DFunLike.congr_fun heq_f ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  refine (Fintype.card_le_of_injective enc hinj).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow, sq]

/-! ### 2. Lower bound via RSK rectangles, Frobenius–hook β-numbers, and multinomial peaks -/

private lemma binom_term_le_peak (A B : ℕ) :
    ∀ j ∈ Finset.range (A + B + 1),
      (A + B).choose j * A ^ j * B ^ (A + B - j) ≤ (A + B).choose A * A ^ A * B ^ B := by
  let T (j : ℕ) : ℕ := (A + B).choose j * A ^ j * B ^ (A + B - j)
  have hT_id : ∀ j < A + B, ∃ K,
      T j * (j + 1) = K * (B * (j + 1)) ∧ T (j + 1) * (j + 1) = K * ((A + B - j) * A) :=
    fun j hj ↦ by
      have hsub : A + B - j = (A + B - (j + 1)) + 1 := by omega
      refine ⟨(A + B).choose j * A ^ j * B ^ (A + B - (j + 1)), ?_, ?_⟩
      · dsimp [T]; rw [hsub, pow_succ]; ring
      · calc (A + B).choose (j + 1) * A ^ (j + 1) * B ^ (A + B - (j + 1)) * (j + 1)
            = ((A + B).choose (j + 1) * (j + 1)) * (A ^ j * A) * B ^ (A + B - (j + 1)) := by
                rw [pow_succ]; ring
          _ = ((A + B).choose j * (A + B - j)) * (A ^ j * A) * B ^ (A + B - (j + 1)) := by
                rw [Nat.choose_succ_right_eq]
          _ = _ := by ring
  have hstep_up : ∀ j < A, T j ≤ T (j + 1) := fun j hj ↦ by
    obtain ⟨K, h1, h2⟩ := hT_id j (by omega)
    refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (Nat.succ_pos j)
    rw [h1, h2]; refine Nat.mul_le_mul_left K ?_
    calc B * (j + 1) ≤ B * A := Nat.mul_le_mul_left B (by omega)
      _ ≤ (A + B - j) * A := Nat.mul_le_mul_right A (by omega)
  have hstep_dn : ∀ j, A ≤ j → j < A + B → T (j + 1) ≤ T j := fun j hj1 hj2 ↦ by
    obtain ⟨K, h1, h2⟩ := hT_id j hj2
    refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (Nat.succ_pos j)
    rw [h1, h2]; refine Nat.mul_le_mul_left K ?_
    calc (A + B - j) * A ≤ B * A := Nat.mul_le_mul_right A (by omega)
      _ ≤ B * (j + 1) := Nat.mul_le_mul_left B (by omega)
  have hup : ∀ d : ℕ, d ≤ A → T (A - d) ≤ T A := fun d hd ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : A - (d + 1) + 1 = A - d := by omega
      exact (hstep_up _ (by omega)).trans (hsucc ▸ ih (by omega))
  have hdn : ∀ d : ℕ, A + d ≤ A + B → T (A + d) ≤ T A := fun d hd ↦ by
    induction d with
    | zero => simp
    | succ d ih => exact (hstep_dn (A + d) (by omega) (by omega)).trans (ih (by omega))
  intro j hj; simp only [Finset.mem_range] at hj
  have hTA : T A = (A + B).choose A * A ^ A * B ^ B := by
    dsimp [T]; rw [Nat.add_sub_cancel_left]
  change T j ≤ _; rw [← hTA]
  by_cases hjA : j ≤ A
  · simpa [Nat.sub_sub_self hjA] using hup (A - j) (Nat.sub_le A j)
  · simpa [Nat.add_sub_of_le (by omega : A ≤ j)] using hdn (j - A) (by omega)

private lemma add_pow_self_mul_fact_le (A B : ℕ) :
    (A + B) ^ (A + B) * (A.factorial * B.factorial) ≤
      (A + B + 1) * (A + B).factorial * (A ^ A * B ^ B) := by
  have hsum : (A + B) ^ (A + B) ≤ (A + B + 1) * ((A + B).choose A * A ^ A * B ^ B) := by
    rw [add_pow A B (A + B)]
    calc ∑ j ∈ Finset.range (A + B + 1), A ^ j * B ^ (A + B - j) * (A + B).choose j
        = ∑ j ∈ Finset.range (A + B + 1), (A + B).choose j * A ^ j * B ^ (A + B - j) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _j ∈ Finset.range (A + B + 1), ((A + B).choose A * A ^ A * B ^ B) :=
            Finset.sum_le_sum (binom_term_le_peak A B)
      _ = (A + B + 1) * ((A + B).choose A * A ^ A * B ^ B) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcf := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right A B)
  rw [Nat.add_sub_cancel_left] at hcf
  calc (A + B) ^ (A + B) * (A.factorial * B.factorial)
      ≤ ((A + B + 1) * ((A + B).choose A * A ^ A * B ^ B)) * (A.factorial * B.factorial) :=
          Nat.mul_le_mul_right _ hsum
    _ = (A + B + 1) * ((A + B).choose A * A.factorial * B.factorial) * (A ^ A * B ^ B) := by ring
    _ = (A + B + 1) * (A + B).factorial * (A ^ A * B ^ B) := by rw [hcf]

private lemma multinom_pow_le {q : ℕ} (hq : 1 ≤ q) :
    ∀ r : ℕ, r ^ (r * q) * q.factorial ^ r ≤ (r * q + 1) ^ r * (r * q).factorial := by
  intro r; induction r with
  | zero => simp
  | succ r ih =>
    rcases r.eq_zero_or_pos with rfl | hr
    · simp only [zero_add, one_mul, one_pow, pow_one]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
    · let A := r * q; let B := q
      have hab := add_pow_self_mul_fact_le A B
      have hAB : A + B = (r + 1) * q := by dsimp [A, B]; ring
      have hlhs : (A + B) ^ (A + B) = (r + 1) ^ ((r + 1) * q) * q ^ ((r + 1) * q) := by
        rw [hAB, mul_pow]
      have hrhs : A ^ A * B ^ B = r ^ (r * q) * q ^ ((r + 1) * q) := by
        dsimp [A, B]; rw [mul_pow, add_mul, one_mul, pow_add]; ring
      rw [hlhs, hrhs, hAB] at hab
      have hqpow : 0 < q ^ ((r + 1) * q) := by positivity
      have hstep : (r + 1) ^ ((r + 1) * q) * (A.factorial * q.factorial) ≤
          ((r + 1) * q + 1) * ((r + 1) * q).factorial * r ^ (r * q) :=
        Nat.le_of_mul_le_mul_right (c := q ^ ((r + 1) * q)) (by linarith) hqpow
      refine Nat.le_of_mul_le_mul_left (c := A.factorial) ?_ (Nat.factorial_pos A)
      calc A.factorial * ((r + 1) ^ ((r + 1) * q) * q.factorial ^ (r + 1))
          = ((r + 1) ^ ((r + 1) * q) * (A.factorial * q.factorial)) * q.factorial ^ r := by
              rw [pow_succ]; ring
        _ ≤ (((r + 1) * q + 1) * ((r + 1) * q).factorial * r ^ (r * q)) * q.factorial ^ r :=
              Nat.mul_le_mul_right _ hstep
        _ = ((r + 1) * q + 1) * ((r + 1) * q).factorial * (r ^ (r * q) * q.factorial ^ r) := by
              ring
        _ ≤ ((r + 1) * q + 1) * ((r + 1) * q).factorial * ((r * q + 1) ^ r * A.factorial) :=
              Nat.mul_le_mul_left _ ih
        _ = A.factorial * (((r + 1) * q + 1) * (r * q + 1) ^ r * ((r + 1) * q).factorial) := by
              ring
        _ ≤ A.factorial * (((r + 1) * q + 1) ^ (r + 1) * ((r + 1) * q).factorial) := by
              rw [pow_succ']
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                  (Nat.add_le_add_right (Nat.mul_le_mul_right q (Nat.le_succ r)) 1) r)))

private lemma factorial_add_le_mul_pow (q : ℕ) :
    ∀ t : ℕ, (q + t).factorial ≤ q.factorial * (q + t) ^ t := by
  intro t; induction t with
  | zero => simp
  | succ t ih =>
    calc (q + (t + 1)).factorial
        = (q + t + 1) * (q + t).factorial := by rw [← add_assoc, Nat.factorial_succ]
      _ ≤ (q + t + 1) * (q.factorial * (q + t) ^ t) := Nat.mul_le_mul_left _ ih
      _ ≤ (q + t + 1) * (q.factorial * (q + t + 1) ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t))
      _ = q.factorial * (q + (t + 1)) ^ (t + 1) := by rw [← add_assoc, pow_succ']; ring

private lemma sublist_finRange_map {N k : ℕ} (e : Fin k ↪o Fin N) :
    List.Sublist ((List.finRange k).map e) (List.finRange N) := by
  let filt := (List.finRange N).filter (fun x ↦ decide (x ∈ Set.range e))
  have hnodup1 : ((List.finRange k).map e).Nodup := (List.nodup_finRange k).map e.injective
  have hnodup2 : filt.Nodup := (List.nodup_finRange N).filter _
  have hperm : ((List.finRange k).map e).Perm filt :=
    (List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr fun x ↦ by
      simp [filt, List.mem_finRange, Set.mem_range]
  have hpw1 : ((List.finRange k).map e).SortedLE :=
    ((List.pairwise_lt_finRange k).map e fun _ _ h ↦ e.strictMono h).sortedLT.sortedLE
  have hpw2 : filt.SortedLE := ((List.pairwise_lt_finRange N).filter _).sortedLT.sortedLE
  rw [hperm.eq_of_sortedLE hpw1 hpw2]; exact List.filter_sublist

private lemma headD_length_eq_getD_map_length {α : Type*} (L : List (List α)) :
    (L.headD []).length = (L.map List.length).getD 0 0 := by cases L <;> rfl

private lemma pow_le_card_avoids_increasingPerm {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) :
    let m := k - 1
    (m ^ 2) ^ (m * q) ≤ (m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2)) ^ 2 *
      Fintype.card {ω : Equiv.Perm (Fin (m * q)) //
        ω.AvoidsPattern (increasingPerm k (by omega))} := by
  intro m; have hm2 : 2 ≤ m := by omega
  let N := m * q
  let rectT : YoungDiagram := YoungDiagram.ofRowLensFin (fun _ : Fin m ↦ q) antitone_const
  have hcolT : rectT.colLen 0 ≤ m := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hcardT : rectT.card = N := by dsimp [rectT, N]; rw [YoungDiagram.card_ofRowLensFin]; simp
  have hprod_beta : ∏ i ∈ Finset.range m, (rectT.betaNumber m i).factorial ≤
      q.factorial ^ m * (q + m) ^ (m ^ 2) := by
    calc ∏ i ∈ Finset.range m, (rectT.betaNumber m i).factorial
        ≤ ∏ _i ∈ Finset.range m, (q.factorial * (q + m) ^ m) :=
            Finset.prod_le_prod fun i hi ↦ by
              have hrow : rectT.rowLen i = q :=
                YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, Finset.mem_range.mp hi⟩
              have hle : rectT.betaNumber m i ≤ q + m := by
                rw [YoungDiagram.betaNumber_def, hrow]; omega
              exact (Nat.factorial_le hle).trans (factorial_add_le_mul_pow q m)
      _ = (q.factorial * (q + m) ^ m) ^ m := by rw [Finset.prod_const, Finset.card_range]
      _ = q.factorial ^ m * (q + m) ^ (m ^ 2) := by rw [mul_pow, ← pow_mul, ← sq]
  have hprod_diff : 1 ≤ ∏ a ∈ Finset.range m,
      ∏ b ∈ Finset.Ico (a + 1) m, (rectT.betaNumber m a - rectT.betaNumber m b) :=
    Finset.one_le_prod fun a _ ↦ Finset.one_le_prod fun b hb ↦ by
      have hlt := YoungDiagram.betaNumber_lt_betaNumber rectT (Finset.mem_Ico.mp hb).1
        (Finset.mem_Ico.mp hb).2
      omega
  have hhook := TauCeti.standardCount_mul_prod_factorial_betaNumber rectT hcolT
  rw [hcardT] at hhook
  have hNfact : N.factorial ≤
      TauCeti.standardCount rectT * (q.factorial ^ m * (q + m) ^ (m ^ 2)) :=
    (Nat.le_mul_of_pos_right N.factorial hprod_diff).trans
      (hhook.symm.trans_le (Nat.mul_le_mul_left _ hprod_beta))
  have hmult : m ^ N * q.factorial ^ m ≤ (N + 1) ^ m * N.factorial := multinom_pow_le hq m
  have hqfact_pos : 0 < q.factorial ^ m := pow_pos (Nat.factorial_pos q) m
  have hstep1 : m ^ N ≤ (N + 1) ^ m * (q + m) ^ (m ^ 2) * TauCeti.standardCount rectT := by
    refine Nat.le_of_mul_le_mul_right (c := q.factorial ^ m) ?_ hqfact_pos
    calc m ^ N * q.factorial ^ m ≤ (N + 1) ^ m * N.factorial := hmult
      _ ≤ (N + 1) ^ m *
            (TauCeti.standardCount rectT * (q.factorial ^ m * (q + m) ^ (m ^ 2))) :=
          Nat.mul_le_mul_left _ hNfact
      _ = ((N + 1) ^ m * (q + m) ^ (m ^ 2) * TauCeti.standardCount rectT) * q.factorial ^ m := by
          ring
  have hpoly : (N + 1) ^ m * (q + m) ^ (m ^ 2) ≤ m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2) := by
    have h1 : N + 1 ≤ m * (q + 1) := by dsimp [N]; nlinarith
    have h2 : q + m ≤ m * (q + 1) := by nlinarith
    calc (N + 1) ^ m * (q + m) ^ (m ^ 2)
        ≤ (m * (q + 1)) ^ m * (m * (q + 1)) ^ (m ^ 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 m) (Nat.pow_le_pow_left h2 (m ^ 2))
      _ = m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2) := by rw [← pow_add, mul_pow]
  have hstep2 : m ^ N ≤ m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2) * TauCeti.standardCount rectT :=
    hstep1.trans (Nat.mul_le_mul_right _ hpoly)
  let rect : YoungDiagram := rectT.transpose
  have hcard : rect.card = N := (YoungDiagram.card_transpose rectT).trans hcardT
  have hrow0 : rect.rowLen 0 < k := by rw [YoungDiagram.rowLen_transpose]; omega
  let ν : N.Partition := rect.toPartition hcard
  have hν : YoungDiagram.ofPartition ν = rect := YoungDiagram.ofPartition_toPartition hcard
  have hrsk : (TauCeti.standardCount rectT) ^ 2 ≤
      Fintype.card {ω : Equiv.Perm (Fin N) // ω.AvoidsPattern (increasingPerm k (by omega))} := by
    have hcard_prod : Fintype.card
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition ν) ×
          TauCeti.StandardYoungTableau (YoungDiagram.ofPartition ν)) =
        (TauCeti.standardCount rectT) ^ 2 := by
      rw [Fintype.card_prod, ← TauCeti.standardCount_def, hν,
        TauCeti.standardCount_transpose, sq]
    rw [← hcard_prod]
    refine Fintype.card_le_of_injective (fun p ↦ ⟨(TauCeti.rsk N).symm ⟨ν, p⟩, ?_⟩) ?_
    · intro hcont
      let σ := (TauCeti.rsk N).symm ⟨ν, p⟩
      rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at hcont
      rcases hcont with ⟨e, hiso⟩
      let s : List (Fin N) := ((List.finRange k).map e).map σ
      have hsub : List.Sublist s (List.ofFn σ) := by
        rw [List.ofFn_eq_map]; exact (sublist_finRange_map e).map σ
      have hsm : StrictMono (σ ∘ e) := fun a b hab ↦ by
        have h := hiso a b; rw [perm_increasingPerm] at h; exact h.mpr hab
      have hsort : s.SortedLT := by
        dsimp [s]; rw [List.map_map]; exact ((List.pairwise_lt_finRange k).map (σ ∘ e)
          fun _ _ h ↦ hsm h).sortedLT
      have hlen : s.length = k := by simp [s]
      have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
      have hle_rsk :=
        (TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
          (List.ofFn σ) hnodup k).mp ⟨s, hsub, hsort, hlen⟩
      have hfst : (TauCeti.rsk N σ).1 = ν :=
        congrArg Sigma.fst ((TauCeti.rsk N).apply_symm_apply ⟨ν, p⟩)
      have hrl := Equiv.Perm.rowLens_ofPartition_rsk_apply σ
      rw [hfst, hν] at hrl
      have hhead : ((TauCeti.robinsonSchensted (List.ofFn σ)).1.headD []).length =
          rect.rowLen 0 := by
        rw [headD_length_eq_getD_map_length, ← hrl, YoungDiagram.getD_rowLens]
      omega
    · intro p₁ p₂ h
      have hval : (TauCeti.rsk N).symm ⟨ν, p₁⟩ = (TauCeti.rsk N).symm ⟨ν, p₂⟩ :=
        congrArg Subtype.val h
      exact eq_of_heq (Sigma.mk.inj ((TauCeti.rsk N).symm.injective hval)).2
  calc (m ^ 2) ^ N = (m ^ N) ^ 2 := by rw [← pow_mul, mul_comm 2 N, pow_mul]
    _ ≤ (m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2) * TauCeti.standardCount rectT) ^ 2 :=
        Nat.pow_le_pow_left hstep2 2
    _ = (m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2)) ^ 2 * (TauCeti.standardCount rectT) ^ 2 :=
        mul_pow _ _ 2
    _ ≤ (m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2)) ^ 2 *
        Fintype.card {ω : Equiv.Perm (Fin N) //
          ω.AvoidsPattern (increasingPerm k (by omega))} := Nat.mul_le_mul_left _ hrsk

/-! ### 3. Regev's monotone Stanley–Wilf theorem and concrete witnesses -/

/-- **Regev's monotone Stanley–Wilf theorem**: for every `k ≥ 1`, the Stanley–Wilf limit of the
increasing pattern `12⋯k` equals `(k - 1)²`. -/
@[simp, grind =] theorem stanleyWilfLimit_increasingPerm (k : ℕ) (hk : 0 < k) :
    (increasingPerm k hk).stanleyWilfLimit = ((k - 1 : ℕ) : ℝ) ^ 2 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · have h1 : increasingPerm 1 hk = perm1 :=
      eq_of_size_eq (by simp) fun x ↦ by rw [perm_increasingPerm]; fin_cases x; rfl
    rw [h1, stanleyWilfLimit_perm1]; norm_num
  · have h2 : increasingPerm 2 hk = perm12 :=
      eq_of_size_eq (by simp) fun x ↦ by rw [perm_increasingPerm]; fin_cases x <;> rfl
    rw [h2, stanleyWilfLimit_perm12]; norm_num
  · let m : ℕ := k - 1; have hm_pos : 0 < m := by omega
    refine le_antisymm
      (stanleyWilfLimit_le_of_card_le_pow (by positivity) fun n _ ↦ by
        exact_mod_cast card_avoidsPattern_increasingPerm_le (by omega) n) ?_
    let d := (m + m ^ 2) * 2
    refine le_stanleyWilfLimit_of_pow_le_poly_mul_card (A := (m : ℝ) ^ 2) (C := (m : ℝ) ^ d)
      (d := d) (m := m) (by positivity) (by positivity) hm_pos fun q hq ↦ ?_
    have hnat := pow_le_card_avoids_increasingPerm hk3 hq
    have hcast : (((m ^ 2) ^ (m * q) : ℕ) : ℝ) ≤
        (((m ^ (m + m ^ 2) * (q + 1) ^ (m + m ^ 2)) ^ 2 *
          Fintype.card {ω : Equiv.Perm (Fin (m * q)) //
            ω.AvoidsPattern (increasingPerm k hk)} : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    calc ((m : ℝ) ^ 2) ^ (m * q)
        = (((m ^ 2) ^ (m * q) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ _ := hcast
      _ = (m : ℝ) ^ d * ((q : ℝ) + 1) ^ d *
            (Fintype.card {ω : Equiv.Perm (Fin (m * q)) //
              ω.AvoidsPattern (increasingPerm k hk)} : ℝ) := by
          push_cast; dsimp [d]; rw [mul_pow, ← pow_mul, ← pow_mul]

/-- **Regev's monotone Stanley–Wilf theorem for decreasing patterns**: for every `k ≥ 1`, the
Stanley–Wilf limit of `k⋯21` equals `(k - 1)²`. -/
@[simp, grind =] theorem stanleyWilfLimit_decreasingPerm (k : ℕ) (hk : 0 < k) :
    (decreasingPerm k hk).stanleyWilfLimit = ((k - 1 : ℕ) : ℝ) ^ 2 := by
  rw [← reverse_increasingPerm, stanleyWilfLimit_reverse, stanleyWilfLimit_increasingPerm]

/-- Concrete witnesses evaluating Regev's monotone Stanley–Wilf limit for `increasingPerm` at
`k = 1, 2, 3, 4` (`0, 1, 4, 9`) and `decreasingPerm 4` (`9`), together with the avoidance upper
bound `|S_3(1234)| ≤ 729`. -/
theorem regevMonotone_witnesses :
    (increasingPerm 1 (by decide)).stanleyWilfLimit = 0 ∧
    (increasingPerm 2 (by decide)).stanleyWilfLimit = 1 ∧
    (increasingPerm 3 (by decide)).stanleyWilfLimit = 4 ∧
    (increasingPerm 4 (by decide)).stanleyWilfLimit = 9 ∧
    (decreasingPerm 4 (by decide)).stanleyWilfLimit = 9 ∧
    Fintype.card {ω : Equiv.Perm (Fin 3) // ω.AvoidsPattern (increasingPerm 4 (by decide))} ≤
      729 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stanleyWilfLimit_increasingPerm]; norm_num
  · rw [stanleyWilfLimit_increasingPerm]; norm_num
  · rw [stanleyWilfLimit_increasingPerm]; norm_num
  · rw [stanleyWilfLimit_increasingPerm]; norm_num
  · rw [stanleyWilfLimit_decreasingPerm]; norm_num
  · simpa using card_avoidsPattern_increasingPerm_le (k := 4) (by decide) 3

end RegevMonotone
end PatternPerm
