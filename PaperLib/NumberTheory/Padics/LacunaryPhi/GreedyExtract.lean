module

public import PaperLib.NumberTheory.Padics.LacunaryPhi.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Greedy $p$-Adic Extraction Criterion for $p$-Coprime $H$-Series

This module formalizes the effective right-to-left greedy $p$-adic extraction algorithm for
deciding whether a monomial $X^M$ lies in the support of a $p$-coprime generalized lacunary
series $H_{a_1,\dots,a_r}(X)$ and proves uniqueness of decreasing $p$-coprime base-$p$
representations.

## Main declarations

- `PaperLib.PowerSeries.lacunaryExtractStep`, `PaperLib.PowerSeries.lacunaryExtractState`:
  right-to-left greedy remainders $M_j \in \mathbb{Z}$, $p$-adic valuations $n_j = v_p(M_j)$, and
  positivity flag.
- `PaperLib.PowerSeries.lacunaryHCount_le_one_of_not_dvd`,
  `PaperLib.PowerSeries.coeff_lacunaryH_eq_zero_or_one`: uniqueness of strictly decreasing
  representations $M = \sum_i a_i p^{m_i}$ when $p \nmid a_i$, giving `[X^M] H_a(X) ∈ {0, 1}`.
- `PaperLib.PowerSeries.coeff_lacunaryH_eq_one_iff_extract`: over any commutative ring $R$ with
  `1 ≠ (0 : R)`, `[X^M] H_a(X) = 1` iff all greedy remainders stay positive, the greedy exponents
  are strictly decreasing, and the final remainder vanishes.
- `PaperLib.PowerSeries.extract_step_pow_dvd_iff`: equivalent step-divisibility characterization
  in terms of `p ^ (n_j + 1) ∣ M_{j-1}`.
- `PaperLib.PowerSeries.lacunaryExtract_strict_sharpness`: concrete witness at $p = 3$,
  $a = [1, 1]$, $M = 2$ showing strict monotonicity of greedy exponents is essential.
-/

public section

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section GreedyExtract

/-- Right-to-left step of the greedy $p$-adic extraction algorithm: given remainder `st.1`,
accumulated exponents `st.2.1`, and positivity flag `st.2.2`, if `0 < st.1` it extracts
`v = padicValNat p st.1.toNat` and updates `(st.1 - a * p ^ v, v :: st.2.1, st.2.2)`, otherwise
recording failure `(st.1, st.2.1, false)`. -/
def lacunaryExtractStep (p : ℕ) (a : ℕ+) (st : ℤ × List ℕ × Bool) : ℤ × List ℕ × Bool :=
  if 0 < st.1 then
    let v := padicValNat p st.1.toNat
    (st.1 - (a : ℕ) * p ^ v, v :: st.2.1, st.2.2)
  else
    (st.1, st.2.1, false)

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunaryExtractStep`. -/
theorem lacunaryExtractStep_def (p : ℕ) (a : ℕ+) (st : ℤ × List ℕ × Bool) :
    lacunaryExtractStep p a st =
      if 0 < st.1 then
        let v := padicValNat p st.1.toNat
        (st.1 - (a : ℕ) * p ^ v, v :: st.2.1, st.2.2)
      else
        (st.1, st.2.1, false) := by
  rfl

/-- Right-to-left greedy $p$-adic extraction state `(rem₀, [n₁, ..., nᵣ], ok)` on `a : List ℕ+`
starting from `M : ℕ`. -/
def lacunaryExtractState (p M : ℕ) (a : List ℕ+) : ℤ × List ℕ × Bool :=
  a.foldr (lacunaryExtractStep p) (M, [], true)

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunaryExtractState`. -/
theorem lacunaryExtractState_def (p M : ℕ) (a : List ℕ+) :
    lacunaryExtractState p M a = a.foldr (lacunaryExtractStep p) (M, [], true) := by
  rfl

/-- Base case of `PaperLib.PowerSeries.lacunaryExtractState` on the empty list. -/
@[simp]
theorem lacunaryExtractState_nil (p M : ℕ) :
    lacunaryExtractState p M [] = ((M : ℤ), [], true) := by
  rfl

/-- Cons recurrence for `PaperLib.PowerSeries.lacunaryExtractState`. -/
@[simp]
theorem lacunaryExtractState_cons (p M : ℕ) (a : ℕ+) (t : List ℕ+) :
    lacunaryExtractState p M (a :: t) = lacunaryExtractStep p a (lacunaryExtractState p M t) := by
  rfl

private lemma padicValNat_mul_pow_add_mul_pow {p : ℕ} (hp : 1 < p) {a m k : ℕ}
    (ha : ¬ p ∣ a) :
    padicValNat p (m * p ^ (k + 1) + a * p ^ k) = k := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero p)
  have hval : m * p ^ (k + 1) + a * p ^ k = p ^ k * (m * p + a) := by
    rw [pow_succ']
    ring
  have hnotdvd : ¬ p ∣ (m * p + a) := fun hdvd ↦ ha ((Nat.dvd_add_right (dvd_mul_left p m)).1 hdvd)
  have hn0 : m * p ^ (k + 1) + a * p ^ k ≠ 0 := by
    have : 0 < a * p ^ k := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (pow_pos hp_pos k)
    omega
  have hdvd_k : p ^ k ∣ m * p ^ (k + 1) + a * p ^ k := ⟨m * p + a, hval⟩
  have hndvd_k1 : ¬ p ^ (k + 1) ∣ m * p ^ (k + 1) + a * p ^ k := by
    rw [hval, pow_succ]
    intro hdvd
    exact hnotdvd ((Nat.mul_dvd_mul_iff_left (pow_pos hp_pos k)).1 hdvd)
  rw [Nat.padicValNat_def]
  have hle : k ≤ multiplicity p (m * p ^ (k + 1) + a * p ^ k) :=
    (Nat.pow_dvd_iff_le_multiplicity hp.ne' hn0).1 hdvd_k
  have hlt : ¬ k + 1 ≤ multiplicity p (m * p ^ (k + 1) + a * p ^ k) := fun h ↦
    hndvd_k1 ((Nat.pow_dvd_iff_le_multiplicity hp.ne' hn0).2 h)
  omega

private lemma extract_of_rep_shift {p : ℕ} (hp : 1 < p) :
    ∀ (a : List ℕ+) (n : List ℕ) (m B : ℕ),
      a.length = n.length →
      n.Pairwise (· > ·) →
      (∀ e ∈ n, e < B) →
      (∀ x ∈ a, ¬ p ∣ (x : ℕ)) →
      let M := m * p ^ B + (List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k) a n).sum
      lacunaryExtractState p M a = ((m : ℤ) * (p : ℤ) ^ B, n, true) := by
  intro a
  induction a with
  | nil =>
    intro n m B hlen _ _ _
    cases n with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons hd tl ih =>
    intro n m B hlen hdec hlt hcop M
    cases n with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hk_gt, hks_dec⟩ := List.pairwise_cons.1 hdec
      have hcop_hd : ¬ p ∣ (hd : ℕ) := hcop hd List.mem_cons_self
      have hcop_tl : ∀ x ∈ tl, ¬ p ∣ (x : ℕ) := fun x hx ↦ hcop x (List.mem_cons_of_mem hd hx)
      have hk_lt_B : k < B := hlt k List.mem_cons_self
      have hks_lt_k : ∀ e ∈ ks, e < k := fun e he ↦ hk_gt e he
      have hm'_eq : m * p ^ B + (hd : ℕ) * p ^ k = (m * p ^ (B - k) + (hd : ℕ)) * p ^ k := by
        have hB : B = (B - k) + k := by omega
        nth_rw 1 [hB, pow_add]
        ring
      have hM_eq : M = (m * p ^ (B - k) + (hd : ℕ)) * p ^ k +
          (List.zipWith (fun (x : ℕ+) e ↦ (x : ℕ) * p ^ e) tl ks).sum := by
        dsimp [M]
        rw [← add_assoc, hm'_eq]
      have h_tl := ih ks (m * p ^ (B - k) + (hd : ℕ)) k hlen hks_dec hks_lt_k hcop_tl
      rw [lacunaryExtractState_cons, hM_eq, h_tl, lacunaryExtractStep_def]
      have hrem_pos : (0 : ℤ) < ((m * p ^ (B - k) + (hd : ℕ) : ℕ) : ℤ) * (p : ℤ) ^ k := by
        have _h1 : 0 < m * p ^ (B - k) + (hd : ℕ) := Nat.add_pos_right _ hd.pos
        have _h2 : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by positivity) k
        positivity
      split_ifs with hif
      · have hB1_nat : B - k = B - (k + 1) + 1 := by omega
        have htoNat' :
            (((m * p ^ (B - k) + (hd : ℕ) : ℕ) : ℤ) * (p : ℤ) ^ k).toNat =
              (m * p ^ (B - (k + 1))) * p ^ (k + 1) + (hd : ℕ) * p ^ k := by
          have hcast : (((m * p ^ (B - k) + (hd : ℕ) : ℕ) : ℤ) * (p : ℤ) ^ k) =
              ((m * p ^ (B - (k + 1)) * p ^ (k + 1) + (hd : ℕ) * p ^ k : ℕ) : ℤ) := by
            push_cast
            rw [hB1_nat, pow_add, pow_one]
            ring
          rw [hcast, Int.toNat_natCast]
        have hval : padicValNat p
            (((m * p ^ (B - k) + (hd : ℕ) : ℕ) : ℤ) * (p : ℤ) ^ k).toNat = k := by
          rw [htoNat']
          exact padicValNat_mul_pow_add_mul_pow hp hcop_hd
        rw [hval]
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        have hB' : B = (B - k) + k := by omega
        calc (((m * p ^ (B - k) + (hd : ℕ) : ℕ) : ℤ) * (p : ℤ) ^ k) - (hd : ℤ) * (p : ℤ) ^ k
            = (m : ℤ) * (p : ℤ) ^ (B - k) * (p : ℤ) ^ k := by push_cast; ring
          _ = (m : ℤ) * ((p : ℤ) ^ (B - k) * (p : ℤ) ^ k) := mul_assoc _ _ _
          _ = (m : ℤ) * (p : ℤ) ^ B := by rw [← pow_add, ← hB']
      · exact absurd hrem_pos hif

private lemma extract_of_fn_rep {p : ℕ} (hp : 1 < p) (a : List ℕ+) (M : ℕ)
    (hcop : ∀ x ∈ a, ¬ p ∣ (x : ℕ))
    (n : Fin a.length → ℕ)
    (hdec : ∀ i j : Fin a.length, i < j → n j < n i)
    (hsum : ∑ i : Fin a.length, (a[i] : ℕ) * p ^ n i = M) :
    lacunaryExtractState p M a = (0, List.ofFn n, true) := by
  let nl := List.ofFn n
  have hlen : a.length = nl.length := (List.length_ofFn (f := n)).symm
  have hpair : nl.Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [nl, List.getElem_ofFn]
    exact hdec ⟨i, by simpa [nl] using hi⟩ ⟨j, by simpa [nl] using hj⟩ hij
  let B := M + 1
  have hlt : ∀ e ∈ nl, e < B := by
    intro e he
    rcases List.mem_ofFn.1 he with ⟨i, rfl⟩
    have h1 : n i < p ^ n i := Nat.lt_pow_self hp
    have h2 : p ^ n i ≤ (a[i] : ℕ) * p ^ n i := Nat.le_mul_of_pos_left _ a[i].pos
    have h3 : (a[i] : ℕ) * p ^ n i ≤ M := hsum ▸ Finset.single_le_sum
      (f := fun j : Fin a.length ↦ (a[j] : ℕ) * p ^ n j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hzip_sum : (List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k) a nl).sum = M := by
    rw [← hsum]
    have hzip : List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k) a nl =
        List.ofFn fun i : Fin a.length ↦ (a[i] : ℕ) * p ^ n i := by
      refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
      · simp [List.length_zipWith, ← hlen]
      · simp [nl]
    rw [hzip, List.sum_ofFn]
  have key := extract_of_rep_shift hp a nl 0 B hlen hpair hlt hcop
  simpa [hzip_sum] using key

/-- Uniqueness of decreasing base-$p$ representations for $p$-coprime parameter lists: at most
one strictly decreasing exponent tuple `n` solves `∑ i, a[i] * p ^ n i = M`. -/
theorem lacunaryHCount_le_one_of_not_dvd {p : ℕ} (hp : 1 < p) (M : ℕ) (a : List ℕ+)
    (hcop : ∀ x ∈ a, ¬ p ∣ (x : ℕ)) :
    lacunaryHCount p M a ≤ 1 := by
  rw [lacunaryHCount_eq_card_nat hp M a]
  let S := {n : Fin a.length → ℕ //
    (∀ i j : Fin a.length, i < j → n j < n i) ∧ ∑ i : Fin a.length, (a[i] : ℕ) * p ^ n i = M}
  have hsub : Subsingleton S := by
    refine ⟨fun n₁ n₂ ↦ ?_⟩
    have h1 := extract_of_fn_rep hp a M hcop n₁.1 n₁.2.1 n₁.2.2
    have h2 := extract_of_fn_rep hp a M hcop n₂.1 n₂.2.1 n₂.2.2
    have hlist : List.ofFn n₁.1 = List.ofFn n₂.1 :=
      congrArg (fun x ↦ x.2.1) (h1.symm.trans h2)
    ext i
    have hget := congrArg (fun l : List ℕ ↦ l[i.1]?) hlist
    simpa [List.getElem?_ofFn] using hget
  exact Finite.card_le_one_iff_subsingleton.2 hsub

/-- Over any commutative semiring `R`, every coefficient of a $p$-coprime series
`PaperLib.PowerSeries.lacunaryH p a R` is either `0` or `1`. -/
theorem coeff_lacunaryH_eq_zero_or_one {p : ℕ} (hp : 1 < p) (M : ℕ) (a : List ℕ+)
    (hcop : ∀ x ∈ a, ¬ p ∣ (x : ℕ)) (R : Type*) [CommSemiring R] :
    coeff M (lacunaryH p a R) = 0 ∨ coeff M (lacunaryH p a R) = 1 := by
  rw [coeff_lacunaryH]
  have hle := lacunaryHCount_le_one_of_not_dvd hp M a hcop
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h <;> simp [h]

private lemma sum_zipWith_add_rem_of_extract (p : ℕ) (a : List ℕ+) (M : ℕ) :
    (lacunaryExtractState p M a).2.2 = true →
    (lacunaryExtractState p M a).2.1.length = a.length ∧
      (M : ℤ) = (lacunaryExtractState p M a).1 +
        ((List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k)
          a (lacunaryExtractState p M a).2.1).sum : ℤ) := by
  induction a with
  | nil =>
    intro _
    simp
  | cons hd tl ih =>
    intro hok
    rw [lacunaryExtractState_cons, lacunaryExtractStep_def] at hok ⊢
    split_ifs at hok ⊢ with hpos
    obtain ⟨hlen, hsum⟩ := ih hok
    simp only [List.length_cons, hlen, List.zipWith_cons_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, true_and]
    linarith

/-- **Effective greedy $p$-adic extraction criterion**: for `1 < p`, `a` $p$-coprime, and any
commutative ring `R` with `1 ≠ (0 : R)`, `[X^M] H_a(X) = 1` if and only if right-to-left
greedy extraction succeeds (`ok = true`), yields strictly decreasing exponents `n.Pairwise (· > ·)`,
and ends with remainder `0`. -/
theorem coeff_lacunaryH_eq_one_iff_extract {p : ℕ} (hp : 1 < p) (M : ℕ) (a : List ℕ+)
    (hcop : ∀ x ∈ a, ¬ p ∣ (x : ℕ)) {R : Type*} [CommRing R] [Nontrivial R] :
    coeff M (lacunaryH p a R) = 1 ↔
      (lacunaryExtractState p M a).2.2 = true ∧
        (lacunaryExtractState p M a).2.1.Pairwise (· > ·) ∧
        (lacunaryExtractState p M a).1 = 0 := by
  constructor
  · intro hcoeff
    have hcount_ne0 : lacunaryHCount p M a ≠ 0 := by
      intro hc0
      rw [coeff_lacunaryH, hc0, Nat.cast_zero] at hcoeff
      exact zero_ne_one hcoeff
    rw [lacunaryHCount_eq_card_nat hp M a] at hcount_ne0
    obtain ⟨⟨n, hdec, hsum⟩, _⟩ := Nat.card_pos_iff.1 (Nat.pos_of_ne_zero hcount_ne0)
    have hst := extract_of_fn_rep hp a M hcop n hdec hsum
    rw [hst]
    refine ⟨rfl, ?_, rfl⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hdec ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij
  · rintro ⟨hok, hdec, hrem0⟩
    obtain ⟨hlen, hsum⟩ := sum_zipWith_add_rem_of_extract p a M hok
    rw [hrem0, zero_add] at hsum
    have hsum_nat : (List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k) a
        (lacunaryExtractState p M a).2.1).sum = M := by
      exact_mod_cast hsum.symm
    let n : Fin a.length → ℕ := fun i ↦
      (lacunaryExtractState p M a).2.1[i.1]'(hlen.symm ▸ i.isLt)
    have hdec_fn : ∀ i j : Fin a.length, i < j → n j < n i := fun i j hij ↦
      List.pairwise_iff_getElem.1 hdec i.1 j.1 (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) hij
    have hsum_fn : ∑ i : Fin a.length, (a[i] : ℕ) * p ^ n i = M := by
      rw [← hsum_nat]
      have hzip : List.zipWith (fun (x : ℕ+) k ↦ (x : ℕ) * p ^ k) a
          (lacunaryExtractState p M a).2.1 =
          List.ofFn fun i : Fin a.length ↦ (a[i] : ℕ) * p ^ n i := by
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [n]
      rw [hzip, List.sum_ofFn]
    have hpos : 0 < Nat.card {n : Fin a.length → ℕ //
        (∀ i j : Fin a.length, i < j → n j < n i) ∧
          ∑ i : Fin a.length, (a[i] : ℕ) * p ^ n i = M} := by
      have hfin : Finite {n : Fin a.length → ℕ //
          (∀ i j : Fin a.length, i < j → n j < n i) ∧
            ∑ i : Fin a.length, (a[i] : ℕ) * p ^ n i = M} := by
        have hlt : ∀ m : Fin a.length → ℕ,
            ∑ i : Fin a.length, (a[i] : ℕ) * p ^ m i = M → ∀ i : Fin a.length, m i < M + 1 := by
          intro m hm i
          have h1 : m i < p ^ m i := Nat.lt_pow_self hp
          have h2 : p ^ m i ≤ (a[i] : ℕ) * p ^ m i := Nat.le_mul_of_pos_left _ a[i].pos
          have h3 := Finset.single_le_sum (f := fun j : Fin a.length ↦ (a[j] : ℕ) * p ^ m j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        let f : {m : Fin a.length → ℕ //
            (∀ i j : Fin a.length, i < j → m j < m i) ∧
              ∑ i : Fin a.length, (a[i] : ℕ) * p ^ m i = M} → (Fin a.length → Fin (M + 1)) :=
          fun m i ↦ ⟨m.1 i, hlt m.1 m.2.2 i⟩
        refine Finite.of_injective f fun m₁ m₂ hm ↦ ?_
        ext i
        exact congrArg (fun g : Fin a.length → Fin (M + 1) ↦ (g i : ℕ)) hm
      exact Nat.card_pos_iff.2 ⟨⟨n, hdec_fn, hsum_fn⟩, hfin⟩
    have hle1 := lacunaryHCount_le_one_of_not_dvd hp M a hcop
    rw [lacunaryHCount_eq_card_nat hp M a] at hle1
    have hcount1 : lacunaryHCount p M a = 1 := by
      rw [lacunaryHCount_eq_card_nat hp M a]
      omega
    rw [coeff_lacunaryH, hcount1, Nat.cast_one]

/-- Support equivalence for `PaperLib.PowerSeries.lacunaryH`: over a nontrivial commutative ring
`R`, `coeff M (lacunaryH p a R) ≠ 0` iff the greedy extraction condition holds. -/
theorem coeff_lacunaryH_ne_zero_iff_extract {p : ℕ} (hp : 1 < p) (M : ℕ) (a : List ℕ+)
    (hcop : ∀ x ∈ a, ¬ p ∣ (x : ℕ)) {R : Type*} [CommRing R] [Nontrivial R] :
    coeff M (lacunaryH p a R) ≠ 0 ↔
      (lacunaryExtractState p M a).2.2 = true ∧
        (lacunaryExtractState p M a).2.1.Pairwise (· > ·) ∧
        (lacunaryExtractState p M a).1 = 0 := by
  rcases coeff_lacunaryH_eq_zero_or_one hp M a hcop R with hc0 | hc1
  · simp [hc0, ← coeff_lacunaryH_eq_one_iff_extract hp M a hcop (R := R)]
  · simp [hc1, (coeff_lacunaryH_eq_one_iff_extract hp M a hcop (R := R)).1 hc1]

/-- Non-emptiness of the greedy exponent list on a nonempty parameter list when extraction
succeeds (`ok = true`). -/
theorem lacunaryExtractState_cons_ne_nil (p M : ℕ) (c : ℕ+) (tl : List ℕ+)
    (hok : (lacunaryExtractState p M (c :: tl)).2.2 = true) :
    (lacunaryExtractState p M (c :: tl)).2.1 ≠ [] := by
  rw [lacunaryExtractState_cons, lacunaryExtractStep_def] at hok ⊢
  split_ifs at hok ⊢ with hpos
  simp

/-- Equivalent step-divisibility formulation of strict exponent decrease: whenever `c :: tl`
succeeds with positive remainder `M'`, `p ^ (n_next + 1)` divides `M'` iff the next `p`-adic
valuation strictly exceeds `n_next`. -/
theorem extract_step_pow_dvd_iff {p : ℕ} (hp : 1 < p) (M : ℕ) (c : ℕ+) (tl : List ℕ+)
    (hok : (lacunaryExtractState p M (c :: tl)).2.2 = true)
    (hrem : 0 < (lacunaryExtractState p M (c :: tl)).1) :
    (p : ℤ) ^ ((lacunaryExtractState p M (c :: tl)).2.1.head
        (lacunaryExtractState_cons_ne_nil p M c tl hok) + 1) ∣
      (lacunaryExtractState p M (c :: tl)).1 ↔
    (lacunaryExtractState p M (c :: tl)).2.1.head
        (lacunaryExtractState_cons_ne_nil p M c tl hok) <
      padicValNat p (lacunaryExtractState p M (c :: tl)).1.toNat := by
  have hst_tl_pos : 0 < (lacunaryExtractState p M tl).1 := by
    have hok' := hok
    rw [lacunaryExtractState_cons, lacunaryExtractStep_def] at hok'
    split_ifs at hok' with hpos
    exact hpos
  let n_c := padicValNat p (lacunaryExtractState p M tl).1.toNat
  have hhd_eq : (lacunaryExtractState p M (c :: tl)).2.1.head
      (lacunaryExtractState_cons_ne_nil p M c tl hok) = n_c := by
    simp only [lacunaryExtractState_cons, lacunaryExtractStep_def]
    split_ifs
    rfl
  have hst_nat : ((lacunaryExtractState p M (c :: tl)).1.toNat : ℤ) =
      (lacunaryExtractState p M (c :: tl)).1 := Int.toNat_of_nonneg hrem.le
  rw [hhd_eq]
  have hdvd_iff : (p : ℤ) ^ (n_c + 1) ∣ (lacunaryExtractState p M (c :: tl)).1 ↔
      p ^ (n_c + 1) ∣ (lacunaryExtractState p M (c :: tl)).1.toNat := by
    conv_lhs => rw [← hst_nat]
    exact Int.natCast_dvd_natCast
  rw [hdvd_iff]
  have hval_ne : (lacunaryExtractState p M (c :: tl)).1.toNat ≠ 0 := by
    intro h0
    have : (lacunaryExtractState p M (c :: tl)).1 ≤ 0 := by
      have := Int.toNat_eq_zero.1 h0
      exact this
    omega
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity hp.ne' hval_ne]
  exact Nat.succ_le_iff

/-- Sharpness witness for strict monotonicity in
`PaperLib.PowerSeries.coeff_lacunaryH_eq_one_iff_extract`: at `p = 3`, `a = [1, 1]`, and `M = 2`,
the greedy remainders stay positive and end at `0` with greedy exponents `[0, 0]` (violating strict
decrease), and `[X^2] H_{1,1}(X) = 0`. -/
theorem lacunaryExtract_strict_sharpness :
    lacunaryExtractState 3 2 [1, 1] = (0, [0, 0], true) ∧
      coeff 2 (lacunaryH 3 [1, 1] ℤ) = 0 := by
  have hv2 : padicValNat 3 2 = 0 := by
    rw [Nat.padicValNat_def]
    by_contra hne
    have hpos : 0 < multiplicity 3 2 := Nat.pos_of_ne_zero hne
    have h3 : 3 ∣ 2 := (pow_dvd_pow 3 hpos).trans (pow_multiplicity_dvd 3 2)
    omega
  have hv1 : padicValNat 3 1 = 0 := by
    rw [Nat.padicValNat_def]
    simp
  have h1 : lacunaryExtractState 3 2 [1] = (1, [0], true) := by
    rw [lacunaryExtractState_cons, lacunaryExtractState_nil, lacunaryExtractStep_def]
    split_ifs with hif
    · simp [hv2]
    · exfalso; exact hif (by norm_num)
  have hst : lacunaryExtractState 3 2 [1, 1] = (0, [0, 0], true) := by
    rw [lacunaryExtractState_cons, h1, lacunaryExtractStep_def]
    split_ifs with hif
    · simp [hv1]
    · exfalso; exact hif (by norm_num)
  have hcoeff : coeff 2 (lacunaryH 3 [1, 1] ℤ) = 0 := by
    have hcop : ∀ x ∈ ([1, 1] : List ℕ+), ¬ 3 ∣ (x : ℕ) := by decide
    rcases coeff_lacunaryH_eq_zero_or_one (by decide : 1 < 3) 2 [1, 1] hcop ℤ with h0 | h1'
    · exact h0
    · exfalso
      have h := (coeff_lacunaryH_eq_one_iff_extract (by decide : 1 < 3) 2 [1, 1] hcop
        (R := ℤ)).1 h1'
      rw [hst] at h
      have hpair : ([0, 0] : List ℕ).Pairwise (· > ·) := h.2.1
      simp at hpair
  exact ⟨hst, hcoeff⟩

end GreedyExtract

end PaperLib.PowerSeries
