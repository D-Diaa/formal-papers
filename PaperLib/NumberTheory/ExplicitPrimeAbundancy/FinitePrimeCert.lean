module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp

/-!
# Finite Prime Certificates up to 200000 and the 20000th Prime

This module uses a pure-`Nat` primorial-`gcd` wheel-210 binary-tree counter verified in the Lean
kernel to certify three finite facts needed for the Rosser–Schoenfeld $n$-th prime upper bound:

- `Nat.ExplicitPrimeAbundancy.rosserSchoenfeld_le_20000`:
  $p_{n-1} \le n(\log n + \log \log n)$ for all $6 \le n \le 20000$.
- `Nat.ExplicitPrimeAbundancy.primeCounting_200000`: $\pi(200000) = 17984$.
- `Nat.ExplicitPrimeAbundancy.theta_200000_le`: $\theta(200000) \le 200000$.
-/

open Nat hiding log
open Real Finset

namespace Nat.ExplicitPrimeAbundancy

/-! ### Primorial `gcd` Primality Characterization -/

private def prim47 : ℕ := 614889782588491410

private def smallPrimes47 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def primQ1 : ℕ :=
  1040185156170563622128481322858089584570476832211787560775522626

private def primQ2 : ℕ :=
  6308251697809364568720391859267043542406005748769908128234000757

private def primQ3 : ℕ :=
  66832912102487739538866416281447007217404825182624369164719953037

private def primQ : ℕ :=
  (primQ1 * 10 ^ 65 + primQ2) * 10 ^ 65 + primQ3

private def prim210Q : ℕ := 210 * primQ

private def smallPrimes467A : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def smallPrimes467B : List ℕ :=
  [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private def smallPrimes467C : List ℕ :=
  [293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
   389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

private lemma prime_dvd_list_prod_lt {p bound : ℕ} {L : List ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ L.prod) (hL : ∀ q ∈ L, 0 < q ∧ q < bound) :
    p < bound := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by have := hp.two_le; omega)
  | cons a as ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpas
    · have ha := hL a (by simp)
      exact lt_of_le_of_lt (Nat.le_of_dvd ha.1 hpa) ha.2
    · exact ih hpas (fun q hq => hL q (List.mem_cons_of_mem a hq))

private lemma prime_iff_gcd_eq_one_of_primorial {P bound n : ℕ}
    (hbound : 2 ≤ bound)
    (hprod : ∀ p, Nat.Prime p → p ∣ P → p < bound)
    (hcov : ∀ m, 2 ≤ m → m < bound → 1 < Nat.gcd m P)
    (hlo : bound ≤ n) (hhi : n < bound * bound) :
    Nat.Prime n ↔ Nat.gcd n P = 1 := by
  constructor
  · intro hn
    by_contra hne
    have hgdvd : Nat.gcd n P ∣ n := Nat.gcd_dvd_left n P
    rcases hn.eq_one_or_self_of_dvd _ hgdvd with h1 | hself
    · exact hne h1
    · have hndvd : n ∣ P := hself ▸ Nat.gcd_dvd_right n P
      have := hprod n hn hndvd
      omega
  · intro hg
    by_contra hnp
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    set d := n.minFac
    have hd_prime : Nat.Prime d := Nat.minFac_prime hn1
    have hd2 : 2 ≤ d := hd_prime.two_le
    have hd_sq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hd_lt : d < bound := by nlinarith
    have hgd : 1 < Nat.gcd d P := hcov d hd2 hd_lt
    have hd_dvd : d ∣ n := Nat.minFac_dvd n
    have hgg : Nat.gcd d P ∣ Nat.gcd n P := Nat.gcd_dvd_gcd_of_dvd_left P hd_dvd
    rw [hg] at hgg
    have := Nat.le_of_dvd (by omega) hgg
    omega

private def checkAllTree (pred : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, lim => if Nat.blt a lim then pred a else true
  | d + 1, a, lim =>
    if Nat.blt a lim then
      checkAllTree pred d a lim && checkAllTree pred d (a + 2 ^ d) lim
    else true

private lemma checkAllTree_sound (pred : ℕ → Bool) :
    ∀ d a lim, checkAllTree pred d a lim = true →
      ∀ m, a ≤ m → m < a + 2 ^ d → m < lim → pred m = true := by
  intro d
  induction d with
  | zero =>
    intro a lim h m h1 h2 hlt
    have hma : m = a := by omega
    subst hma
    unfold checkAllTree at h
    have hblt : Nat.blt m lim = true := Nat.blt_eq.mpr hlt
    simp only [hblt, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro a lim h m h1 h2 hlt
    unfold checkAllTree at h
    have halim : Nat.blt a lim = true := Nat.blt_eq.mpr (by omega)
    simp only [halim, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hmid : m < a + 2 ^ d
    · exact ih a lim h.1 m h1 hmid hlt
    · exact ih (a + 2 ^ d) lim h.2 m (by omega) (by rw [pow_succ'] at h2; omega) hlt

private lemma list_all_pos_lt {L : List ℕ} {bound : ℕ}
    (h : L.all (fun q => Nat.blt 0 q && Nat.blt q bound) = true) :
    ∀ q ∈ L, 0 < q ∧ q < bound := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h1
  exact h1

private lemma prim47_prod_eq : smallPrimes47.prod = prim47 := rfl

private lemma prim47_factors_lt :
    smallPrimes47.all (fun q => Nat.blt 0 q && Nat.blt q 53) = true := rfl

private lemma prim47_cov_cert :
    checkAllTree (fun m => Nat.blt 1 (Nat.gcd m prim47)) 6 2 53 = true := rfl

private lemma prime_iff_gcd_prim47 {n : ℕ} (hlo : 53 ≤ n) (hhi : n < 2809) :
    Nat.Prime n ↔ Nat.gcd n prim47 = 1 := by
  refine prime_iff_gcd_eq_one_of_primorial (bound := 53) (by omega) ?_ ?_ hlo hhi
  · intro p hp hdvd
    rw [← prim47_prod_eq] at hdvd
    exact prime_dvd_list_prod_lt hp hdvd (list_all_pos_lt prim47_factors_lt)
  · intro m hm2 hmlt
    have := checkAllTree_sound _ 6 2 53 prim47_cov_cert m hm2 (by omega) hmlt
    exact Nat.blt_eq.mp this

private lemma prim210Q_prod_eq :
    smallPrimes467A.prod * smallPrimes467B.prod * smallPrimes467C.prod = prim210Q := rfl

private lemma prim467A_lt :
    smallPrimes467A.all (fun q => Nat.blt 0 q && Nat.blt q 479) = true := rfl

private lemma prim467B_lt :
    smallPrimes467B.all (fun q => Nat.blt 0 q && Nat.blt q 479) = true := rfl

private lemma prim467C_lt :
    smallPrimes467C.all (fun q => Nat.blt 0 q && Nat.blt q 479) = true := rfl

private lemma prim210Q_cov_cert :
    checkAllTree (fun m => Nat.blt 1 (Nat.gcd m prim210Q)) 9 2 479 = true := rfl

private lemma prime_iff_gcd_prim210Q {n : ℕ} (hlo : 479 ≤ n) (hhi : n < 229441) :
    Nat.Prime n ↔ Nat.gcd n prim210Q = 1 := by
  refine prime_iff_gcd_eq_one_of_primorial (bound := 479) (by omega) ?_ ?_ hlo hhi
  · intro p hp hdvd
    rw [← prim210Q_prod_eq] at hdvd
    rcases hp.dvd_mul.mp hdvd with hAB | hC
    · rcases hp.dvd_mul.mp hAB with hA | hB
      · exact prime_dvd_list_prod_lt hp hA (list_all_pos_lt prim467A_lt)
      · exact prime_dvd_list_prod_lt hp hB (list_all_pos_lt prim467B_lt)
    · exact prime_dvd_list_prod_lt hp hC (list_all_pos_lt prim467C_lt)
  · intro m hm2 hmlt
    have := checkAllTree_sound _ 9 2 479 prim210Q_cov_cert m hm2 (by omega) hmlt
    exact Nat.blt_eq.mp this

/-! ### Small-Range Primality and Binary-Tree Counting -/

private def isPrimeSmall (n : ℕ) : Bool :=
  match Nat.blt n 53 with
  | true => smallPrimes47.elem n
  | false => Nat.beq (Nat.gcd n prim47) 1

private def isComp53 (n : ℕ) : Bool :=
  Nat.blt n 2 ||
    (Nat.blt 2 n && Nat.beq (n % 2) 0) ||
    (Nat.blt 3 n && Nat.beq (n % 3) 0) ||
    (Nat.blt 5 n && Nat.beq (n % 5) 0) ||
    (Nat.blt 7 n && Nat.beq (n % 7) 0)

private lemma small53_complete_cert :
    checkAllTree (fun n => smallPrimes47.elem n || isComp53 n) 6 0 53 = true := rfl

private lemma prime_of_mem_smallPrimes47 {n : ℕ} (h : n ∈ smallPrimes47) : Nat.Prime n := by
  simp only [smallPrimes47, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma not_prime_of_isComp53 {n : ℕ} (h : isComp53 n = true) : ¬ Nat.Prime n := by
  intro hp
  have hdvd : ∀ k, 2 ≤ k → Nat.blt k n = true → Nat.beq (n % k) 0 = true → False := by
    intro k hk2 hlt hmod
    have hkl : k < n := Nat.blt_eq.mp hlt
    have hk0 : n % k = 0 := Nat.beq_eq.mp hmod
    have hkd : k ∣ n := Nat.dvd_of_mod_eq_zero hk0
    rcases hp.eq_one_or_self_of_dvd k hkd with hk1 | hkn
    · omega
    · omega
  unfold isComp53 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((h2 | ⟨h2l, h2m⟩) | ⟨h3l, h3m⟩) | ⟨h5l, h5m⟩) | ⟨h7l, h7m⟩)
  · have := Nat.blt_eq.mp h2; have := hp.two_le; omega
  · exact hdvd 2 (by omega) h2l h2m
  · exact hdvd 3 (by omega) h3l h3m
  · exact hdvd 5 (by omega) h5l h5m
  · exact hdvd 7 (by omega) h7l h7m

private lemma isPrimeSmall_iff {n : ℕ} (h : n < 2809) :
    isPrimeSmall n = true ↔ Nat.Prime n := by
  unfold isPrimeSmall
  cases hblt : Nat.blt n 53 with
  | true =>
    have hlt : n < 53 := Nat.blt_eq.mp hblt
    dsimp only
    constructor
    · intro he
      exact prime_of_mem_smallPrimes47 (by simpa using he)
    · intro hp
      have hc := checkAllTree_sound _ 6 0 53 small53_complete_cert n (Nat.zero_le _) (by omega) hlt
      rcases (Bool.or_eq_true _ _).mp hc with he | hcomp
      · exact he
      · exact absurd hp (not_prime_of_isComp53 hcomp)
  | false =>
    have hge : 53 ≤ n := by
      by_contra hlt
      push Not at hlt
      have := Nat.blt_eq.mpr hlt
      rw [hblt] at this
      exact Bool.false_ne_true this
    dsimp only
    rw [Nat.beq_eq, prime_iff_gcd_prim47 hge h]

private def cntPredTree (pred : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, a, lim => if Nat.blt a lim then (if pred a then 1 else 0) else 0
  | d + 1, a, lim =>
    if Nat.blt a lim then
      cntPredTree pred d a lim + cntPredTree pred d (a + 2 ^ d) lim
    else 0

private lemma cntPredTree_lim_eq (pred : ℕ → Bool) :
    ∀ d a lim₁ lim₂, a + 2 ^ d ≤ lim₁ → a + 2 ^ d ≤ lim₂ →
      cntPredTree pred d a lim₁ = cntPredTree pred d a lim₂ := by
  intro d
  induction d with
  | zero =>
    intro a lim₁ lim₂ h1 h2
    unfold cntPredTree
    have hb1 : Nat.blt a lim₁ = true := Nat.blt_eq.mpr (by omega)
    have hb2 : Nat.blt a lim₂ = true := Nat.blt_eq.mpr (by omega)
    simp only [hb1, hb2, ↓reduceIte]
  | succ d ih =>
    intro a lim₁ lim₂ h1 h2
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    have h2s : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    unfold cntPredTree
    have hb1 : Nat.blt a lim₁ = true := Nat.blt_eq.mpr (by omega)
    have hb2 : Nat.blt a lim₂ = true := Nat.blt_eq.mpr (by omega)
    simp only [hb1, hb2, ↓reduceIte]
    rw [ih a lim₁ lim₂ (by omega) (by omega),
      ih (a + 2 ^ d) lim₁ lim₂ (by omega) (by omega)]

private lemma cntPredTree_eq_card (pred : ℕ → Bool) :
    ∀ d a lim, lim ≤ a + 2 ^ d →
      cntPredTree pred d a lim = ((Finset.Ico a lim).filter (fun m => pred m = true)).card := by
  intro d
  induction d with
  | zero =>
    intro a lim hle
    unfold cntPredTree
    cases hblt : Nat.blt a lim with
    | true =>
      have hlt : a < lim := Nat.blt_eq.mp hblt
      have hlim : lim = a + 1 := by omega
      subst hlim
      simp only [↓reduceIte, Nat.Ico_succ_singleton]
      cases hp : pred a <;> simp [Finset.filter_singleton, hp]
    | false =>
      have hge : lim ≤ a := by
        by_contra hlt; push Not at hlt
        have := Nat.blt_eq.mpr hlt; rw [hblt] at this; exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp : Finset.Ico a lim = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp]; simp
  | succ d ih =>
    intro a lim hle
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    have h2s : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    unfold cntPredTree
    cases hblt : Nat.blt a lim with
    | true =>
      have hlt : a < lim := Nat.blt_eq.mp hblt
      simp only [↓reduceIte]
      by_cases hmid : lim ≤ a + 2 ^ d
      · have h2 : cntPredTree pred d (a + 2 ^ d) lim = 0 := by
          rw [ih (a + 2 ^ d) lim (by omega)]
          have hemp : Finset.Ico (a + 2 ^ d) lim = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hemp]; simp
        rw [h2, add_zero]
        exact ih a lim hmid
      · have hsplit : Finset.Ico a lim = Finset.Ico a (a + 2 ^ d) ∪ Finset.Ico (a + 2 ^ d) lim :=
          (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
        have hdisj : Disjoint (Finset.Ico a (a + 2 ^ d)) (Finset.Ico (a + 2 ^ d) lim) :=
          Finset.Ico_disjoint_Ico_consecutive a (a + 2 ^ d) lim
        have hlt1 : cntPredTree pred d a lim = cntPredTree pred d a (a + 2 ^ d) :=
          cntPredTree_lim_eq pred d a lim (a + 2 ^ d) (by omega) (le_refl _)
        rw [hlt1, ih a (a + 2 ^ d) (le_refl _), ih (a + 2 ^ d) lim (by omega),
          hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    | false =>
      have hge : lim ≤ a := by
        by_contra hlt; push Not at hlt
        have := Nat.blt_eq.mpr hlt; rw [hblt] at this; exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp : Finset.Ico a lim = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp]; simp

/-! ### Wheel-210 Primorial Block Counter -/

private def residues210Lo : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private def residues210Hi : List ℕ :=
  [107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157,
   163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

private def residues210 : List ℕ := residues210Lo ++ residues210Hi

private def isPrimeQ (n : ℕ) : ℕ :=
  match Nat.beq (Nat.gcd n primQ) 1 with
  | true => 1
  | false => 0

private def cntResList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, base => cntResList rs base + isPrimeQ (r + base)

private def cntBlock (b : ℕ) : ℕ :=
  let base := 210 * b
  cntResList residues210Lo base + cntResList residues210Hi base

private def cntTree : ℕ → ℕ → ℕ
  | 0, b => cntBlock b
  | k + 1, b => cntTree k b + cntTree k (b + 2 ^ k)

private def listStrictInc : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => Nat.blt prev x && listStrictInc x xs

private lemma listStrictInc_nodup : ∀ prev L, listStrictInc prev L = true →
    L.Nodup ∧ ∀ x ∈ L, prev < x := by
  intro prev L
  induction L generalizing prev with
  | nil => intro _; exact ⟨List.nodup_nil, by simp⟩
  | cons a as ih =>
    intro h
    unfold listStrictInc at h
    rw [Bool.and_eq_true, Nat.blt_eq] at h
    have ⟨hnd, hgt⟩ := ih a h.2
    refine ⟨List.nodup_cons.mpr ⟨fun ha => by have := hgt a ha; omega, hnd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (hgt x hmem)

private lemma res210_inc_cert : listStrictInc 0 residues210 = true := rfl

private lemma res210_props_cert :
    residues210.all (fun r => Nat.blt r 210 && Nat.beq (Nat.gcd r 210) 1) = true := rfl

private lemma res210_cov_cert :
    checkAllTree (fun r => !Nat.beq (Nat.gcd r 210) 1 || residues210.elem r) 8 0 210 = true := rfl

private lemma mem_residues210_iff {r : ℕ} :
    r ∈ residues210 ↔ r < 210 ∧ Nat.gcd r 210 = 1 := by
  constructor
  · intro hr
    have h := List.all_eq_true.mp res210_props_cert r hr
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    exact h
  · rintro ⟨hlt, hg⟩
    have hc := checkAllTree_sound _ 8 0 210 res210_cov_cert r (Nat.zero_le _) (by omega) hlt
    rw [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq.mpr hg] at hc
    rcases hc with hfalse | he
    · exact absurd hfalse (by decide)
    · simpa using he

private lemma cntResList_eq_card (L : List ℕ) (base : ℕ) (hnd : L.Nodup) :
    cntResList L base = (L.toFinset.filter (fun r => Nat.gcd (r + base) primQ = 1)).card := by
  induction L with
  | nil => simp [cntResList]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    unfold cntResList
    rw [ih hnd.2, List.toFinset_cons, Finset.filter_insert]
    have hnotmem : a ∉ as.toFinset.filter (fun r => Nat.gcd (r + base) primQ = 1) := by
      simp [hnd.1]
    unfold isPrimeQ
    cases hbeq : Nat.beq (Nat.gcd (a + base) primQ) 1 with
    | true =>
      have hg : Nat.gcd (a + base) primQ = 1 := Nat.beq_eq.mp hbeq
      simp only [hg, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
    | false =>
      have hg : Nat.gcd (a + base) primQ ≠ 1 := by
        intro heq
        have := Nat.beq_eq.mpr heq; rw [hbeq] at this; exact Bool.false_ne_true this
      simp only [hg, ↓reduceIte, add_zero]

private lemma cntBlock_eq_card {b : ℕ} (hlo : 3 ≤ b) (hhi : 210 * (b + 1) ≤ 229441) :
    cntBlock b = ((Finset.Ico (210 * b) (210 * (b + 1))).filter Nat.Prime).card := by
  have hnd : residues210.Nodup := (listStrictInc_nodup 0 residues210 res210_inc_cert).1
  have hnd_app : (residues210Lo ++ residues210Hi).Nodup := hnd
  rw [List.nodup_append] at hnd_app
  have hdisj : Disjoint residues210Lo.toFinset residues210Hi.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxLo hxHi
    exact hnd_app.2.2 x (List.mem_toFinset.mp hxLo) x (List.mem_toFinset.mp hxHi) rfl
  unfold cntBlock
  dsimp only
  rw [cntResList_eq_card _ _ hnd_app.1, cntResList_eq_card _ _ hnd_app.2.1,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    ← Finset.filter_union, ← List.toFinset_append]
  change (residues210.toFinset.filter (fun r => Nat.gcd (r + 210 * b) primQ = 1)).card = _
  refine Finset.card_bij (fun r _ => r + 210 * b) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_Ico] at hr ⊢
    rcases mem_residues210_iff.mp hr.1 with ⟨hrlt, hrg⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [prime_iff_gcd_prim210Q (by omega) (by omega)]
    change Nat.Coprime (r + 210 * b) (210 * primQ)
    refine Nat.Coprime.mul_right ?_ hr.2
    change Nat.gcd (r + 210 * b) 210 = 1
    rw [Nat.gcd_add_mul_left_left]
    exact hrg
  · intro r₁ _ r₂ _ heq; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    refine ⟨m - 210 * b, ?_, by omega⟩
    simp only [Finset.mem_filter, List.mem_toFinset]
    have hmp : Nat.gcd m prim210Q = 1 :=
      (prime_iff_gcd_prim210Q (by omega) (by omega)).mp hm.2
    have hcop : Nat.Coprime m (210 * primQ) := hmp
    have h210 : Nat.gcd m 210 = 1 := Nat.Coprime.coprime_mul_right_right hcop
    have hQ : Nat.gcd m primQ = 1 := Nat.Coprime.coprime_mul_left_right hcop
    have hr_add : m - 210 * b + 210 * b = m := by omega
    refine ⟨mem_residues210_iff.mpr ⟨by omega, ?_⟩, ?_⟩
    · have := h210
      rw [← hr_add, Nat.gcd_add_mul_left_left] at this
      exact this
    · rwa [hr_add]

private lemma cntTree_eq_card : ∀ k b, 3 ≤ b → 210 * (b + 2 ^ k) ≤ 229441 →
    cntTree k b = ((Finset.Ico (210 * b) (210 * (b + 2 ^ k))).filter Nat.Prime).card := by
  intro k
  induction k with
  | zero =>
    intro b hlo hhi
    simpa [cntTree] using cntBlock_eq_card hlo hhi
  | succ k ih =>
    intro b hlo hhi
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2s : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; omega
    unfold cntTree
    have h1 := ih b hlo (by omega)
    have h2 := ih (b + 2 ^ k) (by omega) (by omega)
    rw [h1, h2]
    have heq : b + 2 ^ (k + 1) = b + 2 ^ k + 2 ^ k := by omega
    rw [heq]
    have hsplit := (Finset.Ico_union_Ico_eq_Ico (a := 210 * b) (b := 210 * (b + 2 ^ k))
      (c := 210 * (b + 2 ^ k + 2 ^ k)) (by omega) (by omega)).symm
    have hdisj := Finset.Ico_disjoint_Ico_consecutive
      (210 * b) (210 * (b + 2 ^ k)) (210 * (b + 2 ^ k + 2 ^ k))
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

/-! ### Fixed-Point Rosser–Schoenfeld and Chebyshev `θ` Checkers -/

private def checkRsLog (n target : ℕ) : Bool :=
  let L := logFix (1000000000 * n)
  match Nat.ble 1000000002 L with
  | false => false
  | true =>
    let LL := logFix (L - 2)
    Nat.ble (4 * n + 1000000000 * target) (n * (L + LL))

private lemma checkRsLog_sound {n target : ℕ} (hn1 : 1 ≤ n) (hn_hi : n ≤ 500000)
    (h : checkRsLog n target = true) :
    (target : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
  unfold checkRsLog at h
  dsimp only at h
  set L := logFix (1000000000 * n)
  cases hble : Nat.ble 1000000002 L with
  | false => rw [hble] at h; dsimp only at h; exact False.elim (Bool.false_ne_true h)
  | true =>
    rw [hble] at h
    dsimp only at h
    have hL_ge : 1000000002 ≤ L := Nat.ble_eq.mp hble
    have h_ineq : 4 * n + 1000000000 * target ≤ n * (L + logFix (L - 2)) := Nat.ble_eq.mp h
    have hlog1 := logFix_sound (a := 1000000000 * n) (by omega) (by omega)
    have hdiv1 : ((1000000000 * n : ℕ) : ℝ) / 1000000000 = (n : ℝ) := by push_cast; ring
    rw [hdiv1] at hlog1
    have hL_le : ((L - 2 : ℕ) : ℝ) / 1000000000 ≤ Real.log n := by
      have h1 := (abs_le.mp hlog1).2
      rw [Nat.cast_sub (by omega : 2 ≤ L)]
      push_cast
      linarith
    have hL_hi : L - 2 ≤ 500000000000000 := by
      have h1 := (abs_le.mp hlog1).2
      have hln : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hnr : (n : ℝ) ≤ 500000 := by exact_mod_cast hn_hi
      have hLr : (L : ℝ) ≤ 500000000000000 := by linarith
      have : L ≤ 500000000000000 := by exact_mod_cast hLr
      omega
    have hlog2 := logFix_sound (a := L - 2) (by omega) hL_hi
    have hLL_le : ((logFix (L - 2) : ℕ) : ℝ) / 1000000000 - 2 / 1000000000 ≤
        Real.log (Real.log n) := by
      have h1 := (abs_le.mp hlog2).2
      have hL2_pos : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) / 1000000000 := by
        have : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 2)
        positivity
      have hmono : Real.log (((L - 2 : ℕ) : ℝ) / 1000000000) ≤ Real.log (Real.log n) :=
        Real.log_le_log hL2_pos hL_le
      linarith
    have hL_le' : ((L : ℕ) : ℝ) / 1000000000 - 2 / 1000000000 ≤ Real.log n := by
      linarith [(abs_le.mp hlog1).2]
    have hineq_r : 4 * (n : ℝ) + 1000000000 * (target : ℝ) ≤
        (n : ℝ) * ((L : ℝ) + (logFix (L - 2) : ℝ)) := by exact_mod_cast h_ineq
    have hsum : ((L : ℝ) + (logFix (L - 2) : ℝ) - 4) / 1000000000 ≤
        Real.log n + Real.log (Real.log n) := by linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (target : ℝ) ≤ (n : ℝ) * (((L : ℝ) + (logFix (L - 2) : ℝ) - 4) / 1000000000) := by
          linarith
      _ ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) :=
          mul_le_mul_of_nonneg_left hsum hn0

private lemma rs_rhs_mono {m n : ℕ} (hm : 6 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) * (Real.log m + Real.log (Real.log m)) ≤
      (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hlogm_gt1 : 1 ≤ Real.log (m : ℝ) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) := by
      have := Real.exp_one_lt_d9
      have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlog_mono : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos hmn_r
  have hll_mono : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlog_mono
  have hll_nonneg : 0 ≤ Real.log (Real.log (m : ℝ)) := Real.log_nonneg hlogm_gt1
  exact mul_le_mul hmn_r (_root_.add_le_add hlog_mono hll_mono) (by linarith) (by positivity)

private lemma nth_prime_sub_one_le_of_count {n hi : ℕ} (hn : 1 ≤ n)
    (hle : n ≤ Nat.count Nat.Prime hi) : Nat.nth Nat.Prime (n - 1) ≤ hi - 1 := by
  have hlt : n - 1 < Nat.count Nat.Prime hi := by omega
  have hgc : Nat.nth Nat.Prime (n - 1) < hi := by
    by_contra hge
    push Not at hge
    have hle' : Nat.count Nat.Prime hi ≤ n - 1 :=
      (Nat.gc_count_nth Nat.infinite_setOfPred_prime hi (n - 1)).mpr hge
    omega
  omega

private noncomputable def thetaRange (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, Real.log p

private lemma thetaRange_add_Ico {lo hi : ℕ} (hle : lo ≤ hi) :
    thetaRange hi = thetaRange lo + ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, Real.log p := by
  unfold thetaRange
  have hsplit : Finset.range hi = Finset.range lo ∪ Finset.Ico lo hi := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range lo) (Finset.Ico lo hi) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]

private lemma sum_log_Ico_le {lo hi : ℕ} (hhi1 : 2 ≤ hi) (hhi_ub : hi - 1 ≤ 500000) :
    ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, Real.log p ≤
      (((Finset.Ico lo hi).filter Nat.Prime).card : ℝ) *
        (((logFix (1000000000 * (hi - 1)) + 2 : ℕ) : ℝ) / 1000000000) := by
  have hlog := logFix_sound (a := 1000000000 * (hi - 1)) (by omega) (by omega)
  have hdiv : ((1000000000 * (hi - 1) : ℕ) : ℝ) / 1000000000 = ((hi - 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hdiv] at hlog
  have hlog_ub : Real.log ((hi - 1 : ℕ) : ℝ) ≤
      ((logFix (1000000000 * (hi - 1)) + 2 : ℕ) : ℝ) / 1000000000 := by
    have h1 := (abs_le.mp hlog).1
    push_cast
    linarith
  calc ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, Real.log p
      ≤ ∑ _p ∈ (Finset.Ico lo hi).filter Nat.Prime,
          ((logFix (1000000000 * (hi - 1)) + 2 : ℕ) : ℝ) / 1000000000 := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Ico] at hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
        have hp_le : (p : ℝ) ≤ ((hi - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ hi - 1)
        exact (Real.log_le_log hp_pos hp_le).trans hlog_ub
    _ = (((Finset.Ico lo hi).filter Nat.Prime).card : ℝ) *
          (((logFix (1000000000 * (hi - 1)) + 2 : ℕ) : ℝ) / 1000000000) := by
        simp [nsmul_eq_mul]

private lemma count_add_Ico {lo hi : ℕ} (hle : lo ≤ hi) :
    Nat.count Nat.Prime hi =
      Nat.count Nat.Prime lo + ((Finset.Ico lo hi).filter Nat.Prime).card := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsplit : Finset.range hi = Finset.range lo ∪ Finset.Ico lo hi := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range lo) (Finset.Ico lo hi) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private lemma rs_step {hi c_lo : ℕ}
    (hprev : ∀ n, 6 ≤ n → n ≤ c_lo →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)))
    (hc_hi_ub : Nat.count Nat.Prime hi ≤ 500000)
    (hchk : 6 ≤ Nat.count Nat.Prime hi → checkRsLog (max 6 (c_lo + 1)) (hi - 1) = true) :
    ∀ n, 6 ≤ n → n ≤ Nat.count Nat.Prime hi →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
  intro n hn6 hnle
  by_cases hle_prev : n ≤ c_lo
  · exact hprev n hn6 hle_prev
  · have h6hi : 6 ≤ Nat.count Nat.Prime hi := by omega
    have hchk' := hchk h6hi
    set m := max 6 (c_lo + 1)
    have hm6 : 6 ≤ m := le_max_left _ _
    have hmn : m ≤ n := by omega
    have hm_ub : m ≤ 500000 := by omega
    have hp_le : Nat.nth Nat.Prime (n - 1) ≤ hi - 1 :=
      nth_prime_sub_one_le_of_count (by omega) hnle
    have hp_r : (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ ((hi - 1 : ℕ) : ℝ) := by exact_mod_cast hp_le
    exact hp_r.trans ((checkRsLog_sound (by omega) hm_ub hchk').trans (rs_rhs_mono hm6 hmn))

/-! ### Phase 1: Small Range `[0, 2520)` -/

private def runSmall : List ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ
  | [], lo, c, th => (true, lo, c, th)
  | hi :: rest, lo, c, th =>
    let okBounds := Nat.ble lo hi && Nat.ble hi (lo + 256) && Nat.ble 2 hi && Nat.blt hi 2809
    let cnt := cntPredTree isPrimeSmall 8 lo hi
    let c' := c + cnt
    let okRs := if Nat.ble 6 c' then checkRsLog (max 6 (c + 1)) (hi - 1) else true
    let okC := Nat.ble c' 500000
    let th' := th + cnt * (logFix (1000000000 * (hi - 1)) + 2)
    let r := runSmall rest hi c' th'
    (okBounds && okRs && okC && r.1, r.2)

private lemma runSmall_sound : ∀ L (lo c th lo' c' th' : ℕ),
    Nat.count Nat.Prime lo = c →
    thetaRange lo ≤ (th : ℝ) / 1000000000 →
    (∀ n, 6 ≤ n → n ≤ c →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n))) →
    runSmall L lo c th = (true, lo', c', th') →
    Nat.count Nat.Prime lo' = c' ∧
    thetaRange lo' ≤ (th' : ℝ) / 1000000000 ∧
    (∀ n, 6 ≤ n → n ≤ c' →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n))) := by
  intro L
  induction L with
  | nil =>
    intro lo c th lo' c' th' hc hth hrs hrun
    unfold runSmall at hrun
    rcases Prod.mk.inj hrun with ⟨_, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
    rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
    exact ⟨hc, hth, hrs⟩
  | cons hi rest ih =>
    intro lo c th lo' c' th' hc hth hrs hrun
    unfold runSmall at hrun
    dsimp only at hrun
    rcases Prod.mk.inj hrun with ⟨hok, hres⟩
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨hlohi, hstep⟩, hhi2⟩, hhi2809⟩, hokRs⟩, hokC⟩, hrest1⟩
    have hcnt_eq : cntPredTree isPrimeSmall 8 lo hi =
        ((Finset.Ico lo hi).filter Nat.Prime).card := by
      rw [cntPredTree_eq_card isPrimeSmall 8 lo hi (by omega)]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hm, hp⟩; exact ⟨hm, (isPrimeSmall_iff (by omega)).mp hp⟩
      · rintro ⟨hm, hp⟩; exact ⟨hm, (isPrimeSmall_iff (by omega)).mpr hp⟩
    have hc' : Nat.count Nat.Prime hi = c + cntPredTree isPrimeSmall 8 lo hi := by
      rw [count_add_Ico hlohi, hc, hcnt_eq]
    have hth' : thetaRange hi ≤
        ((th + cntPredTree isPrimeSmall 8 lo hi *
          (logFix (1000000000 * (hi - 1)) + 2) : ℕ) : ℝ) / 1000000000 := by
      rw [thetaRange_add_Ico hlohi]
      have hico := sum_log_Ico_le (lo := lo) (hi := hi) hhi2 (by omega)
      rw [← hcnt_eq] at hico
      push_cast at hico ⊢
      linarith
    have hrs' : ∀ n, 6 ≤ n → n ≤ c + cntPredTree isPrimeSmall 8 lo hi →
        (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
      rw [← hc'] at hokC hokRs ⊢
      refine rs_step hrs hokC (fun h6 => ?_)
      simp only [h6, ↓reduceIte] at hokRs
      exact hokRs
    have hrest : runSmall rest hi (c + cntPredTree isPrimeSmall 8 lo hi)
        (th + cntPredTree isPrimeSmall 8 lo hi * (logFix (1000000000 * (hi - 1)) + 2)) =
        (true, lo', c', th') :=
      Prod.ext hrest1 hres
    exact ih hi (c + cntPredTree isPrimeSmall 8 lo hi)
      (th + cntPredTree isPrimeSmall 8 lo hi * (logFix (1000000000 * (hi - 1)) + 2))
      lo' c' th' hc' hth' hrs' hrest

private def smallEnds : List ℕ :=
  [13, 15, 19, 23, 27, 32, 41, 46, 56, 66, 77, 93, 110, 139, 163, 188, 219, 251,
   291, 344, 392, 455, 526, 614, 710, 824, 947, 1080, 1240, 1426, 1599, 1825,
   2079, 2335, 2520]

private lemma smallEnds_cert :
    runSmall smallEnds 0 0 0 = (true, 2520, 368, 2470472844959) := rfl

private lemma phase1_state :
    Nat.count Nat.Prime 2520 = 368 ∧
    thetaRange 2520 ≤ (2470472844959 : ℝ) / 1000000000 ∧
    (∀ n, 6 ≤ n → n ≤ 368 →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n))) :=
  runSmall_sound smallEnds 0 0 0 2520 368 2470472844959 (by simp) (by simp [thetaRange])
    (fun _ hn6 h0 => by omega) smallEnds_cert

/-! ### Phase 2: Wheel-210 Power-of-2 Block Chunks -/

private def runBlocks : List ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ
  | [], b, c, th => (true, b, c, th)
  | k :: rest, b, c, th =>
    let nb := b + 2 ^ k
    let okBounds := Nat.ble 3 b && Nat.ble (210 * nb) 229441
    let cnt := cntTree k b
    let c' := c + cnt
    let hi := 210 * nb - 1
    let okRs := if Nat.ble 6 c' then checkRsLog (max 6 (c + 1)) hi else true
    let okC := Nat.ble c' 500000
    let th' := th + cnt * (logFix (1000000000 * hi) + 2)
    let r := runBlocks rest nb c' th'
    (okBounds && okRs && okC && r.1, r.2)

private lemma runBlocks_sound : ∀ L (b c th b' c' th' : ℕ),
    Nat.count Nat.Prime (210 * b) = c →
    thetaRange (210 * b) ≤ (th : ℝ) / 1000000000 →
    (∀ n, 6 ≤ n → n ≤ c →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n))) →
    runBlocks L b c th = (true, b', c', th') →
    Nat.count Nat.Prime (210 * b') = c' ∧
    thetaRange (210 * b') ≤ (th' : ℝ) / 1000000000 ∧
    (∀ n, 6 ≤ n → n ≤ c' →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n))) := by
  intro L
  induction L with
  | nil =>
    intro b c th b' c' th' hc hth hrs hrun
    unfold runBlocks at hrun
    rcases Prod.mk.inj hrun with ⟨_, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
    rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
    exact ⟨hc, hth, hrs⟩
  | cons k rest ih =>
    intro b c th b' c' th' hc hth hrs hrun
    unfold runBlocks at hrun
    dsimp only at hrun
    rcases Prod.mk.inj hrun with ⟨hok, hres⟩
    simp only [Bool.and_eq_true, Nat.ble_eq] at hok
    rcases hok with ⟨⟨⟨⟨hb3, hnb_ub⟩, hokRs⟩, hokC⟩, hrest1⟩
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hcnt_eq : cntTree k b =
        ((Finset.Ico (210 * b) (210 * (b + 2 ^ k))).filter Nat.Prime).card :=
      cntTree_eq_card k b hb3 hnb_ub
    have hle : 210 * b ≤ 210 * (b + 2 ^ k) := by omega
    have hc' : Nat.count Nat.Prime (210 * (b + 2 ^ k)) = c + cntTree k b := by
      rw [count_add_Ico hle, hc, hcnt_eq]
    have hth' : thetaRange (210 * (b + 2 ^ k)) ≤
        ((th + cntTree k b *
          (logFix (1000000000 * (210 * (b + 2 ^ k) - 1)) + 2) : ℕ) : ℝ) / 1000000000 := by
      rw [thetaRange_add_Ico hle]
      have hico := sum_log_Ico_le (lo := 210 * b) (hi := 210 * (b + 2 ^ k)) (by omega) (by omega)
      rw [← hcnt_eq] at hico
      push_cast at hico ⊢
      linarith
    have hrs' : ∀ n, 6 ≤ n → n ≤ c + cntTree k b →
        (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
      rw [← hc'] at hokC hokRs ⊢
      refine rs_step hrs hokC (fun h6 => ?_)
      simp only [h6, ↓reduceIte] at hokRs
      exact hokRs
    have hrest : runBlocks rest (b + 2 ^ k) (c + cntTree k b)
        (th + cntTree k b * (logFix (1000000000 * (210 * (b + 2 ^ k) - 1)) + 2)) =
        (true, b', c', th') :=
      Prod.ext hrest1 hres
    exact ih (b + 2 ^ k) (c + cntTree k b)
      (th + cntTree k b * (logFix (1000000000 * (210 * (b + 2 ^ k) - 1)) + 2))
      b' c' th' hc' hth' hrs' hrest

private def blockKs1 : List ℕ :=
  [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]

private def blockKs2 : List ℕ :=
  [3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def blockKs3 : List ℕ :=
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 1]

private def blockKs4 : List ℕ :=
  [4, 4, 4, 4, 4, 4, 4, 4]

private lemma chunk1_cert :
    runBlocks blockKs1 12 368 2470472844959 = (true, 122, 2821, 25538926098315) := rfl

private lemma chunk2_cert :
    runBlocks blockKs2 122 2821 25538926098315 = (true, 530, 10559, 111199116691940) := rfl

private lemma chunk3_cert :
    runBlocks blockKs3 530 10559 111199116691940 = (true, 952, 17978, 199856087172143) := rfl

private lemma chunk4_cert :
    runBlocks blockKs4 952 17978 199856087172143 = (true, 1080, 20167, 226732389649635) := rfl

private lemma state_at_952 :
    Nat.count Nat.Prime 199920 = 17978 ∧
    thetaRange 199920 ≤ (199856087172143 : ℝ) / 1000000000 ∧
    (∀ n, 6 ≤ n → n ≤ 17978 →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n))) := by
  have h0 := phase1_state
  have h1 := runBlocks_sound blockKs1 12 368 2470472844959 122 2821 25538926098315
    h0.1 h0.2.1 h0.2.2 chunk1_cert
  have h2 := runBlocks_sound blockKs2 122 2821 25538926098315 530 10559 111199116691940
    h1.1 h1.2.1 h1.2.2 chunk2_cert
  have h3 := runBlocks_sound blockKs3 530 10559 111199116691940 952 17978 199856087172143
    h2.1 h2.2.1 h2.2.2 chunk3_cert
  exact h3

private lemma tail_count_cert :
    cntPredTree (fun m => Nat.beq (Nat.gcd m prim210Q) 1) 7 199920 200001 = 6 := rfl

private lemma logFix_200000_cert :
    logFix 200000000000000 = 12206072645 := rfl

private lemma count_200001 : Nat.count Nat.Prime 200001 = 17984 := by
  have hico : ((Finset.Ico 199920 200001).filter Nat.Prime).card = 6 := by
    have htree := cntPredTree_eq_card (fun m => Nat.beq (Nat.gcd m prim210Q) 1) 7 199920 200001
      (by omega)
    rw [tail_count_cert] at htree
    rw [htree]
    refine congrArg Finset.card ?_
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hp⟩
      exact ⟨hm, Nat.beq_eq.mpr ((prime_iff_gcd_prim210Q (by omega) (by omega)).mp hp)⟩
    · rintro ⟨hm, hg⟩
      exact ⟨hm, (prime_iff_gcd_prim210Q (by omega) (by omega)).mpr (Nat.beq_eq.mp hg)⟩
  rw [count_add_Ico (lo := 199920) (hi := 200001) (by omega), state_at_952.1, hico]

/-! ### Exported Finite Prime Certificates -/

public section

/-- **Rosser–Schoenfeld $n$-th prime upper bound for $6 \le n \le 20000$**:
for every natural number $n$ with $6 \le n \le 20000$,
$p_{n - 1} \le n(\log n + \log \log n)$. -/
theorem rosserSchoenfeld_le_20000 {n : ℕ} (hn6 : 6 ≤ n) (hn : n ≤ 20000) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
  have h3 := state_at_952
  have h4 := runBlocks_sound blockKs4 952 17978 199856087172143 1080 20167 226732389649635
    h3.1 h3.2.1 h3.2.2 chunk4_cert
  exact h4.2.2 n hn6 (by omega)

/-- Exact prime count at $200000$: $\pi(200000) = 17984$. -/
theorem primeCounting_200000 : Nat.primeCounting 200000 = 17984 :=
  count_200001

/-- Explicit Chebyshev $\theta$ upper bound at $200000$: $\theta(200000) \le 200000$. -/
theorem theta_200000_le : Chebyshev.theta 200000 ≤ 200000 := by
  have htheta_eq : Chebyshev.theta 200000 = thetaRange 200001 := by
    rw [Chebyshev.theta_eq_sum_Icc]
    unfold thetaRange
    have hfl : ⌊(200000 : ℝ)⌋₊ = 200000 := Nat.floor_natCast 200000
    rw [hfl]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [htheta_eq, thetaRange_add_Ico (lo := 199920) (hi := 200001) (by omega)]
  have hico_card : ((Finset.Ico 199920 200001).filter Nat.Prime).card = 6 := by
    have h1 := count_add_Ico (lo := 199920) (hi := 200001) (by omega)
    rw [count_200001, state_at_952.1] at h1
    omega
  have hico_sum := sum_log_Ico_le (lo := 199920) (hi := 200001) (by omega) (by omega)
  rw [hico_card] at hico_sum
  have hmul : 1000000000 * (200001 - 1) = 200000000000000 := by norm_num
  rw [hmul, logFix_200000_cert] at hico_sum
  have h952 := state_at_952.2.1
  norm_num at hico_sum ⊢
  linarith

end

end Nat.ExplicitPrimeAbundancy
