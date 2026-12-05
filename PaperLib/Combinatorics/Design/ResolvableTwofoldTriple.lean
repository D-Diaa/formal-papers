module

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple
public import PaperLib.Combinatorics.Design.TwofoldTripleFrame
import PaperLib.Combinatorics.BlockDesign.ResolvableSmallOrders
import PaperLib.Combinatorics.Design.TwofoldTripleInflation
import PaperLib.Combinatorics.Design.TwofoldTripleBases
import PaperLib.Combinatorics.Design.HoleyTripleBases

/-!
# Existence of Simple Resolvable Twofold Triple Systems

Constructive proof under standard Lean axioms of the complete existence theorem for simple
resolvable twofold triple systems $\mathrm{RTS}(v, 2)$ without repeated blocks (Shen 1987;
Colbourn--Rosa 1999; Abel--Ge--Yin 2007): for every finite type `X` of cardinality `v` with
`3 ∣ v`, `v ≠ 3`, and `v ≠ 6`, there exists a simple resolvable $\mathrm{TS}(v, 2)$ on `X`.

The proof combines:
- the explicit $9$-point holey base case `HRTS(6; 3)` ($g = 6$) constructed here;
- the $11$ cyclic holey base cases `HRTS(3k; 3)` ($3 \le k \le 13$) from
  `PaperLib.Combinatorics.Design.HoleyTripleBases`;
- the $18$ one-rotational base cases `RTS(v, 2)` from
  `PaperLib.Combinatorics.Design.TwofoldTripleBases` together with orders $0$ and $9$
  from `PaperLib.Combinatorics.BlockDesign.ResolvableSmallOrders`;
- Wilson's $\mathrm{TD}(5, m)$ inflation and $3$-frame filling recursion from
  `PaperLib.Combinatorics.Design.TwofoldTripleFrame` and
  `PaperLib.Combinatorics.Design.TwofoldTripleInflation`.

## Main declarations

- `PaperLib.BlockDesign.existsHRTS3_six`: explicit simple $\mathrm{HRTS}(6; 3)$ on $9$ points.
- `PaperLib.BlockDesign.existsRTS2_three_mul`: simple resolvable $\mathrm{TS}(3n, 2)$ for every
  $n \notin \{1, 2\}$.
- `PaperLib.BlockDesign.exists_isTripleSystem_two_isResolvable_of_three_dvd`: unconditional
  existence of a simple resolvable $\mathrm{TS}(v, 2)$ on any `v`-element finite type `X` with
  `3 ∣ v`, `v ≠ 3`, and `v ≠ 6`.

## References

- H. Hanani, "On resolvable balanced incomplete block designs," *J. Combin. Theory Ser. A* **17**
  (1974), no. 3, 275--289.
- R. Rees and D. R. Stinson, "On resolvable group-divisible designs with block size $3$,"
  *Ars Combin.* **23** (1987), 107--120.
- H. Shen, "Resolvable twofold triple systems without repeated blocks," *Kexue Tongbao* **32**
  (1987), 1441--1442.
- C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford Mathematical Monographs, Oxford University
  Press, Oxford, 1999, DOI: `10.1093/oso/9780198535768.001.0001`.
- R. J. R. Abel, G. Ge, and J. Yin, "Resolvable and Near-Resolvable Designs," in *Handbook of
  Combinatorial Designs*, 2nd ed., C. J. Colbourn and J. H. Dinitz (eds.), Chapman & Hall/CRC,
  Boca Raton, FL, 2007, pp. 124--132, DOI: `10.1201/9781420010541`.
-/

open Finset

public section

namespace PaperLib.BlockDesign

/-! ### Section 1: Explicit Holey Base Case `HRTS(6; 3)` -/

section HRTS6

private abbrev P6 := Fin 6 ⊕ Fin 3

private def l6 (i : Fin 6) : P6 := Sum.inl i

private def r6 (j : Fin 3) : P6 := Sum.inr j

private def hrts6Full : Fin 6 → Finset (Finset P6)
  | ⟨0, _⟩ => {{l6 0, l6 4, r6 0}, {l6 1, l6 2, r6 1}, {l6 3, l6 5, r6 2}}
  | ⟨1, _⟩ => {{l6 0, l6 5, r6 0}, {l6 1, l6 4, r6 1}, {l6 2, l6 3, r6 2}}
  | ⟨2, _⟩ => {{l6 0, l6 2, r6 2}, {l6 1, l6 5, r6 0}, {l6 3, l6 4, r6 1}}
  | ⟨3, _⟩ => {{l6 0, l6 3, r6 1}, {l6 1, l6 5, r6 2}, {l6 2, l6 4, r6 0}}
  | ⟨4, _⟩ => {{l6 0, l6 4, r6 2}, {l6 1, l6 3, r6 0}, {l6 2, l6 5, r6 1}}
  | ⟨5, _⟩ => {{l6 0, l6 5, r6 1}, {l6 1, l6 4, r6 2}, {l6 2, l6 3, r6 0}}

private def hrts6Pure : Fin 2 → Finset (Finset (Fin 6))
  | ⟨0, _⟩ => {{0, 1, 2}, {3, 4, 5}}
  | ⟨1, _⟩ => {{0, 1, 3}, {2, 4, 5}}

private lemma hrts6Full_card (i : Fin 6) : ∀ B ∈ hrts6Full i, #B = 3 := by
  fin_cases i <;>
    (intro B hB; simp only [hrts6Full, mem_insert, mem_singleton] at hB
     rcases hB with rfl | rfl | rfl <;> decide)

private lemma hrts6Full_parallel (i : Fin 6) :
    _root_.BlockDesign.IsParallelClass (hrts6Full i) ∧ ∀ B ∈ hrts6Full i, #B = 3 := by
  refine ⟨_root_.BlockDesign.isParallelClass_iff.mpr ⟨?_, ?_, ?_⟩, hrts6Full_card i⟩
  · intro B hB
    exact card_pos.mp (by rw [hrts6Full_card i B hB]; omega)
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [mem_coe] at hB₁ hB₂
    fin_cases i <;>
      (simp only [hrts6Full, mem_insert, mem_singleton] at hB₁ hB₂
       rcases hB₁ with rfl | rfl | rfl <;> rcases hB₂ with rfl | rfl | rfl <;>
         first | exact absurd rfl hne | decide)
  · intro x
    fin_cases i <;> fin_cases x <;> decide

private lemma hrts6Pure_card (j : Fin 2) : ∀ B ∈ hrts6Pure j, #B = 3 := by
  fin_cases j <;>
    (intro B hB; simp only [hrts6Pure, mem_insert, mem_singleton] at hB
     rcases hB with rfl | rfl <;> decide)

private lemma hrts6Pure_parallel (j : Fin 2) :
    _root_.BlockDesign.IsParallelClass (hrts6Pure j) ∧ ∀ B ∈ hrts6Pure j, #B = 3 := by
  refine ⟨_root_.BlockDesign.isParallelClass_iff.mpr ⟨?_, ?_, ?_⟩, hrts6Pure_card j⟩
  · intro B hB
    exact card_pos.mp (by rw [hrts6Pure_card j B hB]; omega)
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [mem_coe] at hB₁ hB₂
    fin_cases j <;>
      (simp only [hrts6Pure, mem_insert, mem_singleton] at hB₁ hB₂
       rcases hB₁ with rfl | rfl <;> rcases hB₂ with rfl | rfl <;>
         first | exact absurd rfl hne | decide)
  · intro x
    fin_cases j <;> fin_cases x <;> decide

private lemma hrts6_disjoint (k₁ k₂ : Fin 6 ⊕ Fin 2) (hne : k₁ ≠ k₂) :
    Disjoint
      (Sum.elim hrts6Full
        (fun j ↦ (hrts6Pure j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding) k₁)
      (Sum.elim hrts6Full
        (fun j ↦ (hrts6Pure j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding) k₂) :=
  by revert k₁ k₂ hne; decide

private lemma hrts6_pair (x y : Fin 6 ⊕ Fin 3) :
    x ≠ y →
      #(((Finset.univ : Finset (Fin 6 ⊕ Fin 2)).biUnion
          (Sum.elim hrts6Full fun j ↦
            (hrts6Pure j).map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding)).filter
        fun B ↦ x ∈ B ∧ y ∈ B) =
      match x, y with
      | Sum.inr _, Sum.inr _ => 0
      | _, _ => 2 := by
  revert x y
  decide

/-- Base case $g = 6$: explicit simple $\mathrm{HRTS}(6; 3)$ on $9$ points. -/
theorem existsHRTS3_six : ExistsHRTS3 6 :=
  (existsHRTS3_iff 6).mpr
    ⟨hrts6Full, hrts6Pure, (isHRTS3_iff 6 hrts6Full hrts6Pure).mpr
      ⟨hrts6Full_parallel, hrts6Pure_parallel, hrts6_disjoint,
        fun x y hxy ↦ by
          have h := hrts6_pair x y hxy
          rcases x with a | i <;> rcases y with b | j <;> exact h⟩⟩

end HRTS6

/-! ### Section 2: `TD(5, m)` Decomposition for All Valid Orders $k \ge 16$ -/

section TD5Decomposition

private def IsValidHRTSParam (k : ℕ) : Prop :=
  k = 0 ∨ (2 ≤ k ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 17 ∧ k ≠ 21 ∧ k ≠ 26 ∧ k ≠ 27 ∧ k ≠ 29)

private lemma hasTD5_four : HasTD5 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using hasTD5_prime_pow 2 2 (by omega) (by decide)

private lemma hasTD5_eight : HasTD5 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using hasTD5_prime_pow 2 3 (by omega) (by decide)

private lemma hasTD5_nine : HasTD5 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using hasTD5_prime_pow 3 2 (by omega) (by decide)

private lemma hasTD5_sixteen : HasTD5 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using hasTD5_prime_pow 2 4 (by omega) (by decide)

private lemma hasTD5_twenty : HasTD5 20 := by
  have h5 : HasTD5 5 := hasTD5_of_coprime_six (by omega) (by decide)
  simpa using hasTD5_four.mul h5

private lemma hasTD5_twentyEight : HasTD5 28 := by
  have h7 : HasTD5 7 := hasTD5_of_coprime_six (by omega) (by decide)
  simpa using hasTD5_four.mul h7

private lemma hasTD5_thirtyTwo : HasTD5 32 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using hasTD5_prime_pow 2 5 (by omega) (by decide)

private lemma coprime_six_of_mod_six {m : ℕ} (h : m % 6 = 1 ∨ m % 6 = 5) :
    Nat.Coprime m 6 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h1 | h5
  · rw [h1]; decide
  · rw [h5]; decide

private lemma exists_td5_decomp_ge_218 {k : ℕ} (hk : 218 ≤ k) :
    ∃ m s : ℕ, HasTD5 m ∧ 4 ≤ m ∧ s ≤ m ∧ 4 * m + s = k ∧
      IsValidHRTSParam m ∧ IsValidHRTSParam s := by
  let q : ℕ := (k - 30) / 4
  let m : ℕ := match q % 6 with
    | 0 => q - 1
    | 1 => q
    | 2 => q - 1
    | 3 => q - 2
    | 4 => q - 3
    | _ => q
  have hq_ge : 47 ≤ q := by omega
  have hm_mod : m % 6 = 1 ∨ m % 6 = 5 := by
    have hmod : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨ q % 6 = 4 ∨ q % 6 = 5 := by
      omega
    rcases hmod with h | h | h | h | h | h
    · right; simp only [m, h]; omega
    · left; simp only [m, h]
    · left; simp only [m, h]; omega
    · left; simp only [m, h]; omega
    · left; simp only [m, h]; omega
    · right; simp only [m, h]
  have hm_ge : 44 ≤ m := by
    have hmod : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨ q % 6 = 4 ∨ q % 6 = 5 := by
      omega
    rcases hmod with h | h | h | h | h | h <;> simp only [m, h] <;> omega
  have hm_le : m ≤ q := by
    have hmod : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨ q % 6 = 4 ∨ q % 6 = 5 := by
      omega
    rcases hmod with h | h | h | h | h | h <;> simp only [m, h] <;> omega
  have hm_q3 : q ≤ m + 3 := by
    have hmod : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨ q % 6 = 4 ∨ q % 6 = 5 := by
      omega
    rcases hmod with h | h | h | h | h | h <;> simp only [m, h] <;> omega
  refine ⟨m, k - 4 * m, hasTD5_of_coprime_six (by omega) (coprime_six_of_mod_six hm_mod),
    by omega, by omega, by omega, ?_, ?_⟩
  · right; omega
  · right; omega

private lemma exists_td5_decomp_small {k : ℕ} (hk : 16 ≤ k) (hk217 : k ≤ 217)
    (hvalid : IsValidHRTSParam k) :
    ∃ m s : ℕ, HasTD5 m ∧ 4 ≤ m ∧ s ≤ m ∧ 4 * m + s = k ∧
      IsValidHRTSParam m ∧ IsValidHRTSParam s := by
  have hstep : ∀ m : ℕ, HasTD5 m → 4 ≤ m → 4 * m ≤ k → k ≤ 5 * m →
      IsValidHRTSParam m → IsValidHRTSParam (k - 4 * m) →
      ∃ m' s : ℕ, HasTD5 m' ∧ 4 ≤ m' ∧ s ≤ m' ∧ 4 * m' + s = k ∧
        IsValidHRTSParam m' ∧ IsValidHRTSParam s :=
    fun m hTD hm4 hlo hhi hvm hvs ↦ ⟨m, k - 4 * m, hTD, hm4, by omega, by omega, hvm, hvs⟩
  have hbad : k ≠ 17 ∧ k ≠ 21 ∧ k ≠ 26 ∧ k ≠ 27 ∧ k ≠ 29 := by
    rcases hvalid with rfl | h
    · omega
    · exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  by_cases h1 : k ≤ 20
  · exact hstep 4 hasTD5_four (by omega) (by omega) (by omega) (Or.inr (by omega))
      (if h0 : k = 16 then Or.inl (by omega) else Or.inr (by omega))
  by_cases h2 : k ≤ 25
  · exact hstep 5 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h3 : k ≤ 35
  · exact hstep 7 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (if h0 : k = 28 then Or.inl (by omega) else Or.inr (by omega))
  by_cases h4 : k ≤ 40
  · exact hstep 8 hasTD5_eight (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega))
  by_cases h5 : k ≤ 45
  · exact hstep 9 hasTD5_nine (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega))
  by_cases h6 : k ≤ 55
  · exact hstep 11 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h7 : k ≤ 65
  · exact hstep 13 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h8 : k ≤ 77
  · exact hstep 16 hasTD5_sixteen (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega))
  by_cases h9 : k ≤ 89
  · exact hstep 19 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h10 : k ≤ 93
  · exact hstep 20 hasTD5_twenty (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega))
  by_cases h11 : k ≤ 105
  · exact hstep 23 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h12 : k ≤ 113
  · exact hstep 25 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h13 : k ≤ 125
  · exact hstep 28 hasTD5_twentyEight (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega))
  by_cases h14 : k ≤ 137
  · exact hstep 31 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h15 : k ≤ 141
  · exact hstep 32 hasTD5_thirtyTwo (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega))
  by_cases h16 : k ≤ 153
  · exact hstep 35 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h17 : k ≤ 161
  · exact hstep 37 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h18 : k ≤ 165
  · exact hstep 35 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h19 : k ≤ 177
  · exact hstep 41 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h20 : k ≤ 185
  · exact hstep 37 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h21 : k ≤ 189
  · exact hstep 41 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h22 : k ≤ 201
  · exact hstep 47 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h23 : k ≤ 215
  · exact hstep 43 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  · exact hstep 53 (hasTD5_of_coprime_six (by omega) (by decide)) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))

private lemma exists_td5_decomp {k : ℕ} (hk : 16 ≤ k) (hvalid : IsValidHRTSParam k) :
    ∃ m s : ℕ, HasTD5 m ∧ 4 ≤ m ∧ s ≤ m ∧ 4 * m + s = k ∧
      IsValidHRTSParam m ∧ IsValidHRTSParam s := by
  by_cases hle : k ≤ 217
  · exact exists_td5_decomp_small hk hle hvalid
  · exact exists_td5_decomp_ge_218 (by omega)

end TD5Decomposition

/-! ### Section 3: Strong Induction for `HRTS(3k; 3)` and `RTS(3n, 2)` -/

section MainSpectrum

private lemma existsHRTS3_of_isValidHRTSParam :
    ∀ k : ℕ, IsValidHRTSParam k → ExistsHRTS3 (3 * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hvalid
    by_cases hk16 : 16 ≤ k
    · obtain ⟨m, s, hTD, hm4, hs, hsum, hvm, hvs⟩ := exists_td5_decomp hk16 hvalid
      rw [← hsum]
      exact existsHRTS3_three_mul_four_mul_add hTD hs (ih m (by omega) hvm) (ih s (by omega) hvs)
    · have hsmall : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by
        rcases hvalid with rfl | h
        · exact Or.inl rfl
        · omega
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
      · exact existsHRTS3_zero
      · exact existsHRTS3_six
      · exact existsHRTS3_nine
      · exact existsHRTS3_twelve
      · exact existsHRTS3_fifteen
      · exact existsHRTS3_eighteen
      · exact existsHRTS3_twentyOne
      · exact existsHRTS3_twentyFour
      · exact existsHRTS3_twentySeven
      · exact existsHRTS3_thirty
      · exact existsHRTS3_thirtyThree
      · exact existsHRTS3_thirtySix
      · exact existsHRTS3_thirtyNine

/-- Existence of a simple resolvable twofold triple system $\mathrm{RTS}(3n, 2)$ for every
$n \notin \{1, 2\}$. -/
theorem existsRTS2_three_mul : ∀ n : ℕ, n ≠ 1 → n ≠ 2 → ExistsRTS2 (3 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hne1 hne2
    by_cases hn17 : 17 ≤ n
    · by_cases h18 : n = 18
      · subst h18; exact existsRTS2_fiftyFour
      by_cases h22 : n = 22
      · subst h22; exact existsRTS2_sixtySix
      by_cases h27 : n = 27
      · subst h27; exact existsRTS2_eightyOne
      by_cases h28 : n = 28
      · subst h28; exact existsRTS2_eightyFour
      by_cases h30 : n = 30
      · subst h30; exact existsRTS2_ninety
      have hvk : IsValidHRTSParam (n - 1) := Or.inr (by omega)
      obtain ⟨m, s, hTD, hm4, hs, hsum, hvm, hvs⟩ := exists_td5_decomp (by omega) hvk
      have hn_eq : 4 * m + s + 1 = n := by omega
      rw [← hn_eq]
      exact existsRTS2_three_mul_four_mul_add_succ hTD hs
        (ih (m + 1) (by omega) (by omega) (by omega))
        (existsHRTS3_of_isValidHRTSParam m hvm)
        (existsHRTS3_of_isValidHRTSParam s hvs)
    · have hsmall : n = 0 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
          n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (existsRTS2_iff 0).mpr
          (_root_.BlockDesign.exists_isTripleSystem_zero_two (Fintype.card_fin 0))
      · exact (existsRTS2_iff 9).mpr
          (_root_.BlockDesign.exists_isTripleSystem_nine_two (Fintype.card_fin 9))
      · exact existsRTS2_twelve
      · exact existsRTS2_fifteen
      · exact existsRTS2_eighteen
      · exact existsRTS2_twentyOne
      · exact existsRTS2_twentyFour
      · exact existsRTS2_twentySeven
      · exact existsRTS2_thirty
      · exact existsRTS2_thirtyThree
      · exact existsRTS2_thirtySix
      · exact existsRTS2_thirtyNine
      · exact existsRTS2_fortyTwo
      · exact existsRTS2_fortyFive
      · exact existsRTS2_fortyEight

/-- **Existence of Simple Resolvable Twofold Triple Systems**: on any finite type `X` of
cardinality `v` satisfying `3 ∣ v`, `v ≠ 3`, and `v ≠ 6`, there exists a simple resolvable
twofold triple system $\mathrm{TS}(v, 2)$ without repeated blocks.

**References**: H. Shen, "Resolvable twofold triple systems without repeated blocks,"
*Kexue Tongbao* **32** (1987), 1441--1442; C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford
Mathematical Monographs, Oxford University Press, Oxford, 1999,
DOI: `10.1093/oso/9780198535768.001.0001`; R. J. R. Abel, G. Ge, and J. Yin, "Resolvable and
Near-Resolvable Designs," in *Handbook of Combinatorial Designs*, 2nd ed., C. J. Colbourn and
J. H. Dinitz (eds.), Chapman & Hall/CRC, Boca Raton, FL, 2007, pp. 124--132,
DOI: `10.1201/9781420010541`. -/
theorem exists_isTripleSystem_two_isResolvable_of_three_dvd
    {X : Type*} [Fintype X] {v : ℕ} (hcard : Fintype.card X = v) (h3 : 3 ∣ v) (hne3 : v ≠ 3)
    (hne6 : v ≠ 6) :
    ∃ blocks : Finset (Finset X),
      _root_.BlockDesign.IsTripleSystem v 2 blocks ∧ _root_.BlockDesign.IsResolvable blocks := by
  rcases h3 with ⟨n, rfl⟩
  exact (exists_rts2_of_card_eq_iff hcard).mpr (existsRTS2_three_mul n (by omega) (by omega))

end MainSpectrum

end PaperLib.BlockDesign
