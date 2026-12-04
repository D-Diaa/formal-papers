module

public import PaperLib.Combinatorics.CentralSet.SumProduct
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.BoundedPrimeGaps.ConsecutivePrimes

import PaperLib.NumberTheory.BoundedPrimeGaps.Polymath8b
import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters

/-!
# Consecutive Prime Clusters (Banks–Freiberg–Turnage-Butterbaugh) and Huang–Wu 721 Theorem

This module proves the Banks–Freiberg–Turnage-Butterbaugh consecutive primes in tuples theorem
under standard Lean axioms (from unconditional Maynard–Tao prime clusters in arithmetic
progressions and CRT composite-sieving progressions), derives its de Polignac difference
corollaries, proves the explicit Huang–Wu `r = 721` Kronecker theorem as a
`@[megatheorem_corollary]` of the Polymath8b `k = 50` pillar, and records unconditional base-case
and sharpness theorems under standard Lean axioms:

1. **Banks–Freiberg–Turnage-Butterbaugh Consecutive Primes in Tuples
   (`Nat.banks_freiberg_turnage_butterbaugh_consecutive_primes`, proved under standard Lean
   axioms)**: for every `m : ℕ`, there exists `k ≥ m` such that every prime-admissible finite set
   `H ⊆ ℕ` with `k ≤ H.card` contains an `m`-element subset `H' ⊆ H` whose translates `n + H'`
   consist of `m` consecutive primes for arbitrarily large `n : ℕ` (Banks, Freiberg, &
   Turnage-Butterbaugh 2015, Theorem 1).
2. **de Polignac difference corollaries (`Nat.exists_dePolignac_mem_of_isPrimeAdmissible`,
   `Nat.dePolignacSet_nonempty`, proved under standard Lean axioms)**: specializing `m = 2`
   extracts a de Polignac difference `b - a ∈ Nat.dePolignacSet` from any sufficiently large
   prime-admissible finite set `H`, and establishes `Nat.dePolignacSet.Nonempty`.
3. **Huang–Wu Explicit `r = 721` Kronecker Theorem (`Nat.huang_wu_kronecker_isDeltaStar`,
   `@[megatheorem_corollary]`)**: proved from `Nat.polymath8b_prime_clusters_fifty` via greedy
   residue-class elimination modulo all primes `p ≤ 47`, together with `IsDeltaStar r`,
   `IsIPrStar r`, `IsIPStar`, and `Set.IsAddSyndeticSet` corollaries for `r ≥ 721`.
4. **Unconditional base cases and sharpness witnesses**:
   `Nat.consecutive_prime_clusters_zero`, `Nat.consecutive_prime_clusters_one`,
   `Nat.not_consecutive_prime_clusters_zero_one`, and `Nat.not_kroneckerSet_isDeltaStar_two`, all
   proved under standard Lean axioms.

## Main declarations

- `Nat.banks_freiberg_turnage_butterbaugh_consecutive_primes`: BFTB consecutive-primes theorem
  (proved under standard Lean axioms).
- `Nat.exists_dePolignac_mem_of_isPrimeAdmissible`, `Nat.dePolignacSet_nonempty`: extraction of
  de Polignac differences from large prime-admissible sets.
- `Nat.huang_wu_kronecker_isDeltaStar`: Huang–Wu `721` `Δ_721*` theorem for `Nat.kroneckerSet`
  (`@[megatheorem_corollary]` of `Nat.polymath8b_prime_clusters_fifty`).
- `Nat.kroneckerSet_isDeltaStar_of_le`, `Nat.kroneckerSet_isIPrStar_of_le`,
  `Nat.kroneckerSet_isIPStar`, `Nat.kroneckerSet_isAddSyndeticSet`.
- `Nat.consecutive_prime_clusters_zero`, `Nat.consecutive_prime_clusters_one`,
  `Nat.not_consecutive_prime_clusters_zero_one`, `Nat.not_kroneckerSet_isDeltaStar_two`.
-/

public section

namespace Nat

/-! ### 1. Banks–Freiberg–Turnage-Butterbaugh Consecutive Primes in Tuples -/

private lemma exists_subset_consecutivePrimes_of_bftb {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k)
    (hMT : ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
      ∀ {W₀ b₀ : ℕ}, 1 ≤ W₀ → (∀ h ∈ H, (b₀ + h).Coprime W₀) →
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ b₀ [MOD W₀] ∧
          m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card)
    {H : Finset ℕ} (hcard : k ≤ H.card) (hadm : H.IsPrimeAdmissible) :
    ∃ H' ⊆ H, H'.card = m ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (H'.image (n + ·)).IsConsecutivePrimes := by
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  let h₀ : ℕ := H.min' hHne
  have hh₀H : h₀ ∈ H := Finset.min'_mem H hHne
  have hle_H : ∀ h ∈ H, h₀ ≤ h := fun h hh ↦ Finset.min'_le H h hh
  let H_shift : Finset ℕ := H.image (· - h₀)
  have hinj_sub : Set.InjOn (· - h₀) (H : Set ℕ) := fun a ha b hb hab ↦ by
    have := hle_H a ha
    have := hle_H b hb
    dsimp only at hab
    omega
  have hshift_card : H_shift.card = H.card := Finset.card_image_of_injOn hinj_sub
  have hH_eq : H_shift.image (· + h₀) = H := by
    ext x
    simp only [H_shift, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hyH, rfl⟩, rfl⟩
      have hle := hle_H y hyH
      rwa [Nat.sub_add_cancel hle]
    · intro hxH
      exact ⟨x - h₀, ⟨x, hxH, rfl⟩, Nat.sub_add_cancel (hle_H x hxH)⟩
  have hshift_adm : H_shift.IsPrimeAdmissible :=
    (Finset.isPrimeAdmissible_image_add_right H_shift h₀).mp (hH_eq ▸ hadm)
  have h0_mem : 0 ∈ H_shift := Finset.mem_image.mpr ⟨h₀, hh₀H, Nat.sub_self h₀⟩
  obtain ⟨W₀, b₀, P_max, hW₀, _, _, hcopW₀, hsieve⟩ :=
    exists_bftb_composite_sieve_modulus (q := 1) (a := 0) le_rfl (Nat.coprime_one_right 0) h0_mem
      (by omega : 2 ≤ H_shift.card) (fun _ _ ↦ one_dvd _)
  have hex_N : ∀ N : ℕ, ∃ H' ∈ H.powersetCard m,
      ∃ n : ℕ, N ≤ n ∧ (H'.image (n + ·)).IsConsecutivePrimes := by
    intro N
    obtain ⟨x, hx_ge, hx_mod, hx_card⟩ :=
      hMT H_shift (by omega : k ≤ H_shift.card) hshift_adm hW₀ hcopW₀ (max (N + h₀) P_max)
    have hx_Nh₀ : N + h₀ ≤ x := (le_max_left _ _).trans hx_ge
    have hx_P : P_max ≤ x := (le_max_right _ _).trans hx_ge
    let Q : Finset ℕ := (H_shift.filter (fun h ↦ Nat.Prime (x + h))).image (x + ·)
    have hm_Q : m ≤ Q.card := by
      rw [Finset.card_image_of_injective _ (add_right_injective x)]
      exact hx_card
    let emb : Fin Q.card ↪o ℕ := Q.orderEmbOfFin rfl
    let P_sub : Finset ℕ :=
      (Finset.univ : Finset (Fin m)).image fun i : Fin m ↦
        emb ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_Q⟩
    have hP_card : P_sub.card = m := by
      rw [Finset.card_image_of_injective, Finset.card_fin]
      intro i₁ i₂ hij
      have hfin := emb.injective hij
      exact Fin.ext (Fin.mk.inj hfin)
    have hP_sub_Q : P_sub ⊆ Q := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.orderEmbOfFin_mem Q rfl _
    have hP_cons : P_sub.IsConsecutivePrimes := by
      rw [Finset.isConsecutivePrimes_iff]
      refine ⟨fun p hp ↦ ?_, fun p hp q hq r hpr hrq hr ↦ ?_⟩
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp (hP_sub_Q hp)
        exact (Finset.mem_filter.mp hh).2
      · obtain ⟨a, ha_filt, hp_pr⟩ := Finset.mem_image.mp (hP_sub_Q hp)
        obtain ⟨b, hb_filt, hq_pr⟩ := Finset.mem_image.mp (hP_sub_Q hq)
        have hpx : x ≤ p := by rw [← hp_pr]; exact Nat.le_add_right x _
        have hne_shift : H_shift.Nonempty := ⟨0, h0_mem⟩
        have hq_le : q ≤ x + H_shift.max' hne_shift := by
          rw [← hq_pr]
          exact Nat.add_le_add_left (H_shift.le_max' b (Finset.mem_filter.mp hb_filt).1) x
        have hr_shift : r - x ∈ H_shift :=
          hsieve hx_P hx_mod (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hr
        have hr_Q : r ∈ Q :=
          Finset.mem_image.mpr ⟨r - x, Finset.mem_filter.mpr ⟨hr_shift, by
            have hrx : x + (r - x) = r := by omega
            rwa [hrx]⟩, by omega⟩
        have hr_rng : r ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact hr_Q
        obtain ⟨j, rfl⟩ := hr_rng
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hq
        have hj_lt : j < ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 hm_Q⟩ := by
          rw [← hi₂] at hrq
          exact emb.strictMono.lt_iff_lt.mp hrq
        have hj_m : j.1 < m := lt_trans hj_lt i₂.2
        exact Finset.mem_image.mpr ⟨⟨j.1, hj_m⟩, Finset.mem_univ _, rfl⟩
    let H' : Finset ℕ := (P_sub.image (· - x)).image (· + h₀)
    have hH'_sub : H' ⊆ H := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨h, hh, hy_eq⟩ := Finset.mem_image.mp (hP_sub_Q hyP)
      have hh_shift : h ∈ H_shift := (Finset.mem_filter.mp hh).1
      have hy_sub : y - x = h := by omega
      rw [hy_sub, ← hH_eq]
      exact Finset.mem_image_of_mem _ hh_shift
    have hH'_card : H'.card = m := by
      have hinj1 : Set.InjOn (· - x) (P_sub : Set ℕ) := fun a ha b hb hab ↦ by
        obtain ⟨ha', _, rfl⟩ := Finset.mem_image.mp (hP_sub_Q ha)
        obtain ⟨hb', _, rfl⟩ := Finset.mem_image.mp (hP_sub_Q hb)
        dsimp only at hab
        omega
      rw [Finset.card_image_of_injective _ (add_left_injective h₀),
        Finset.card_image_of_injOn hinj1, hP_card]
    have hH'_img : H'.image (x - h₀ + ·) = P_sub := by
      ext y
      simp only [H', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨z, hzP, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨h, _, hz_eq⟩ := Finset.mem_image.mp (hP_sub_Q hzP)
        have hx_le_z : x ≤ z := by omega
        have heq : x - h₀ + (z - x + h₀) = z := by omega
        rwa [heq]
      · intro hyP
        obtain ⟨h, _, hy_eq⟩ := Finset.mem_image.mp (hP_sub_Q hyP)
        refine ⟨y - x + h₀, ⟨y - x, ⟨y, hyP, rfl⟩, rfl⟩, ?_⟩
        omega
    exact ⟨H', Finset.mem_powersetCard.mpr ⟨hH'_sub, hH'_card⟩, x - h₀, by omega,
      hH'_img ▸ hP_cons⟩
  by_contra hnone
  push Not at hnone
  let bad : Finset ℕ → ℕ := fun H' ↦
    if h : H' ∈ H.powersetCard m then
      Classical.choose
        (hnone H' (Finset.mem_powersetCard.mp h).1 (Finset.mem_powersetCard.mp h).2)
    else 0
  let N₀ : ℕ := (H.powersetCard m).sup bad
  obtain ⟨H', hH'_mem, n, hn_ge, hn_cons⟩ := hex_N N₀
  have hle : bad H' ≤ N₀ := Finset.le_sup hH'_mem
  have hbad_eq : bad H' =
      Classical.choose (hnone H' (Finset.mem_powersetCard.mp hH'_mem).1
        (Finset.mem_powersetCard.mp hH'_mem).2) :=
    dite_eq_left_of_eq_true (eq_true hH'_mem)
  have hspec := Classical.choose_spec
    (hnone H' (Finset.mem_powersetCard.mp hH'_mem).1 (Finset.mem_powersetCard.mp hH'_mem).2)
  exact hspec n (by omega) hn_cons

/-- **Banks–Freiberg–Turnage-Butterbaugh Consecutive Primes in Tuples** (Banks, Freiberg, &
Turnage-Butterbaugh 2015, *Consecutive primes in tuples*, Acta Arith. 167, no. 3, 261--266):
for every `m : ℕ`, there exists a tuple size `k ≥ m` such that every prime-admissible finite set
`H ⊆ ℕ` with `k ≤ H.card` contains an `m`-element subset `H' ⊆ H` whose translates `n + H'`
consist of `m` consecutive primes for arbitrarily large `n : ℕ`. -/
theorem banks_freiberg_turnage_butterbaugh_consecutive_primes (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
      ∃ H' ⊆ H, H'.card = m ∧
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (H'.image (n + ·)).IsConsecutivePrimes := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, le_rfl, fun H _ _ ↦ ⟨∅, Finset.empty_subset H, Finset.card_empty, fun N ↦ ⟨N, le_rfl,
      by simp⟩⟩⟩
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨1, le_rfl, fun H hcard _ ↦ ?_⟩
    obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp hcard
    refine ⟨{h₀}, Finset.singleton_subset_iff.mpr hh₀, Finset.card_singleton h₀, fun N ↦ ?_⟩
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + h₀)
    refine ⟨p - h₀, by omega, ?_⟩
    rw [Finset.image_singleton, Finset.isConsecutivePrimes_singleton]
    have heq : p - h₀ + h₀ = p := by omega
    rwa [heq]
  have hm2 : 2 ≤ m := by omega
  obtain ⟨k, hmk, hMT⟩ := maynard_tao_admissible_prime_clusters_modEq_ge m
  exact ⟨k, hmk, fun H hcard hadm ↦ exists_subset_consecutivePrimes_of_bftb hm2 hmk hMT hcard hadm⟩

/-- There exists `k ≥ 2` such that every prime-admissible finite set `H : Finset ℕ` with
`k ≤ H.card` contains two elements `a < b` whose difference `b - a` belongs to
`Nat.dePolignacSet`. -/
theorem exists_dePolignac_mem_of_isPrimeAdmissible :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
      ∃ d : ℕ+, d ∈ dePolignacSet ∧ ∃ a b : ℕ, a ∈ H ∧ b ∈ H ∧ a < b ∧ b - a = (d : ℕ) := by
  obtain ⟨k, hk2, hk⟩ := banks_freiberg_turnage_butterbaugh_consecutive_primes 2
  refine ⟨k, hk2, fun H hcard hadm ↦ ?_⟩
  obtain ⟨H', hH'sub, hH'card, hinf⟩ := hk H hcard hadm
  obtain ⟨d, hd, a, b, ha, hb, hab, hsub⟩ :=
    mem_dePolignacSet_of_consecutivePrimes_image hH'card hinf
  exact ⟨d, hd, a, b, hH'sub ha, hH'sub hb, hab, hsub⟩

/-- The set `Nat.dePolignacSet` of de Polignac numbers is nonempty. -/
theorem dePolignacSet_nonempty : dePolignacSet.Nonempty := by
  obtain ⟨k, _, hk⟩ := exists_dePolignac_mem_of_isPrimeAdmissible
  obtain ⟨H, hcard, hadm⟩ := exists_isPrimeAdmissible_card_eq k
  obtain ⟨d, hd, -⟩ := hk H hcard.ge hadm
  exact ⟨d, hd⟩

/-! ### 2. Huang–Wu Explicit `r = 721` Kronecker Theorem -/

private def primesLe47 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma sub_div_mono {a b p : ℕ} (hp : 0 < p) (hab : a ≤ b) : a - a / p ≤ b - b / p := by
  suffices h : ∀ k : ℕ, a - a / p ≤ (a + k) - (a + k) / p by
    have := h (b - a)
    rwa [Nat.add_sub_of_le hab] at this
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : a + k - (a + k) / p ≤ a + k + 1 - (a + k + 1) / p := by
      have hdiv : (a + k + 1) / p ≤ (a + k) / p + 1 := by
        calc (a + k + 1) / p ≤ (a + k + p) / p := Nat.div_le_div_right (by omega)
          _ = (a + k) / p + 1 := Nat.add_div_right (a + k) hp
      omega
    exact ih.trans hstep

private lemma foldl_sub_div_mono (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) {a b : ℕ} (hab : a ≤ b) :
    L.foldl (fun n p ↦ n - n / p) a ≤ L.foldl (fun n p ↦ n - n / p) b := by
  induction L generalizing a b with
  | nil => exact hab
  | cons p ps ih =>
    exact ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
      (sub_div_mono (hL p List.mem_cons_self) hab)

private lemma exists_subset_avoid_mod_prime (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∃ r < p, S.card - S.card / p ≤ (S.filter (fun x ↦ x % p ≠ r)).card := by
  have hex : ∃ r ∈ Finset.range p, (S.filter (fun x ↦ x % p = r)).card ≤ S.card / p := by
    by_contra hno
    push Not at hno
    have hsum_gt : p * (S.card / p) + p ≤
        ∑ r ∈ Finset.range p, (S.filter (fun x ↦ x % p = r)).card := by
      calc p * (S.card / p) + p = ∑ _r ∈ Finset.range p, (S.card / p + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        _ ≤ ∑ r ∈ Finset.range p, (S.filter (fun x ↦ x % p = r)).card :=
            Finset.sum_le_sum fun r hr ↦ hno r hr
    have hfib : ∑ r ∈ Finset.range p, (S.filter (fun x ↦ x % p = r)).card = S.card :=
      (Finset.card_eq_sum_card_fiberwise (f := (· % p)) (s := S) (t := Finset.range p)
        fun x _ ↦ Finset.mem_range.mpr (Nat.mod_lt x hp)).symm
    have hdiv := Nat.div_add_mod S.card p
    have hmod := Nat.mod_lt S.card hp
    omega
  obtain ⟨r, hr, hr_le⟩ := hex
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  have hadd := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ x % p = r)
  change S.card - S.card / p ≤ (S.filter (fun x ↦ ¬ x % p = r)).card
  omega

private lemma exists_subset_avoid_primes (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (S : Finset ℕ) :
    ∃ T ⊆ S, L.foldl (fun n p ↦ n - n / p) S.card ≤ T.card ∧
      ∀ p ∈ L, ∃ r < p, ∀ x ∈ T, x % p ≠ r := by
  induction L generalizing S with
  | nil => exact ⟨S, Finset.Subset.rfl, le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons p ps ih =>
    have hp : 0 < p := hL p List.mem_cons_self
    have hps : ∀ q ∈ ps, 0 < q := fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    obtain ⟨r, hr_lt, hcard_sub⟩ := exists_subset_avoid_mod_prime S hp
    let S₁ : Finset ℕ := S.filter (fun x ↦ x % p ≠ r)
    obtain ⟨T, hTS₁, hTcard, hTavoid⟩ := ih hps S₁
    refine ⟨T, hTS₁.trans (Finset.filter_subset _ S),
      (foldl_sub_div_mono ps hps hcard_sub).trans hTcard, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact ⟨r, hr_lt, fun x hxT ↦ (Finset.mem_filter.mp (hTS₁ hxT)).2⟩
    · exact hTavoid q hqps

private lemma primesLe47_fold_eq :
    primesLe47.foldl (fun n p ↦ n - n / p) 721 = 105 := by
  decide

private lemma prime_mem_primesLe47 {p : ℕ} (hp_Icc : p ∈ Finset.Icc 2 50) (hp : p.Prime) :
    p ∈ primesLe47 := by
  have hmem : ∀ q ∈ Finset.Icc 2 50, q.Prime → q ∈ primesLe47 := by decide
  exact hmem p hp_Icc hp

/-- **Huang–Wu Explicit `Δ_721*` Theorem** (Huang & Wu 2017, *On the set of the difference of
primes*, Proc. Amer. Math. Soc. 145, no. 9, 3787--3793): the set `Nat.kroneckerSet` of positive
integers occurring infinitely often as the difference of two primes is a `Δ_721*`-set in `ℕ+`,
proved from `Nat.polymath8b_prime_clusters_fifty` via greedy residue-class elimination modulo
primes `p ≤ 47`. -/
@[megatheorem_corollary]
theorem huang_wu_kronecker_isDeltaStar : kroneckerSet.IsDeltaStar 721 := by
  rw [Set.isDeltaStar_iff_forall_finset_nat]
  intro S hS
  have hpos : ∀ p ∈ primesLe47, 0 < p := by decide
  obtain ⟨T, hTS, hTcard, hTavoid⟩ := exists_subset_avoid_primes primesLe47 hpos S
  rw [hS, primesLe47_fold_eq] at hTcard
  obtain ⟨H, hHT, hHcard⟩ := Finset.exists_subset_card_eq (by omega : 50 ≤ T.card)
  have hHadm : H.IsPrimeAdmissible := by
    rw [Finset.isPrimeAdmissible_iff_le_card, hHcard]
    intro p hp_Icc hp
    obtain ⟨r, hr_lt, hr_avoid⟩ := hTavoid p (prime_mem_primesLe47 hp_Icc hp)
    have hsub : H.image (· % p) ⊆ (Finset.range p).erase r := by
      intro y hy
      obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hr_avoid x (hHT hxH), Finset.mem_range.mpr (Nat.mod_lt x hp.pos)⟩
    calc (H.image (· % p)).card ≤ ((Finset.range p).erase r).card := Finset.card_le_card hsub
      _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hr_lt), Finset.card_range]
      _ < p := Nat.sub_lt hp.pos zero_lt_one
  let P : Finset (ℕ × ℕ) := (H ×ˢ H).filter (fun xy ↦ xy.2 < xy.1)
  have hex_pair : ∀ N : ℕ, ∃ xy ∈ P, ∃ n : ℕ, N ≤ n ∧
      (n + xy.1).Prime ∧ (n + xy.2).Prime := by
    intro N
    obtain ⟨n, hnN, h2⟩ := polymath8b_prime_clusters_fifty H hHcard hHadm N
    let Q := H.filter (fun h ↦ (n + h).Prime)
    obtain ⟨a, haQ, b, hbQ, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) h2)
    obtain ⟨haH, hpa⟩ := Finset.mem_filter.mp haQ
    obtain ⟨hbH, hpb⟩ := Finset.mem_filter.mp hbQ
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbH, haH⟩, hlt⟩,
        n, hnN, hpb, hpa⟩
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haH, hbH⟩, hgt⟩,
        n, hnN, hpa, hpb⟩
  have hfreq : ∃ xy ∈ P, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (n + xy.1).Prime ∧ (n + xy.2).Prime := by
    by_contra hnone
    push Not at hnone
    let bad : ℕ × ℕ → ℕ := fun xy ↦
      if h : xy ∈ P then Classical.choose (hnone xy h) else 0
    let N₀ : ℕ := P.sup bad
    obtain ⟨xy, hxyP, n, hnN, hps, hpt⟩ := hex_pair N₀
    have hle : bad xy ≤ N₀ := Finset.le_sup hxyP
    have hspec := Classical.choose_spec (hnone xy hxyP)
    have hbad_eq : bad xy = Classical.choose (hnone xy hxyP) :=
      dite_eq_left_of_eq_true (eq_true hxyP)
    exact hspec n (by omega) hps hpt
  obtain ⟨⟨s, t⟩, hstP, hinf⟩ := hfreq
  obtain ⟨hst_prod, hts⟩ := Finset.mem_filter.mp hstP
  obtain ⟨hsH, htH⟩ := Finset.mem_product.mp hst_prod
  let d : ℕ+ := ⟨s - t, Nat.sub_pos_of_lt hts⟩
  have hdK : d ∈ kroneckerSet := by
    rw [mem_kroneckerSet_iff]
    intro N
    obtain ⟨n, hnN, hns, hnt⟩ := hinf N
    exact ⟨n + t, n + s, by omega, hnt, hns, by simp only [d, PNat.mk_coe]; omega⟩
  exact ⟨s, hTS (hHT hsH), t, hTS (hHT htH), hts, d, hdK, rfl⟩

/-- For every `r ≥ 721`, `Nat.kroneckerSet` is a `Δ_r*`-set in `ℕ+` (Huang & Wu 2017). -/
@[megatheorem_corollary]
theorem kroneckerSet_isDeltaStar_of_le {r : ℕ} (hr : 721 ≤ r) : kroneckerSet.IsDeltaStar r :=
  huang_wu_kronecker_isDeltaStar.mono_r hr

/-- For every `r ≥ 721`, `Nat.kroneckerSet` is an `IP_r*`-set in `ℕ+`. -/
@[megatheorem_corollary]
theorem kroneckerSet_isIPrStar_of_le {r : ℕ} (hr : 721 ≤ r) : kroneckerSet.IsIPrStar r :=
  (kroneckerSet_isDeltaStar_of_le hr).isIPrStar

/-- `Nat.kroneckerSet` is an additive `IP*`-set in `ℕ+`. -/
@[megatheorem_corollary]
theorem kroneckerSet_isIPStar : kroneckerSet.IsIPStar :=
  huang_wu_kronecker_isDeltaStar.isIPStar

/-- `Nat.kroneckerSet` is additively syndetic in `ℕ+`. -/
@[megatheorem_corollary]
theorem kroneckerSet_isAddSyndeticSet : Set.IsAddSyndeticSet kroneckerSet :=
  kroneckerSet_isIPStar.isAddSyndeticSet

/-! ### 3. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

/-- Unconditional `m = 0` base case for consecutive prime clusters (with `k = 0`). -/
theorem consecutive_prime_clusters_zero :
    ∃ k : ℕ, 0 ≤ k ∧ ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
      ∃ H' ⊆ H, H'.card = 0 ∧
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (H'.image (n + ·)).IsConsecutivePrimes :=
  ⟨0, le_rfl, fun H _ _ ↦ ⟨∅, Finset.empty_subset H, Finset.card_empty, fun N ↦ ⟨N, le_rfl,
    by simp⟩⟩⟩

/-- Unconditional `m = 1` base case for consecutive prime clusters (with `k = 1`, proved under
standard Lean axioms from Euclid's theorem on the infinitude of primes). -/
theorem consecutive_prime_clusters_one :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
      ∃ H' ⊆ H, H'.card = 1 ∧
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (H'.image (n + ·)).IsConsecutivePrimes := by
  refine ⟨1, le_rfl, fun H hcard _ ↦ ?_⟩
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp hcard
  refine ⟨{h₀}, Finset.singleton_subset_iff.mpr hh₀, Finset.card_singleton h₀, fun N ↦ ?_⟩
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + h₀)
  refine ⟨p - h₀, by omega, ?_⟩
  rw [Finset.image_singleton, Finset.isConsecutivePrimes_singleton]
  have heq : p - h₀ + h₀ = p := by omega
  rwa [heq]

/-- Sharpness of `Finset.IsPrimeAdmissible` for consecutive prime clusters: `H = {0, 1}` is not
prime-admissible, and `{n + 0, n + 1}` fails to be two consecutive primes for all `n ≥ 3`. -/
theorem not_consecutive_prime_clusters_zero_one :
    ¬ ({0, 1} : Finset ℕ).IsPrimeAdmissible ∧
      ∀ n : ℕ, 3 ≤ n → ¬ (({0, 1} : Finset ℕ).image (n + ·)).IsConsecutivePrimes := by
  refine ⟨Finset.not_isPrimeAdmissible_zero_one, fun n hn hcons ↦ ?_⟩
  have himg : ({0, 1} : Finset ℕ).image (n + ·) = {n + 0, n + 1} := by
    simp only [Finset.image_insert, Finset.image_singleton]
  rw [himg, Finset.isConsecutivePrimes_pair_iff (by omega)] at hcons
  have hsub1 : (n + 1) - (n + 0) = 1 := by omega
  obtain ⟨rfl, -⟩ := hcons.sub_eq_one_iff.mp hsub1
  omega

/-- Sharpness of the threshold `721` at `r = 2`: `Nat.kroneckerSet` is not a `Δ_2*`-set in `ℕ+`,
witnessed by the `2`-element set `{1, 8}` since `(7 : ℕ+) ∉ Nat.kroneckerSet`. -/
theorem not_kroneckerSet_isDeltaStar_two : ¬ kroneckerSet.IsDeltaStar 2 := by
  intro h
  obtain ⟨d, hdK, hdDiff⟩ := h {1, 8} (by decide)
  rw [Finset.mem_posDiffSet_iff_lt_sub] at hdDiff
  obtain ⟨s, hs, t, ht, hlt, hsub⟩ := hdDiff
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  have hd_eq : d = 7 := by
    apply PNat.coe_inj.mp
    change (d : ℕ) = 7
    have hs_val : (s : ℕ) = 1 ∨ (s : ℕ) = 8 := by
      rcases hs with rfl | rfl <;> [left; right] <;> rfl
    have ht_val : (t : ℕ) = 1 ∨ (t : ℕ) = 8 := by
      rcases ht with rfl | rfl <;> [left; right] <;> rfl
    have hst_val : (t : ℕ) < (s : ℕ) := hlt
    have hsub_val : (s : ℕ) - (t : ℕ) = (d : ℕ) := hsub
    omega
  subst hd_eq
  exact seven_notMem_mailletSet (kroneckerSet_subset_mailletSet hdK)

end Nat
