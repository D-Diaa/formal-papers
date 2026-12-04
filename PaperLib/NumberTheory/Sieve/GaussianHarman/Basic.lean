module

public import PaperLib.NumberTheory.Sieve.GaussianHarman.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Harman's Sieve for the Gaussian Integers $\mathbb{Z}[i]$

Building on `PaperLib.NumberTheory.Sieve.GaussianHarman.Defs`, this module establishes Harman's
sieve unconditionally under standard Lean axioms for the ring of Gaussian integers $\mathbb{Z}[i]$
(`GaussianInt`):

1. **Top-down Buchstab stopping-time identity**: decomposing
   $\mathbf{1}_{\forall j < r,\, q_j \nmid m}$ into Type I terms ($\mathcal{N}(d) \le X$) and
   Type II stopped terms ($X < \mathcal{N}(q_u d) \le X z$).
2. **Discrete Fourier step-separation**: detecting `u ≤ hitRank q r n` via a finite DFT on
   `Fin (2 * r + 2)` with Fourier weight $L^1$ bound `2 + Real.log (r + 1)`.
3. **Unconditional proof of Harman's sieve on $\mathbb{Z}[i]$**:
   `GaussianInt.norm_siftCountPrimes_sub_le_of_typeI_of_typeII_log` (valid for `1 ≤ x`),
   `GaussianInt.norm_siftCountPrimes_sub_le_of_typeI_of_typeII`,
   `GaussianInt.abs_siftCountPrimes_sub_le_of_typeI_of_typeII`,
   `GaussianInt.abs_siftCountPrimes_sub_le_of_typeI_of_typeII_uniform` (for `2 ≤ x`), plus
   `GaussianInt.siftCountPrimes_pair_witness` and
   `GaussianInt.not_abs_siftCountPrimes_sub_le_at_one`.

## Main declarations

- `GaussianInt.norm_siftCountPrimes_sub_le_of_typeI_of_typeII_log`,
  `GaussianInt.norm_siftCountPrimes_sub_le_of_typeI_of_typeII`,
  `GaussianInt.abs_siftCountPrimes_sub_le_of_typeI_of_typeII`,
  `GaussianInt.abs_siftCountPrimes_sub_le_of_typeI_of_typeII_uniform`
- `GaussianInt.siftCountPrimes_pair_witness`, `GaussianInt.not_abs_siftCountPrimes_sub_le_at_one`
-/

@[expose] public section

namespace GaussianInt

open Complex Finset Zsqrtd

/-! ### Buchstab stopping-time identity and DFT step-separation -/

private noncomputable def bInd (P : Prop) : ℂ := by
  classical exact if P then 1 else 0

private lemma bInd_of_pos {P : Prop} (h : P) : bInd P = 1 := by
  classical simp only [bInd, h, ↓reduceIte]

private lemma bInd_of_neg {P : Prop} (h : ¬ P) : bInd P = 0 := by
  classical simp only [bInd, h, ↓reduceIte]

private lemma bInd_congr {P Q : Prop} (h : P ↔ Q) : bInd P = bInd Q := by
  classical simp [bInd, h]

private lemma bInd_and (P Q : Prop) : bInd (P ∧ Q) = bInd P * bInd Q := by
  classical by_cases hp : P <;> by_cases hq : Q <;> simp [bInd, hp, hq]

private lemma bInd_and_not (P Q : Prop) : bInd (P ∧ ¬ Q) = bInd P * (1 - bInd Q) := by
  classical by_cases hp : P <;> by_cases hq : Q <;> simp [bInd, hp, hq]

private noncomputable def prodSet (q : ℕ → GaussianInt) (T : Finset ℕ) : GaussianInt :=
  ∏ i ∈ T, q i

private lemma prodSet_ne_zero {q : ℕ → GaussianInt} {r : ℕ}
    (hq : ∀ i < r, IsFirstQuadPrime (q i)) {T : Finset ℕ} (hT : T ⊆ Finset.range r) :
    prodSet q T ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hq i (Finset.mem_range.mp (hT hi))).1.ne_zero

private lemma norm_prodSet_mono {q : ℕ → GaussianInt} {r : ℕ}
    (hq : ∀ i < r, IsFirstQuadPrime (q i)) {U T : Finset ℕ}
    (hUT : U ⊆ T) (hT : T ⊆ Finset.range r) : (prodSet q U).norm ≤ (prodSet q T).norm := by
  obtain ⟨n, hn⟩ := Finset.prod_dvd_prod_of_subset U T q hUT
  change prodSet q T = prodSet q U * n at hn
  have hn0 : n ≠ 0 := fun h0 ↦ prodSet_ne_zero hq hT (by rw [hn, h0, mul_zero])
  have hn1 : 1 ≤ n.norm := GaussianInt.norm_pos.mpr hn0
  have hU_nn : 0 ≤ (prodSet q U).norm := GaussianInt.norm_nonneg _
  rw [hn, Zsqrtd.norm_mul]; nlinarith

private lemma not_prime_dvd_prodSet {q : ℕ → GaussianInt} {r : ℕ}
    (hq : ∀ i < r, IsFirstQuadPrime (q i)) (hq_inj : Set.InjOn q (Finset.range r))
    {k : ℕ} (hk : k < r) {T : Finset ℕ} (hT : T ⊆ Finset.range r) (hkT : k ∉ T) :
    ¬ (q k ∣ prodSet q T) := by
  intro hdvd
  rw [prodSet, Prime.dvd_finsetProd_iff (hq k hk).1] at hdvd
  rcases hdvd with ⟨i, hiT, hki⟩
  have hki_eq := eq_of_isFirstQuadPrime_dvd (hq k hk) (hq i (Finset.mem_range.mp (hT hiT))) hki
  exact hkT ((hq_inj (Finset.mem_range.mpr hk) (hT hiT) hki_eq) ▸ hiT)

private lemma prodSet_insert_dvd_iff {q : ℕ → GaussianInt} {r : ℕ}
    (hq : ∀ i < r, IsFirstQuadPrime (q i)) (hq_inj : Set.InjOn q (Finset.range r))
    {k : ℕ} (hk : k < r) {T : Finset ℕ} (hT : T ⊆ Finset.range r) (hkT : k ∉ T)
    (m : GaussianInt) :
    prodSet q (insert k T) ∣ m ↔ prodSet q T ∣ m ∧ q k ∣ m := by
  rw [prodSet, Finset.prod_insert hkT]
  change q k * prodSet q T ∣ m ↔ prodSet q T ∣ m ∧ q k ∣ m
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨q k * c, by ring⟩, ⟨prodSet q T * c, by ring⟩⟩
  · rintro ⟨⟨c, rfl⟩, hd⟩
    rcases (hq k hk).1.dvd_mul.mp hd with hbad | ⟨d, hd_eq⟩
    · exact absurd hbad (not_prime_dvd_prodSet hq hq_inj hk hT hkT)
    · exact ⟨d, by rw [hd_eq]; ring⟩

private lemma prime_dvd_div_prodSet_iff {q : ℕ → GaussianInt} {r : ℕ}
    (hq : ∀ i < r, IsFirstQuadPrime (q i)) (hq_inj : Set.InjOn q (Finset.range r))
    {j : ℕ} (hj : j < r) {T : Finset ℕ} (hT : T ⊆ Finset.range r) (hjT : j ∉ T)
    {m : GaussianInt} (hdvd : prodSet q T ∣ m) :
    q j ∣ m / prodSet q T ↔ q j ∣ m := by
  have hmul : prodSet q T * (m / prodSet q T) = m :=
    EuclideanDomain.mul_div_cancel' (prodSet_ne_zero hq hT) hdvd
  refine ⟨fun h ↦ hmul ▸ dvd_mul_of_dvd_right h (prodSet q T), fun h ↦ ?_⟩
  rw [← hmul] at h
  exact ((hq j hj).1.dvd_mul.mp h).resolve_left (not_prime_dvd_prodSet hq hq_inj hj hT hjT)

private lemma prodSet_injOn {q : ℕ → GaussianInt} {r : ℕ}
    (hq : ∀ i < r, IsFirstQuadPrime (q i)) (hq_inj : Set.InjOn q (Finset.range r)) :
    Set.InjOn (prodSet q) ((Finset.range r).powerset : Set (Finset ℕ)) := by
  intro U hU T hT heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hU hT
  have hsub : ∀ {A B : Finset ℕ}, A ⊆ Finset.range r → B ⊆ Finset.range r →
      prodSet q A = prodSet q B → A ⊆ B := by
    intro A B hA hB hAB i hi
    have hd : q i ∣ prodSet q B := hAB ▸ Finset.dvd_prod_of_mem q hi
    rw [prodSet, Prime.dvd_finsetProd_iff (hq i (Finset.mem_range.mp (hA hi))).1] at hd
    rcases hd with ⟨j, hjB, hij⟩
    have hq_eq := eq_of_isFirstQuadPrime_dvd (hq i (Finset.mem_range.mp (hA hi)))
      (hq j (Finset.mem_range.mp (hB hjB))) hij
    rwa [hq_inj (hA hi) (hB hjB) hq_eq]
  exact Finset.Subset.antisymm (hsub hU hT heq) (hsub hT hU heq.symm)

private lemma ico_sub_range (a b : ℕ) : Finset.Ico a b ⊆ Finset.range b :=
  fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2

private lemma powerset_insert_sum (k : ℕ) (s : Finset ℕ) (hk : k ∉ s) (f : Finset ℕ → ℂ) :
    ∑ A ∈ (insert k s).powerset, f A =
      (∑ A ∈ s.powerset, f A) + ∑ A ∈ s.powerset, f (insert k A) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro A hA B hB hab
    have her := congrArg (Finset.erase · k) hab
    rwa [Finset.erase_insert (fun h ↦ hk (Finset.mem_powerset.mp hA h)),
      Finset.erase_insert (fun h ↦ hk (Finset.mem_powerset.mp hB h))] at her
  · rw [Finset.disjoint_left]
    intro A hA hAim; rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
    exact hk (Finset.mem_powerset.mp hA (Finset.mem_insert_self k B))

private lemma buchstab_rec {q : ℕ → GaussianInt} {r : ℕ}
    (hq : ∀ i < r, IsFirstQuadPrime (q i)) (hq_inj : Set.InjOn q (Finset.range r))
    {X : ℝ} (k : ℕ) (hk : k ≤ r) (T₀ : Finset ℕ) (hT₀_sub : T₀ ⊆ Finset.Ico k r)
    (hT₀_norm : ((prodSet q T₀).norm : ℝ) ≤ X) (m : GaussianInt) :
    (-1 : ℂ) ^ T₀.card * bInd (prodSet q T₀ ∣ m) * bInd (∀ j < k, ¬ q j ∣ m) =
      (∑ A ∈ (Finset.range k).powerset,
          bInd (((prodSet q (A ∪ T₀)).norm : ℝ) ≤ X) *
            ((-1 : ℂ) ^ (A ∪ T₀).card * bInd (prodSet q (A ∪ T₀) ∣ m))) +
        ∑ u ∈ Finset.range k, ∑ A ∈ (Finset.Ico (u + 1) k).powerset,
          bInd (((prodSet q (A ∪ T₀)).norm : ℝ) ≤ X ∧
              X < ((prodSet q (insert u (A ∪ T₀))).norm : ℝ)) *
            ((-1 : ℂ) ^ (insert u (A ∪ T₀)).card * bInd (prodSet q (insert u (A ∪ T₀)) ∣ m) *
              bInd (∀ j < u, ¬ q j ∣ (m / prodSet q (insert u (A ∪ T₀))))) := by
  induction k generalizing T₀ with
  | zero =>
    have h0 : bInd (∀ j < 0, ¬ q j ∣ m) = 1 :=
      bInd_of_pos (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
    have hX : bInd (((prodSet q T₀).norm : ℝ) ≤ X) = 1 := bInd_of_pos hT₀_norm
    simp only [Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton,
      Finset.empty_union, Finset.sum_empty, add_zero, h0, mul_one, hX, one_mul]
  | succ k ih =>
    have hk_lt : k < r := hk
    have hT₀_Ico : T₀ ⊆ Finset.Ico k r :=
      hT₀_sub.trans (Finset.Ico_subset_Ico_left (Nat.le_succ k))
    have hT₀_rng : T₀ ⊆ Finset.range r := hT₀_sub.trans (ico_sub_range _ _)
    have hk_not_T₀ : k ∉ T₀ := fun h ↦ by have := (Finset.mem_Ico.mp (hT₀_sub h)).1; omega
    have hstep :
        (-1 : ℂ) ^ T₀.card * bInd (prodSet q T₀ ∣ m) * bInd (∀ j < k + 1, ¬ q j ∣ m) =
          (-1 : ℂ) ^ T₀.card * bInd (prodSet q T₀ ∣ m) * bInd (∀ j < k, ¬ q j ∣ m) +
            (-1 : ℂ) ^ (insert k T₀).card * bInd (prodSet q (insert k T₀) ∣ m) *
              bInd (∀ j < k, ¬ q j ∣ m) := by
      have hiff : (∀ j < k + 1, ¬ q j ∣ m) ↔ (∀ j < k, ¬ q j ∣ m) ∧ ¬ q k ∣ m :=
        ⟨fun h ↦ ⟨fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k)), h k (Nat.lt_succ_self k)⟩,
          fun ⟨h1, h2⟩ j hj ↦ by rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> tauto⟩
      rw [bInd_congr hiff, bInd_and_not,
        bInd_congr (prodSet_insert_dvd_iff hq hq_inj hk_lt hT₀_rng hk_not_T₀ m),
        bInd_and, Finset.card_insert_of_notMem hk_not_T₀, pow_succ]
      ring
    have h_I :
        (∑ A ∈ (Finset.range (k + 1)).powerset,
            bInd (((prodSet q (A ∪ T₀)).norm : ℝ) ≤ X) *
              ((-1 : ℂ) ^ (A ∪ T₀).card * bInd (prodSet q (A ∪ T₀) ∣ m))) =
          (∑ A ∈ (Finset.range k).powerset,
            bInd (((prodSet q (A ∪ T₀)).norm : ℝ) ≤ X) *
              ((-1 : ℂ) ^ (A ∪ T₀).card * bInd (prodSet q (A ∪ T₀) ∣ m))) +
          ∑ A ∈ (Finset.range k).powerset,
            bInd (((prodSet q (A ∪ insert k T₀)).norm : ℝ) ≤ X) *
              ((-1 : ℂ) ^ (A ∪ insert k T₀).card * bInd (prodSet q (A ∪ insert k T₀) ∣ m)) := by
      rw [Finset.range_add_one, powerset_insert_sum k _ Finset.notMem_range_self]
      congr 1; refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.insert_union, Finset.union_insert]
    have h_II : ∀ u ∈ Finset.range k,
        (∑ A ∈ (Finset.Ico (u + 1) (k + 1)).powerset,
            bInd (((prodSet q (A ∪ T₀)).norm : ℝ) ≤ X ∧
                X < ((prodSet q (insert u (A ∪ T₀))).norm : ℝ)) *
              ((-1 : ℂ) ^ (insert u (A ∪ T₀)).card * bInd (prodSet q (insert u (A ∪ T₀)) ∣ m) *
                bInd (∀ j < u, ¬ q j ∣ (m / prodSet q (insert u (A ∪ T₀)))))) =
          (∑ A ∈ (Finset.Ico (u + 1) k).powerset,
            bInd (((prodSet q (A ∪ T₀)).norm : ℝ) ≤ X ∧
                X < ((prodSet q (insert u (A ∪ T₀))).norm : ℝ)) *
              ((-1 : ℂ) ^ (insert u (A ∪ T₀)).card * bInd (prodSet q (insert u (A ∪ T₀)) ∣ m) *
                bInd (∀ j < u, ¬ q j ∣ (m / prodSet q (insert u (A ∪ T₀)))))) +
          ∑ A ∈ (Finset.Ico (u + 1) k).powerset,
            bInd (((prodSet q (A ∪ insert k T₀)).norm : ℝ) ≤ X ∧
                X < ((prodSet q (insert u (A ∪ insert k T₀))).norm : ℝ)) *
              ((-1 : ℂ) ^ (insert u (A ∪ insert k T₀)).card *
                bInd (prodSet q (insert u (A ∪ insert k T₀)) ∣ m) *
                bInd (∀ j < u, ¬ q j ∣ (m / prodSet q (insert u (A ∪ insert k T₀))))) := by
      intro u hu
      have huk : u + 1 ≤ k := Finset.mem_range.mp hu
      have hico : Finset.Ico (u + 1) (k + 1) = insert k (Finset.Ico (u + 1) k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, powerset_insert_sum k _ (by simp)]
      congr 1; refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.insert_union, Finset.union_insert]
    rw [hstep, ih hk_lt.le T₀ hT₀_Ico hT₀_norm, h_I, Finset.range_add_one,
      Finset.sum_insert Finset.notMem_range_self, Finset.sum_congr rfl h_II,
      Finset.sum_add_distrib, Finset.Ico_self, Finset.powerset_empty, Finset.sum_singleton,
      Finset.empty_union]
    by_cases h_ins : ((prodSet q (insert k T₀)).norm : ℝ) ≤ X
    · have ih1 := ih hk_lt.le (insert k T₀) (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, hk_lt⟩, hT₀_Ico⟩) h_ins
      have htop0 : bInd (((prodSet q T₀).norm : ℝ) ≤ X ∧
          X < ((prodSet q (insert k T₀)).norm : ℝ)) = 0 :=
        bInd_of_neg (fun h ↦ not_lt.mpr h_ins h.2)
      rw [ih1, htop0, zero_mul]; ring
    · have hX_lt : X < ((prodSet q (insert k T₀)).norm : ℝ) := lt_of_not_ge h_ins
      have hnot : ∀ A ⊆ Finset.range k, ¬ ((prodSet q (A ∪ insert k T₀)).norm : ℝ) ≤ X := by
        intro A hA hle
        have hsub_rng : A ∪ insert k T₀ ⊆ Finset.range r := Finset.union_subset
          (hA.trans (Finset.range_mono hk_lt.le))
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hk_lt, hT₀_rng⟩)
        have hm : ((prodSet q (insert k T₀)).norm : ℝ) ≤
            ((prodSet q (A ∪ insert k T₀)).norm : ℝ) := by
          exact_mod_cast norm_prodSet_mono hq Finset.subset_union_right hsub_rng
        exact (not_le_of_gt (lt_of_lt_of_le hX_lt hm)) hle
      have hI0 : (∑ A ∈ (Finset.range k).powerset,
          bInd (((prodSet q (A ∪ insert k T₀)).norm : ℝ) ≤ X) *
            ((-1 : ℂ) ^ (A ∪ insert k T₀).card * bInd (prodSet q (A ∪ insert k T₀) ∣ m))) = 0 :=
        Finset.sum_eq_zero fun A hA ↦ by
          rw [bInd_of_neg (hnot A (Finset.mem_powerset.mp hA)), zero_mul]
      have hII0 : (∑ u ∈ Finset.range k, ∑ A ∈ (Finset.Ico (u + 1) k).powerset,
          bInd (((prodSet q (A ∪ insert k T₀)).norm : ℝ) ≤ X ∧
              X < ((prodSet q (insert u (A ∪ insert k T₀))).norm : ℝ)) *
            ((-1 : ℂ) ^ (insert u (A ∪ insert k T₀)).card *
              bInd (prodSet q (insert u (A ∪ insert k T₀)) ∣ m) *
              bInd (∀ j < u, ¬ q j ∣ (m / prodSet q (insert u (A ∪ insert k T₀)))))) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun A hA ↦ by
          rw [bInd_of_neg (fun h ↦ hnot A ((Finset.mem_powerset.mp hA).trans
            (ico_sub_range _ _)) h.1), zero_mul]
      have htop1 : bInd (((prodSet q T₀).norm : ℝ) ≤ X ∧
          X < ((prodSet q (insert k T₀)).norm : ℝ)) = 1 := bInd_of_pos ⟨hT₀_norm, hX_lt⟩
      have hquot : bInd (prodSet q (insert k T₀) ∣ m) * bInd (∀ j < k, ¬ q j ∣ m) =
          bInd (prodSet q (insert k T₀) ∣ m) *
            bInd (∀ j < k, ¬ q j ∣ (m / prodSet q (insert k T₀))) := by
        by_cases hd : prodSet q (insert k T₀) ∣ m
        · have hsub_rng : insert k T₀ ⊆ Finset.range r :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hk_lt, hT₀_rng⟩
          have hiff : (∀ j < k, ¬ q j ∣ m) ↔ (∀ j < k, ¬ q j ∣ (m / prodSet q (insert k T₀))) := by
            refine forall₂_congr fun j hj ↦ not_congr ?_
            have hj_ins : j ∉ insert k T₀ := by
              rw [Finset.mem_insert, not_or]
              exact ⟨hj.ne, fun h ↦ by have := (Finset.mem_Ico.mp (hT₀_sub h)).1; omega⟩
            exact (prime_dvd_div_prodSet_iff hq hq_inj (hj.trans hk_lt) hsub_rng hj_ins hd).symm
          rw [bInd_congr hiff]
        · rw [bInd_of_neg hd, zero_mul, zero_mul]
      rw [hI0, hII0, htop1, one_mul, mul_assoc ((-1 : ℂ) ^ (insert k T₀).card), hquot]; ring

private noncomputable def hitRank (q : ℕ → GaussianInt) (r : ℕ) (n : GaussianInt) : ℕ := by
  classical
  exact if h : ((Finset.range r).filter (fun j ↦ q j ∣ n)).Nonempty then
    ((Finset.range r).filter (fun j ↦ q j ∣ n)).min' h else r

private lemma hitRank_le {q : ℕ → GaussianInt} {r : ℕ} {n : GaussianInt} :
    hitRank q r n ≤ r := by
  classical
  rw [hitRank]; split_ifs with h
  · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).le
  · exact le_rfl

private lemma forall_lt_not_dvd_iff_le_hitRank {q : ℕ → GaussianInt} {r : ℕ} {n : GaussianInt}
    {u : ℕ} (hu : u < r) : (∀ j < u, ¬ q j ∣ n) ↔ u ≤ hitRank q r n := by
  classical
  rw [hitRank]; split_ifs with h
  · refine ⟨fun hnot ↦ ?_, fun hle j hj hdvd ↦ ?_⟩
    · by_contra hlt; exact hnot _ (not_le.mp hlt) (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    · have hmem : j ∈ (Finset.range r).filter (fun i ↦ q i ∣ n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans hu), hdvd⟩
      have hmin := Finset.min'_le _ j hmem
      omega
  · simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
      Finset.mem_range] at h
    exact ⟨fun _ ↦ hu.le, fun _ j hj ↦ h (hj.trans hu)⟩

private noncomputable def dftCoeff (r h : ℕ) : ℂ :=
  (1 / ((2 * r + 2 : ℕ) : ℂ)) *
    ∑ s ∈ Finset.range (r + 1),
      CircleMethod.stdExp (-((h : ℤ) * (s : ℤ) : ℝ) / ((2 * r + 2 : ℕ) : ℝ))

private lemma stdExp_int_div_eq_one_iff {R : ℕ} (hR : 0 < R) (m : ℤ) :
    CircleMethod.stdExp ((m : ℝ) / R) = 1 ↔ (R : ℤ) ∣ m := by
  constructor
  · intro hexp
    rw [CircleMethod.stdExp_def] at hexp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqC : ((m : ℝ) / (R : ℝ) : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℝ) / (R : ℝ) : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / (R : ℝ) : ℝ) : ℂ) := by push_cast; ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring)
    have hqR : (m : ℝ) / (R : ℝ) = (k : ℝ) := Complex.ofReal_inj.mp (by exact_mod_cast hqC)
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hm_real : (m : ℝ) = (((R : ℤ) * k : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, mul_comm, ← (div_eq_iff hR0).mp hqR]
    exact ⟨k, by exact_mod_cast hm_real⟩
  · rintro ⟨k, rfl⟩
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    rw [show (((R : ℤ) * k : ℤ) : ℝ) / R = (k : ℝ) by push_cast; field_simp]
    exact CircleMethod.stdExp_intCast k

private lemma dft_step_identity (r : ℕ) {t : ℤ} (ht1 : -(r : ℤ) ≤ t) (ht2 : t ≤ r) :
    ∑ h ∈ Finset.range (2 * r + 2),
        dftCoeff r h * CircleMethod.stdExp (((h : ℤ) * t : ℝ) / ((2 * r + 2 : ℕ) : ℝ)) =
      bInd (0 ≤ t) := by
  set R : ℕ := 2 * r + 2
  have hR_pos : 0 < R := by omega
  have hR_ne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
  have hswap :
      ∑ h ∈ Finset.range R, dftCoeff r h * CircleMethod.stdExp (((h : ℤ) * t : ℝ) / R) =
        ∑ s ∈ Finset.range (r + 1), (1 / (R : ℂ)) *
          ∑ h ∈ Finset.range R, CircleMethod.stdExp (((t - (s : ℤ) : ℤ) : ℝ) / R) ^ h := by
    simp only [dftCoeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine congrArg ((1 / (R : ℂ)) * ·) (Finset.sum_congr rfl fun h _ ↦ ?_)
    rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]
    congr 1; dsimp only [R]; push_cast; ring
  rw [hswap]
  have hterm : ∀ s ∈ Finset.range (r + 1),
      (1 / (R : ℂ)) * ∑ h ∈ Finset.range R,
          CircleMethod.stdExp (((t - (s : ℤ) : ℤ) : ℝ) / R) ^ h = bInd ((s : ℤ) = t) := by
    intro s hs
    have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    by_cases hst : (s : ℤ) = t
    · have hsub0 : t - (s : ℤ) = 0 := by omega
      rw [hsub0]
      have h1 : CircleMethod.stdExp (((0 : ℤ) : ℝ) / R) = 1 := by simp
      rw [h1]
      classical simp [bInd, hst, hR_ne]
    · have hz_ne : CircleMethod.stdExp (((t - (s : ℤ) : ℤ) : ℝ) / R) ≠ 1 := by
        rw [ne_eq, stdExp_int_div_eq_one_iff hR_pos]
        rintro ⟨k, hk⟩
        have hlt : -(R : ℤ) < t - (s : ℤ) ∧ t - (s : ℤ) < R := by omega
        rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
        · have : (R : ℤ) * k ≤ -(R : ℤ) := by nlinarith
          omega
        · omega
        · have : (R : ℤ) ≤ (R : ℤ) * k := by nlinarith
          omega
      have hz_pow : CircleMethod.stdExp (((t - (s : ℤ) : ℤ) : ℝ) / R) ^ R = 1 := by
        rw [← CircleMethod.stdExp_nat_mul]
        have hR_real : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
        rw [show (R : ℝ) * (((t - (s : ℤ) : ℤ) : ℝ) / R) = ((t - (s : ℤ) : ℤ) : ℝ) by field_simp]
        exact CircleMethod.stdExp_intCast _
      rw [geom_sum_eq hz_ne, hz_pow, sub_self, zero_div, mul_zero]
      classical simp [bInd, hst]
  rw [Finset.sum_congr rfl hterm]
  classical
  by_cases ht0 : 0 ≤ t
  · have ht_nat : t.toNat ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single t.toNat]
    · simp [bInd, ht0, Int.toNat_of_nonneg ht0]
    · intro s _ hs_ne; simp [bInd, show ¬ (s : ℤ) = t by omega]
    · intro hbad; exact absurd ht_nat hbad
  · simp only [bInd, ht0, ↓reduceIte]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [show ¬ (s : ℤ) = t by omega]

private lemma x_le_distInt_of_le_half {x : ℝ} (hx1 : x ≤ 1 / 2) : x ≤ Real.distInt x := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  rw [hm]
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    exact le_trans (by linarith) (le_abs_self (x - m))
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact le_trans (by linarith) (neg_le_abs (x - m))

private lemma norm_dftCoeff_le_of_dist (r h d : ℕ) (hd0 : 0 < d)
    (hdist : ((d : ℝ) / ((2 * r + 2 : ℕ) : ℝ)) ≤
      Real.distInt (-((h : ℝ) / ((2 * r + 2 : ℕ) : ℝ)))) :
    ‖dftCoeff r h‖ ≤ 1 / (2 * (d : ℝ)) := by
  set R : ℕ := 2 * r + 2
  have hR_pos : (0 : ℝ) < R := by positivity
  set β : ℝ := -((h : ℝ) / R)
  have h4 : 4 * ((d : ℝ) / R) ≤ ‖CircleMethod.stdExp β - 1‖ :=
    (mul_le_mul_of_nonneg_left hdist (by norm_num)).trans
      (CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one β)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hnorm_pos : 0 < ‖CircleMethod.stdExp β - 1‖ := lt_of_lt_of_le (by positivity) h4
  have hsum_eq :
      (∑ s ∈ Finset.range (r + 1), CircleMethod.stdExp (-((h : ℤ) * (s : ℤ) : ℝ) / R)) *
        (CircleMethod.stdExp β - 1) = CircleMethod.stdExp β ^ (r + 1) - 1 := by
    have hpow : ∀ s ∈ Finset.range (r + 1),
        CircleMethod.stdExp (-((h : ℤ) * (s : ℤ) : ℝ) / R) = CircleMethod.stdExp β ^ s := by
      intro s _; rw [← CircleMethod.stdExp_nat_mul]; congr 1; dsimp [β]; push_cast; ring
    rw [Finset.sum_congr rfl hpow]; exact geom_sum_mul (CircleMethod.stdExp β) (r + 1)
  have hprod_norm :
      ‖∑ s ∈ Finset.range (r + 1), CircleMethod.stdExp (-((h : ℤ) * (s : ℤ) : ℝ) / R)‖ *
        ‖CircleMethod.stdExp β - 1‖ ≤ 2 := by
    rw [← _root_.norm_mul, hsum_eq]
    calc ‖CircleMethod.stdExp β ^ (r + 1) - 1‖
        ≤ ‖CircleMethod.stdExp β ^ (r + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, CircleMethod.norm_stdExp, one_pow]; norm_num
  have hsum_le :
      ‖∑ s ∈ Finset.range (r + 1), CircleMethod.stdExp (-((h : ℤ) * (s : ℤ) : ℝ) / R)‖ ≤
        (R : ℝ) / (2 * (d : ℝ)) :=
    ((le_div_iff₀ hnorm_pos).mpr hprod_norm).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity) h4).trans_eq (by field_simp; ring))
  rw [dftCoeff, _root_.norm_mul, norm_div, show ‖(1 : ℂ)‖ = 1 by simp, Complex.norm_natCast]
  calc (1 / (R : ℝ)) *
        ‖∑ s ∈ Finset.range (r + 1), CircleMethod.stdExp (-((h : ℤ) * (s : ℤ) : ℝ) / R)‖
      ≤ (1 / (R : ℝ)) * ((R : ℝ) / (2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / (2 * (d : ℝ)) := by field_simp

private lemma harmonic_sum_le_one_add_log (r : ℕ) :
    ∑ d ∈ Finset.Icc 1 r, (1 / (d : ℝ)) ≤ 1 + Real.log ((r + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hIcc : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    have hterm : ∀ d ∈ Finset.Icc 2 r,
        1 / (d : ℝ) ≤ Real.log d - Real.log ((d - 1 : ℕ) : ℝ) := by
      intro d hd; rw [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hd1_pos hd_pos)
      rw [Real.log_div hd1_pos.ne' hd_pos.ne'] at hlog
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      have hsub : 1 - ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 / (d : ℝ) := by rw [hcast]; field_simp; ring
      linarith
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ Finset.Icc 2 n, (Real.log d - Real.log ((d - 1 : ℕ) : ℝ)) = Real.log n := by
      intro n hn; induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : 1 ≤ k
        · have hIcc2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc2, Finset.sum_insert (by simp), ih hk, Nat.add_sub_cancel]; push_cast; ring
        · have : k = 0 := by omega
          subst this; simp
    have hr_le : Real.log r ≤ Real.log ((r + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hr) (by exact_mod_cast Nat.le_succ r)
    linarith [Finset.sum_le_sum hterm, htele r hr]

private lemma sum_norm_dftCoeff_le (r : ℕ) :
    ∑ h ∈ Finset.range (2 * r + 2), ‖dftCoeff r h‖ ≤ 2 + Real.log ((r + 1 : ℕ) : ℝ) := by
  set R : ℕ := 2 * r + 2
  have hR_pos : (0 : ℝ) < R := by positivity
  have hsplit : Finset.range R =
      insert 0 (insert (r + 1) (Finset.Icc 1 r ∪ Finset.Icc (r + 2) (2 * r + 1))) := by
    ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
  have h0_bound : ‖dftCoeff r 0‖ ≤ 1 / 2 := by
    have : dftCoeff r 0 = (1 / 2 : ℂ) := by
      simp only [dftCoeff, Nat.cast_zero, Int.cast_zero, zero_mul, neg_zero, zero_div,
        CircleMethod.stdExp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have : ((2 * r + 2 : ℕ) : ℂ) = 2 * ((r + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; field_simp
    rw [this]; norm_num
  have hr1_bound : ‖dftCoeff r (r + 1)‖ ≤ 1 / 2 := by
    rw [dftCoeff, _root_.norm_mul, norm_div, show ‖(1 : ℂ)‖ = 1 by simp, Complex.norm_natCast]
    have hsum_le :
        ‖∑ s ∈ Finset.range (r + 1),
            CircleMethod.stdExp (-(((r + 1 : ℕ) : ℤ) * (s : ℤ) : ℝ) / R)‖ ≤ (r + 1 : ℝ) :=
      (norm_sum_le _ _).trans_eq ((Finset.sum_congr rfl fun _ _ ↦ CircleMethod.norm_stdExp _).trans
        (by simp))
    have heq : (1 / (R : ℝ)) * (r + 1 : ℝ) = 1 / 2 := by dsimp [R]; push_cast; field_simp
    linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 / (R : ℝ)))]
  have hlo_bound :
      ∑ h ∈ Finset.Icc 1 r, ‖dftCoeff r h‖ ≤ ∑ d ∈ Finset.Icc 1 r, 1 / (2 * (d : ℝ)) := by
    refine Finset.sum_le_sum fun h hh ↦ norm_dftCoeff_le_of_dist r h h
      (Finset.mem_Icc.mp hh).1 ?_
    rw [Real.distInt_neg]
    exact x_le_distInt_of_le_half ((div_le_iff₀ hR_pos).mpr (by
      have := (Finset.mem_Icc.mp hh).2
      linarith [show (2 : ℝ) * h ≤ R by exact_mod_cast (by omega : 2 * h ≤ R)]))
  have hhi_bound :
      ∑ h ∈ Finset.Icc (r + 2) (2 * r + 1), ‖dftCoeff r h‖ ≤
        ∑ d ∈ Finset.Icc 1 r, 1 / (2 * (d : ℝ)) := by
    have hbij :
        ∑ h ∈ Finset.Icc (r + 2) (2 * r + 1), ‖dftCoeff r h‖ =
          ∑ d ∈ Finset.Icc 1 r, ‖dftCoeff r (R - d)‖ := by
      refine Finset.sum_bij (fun h _ ↦ R - h) ?_ ?_ ?_ ?_
      · intro h hh; rw [Finset.mem_Icc] at hh ⊢; omega
      · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Icc] at hh₁ hh₂; omega
      · intro d hd; rw [Finset.mem_Icc] at hd
        exact ⟨R - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro h hh; rw [Finset.mem_Icc] at hh; rw [show R - (R - h) = h by omega]
    rw [hbij]
    refine Finset.sum_le_sum fun d hd ↦ norm_dftCoeff_le_of_dist r (R - d) d
      (Finset.mem_Icc.mp hd).1 ?_
    have hd_le : d ≤ r := (Finset.mem_Icc.mp hd).2
    have hshift : -(((R - d : ℕ) : ℝ) / R) + ((1 : ℤ) : ℝ) = (d : ℝ) / R := by
      have hcast : ((R - d : ℕ) : ℝ) = (R : ℝ) - (d : ℝ) := by
        exact_mod_cast Nat.cast_sub (by omega)
      rw [hcast]; push_cast; field_simp; ring
    rw [← Real.distInt_add_intCast _ 1, hshift]
    exact x_le_distInt_of_le_half ((div_le_iff₀ hR_pos).mpr (by
      linarith [show (2 : ℝ) * d ≤ R by exact_mod_cast (by omega : 2 * d ≤ R)]))
  have hsum_half :
      (∑ d ∈ Finset.Icc 1 r, 1 / (2 * (d : ℝ))) + (∑ d ∈ Finset.Icc 1 r, 1 / (2 * (d : ℝ))) =
        ∑ d ∈ Finset.Icc 1 r, 1 / (d : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [harmonic_sum_le_one_add_log r]

private lemma sum_filter_eq_sum_bInd {α : Type*} (D : Finset GaussianInt) (F : Finset α)
    (f : α → GaussianInt) (g : α → ℂ) :
    (∑ d ∈ D, ∑ x ∈ F with f x = d, g x) = ∑ x ∈ F, bInd (f x ∈ D) * g x := by
  classical
  calc (∑ d ∈ D, ∑ x ∈ F.filter (fun x ↦ f x = d), g x)
      = ∑ d ∈ D, ∑ x ∈ F, if d = f x then g x else 0 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext x; simp [eq_comm]) fun _ _ ↦ rfl
    _ = ∑ x ∈ F, ∑ d ∈ D, if d = f x then g x else 0 := Finset.sum_comm
    _ = ∑ x ∈ F, bInd (f x ∈ D) * g x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_ite_eq']
        by_cases hx : f x ∈ D <;> simp [bInd, hx]

private lemma siftCountPrimes_decomp (x α β M : ℝ) (hx : 1 ≤ x) (hα : 0 ≤ α) (hxαM : x ^ α ≤ M) :
    ∃ (R : ℕ) (w : ℕ → ℝ) (aI : GaussianInt → ℂ) (aII bII : ℕ → GaussianInt → ℂ),
      (∀ h, 0 ≤ w h) ∧
      (∑ h ∈ Finset.range R, w h) ≤
        2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ) ∧
      (∀ d, ‖aI d‖ ≤ 1) ∧ (∀ h d, ‖aII h d‖ ≤ 1) ∧ (∀ h n, ‖bII h n‖ ≤ 1) ∧
      (∀ (A : Finset GaussianInt), (0 : GaussianInt) ∉ A →
        (siftCountPrimes A (x ^ β) : ℂ) =
          typeISum A M aI +
            ∑ h ∈ Finset.range R,
              (w h : ℂ) * typeIISum A (x ^ α) (x ^ (α + β)) (aII h) (bII h)) := by
  classical
  set z : ℝ := x ^ β
  set X : ℝ := x ^ α
  set L : List GaussianInt := (firstQuadPrimesLe z).toList
  set r : ℕ := L.length
  set R : ℕ := 2 * r + 2
  let q : ℕ → GaussianInt := fun i ↦ L.getD i 0
  have hget : ∀ i (hi : i < r), q i = L[i] := fun i hi ↦ by
    dsimp [q]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hq_mem : ∀ i < r, q i ∈ firstQuadPrimesLe z := fun i hi ↦
    hget i hi ▸ Finset.mem_toList.mp (List.getElem_mem hi)
  have hq : ∀ i < r, IsFirstQuadPrime (q i) := fun i hi ↦ (mem_firstQuadPrimesLe.mp (hq_mem i hi)).1
  have hq_norm : ∀ i < r, ((q i).norm : ℝ) ≤ z := fun i hi ↦
    (mem_firstQuadPrimesLe.mp (hq_mem i hi)).2
  have hq_inj : Set.InjOn q (Finset.range r) := fun i hi j hj heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rw [hget i hi, hget j hj] at heq
    exact (Finset.nodup_toList (firstQuadPrimesLe z)).getElem_inj_iff.mp heq
  set typeISets : Finset (Finset ℕ) :=
    (Finset.range r).powerset.filter (fun S ↦ ((prodSet q S).norm : ℝ) ≤ X)
  set typeIIPairs : Finset (Σ _ : ℕ, Finset ℕ) :=
    (Finset.range r).sigma fun u ↦
      (Finset.Ico (u + 1) r).powerset.filter (fun S ↦
        ((prodSet q S).norm : ℝ) ≤ X ∧ X < ((prodSet q (insert u S)).norm : ℝ))
  have hII_inj :
      Set.InjOn (fun p : Σ _ : ℕ, Finset ℕ ↦ prodSet q (insert p.1 p.2))
        (typeIIPairs : Set (Σ _ : ℕ, Finset ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
    have hset : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := prodSet_injOn hq hq_inj
      (Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨hp₁.1, (Finset.mem_powerset.mp (Finset.mem_filter.mp hp₁.2).1).trans
          (ico_sub_range _ _)⟩)))
      (Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨hp₂.1, (Finset.mem_powerset.mp (Finset.mem_filter.mp hp₂.2).1).trans
          (ico_sub_range _ _)⟩))) heq
    have hlt₁ : ∀ j ∈ p₁.2, p₁.1 < j := fun j hj ↦
      (Finset.mem_Ico.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hp₁.2).1) hj)).1
    have hlt₂ : ∀ j ∈ p₂.2, p₂.1 < j := fun j hj ↦
      (Finset.mem_Ico.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hp₂.2).1) hj)).1
    have hu : p₁.1 = p₂.1 := by
      rcases Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self _ _) with h | h
      · exact h
      · rcases Finset.mem_insert.mp (hset.symm ▸ Finset.mem_insert_self _ _) with h' | h'
        · exact h'.symm
        · exfalso; linarith [hlt₂ p₁.1 h, hlt₁ p₂.1 h']
    have hs : p₁.2 = p₂.2 := by
      have her := congrArg (Finset.erase · p₁.1) hset
      rwa [Finset.erase_insert (fun h ↦ lt_irrefl _ (hlt₁ _ h)), hu,
        Finset.erase_insert (fun h ↦ lt_irrefl _ (hlt₂ _ h))] at her
    cases p₁; cases p₂; simp only at hu hs; subst hu hs; rfl
  let aI : GaussianInt → ℂ := fun d ↦
    ∑ S ∈ typeISets with prodSet q S = d, (-1 : ℂ) ^ S.card
  let w : ℕ → ℝ := fun h ↦ ‖dftCoeff r h‖
  let unitPhase : ℕ → ℂ := fun h ↦
    if dftCoeff r h = 0 then 0 else dftCoeff r h / (‖dftCoeff r h‖ : ℂ)
  let aII : ℕ → GaussianInt → ℂ := fun h d ↦
    unitPhase h * ∑ p ∈ typeIIPairs with prodSet q (insert p.1 p.2) = d,
      (-1 : ℂ) ^ (insert p.1 p.2).card *
        CircleMethod.stdExp (-((h : ℤ) * (p.1 : ℤ) : ℝ) / R)
  let bII : ℕ → GaussianInt → ℂ := fun h n ↦
    CircleMethod.stdExp (((h : ℤ) * (hitRank q r n : ℤ) : ℝ) / R)
  have hx_pos : 0 < x := by linarith
  have hw_sum :
      ∑ h ∈ Finset.range R, w h ≤ 2 + Real.log (((firstQuadPrimesLe z).card + 1 : ℕ) : ℝ) := by
    rw [← Finset.length_toList (firstQuadPrimesLe z)]; exact sum_norm_dftCoeff_le r
  have haI_le : ∀ d, ‖aI d‖ ≤ 1 := fun d ↦ by
    have hcard : (typeISets.filter (fun S ↦ prodSet q S = d)).card ≤ 1 :=
      Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ ↦ prodSet_injOn hq hq_inj
        (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_filter.mp hS₁).1))
        (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_filter.mp hS₂).1))
        ((Finset.mem_filter.mp hS₁).2.trans (Finset.mem_filter.mp hS₂).2.symm)
    have h1 : ∀ S : Finset ℕ, ‖(-1 : ℂ) ^ S.card‖ = 1 := fun S ↦ by simp
    calc ‖aI d‖ ≤ ∑ S ∈ typeISets with prodSet q S = d, ‖(-1 : ℂ) ^ S.card‖ := norm_sum_le _ _
      _ = ∑ _S ∈ typeISets with prodSet q _S = d, (1 : ℝ) := Finset.sum_congr rfl fun S _ ↦ h1 S
      _ ≤ 1 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  have haII_le : ∀ h d, ‖aII h d‖ ≤ 1 := fun h d ↦ by
    have hunit : ‖unitPhase h‖ ≤ 1 := by
      dsimp [unitPhase]; split_ifs with hz
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (_root_.norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
    have hcard : (typeIIPairs.filter (fun p ↦ prodSet q (insert p.1 p.2) = d)).card ≤ 1 :=
      Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ hII_inj
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hp₁).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hp₂).1)
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    have hsum_le :
        ‖∑ p ∈ typeIIPairs with prodSet q (insert p.1 p.2) = d,
          (-1 : ℂ) ^ (insert p.1 p.2).card *
            CircleMethod.stdExp (-((h : ℤ) * (p.1 : ℤ) : ℝ) / R)‖ ≤ 1 := by
      calc _ ≤ ∑ _p ∈ typeIIPairs with prodSet q (insert _p.1 _p.2) = d, (1 : ℝ) :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
              simp [CircleMethod.norm_stdExp])
        _ ≤ 1 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
    rw [show aII h d = unitPhase h * _ from rfl, _root_.norm_mul]
    calc ‖unitPhase h‖ * _ ≤ 1 * 1 := mul_le_mul hunit hsum_le (_root_.norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨R, w, aI, aII, bII, fun _ ↦ _root_.norm_nonneg _, hw_sum, haI_le, haII_le,
    fun h n ↦ by dsimp [bII]; rw [CircleMethod.norm_stdExp], fun A hA0 ↦ ?_⟩
  have hcount_eq : (siftCountPrimes A z : ℂ) = ∑ m ∈ A, bInd (∀ j < r, ¬ q j ∣ m) := by
    rw [siftCountPrimes_eq_siftCount_firstQuadPrimesLe, siftCount_def]
    have hfilter : siftedFinset A (firstQuadPrimesLe z : Set GaussianInt) z =
        A.filter (fun m ↦ ∀ j < r, ¬ q j ∣ m) := by
      ext m; rw [mem_siftedFinset, Finset.mem_filter, and_congr_right_iff]; intro _
      refine ⟨fun hm j hj ↦ hm (q j) (hq_mem j hj) (hq j hj).1 (hq_norm j hj), fun hm p hp _ _ ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hp)
      exact (hget j hj) ▸ hm j hj
    rw [hfilter, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : ∀ j < r, ¬ q j ∣ m <;> simp [bInd, hm]
  have hterm : ∀ m ∈ A,
      bInd (∀ j < r, ¬ q j ∣ m) = (∑ d ∈ divisorsLe m M, aI d) +
        ∑ h ∈ Finset.range R, (w h : ℂ) * ∑ d ∈ divisorsIoc m X (x ^ (α + β)),
          aII h d * bII h (m / d) := by
    intro m hm
    have hm0 : m ≠ 0 := fun h0 ↦ hA0 (h0 ▸ hm)
    have hbuch := buchstab_rec hq hq_inj r le_rfl ∅ (Finset.empty_subset _)
      (by simpa [prodSet] using Real.one_le_rpow hx hα) m
    have hlhs : (-1 : ℂ) ^ (∅ : Finset ℕ).card * bInd (prodSet q ∅ ∣ m) *
        bInd (∀ j < r, ¬ q j ∣ m) = bInd (∀ j < r, ¬ q j ∣ m) := by simp [bInd, prodSet]
    rw [hlhs] at hbuch; simp only [Finset.union_empty] at hbuch; rw [hbuch]
    have hI_term :
        (∑ S ∈ (Finset.range r).powerset,
            bInd (((prodSet q S).norm : ℝ) ≤ X) * ((-1 : ℂ) ^ S.card * bInd (prodSet q S ∣ m))) =
          ∑ d ∈ divisorsLe m M, aI d := by
      rw [sum_filter_eq_sum_bInd (divisorsLe m M) typeISets (prodSet q) (fun S ↦ (-1 : ℂ) ^ S.card)]
      have hsub :
          (∑ S ∈ (Finset.range r).powerset,
              bInd (((prodSet q S).norm : ℝ) ≤ X) * ((-1 : ℂ) ^ S.card * bInd (prodSet q S ∣ m))) =
            ∑ S ∈ typeISets, bInd (prodSet q S ∣ m) * (-1 : ℂ) ^ S.card := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hS : ((prodSet q S).norm : ℝ) ≤ X
        · rw [bInd_of_pos hS, one_mul]; simp only [hS, ↓reduceIte]; ring
        · rw [bInd_of_neg hS, zero_mul]; simp only [hS, ↓reduceIte]
      rw [hsub]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hiff : prodSet q S ∈ divisorsLe m M ↔ prodSet q S ∣ m :=
        ⟨fun h ↦ (mem_divisorsLe.mp h).2.1,
          fun hd ↦ mem_divisorsLe.mpr ⟨hm0, hd, (Finset.mem_filter.mp hS).2.trans hxαM⟩⟩
      rw [bInd_congr hiff]
    have hII_term :
        (∑ u ∈ Finset.range r, ∑ S ∈ (Finset.Ico (u + 1) r).powerset,
            bInd (((prodSet q S).norm : ℝ) ≤ X ∧ X < ((prodSet q (insert u S)).norm : ℝ)) *
              ((-1 : ℂ) ^ (insert u S).card * bInd (prodSet q (insert u S) ∣ m) *
                bInd (∀ j < u, ¬ q j ∣ (m / prodSet q (insert u S))))) =
          ∑ h ∈ Finset.range R, (w h : ℂ) * ∑ d ∈ divisorsIoc m X (x ^ (α + β)),
            aII h d * bII h (m / d) := by
      have hsigma :
          (∑ u ∈ Finset.range r, ∑ S ∈ (Finset.Ico (u + 1) r).powerset,
              bInd (((prodSet q S).norm : ℝ) ≤ X ∧ X < ((prodSet q (insert u S)).norm : ℝ)) *
                ((-1 : ℂ) ^ (insert u S).card * bInd (prodSet q (insert u S) ∣ m) *
                  bInd (∀ j < u, ¬ q j ∣ (m / prodSet q (insert u S))))) =
            ∑ p ∈ typeIIPairs,
              (-1 : ℂ) ^ (insert p.1 p.2).card * bInd (prodSet q (insert p.1 p.2) ∣ m) *
                bInd (∀ j < p.1, ¬ q j ∣ (m / prodSet q (insert p.1 p.2))) := by
        dsimp only [typeIIPairs]; rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hS : ((prodSet q S).norm : ℝ) ≤ X ∧ X < ((prodSet q (insert u S)).norm : ℝ)
        · rw [bInd_of_pos hS, one_mul]; simp only [hS, and_self, ↓reduceIte]
        · rw [bInd_of_neg hS, zero_mul]; simp only [hS, ↓reduceIte]
      rw [hsigma]
      have hdft : ∀ p ∈ typeIIPairs,
          (-1 : ℂ) ^ (insert p.1 p.2).card * bInd (prodSet q (insert p.1 p.2) ∣ m) *
              bInd (∀ j < p.1, ¬ q j ∣ (m / prodSet q (insert p.1 p.2))) =
            ∑ h ∈ Finset.range R, (w h : ℂ) * (unitPhase h *
              ((-1 : ℂ) ^ (insert p.1 p.2).card *
                CircleMethod.stdExp (-((h : ℤ) * (p.1 : ℤ) : ℝ) / R)) *
              (bInd (prodSet q (insert p.1 p.2) ∣ m) *
                bII h (m / prodSet q (insert p.1 p.2)))) := by
        intro p hp
        have hu_lt : p.1 < r := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
        have hrank_le : hitRank q r (m / prodSet q (insert p.1 p.2)) ≤ r := hitRank_le
        have hcond := bInd_congr (show (∀ j < p.1, ¬ q j ∣ (m / prodSet q (insert p.1 p.2))) ↔
            0 ≤ (hitRank q r (m / prodSet q (insert p.1 p.2)) : ℤ) - (p.1 : ℤ) by
          rw [forall_lt_not_dvd_iff_le_hitRank hu_lt]; omega)
        rw [hcond, ← dft_step_identity r (by omega) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hwc : (w h : ℂ) * unitPhase h = dftCoeff r h := by
          dsimp [w, unitPhase]; split_ifs with hz
          · simp [hz]
          · exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)
        have hexp :
            CircleMethod.stdExp ((((h : ℤ) : ℝ) *
                (((hitRank q r (m / prodSet q (insert p.1 p.2)) : ℤ) - (p.1 : ℤ) : ℤ) : ℝ)) /
                ((2 * r + 2 : ℕ) : ℝ)) =
              CircleMethod.stdExp (-((h : ℤ) * (p.1 : ℤ) : ℝ) / R) *
                bII h (m / prodSet q (insert p.1 p.2)) := by
          dsimp [bII, R]; rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
        rw [hexp, ← hwc]; ring
      rw [Finset.sum_congr rfl hdft, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      have hrew :
          (∑ d ∈ divisorsIoc m X (x ^ (α + β)), aII h d * bII h (m / d)) =
            ∑ d ∈ divisorsIoc m X (x ^ (α + β)),
              ∑ p ∈ typeIIPairs with prodSet q (insert p.1 p.2) = d,
                unitPhase h * ((-1 : ℂ) ^ (insert p.1 p.2).card *
                  CircleMethod.stdExp (-((h : ℤ) * (p.1 : ℤ) : ℝ) / R)) *
                bII h (m / prodSet q (insert p.1 p.2)) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        dsimp [aII]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]; ring
      rw [hrew, sum_filter_eq_sum_bInd (divisorsIoc m X (x ^ (α + β))) typeIIPairs
        (fun p ↦ prodSet q (insert p.1 p.2))]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := Finset.mem_sigma.mp hp
      have hu_lt : p.1 < r := Finset.mem_range.mp hp'.1
      have hS_mem := Finset.mem_filter.mp hp'.2
      have hu_not_S : p.1 ∉ p.2 := fun h ↦ by
        have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hS_mem.1 h)).1; omega
      have hnorm_ins : ((prodSet q (insert p.1 p.2)).norm : ℝ) ≤ x ^ (α + β) := by
        rw [prodSet, Finset.prod_insert hu_not_S, Zsqrtd.norm_mul, Int.cast_mul,
          Real.rpow_add hx_pos, mul_comm (x ^ α)]
        exact mul_le_mul (hq_norm p.1 hu_lt) hS_mem.2.1
          (by exact_mod_cast GaussianInt.norm_nonneg _) (Real.rpow_nonneg hx_pos.le _)
      have hiff : prodSet q (insert p.1 p.2) ∈ divisorsIoc m X (x ^ (α + β)) ↔
          prodSet q (insert p.1 p.2) ∣ m :=
        ⟨fun h ↦ (mem_divisorsIoc.mp h).2.1,
          fun hd ↦ mem_divisorsIoc.mpr ⟨hm0, hd, hS_mem.2.2, hnorm_ins⟩⟩
      rw [bInd_congr hiff]; ring
    rw [hI_term, hII_term]
  rw [hcount_eq, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm,
    typeISum_eq_divisorsLe]
  congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.mul_sum, typeIISum_eq_divisorsIoc]

/-! ### Harman's Sieve for $\mathbb{Z}[i]$ -/

private lemma norm_sub_cast_eq_abs {a b : ℕ} (c : ℝ) :
    ‖(a : ℂ) - (c : ℂ) * (b : ℂ)‖ = |(a : ℝ) - c * (b : ℝ)| := by
  have h : (a : ℂ) - (c : ℂ) * (b : ℂ) = (((a : ℝ) - c * (b : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]

private lemma log_card_firstQuadPrimesLe_add_one_le {x β : ℝ} (hx : 2 ≤ x) (hβ : β ≤ 1) :
    Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hr_le := card_firstQuadPrimesLe_le (Real.rpow_nonneg (by linarith : 0 ≤ x) β)
  have hxβ_le : x ^ β ≤ x :=
    ((Real.rpow_le_rpow_left_iff (by linarith)).mpr hβ).trans_eq (Real.rpow_one x)
  have hx0 : 0 ≤ x - 2 := sub_nonneg.mpr hx
  have hpoly : 2 * x + 1 ≤ x ^ 3 := by
    have hdiff : x ^ 3 - (2 * x + 1) = (x - 2) * (x ^ 2 + 2 * x + 2) + 3 := by ring
    nlinarith [mul_nonneg hx0 (by positivity : 0 ≤ x ^ 2 + 2 * x + 2)]
  have hr1_le : (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ) ≤ x ^ 3 := by
    push_cast; linarith
  calc Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ)
      ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) hr1_le
    _ = 3 * Real.log x := by rw [Real.log_pow]; ring

private lemma three_add_three_mul_le_twenty_four_mul_cube {x : ℝ} (hx : 2 ≤ x) :
    3 + 3 * Real.log x ≤ 24 * (Real.log x) ^ 3 := by
  have ht : (5 / 8 : ℝ) ≤ Real.log x :=
    (le_trans (by norm_num) Real.log_two_gt_d9.le).trans (Real.log_le_log (by norm_num) hx)
  set u : ℝ := Real.log x - 5 / 8
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have hlog : Real.log x = u + 5 / 8 := by ring
  rw [hlog]; nlinarith [sq_nonneg u, pow_nonneg hu 3]

/-- General logarithmic Harman sieve bound on $\mathbb{Z}[i]$ for complex weight `c`:
if Type I sums up to `M` differ by at most `E₁` and Type II bilinear sums on
`(x ^ α, x ^ (α + β)]` differ by at most `E₂`, then
`‖S(A, P, x^β) - c S(B, P, x^β)‖ ≤ E₁ + (2 + log (#(firstQuadPrimesLe (x^β)) + 1)) * E₂`. -/
theorem norm_siftCountPrimes_sub_le_of_typeI_of_typeII_log
    {A B : Finset GaussianInt} (hA0 : (0 : GaussianInt) ∉ A) (hB0 : (0 : GaussianInt) ∉ B)
    {x α β M E₁ E₂ : ℝ} (c : ℂ)
    (hx : 1 ≤ x) (hα : 0 ≤ α) (hxαM : x ^ α ≤ M)
    (hI : ∀ a : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) →
      ‖typeISum A M a - c * typeISum B M a‖ ≤ E₁)
    (hII : ∀ a b : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖typeIISum A (x ^ α) (x ^ (α + β)) a b - c * typeIISum B (x ^ α) (x ^ (α + β)) a b‖ ≤
        E₂) :
    ‖(siftCountPrimes A (x ^ β) : ℂ) - c * (siftCountPrimes B (x ^ β) : ℂ)‖ ≤
      E₁ + (2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ)) * E₂ := by
  obtain ⟨R, w, aI, aII, bII, hw_nn, hw_sum, haI, haII, hbII, hdecomp⟩ :=
    siftCountPrimes_decomp x α β M hx hα hxαM
  have hE₂ : 0 ≤ E₂ := le_trans (_root_.norm_nonneg _) (hII 0 0 (fun _ ↦ by simp) (fun _ ↦ by simp))
  have hdiff :
      (siftCountPrimes A (x ^ β) : ℂ) - c * (siftCountPrimes B (x ^ β) : ℂ) =
        (typeISum A M aI - c * typeISum B M aI) +
          ∑ h ∈ Finset.range R, (w h : ℂ) *
            (typeIISum A (x ^ α) (x ^ (α + β)) (aII h) (bII h) -
              c * typeIISum B (x ^ α) (x ^ (α + β)) (aII h) (bII h)) := by
    rw [hdecomp A hA0, hdecomp B hB0, mul_add, add_sub_add_comm, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hdiff]
  have hnorm_sum :
      ‖∑ h ∈ Finset.range R, (w h : ℂ) *
          (typeIISum A (x ^ α) (x ^ (α + β)) (aII h) (bII h) -
            c * typeIISum B (x ^ α) (x ^ (α + β)) (aII h) (bII h))‖ ≤
        (∑ h ∈ Finset.range R, w h) * E₂ := by
    calc _ ≤ ∑ h ∈ Finset.range R,
            ‖(w h : ℂ) * (typeIISum A (x ^ α) (x ^ (α + β)) (aII h) (bII h) -
              c * typeIISum B (x ^ α) (x ^ (α + β)) (aII h) (bII h))‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.range R, w h * E₂ := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          rw [_root_.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn h)]
          exact mul_le_mul_of_nonneg_left (hII (aII h) (bII h) (haII h) (hbII h)) (hw_nn h)
      _ = (∑ h ∈ Finset.range R, w h) * E₂ := (Finset.sum_mul _ _ _).symm
  calc ‖(typeISum A M aI - c * typeISum B M aI) + _‖
      ≤ ‖typeISum A M aI - c * typeISum B M aI‖ + ‖_‖ := norm_add_le _ _
    _ ≤ E₁ + (∑ h ∈ Finset.range R, w h) * E₂ := add_le_add (hI aI haI) hnorm_sum
    _ ≤ E₁ + (2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ)) * E₂ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hw_sum hE₂)

/-- Harman's sieve for $\mathbb{Z}[i]$ (complex-weight form with separate Type I and Type II error
constants `C₁`, `C₂`): under `2 ≤ x`, `0 ≤ α`, `β ≤ 1`, and `x ^ α ≤ M`, if Type I errors are
`≤ C₁ * Y` and Type II errors are `≤ C₂ * Y`, then
`‖S(A, P, x^β) - c S(B, P, x^β)‖ ≤ 24 * (C₁ + C₂) * Y * (Real.log x) ^ 3`. -/
theorem norm_siftCountPrimes_sub_le_of_typeI_of_typeII
    {A B : Finset GaussianInt} (hA0 : (0 : GaussianInt) ∉ A) (hB0 : (0 : GaussianInt) ∉ B)
    {x α β M Y C₁ C₂ : ℝ} (c : ℂ)
    (hx : 2 ≤ x) (hα : 0 ≤ α) (hβ : β ≤ 1) (hxαM : x ^ α ≤ M)
    (hI : ∀ a : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) →
      ‖typeISum A M a - c * typeISum B M a‖ ≤ C₁ * Y)
    (hII : ∀ a b : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖typeIISum A (x ^ α) (x ^ (α + β)) a b - c * typeIISum B (x ^ α) (x ^ (α + β)) a b‖ ≤
        C₂ * Y) :
    ‖(siftCountPrimes A (x ^ β) : ℂ) - c * (siftCountPrimes B (x ^ β) : ℂ)‖ ≤
      24 * (C₁ + C₂) * Y * (Real.log x) ^ 3 := by
  have hmain := norm_siftCountPrimes_sub_le_of_typeI_of_typeII_log hA0 hB0 c (by linarith) hα hxαM
    hI hII
  have hCY₁ : 0 ≤ C₁ * Y := le_trans (_root_.norm_nonneg _) (hI 0 (fun _ ↦ by simp))
  have hCY₂ : 0 ≤ C₂ * Y :=
    le_trans (_root_.norm_nonneg _) (hII 0 0 (fun _ ↦ by simp) (fun _ ↦ by simp))
  have hfac_le : 2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ) ≤
      24 * (Real.log x) ^ 3 := by
    linarith [log_card_firstQuadPrimesLe_add_one_le hx hβ,
      three_add_three_mul_le_twenty_four_mul_cube hx]
  have hlog3_ge1 : 1 ≤ 24 * (Real.log x) ^ 3 := by
    have ht : (5 / 8 : ℝ) ≤ Real.log x :=
      (le_trans (by norm_num) Real.log_two_gt_d9.le).trans (Real.log_le_log (by norm_num) hx)
    nlinarith [sq_nonneg (Real.log x)]
  calc ‖(siftCountPrimes A (x ^ β) : ℂ) - c * (siftCountPrimes B (x ^ β) : ℂ)‖
      ≤ C₁ * Y + (2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ)) * (C₂ * Y) :=
        hmain
    _ ≤ (24 * (Real.log x) ^ 3) * (C₁ * Y) + (24 * (Real.log x) ^ 3) * (C₂ * Y) :=
        add_le_add (le_mul_of_one_le_left hCY₁ hlog3_ge1)
          (mul_le_mul_of_nonneg_right hfac_le hCY₂)
    _ = 24 * (C₁ + C₂) * Y * (Real.log x) ^ 3 := by ring

/-- Harman's sieve for $\mathbb{Z}[i]$ (real-weight form with separate Type I and Type II error
constants `C₁`, `C₂`):
`|S(A, P, x^β) - c S(B, P, x^β)| ≤ 24 * (C₁ + C₂) * Y * (Real.log x) ^ 3`. -/
theorem abs_siftCountPrimes_sub_le_of_typeI_of_typeII
    {A B : Finset GaussianInt} (hA0 : (0 : GaussianInt) ∉ A) (hB0 : (0 : GaussianInt) ∉ B)
    {x α β M Y c C₁ C₂ : ℝ}
    (hx : 2 ≤ x) (hα : 0 ≤ α) (hβ : β ≤ 1) (hxαM : x ^ α ≤ M)
    (hI : ∀ a : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) →
      ‖typeISum A M a - c * typeISum B M a‖ ≤ C₁ * Y)
    (hII : ∀ a b : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖typeIISum A (x ^ α) (x ^ (α + β)) a b - c * typeIISum B (x ^ α) (x ^ (α + β)) a b‖ ≤
        C₂ * Y) :
    |(siftCountPrimes A (x ^ β) : ℝ) - c * (siftCountPrimes B (x ^ β) : ℝ)| ≤
      24 * (C₁ + C₂) * Y * (Real.log x) ^ 3 := by
  rw [← norm_sub_cast_eq_abs c]
  exact norm_siftCountPrimes_sub_le_of_typeI_of_typeII hA0 hB0 (c : ℂ) hx hα hβ hxαM hI hII

/-- Uniform-constant Harman sieve bound for $\mathbb{Z}[i]$: under `2 ≤ x`, `0 ≤ α`, `β ≤ 1`,
and `x ^ α ≤ M`, if Type I and Type II errors are both bounded by `Y`, then
`|S(A, P, x^β) - c S(B, P, x^β)| ≤ 24 * Y * (Real.log x) ^ 3`. -/
theorem abs_siftCountPrimes_sub_le_of_typeI_of_typeII_uniform
    {A B : Finset GaussianInt} (hA0 : (0 : GaussianInt) ∉ A) (hB0 : (0 : GaussianInt) ∉ B)
    {x α β M Y c : ℝ}
    (hx : 2 ≤ x) (hα : 0 ≤ α) (hβ : β ≤ 1) (hxαM : x ^ α ≤ M)
    (hI : ∀ a : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) →
      ‖typeISum A M a - c * typeISum B M a‖ ≤ Y)
    (hII : ∀ a b : GaussianInt → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖typeIISum A (x ^ α) (x ^ (α + β)) a b - c * typeIISum B (x ^ α) (x ^ (α + β)) a b‖ ≤ Y) :
    |(siftCountPrimes A (x ^ β) : ℝ) - c * (siftCountPrimes B (x ^ β) : ℝ)| ≤
      24 * Y * (Real.log x) ^ 3 := by
  rw [← norm_sub_cast_eq_abs c]
  have hmain := norm_siftCountPrimes_sub_le_of_typeI_of_typeII_log hA0 hB0 (c : ℂ) (by linarith) hα
    hxαM hI hII
  have hY : 0 ≤ Y := le_trans (_root_.norm_nonneg _) (hI 0 (fun _ ↦ by simp))
  have hfac :
      1 + (2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ)) ≤
        24 * (Real.log x) ^ 3 := by
    linarith [log_card_firstQuadPrimesLe_add_one_le hx hβ,
      three_add_three_mul_le_twenty_four_mul_cube hx]
  calc ‖(siftCountPrimes A (x ^ β) : ℂ) - (c : ℂ) * (siftCountPrimes B (x ^ β) : ℂ)‖
      ≤ Y + (2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ)) * Y := hmain
    _ = (1 + (2 + Real.log (((firstQuadPrimesLe (x ^ β)).card + 1 : ℕ) : ℝ))) * Y := by ring
    _ ≤ (24 * (Real.log x) ^ 3) * Y := mul_le_mul_of_nonneg_right hfac hY
    _ = 24 * Y * (Real.log x) ^ 3 := by ring

/-- Non-vacuity witness for `GaussianInt.siftCountPrimes`: sifting `{1 + i, 2 + i}` by primes of
norm at most `2` removes `1 + i` (`N = 2`) and preserves `2 + i` (`N = 5`), giving count `1`. -/
theorem siftCountPrimes_pair_witness :
    siftCountPrimes ({⟨1, 1⟩, ⟨2, 1⟩} : Finset GaussianInt) 2 = 1 := by
  rw [siftCountPrimes_eq_card_siftedFinset]
  have hp11 : Prime (⟨1, 1⟩ : GaussianInt) := isFirstQuadPrime_one_add_i.1
  have h21_mem : (⟨2, 1⟩ : GaussianInt) ∈ siftedFinset {⟨1, 1⟩, ⟨2, 1⟩} {p | Prime p} 2 := by
    rw [mem_siftedFinset]
    refine ⟨by simp, fun p _ hp hp2 hdvd ↦ ?_⟩
    have hnorm_dvd : p.norm ∣ (⟨2, 1⟩ : GaussianInt).norm := Zsqrtd.normMonoidHom.map_dvd hdvd
    have hp_pos : 0 < p.norm := GaussianInt.norm_pos.mpr hp.ne_zero
    have hp_ne_one : p.norm ≠ 1 :=
      fun h ↦ hp.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by decide) p).mp h)
    have hp_norm_le : p.norm ≤ 2 := by exact_mod_cast hp2
    have hp_eq2 : p.norm = 2 := by omega
    rw [hp_eq2] at hnorm_dvd; norm_num [Zsqrtd.norm_def] at hnorm_dvd
  have h11_notMem : (⟨1, 1⟩ : GaussianInt) ∉ siftedFinset {⟨1, 1⟩, ⟨2, 1⟩} {p | Prime p} 2 :=
    fun h ↦ (mem_siftedFinset.mp h).2 ⟨1, 1⟩ hp11 hp11 (by norm_num [Zsqrtd.norm_def]) dvd_rfl
  have heq : siftedFinset ({⟨1, 1⟩, ⟨2, 1⟩} : Finset GaussianInt) {p | Prime p} 2 = {⟨2, 1⟩} := by
    ext n; simp only [Finset.mem_singleton]
    refine ⟨fun hn ↦ ?_, fun h ↦ h ▸ h21_mem⟩
    rcases Finset.mem_insert.mp (siftedFinset_subset _ _ _ hn) with rfl | hn''
    · exact absurd hn h11_notMem
    · exact Finset.mem_singleton.mp hn''
  rw [heq, Finset.card_singleton]

/-- Sharpness counterexample at `x = 1`: at `x = 1`, `Real.log 1 = 0`, whereas
`siftCountPrimes {1} (1 ^ β) = 1` and `siftCountPrimes ∅ (1 ^ β) = 0`, showing the `2 ≤ x`
hypothesis in the $(\log x)^3$ Harman sieve bound cannot be lowered to `1 ≤ x`. -/
theorem not_abs_siftCountPrimes_sub_le_at_one (C Y c β : ℝ) :
    ¬ (|(siftCountPrimes ({1} : Finset GaussianInt) (1 ^ β) : ℝ) -
        c * (siftCountPrimes ∅ (1 ^ β) : ℝ)| ≤
      C * Y * (Real.log 1) ^ 3) := by
  have h1 : siftCountPrimes ({1} : Finset GaussianInt) (1 ^ β) = 1 := by
    rw [Real.one_rpow, siftCountPrimes_eq_card_siftedFinset,
      siftedFinset_eq_of_lt_two _ _ (by norm_num), Finset.card_singleton]
  rw [h1, siftCountPrimes_empty, Real.log_one]; norm_num

end GaussianInt
