module

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam

import PaperLib.NumberTheory.BoundedPrimeGaps.MaynardSimplexFive
import PaperLib.NumberTheory.BoundedPrimeGaps.PrimeCountingDistribution
import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.SelbergMatrix

/-!
# Unweighted Maynard Five-Tuple Progression Sieve under Distribution Level $40005 / 40006$

This module combines the discretized five-tuple Maynard simplex weight of
`PaperLib.NumberTheory.BoundedPrimeGaps.MaynardSimplexFive`, the Mertens geometric-window and
cross-coprime Selberg progression error bounds of
`PaperLib.NumberTheory.BoundedPrimeGaps.PrimeCountingDistribution`, and the multidimensional
Selberg quadratic-form diagonalizations of `PaperLib.NumberTheory.CongruentPrimes.SelbergMatrix`
to prove under standard Lean axioms that prime distribution level $\theta' = 40005 / 40006 < 1$
implies infinitely many two-prime clusters in every prime-admissible $5$-tuple:

* **Concrete prime-quintuplet witnesses (`Nat.card_prime_quintuplet_at_five`,
  `Nat.card_prime_quintuplet_at_eleven`)**: at $n = 5$ and $n = 11$, all five shifts of the narrow
  admissible tuple $\{0, 2, 6, 8, 12\}$ are prime ($\{5, 7, 11, 13, 17\}$ and
  $\{11, 13, 17, 19, 23\}$).
* **Conditional five-tuple prime clusters at fixed level $\theta' = 40005 / 40006$
  (`Nat.prime_clusters_five_of_hasPrimeDistributionLevel`)**: every prime-admissible $5$-tuple $H$
  produces $n \ge N$ with at least two primes in $n + H$.

## Main declarations

* `Nat.card_prime_quintuplet_at_five`, `Nat.card_prime_quintuplet_at_eleven`: explicit prime
  quintuplet evaluations for $\{0, 2, 6, 8, 12\}$.
* `Nat.prime_clusters_five_of_hasPrimeDistributionLevel`: five-tuple prime clusters from
  `Nat.HasPrimeDistributionLevel (40005 / 40006)`.
-/

public section

namespace Nat

/-! ### 1. Concrete Prime-Quintuplet Witnesses and Unweighted Sieve Window Bounds -/

/-- Concrete prime-quintuplet witness: at $n = 5$, all five elements of
$5 + \{0, 2, 6, 8, 12\} = \{5, 7, 11, 13, 17\}$ are prime. -/
theorem card_prime_quintuplet_at_five :
    (({0, 2, 6, 8, 12} : Finset ℕ).filter (fun h ↦ Nat.Prime (5 + h))).card = 5 := by
  decide

/-- Concrete prime-quintuplet witness: at $n = 11$, all five elements of
$11 + \{0, 2, 6, 8, 12\} = \{11, 13, 17, 19, 23\}$ are prime. -/
theorem card_prime_quintuplet_at_eleven :
    (({0, 2, 6, 8, 12} : Finset ℕ).filter (fun h ↦ Nat.Prime (11 + h))).card = 5 := by
  decide

private lemma nat_coprime_prod_right {ι : Type*} (s : Finset ι) (f : ι → ℕ) {a : ℕ}
    (h : ∀ b ∈ s, a.Coprime (f b)) : a.Coprime (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x t)).mul_right
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma pairwise_coprime_of_squarefree_univ_prod {d : ℕ} {v : Fin d → ℕ}
    (hsq : Squarefree (∏ i, v i)) : Pairwise fun i j ↦ (v i).Coprime (v j) := fun i j hij ↦
  Nat.coprime_of_dvd fun p hp hpi hpj ↦ by
    have hdvd_pair : v i * v j ∣ ∏ l, v l := by
      simpa [Finset.prod_pair hij] using
        Finset.prod_dvd_prod_of_subset ({i, j} : Finset (Fin d)) Finset.univ v
          (Finset.subset_univ _)
    exact hp.not_isUnit (hsq p ((mul_dvd_mul hpi hpj).trans hdvd_pair))

private def geomApWindow (A_win B_win W ν₀ : ℕ) : Finset ℕ :=
  (Finset.Ico A_win B_win).filter (fun n ↦ n ≡ ν₀ [MOD W])

private noncomputable def fiveSieveWeight (W R : ℕ) (y : (Fin 5 → ℕ) → ℝ)
    (h : Fin 5 → ℕ) (n : ℕ) : ℝ :=
  (∑ v ∈ selbergSupportFinset 5 W R,
    if ∀ i : Fin 5, v i ∣ (n + h i) then selbergTupleLambda W R y v else 0) ^ 2

private lemma pos_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : 1 ≤ v i := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  exact Nat.pos_of_ne_zero
    (hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i))).ne_zero

private lemma coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : (v i).Coprime W :=
  (mem_selbergSupportFinset_iff.mp hv).2.2.coprime_dvd_left
    (Finset.dvd_prod_of_mem v (Finset.mem_univ i))

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i₁ i₂ ↦ (f i₁).Coprime (f i₂)) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcop_a : (f a).Coprime (∏ b ∈ t, f b) :=
      nat_coprime_prod_right t f fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop_a, Finset.prod_insert ha,
      ih (hcop.mono (Finset.subset_insert a t))]

private lemma totient_mul_prod_lcm_of_crossCoprime {W R : ℕ}
    {v₁' v₂' : Fin 4 → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset 4 W R)
    (hv₂' : v₂' ∈ selbergSupportFinset 4 W R)
    (hcross : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i)).totient =
      W.totient * ∏ i : Fin 4, (Nat.lcm (v₁' i) (v₂' i)).totient := by
  let m : Fin 4 → ℕ := fun i ↦ Nat.lcm (v₁' i) (v₂' i)
  have hm_cop_W : ∀ i : Fin 4, W.Coprime (m i) := fun i ↦
    (((coprime_of_mem_selbergSupportFinset hv₁' i).mul_left
      (coprime_of_mem_selbergSupportFinset hv₂' i)).coprime_dvd_left
      (Nat.lcm_dvd_mul (v₁' i) (v₂' i))).symm
  have hW_prod : W.Coprime (∏ i : Fin 4, m i) := nat_coprime_prod_right Finset.univ m fun i _ ↦
    hm_cop_W i
  have hm_pair : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).Pairwise
      fun i₁ i₂ ↦ (m i₁).Coprime (m i₂) := fun i₁ _ i₂ _ hne ↦ by
    have hc1 := pairwise_coprime_of_squarefree_univ_prod (mem_selbergSupportFinset_iff.mp hv₁').2.1
      hne
    have hc2 := pairwise_coprime_of_squarefree_univ_prod (mem_selbergSupportFinset_iff.mp hv₂').2.1
      hne
    have hmul : (v₁' i₁ * v₂' i₁).Coprime (v₁' i₂ * v₂' i₂) :=
      (hc1.mul_right (hcross i₁ i₂ hne)).mul_left (((hcross i₂ i₁ hne.symm).symm).mul_right hc2)
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  rw [Nat.totient_mul hW_prod, totient_finset_prod_of_pairwise_coprime Finset.univ m hm_pair]

private lemma sum_fiveSieveWeight_le {A_win B_win B₀ W R ν₀ : ℕ} (hW : 1 ≤ W)
    (hAB : A_win ≤ B_win) (hR1 : 1 ≤ R)
    {h : Fin 5 → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {y : (Fin 5 → ℕ) → ℝ} (hy_abs : ∀ r, |y r| ≤ 1) :
    (∑ n ∈ geomApWindow A_win B_win W ν₀, fiveSieveWeight W R y h n) ≤
      (((B_win - A_win : ℕ) : ℝ) / (W : ℝ)) *
        (∑ v₁ ∈ selbergSupportFinset 5 W R,
          ∑ v₂ ∈ selbergSupportFinset 5 W R,
            if ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
              selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
                ∏ i : Fin 5, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
            else 0) +
      2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10) ^ 2 := by
  set S_sup := selbergSupportFinset 5 W R
  have hexp : (∑ n ∈ geomApWindow A_win B_win W ν₀, fiveSieveWeight W R y h n) =
      ∑ v₁ ∈ S_sup, ∑ v₂ ∈ S_sup,
        selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ *
          ((((geomApWindow A_win B_win W ν₀).filter
            (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i))).card : ℕ) : ℝ) := by
    have hpt : ∀ n : ℕ, fiveSieveWeight W R y h n =
        ∑ v₁ ∈ S_sup, ∑ v₂ ∈ S_sup,
          if ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i) then
            selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂
          else 0 := fun n ↦ by
      unfold fiveSieveWeight; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
      by_cases h1 : ∀ i, v₁ i ∣ (n + h i) <;>
        by_cases h2 : ∀ i, v₂ i ∣ (n + h i) <;> simp [forall_and, h1, h2]
    simp_rw [hpt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp]
  have hterm_le : ∀ v₁ ∈ S_sup, ∀ v₂ ∈ S_sup,
      selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ *
        ((((geomApWindow A_win B_win W ν₀).filter
          (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i))).card : ℕ) : ℝ) ≤
      (((B_win - A_win : ℕ) : ℝ) / (W : ℝ)) *
        (if ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin 5, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) +
      2 * (|selbergTupleLambda W R y v₁| * |selbergTupleLambda W R y v₂|) :=
    fun v₁ hv₁ v₂ hv₂ ↦ by
      set lam₁ := selbergTupleLambda W R y v₁
      set lam₂ := selbergTupleLambda W R y v₂
      by_cases hcross : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
      · obtain ⟨c, _, hc_iff, _⟩ :=
          exists_crossCoprime_crt_residue (ν₀ := ν₀) hW h_inj h_lt hW_primes hv₁ hv₂ hcross
        set M := ∏ i : Fin 5, Nat.lcm (v₁ i) (v₂ i)
        have hM_pos : 1 ≤ M := Finset.prod_pos fun i _ ↦
          Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁ i)
            (pos_of_mem_selbergSupportFinset hv₂ i)
        have hfilt_eq : (geomApWindow A_win B_win W ν₀).filter
            (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) =
            (Finset.Ico A_win B_win).filter (fun n ↦ n ≡ c [MOD W * M]) := by
          ext n; simp only [geomApWindow, Finset.mem_filter, and_assoc]
          exact and_congr_right fun _ ↦ hc_iff n
        rw [hfilt_eq, ite_eq_left hcross]
        set cnt : ℝ :=
          ((((Finset.Ico A_win B_win).filter (fun n ↦ n ≡ c [MOD W * M])).card : ℕ) : ℝ)
        have habs := abs_card_Ico_modEq_sub_le A_win B_win c (Nat.mul_pos hW hM_pos) hAB
        have hlen : ((B_win - A_win : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) =
            (((B_win - A_win : ℕ) : ℝ) / (W : ℝ)) / (M : ℝ) := by push_cast; ring
        rw [hlen] at habs
        set δ_c : ℝ := cnt - (((B_win - A_win : ℕ) : ℝ) / (W : ℝ)) / (M : ℝ)
        have hcnt_eq : cnt = (((B_win - A_win : ℕ) : ℝ) / (W : ℝ)) / (M : ℝ) + δ_c := by
          dsimp [δ_c]; ring
        have hM_cast : (M : ℝ) = ∏ i : Fin 5, (Nat.lcm (v₁ i) (v₂ i) : ℝ) := by
          dsimp [M]; push_cast; rfl
        have hprod_err : lam₁ * lam₂ * δ_c ≤ 2 * (|lam₁| * |lam₂|) := by
          calc lam₁ * lam₂ * δ_c ≤ |lam₁ * lam₂ * δ_c| := le_abs_self _
            _ = (|lam₁| * |lam₂|) * |δ_c| := by rw [abs_mul, abs_mul]
            _ ≤ (|lam₁| * |lam₂|) * 2 := mul_le_mul_of_nonneg_left habs (by positivity)
            _ = 2 * (|lam₁| * |lam₂|) := mul_comm _ _
        have hmain_eq : lam₁ * lam₂ * ((((B_win - A_win : ℕ) : ℝ) / (W : ℝ)) / (M : ℝ)) =
            (((B_win - A_win : ℕ) : ℝ) / (W : ℝ)) *
              (lam₁ * lam₂ / ∏ i : Fin 5, (Nat.lcm (v₁ i) (v₂ i) : ℝ)) := by
          rw [hM_cast]; ring
        change lam₁ * lam₂ * cnt ≤ _
        rw [hcnt_eq, mul_add, hmain_eq]; linarith
      · have hemp : (geomApWindow A_win B_win W ν₀).filter
            (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_dvd⟩
          exact not_exists_modEq_dvd_of_not_crossCoprime h_inj h_lt hW_primes hv₁ hv₂ hcross
            ⟨n, (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
        rw [hemp, ite_eq_right hcross]; simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
        positivity
  have hpair_sum := Finset.sum_le_sum fun v₁ hv₁ ↦ Finset.sum_le_sum fun v₂ hv₂ ↦
    hterm_le v₁ hv₁ v₂ hv₂
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hpair_sum
  refine hpair_sum.trans (_root_.add_le_add le_rfl ?_)
  rw [← sq]
  have hsum_lam : (∑ v ∈ S_sup, |selbergTupleLambda W R y v|) ≤
      (R : ℝ) * (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10 := by
    calc ∑ v ∈ S_sup, |selbergTupleLambda W R y v|
        ≤ ∑ _v ∈ S_sup, (4 * (1 + Real.log (R : ℝ))) ^ 10 :=
          Finset.sum_le_sum fun v _ ↦ abs_selbergTupleLambda_le (by decide) hR1 hy_abs v
      _ = (S_sup.card : ℝ) * (4 * (1 + Real.log (R : ℝ))) ^ 10 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10 :=
          mul_le_mul_of_nonneg_right (card_selbergSupportFinset_le 5 W hR1)
            (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) 10)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_lam 2) zero_le_two

private lemma card_Ico_succ_modEq_prime_eq_primeCountingMod_sub {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (c q' h₀ : ℕ) :
    ((((Finset.Ico (K₁ + 1) (K₂ + 1)).filter
      (fun n ↦ n ≡ c [MOD q'] ∧ (n + h₀).Prime)).card : ℕ) : ℝ) =
      (Nat.primeCountingMod ((K₂ + h₀ : ℕ) : ℝ) q' ((c + h₀ : ℕ) : ℤ) : ℝ) -
        (Nat.primeCountingMod ((K₁ + h₀ : ℕ) : ℝ) q' ((c + h₀ : ℕ) : ℤ) : ℝ) := by
  let S (X : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ ((c + h₀ : ℕ) : ℤ) [ZMOD (q' : ℤ)])
  have hsub : S (K₁ + h₀) ⊆ S (K₂ + h₀) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨h1, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hpr⟩
  have himg : ((Finset.Ico (K₁ + 1) (K₂ + 1)).filter
      (fun n ↦ n ≡ c [MOD q'] ∧ (n + h₀).Prime)).image (· + h₀) =
      S (K₂ + h₀) \ S (K₁ + h₀) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff,
      Finset.mem_Icc, S]
    constructor
    · rintro ⟨n, ⟨⟨hn1, hn2⟩, hn_mod, hn_pr⟩, rfl⟩
      have hzmod : ((n + h₀ : ℕ) : ℤ) ≡ ((c + h₀ : ℕ) : ℤ) [ZMOD (q' : ℤ)] :=
        Int.natCast_modEq_iff.mpr (hn_mod.add_right h₀)
      exact ⟨⟨⟨by omega, by omega⟩, hn_pr, hzmod⟩, fun hmem ↦ by omega⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, hpr, hzmod⟩, hnot⟩
      have hgt : K₁ + h₀ < p := by
        by_contra hle
        exact hnot ⟨⟨hp1, by omega⟩, hpr, hzmod⟩
      refine ⟨p - h₀, ⟨⟨by omega, by omega⟩, ?_, ?_⟩, by omega⟩
      · have hsum_eq : (p - h₀) + h₀ = p := by omega
        have hz' : (((p - h₀) + h₀ : ℕ) : ℤ) ≡ ((c + h₀ : ℕ) : ℤ) [ZMOD (q' : ℤ)] := by
          rwa [hsum_eq]
        push_cast at hz'
        exact Int.natCast_modEq_iff.mp (Int.ModEq.add_right_cancel' (h₀ : ℤ) hz')
      · rwa [show (p - h₀) + h₀ = p by omega]
  have hcard_img : (((Finset.Ico (K₁ + 1) (K₂ + 1)).filter
      (fun n ↦ n ≡ c [MOD q'] ∧ (n + h₀).Prime)).card) =
      (S (K₂ + h₀) \ S (K₁ + h₀)).card := by
    rw [← himg]
    exact (Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)).symm
  have hcard_add := Finset.card_sdiff_add_card_eq_card hsub
  have hS_eq : ∀ X : ℕ, (S X).card = Nat.primeCountingMod (X : ℝ) q' ((c + h₀ : ℕ) : ℤ) :=
    fun X ↦ by rw [Nat.primeCountingMod_def, Nat.floor_natCast]
  rw [hcard_img]
  rw [hS_eq (K₂ + h₀), hS_eq (K₁ + h₀)] at hcard_add
  have hcast : (((S (K₂ + h₀) \ S (K₁ + h₀)).card : ℕ) : ℝ) +
      (Nat.primeCountingMod ((K₁ + h₀ : ℕ) : ℝ) q' ((c + h₀ : ℕ) : ℤ) : ℝ) =
      (Nat.primeCountingMod ((K₂ + h₀ : ℕ) : ℝ) q' ((c + h₀ : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hcard_add
  linarith only [hcast]

private lemma primeCounting_add_sub_ge (K₁ K₂ h₀ : ℕ) :
    (Nat.primeCounting K₂ : ℝ) - (Nat.primeCounting K₁ : ℝ) - (h₀ : ℝ) ≤
      (Nat.primeCounting (K₂ + h₀) : ℝ) - (Nat.primeCounting (K₁ + h₀) : ℝ) := by
  have hmono : Nat.primeCounting K₂ ≤ Nat.primeCounting (K₂ + h₀) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.le_add_right K₂ h₀),
        (Nat.mem_primesLE.mp hp).2⟩
  have hlip : Nat.primeCounting (K₁ + h₀) ≤ Nat.primeCounting K₁ + h₀ := by
    have hsub_K : Nat.primesLE K₁ ⊆ Nat.primesLE (K₁ + h₀) := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.le_add_right K₁ h₀),
        (Nat.mem_primesLE.mp hp).2⟩
    have hsdiff_sub : Nat.primesLE (K₁ + h₀) \ Nat.primesLE K₁ ⊆ Finset.Ioc K₁ (K₁ + h₀) :=
      fun p hp ↦ by
        rcases Finset.mem_sdiff.mp hp with ⟨hp_in, hp_not⟩
        rcases Nat.mem_primesLE.mp hp_in with ⟨hle, hpr⟩
        have hgt : ¬ p ≤ K₁ := fun h ↦ hp_not (Nat.mem_primesLE.mpr ⟨h, hpr⟩)
        exact Finset.mem_Ioc.mpr ⟨by omega, hle⟩
    have hadd := Finset.card_sdiff_add_card_eq_card hsub_K
    have hd_le : (Nat.primesLE (K₁ + h₀) \ Nat.primesLE K₁).card ≤ h₀ :=
      (Finset.card_le_card hsdiff_sub).trans_eq (by simp)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hadd
    omega
  have hm_cast : (Nat.primeCounting K₂ : ℝ) ≤ (Nat.primeCounting (K₂ + h₀) : ℝ) := by
    exact_mod_cast hmono
  have hl_cast : (Nat.primeCounting (K₁ + h₀) : ℝ) ≤ (Nat.primeCounting K₁ : ℝ) + (h₀ : ℝ) := by
    exact_mod_cast hlip
  linarith

private lemma sum_prime_fiveSieveWeight_coord_ge {K₁ K₂ B₀ W R ν₀ : ℕ}
    (hW : 1 ≤ W) (hK : K₁ ≤ K₂) (hR1 : 1 ≤ R) (hRK : R ≤ K₁ + 1)
    {h : Fin 5 → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hν_cop : ∀ i, (ν₀ + h i).Coprime W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {y : (Fin 5 → ℕ) → ℝ} (hy_abs : ∀ r, |y r| ≤ 1) (j : Fin 5) :
    let x₁ : ℝ := ((K₁ + h j : ℕ) : ℝ)
    let x₂ : ℝ := ((K₂ + h j : ℕ) : ℝ)
    let Δπ : ℝ := (Nat.primeCounting (K₂ + h j) : ℝ) - (Nat.primeCounting (K₁ + h j) : ℝ)
    let Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ 20
    (Δπ / (W.totient : ℝ)) *
      (∑ v₁' ∈ selbergSupportFinset 4 W R,
        ∑ v₂' ∈ selbergSupportFinset 4 W R,
          if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            selbergTupleLambda W R y (j.insertNth 1 v₁') *
              selbergTupleLambda W R y (j.insertNth 1 v₂') /
              ∏ i : Fin 4, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0) -
      Λ_sq *
        ((∑ v₁' ∈ selbergSupportFinset 4 W R,
          ∑ v₂' ∈ selbergSupportFinset 4 W R,
            if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.maxPrimeCountingModError x₂ (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i))
            else 0) +
         (∑ v₁' ∈ selbergSupportFinset 4 W R,
          ∑ v₂' ∈ selbergSupportFinset 4 W R,
            if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.maxPrimeCountingModError x₁ (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i))
            else 0)) ≤
      ∑ n ∈ (geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime),
        fiveSieveWeight W R y h n := by
  intro x₁ x₂ Δπ Λ_sq
  set P_j := (geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime)
  set S_4 := selbergSupportFinset 4 W R
  have hexp : (∑ n ∈ P_j, fiveSieveWeight W R y h n) =
      ∑ v₁' ∈ S_4, ∑ v₂' ∈ S_4,
        selbergTupleLambda W R y (j.insertNth 1 v₁') *
          selbergTupleLambda W R y (j.insertNth 1 v₂') *
          ((((geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime ∧
            ∀ i : Fin 4, v₁' i ∣ (n + h (j.succAbove i)) ∧
              v₂' i ∣ (n + h (j.succAbove i)))).card : ℕ) : ℝ) := by
    have hpt : ∀ n ∈ P_j, fiveSieveWeight W R y h n =
        ∑ v₁' ∈ S_4, ∑ v₂' ∈ S_4,
          if ∀ i : Fin 4, v₁' i ∣ (n + h (j.succAbove i)) ∧
              v₂' i ∣ (n + h (j.succAbove i)) then
            selbergTupleLambda W R y (j.insertNth 1 v₁') *
              selbergTupleLambda W R y (j.insertNth 1 v₂')
          else 0 := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_pr⟩
      have hKn : K₁ + 1 ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_I).1).1
      have hred := sum_selbergTupleLambda_of_prime (W := W) (R := R) y j
        (n := fun l ↦ n + h l) (fun l ↦ by omega) hn_pr (by omega)
      unfold fiveSieveWeight
      rw [hred, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v₁' _ ↦ Finset.sum_congr rfl fun v₂' _ ↦ ?_
      by_cases h1 : ∀ i : Fin 4, v₁' i ∣ (n + h (j.succAbove i)) <;>
        by_cases h2 : ∀ i : Fin 4, v₂' i ∣ (n + h (j.succAbove i)) <;> simp [forall_and, h1, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
    have hflt : P_j.filter (fun n ↦ ∀ i : Fin 4,
        v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) =
        (geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime ∧ ∀ i : Fin 4,
          v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) := by
      dsimp [P_j]; rw [Finset.filter_filter]
    rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp]
  let h' : Fin 4 → ℕ := fun i ↦ h (j.succAbove i)
  have hh'_inj : Function.Injective h' := h_inj.comp j.succAbove_right_injective
  have hh'_lt : ∀ i : Fin 4, h' i < B₀ := fun i ↦ h_lt (j.succAbove i)
  have hterm_ge : ∀ v₁' ∈ S_4, ∀ v₂' ∈ S_4,
      (Δπ / (W.totient : ℝ)) *
        (if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          selbergTupleLambda W R y (j.insertNth 1 v₁') *
            selbergTupleLambda W R y (j.insertNth 1 v₂') /
            ∏ i : Fin 4, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
        else 0) -
      Λ_sq *
        ((if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.maxPrimeCountingModError x₂ (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i)) else 0) +
         (if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.maxPrimeCountingModError x₁ (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i)) else 0)) ≤
      selbergTupleLambda W R y (j.insertNth 1 v₁') *
        selbergTupleLambda W R y (j.insertNth 1 v₂') *
        ((((geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime ∧
          ∀ i : Fin 4, v₁' i ∣ (n + h (j.succAbove i)) ∧
            v₂' i ∣ (n + h (j.succAbove i)))).card : ℕ) : ℝ) := fun v₁' hv₁' v₂' hv₂' ↦ by
    set lam₁' := selbergTupleLambda W R y (j.insertNth 1 v₁')
    set lam₂' := selbergTupleLambda W R y (j.insertNth 1 v₂')
    set q' := W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i)
    by_cases hcross : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)
    · obtain ⟨c, _, hc_iff, hc_ext⟩ :=
        exists_crossCoprime_crt_residue (ν₀ := ν₀) hW hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
      have hq'_pos : 1 ≤ q' := Nat.mul_pos hW (Finset.prod_pos fun i _ ↦
        Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁' i)
          (pos_of_mem_selbergSupportFinset hv₂' i))
      have hiscop : IsCoprime ((c + h j : ℕ) : ℤ) (q' : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr
          (hc_ext (h_lt j) (fun i heq ↦ (Fin.succAbove_ne j i).symm (h_inj heq)) (hν_cop j))
      have hdom_eq : (geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime ∧
          ∀ i : Fin 4, v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) =
          (Finset.Ico (K₁ + 1) (K₂ + 1)).filter (fun n ↦ n ≡ c [MOD q'] ∧ (n + h j).Prime) := by
        ext n; simp only [geomApWindow, Finset.mem_filter]
        exact ⟨fun ⟨⟨hn_Ico, hn_W⟩, hn_pr, hn_dvd⟩ ↦ ⟨hn_Ico, (hc_iff n).mp ⟨hn_W, hn_dvd⟩, hn_pr⟩,
          fun ⟨hn_Ico, hn_c, hn_pr⟩ ↦
            let ⟨hn_W, hn_dvd⟩ := (hc_iff n).mpr hn_c
            ⟨⟨hn_Ico, hn_W⟩, hn_pr, hn_dvd⟩⟩
      rw [hdom_eq, card_Ico_succ_modEq_prime_eq_primeCountingMod_sub hK c q' (h j),
        ite_eq_left hcross, ite_eq_left hcross, ite_eq_left hcross]
      set T_diff := (Nat.primeCountingMod x₂ q' ((c + h j : ℕ) : ℤ) : ℝ) -
        (Nat.primeCountingMod x₁ q' ((c + h j : ℕ) : ℤ) : ℝ)
      have herr₂ := Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x₂ hq'_pos hiscop
      have herr₁ := Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x₁ hq'_pos hiscop
      rw [show ⌊x₂⌋₊ = K₂ + h j by dsimp [x₂]; exact Nat.floor_natCast _] at herr₂
      rw [show ⌊x₁⌋₊ = K₁ + h j by dsimp [x₁]; exact Nat.floor_natCast _] at herr₁
      set δ_π : ℝ := T_diff - Δπ / (q'.totient : ℝ)
      have hδ_abs : |δ_π| ≤
          Nat.maxPrimeCountingModError x₂ q' + Nat.maxPrimeCountingModError x₁ q' := by
        have hsplit : δ_π =
            ((Nat.primeCountingMod x₂ q' ((c + h j : ℕ) : ℤ) : ℝ) -
              (Nat.primeCounting (K₂ + h j) : ℝ) / (q'.totient : ℝ)) -
            ((Nat.primeCountingMod x₁ q' ((c + h j : ℕ) : ℤ) : ℝ) -
              (Nat.primeCounting (K₁ + h j) : ℝ) / (q'.totient : ℝ)) := by
          dsimp [δ_π, T_diff, Δπ]; ring
        rw [hsplit]; exact (abs_sub _ _).trans (_root_.add_le_add herr₂ herr₁)
      have hlam₁_abs : |lam₁'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ 10 :=
        abs_selbergTupleLambda_le (by decide) hR1 hy_abs _
      have hlam₂_abs : |lam₂'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ 10 :=
        abs_selbergTupleLambda_le (by decide) hR1 hy_abs _
      have hlam_prod_le : |lam₁' * lam₂'| ≤ Λ_sq := by
        rw [abs_mul]
        calc |lam₁'| * |lam₂'|
            ≤ (4 * (1 + Real.log (R : ℝ))) ^ 10 * (4 * (1 + Real.log (R : ℝ))) ^ 10 :=
              mul_le_mul hlam₁_abs hlam₂_abs (abs_nonneg _)
                (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) 10)
          _ = Λ_sq := by dsimp [Λ_sq]; ring
      have habs_mul : |lam₁' * lam₂' * δ_π| ≤
          Λ_sq * (Nat.maxPrimeCountingModError x₂ q' + Nat.maxPrimeCountingModError x₁ q') := by
        rw [abs_mul]
        exact mul_le_mul hlam_prod_le hδ_abs (abs_nonneg _)
          (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) 20)
      have htot_eq : (q'.totient : ℝ) =
          (W.totient : ℝ) * ∏ i : Fin 4, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ) := by
        have hnat := totient_mul_prod_lcm_of_crossCoprime hv₁' hv₂' hcross
        dsimp [q']; rw [hnat, Nat.cast_mul, Nat.cast_prod]
      have hRHS : lam₁' * lam₂' * T_diff =
          (Δπ / (W.totient : ℝ)) *
            (lam₁' * lam₂' / ∏ i : Fin 4, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) +
            lam₁' * lam₂' * δ_π := by
        have hT_eq : T_diff = Δπ / (q'.totient : ℝ) + δ_π := by dsimp [δ_π]; ring
        rw [hT_eq, mul_add, htot_eq]; ring
      change _ ≤ lam₁' * lam₂' * T_diff
      rw [hRHS]; linarith [neg_abs_le (lam₁' * lam₂' * δ_π)]
    · have hemp : (geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime ∧
          ∀ i : Fin 4, v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_I, _, hn_dvd⟩
        exact not_exists_modEq_dvd_of_not_crossCoprime hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
          ⟨n, (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
      rw [hemp, ite_eq_right hcross, ite_eq_right hcross, ite_eq_right hcross]; simp
  have hpt_sum := Finset.sum_le_sum fun v₁' hv₁' ↦ Finset.sum_le_sum fun v₂' hv₂' ↦
    hterm_ge v₁' hv₁' v₂' hv₂'
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hpt_sum
  exact hpt_sum

/-! ### 2. Five-Tuple Prime Clusters under `HasPrimeDistributionLevel (40005 / 40006)` -/

private lemma le_of_mem_geomApWindow {A_win B_win W ν₀ n : ℕ}
    (hn : n ∈ geomApWindow A_win B_win W ν₀) : A_win ≤ n :=
  (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1

private lemma fiveSieveWeight_nonneg (W R : ℕ) (y : (Fin 5 → ℕ) → ℝ) (h : Fin 5 → ℕ) (n : ℕ) :
    0 ≤ fiveSieveWeight W R y h n :=
  sq_nonneg _

private lemma sum_coord_prime_eq_sum_card_filter (A_win B_win W R ν₀ : ℕ)
    {H : Finset ℕ} {h : Fin 5 → ℕ} (h_inj : Function.Injective h)
    (h_img : Finset.univ.image h = H) (y : (Fin 5 → ℕ) → ℝ) :
    (∑ j : Fin 5, ∑ n ∈ (geomApWindow A_win B_win W ν₀).filter (fun n ↦ (n + h j).Prime),
      fiveSieveWeight W R y h n) =
      ∑ n ∈ geomApWindow A_win B_win W ν₀,
        (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) * fiveSieveWeight W R y h n := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have himg_filt : (Finset.univ.filter (fun j : Fin 5 ↦ (n + h j).Prime)).image h =
      H.filter (fun x ↦ (n + x).Prime) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hpr, rfl⟩
      exact ⟨h_img ▸ Finset.mem_image_of_mem h (Finset.mem_univ j), hpr⟩
    · rintro ⟨hxH, hpr⟩
      rw [← h_img] at hxH
      rcases Finset.mem_image.mp hxH with ⟨j, _, rfl⟩
      exact ⟨j, hpr, rfl⟩
  rw [← himg_filt, Finset.card_image_of_injective _ h_inj]

attribute [irreducible] geomApWindow fiveSieveWeight

private lemma s1_rem_le_of_log_bound {W R : ℕ} {X c_D L : ℝ}
    (hW_pos : 0 < (W : ℝ)) (hX_pos : 0 < X) (hcD_pos : 0 < c_D)
    (hlogX_100 : 100 ≤ Real.log X) (hL_ge1 : 1 ≤ L)
    (hR_le_Xr : (R : ℝ) ≤ X ^ (10001 / 20003 : ℝ))
    (hlogR_hi : Real.log (R : ℝ) ≤ (10001 / 20003 : ℝ) * Real.log X)
    (hL₅ : 620093 * Real.log
      (1000000 * (W : ℝ) * (2 * (4 : ℝ) ^ 20 * (2 : ℝ) ^ 30 * (620093 : ℝ) ^ 30) /
        ((1 / 200000 : ℝ) * c_D) + 2) ≤ Real.log X) :
    2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10) ^ 2 ≤
      (1 / 1000000 : ℝ) * (((1 / 200000 : ℝ) * X / (W : ℝ)) * (c_D * L ^ 5)) := by
  set δ : ℝ := 1 / 200000
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_100]
  have h4_20_pos : 0 < (4 : ℝ) ^ 20 := pow_pos (by norm_num) 20
  have h2_30_pos : 0 < (2 : ℝ) ^ 30 := pow_pos (by norm_num) 30
  have h62_30_pos : 0 < (620093 : ℝ) ^ 30 := pow_pos (by norm_num) 30
  let C_bd : ℝ := 2 * (4 : ℝ) ^ 20 * (2 : ℝ) ^ 30 * (620093 : ℝ) ^ 30
  have hC_bd_pos : 0 < C_bd := by dsimp [C_bd]; positivity
  have h1_logR : 1 + Real.log (R : ℝ) ≤ 2 * Real.log X := by linarith only [hlogR_hi, hlogX_100]
  have hbase1 : (R : ℝ) * (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10 ≤
      (4 : ℝ) ^ 10 * (2 : ℝ) ^ 15 * X ^ (10001 / 20003 : ℝ) * (Real.log X) ^ 15 := by
    have h15 : (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10 =
        (4 : ℝ) ^ 10 * (1 + Real.log (R : ℝ)) ^ 15 := by ring
    rw [mul_assoc, h15]
    have hp15 : (1 + Real.log (R : ℝ)) ^ 15 ≤ (2 * Real.log X) ^ 15 :=
      pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity) h1_logR 15
    calc (R : ℝ) * ((4 : ℝ) ^ 10 * (1 + Real.log (R : ℝ)) ^ 15)
        ≤ X ^ (10001 / 20003 : ℝ) * ((4 : ℝ) ^ 10 * (2 * Real.log X) ^ 15) :=
          mul_le_mul hR_le_Xr (mul_le_mul_of_nonneg_left hp15 (by positivity))
            (by have := Real.log_natCast_nonneg R; positivity) (by positivity)
      _ = (4 : ℝ) ^ 10 * (2 : ℝ) ^ 15 * X ^ (10001 / 20003 : ℝ) * (Real.log X) ^ 15 := by
          rw [mul_pow]; ring
  have hlog_rpow : Real.log X ≤ 620093 * X ^ (1 / 620093 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 620093 : ℝ))
    rw [Real.log_rpow hX_pos] at h; linarith only [h]
  have hlog30 : (Real.log X) ^ 30 ≤ (620093 : ℝ) ^ 30 * X ^ (30 / 620093 : ℝ) := by
    calc (Real.log X) ^ 30 ≤ (620093 * X ^ (1 / 620093 : ℝ)) ^ 30 :=
          pow_le_pow_left₀ hlogX_pos.le hlog_rpow 30
      _ = (620093 : ℝ) ^ 30 * (X ^ (1 / 620093 : ℝ)) ^ 30 := mul_pow _ _ 30
      _ = (620093 : ℝ) ^ 30 * X ^ (30 / 620093 : ℝ) := by
          rw [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_pos.le]; norm_num
  have hX_alpha : 1000000 * (W : ℝ) * C_bd / (δ * c_D) ≤ X ^ (1 / 620093 : ℝ) := by
    have h1 : Real.log (1000000 * (W : ℝ) * C_bd / (δ * c_D) + 2) ≤
        Real.log (X ^ (1 / 620093 : ℝ)) := by
      rw [Real.log_rpow hX_pos]
      change 620093 * Real.log (1000000 * (W : ℝ) * C_bd / (δ * c_D) + 2) ≤ Real.log X at hL₅
      linarith only [hL₅]
    have h2 := (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp h1
    linarith only [h2]
  have hC_X : C_bd * X ^ (620092 / 620093 : ℝ) ≤
      (1 / 1000000 : ℝ) * ((δ * X / (W : ℝ)) * c_D) := by
    have hδcD_pos : 0 < δ * c_D := by positivity
    have hm := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hδcD_pos).mp hX_alpha)
      (Real.rpow_pos_of_pos hX_pos (620092 / 620093 : ℝ)).le
    have hrp : (X ^ (1 / 620093 : ℝ) * (δ * c_D)) * X ^ (620092 / 620093 : ℝ) =
        δ * c_D * X := by
      calc (X ^ (1 / 620093 : ℝ) * (δ * c_D)) * X ^ (620092 / 620093 : ℝ)
          = δ * c_D * (X ^ (1 / 620093 : ℝ) * X ^ (620092 / 620093 : ℝ)) := by ring
        _ = δ * c_D * X ^ ((1 / 620093 : ℝ) + (620092 / 620093 : ℝ)) := by
            rw [← Real.rpow_add hX_pos]
        _ = δ * c_D * X := by norm_num
    rw [hrp] at hm
    rw [show (1 / 1000000 : ℝ) * ((δ * X / (W : ℝ)) * c_D) =
      ((1 / 1000000 : ℝ) * (δ * c_D * X)) / (W : ℝ) by ring, le_div_iff₀ hW_pos]
    calc C_bd * X ^ (620092 / 620093 : ℝ) * (W : ℝ)
        = (1 / 1000000 : ℝ) * (1000000 * (W : ℝ) * C_bd * X ^ (620092 / 620093 : ℝ)) := by ring
      _ ≤ (1 / 1000000 : ℝ) * (δ * c_D * X) := mul_le_mul_of_nonneg_left hm (by norm_num)
  have hL5_ge1 : 1 ≤ L ^ 5 := one_le_pow₀ hL_ge1
  calc 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10) ^ 2
      ≤ 2 * ((4 : ℝ) ^ 10 * (2 : ℝ) ^ 15 * X ^ (10001 / 20003 : ℝ) * (Real.log X) ^ 15) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity) hbase1 2)
          zero_le_two
    _ = 2 * (4 : ℝ) ^ 20 * (2 : ℝ) ^ 30 * X ^ (20002 / 20003 : ℝ) * (Real.log X) ^ 30 := by
        have hX2 : (X ^ (10001 / 20003 : ℝ)) ^ 2 = X ^ (20002 / 20003 : ℝ) := by
          rw [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_pos.le]; norm_num
        rw [mul_pow, mul_pow, mul_pow, hX2, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    _ ≤ 2 * (4 : ℝ) ^ 20 * (2 : ℝ) ^ 30 * X ^ (20002 / 20003 : ℝ) *
          ((620093 : ℝ) ^ 30 * X ^ (30 / 620093 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog30 (by positivity)
    _ = C_bd * (X ^ (20002 / 20003 : ℝ) * X ^ (30 / 620093 : ℝ)) := by dsimp [C_bd]; ring
    _ = C_bd * X ^ (620092 / 620093 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
    _ ≤ (1 / 1000000 : ℝ) * ((δ * X / (W : ℝ)) * c_D) := hC_X
    _ ≤ (1 / 1000000 : ℝ) * ((δ * X / (W : ℝ)) * (c_D * L ^ 5)) := by
        have : c_D ≤ c_D * L ^ 5 := le_mul_of_one_le_right hcD_pos.le hL5_ge1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left this (by positivity)) (by norm_num)

private lemma eh_double_sum_le_of_log_bounds {W R : ℕ} {X C_EH c_D L x : ℝ}
    (hW_pos : 0 < (W : ℝ)) (hR2 : 2 ≤ R) (hX20 : 20 ≤ X)
    (hC_EH_pos : 0 < C_EH) (hcD_pos : 0 < c_D)
    (hlogX_100 : 100 ≤ Real.log X) (hL_ge1 : 1 ≤ L)
    (hR_le_Xr : (R : ℝ) ≤ X ^ (10001 / 20003 : ℝ))
    (hL₄ : 40006 * Real.log (8 * (W : ℝ)) ≤ Real.log X)
    (hL₆ : 40 * 1000000 * (8 : ℝ) ^ 20 * C_EH * (W : ℝ) / ((1 / 200000 : ℝ) * c_D) + 10 ≤
      Real.log X)
    (hEH_sum : ∀ {R' : ℕ} {y_x : ℝ}, 2 ≤ R' → 4 ≤ y_x →
      ((W * R' ^ 2 : ℕ) : ℝ) ≤ y_x ^ (40005 / 40006 : ℝ) →
      (∑ v₁' ∈ selbergSupportFinset 4 W R',
        ∑ v₂' ∈ selbergSupportFinset 4 W R',
          if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.maxPrimeCountingModError y_x (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C_EH * y_x / (Real.log y_x) ^ (21 : ℝ))
    (hx_lo : X / 2 ≤ x) (hx_hi : x ≤ 2 * X) :
    (4 * (1 + Real.log (R : ℝ))) ^ 20 *
      (∑ v₁' ∈ selbergSupportFinset 4 W R,
        ∑ v₂' ∈ selbergSupportFinset 4 W R,
          if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.maxPrimeCountingModError x (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤
      (1 / 10000000 : ℝ) * (((1 / 200000 : ℝ) * X / (W : ℝ)) * (c_D * L ^ 5)) := by
  set δ : ℝ := 1 / 200000
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hX_pos : 0 < X := by linarith only [hX20]
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_100]
  have h8_20_pos : 0 < (8 : ℝ) ^ 20 := pow_pos (by norm_num) 20
  have hx4 : 4 ≤ x := by linarith only [hX20, hx_lo]
  have hx_pos : 0 < x := by linarith only [hx4]
  have hWR_x : ((W * R ^ 2 : ℕ) : ℝ) ≤ x ^ (40005 / 40006 : ℝ) := by
    have h8W : 8 * (W : ℝ) ≤ X ^ (1 / 40006 : ℝ) := by
      have h1 : Real.log (8 * (W : ℝ)) ≤ Real.log (X ^ (1 / 40006 : ℝ)) := by
        rw [Real.log_rpow hX_pos]; linarith only [hL₄]
      exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp h1
    have hhalf_pow : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ (40005 / 40006 : ℝ) := by
      calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ (40005 / 40006 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hR2_X : (R : ℝ) ^ 2 ≤ X ^ (40004 / 40006 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_Xr 2).trans_eq
        (by rw [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_pos.le]; norm_num)
    calc ((W * R ^ 2 : ℕ) : ℝ) = (W : ℝ) * (R : ℝ) ^ 2 := by push_cast; ring
      _ ≤ ((1 / 8 : ℝ) * X ^ (1 / 40006 : ℝ)) * X ^ (40004 / 40006 : ℝ) :=
          mul_le_mul (by linarith only [h8W]) hR2_X (sq_nonneg _) (by positivity)
      _ = (1 / 8 : ℝ) * X ^ (40005 / 40006 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (40005 / 40006 : ℝ) * X ^ (40005 / 40006 : ℝ) :=
          mul_le_mul_of_nonneg_right hhalf_pow (by positivity)
      _ = (X / 2) ^ (40005 / 40006 : ℝ) := by
          rw [show X / 2 = (1 / 2 : ℝ) * X by ring, Real.mul_rpow (by norm_num) hX_pos.le]
      _ ≤ x ^ (40005 / 40006 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hx_lo (by norm_num)
  have herr := hEH_sum hR2 hx4 hWR_x
  have hlogx_half : Real.log X / 2 ≤ Real.log x := by
    have h1 : Real.log (X / 2) ≤ Real.log x := Real.log_le_log (by positivity) hx_lo
    rw [Real.log_div hX_pos.ne' two_ne_zero] at h1
    have hl2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hl2, hlogX_100]
  have hlogx1 : 1 ≤ Real.log x := by linarith only [hlogx_half, hlogX_100]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx1]
  have hR_le_x : (R : ℝ) ≤ x := by
    have hXr_half : X ^ (10001 / 20003 : ℝ) ≤ X / 2 := by
      have hle_sqrt : X ^ (10001 / 20003 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hX20]) (by norm_num)
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hsqrt_nn : 0 ≤ X ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hX_pos (1 / 2 : ℝ)).le
      have hgt2 : 2 ≤ X ^ (1 / 2 : ℝ) := by nlinarith only [hX20, hsq, hsqrt_nn]
      nlinarith only [hle_sqrt, hsq, hgt2, hsqrt_nn]
    exact hR_le_Xr.trans (hXr_half.trans hx_lo)
  have hΛ_le : (4 * (1 + Real.log (R : ℝ))) ^ 20 ≤ (8 : ℝ) ^ 20 * (Real.log x) ^ 20 := by
    have hlogR_x : Real.log (R : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hR_le_x
    calc (4 * (1 + Real.log (R : ℝ))) ^ 20 ≤ (8 * Real.log x) ^ 20 :=
          pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity)
            (by linarith only [hlogR_x, hlogx1]) 20
      _ = (8 : ℝ) ^ 20 * (Real.log x) ^ 20 := mul_pow 8 (Real.log x) 20
  have hlog21 : (Real.log x) ^ (21 : ℝ) = (Real.log x) ^ 20 * Real.log x := by
    rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, _root_.pow_succ]
  have hlog20_pos : 0 < (Real.log x) ^ 20 := pow_pos hlogx_pos 20
  have hprod1 : (4 * (1 + Real.log (R : ℝ))) ^ 20 *
      (C_EH * x / (Real.log x) ^ (21 : ℝ)) ≤
      4 * (8 : ℝ) ^ 20 * C_EH * X / Real.log X := by
    calc (4 * (1 + Real.log (R : ℝ))) ^ 20 * (C_EH * x / (Real.log x) ^ (21 : ℝ))
        ≤ ((8 : ℝ) ^ 20 * (Real.log x) ^ 20) * (C_EH * x / ((Real.log x) ^ 20 * Real.log x)) := by
          rw [hlog21]
          exact mul_le_mul_of_nonneg_right hΛ_le (by positivity)
      _ = (8 : ℝ) ^ 20 * C_EH * x / Real.log x := by
          field_simp [hlog20_pos.ne', hlogx_pos.ne']
      _ ≤ (8 : ℝ) ^ 20 * C_EH * (2 * X) / (Real.log X / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hx_hi (by positivity))
            (by positivity) hlogx_half
      _ = 4 * (8 : ℝ) ^ 20 * C_EH * X / Real.log X := by
          field_simp [hlogX_pos.ne']; ring
  have hL6_bound : 4 * (8 : ℝ) ^ 20 * C_EH * X / Real.log X ≤
      (1 / 10000000 : ℝ) * ((δ * X / (W : ℝ)) * c_D) := by
    have hδcD_pos : 0 < δ * c_D := by positivity
    have h1 : 40 * 1000000 * (8 : ℝ) ^ 20 * C_EH * (W : ℝ) / (δ * c_D) ≤ Real.log X := by
      change 40 * 1000000 * (8 : ℝ) ^ 20 * C_EH * (W : ℝ) / (δ * c_D) + 10 ≤ Real.log X at hL₆
      linarith only [hL₆]
    have h2 := (div_le_iff₀ hδcD_pos).mp h1
    rw [div_le_iff₀ hlogX_pos,
      show (1 / 10000000 : ℝ) * ((δ * X / (W : ℝ)) * c_D) * Real.log X =
        ((1 / 10000000 : ℝ) * (δ * X * c_D) * Real.log X) / (W : ℝ) by ring,
      le_div_iff₀ hW_pos]
    have hm := mul_le_mul_of_nonneg_right h2 hX_pos.le
    calc 4 * (8 : ℝ) ^ 20 * C_EH * X * (W : ℝ)
        = (1 / 10000000 : ℝ) * ((40 * 1000000 * (8 : ℝ) ^ 20 * C_EH * (W : ℝ)) * X) := by ring
      _ ≤ (1 / 10000000 : ℝ) * ((Real.log X * (δ * c_D)) * X) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = (1 / 10000000 : ℝ) * (δ * X * c_D) * Real.log X := by ring
  have hL5_ge1 : 1 ≤ L ^ 5 := one_le_pow₀ hL_ge1
  refine (mul_le_mul_of_nonneg_left herr
    (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) 20)).trans ?_
  exact hprod1.trans (hL6_bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hcD_pos.le hL5_ge1)
      (by positivity)) (by norm_num)))

/-- **Maynard Five-Tuple Prime Clusters at Fixed Distribution Level $\theta' = 40005 / 40006$**:
if `Nat.HasPrimeDistributionLevel (40005 / 40006)` holds, then for every prime-admissible
$H : \mathrm{Finset}\,\mathbb{N}$ with $H.\mathrm{card} = 5$ and every $N \in \mathbb{N}$, there
exists $n \ge N$ such that at least two elements of $\{n + x \mid x \in H\}$ are prime. -/
theorem prime_clusters_five_of_hasPrimeDistributionLevel
    (hlev : Nat.HasPrimeDistributionLevel (40005 / 40006))
    (H : Finset ℕ) (hcard : H.card = 5) (hadm : H.IsPrimeAdmissible) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ (H.filter (fun x ↦ Nat.Prime (n + x))).card := by
  obtain ⟨c_D, c_N, B_min, hcD_pos, hcN_pos, hBmin9, hratio_c, hconc⟩ :=
    exists_maynardFiveGridTuple_concentration
  obtain ⟨C₁, hC₁_pos, hS1_quad⟩ := selbergS1QuadForm_le 4
  obtain ⟨C₂, hC₂_pos, hS2_quad⟩ := selbergS2QuadForm_ge (d := 4) (by decide)
  let eH : Fin 5 ≃ {x // x ∈ H} := (H.equivFinOfCardEq hcard).symm
  let h : Fin 5 → ℕ := fun i ↦ (eH i).1
  have h_inj : Function.Injective h := fun i₁ i₂ heq ↦ eH.injective (Subtype.ext heq)
  have h_mem : ∀ i : Fin 5, h i ∈ H := fun i ↦ (eH i).2
  have h_img : Finset.univ.image h = H := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact h_mem i, fun hx ↦ ⟨eH.symm ⟨x, hx⟩, by simp [h]⟩⟩
  let B₀ : ℕ := max (max (⌈B_min⌉₊ + 1) (H.sup id + 1))
    (⌈12800000 * C₁ / c_D + 12800000 * C₂ / c_N + 10⌉₊)
  have hB₀_Bmin : B_min ≤ (B₀ : ℝ) :=
    (Nat.le_ceil B_min).trans (Nat.cast_le.mpr
      ((Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  have hB₀9 : 9 ≤ B₀ := by exact_mod_cast hBmin9.trans hB₀_Bmin
  have h_lt : ∀ i : Fin 5, h i < B₀ := fun i ↦ by
    have hsup : h i + 1 ≤ B₀ :=
      (Nat.add_le_add_right (Finset.le_sup (f := id) (h_mem i)) 1).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    omega
  have hB₀_err : 12800000 * C₁ / c_D + 12800000 * C₂ / c_N + 10 ≤ (B₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hB₀_sub_pos : 0 < (B₀ : ℝ) - 1 := by
    have : (9 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀9
    linarith
  obtain ⟨W, ν₀, hW2, _, hW_primes, _, hν₀_cop⟩ :=
    exists_wtrick_modulus_and_residue hadm (W₀ := 1) (b₀ := 0) le_rfl
      (fun _ _ ↦ Nat.coprime_one_right _) hB₀9 (by omega)
  obtain ⟨R₀, hR₀2, hconc_R⟩ := hconc hB₀_Bmin hW2 hW_primes
  obtain ⟨K_W, _hKW_pos, hKW⟩ := exists_abs_sqfreeTotientSum_sub_log_le (by omega : 1 ≤ W)
  obtain ⟨C_EH, hC_EH_pos, hEH_sum⟩ :=
    exists_sum_selbergSupport_maxPrimeCountingModError_le (by norm_num : (40005 / 40006 : ℝ) ≤ 1)
      hlev (by omega : 1 ≤ W) 21 (by norm_num)
  set δ : ℝ := 1 / 200000
  set γ : ℝ := 200001 / 200000
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (by dsimp [γ]; norm_num)
  have hγ_pos : 0 < γ := by dsimp [γ]; norm_num
  have htotW_pos : 0 < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hW_pos : 0 < (W : ℝ) := by positivity
  have hratio_W_pos : 0 < (W.totient : ℝ) / (W : ℝ) := _root_.div_pos htotW_pos hW_pos
  have h8_20_pos : 0 < (8 : ℝ) ^ 20 := pow_pos (by norm_num) 20
  have h4_20_pos : 0 < (4 : ℝ) ^ 20 := pow_pos (by norm_num) 20
  have h2_30_pos : 0 < (2 : ℝ) ^ 30 := pow_pos (by norm_num) 30
  have h62_30_pos : 0 < (620093 : ℝ) ^ 30 := pow_pos (by norm_num) 30
  let C_bd : ℝ := 2 * (4 : ℝ) ^ 20 * (2 : ℝ) ^ 30 * (620093 : ℝ) ^ 30
  have hC_bd_pos : 0 < C_bd := by dsimp [C_bd]; positivity
  let L₁ : ℝ := max 100 (Real.log (max ((2 * N + 2 * B₀ + 20 : ℕ) : ℝ) (2000000 / δ)))
  let L₂ : ℝ := (20003 / 10001 : ℝ) *
    max (Real.log ((2 * R₀ + 20 : ℕ) : ℝ))
      (1000000 * Real.log 2 + (2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ)))
  let L₃ : ℝ := 2 * Real.log (2000000 * ((B₀ + 1 : ℕ) : ℝ) / δ)
  let L₄ : ℝ := 40006 * Real.log (8 * (W : ℝ))
  let L₅ : ℝ := 620093 * Real.log (1000000 * (W : ℝ) * C_bd / (δ * c_D) + 2)
  let L₆ : ℝ := 40 * 1000000 * (8 : ℝ) ^ 20 * C_EH * (W : ℝ) / (δ * c_D) + 10
  let L_req : ℝ := max (max L₁ L₂) (max (max L₃ L₄) (max L₅ L₆))
  let M₀ : ℕ := ⌈L_req / Real.log γ⌉₊ + 1
  obtain ⟨m, hm_M₀, hpi_win⟩ := exists_primeCounting_geom_window_ge M₀
  set X : ℝ := γ ^ m
  have hX_pos : 0 < X := pow_pos hγ_pos m
  have hlogX_ge : L_req ≤ Real.log X := by
    have hm_gt : L_req / Real.log γ ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.lt_succ_self _).le.trans hm_M₀))
    dsimp [X]; rw [Real.log_pow]
    exact (div_le_iff₀ hlogγ_pos).mp hm_gt
  have hL₁ : L₁ ≤ Real.log X := ((le_max_left L₁ L₂).trans (le_max_left _ _)).trans hlogX_ge
  have hL₂ : L₂ ≤ Real.log X := ((le_max_right L₁ L₂).trans (le_max_left _ _)).trans hlogX_ge
  have hL₃ : L₃ ≤ Real.log X :=
    ((le_max_left L₃ L₄).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hlogX_ge)
  have hL₄ : L₄ ≤ Real.log X :=
    ((le_max_right L₃ L₄).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hlogX_ge)
  have hL₅ : L₅ ≤ Real.log X :=
    ((le_max_left L₅ L₆).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hlogX_ge)
  have hL₆ : L₆ ≤ Real.log X :=
    ((le_max_right L₅ L₆).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hlogX_ge)
  have hlogX_100 : 100 ≤ Real.log X := (le_max_left 100 _).trans hL₁
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_exp : max ((2 * N + 2 * B₀ + 20 : ℕ) : ℝ) (2000000 / δ) ≤ X := by
    have h1 : Real.log (max ((2 * N + 2 * B₀ + 20 : ℕ) : ℝ) (2000000 / δ)) ≤ Real.log X :=
      (le_max_right 100 _).trans hL₁
    exact (Real.log_le_log_iff (by positivity) hX_pos).mp h1
  have hX_NB : ((2 * N + 2 * B₀ + 20 : ℕ) : ℝ) ≤ X := (le_max_left _ _).trans hX_exp
  have hδX_big : 2000000 ≤ δ * X := by
    have h2 : 2000000 / δ ≤ X := (le_max_right _ _).trans hX_exp
    have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
    linarith only [(div_le_iff₀ hδ_pos).mp h2]
  set K₁ : ℕ := ⌊X⌋₊
  set K₂ : ℕ := ⌊γ ^ (m + 1)⌋₊
  have hγ_succ : γ ^ (m + 1) = X + δ * X := by dsimp [X, γ, δ]; rw [_root_.pow_succ]; ring
  have hK_le : K₁ ≤ K₂ := Nat.floor_mono (by rw [hγ_succ]; linarith only [hδX_big])
  have hK₁_ge_half : X / 2 ≤ (K₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one X
    have h20 : (20 : ℝ) ≤ X := by push_cast at hX_NB; linarith
    linarith only [hlt, h20]
  have hN_le_A : N ≤ K₁ + 1 := by
    have : (N : ℝ) ≤ (K₁ : ℝ) := by
      have hlt := Nat.lt_floor_add_one X
      push_cast at hX_NB; linarith
    exact (Nat.cast_le.mp this).trans (Nat.le_succ K₁)
  have hΔK_le : ((K₂ - K₁ : ℕ) : ℝ) ≤ (1000001 / 1000000 : ℝ) * (δ * X) := by
    have h2 : (K₂ : ℝ) ≤ X + δ * X := (Nat.floor_le (by positivity)).trans_eq hγ_succ
    have h1 : X - 1 ≤ (K₁ : ℝ) := by linarith only [Nat.lt_floor_add_one X]
    calc ((K₂ - K₁ : ℕ) : ℝ) = (K₂ : ℝ) - (K₁ : ℝ) := Nat.cast_sub hK_le
      _ ≤ (X + δ * X) - (X - 1) := sub_le_sub h2 h1
      _ = δ * X + 1 := by ring
      _ ≤ (1000001 / 1000000 : ℝ) * (δ * X) := by
          dsimp [δ] at hδX_big ⊢; linarith only [hδX_big]
  set R : ℕ := ⌊X ^ (10001 / 20003 : ℝ)⌋₊
  have hXr_log : max (Real.log ((2 * R₀ + 20 : ℕ) : ℝ))
      (1000000 * Real.log 2 + (2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ))) ≤
      Real.log (X ^ (10001 / 20003 : ℝ)) := by
    rw [Real.log_rpow hX_pos]; dsimp [L₂] at hL₂; linarith
  have hXr_ge_2R₀ : ((2 * R₀ + 20 : ℕ) : ℝ) ≤ X ^ (10001 / 20003 : ℝ) :=
    (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp
      ((le_max_left _ _).trans hXr_log)
  have hR_ge_R₀ : R₀ ≤ R := by
    have : (R₀ : ℝ) + 1 ≤ X ^ (10001 / 20003 : ℝ) := by push_cast at hXr_ge_2R₀; linarith
    have hfl := Nat.lt_floor_add_one (X ^ (10001 / 20003 : ℝ))
    have : (R₀ : ℝ) < (R : ℝ) + 1 := by dsimp [R] at *; linarith
    have : R₀ < R + 1 := by exact_mod_cast this
    omega
  have hR2 : 2 ≤ R := hR₀2.trans hR_ge_R₀
  have hR_le_Xr : (R : ℝ) ≤ X ^ (10001 / 20003 : ℝ) := Nat.floor_le (by positivity)
  have hR_ge_half_Xr : X ^ (10001 / 20003 : ℝ) / 2 ≤ (R : ℝ) := by
    have : (20 : ℝ) ≤ X ^ (10001 / 20003 : ℝ) := by push_cast at hXr_ge_2R₀; linarith
    linarith [Nat.lt_floor_add_one (X ^ (10001 / 20003 : ℝ))]
  have hRK : R ≤ K₁ + 1 := by
    have hXr_le_X : X ^ (10001 / 20003 : ℝ) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le (by push_cast at hX_NB; linarith)
        (by norm_num : (10001 / 20003 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
    exact (Nat.floor_mono hXr_le_X).trans (Nat.le_succ K₁)
  have hlogR_bounds : (999999 / 1000000 : ℝ) * ((10001 / 20003 : ℝ) * Real.log X) ≤
      Real.log (R : ℝ) ∧ Real.log (R : ℝ) ≤ (10001 / 20003 : ℝ) * Real.log X := by
    have hhi : Real.log (R : ℝ) ≤ (10001 / 20003 : ℝ) * Real.log X :=
      (Real.log_le_log (by positivity) hR_le_Xr).trans_eq (Real.log_rpow hX_pos _)
    have hlo1 : Real.log (X ^ (10001 / 20003 : ℝ) / 2) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by positivity) hR_ge_half_Xr
    rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' two_ne_zero, Real.log_rpow hX_pos] at hlo1
    have h106 : 1000000 * Real.log 2 ≤ (10001 / 20003 : ℝ) * Real.log X := by
      have h2 := (le_max_right _ _).trans hXr_log
      rw [Real.log_rpow hX_pos] at h2
      have : 0 ≤ (2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ)) := by
        have := abs_nonneg (sqfreeTotientSum W 1 - (W.totient : ℝ) / (W : ℝ) * Real.log 1)
        have hKW_nn : 0 ≤ K_W := this.trans (hKW 1 le_rfl)
        positivity
      linarith
    exact ⟨by linarith, hhi⟩
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have h2 := (le_max_right _ _).trans hXr_log
    rw [Real.log_rpow hX_pos] at h2
    have hKW_nn : 0 ≤ K_W := (abs_nonneg _).trans (hKW 1 le_rfl)
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogR_ge : (K_W + 10) / ((W.totient : ℝ) / (W : ℝ)) ≤ Real.log (R : ℝ) := by
      have : 2 * ((K_W + 10) / ((W.totient : ℝ) / (W : ℝ))) ≤ (10001 / 20003 : ℝ) * Real.log X := by
        rw [show 2 * ((K_W + 10) / ((W.totient : ℝ) / (W : ℝ))) =
          (2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ)) by ring]
        linarith
      linarith [hlogR_bounds.1]
    dsimp [L]; rw [div_le_iff₀ hratio_W_pos] at hlogR_ge; linarith
  have hSW_le_2L : sqfreeTotientSum W (R : ℝ) ≤ 2 * L := by
    have hb := (abs_le.mp (hKW (R : ℝ) (by exact_mod_cast (by omega : 1 ≤ R)))).2
    have h2 := (le_max_right _ _).trans hXr_log
    rw [Real.log_rpow hX_pos] at h2
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hKW_nn : 0 ≤ K_W := (abs_nonneg _).trans (hKW 1 le_rfl)
    have hK_le_L : K_W ≤ L := by
      have hdiv : K_W / ((W.totient : ℝ) / (W : ℝ)) ≤ Real.log (R : ℝ) := by
        have hstep1 : K_W / ((W.totient : ℝ) / (W : ℝ)) ≤
            (1 / 2 : ℝ) * ((2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ))) := by
          rw [show (1 / 2 : ℝ) * ((2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ))) =
            (K_W + 10) / ((W.totient : ℝ) / (W : ℝ)) by ring,
            div_le_div_iff_of_pos_right hratio_W_pos]
          linarith only [hKW_nn]
        have hstep2 : (1 / 2 : ℝ) * ((2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ))) ≤
            (999999 / 1000000 : ℝ) * ((10001 / 20003 : ℝ) * Real.log X) := by
          have hsum_le : (2 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ)) ≤
              (10001 / 20003 : ℝ) * Real.log X := by linarith only [h2, hl2_pos]
          refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_
          linarith only [hlogX_100]
        exact (hstep1.trans hstep2).trans hlogR_bounds.1
      dsimp [L]; rw [div_le_iff₀ hratio_W_pos] at hdiv; linarith only [hdiv]
    linarith only [hb, hK_le_L]
  have hL_pos : 0 < L := by linarith only [hL_ge1]
  have hL_nn : 0 ≤ L := hL_pos.le
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  obtain ⟨hD_lo, hD_hi, hN_lo⟩ := hconc_R hR_ge_R₀
  set y := maynardFiveGridTuple W R
  have hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1 := fun r ↦
    ⟨maynardFiveGridTuple_nonneg W R r, maynardFiveGridTuple_le_one W R r⟩
  have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦
    abs_le.mpr ⟨by linarith [(hy_bounds r).1], (hy_bounds r).2⟩
  set D := ∑ u ∈ Fintype.piFinset (fun _ : Fin 5 ↦ sqfreeCoprimeFinset W R),
    (y u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)
  set N_diag := ∑ u' ∈ Fintype.piFinset (fun _ : Fin 4 ↦ sqfreeCoprimeFinset W R),
    (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
      (∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2
  have hQ1_le : (∑ v₁ ∈ selbergSupportFinset 5 W R,
      ∑ v₂ ∈ selbergSupportFinset 5 W R,
        if ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin 5, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (200001 / 200000 : ℝ) * (c_D * L ^ 5) := by
    have hq := hS1_quad hB₀9 hW2 (by omega) hW_primes
      (fun _ hr ↦ maynardFiveGridTuple_support hr) hy_bounds
    have hC₁_B : C₁ / ((B₀ : ℝ) - 1) ≤ (1 / 200000 : ℝ) * (c_D / 64) := by
      rw [div_le_iff₀ hB₀_sub_pos]
      have h1 : 12800000 * C₁ / c_D ≤ (B₀ : ℝ) - 1 := by
        have : 0 ≤ 12800000 * C₂ / c_N := by positivity
        linarith [hB₀_err]
      have h2 := (div_le_iff₀ hcD_pos).mp h1
      linarith
    have hoff : C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ 5 ≤ (1 / 200000 : ℝ) * D :=
      (mul_le_mul_of_nonneg_right hC₁_B
        (pow_nonneg (sqfreeTotientSum_nonneg W _) 5)).trans
        (by linarith [mul_le_mul_of_nonneg_left hD_lo (by norm_num : (0 : ℝ) ≤ 1 / 200000)])
    change _ ≤ D + _ at hq
    calc _ ≤ D + (1 / 200000 : ℝ) * D := hq.trans (_root_.add_le_add le_rfl hoff)
      _ ≤ c_D * L ^ 5 + (1 / 200000 : ℝ) * (c_D * L ^ 5) :=
          _root_.add_le_add hD_hi (mul_le_mul_of_nonneg_left hD_hi (by norm_num))
      _ = (200001 / 200000 : ℝ) * (c_D * L ^ 5) := by ring
  have hQ2_ge : ∀ j : Fin 5, (199999 / 200000 : ℝ) * (c_N * L ^ 6) ≤
      ∑ v₁' ∈ selbergSupportFinset 4 W R,
        ∑ v₂' ∈ selbergSupportFinset 4 W R,
          if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            selbergTupleLambda W R y (j.insertNth 1 v₁') *
              selbergTupleLambda W R y (j.insertNth 1 v₂') /
              ∏ i : Fin 4, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0 := fun j ↦ by
    have hq := hS2_quad hB₀9 hW2 (by omega) hW_primes
      (fun _ hr ↦ maynardFiveGridTuple_support hr) hy_bounds
      (fun j' r₀ u' ↦ maynardFiveGridTuple_insertNth W R j' r₀ u') j
    have hC₂_B : C₂ / ((B₀ : ℝ) - 1) * 64 ≤ (1 / 200000 : ℝ) * c_N := by
      have h1 : 12800000 * C₂ / c_N ≤ (B₀ : ℝ) - 1 := by
        have : 0 ≤ 12800000 * C₁ / c_D := by positivity
        linarith [hB₀_err]
      have h2 := (div_le_iff₀ hcN_pos).mp h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hB₀_sub_pos]
      linarith
    have hSW6 : (sqfreeTotientSum W (R : ℝ)) ^ 6 ≤ 64 * L ^ 6 :=
      (pow_le_pow_left₀ (sqfreeTotientSum_nonneg W _) hSW_le_2L 6).trans_eq (by ring)
    have hoff : C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ 6 ≤
        (1 / 200000 : ℝ) * (c_N * L ^ 6) := by
      calc C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ 6
          ≤ C₂ / ((B₀ : ℝ) - 1) * (64 * L ^ 6) :=
            mul_le_mul_of_nonneg_left hSW6 (div_nonneg hC₂_pos.le hB₀_sub_pos.le)
        _ = (C₂ / ((B₀ : ℝ) - 1) * 64) * L ^ 6 := by ring
        _ ≤ ((1 / 200000 : ℝ) * c_N) * L ^ 6 :=
            mul_le_mul_of_nonneg_right hC₂_B (pow_nonneg hL_nn 6)
        _ = (1 / 200000 : ℝ) * (c_N * L ^ 6) := by ring
    change N_diag - _ ≤ _ at hq
    calc (199999 / 200000 : ℝ) * (c_N * L ^ 6)
        = c_N * L ^ 6 - (1 / 200000 : ℝ) * (c_N * L ^ 6) := by ring
      _ ≤ N_diag - C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ 6 :=
          sub_le_sub hN_lo hoff
      _ ≤ _ := hq
  have hS1_rem :
      2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ 5 * (4 * (1 + Real.log (R : ℝ))) ^ 10) ^ 2 ≤
      (1 / 1000000 : ℝ) * ((δ * X / (W : ℝ)) * (c_D * L ^ 5)) :=
    s1_rem_le_of_log_bound hW_pos hX_pos hcD_pos hlogX_100 hL_ge1 hR_le_Xr hlogR_bounds.2 hL₅
  set S₁ := ∑ n ∈ geomApWindow (K₁ + 1) (K₂ + 1) W ν₀, fiveSieveWeight W R y h n
  set S₂ := ∑ j : Fin 5,
    ∑ n ∈ (geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime),
      fiveSieveWeight W R y h n
  have hS1_hi : S₁ ≤ (200001400001 / 200000000000 : ℝ) * ((δ * X / (W : ℝ)) * (c_D * L ^ 5)) := by
    have hs1 := sum_fiveSieveWeight_le (B₀ := B₀) (W := W) (R := R) (ν₀ := ν₀) (by omega)
      (Nat.add_le_add_right hK_le 1) (by omega) h_inj h_lt hW_primes hy_abs
    rw [show (K₂ + 1) - (K₁ + 1) = K₂ - K₁ by omega] at hs1
    have hlen_W : ((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ) ≤
        (1000001 / 1000000 : ℝ) * (δ * X / (W : ℝ)) :=
      (div_le_div_of_nonneg_right hΔK_le hW_pos.le).trans_eq (by ring)
    set Q₁ := ∑ v₁ ∈ selbergSupportFinset 5 W R,
      ∑ v₂ ∈ selbergSupportFinset 5 W R,
        if ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin 5, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0
    have hmain : (((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ)) * Q₁ ≤
        (200001200001 / 200000000000 : ℝ) * ((δ * X / (W : ℝ)) * (c_D * L ^ 5)) := by
      refine (?_ : (((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ)) * Q₁ ≤
        ((1000001 / 1000000 : ℝ) * (δ * X / (W : ℝ))) *
          ((200001 / 200000 : ℝ) * (c_D * L ^ 5))).trans_eq (by ring)
      by_cases hQ₁_nn : 0 ≤ Q₁
      · exact mul_le_mul hlen_W hQ1_le hQ₁_nn (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hQ₁_nn)).trans
          (by positivity)
    change S₁ ≤ (((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ)) * Q₁ + _ at hs1
    exact (hs1.trans (_root_.add_le_add hmain hS1_rem)).trans_eq (by ring)
  have hB₀_shift : (B₀ : ℝ) ≤ (1 / 1000000 : ℝ) * (δ * X / Real.log X) := by
    have h1 : Real.log (2000000 * ((B₀ + 1 : ℕ) : ℝ) / δ) ≤ Real.log (X ^ (1 / 2 : ℝ)) := by
      rw [Real.log_rpow hX_pos]; dsimp [L₃] at hL₃; linarith only [hL₃]
    have hX_half : 2000000 * ((B₀ + 1 : ℕ) : ℝ) / δ ≤ X ^ (1 / 2 : ℝ) :=
      (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp h1
    have hlog_half : Real.log X ≤ 2 * X ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hX_pos] at h; linarith only [h]
    have hm := mul_le_mul ((div_le_iff₀ hδ_pos).mp hX_half) hlog_half
      hlogX_pos.le (mul_nonneg (Real.rpow_pos_of_pos hX_pos _).le hδ_pos.le)
    have hsq_half : (X ^ (1 / 2 : ℝ) * δ) * (2 * X ^ (1 / 2 : ℝ)) = 2 * (δ * X) := by
      calc (X ^ (1 / 2 : ℝ) * δ) * (2 * X ^ (1 / 2 : ℝ))
          = 2 * δ * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
        _ = 2 * δ * X ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by rw [← Real.rpow_add hX_pos]
        _ = 2 * (δ * X) := by norm_num; ring
    rw [hsq_half] at hm
    rw [← mul_div_assoc, le_div_iff₀ hlogX_pos]
    have hB_le : (B₀ : ℝ) ≤ ((B₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc (B₀ : ℝ) * Real.log X
        ≤ ((B₀ + 1 : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_right hB_le hlogX_pos.le
      _ = (1 / 2000000 : ℝ) * (2000000 * ((B₀ + 1 : ℕ) : ℝ) * Real.log X) := by ring
      _ ≤ (1 / 2000000 : ℝ) * (2 * (δ * X)) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = (1 / 1000000 : ℝ) * (δ * X) := by ring
  have hX20 : (20 : ℝ) ≤ X := by push_cast at hX_NB; linarith
  have hx_EH_bound : ∀ x : ℝ, X / 2 ≤ x → x ≤ 2 * X →
      (4 * (1 + Real.log (R : ℝ))) ^ 20 *
        (∑ v₁' ∈ selbergSupportFinset 4 W R,
          ∑ v₂' ∈ selbergSupportFinset 4 W R,
            if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.maxPrimeCountingModError x (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i))
            else 0) ≤
        (1 / 10000000 : ℝ) * ((δ * X / (W : ℝ)) * (c_D * L ^ 5)) :=
    fun _ hx_lo hx_hi ↦ eh_double_sum_le_of_log_bounds hW_pos hR2 hX20 hC_EH_pos hcD_pos
      hlogX_100 hL_ge1 hR_le_Xr hL₄ hL₆ hEH_sum hx_lo hx_hi
  have hS2_coord : ∀ j : Fin 5,
      ((999989 / 1000000 : ℝ) * (999999 / 1000000 : ℝ) * (10001 / 20003 : ℝ) *
        (199999 / 200000 : ℝ)) * ((δ * X / (W : ℝ)) * (c_N * L ^ 5)) -
        (1 / 5000000 : ℝ) * ((δ * X / (W : ℝ)) * (c_D * L ^ 5)) ≤
      ∑ n ∈ (geomApWindow (K₁ + 1) (K₂ + 1) W ν₀).filter (fun n ↦ (n + h j).Prime),
        fiveSieveWeight W R y h n := fun j ↦ by
    have hs2 := sum_prime_fiveSieveWeight_coord_ge (B₀ := B₀) (W := W) (R := R) (ν₀ := ν₀)
      (by omega) hK_le (by omega) hRK h_inj h_lt (fun i ↦ hν₀_cop (h i) (h_mem i))
      hW_primes hy_abs j
    set x₁ : ℝ := ((K₁ + h j : ℕ) : ℝ)
    set x₂ : ℝ := ((K₂ + h j : ℕ) : ℝ)
    set Δπ : ℝ := (Nat.primeCounting (K₂ + h j) : ℝ) - (Nat.primeCounting (K₁ + h j) : ℝ)
    have hx₁_lo : X / 2 ≤ x₁ := hK₁_ge_half.trans
      (by dsimp [x₁]; exact_mod_cast Nat.le_add_right K₁ (h j))
    have hx₂_lo : X / 2 ≤ x₂ := hK₁_ge_half.trans
      (by dsimp [x₂]; exact_mod_cast hK_le.trans (Nat.le_add_right K₂ (h j)))
    have hx₂_hi : x₂ ≤ 2 * X := by
      have hK₂_le : (K₂ : ℝ) ≤ X + δ * X := (Nat.floor_le (by positivity)).trans_eq hγ_succ
      have hhj : (h j : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast (h_lt j).le
      have hNB : (B₀ : ℝ) ≤ X / 2 := by
        have hcast : (2 : ℝ) * (N : ℝ) + 2 * (B₀ : ℝ) + 20 ≤ X := by exact_mod_cast hX_NB
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hB_nn : (0 : ℝ) ≤ (B₀ : ℝ) := Nat.cast_nonneg B₀
        linarith only [hcast, hN_nn, hB_nn]
      have hx₂_eq : x₂ = (K₂ : ℝ) + (h j : ℝ) := by dsimp [x₂]; push_cast; rfl
      dsimp [δ] at hK₂_le
      linarith only [hx₂_eq, hK₂_le, hhj, hNB, hX_pos]
    have hx₁_hi : x₁ ≤ 2 * X :=
      (by dsimp [x₁, x₂]; exact_mod_cast Nat.add_le_add_right hK_le (h j) : x₁ ≤ x₂).trans hx₂_hi
    have herr₁ := hx_EH_bound x₁ hx₁_lo hx₁_hi
    have herr₂ := hx_EH_bound x₂ hx₂_lo hx₂_hi
    have hΔπ_lo : (999989 / 1000000 : ℝ) * (δ * X / Real.log X) ≤ Δπ := by
      have hsh : (Nat.primeCounting K₂ : ℝ) - (Nat.primeCounting K₁ : ℝ) - (h j : ℝ) ≤ Δπ :=
        primeCounting_add_sub_ge K₁ K₂ (h j)
      have hhj : (h j : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast (h_lt j).le
      have hpi_win' : (99999 / 100000 : ℝ) * (δ * X / Real.log X) ≤
          (Nat.primeCounting K₂ : ℝ) - (Nat.primeCounting K₁ : ℝ) := hpi_win
      calc (999989 / 1000000 : ℝ) * (δ * X / Real.log X)
          = (99999 / 100000 : ℝ) * (δ * X / Real.log X) -
              (1 / 1000000 : ℝ) * (δ * X / Real.log X) := by ring
        _ ≤ ((Nat.primeCounting K₂ : ℝ) - (Nat.primeCounting K₁ : ℝ)) - (B₀ : ℝ) :=
            sub_le_sub hpi_win' hB₀_shift
        _ ≤ ((Nat.primeCounting K₂ : ℝ) - (Nat.primeCounting K₁ : ℝ)) - (h j : ℝ) :=
            sub_le_sub_left hhj _
        _ ≤ Δπ := hsh
    have hΔπ_div : (999989 / 1000000 : ℝ) * (δ * X / ((W.totient : ℝ) * Real.log X)) ≤
        Δπ / (W.totient : ℝ) := by
      calc (999989 / 1000000 : ℝ) * (δ * X / ((W.totient : ℝ) * Real.log X))
          = ((999989 / 1000000 : ℝ) * (δ * X / Real.log X)) / (W.totient : ℝ) := by ring
        _ ≤ Δπ / (W.totient : ℝ) := div_le_div_of_nonneg_right hΔπ_lo htotW_pos.le
    have hmain_j :
        ((999989 / 1000000 : ℝ) * (999999 / 1000000 : ℝ) * (10001 / 20003 : ℝ) *
          (199999 / 200000 : ℝ)) * ((δ * X / (W : ℝ)) * (c_N * L ^ 5)) ≤
        (Δπ / (W.totient : ℝ)) *
          (∑ v₁' ∈ selbergSupportFinset 4 W R,
            ∑ v₂' ∈ selbergSupportFinset 4 W R,
              if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                selbergTupleLambda W R y (j.insertNth 1 v₁') *
                  selbergTupleLambda W R y (j.insertNth 1 v₂') /
                  ∏ i : Fin 4, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
              else 0) := by
      have hQ2_nn : 0 ≤ (199999 / 200000 : ℝ) * (c_N * L ^ 6) := by positivity
      have hm1 := mul_le_mul hΔπ_div (hQ2_ge j) hQ2_nn
        ((by positivity :
          0 ≤ (999989 / 1000000 : ℝ) * (δ * X / ((W.totient : ℝ) * Real.log X))).trans hΔπ_div)
      have hL6_id : ((999989 / 1000000 : ℝ) * (δ * X / ((W.totient : ℝ) * Real.log X))) *
          ((199999 / 200000 : ℝ) * (c_N * L ^ 6)) =
          ((999989 / 1000000 : ℝ) * (199999 / 200000 : ℝ) *
            ((δ * X / (W : ℝ)) * (c_N * L ^ 5))) * (Real.log (R : ℝ) / Real.log X) := by
        have hL6 : L ^ 6 = ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) * L ^ 5 := by
          dsimp [L]; ring
        rw [hL6]; field_simp [htotW_pos.ne', hW_pos.ne', hlogX_pos.ne']
      have hlog_rat : (999999 / 1000000 : ℝ) * (10001 / 20003 : ℝ) ≤
          Real.log (R : ℝ) / Real.log X :=
        (le_div_iff₀ hlogX_pos).mpr
          (by rw [mul_assoc]; exact hlogR_bounds.1)
      have hm2 := mul_le_mul_of_nonneg_left hlog_rat
        (by positivity :
          0 ≤ (999989 / 1000000 : ℝ) * (199999 / 200000 : ℝ) *
            ((δ * X / (W : ℝ)) * (c_N * L ^ 5)))
      rw [hL6_id] at hm1
      calc ((999989 / 1000000 : ℝ) * (999999 / 1000000 : ℝ) * (10001 / 20003 : ℝ) *
              (199999 / 200000 : ℝ)) * ((δ * X / (W : ℝ)) * (c_N * L ^ 5))
          = ((999989 / 1000000 : ℝ) * (199999 / 200000 : ℝ) *
              ((δ * X / (W : ℝ)) * (c_N * L ^ 5))) *
              ((999999 / 1000000 : ℝ) * (10001 / 20003 : ℝ)) := by ring
        _ ≤ _ := hm2.trans hm1
    change (Δπ / (W.totient : ℝ)) * _ - ((4 * (1 + Real.log (R : ℝ))) ^ 20 * (_ + _)) ≤ _ at hs2
    rw [mul_add] at hs2
    have herr_sum : _ ≤ (1 / 5000000 : ℝ) * ((δ * X / (W : ℝ)) * (c_D * L ^ 5)) :=
      (_root_.add_le_add herr₂ herr₁).trans_eq (by ring)
    exact (sub_le_sub hmain_j herr_sum).trans hs2
  have hS2_gt_S1 : S₁ < S₂ := by
    have hsum5 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ ↦ hS2_coord j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum5
    set U : ℝ := (δ * X / (W : ℝ)) * (c_D * L ^ 5)
    have hU_pos : 0 < U := by dsimp [U]; positivity
    have h5cN_ge : (20003 / 10000 : ℝ) * U ≤ (δ * X / (W : ℝ)) * ((5 * c_N) * L ^ 5) := by
      calc (20003 / 10000 : ℝ) * U
          = ((20003 / 10000 : ℝ) * c_D) * ((δ * X / (W : ℝ)) * L ^ 5) := by dsimp [U]; ring
        _ ≤ (5 * c_N) * ((δ * X / (W : ℝ)) * L ^ 5) :=
            mul_le_mul_of_nonneg_right hratio_c (by positivity)
        _ = (δ * X / (W : ℝ)) * ((5 * c_N) * L ^ 5) := by ring
    set α_N : ℝ := (999989 / 1000000 : ℝ) * (999999 / 1000000 : ℝ) * (10001 / 20003 : ℝ) *
      (199999 / 200000 : ℝ)
    have hα_pos : 0 < α_N := by dsimp [α_N]; norm_num
    have hS2_lo_U : (α_N * (20003 / 10000 : ℝ) - 1 / 1000000) * U ≤ S₂ := by
      have hexp5 : ((5 : ℕ) : ℝ) * (α_N * ((δ * X / (W : ℝ)) * (c_N * L ^ 5)) -
          (1 / 5000000 : ℝ) * U) =
          α_N * ((δ * X / (W : ℝ)) * ((5 * c_N) * L ^ 5)) - (1 / 1000000 : ℝ) * U := by
        push_cast; ring
      rw [hexp5] at hsum5
      calc (α_N * (20003 / 10000 : ℝ) - 1 / 1000000) * U
          = α_N * ((20003 / 10000 : ℝ) * U) - (1 / 1000000 : ℝ) * U := by ring
        _ ≤ α_N * ((δ * X / (W : ℝ)) * ((5 * c_N) * L ^ 5)) - (1 / 1000000 : ℝ) * U :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left h5cN_ge hα_pos.le) _
        _ ≤ S₂ := hsum5
    have hstrict_num : (200001400001 / 200000000000 : ℝ) <
        α_N * (20003 / 10000 : ℝ) - 1 / 1000000 := by dsimp [α_N]; norm_num
    have hstrict_U := mul_lt_mul_of_pos_right hstrict_num hU_pos
    exact hS1_hi.trans_lt (hstrict_U.trans_le hS2_lo_U)
  dsimp [S₂] at hS2_gt_S1
  rw [sum_coord_prime_eq_sum_card_filter (K₁ + 1) (K₂ + 1) W R ν₀ h_inj h_img y] at hS2_gt_S1
  by_contra hno_cluster
  push Not at hno_cluster
  have hle_S1 : (∑ n ∈ geomApWindow (K₁ + 1) (K₂ + 1) W ν₀,
      (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) * fiveSieveWeight W R y h n) ≤ S₁ := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_ge_N : N ≤ n := hN_le_A.trans (le_of_mem_geomApWindow hn)
    have hcard_le1 : (H.filter (fun x ↦ (n + x).Prime)).card ≤ 1 := by
      have := hno_cluster n hn_ge_N; omega
    have h1 : (((H.filter (fun x ↦ (n + x).Prime)).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
    exact (mul_le_mul_of_nonneg_right h1 (fiveSieveWeight_nonneg W R y h n)).trans_eq (one_mul _)
  exact hle_S1.not_gt hS2_gt_S1

end Nat
