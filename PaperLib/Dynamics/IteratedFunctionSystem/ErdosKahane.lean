module

public import PaperLib.Dynamics.IteratedFunctionSystem.DigitCharacteristicDecay
public import PaperLib.Dynamics.IteratedFunctionSystem.FourierDecay
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Erdős–Kahane Method for Homogeneous Self-Similar Measures

This module formalizes the Erdős–Kahane Diophantine criterion for polynomial Fourier decay of
homogeneous Bernoulli self-similar measures on $\mathbb{R}$, together with the classical theorem
that the set of exceptional contraction ratios $\rho \in (0, 1)$ has Hausdorff dimension zero.

## Main definitions

- `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty`: the Erdős–Kahane Diophantine separation
  property for a scaling parameter $\lambda \in \mathbb{R}$, asserting that uniformly for
  $u \in [1, \lambda]$ and all sufficiently large $N$, a positive proportion of the orbit
  $u \lambda^j$ ($0 \le j < N$) stays bounded away from $\mathbb{Z}$.
- `PaperLib.Dynamics.erdosKahaneExceptionalSet`: the set of contraction ratios $\rho \in (0, 1)$
  whose reciprocal $\rho^{-1}$ fails `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty`.

## Main results

- `PaperLib.Dynamics.dimH_not_hasErdosKahaneDiophantineProperty_Icc`: on any compact interval
  $[a, b]$ with $1 < a \le b$, the set of parameters failing
  `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty` has Hausdorff dimension zero.
- `PaperLib.Dynamics.dimH_erdosKahaneExceptionalSet`: `PaperLib.Dynamics.erdosKahaneExceptionalSet`
  has Hausdorff dimension zero.
- `PaperLib.Dynamics.hasPolynomialFourierDecay_of_hasErdosKahaneDiophantineProperty`: if
  $\rho \in (0, 1)$ satisfies `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty ρ⁻¹`, then every
  non-degenerate homogeneous Bernoulli self-similar measure with contraction ratio $\rho$ has
  polynomial Fourier decay.
- `PaperLib.Dynamics.inv_nat_mem_erdosKahaneExceptionalSet` and
  `PaperLib.Dynamics.erdosKahaneExceptionalSet_nonempty`: every reciprocal integer $n^{-1}$
  ($n \ge 2$) belongs to `PaperLib.Dynamics.erdosKahaneExceptionalSet`, witnessing non-emptiness.

## References

- P. Erdős, *On the smoothness properties of a family of Bernoulli convolutions*,
  Amer. J. Math. **62** (1940), 180–186.
- J.-P. Kahane, *Sur la distribution de certaines séries aléatoires*,
  Colloq. Math. **22** (1971), 107–114.
- C. Mosquera and P. Shmerkin, *Self-similar measures: asymptotic bounds for the dimension and
  Fourier decay of smooth images*, Math. Proc. Cambridge Philos. Soc. **164**(2) (2018), 217–238.
- B. Solomyak, *Fourier decay for self-similar measures*,
  Proc. Amer. Math. Soc. **149**(8) (2021), 3277–3291.
-/

public section

open Dynamics Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Dynamics

/-! ### Definitions and Basic API -/

/-- The Erdős–Kahane Diophantine property for a real scaling parameter $\lambda$: there exist
$\delta > 0$, $\varepsilon > 0$, and $N_0 \in \mathbb{N}$ such that for every $N \ge N_0$ and every
$u \in [1, \lambda]$, at least $\varepsilon N$ indices $j < N$ satisfy
$\mathrm{dist}(u \lambda^j, \mathbb{Z}) \ge \delta$. -/
def HasErdosKahaneDiophantineProperty (lam : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ Set.Icc (1 : ℝ) lam,
    ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ j ∈ S, δ ≤ Real.distInt (u * lam ^ j)) ∧ ε * (N : ℝ) ≤ S.card

/-- Characterization of `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty`. -/
theorem hasErdosKahaneDiophantineProperty_iff {lam : ℝ} :
    HasErdosKahaneDiophantineProperty lam ↔
      ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ Set.Icc (1 : ℝ) lam,
        ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
          (∀ j ∈ S, δ ≤ Real.distInt (u * lam ^ j)) ∧ ε * (N : ℝ) ≤ S.card :=
  Iff.rfl

/-- The Erdős–Kahane exceptional set of contraction ratios $\rho \in (0, 1)$ whose reciprocal
$\rho^{-1}$ fails `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty`. -/
def erdosKahaneExceptionalSet : Set ℝ :=
  {ρ ∈ Set.Ioo (0 : ℝ) 1 | ¬ HasErdosKahaneDiophantineProperty ρ⁻¹}

/-- Membership characterization for `PaperLib.Dynamics.erdosKahaneExceptionalSet`. -/
theorem mem_erdosKahaneExceptionalSet_iff {ρ : ℝ} :
    ρ ∈ erdosKahaneExceptionalSet ↔
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ HasErdosKahaneDiophantineProperty ρ⁻¹ :=
  Iff.rfl

/-- Constructive membership criterion for `PaperLib.Dynamics.erdosKahaneExceptionalSet`. -/
theorem mem_erdosKahaneExceptionalSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hnot : ¬ HasErdosKahaneDiophantineProperty ρ⁻¹) :
    ρ ∈ erdosKahaneExceptionalSet :=
  ⟨⟨hρ0, hρ1⟩, hnot⟩

/-- Every parameter in `PaperLib.Dynamics.erdosKahaneExceptionalSet` fails the Erdős–Kahane
Diophantine property at $\rho^{-1}$. -/
theorem not_hasErdosKahaneDiophantineProperty_of_mem_erdosKahaneExceptionalSet {ρ : ℝ}
    (hρ : ρ ∈ erdosKahaneExceptionalSet) : ¬ HasErdosKahaneDiophantineProperty ρ⁻¹ :=
  hρ.2

/-- `PaperLib.Dynamics.erdosKahaneExceptionalSet` is contained in the open unit interval
$(0, 1)$. -/
theorem erdosKahaneExceptionalSet_subset_Ioo :
    erdosKahaneExceptionalSet ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ h ↦ h.1

/-! ### Private Combinatorial and Recurrence Helpers for Hausdorff Dimension Zero -/

private lemma chernoff_sum_choose_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (M m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (M.choose k : ℝ)) ≤
      Real.exp (x * M + m * Real.log (1 / x)) := by
  have hxm_pos : 0 < x ^ m := pow_pos hx0 m
  have h1 : x ^ m * ∑ k ∈ Finset.range (m + 1), (M.choose k : ℝ) ≤
      ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * x ^ k := by
    rw [Finset.mul_sum]
    have hle1 : ∑ k ∈ Finset.range (m + 1), x ^ m * (M.choose k : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), (M.choose k : ℝ) * x ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx0.le hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        (Nat.cast_nonneg _)
    refine hle1.trans ?_
    have hsplit : ∑ k ∈ Finset.range (m + 1), (M.choose k : ℝ) * x ^ k ≤
        ∑ k ∈ Finset.range (max m M + 1), (M.choose k : ℝ) * x ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (le_max_left m M)))
        (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _))
    refine hsplit.trans_eq ?_
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right m M))) ?_
    intro k _ hk
    have hgt : M < k := Nat.not_lt.mp (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk)
    simp [Nat.choose_eq_zero_of_lt hgt]
  have hbinom : ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * x ^ k = (x + 1) ^ M := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hexp : (x + 1) ^ M ≤ Real.exp (x * M) := by
    calc (x + 1) ^ M ≤ (Real.exp x) ^ M :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) M
      _ = Real.exp (M * x) := (Real.exp_nat_mul x M).symm
      _ = Real.exp (x * M) := by ring_nf
  have hbound : x ^ m * ∑ k ∈ Finset.range (m + 1), (M.choose k : ℝ) ≤ Real.exp (x * M) :=
    h1.trans (hbinom.le.trans hexp)
  have hdiv : (∑ k ∈ Finset.range (m + 1), (M.choose k : ℝ)) ≤ Real.exp (x * M) / x ^ m :=
    (le_div_iff₀' hxm_pos).mpr hbound
  refine hdiv.trans_eq ?_
  have hxinv : (x ^ m)⁻¹ = Real.exp (m * Real.log (1 / x)) := by
    rw [Real.exp_nat_mul, Real.exp_log (div_pos one_pos hx0), one_div, inv_pow]
  rw [div_eq_mul_inv, hxinv, ← Real.exp_add]

private lemma card_powerset_filter_le (M m : ℕ) :
    (((Finset.range M).powerset.filter (fun T ↦ T.card ≤ m)).card : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1), (M.choose k : ℝ) := by
  have hsub : (Finset.range M).powerset.filter (fun T ↦ T.card ≤ m) ⊆
      (Finset.range (m + 1)).biUnion (fun k ↦ (Finset.range M).powersetCard k) := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard] at hT ⊢
    exact ⟨T.card, Nat.lt_succ_of_le hT.2, hT.1, rfl⟩
  have hcard : ((Finset.range M).powerset.filter (fun T ↦ T.card ≤ m)).card ≤
      ∑ k ∈ Finset.range (m + 1), M.choose k := by
    calc ((Finset.range M).powerset.filter (fun T ↦ T.card ≤ m)).card
        ≤ ((Finset.range (m + 1)).biUnion
            (fun k ↦ (Finset.range M).powersetCard k)).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (m + 1), ((Finset.range M).powersetCard k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (m + 1), M.choose k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.card_powersetCard, Finset.card_range]
  exact_mod_cast hcard

/-- Three-term recurrence inequalities for integer approximations
$p_k = \mathrm{round}(u \lambda^k)$. -/
private lemma round_recurrence_bounds {a b lam u : ℝ} {J₀ j : ℕ}
    (ha : 1 < a) (hlam_a : a ≤ lam) (hlam_b : lam ≤ b)
    (hu1 : 1 ≤ u) (hJ₀ : 4 ≤ a ^ J₀) (hj : J₀ ≤ j) :
    let p : ℕ → ℤ := fun k ↦ round (u * lam ^ k)
    let e : ℕ → ℝ := fun k ↦ u * lam ^ k - (p k : ℝ)
    (a ^ j / 2 ≤ (p j : ℝ)) ∧
    (0 < (p j : ℝ)) ∧
    (|lam - (p (j + 1) : ℝ) / (p j : ℝ)| ≤ (b + 1) / a ^ j) ∧
    (|(p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)| ≤
      (b * |e (j + 1)| + |e (j + 2)|) + 2 * (b + 1) * (|e (j + 1)| + b * |e j|)) := by
  intro p e
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlam0 : 0 < lam := by linarith
  have he_le : ∀ k, |e k| ≤ 1 / 2 := fun k ↦ by
    simpa [e, p, Real.distInt_def] using Real.distInt_le_half (u * lam ^ k)
  have haj_ge4 : 4 ≤ a ^ j := hJ₀.trans (pow_le_pow_right₀ ha.le hj)
  have haj_le_ul : a ^ j ≤ u * lam ^ j := by
    calc a ^ j = 1 * a ^ j := (one_mul _).symm
      _ ≤ u * lam ^ j :=
          mul_le_mul hu1 (pow_le_pow_left₀ ha0.le hlam_a j) (pow_nonneg ha0.le j) (by linarith)
  have hul_ge4 : 4 ≤ u * lam ^ j := haj_ge4.trans haj_le_ul
  have hej_le : e j ≤ 1 / 2 := (le_abs_self _).trans (he_le j)
  have hpj_ge_half_ul : u * lam ^ j / 2 ≤ (p j : ℝ) := by
    have : (p j : ℝ) = u * lam ^ j - e j := by simp [e]
    linarith
  have hpj_ge : a ^ j / 2 ≤ (p j : ℝ) := by linarith
  have hpj_pos : 0 < (p j : ℝ) := by linarith
  have hpj1_le : (p (j + 1) : ℝ) ≤ (b + 1) * (u * lam ^ j) := by
    have he1 : -e (j + 1) ≤ 1 / 2 := (neg_le_abs _).trans (he_le (j + 1))
    have h1 : (p (j + 1) : ℝ) = u * lam ^ (j + 1) - e (j + 1) := by simp [e]
    have h2 : u * lam ^ (j + 1) = lam * (u * lam ^ j) := by rw [pow_succ]; ring
    have h3 : lam * (u * lam ^ j) ≤ b * (u * lam ^ j) :=
      mul_le_mul_of_nonneg_right hlam_b (by linarith)
    linarith
  have hpj1_nonneg : 0 ≤ (p (j + 1) : ℝ) := by
    have he1 : e (j + 1) ≤ 1 / 2 := (le_abs_self _).trans (he_le (j + 1))
    have h1 : (p (j + 1) : ℝ) = u * lam ^ (j + 1) - e (j + 1) := by simp [e]
    have h2 : 1 ≤ u * lam ^ (j + 1) := by
      have : 1 ≤ lam ^ (j + 1) := one_le_pow₀ (by linarith)
      nlinarith
    linarith
  have hratio_le : (p (j + 1) : ℝ) / (p j : ℝ) ≤ 2 * (b + 1) := by
    rw [div_le_iff₀ hpj_pos]
    nlinarith
  have hstep : ∀ k, (p (k + 1) : ℝ) + e (k + 1) = lam * ((p k : ℝ) + e k) := fun k ↦ by
    simp only [e, add_sub_cancel, pow_succ]; ring
  have hlam_diff : lam - (p (j + 1) : ℝ) / (p j : ℝ) = (e (j + 1) - lam * e j) / (p j : ℝ) := by
    have h0 := hstep j
    field_simp [hpj_pos.ne']
    linarith
  have hlam_approx : |lam - (p (j + 1) : ℝ) / (p j : ℝ)| ≤ (b + 1) / a ^ j := by
    rw [hlam_diff, abs_div, abs_of_pos hpj_pos]
    have hnum : |e (j + 1) - lam * e j| ≤ (b + 1) / 2 := by
      calc |e (j + 1) - lam * e j|
          ≤ |e (j + 1)| + |lam * e j| := abs_sub _ _
        _ = |e (j + 1)| + lam * |e j| := by rw [abs_mul, abs_of_pos hlam0]
        _ ≤ 1 / 2 + b * (1 / 2) := by
            have h1 := he_le (j + 1)
            have h2 := he_le j
            nlinarith [abs_nonneg (e j)]
        _ = (b + 1) / 2 := by ring
    have haj_pos : 0 < a ^ j := pow_pos ha0 j
    calc |e (j + 1) - lam * e j| / (p j : ℝ)
        ≤ ((b + 1) / 2) / (a ^ j / 2) :=
          div_le_div₀ (by linarith) hnum (by positivity) hpj_ge
      _ = (b + 1) / a ^ j := by field_simp
  have hrec_id : (p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ) =
      (lam * e (j + 1) - e (j + 2)) +
        ((p (j + 1) : ℝ) / (p j : ℝ)) * (e (j + 1) - lam * e j) := by
    have h0 := hstep j
    have h1 := hstep (j + 1)
    field_simp [hpj_pos.ne']
    nlinarith
  have hrec_bound : |(p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)| ≤
      (b * |e (j + 1)| + |e (j + 2)|) + 2 * (b + 1) * (|e (j + 1)| + b * |e j|) := by
    rw [hrec_id]
    have ht1 : |lam * e (j + 1) - e (j + 2)| ≤ b * |e (j + 1)| + |e (j + 2)| := by
      calc |lam * e (j + 1) - e (j + 2)|
          ≤ |lam * e (j + 1)| + |e (j + 2)| := abs_sub _ _
        _ = lam * |e (j + 1)| + |e (j + 2)| := by rw [abs_mul, abs_of_pos hlam0]
        _ ≤ b * |e (j + 1)| + |e (j + 2)| := by nlinarith [abs_nonneg (e (j + 1))]
    have ht2 : |((p (j + 1) : ℝ) / (p j : ℝ)) * (e (j + 1) - lam * e j)| ≤
        2 * (b + 1) * (|e (j + 1)| + b * |e j|) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hpj1_nonneg hpj_pos.le)]
      have hinner : |e (j + 1) - lam * e j| ≤ |e (j + 1)| + b * |e j| := by
        calc |e (j + 1) - lam * e j|
            ≤ |e (j + 1)| + |lam * e j| := abs_sub _ _
          _ = |e (j + 1)| + lam * |e j| := by rw [abs_mul, abs_of_pos hlam0]
          _ ≤ |e (j + 1)| + b * |e j| := by nlinarith [abs_nonneg (e j)]
      exact mul_le_mul hratio_le hinner (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  exact ⟨hpj_ge, hpj_pos, hlam_approx, hrec_bound⟩

/-- Recursive finite set of candidate integer pairs `(p (J₀ + M), p (J₀ + M + 1))`
parametrized by the branching index set `T`. -/
private noncomputable def ekPairsAt (P₀ P₁ R_int : ℤ) : ℕ → Finset ℕ → Finset (ℤ × ℤ)
  | 0, _ => Finset.Icc 0 P₀ ×ˢ Finset.Icc 0 P₁
  | M + 1, T =>
      let prev := ekPairsAt P₀ P₁ R_int M T
      if M ∈ T then
        prev.biUnion fun qr ↦
          (Finset.Icc (-R_int) R_int).image fun k ↦
            (qr.2, round ((qr.2 : ℝ) ^ 2 / (qr.1 : ℝ)) + k)
      else
        prev.image fun qr ↦ (qr.2, round ((qr.2 : ℝ) ^ 2 / (qr.1 : ℝ)))

private lemma card_ekPairsAt_le (P₀ P₁ R_int : ℤ) (hR : 0 ≤ R_int) (M : ℕ) (T : Finset ℕ) :
    (ekPairsAt P₀ P₁ R_int M T).card ≤
      (Finset.Icc 0 P₀ ×ˢ Finset.Icc 0 P₁).card *
        (2 * R_int.toNat + 1) ^ (T ∩ Finset.range M).card := by
  have hIcc_card : (Finset.Icc (-R_int) R_int).card = 2 * R_int.toNat + 1 := by
    rw [Int.card_Icc]
    omega
  induction M with
  | zero =>
    simp [ekPairsAt]
  | succ M ih =>
    simp only [ekPairsAt]
    split_ifs with hM
    · have hcard_inter :
          (T ∩ Finset.range (M + 1)).card = (T ∩ Finset.range M).card + 1 := by
        rw [Finset.range_add_one, Finset.inter_insert_of_mem hM,
          Finset.card_insert_of_notMem (by simp)]
      rw [hcard_inter, pow_succ]
      calc ((ekPairsAt P₀ P₁ R_int M T).biUnion _).card
          ≤ ∑ _qr ∈ ekPairsAt P₀ P₁ R_int M T,
              ((Finset.Icc (-R_int) R_int).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ _qr ∈ ekPairsAt P₀ P₁ R_int M T, (Finset.Icc (-R_int) R_int).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = (ekPairsAt P₀ P₁ R_int M T).card * (2 * R_int.toNat + 1) := by
            rw [Finset.sum_const, smul_eq_mul, hIcc_card]
        _ ≤ _ := by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ ih
    · have hcard_inter : T ∩ Finset.range (M + 1) = T ∩ Finset.range M := by
        rw [Finset.range_add_one, Finset.inter_insert_of_notMem hM]
      rw [hcard_inter]
      exact Finset.card_image_le.trans ih

private lemma pair_mem_ekPairsAt {a b lam u : ℝ} {J₀ N : ℕ}
    (ha : 1 < a) (hlam_a : a ≤ lam) (hlam_b : lam ≤ b)
    (hu1 : 1 ≤ u) (hub : u ≤ b) (hJ₀ : 4 ≤ a ^ J₀) (hN : J₀ + 2 ≤ N) :
    let R : ℝ := (b + 1) * (2 * b + 3) / 2
    let R_int : ℤ := ⌈R⌉ + 1
    let P₀ : ℤ := (⌈b ^ (J₀ + 1) + 1⌉₊ : ℤ)
    let P₁ : ℤ := (⌈b ^ (J₀ + 2) + 1⌉₊ : ℤ)
    let δ : ℝ := 1 / (4 * (b + 1) * (2 * b + 3))
    let S_bad : Finset ℕ := (Finset.range N).filter (fun j ↦ δ ≤ Real.distInt (u * lam ^ j))
    let M : ℕ := N - 2 - J₀
    let T : Finset ℕ := (Finset.range M).filter
      (fun i ↦ J₀ + i ∈ S_bad ∨ J₀ + i + 1 ∈ S_bad ∨ J₀ + i + 2 ∈ S_bad)
    ∀ k ≤ M, (round (u * lam ^ (J₀ + k)), round (u * lam ^ (J₀ + k + 1))) ∈
      ekPairsAt P₀ P₁ R_int k T := by
  intro R R_int P₀ P₁ δ S_bad M T k hk
  have hb0 : 0 < b := by linarith
  have hlam0 : 0 < lam := by linarith
  induction k with
  | zero =>
    simp only [ekPairsAt, Nat.add_zero, Finset.mem_product, Finset.mem_Icc]
    have hnonneg : ∀ m : ℕ, (0 : ℤ) ≤ round (u * lam ^ m) := fun m ↦ by
      have h1 : (0 : ℝ) ≤ u * lam ^ m := by positivity
      exact_mod_cast (by
        have hle : |u * lam ^ m - (round (u * lam ^ m) : ℝ)| ≤ 1 / 2 := by
          simpa [Real.distInt_def] using Real.distInt_le_half (u * lam ^ m)
        have hge : 1 ≤ u * lam ^ m := by
          have : 1 ≤ lam ^ m := one_le_pow₀ (by linarith)
          nlinarith
        have : (0 : ℝ) ≤ (round (u * lam ^ m) : ℝ) := by
          linarith [(le_abs_self _).trans hle]
        exact this : (0 : ℝ) ≤ (round (u * lam ^ m) : ℝ))
    have hle_b : ∀ m : ℕ, round (u * lam ^ m) ≤ (⌈b ^ (m + 1) + 1⌉₊ : ℤ) := fun m ↦ by
      have h1 : |u * lam ^ m - (round (u * lam ^ m) : ℝ)| ≤ 1 / 2 := by
        simpa [Real.distInt_def] using Real.distInt_le_half (u * lam ^ m)
      have h2 : u * lam ^ m ≤ b ^ (m + 1) := by
        calc u * lam ^ m ≤ b * b ^ m :=
              mul_le_mul hub (pow_le_pow_left₀ hlam0.le hlam_b m) (pow_nonneg hlam0.le m) hb0.le
          _ = b ^ (m + 1) := by rw [pow_succ']
      have h3 : (round (u * lam ^ m) : ℝ) ≤ b ^ (m + 1) + 1 := by
        linarith [(neg_le_abs _).trans h1]
      have h4 : (round (u * lam ^ m) : ℝ) ≤ (⌈b ^ (m + 1) + 1⌉₊ : ℝ) :=
        h3.trans (Nat.le_ceil _)
      exact_mod_cast h4
    exact ⟨⟨hnonneg J₀, hle_b J₀⟩, ⟨hnonneg (J₀ + 1), hle_b (J₀ + 1)⟩⟩
  | succ k ih =>
    have hk_le : k ≤ M := Nat.le_of_succ_le hk
    have hk_lt : k < M := hk
    have hprev := ih hk_le
    set j : ℕ := J₀ + k
    have hj : J₀ ≤ j := Nat.le_add_right J₀ k
    have hrec := round_recurrence_bounds ha hlam_a hlam_b hu1 hJ₀ hj
    set p : ℕ → ℤ := fun m ↦ round (u * lam ^ m)
    set e : ℕ → ℝ := fun m ↦ u * lam ^ m - (p m : ℝ)
    have hrec_b : |(p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)| ≤
        (b * |e (j + 1)| + |e (j + 2)|) + 2 * (b + 1) * (|e (j + 1)| + b * |e j|) := hrec.2.2.2
    have hround_half : |(p (j + 1) : ℝ) ^ 2 / (p j : ℝ) -
        (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)| ≤ 1 / 2 := by
      simpa [Real.distInt_def] using Real.distInt_le_half ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ))
    have hidx1 : J₀ + (k + 1) = j + 1 := by omega
    rw [hidx1, show j + 1 + 1 = j + 2 from rfl]
    simp only [ekPairsAt]
    split_ifs with hkT
    · rw [Finset.mem_biUnion]
      refine ⟨(p j, p (j + 1)), hprev, ?_⟩
      rw [Finset.mem_image]
      refine ⟨p (j + 2) - round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have he_le : ∀ m, |e m| ≤ 1 / 2 := fun m ↦ by
          simpa [e, p, Real.distInt_def] using Real.distInt_le_half (u * lam ^ m)
        have hdiff_R : |(p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)| ≤ R := by
          have h0 := he_le j
          have h1 := he_le (j + 1)
          have h2 := he_le (j + 2)
          have hR_eq : R = (b * (1 / 2) + 1 / 2) + 2 * (b + 1) * (1 / 2 + b * (1 / 2)) := by
            dsimp [R]; ring
          have hmul1 : b * |e (j + 1)| ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left h1 hb0.le
          have hmul2 : b * |e j| ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left h0 hb0.le
          have hmul3 : 2 * (b + 1) * (|e (j + 1)| + b * |e j|) ≤
              2 * (b + 1) * (1 / 2 + b * (1 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        have hdiff_int : |(p (j + 2) : ℝ) -
            (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)| ≤ (R_int : ℝ) := by
          have htri : |(p (j + 2) : ℝ) - (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)| ≤
              |(p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)| +
                |(p (j + 1) : ℝ) ^ 2 / (p j : ℝ) -
                  (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)| := by
            rw [show (p (j + 2) : ℝ) - (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ) =
              ((p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) +
              ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ) -
                (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)) by ring]
            exact abs_add_le _ _
          have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
          have hRint_eq : (R_int : ℝ) = (⌈R⌉ : ℝ) + 1 := by simp [R_int]
          linarith
        have habs := abs_le.mp hdiff_int
        constructor
        · exact_mod_cast (by push_cast; linarith : -(R_int : ℝ) ≤
            ((p (j + 2) - round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℤ) : ℝ))
        · exact_mod_cast (by push_cast; linarith :
            ((p (j + 2) - round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℤ) : ℝ) ≤ (R_int : ℝ))
      · ext <;> simp [p]
    · rw [Finset.mem_image]
      refine ⟨(p j, p (j + 1)), hprev, ?_⟩
      have hnot_bad : j ∉ S_bad ∧ j + 1 ∉ S_bad ∧ j + 2 ∉ S_bad := by
        have hnotT : ¬ (J₀ + k ∈ S_bad ∨ J₀ + k + 1 ∈ S_bad ∨ J₀ + k + 2 ∈ S_bad) := by
          intro hmem
          exact hkT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hmem⟩)
        tauto
      have hlt_N : j < N ∧ j + 1 < N ∧ j + 2 < N := by omega
      have he_lt : |e j| < δ ∧ |e (j + 1)| < δ ∧ |e (j + 2)| < δ := by
        refine ⟨?_, ?_, ?_⟩
        · have h := not_and.mp (mt Finset.mem_filter.mpr hnot_bad.1)
            (Finset.mem_range.mpr hlt_N.1)
          simpa [e, p, Real.distInt_def] using not_le.mp h
        · have h := not_and.mp (mt Finset.mem_filter.mpr hnot_bad.2.1)
            (Finset.mem_range.mpr hlt_N.2.1)
          simpa [e, p, Real.distInt_def] using not_le.mp h
        · have h := not_and.mp (mt Finset.mem_filter.mpr hnot_bad.2.2)
            (Finset.mem_range.mpr hlt_N.2.2)
          simpa [e, p, Real.distInt_def] using not_le.mp h
      have hsmall : |(p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)| < 1 / 4 := by
        have hδ_eq : (b + 1) * (2 * b + 3) * δ = 1 / 4 := by
          dsimp [δ]; field_simp
        have hsum_lt : (b * |e (j + 1)| + |e (j + 2)|) +
            2 * (b + 1) * (|e (j + 1)| + b * |e j|) < (b + 1) * (2 * b + 3) * δ := by
          have h1 : b * |e (j + 1)| < b * δ := mul_lt_mul_of_pos_left he_lt.2.1 hb0
          have h2 : b * |e j| < b * δ := mul_lt_mul_of_pos_left he_lt.1 hb0
          have h3 : 2 * (b + 1) * (|e (j + 1)| + b * |e j|) < 2 * (b + 1) * (δ + b * δ) :=
            mul_lt_mul_of_pos_left (by linarith [he_lt.2.1]) (by linarith)
          have h4 : (b + 1) * (2 * b + 3) * δ =
              (b * δ + δ) + 2 * (b + 1) * (δ + b * δ) := by ring
          linarith [he_lt.2.2]
        linarith
      have hdiff_lt1 : |(p (j + 2) : ℝ) -
          (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)| < 1 := by
        have htri : |(p (j + 2) : ℝ) - (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)| ≤
            |(p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)| +
              |(p (j + 1) : ℝ) ^ 2 / (p j : ℝ) -
                (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)| := by
          rw [show (p (j + 2) : ℝ) - (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ) =
            ((p (j + 2) : ℝ) - (p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) +
            ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ) -
              (round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℝ)) by ring]
          exact abs_add_le _ _
        linarith
      have heq_int : p (j + 2) = round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((p (j + 2) - round ((p (j + 1) : ℝ) ^ 2 / (p j : ℝ)) : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
        push_cast at h1
        linarith
      exact Prod.ext rfl heq_int.symm

private lemma card_shift_filter_le (J₀ M : ℕ) (S_bad : Finset ℕ) :
    ((Finset.range M).filter
      (fun i ↦ J₀ + i ∈ S_bad ∨ J₀ + i + 1 ∈ S_bad ∨ J₀ + i + 2 ∈ S_bad)).card ≤
      3 * S_bad.card := by
  let T₀ := (Finset.range M).filter (fun i ↦ J₀ + i ∈ S_bad)
  let T₁ := (Finset.range M).filter (fun i ↦ J₀ + i + 1 ∈ S_bad)
  let T₂ := (Finset.range M).filter (fun i ↦ J₀ + i + 2 ∈ S_bad)
  have hsub : (Finset.range M).filter
      (fun i ↦ J₀ + i ∈ S_bad ∨ J₀ + i + 1 ∈ S_bad ∨ J₀ + i + 2 ∈ S_bad) ⊆
      T₀ ∪ T₁ ∪ T₂ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_union, T₀, T₁, T₂] at hi ⊢
    rcases hi.2 with h | h | h
    · exact Or.inl (Or.inl ⟨hi.1, h⟩)
    · exact Or.inl (Or.inr ⟨hi.1, h⟩)
    · exact Or.inr ⟨hi.1, h⟩
  have h0 : T₀.card ≤ S_bad.card :=
    Finset.card_le_card_of_injOn (fun i ↦ J₀ + i)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
  have h1 : T₁.card ≤ S_bad.card :=
    Finset.card_le_card_of_injOn (fun i ↦ J₀ + i + 1)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
  have h2 : T₂.card ≤ S_bad.card :=
    Finset.card_le_card_of_injOn (fun i ↦ J₀ + i + 2)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
  calc ((Finset.range M).filter _).card
      ≤ (T₀ ∪ T₁ ∪ T₂).card := Finset.card_le_card hsub
    _ ≤ (T₀ ∪ T₁).card + T₂.card := Finset.card_union_le _ _
    _ ≤ T₀.card + T₁.card + T₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 * S_bad.card := by omega

private lemma hausdorffMeasure_not_hasErdosKahaneDiophantineProperty_Icc_le_zero
    {a b s : ℝ} (ha : 1 < a) (hab : a ≤ b) (hs : 0 < s) :
    μH[s] {lam ∈ Set.Icc a b | ¬ HasErdosKahaneDiophantineProperty lam} ≤ 0 := by
  classical
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hloga : 0 < Real.log a := Real.log_pos ha
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, 4 ≤ a ^ J₀ := by
    have ht : Tendsto (fun n : ℕ ↦ a ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt ha
    obtain ⟨J₀, hJ₀⟩ := (tendsto_atTop.mp ht 4).exists
    exact ⟨J₀, hJ₀⟩
  let R : ℝ := (b + 1) * (2 * b + 3) / 2
  let R_int : ℤ := ⌈R⌉ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_int_pos : 0 < R_int := by
    have : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg hR_pos.le
    omega
  let K : ℕ := 2 * R_int.toNat + 1
  have hK_ge : 3 ≤ K := by dsimp [K]; omega
  have hK_pos : (0 : ℝ) < K := by positivity
  have hlogK_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  let P₀ : ℤ := (⌈b ^ (J₀ + 1) + 1⌉₊ : ℤ)
  let P₁ : ℤ := (⌈b ^ (J₀ + 2) + 1⌉₊ : ℤ)
  let C₀ : ℕ := (Finset.Icc 0 P₀ ×ˢ Finset.Icc 0 P₁).card
  let δ : ℝ := 1 / (4 * (b + 1) * (2 * b + 3))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let x : ℝ := min (1 / 2) ((s * Real.log a) / 8)
  have hx_pos : 0 < x := lt_min (by norm_num) (by positivity)
  have hx_le_half : x ≤ 1 / 2 := min_le_left _ _
  have hx_le1 : x ≤ 1 := hx_le_half.trans (by norm_num)
  have hx_lt : x < s * Real.log a / 4 := by
    have : x ≤ s * Real.log a / 8 := min_le_right _ _
    linarith [mul_pos hs hloga]
  have hlogx_pos : 0 < Real.log (1 / x) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hx_pos).mpr (by linarith))
  let D : ℝ := Real.log (1 / x) + Real.log (K : ℝ)
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg hlogx_pos hlogK_nonneg
  let ε : ℝ := s * Real.log a / (12 * (D + 1))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hexp_coeff : x + 3 * ε * D ≤ s * Real.log a / 2 := by
    have h3eD : 3 * ε * D ≤ s * Real.log a / 4 := by
      have h1 : 3 * ε * D = (s * Real.log a / 4) * (D / (D + 1)) := by
        dsimp [ε]; field_simp; ring
      rw [h1]
      have h2 : D / (D + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [mul_pos hs hloga]
    linarith
  let F : ℕ → Finset ℝ := fun N ↦
    ((Finset.range (N - 2 - J₀)).powerset.filter (fun T ↦ T.card ≤ ⌊3 * ε * (N : ℝ)⌋₊)).biUnion
      fun T ↦ (ekPairsAt P₀ P₁ R_int (N - 2 - J₀) T).image
        fun qr ↦ (qr.2 : ℝ) / (qr.1 : ℝ)
  have hcard_F : ∀ N : ℕ, ((F N).card : ℝ) ≤
      (C₀ : ℝ) * Real.exp ((s * Real.log a / 2) * (N : ℝ)) := by
    intro N
    set M : ℕ := N - 2 - J₀
    set m : ℕ := ⌊3 * ε * (N : ℝ)⌋₊
    set Pow := (Finset.range M).powerset.filter (fun T ↦ T.card ≤ m)
    have h1 : (F N).card ≤ Pow.card * (C₀ * K ^ m) := by
      calc (F N).card
          ≤ ∑ T ∈ Pow, ((ekPairsAt P₀ P₁ R_int M T).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ T ∈ Pow, (ekPairsAt P₀ P₁ R_int M T).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _T ∈ Pow, (C₀ * K ^ m) := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            have hTm : T.card ≤ m := (Finset.mem_filter.mp hT).2
            have hle := card_ekPairsAt_le P₀ P₁ R_int hR_int_pos.le M T
            have hle2 : (T ∩ Finset.range M).card ≤ m :=
              (Finset.card_le_card Finset.inter_subset_left).trans hTm
            exact hle.trans (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right (by omega) hle2))
        _ = Pow.card * (C₀ * K ^ m) := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ((F N).card : ℝ) ≤ (Pow.card : ℝ) * ((C₀ : ℝ) * (K : ℝ) ^ m) := by
      exact_mod_cast h1
    have hPow : (Pow.card : ℝ) ≤ Real.exp (x * (M : ℝ) + (m : ℝ) * Real.log (1 / x)) :=
      (card_powerset_filter_le M m).trans (chernoff_sum_choose_le hx_pos hx_le1 M m)
    have hKm : (K : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (K : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hK_pos]
    calc ((F N).card : ℝ)
        ≤ Real.exp (x * (M : ℝ) + (m : ℝ) * Real.log (1 / x)) *
            ((C₀ : ℝ) * Real.exp ((m : ℝ) * Real.log (K : ℝ))) := by
          rw [← hKm]
          exact h2.trans (mul_le_mul_of_nonneg_right hPow (by positivity))
      _ = (C₀ : ℝ) * Real.exp (x * (M : ℝ) + (m : ℝ) * D) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [D]; ring
      _ ≤ (C₀ : ℝ) * Real.exp ((s * Real.log a / 2) * (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg C₀)
          have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : M ≤ N)
          have hmN : (m : ℝ) ≤ 3 * ε * (N : ℝ) := Nat.floor_le (by positivity)
          have hstep1 : x * (M : ℝ) + (m : ℝ) * D ≤ (x + 3 * ε * D) * (N : ℝ) := by
            nlinarith
          exact hstep1.trans (mul_le_mul_of_nonneg_right hexp_coeff (Nat.cast_nonneg N))
  let rN : ℕ → ℝ := fun N ↦ (b + 1) * a ^ 2 / a ^ N
  let q : ℝ := Real.exp (-(s * Real.log a / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hs hloga])
  let C_tot : ℝ := (C₀ : ℝ) * (2 * (b + 1) * a ^ 2) ^ s
  have hCtot_nonneg : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  have hterm_le : ∀ N : ℕ, ((F N).card : ℝ) * (2 * rN N) ^ s ≤ C_tot * q ^ N := by
    intro N
    have h2r : (2 * rN N) ^ s =
      (2 * (b + 1) * a ^ 2) ^ s * Real.exp (-(s * Real.log a) * (N : ℝ)) := by
      have hpos1 : 0 ≤ 2 * (b + 1) * a ^ 2 := by positivity
      have hpos2 : 0 ≤ a ^ N := pow_nonneg ha0.le N
      have heq : 2 * rN N = (2 * (b + 1) * a ^ 2) / a ^ N := by dsimp [rN]; ring
      rw [heq, Real.div_rpow hpos1 hpos2, div_eq_mul_inv]
      congr 1
      rw [← Real.rpow_natCast a N, ← Real.rpow_mul ha0.le, Real.rpow_def_of_pos ha0,
        ← Real.exp_neg]
      congr 1; ring
    have hqN : q ^ N = Real.exp (-(s * Real.log a / 2) * (N : ℝ)) := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    calc ((F N).card : ℝ) * (2 * rN N) ^ s
        ≤ ((C₀ : ℝ) * Real.exp ((s * Real.log a / 2) * (N : ℝ))) *
            ((2 * (b + 1) * a ^ 2) ^ s * Real.exp (-(s * Real.log a) * (N : ℝ))) := by
          rw [h2r]
          exact mul_le_mul_of_nonneg_right (hcard_F N) (by positivity)
      _ = C_tot * (Real.exp ((s * Real.log a / 2) * (N : ℝ)) *
            Real.exp (-(s * Real.log a) * (N : ℝ))) := by dsimp [C_tot]; ring
      _ = C_tot * q ^ N := by
          rw [← Real.exp_add, hqN]; congr 2; ring
  apply TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover
  intro δ_cov hδ_cov ε_cov hε_cov
  have hr_tend : Tendsto rN atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (a⁻¹) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha0.le) (inv_lt_one_of_one_lt₀ ha)
    have h2 : Tendsto (fun N : ℕ ↦ (b + 1) * a ^ 2 * (a⁻¹) ^ N) atTop (𝓝 0) := by
      simpa using h1.const_mul ((b + 1) * a ^ 2)
    refine h2.congr fun N ↦ ?_
    dsimp [rN]; rw [div_eq_mul_inv, inv_pow]
  have hsum_tend : Tendsto (fun N₀ : ℕ ↦ ENNReal.ofReal (C_tot * q ^ N₀ * (1 - q)⁻¹))
      atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun N₀ : ℕ ↦ q ^ N₀) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have hreal : Tendsto (fun N₀ : ℕ ↦ C_tot * q ^ N₀ * (1 - q)⁻¹) atTop (𝓝 0) := by
      simpa using (hq_tend.const_mul C_tot).mul_const (1 - q)⁻¹
    simpa using ENNReal.tendsto_ofReal hreal
  have hev1 : ∀ᶠ N₀ : ℕ in atTop, rN N₀ ≤ δ_cov :=
    hr_tend.eventually (Iic_mem_nhds hδ_cov)
  have hev2 : ∀ᶠ N₀ : ℕ in atTop,
      ENNReal.ofReal (C_tot * q ^ N₀ * (1 - q)⁻¹) ≤ ε_cov :=
    hsum_tend.eventually (Iic_mem_nhds hε_cov)
  have hev3 : ∀ᶠ N₀ : ℕ in atTop, J₀ + 2 ≤ N₀ := eventually_ge_atTop (J₀ + 2)
  obtain ⟨N₀, hN₀_r, hN₀_sum, hN₀_J⟩ := (hev1.and (hev2.and hev3)).exists
  let ι := Σ k : ℕ, {c : ℝ // c ∈ F (N₀ + k)}
  refine ⟨ι, inferInstance, fun i ↦ i.2.1, fun i ↦ rN (N₀ + i.1), ?_, ?_, ?_⟩
  · intro ⟨k, _⟩
    have hmono : rN (N₀ + k) ≤ rN N₀ := by
      dsimp [rN]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos ha0 N₀)
        (pow_le_pow_right₀ ha.le (Nat.le_add_right N₀ k))
    exact hmono.trans hN₀_r
  · intro lam ⟨⟨hlam_a, hlam_b⟩, hnot⟩
    rw [hasErdosKahaneDiophantineProperty_iff] at hnot
    push Not at hnot
    obtain ⟨N, hN_ge, u, hu_Icc, hno_S⟩ := hnot δ hδ_pos ε hε_pos N₀
    have hu1 : 1 ≤ u := hu_Icc.1
    have hub : u ≤ b := hu_Icc.2.trans hlam_b
    have hN_J : J₀ + 2 ≤ N := hN₀_J.trans hN_ge
    set S_bad : Finset ℕ := (Finset.range N).filter (fun j ↦ δ ≤ Real.distInt (u * lam ^ j))
    have hS_lt : (S_bad.card : ℝ) < ε * (N : ℝ) :=
      hno_S S_bad (Finset.filter_subset _ _) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    set M : ℕ := N - 2 - J₀
    set T : Finset ℕ := (Finset.range M).filter
      (fun i ↦ J₀ + i ∈ S_bad ∨ J₀ + i + 1 ∈ S_bad ∨ J₀ + i + 2 ∈ S_bad)
    have hT_card : T.card ≤ ⌊3 * ε * (N : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      have h3 : (T.card : ℝ) ≤ 3 * (S_bad.card : ℝ) := by
        exact_mod_cast card_shift_filter_le J₀ M S_bad
      linarith
    have hpair_mem := pair_mem_ekPairsAt ha hlam_a hlam_b hu1 hub hJ₀ hN_J M le_rfl
    set p : ℕ → ℤ := fun m ↦ round (u * lam ^ m)
    have hidx1 : J₀ + M = N - 2 := by omega
    have hidx2 : N - 2 + 1 = N - 1 := by omega
    rw [hidx1, hidx2] at hpair_mem
    set c : ℝ := (p (N - 1) : ℝ) / (p (N - 2) : ℝ)
    have hc_mem : c ∈ F N := by
      simp only [F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      refine ⟨T, ⟨Finset.filter_subset _ _, hT_card⟩, (p (N - 2), p (N - 1)), hpair_mem, rfl⟩
    have hj_ge : J₀ ≤ N - 2 := by omega
    have happrox := (round_recurrence_bounds ha hlam_a hlam_b hu1 hJ₀ hj_ge).2.2.1
    have hdist : dist lam c ≤ rN N := by
      rw [Real.dist_eq]
      have hN1 : (N - 2) + 1 = N - 1 := by omega
      rw [hN1] at happrox
      refine happrox.trans_eq ?_
      dsimp [rN]
      have hpow : a ^ (N - 2) * a ^ 2 = a ^ N := by
        rw [← pow_add]; congr 1; omega
      field_simp [ha0.ne']
      linarith [hpow]
    set k : ℕ := N - N₀
    have hk_eq : N₀ + k = N := by omega
    refine Set.mem_iUnion.mpr ⟨⟨k, ⟨c, hk_eq ▸ hc_mem⟩⟩, ?_⟩
    simpa [Metric.mem_closedBall, hk_eq] using hdist
  · rw [zero_add, tsum_sigma']
    have hinner : ∀ k : ℕ,
        (∑' _c : {c : ℝ // c ∈ F (N₀ + k)}, ENNReal.ofReal (2 * rN (N₀ + k)) ^ s) =
          ENNReal.ofReal (((F (N₀ + k)).card : ℝ) * (2 * rN (N₀ + k)) ^ s) := by
      intro k
      have hrN_nonneg : 0 ≤ 2 * rN (N₀ + k) := by dsimp [rN]; positivity
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg hrN_nonneg hs.le]
    simp_rw [hinner]
    have hle_geom : (∑' k : ℕ, ENNReal.ofReal (((F (N₀ + k)).card : ℝ) * (2 * rN (N₀ + k)) ^ s)) ≤
        ∑' k : ℕ, ENNReal.ofReal (C_tot * q ^ (N₀ + k)) :=
      tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hterm_le (N₀ + k))
    refine hle_geom.trans ?_
    have hsumm : Summable (fun k : ℕ ↦ C_tot * q ^ (N₀ + k)) := by
      have h1 : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0.le hq1
      exact (h1.mul_left (C_tot * q ^ N₀)).congr fun k ↦ by rw [pow_add]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
    have htsum_eq : (∑' k : ℕ, C_tot * q ^ (N₀ + k)) = C_tot * q ^ N₀ * (1 - q)⁻¹ := by
      calc (∑' k : ℕ, C_tot * q ^ (N₀ + k))
          = ∑' k : ℕ, (C_tot * q ^ N₀) * q ^ k := by
              congr 1; ext k; rw [pow_add]; ring
        _ = (C_tot * q ^ N₀) * ∑' k : ℕ, q ^ k := tsum_mul_left
        _ = C_tot * q ^ N₀ * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0.le hq1]
    rw [htsum_eq]
    exact hN₀_sum

/-! ### Hausdorff Dimension Zero of the Exceptional Set -/

/-- On any compact interval $[a, b]$ with $1 < a \le b$, the set of parameters $\lambda \in [a, b]$
failing `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty` has Hausdorff dimension zero. -/
theorem dimH_not_hasErdosKahaneDiophantineProperty_Icc {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    dimH {lam ∈ Set.Icc a b | ¬ HasErdosKahaneDiophantineProperty lam} = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun d hd _ ↦ ?_
  rw [zero_add]
  have hs : (0 : ℝ) < (d : ℝ) := NNReal.coe_pos.mpr hd
  have hmeas : μH[(d : ℝ)] {lam ∈ Set.Icc a b | ¬ HasErdosKahaneDiophantineProperty lam} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.zero_ne_top
      (hausdorffMeasure_not_hasErdosKahaneDiophantineProperty_Icc_le_zero ha hab hs)
  exact (dimH_le_of_hausdorffMeasure_ne_top hmeas).trans_eq (by simp)

/-- The Erdős–Kahane exceptional set `PaperLib.Dynamics.erdosKahaneExceptionalSet` of contraction
ratios in $(0, 1)$ has Hausdorff dimension zero. -/
theorem dimH_erdosKahaneExceptionalSet : dimH erdosKahaneExceptionalSet = 0 := by
  let a : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  let B : ℕ → Set ℝ := fun k ↦
    {lam ∈ Set.Icc (a k) (b k) | ¬ HasErdosKahaneDiophantineProperty lam}
  have hsub : erdosKahaneExceptionalSet ⊆ ⋃ k : ℕ, Inv.inv '' B k := by
    intro ρ hρ
    rw [mem_erdosKahaneExceptionalSet_iff] at hρ
    have hρ0 : 0 < ρ := hρ.1.1
    have hρ1 : ρ < 1 := hρ.1.2
    have hlam_gt : 1 < ρ⁻¹ := one_lt_inv₀ hρ0 |>.mpr hρ1
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hlam_gt)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt ρ⁻¹
    let k : ℕ := max k₁ k₂
    refine Set.mem_iUnion.mpr ⟨k, ρ⁻¹, ⟨⟨?_, ?_⟩, hρ.2⟩, inv_inv ρ⟩
    · have hk1_le : (k₁ : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (le_max_left k₁ k₂)
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hk1_le
      dsimp [a]; linarith
    · have hk2_le : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
      dsimp [b]; linarith
  have hdim_img : ∀ k : ℕ, dimH (Inv.inv '' B k) = 0 := by
    intro k
    have ha : 1 < a k := by dsimp [a]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hab : a k ≤ b k := by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      dsimp [a, b]; linarith
    have hlip : LipschitzOnWith 1 (Inv.inv : ℝ → ℝ) (B k) := by
      intro x hx y hy
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx1 : 1 ≤ x := ha.le.trans hx.1.1
      have hy1 : 1 ≤ y := ha.le.trans hy.1.1
      have hx_pos : 0 < x := by linarith
      have hy_pos : 0 < y := by linarith
      rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hx_pos.ne' hy_pos.ne', abs_div, abs_sub_comm,
        abs_of_pos (mul_pos hx_pos hy_pos)]
      exact div_le_self (abs_nonneg _) (by nlinarith)
    refine le_antisymm ?_ bot_le
    calc dimH (Inv.inv '' B k)
        ≤ dimH (B k) := hlip.dimH_image_le
      _ = 0 := dimH_not_hasErdosKahaneDiophantineProperty_Icc ha hab
  refine le_antisymm ?_ bot_le
  calc dimH erdosKahaneExceptionalSet
      ≤ dimH (⋃ k : ℕ, Inv.inv '' B k) := dimH_mono hsub
    _ = ⨆ k : ℕ, dimH (Inv.inv '' B k) := dimH_iUnion (fun k ↦ Inv.inv '' B k)
    _ = 0 := by simp_rw [hdim_img]; simp

/-! ### Polynomial Fourier Decay from the Erdős–Kahane Property -/

private lemma distInt_abs (β : ℝ) : Real.distInt |β| = Real.distInt β := by
  rcases le_total 0 β with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.distInt_neg]

/-- If $\rho \in (0, 1)$ satisfies `PaperLib.Dynamics.HasErdosKahaneDiophantineProperty ρ⁻¹`, then
every non-degenerate homogeneous Bernoulli self-similar measure with contraction ratio $\rho$ has
polynomial Fourier decay. -/
theorem hasPolynomialFourierDecay_of_hasErdosKahaneDiophantineProperty
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hek : HasErdosKahaneDiophantineProperty ρ⁻¹)
    {t p : ι → ℝ} (ht : ∃ i j : ι, t i ≠ t j)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    MeasureTheory.HasPolynomialFourierDecay
      (bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p) := by
  classical
  obtain ⟨i₁, i₂, ht12⟩ := ht
  have hi12 : i₁ ≠ i₂ := fun h ↦ ht12 (by rw [h])
  let Δ : ℝ := |t i₂ - t i₁|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr ht12.symm)
  obtain ⟨δ, hδ_pos, ε, hε_pos, N₀, hN₀⟩ := hasErdosKahaneDiophantineProperty_iff.mp hek
  let δ₀ : ℝ := min δ (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by norm_num)
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  have hδ₀_le_q : δ₀ ≤ 1 / 4 := min_le_right _ _
  have hsin_pos : 0 < Real.sin (Real.pi * δ₀) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ₀_pos) ?_
    nlinarith [Real.pi_pos]
  let m : ℝ := min (p i₁) (p i₂)
  have hm_pos : 0 < m := lt_min (hp0 i₁) (hp0 i₂)
  have hp12_le : p i₁ + p i₂ ≤ 1 := by
    have hsub : ({i₁, i₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ (hp0 i).le)
    rw [Finset.sum_pair hi12, hp1] at hsum
    exact hsum
  have hm_le_half : m ≤ 1 / 2 := by
    have h1 : m ≤ p i₁ := min_le_left _ _
    have h2 : m ≤ p i₂ := min_le_right _ _
    linarith
  let c : ℝ := 1 - 2 * m ^ 2 * Real.sin (Real.pi * δ₀) ^ 2
  have hc_lt1 : c < 1 := by
    have : 0 < 2 * m ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 := by positivity
    dsimp [c]; linarith
  have hc_pos : 0 < c := by
    have hsin_le : Real.sin (Real.pi * δ₀) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hm2_le : 2 * m ^ 2 ≤ 1 / 2 := by nlinarith
    have hprod : 2 * m ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 ≤ 1 / 2 := by nlinarith
    dsimp [c]; linarith
  have hlogc_neg : Real.log c < 0 := Real.log_neg hc_pos hc_lt1
  have hρinv_gt1 : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hlogρinv_pos : 0 < Real.log ρ⁻¹ := Real.log_pos hρinv_gt1
  let α : ℝ := ε * (-Real.log c) / Real.log ρ⁻¹
  have hα_pos : 0 < α := by
    dsimp [α]
    exact div_pos (mul_pos hε_pos (neg_pos.mpr hlogc_neg)) hlogρinv_pos
  let T : ℝ := 2 * Real.pi * (ρ⁻¹) ^ N₀ / Δ
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let C : ℝ := Real.exp (ε * (-Real.log c)) * (Δ / (2 * Real.pi)) ^ (-α)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  rw [MeasureTheory.hasPolynomialFourierDecay_iff_eventually]
  refine ⟨T, hT_pos, α, hα_pos, C, hC_pos, ?_⟩
  intro ξ hξ
  let η : ℝ := -ξ / (2 * Real.pi)
  have hξ_eq : -2 * Real.pi * η = ξ := by
    dsimp [η]; field_simp [Real.pi_ne_zero]
  let τ : ℝ := |η| * Δ
  have hτ_eq : τ = (Δ / (2 * Real.pi)) * |ξ| := by
    dsimp [τ, η]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    ring
  have hτ_ge_pow : (ρ⁻¹) ^ N₀ ≤ τ := by
    rw [hτ_eq]
    have h1 : (ρ⁻¹) ^ N₀ = (Δ / (2 * Real.pi)) * T := by
      dsimp [T]; field_simp [Real.pi_ne_zero, hΔ_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hξ (by positivity)
  have hτ_ge1 : 1 ≤ τ := (one_le_pow₀ hρinv_gt1.le).trans hτ_ge_pow
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  let N : ℕ := ⌊Real.log τ / Real.log ρ⁻¹⌋₊
  have hN_ge : N₀ ≤ N := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogρinv_pos]
    calc (N₀ : ℝ) * Real.log ρ⁻¹ = Real.log ((ρ⁻¹) ^ N₀) := (Real.log_pow ρ⁻¹ N₀).symm
      _ ≤ Real.log τ := Real.log_le_log (pow_pos (by positivity) N₀) hτ_ge_pow
  let u : ℝ := ρ ^ N * τ
  have hu_Icc : u ∈ Set.Icc (1 : ℝ) ρ⁻¹ := by
    constructor
    · have hN_le : (N : ℝ) ≤ Real.log τ / Real.log ρ⁻¹ :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hτ_ge1) hlogρinv_pos.le)
      have hlog_le : Real.log ((ρ⁻¹) ^ N) ≤ Real.log τ := by
        rw [Real.log_pow]
        exact (le_div_iff₀ hlogρinv_pos).mp hN_le
      have hpow_le : (ρ⁻¹) ^ N ≤ τ :=
        (Real.log_le_log_iff (pow_pos (by positivity) N) hτ_pos).mp hlog_le
      calc (1 : ℝ) = ρ ^ N * (ρ⁻¹) ^ N := by rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow]
        _ ≤ ρ ^ N * τ := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hρ0.le N)
    · have hlt : Real.log τ / Real.log ρ⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog_lt : Real.log τ < Real.log ((ρ⁻¹) ^ (N + 1)) := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hlogρinv_pos).mp hlt
      have hpow_lt : τ < (ρ⁻¹) ^ (N + 1) :=
        (Real.log_lt_log_iff hτ_pos (pow_pos (by positivity) (N + 1))).mp hlog_lt
      have hmul_le : ρ ^ N * τ ≤ ρ ^ N * (ρ⁻¹) ^ (N + 1) :=
        mul_le_mul_of_nonneg_left hpow_lt.le (pow_nonneg hρ0.le N)
      refine hmul_le.trans_eq ?_
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow, one_mul]
  obtain ⟨S, hS_sub, hS_dist, hS_card⟩ := hN₀ N hN_ge u hu_Icc
  let s : Finset ℕ := S.image (fun j ↦ N - j)
  have hs_card : s.card = S.card := by
    refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
    have h1 : j₁ < N := Finset.mem_range.mp (hS_sub hj₁)
    have h2 : j₂ < N := Finset.mem_range.mp (hS_sub hj₂)
    omega
  have hchar_eq : ‖charFun (bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p) ξ‖ =
      ‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ : ι ↦ ρ) t p) η‖ := by
    rw [MeasureTheory.realMeasureFourier_eq_charFun, hξ_eq]
  rw [hchar_eq]
  have hprod_le := norm_realMeasureFourier_bernoulliSelfSimilarMeasure_le_prod
    (t := t) (fun i ↦ (hp0 i).le) hp1 hρ0 hρ1 s η
  have hfactor_le : ∀ n ∈ s, ‖digitChar p t (ρ ^ n * η)‖ ≤ c := by
    intro n hn
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hn
    have hjN : j < N := Finset.mem_range.mp (hS_sub hjS)
    have hdist_eq : Real.distInt ((ρ ^ (N - j) * η) * (t i₂ - t i₁)) =
        Real.distInt (u * (ρ⁻¹) ^ j) := by
      rw [← distInt_abs ((ρ ^ (N - j) * η) * (t i₂ - t i₁))]
      congr 1
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hρ0 _)]
      have hpow : ρ ^ (N - j) = ρ ^ N * (ρ⁻¹) ^ j := by
        have h1 : ρ ^ (N - j) * ρ ^ j = ρ ^ N := by rw [← pow_add, Nat.sub_add_cancel hjN.le]
        rw [inv_pow, ← h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hρ0.ne'), mul_one]
      dsimp [u, τ, Δ]
      rw [hpow]; ring
    have hdist_ge : δ₀ ≤ Real.distInt ((ρ ^ (N - j) * η) * (t i₂ - t i₁)) :=
      hδ₀_le_δ.trans (hdist_eq ▸ hS_dist j hjS)
    exact norm_digitChar_le_of_distInt (fun i ↦ (hp0 i).le) hp1 hi12 hδ₀_pos hdist_ge
  have hprod_c : (∏ n ∈ s, ‖digitChar p t (ρ ^ n * η)‖) ≤ c ^ s.card := by
    calc (∏ n ∈ s, ‖digitChar p t (ρ ^ n * η)‖)
        ≤ ∏ _n ∈ s, c := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor_le
      _ = c ^ s.card := Finset.prod_const c
  have hpow_le : c ^ s.card ≤ C * |ξ| ^ (-α) := by
    have h1 : c ^ s.card = Real.exp ((s.card : ℝ) * Real.log c) := by
      rw [Real.exp_nat_mul, Real.exp_log hc_pos]
    have h2 : (s.card : ℝ) * Real.log c ≤ ε * (N : ℝ) * Real.log c := by
      rw [hs_card]
      exact mul_le_mul_of_nonpos_right hS_card hlogc_neg.le
    have hN_gt : Real.log τ / Real.log ρ⁻¹ - 1 < (N : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.log τ / Real.log ρ⁻¹)]
    have h3 : ε * (N : ℝ) * Real.log c ≤
        ε * (Real.log τ / Real.log ρ⁻¹ - 1) * Real.log c := by
      have hεlogc : ε * Real.log c < 0 := mul_neg_of_pos_of_neg hε_pos hlogc_neg
      have h3' : (ε * Real.log c) * (N : ℝ) ≤
          (ε * Real.log c) * (Real.log τ / Real.log ρ⁻¹ - 1) :=
        mul_le_mul_of_nonpos_left hN_gt.le hεlogc.le
      linarith
    have h4 : ε * (Real.log τ / Real.log ρ⁻¹ - 1) * Real.log c =
        ε * (-Real.log c) + (-α) * Real.log τ := by
      dsimp [α]; field_simp [hlogρinv_pos.ne']; ring
    have hξ_pos : 0 < |ξ| := lt_of_lt_of_le hT_pos hξ
    have h5 : Real.exp (ε * (-Real.log c) + (-α) * Real.log τ) = C * |ξ| ^ (-α) := by
      rw [Real.exp_add, mul_comm (-α), ← Real.rpow_def_of_pos hτ_pos, hτ_eq,
        Real.mul_rpow (by positivity) hξ_pos.le]
      dsimp [C]; ring
    rw [h1, ← h5]
    exact Real.exp_le_exp.mpr ((h2.trans h3).trans_eq h4)
  exact hprod_le.trans (hprod_c.trans hpow_le)

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Every reciprocal integer $n^{-1}$ with $n \ge 2$ belongs to
`PaperLib.Dynamics.erdosKahaneExceptionalSet`, since taking $u = 1$ yields $u n^j = n^j \in
\mathbb{Z}$ for every $j \in \mathbb{N}$. -/
theorem inv_nat_mem_erdosKahaneExceptionalSet {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ)⁻¹) ∈ erdosKahaneExceptionalSet := by
  rw [mem_erdosKahaneExceptionalSet_iff]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨⟨inv_pos.mpr hn_pos, inv_lt_one_of_one_lt₀ hn_gt1⟩, ?_⟩
  rw [inv_inv, hasErdosKahaneDiophantineProperty_iff]
  rintro ⟨δ, hδ_pos, ε, hε_pos, N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨S, _, hS_dist, hS_card⟩ := hN₀ N hN_ge 1 ⟨le_rfl, hn_gt1.le⟩
  have hS_ne : S.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hε_pos hN_pos) hS_card
    exact_mod_cast this
  obtain ⟨j, hjS⟩ := hS_ne
  have hdist0 : Real.distInt (1 * (n : ℝ) ^ j) = 0 := by
    rw [one_mul, ← Nat.cast_pow, Real.distInt_natCast]
  linarith [hS_dist j hjS]

/-- `PaperLib.Dynamics.erdosKahaneExceptionalSet` is nonempty (it contains $1/2$). -/
theorem erdosKahaneExceptionalSet_nonempty : erdosKahaneExceptionalSet.Nonempty :=
  ⟨((2 : ℕ) : ℝ)⁻¹, inv_nat_mem_erdosKahaneExceptionalSet le_rfl⟩

end PaperLib.Dynamics
