module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries
public import PaperLib.Combinatorics.Enumerative.PartitionTrace.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import TauCeti.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Symmetric Moment-Trace Dualities and Divided Hyperbolic Sine Logarithms

Develops symmetric partition-trace weights $\Psi_T$, $\Psi_V$, and $\Psi_{\mathrm{exp}}$, the
formal logarithms of `PaperLib.PowerSeries.dividedSinh R` and its half-rescaling, the
exponential trace formula
$[X^s] \exp(2 \sum_{j \ge 1} \Theta_j X^j / j!) = \mathrm{Tr}_s(\Psi_{\mathrm{exp}}; \Theta)$,
symmetric Laurent odd-moment vanishing, and the bidirectional Kang--Kim--Lee moment-trace
dualities over arbitrary commutative $\mathbb{Q}$-algebras (proved under standard Lean axioms).

## Main definitions

- `PaperLib.Nat.Partition.psiTWeight`: symmetric forward moment partition weight
  $\Psi_T(\beta)$.
- `PaperLib.Nat.Partition.psiVWeight`: symmetric Möbius-inversion partition weight
  $\Psi_V(\beta)$.
- `PaperLib.Nat.Partition.psiExpWeight`: exponential partition-trace weight
  $\Psi_{\mathrm{exp}}(\beta)$.

## Main results

- `PaperLib.Nat.Partition.psiExpWeight_eq_bellWeight_div`,
  `PaperLib.Nat.Partition.psiTWeight_eq_bellWeight_mul`,
  `PaperLib.Nat.Partition.psiVWeight_eq_mobius_bellWeight_mul`: bridges to
  `PaperLib.Nat.Partition.bellWeight` and `PaperLib.Nat.Partition.mobiusWeight`.
- `PaperLib.Nat.Partition.partitionTrace_one_psiTWeight`,
  `PaperLib.Nat.Partition.partitionTrace_two_psiTWeight`,
  `PaperLib.Nat.Partition.partitionTrace_one_psiVWeight`,
  `PaperLib.Nat.Partition.partitionTrace_two_psiVWeight`,
  `PaperLib.Nat.Partition.partitionTrace_one_psiExpWeight`,
  `PaperLib.Nat.Partition.partitionTrace_two_psiExpWeight`: degree-$1$ and degree-$2$ evaluations.
- `PaperLib.PowerSeries.logOf_dividedSinh`,
  `PaperLib.PowerSeries.logOf_rescale_half_dividedSinh`: formal logarithms of $\sinh(X)/X$ and
  $\sinh(X/2)/(X/2)$, with odd-degree coefficient vanishing.
- `PaperLib.PowerSeries.exp_subst_two_smul_egf_eq_sum_psiExpWeight`: exponential
  partition-trace expansion for $[X^s] \exp(2 \widehat{\mathcal{E}}(\Theta))$.
- `PaperLib.PowerSeries.kangKimLeeMomentTrace`,
  `PaperLib.PowerSeries.kangKimLeeMomentTrace_iff`,
  `PaperLib.PowerSeries.kangKimLeeMomentTrace_forward_iff_inverse`,
  `PaperLib.PowerSeries.kangKimLeeMomentTrace_of_logOf`,
  `PaperLib.PowerSeries.kangKimLeeMomentTrace_mul_forward`,
  `PaperLib.PowerSeries.kangKimLeeMomentTrace_of_unit_const`: bidirectional moment-trace
  dualities in normalized, logarithmic, and unit-scaled forms.
- `PaperLib.PowerSeries.sum_neg_mem_intCast_pow_mul_eq_zero_of_odd`,
  `PaperLib.PowerSeries.sum_laurentPolynomial_coeff_intCast_pow_eq_zero_of_odd`:
  odd-moment vanishing for symmetric integer sums and symmetric Laurent polynomials.

## References

- E. T. Bell, *Exponential Polynomials*, Ann. of Math. **35** (1934), 258--277,
  doi:10.2307/1968431.
- L. Comtet, *Advanced Combinatorics*, D. Reidel, 1974, doi:10.1007/978-94-010-2196-8.
- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  doi:10.1017/cbo9780511608650.
- G. E. Andrews, *Partitions, Durfee symbols, and the Atkin--Garvan moments of ranks*,
  Invent. Math. (2007), doi:10.1007/s00222-007-0043-4.
- K. Bringmann, K. Mahlburg, and R. C. Rhoades, *Asymptotics for rank and crank moments*,
  Bull. Lond. Math. Soc. (2011), doi:10.1112/blms/bdq129.
-/

public section

open scoped Finset Nat PowerSeries

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

/-! ### Symmetric Partition Trace Weights `Ψ_T`, `Ψ_V`, and `Ψ_exp` -/

section Weights

private lemma prod_Icc_indiscrete {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℕ → ℚ)
    (hf0 : ∀ k, f k 0 = 1) :
    (∏ k ∈ Finset.Icc 1 s, f k ((indiscrete s).parts.count k)) = f s 1 := by
  have hsne : s ≠ 0 := Nat.ne_of_gt hs
  rw [Finset.prod_eq_single s]
  · simp [indiscrete_parts hsne]
  · intro k _ hks
    simp [indiscrete_parts hsne, Multiset.count_singleton, ite_eq_right hks, hf0]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩) hnot

private lemma sum_Icc_count_parts {s : ℕ} (β : Nat.Partition s) :
    (∑ k ∈ Finset.Icc 1 s, β.parts.count k) = β.parts.card := by
  have hsub : β.parts.toFinset ⊆ Finset.Icc 1 s := fun k hk ↦ by
    rw [Multiset.mem_toFinset] at hk
    exact Finset.mem_Icc.mpr ⟨β.parts_pos hk, β.le_of_mem_parts hk⟩
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
    rw [Multiset.mem_toFinset] at hk; exact Multiset.count_eq_zero.mpr hk)]
  exact Multiset.toFinset_sum_count_eq β.parts

private lemma prod_Icc_two_pow_count {s : ℕ} (β : Nat.Partition s) :
    (∏ k ∈ Finset.Icc 1 s, (2 : ℚ) ^ (β.parts.count k)) = (2 : ℚ) ^ β.parts.card := by
  rw [Finset.prod_pow_eq_pow_sum, sum_Icc_count_parts]

private lemma prod_Icc_factorial_ratio {s : ℕ} (β : Nat.Partition s) :
    (∏ k ∈ Finset.Icc 1 s, ((k ! : ℚ) / ((2 * k)! : ℚ)) ^ (β.parts.count k)) =
      (∏ k ∈ Finset.Icc 1 s, ((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k)) /
        (∏ k ∈ Finset.Icc 1 s,
          ((β.parts.count k)! : ℚ) * ((2 * k)! : ℚ) ^ (β.parts.count k)) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk1 : ((β.parts.count k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((2 * k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow]; field_simp [hk1, hk2]

private lemma prod_Icc_denom_ne_zero {s : ℕ} (β : Nat.Partition s) (g : ℕ → ℕ)
    (hg : ∀ k, g k ≠ 0) :
    (∏ k ∈ Finset.Icc 1 s, ((β.parts.count k)! : ℚ) * (g k : ℚ) ^ (β.parts.count k)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hg k)))

/-- The symmetric moment partition weight
$\Psi_T(\beta) := (2s)! \prod_{k=1}^{s} \frac{2^{m_k(\beta)}}{m_k(\beta)! ((2k)!)^{m_k(\beta)}}$
for an integer partition $\beta \vdash s$. -/
def psiTWeight {s : ℕ} (β : Nat.Partition s) : ℚ :=
  ((2 * s)! : ℚ) * ∏ k ∈ Finset.Icc 1 s,
    (2 : ℚ) ^ (β.parts.count k) /
      (((β.parts.count k)! : ℚ) * ((2 * k)! : ℚ) ^ (β.parts.count k))

/-- Definitional unfolding of `PaperLib.Nat.Partition.psiTWeight`. -/
theorem psiTWeight_def {s : ℕ} (β : Nat.Partition s) :
    psiTWeight β = ((2 * s)! : ℚ) * ∏ k ∈ Finset.Icc 1 s,
      (2 : ℚ) ^ (β.parts.count k) /
        (((β.parts.count k)! : ℚ) * ((2 * k)! : ℚ) ^ (β.parts.count k)) := by rw [psiTWeight]

@[simp, grind =]
theorem psiTWeight_zero (β : Nat.Partition 0) : psiTWeight β = 1 := by simp [psiTWeight_def]

@[simp, grind =]
theorem psiTWeight_indiscrete {s : ℕ} (hs : 1 ≤ s) : psiTWeight (indiscrete s) = 2 := by
  rw [psiTWeight_def, prod_Icc_indiscrete hs
    (fun k m ↦ (2 : ℚ) ^ m / ((m ! : ℚ) * ((2 * k)! : ℚ) ^ m)) (fun _ ↦ by simp)]
  have hfac : ((2 * s)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul]; field_simp [hfac]

@[simp, grind =]
theorem psiTWeight_one (β : Nat.Partition 1) : psiTWeight β = 2 := by
  rw [Subsingleton.elim β (indiscrete 1), psiTWeight_indiscrete le_rfl]

@[simp, grind =]
theorem psiTWeight_ones_two : psiTWeight (TauCeti.Nat.Partition.ones 2) = 12 := by
  rw [psiTWeight_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), TauCeti.Nat.Partition.ones_parts]
  simp; norm_num [Nat.factorial]

/-- Degree-2 evaluations of `PaperLib.Nat.Partition.psiTWeight`. -/
theorem psiTWeight_two :
    psiTWeight (indiscrete 2) = 2 ∧ psiTWeight (TauCeti.Nat.Partition.ones 2) = 12 :=
  ⟨psiTWeight_indiscrete (by decide), psiTWeight_ones_two⟩

/-- The symmetric Möbius-inversion partition weight
$\Psi_V(\beta) := \frac{(2s)!}{2} \mu(\beta)
\prod_{k=1}^{s} \frac{1}{m_k(\beta)! ((2k)!)^{m_k(\beta)}}$
for an integer partition $\beta \vdash s$. -/
def psiVWeight {s : ℕ} (β : Nat.Partition s) : ℚ :=
  (((2 * s)! : ℚ) / 2) * (mobiusWeight β : ℚ) * ∏ k ∈ Finset.Icc 1 s,
    (1 : ℚ) / (((β.parts.count k)! : ℚ) * ((2 * k)! : ℚ) ^ (β.parts.count k))

/-- Definitional unfolding of `PaperLib.Nat.Partition.psiVWeight`. -/
theorem psiVWeight_def {s : ℕ} (β : Nat.Partition s) :
    psiVWeight β = (((2 * s)! : ℚ) / 2) * (mobiusWeight β : ℚ) * ∏ k ∈ Finset.Icc 1 s,
      (1 : ℚ) / (((β.parts.count k)! : ℚ) * ((2 * k)! : ℚ) ^ (β.parts.count k)) := by
  rw [psiVWeight]

@[simp, grind =]
theorem psiVWeight_zero (β : Nat.Partition 0) : psiVWeight β = 1 / 2 := by simp [psiVWeight_def]

@[simp, grind =]
theorem psiVWeight_indiscrete {s : ℕ} (hs : 1 ≤ s) : psiVWeight (indiscrete s) = 1 / 2 := by
  rw [psiVWeight_def, mobiusWeight_indiscrete, Int.cast_one, mul_one, prod_Icc_indiscrete hs
    (fun k m ↦ (1 : ℚ) / ((m ! : ℚ) * ((2 * k)! : ℚ) ^ m)) (fun _ ↦ by simp)]
  have hfac : ((2 * s)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul]; field_simp [hfac]

@[simp, grind =]
theorem psiVWeight_one (β : Nat.Partition 1) : psiVWeight β = 1 / 2 := by
  rw [Subsingleton.elim β (indiscrete 1), psiVWeight_indiscrete le_rfl]

@[simp, grind =]
theorem psiVWeight_ones_two : psiVWeight (TauCeti.Nat.Partition.ones 2) = -3 / 2 := by
  rw [psiVWeight_def, mobiusWeight_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), TauCeti.Nat.Partition.ones_parts]
  simp; norm_num [Nat.factorial]

/-- Degree-2 evaluations of `PaperLib.Nat.Partition.psiVWeight`. -/
theorem psiVWeight_two :
    psiVWeight (indiscrete 2) = 1 / 2 ∧ psiVWeight (TauCeti.Nat.Partition.ones 2) = -3 / 2 :=
  ⟨psiVWeight_indiscrete (by decide), psiVWeight_ones_two⟩

/-- The exponential-factor partition weight
$\Psi_{\mathrm{exp}}(\beta) :=
\prod_{k=1}^{s} \frac{2^{m_k(\beta)}}{m_k(\beta)! (k!)^{m_k(\beta)}}$
for an integer partition $\beta \vdash s$. -/
def psiExpWeight {s : ℕ} (β : Nat.Partition s) : ℚ :=
  ∏ k ∈ Finset.Icc 1 s,
    (2 : ℚ) ^ (β.parts.count k) /
      (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k))

/-- Definitional unfolding of `PaperLib.Nat.Partition.psiExpWeight`. -/
theorem psiExpWeight_def {s : ℕ} (β : Nat.Partition s) :
    psiExpWeight β = ∏ k ∈ Finset.Icc 1 s,
      (2 : ℚ) ^ (β.parts.count k) /
        (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k)) := by rw [psiExpWeight]

@[simp, grind =]
theorem psiExpWeight_zero (β : Nat.Partition 0) : psiExpWeight β = 1 := by simp [psiExpWeight_def]

@[simp, grind =]
theorem psiExpWeight_indiscrete {s : ℕ} (hs : 1 ≤ s) :
    psiExpWeight (indiscrete s) = 2 / (s ! : ℚ) := by
  rw [psiExpWeight_def, prod_Icc_indiscrete hs
    (fun k m ↦ (2 : ℚ) ^ m / ((m ! : ℚ) * (k ! : ℚ) ^ m)) (fun _ ↦ by simp)]
  simp

@[simp, grind =]
theorem psiExpWeight_one (β : Nat.Partition 1) : psiExpWeight β = 2 := by
  rw [Subsingleton.elim β (indiscrete 1), psiExpWeight_indiscrete le_rfl]; norm_num

@[simp, grind =]
theorem psiExpWeight_ones_two : psiExpWeight (TauCeti.Nat.Partition.ones 2) = 2 := by
  rw [psiExpWeight_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), TauCeti.Nat.Partition.ones_parts]
  simp; norm_num [Nat.factorial]

/-- Degree-2 evaluations of `PaperLib.Nat.Partition.psiExpWeight`. -/
theorem psiExpWeight_two :
    psiExpWeight (indiscrete 2) = 1 ∧ psiExpWeight (TauCeti.Nat.Partition.ones 2) = 2 :=
  ⟨by rw [psiExpWeight_indiscrete (by decide)]; norm_num [Nat.factorial], psiExpWeight_ones_two⟩

/-- Bridge expressing `PaperLib.Nat.Partition.psiExpWeight` in terms of
`PaperLib.Nat.Partition.bellWeight`:
$\Psi_{\mathrm{exp}}(\beta) = \frac{2^{\ell(\beta)} \Psi_B(\beta)}{s!}$. -/
theorem psiExpWeight_eq_bellWeight_div {s : ℕ} (β : Nat.Partition s) :
    psiExpWeight β = (bellWeight β : ℚ) * (2 : ℚ) ^ β.parts.card / (s ! : ℚ) := by
  have hD := prod_Icc_denom_ne_zero β Nat.factorial Nat.factorial_ne_zero
  have hs : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [psiExpWeight_def, bellWeight_cast_rat, Finset.prod_div_distrib, prod_Icc_two_pow_count]
  field_simp [hD, hs]

/-- Bridge expressing `PaperLib.Nat.Partition.psiTWeight` in terms of
`PaperLib.Nat.Partition.bellWeight`. -/
theorem psiTWeight_eq_bellWeight_mul {s : ℕ} (β : Nat.Partition s) :
    psiTWeight β = (bellWeight β : ℚ) * (((2 * s)! : ℚ) / (s ! : ℚ) * (2 : ℚ) ^ β.parts.card *
      ∏ k ∈ Finset.Icc 1 s, ((k ! : ℚ) / ((2 * k)! : ℚ)) ^ (β.parts.count k)) := by
  have hD := prod_Icc_denom_ne_zero β Nat.factorial Nat.factorial_ne_zero
  have h2D := prod_Icc_denom_ne_zero β (fun k ↦ (2 * k)!) (fun _ ↦ Nat.factorial_ne_zero _)
  have hs : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [psiTWeight_def, bellWeight_cast_rat, Finset.prod_div_distrib, prod_Icc_two_pow_count,
    prod_Icc_factorial_ratio]
  field_simp [hD, hs, h2D]

/-- Bridge expressing `PaperLib.Nat.Partition.psiVWeight` in terms of
`PaperLib.Nat.Partition.mobiusWeight` and `PaperLib.Nat.Partition.bellWeight`. -/
theorem psiVWeight_eq_mobius_bellWeight_mul {s : ℕ} (β : Nat.Partition s) :
    psiVWeight β = (mobiusWeight β : ℚ) * (bellWeight β : ℚ) *
      (((2 * s)! : ℚ) / (2 * (s ! : ℚ)) *
        ∏ k ∈ Finset.Icc 1 s, ((k ! : ℚ) / ((2 * k)! : ℚ)) ^ (β.parts.count k)) := by
  have hD := prod_Icc_denom_ne_zero β Nat.factorial Nat.factorial_ne_zero
  have h2D := prod_Icc_denom_ne_zero β (fun k ↦ (2 * k)!) (fun _ ↦ Nat.factorial_ne_zero _)
  have hs : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [psiVWeight_def, bellWeight_cast_rat, Finset.prod_div_distrib, Finset.prod_const_one,
    prod_Icc_factorial_ratio]
  field_simp [hD, hs, h2D]

end Weights

/-! ### Explicit Degree-1 and Degree-2 Trace Expansions -/

section LowDegreeTraces

private lemma partitionTrace_one_eq {R : Type*} [CommRing R] (Ψ : Nat.Partition 1 → R)
    (F : ℕ → R) : partitionTrace 1 Ψ F = Ψ (indiscrete 1) * F 1 := by
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {indiscrete 1} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim p (indiscrete 1)
  rw [partitionTrace_def, huniv, Finset.sum_singleton, monomial_indiscrete le_rfl]

private lemma partitionTrace_two_eq {R : Type*} [CommRing R] (Ψ : Nat.Partition 2 → R)
    (F : ℕ → R) :
    partitionTrace 2 Ψ F =
      Ψ (indiscrete 2) * F 2 + Ψ (TauCeti.Nat.Partition.ones 2) * F 1 ^ 2 := by
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) =
      {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hcard_le := p.card_parts_le
    have hcard_pos : 0 < p.parts.card := Multiset.card_pos.mpr fun h0 ↦ by
      have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
    rcases (by omega : p.parts.card = 1 ∨ p.parts.card = 2) with h1 | h2
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
      have ha2 : a = 2 := by simpa [ha] using p.parts_sum
      exact Or.inl (Nat.Partition.ext (by rw [ha, ha2, indiscrete_parts (by decide)]))
    · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2
      have ha1 : 1 ≤ a := p.parts_pos (by simp [hab])
      have hb1 : 1 ≤ b := p.parts_pos (by simp [hab])
      have hsum : a + b = 2 := by simpa [hab] using p.parts_sum
      exact Or.inr (Nat.Partition.ext (by
        rw [hab, show a = 1 by omega, show b = 1 by omega,
          TauCeti.Nat.Partition.ones_parts]; rfl))
  have hne : indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := fun heq ↦ by
    have := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) heq
    simp [indiscrete_parts, TauCeti.Nat.Partition.ones_parts] at this
  rw [partitionTrace_def, huniv, Finset.sum_pair hne, monomial_indiscrete (by decide)]
  congr 1; simp [monomial_def, TauCeti.Nat.Partition.ones_parts, pow_two]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Degree-1 trace expansion for `PaperLib.Nat.Partition.psiTWeight`:
$\mathrm{Tr}_1(\Psi_T; F) = 2 F(1)$. -/
theorem partitionTrace_one_psiTWeight (F : ℕ → R) :
    partitionTrace 1 (fun β ↦ algebraMap ℚ R (psiTWeight β)) F = 2 * F 1 := by
  rw [partitionTrace_one_eq, psiTWeight_indiscrete le_rfl, map_ofNat]

/-- Degree-2 trace expansion for `PaperLib.Nat.Partition.psiTWeight`:
$\mathrm{Tr}_2(\Psi_T; F) = 2 F(2) + 12 F(1)^2$. -/
theorem partitionTrace_two_psiTWeight (F : ℕ → R) :
    partitionTrace 2 (fun β ↦ algebraMap ℚ R (psiTWeight β)) F = 2 * F 2 + 12 * F 1 ^ 2 := by
  rw [partitionTrace_two_eq, psiTWeight_indiscrete (by decide), psiTWeight_ones_two,
    map_ofNat, map_ofNat]

/-- Degree-1 trace expansion for `PaperLib.Nat.Partition.psiVWeight`:
$\mathrm{Tr}_1(\Psi_V; F) = \frac{1}{2} F(1)$. -/
theorem partitionTrace_one_psiVWeight (F : ℕ → R) :
    partitionTrace 1 (fun β ↦ algebraMap ℚ R (psiVWeight β)) F =
      algebraMap ℚ R (1 / 2) * F 1 := by
  rw [partitionTrace_one_eq, psiVWeight_indiscrete le_rfl]

/-- Degree-2 trace expansion for `PaperLib.Nat.Partition.psiVWeight`:
$\mathrm{Tr}_2(\Psi_V; F) = \frac{1}{2} F(2) - \frac{3}{2} F(1)^2$. -/
theorem partitionTrace_two_psiVWeight (F : ℕ → R) :
    partitionTrace 2 (fun β ↦ algebraMap ℚ R (psiVWeight β)) F =
      algebraMap ℚ R (1 / 2) * F 2 - algebraMap ℚ R (3 / 2) * F 1 ^ 2 := by
  rw [partitionTrace_two_eq, psiVWeight_indiscrete (by decide), psiVWeight_ones_two,
    show (-3 / 2 : ℚ) = -(3 / 2 : ℚ) by norm_num, map_neg]; ring

/-- Degree-1 trace expansion for `PaperLib.Nat.Partition.psiExpWeight`:
$\mathrm{Tr}_1(\Psi_{\mathrm{exp}}; F) = 2 F(1)$. -/
theorem partitionTrace_one_psiExpWeight (F : ℕ → R) :
    partitionTrace 1 (fun β ↦ algebraMap ℚ R (psiExpWeight β)) F = 2 * F 1 := by
  rw [partitionTrace_one_eq, psiExpWeight_indiscrete le_rfl, Nat.factorial_one, Nat.cast_one,
    div_one, map_ofNat]

/-- Degree-2 trace expansion for `PaperLib.Nat.Partition.psiExpWeight`:
$\mathrm{Tr}_2(\Psi_{\mathrm{exp}}; F) = F(2) + 2 F(1)^2$. -/
theorem partitionTrace_two_psiExpWeight (F : ℕ → R) :
    partitionTrace 2 (fun β ↦ algebraMap ℚ R (psiExpWeight β)) F = F 2 + 2 * F 1 ^ 2 := by
  rw [partitionTrace_two_eq, psiExpWeight_two.1, psiExpWeight_ones_two, map_one, one_mul,
    map_ofNat]

end LowDegreeTraces

/-! ### Private Doubling Bijection `β ↦ 2β` for Even-Supported Partition Traces -/

section DoublingBijection

private def doublePartition {s : ℕ} (β : Nat.Partition s) : Nat.Partition (2 * s) where
  parts := β.parts.map (2 * ·)
  parts_pos hi := by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.mul_pos (by decide) (β.parts_pos hk)
  parts_sum := by rw [Multiset.sum_map_mul_left]; simp [β.parts_sum]

private lemma doublePartition_injective (s : ℕ) :
    Function.Injective (doublePartition (s := s)) := fun _ _ h ↦
  Nat.Partition.ext (Multiset.map_injective
    (fun _ _ hab ↦ Nat.eq_of_mul_eq_mul_left (by decide) hab) (congrArg Nat.Partition.parts h))

private lemma exists_doublePartition_of_even {s : ℕ} {α : Nat.Partition (2 * s)}
    (hα : ∀ j ∈ α.parts, Even j) : ∃ β : Nat.Partition s, doublePartition β = α := by
  have h2map : (α.parts.map (· / 2)).map (2 * ·) = α.parts := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' α.parts]
    exact Multiset.map_congr rfl fun j hj ↦ by obtain ⟨r, rfl⟩ := hα j hj; dsimp; omega
  have hsum : (α.parts.map (· / 2)).sum = s := by
    have h1 : ((α.parts.map (· / 2)).map (2 * ·)).sum = 2 * (α.parts.map (· / 2)).sum := by
      rw [Multiset.sum_map_mul_left]; simp
    rw [h2map, α.parts_sum] at h1; omega
  refine ⟨⟨α.parts.map (· / 2), fun hk ↦ ?_, hsum⟩, Nat.Partition.ext h2map⟩
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hk
  obtain ⟨r, hr⟩ := hα j hj; have := α.parts_pos hj; omega

private lemma count_doublePartition_two_mul {s : ℕ} (β : Nat.Partition s) (k : ℕ) :
    (doublePartition β).parts.count (2 * k) = β.parts.count k :=
  Multiset.count_map_eq_count' (2 * ·) β.parts
    (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h) k

private lemma count_doublePartition_of_odd {s : ℕ} (β : Nat.Partition s) {j : ℕ} (hj : Odd j) :
    (doublePartition β).parts.count j = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem; obtain ⟨k, _, hkj⟩ := Multiset.mem_map.mp hmem; rw [← hkj] at hj
  exact (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩) hj

private lemma bellWeight_doublePartition_rat {s : ℕ} (β : Nat.Partition s) :
    (bellWeight (doublePartition β) : ℚ) =
      ((2 * s)! : ℚ) * ∏ k ∈ Finset.Icc 1 s,
        (1 : ℚ) / (((β.parts.count k)! : ℚ) * ((2 * k)! : ℚ) ^ (β.parts.count k)) := by
  rw [bellWeight_cast_rat (doublePartition β), div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  have hsub : Finset.image (2 * ·) (Finset.Icc 1 s) ⊆ Finset.Icc 1 (2 * s) := fun j hj ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; rw [Finset.mem_Icc] at hk ⊢; omega
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [count_doublePartition_two_mul, one_div]
  · intro j hj hnot
    have hj_odd : Odd j := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hnot <|
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩
    rw [count_doublePartition_of_odd β hj_odd]; simp

private lemma psiTWeight_eq_two_pow_mul_bellWeight_double {s : ℕ} (β : Nat.Partition s) :
    psiTWeight β = (2 : ℚ) ^ β.parts.card * (bellWeight (doublePartition β) : ℚ) := by
  rw [psiTWeight_def, bellWeight_doublePartition_rat, Finset.prod_div_distrib,
    prod_Icc_two_pow_count, Finset.prod_div_distrib, Finset.prod_const_one]; ring

private lemma mobius_mul_bellWeight_double {s : ℕ} (β : Nat.Partition s) :
    (mobiusWeight (doublePartition β) : ℚ) * (bellWeight (doublePartition β) : ℚ) =
      2 * psiVWeight β := by
  have hcard : (doublePartition β).parts.card = β.parts.card := Multiset.card_map _ _
  rw [mobiusWeight_def, psiVWeight_def, mobiusWeight_def, hcard, bellWeight_doublePartition_rat]
  ring

private lemma partitionTrace_two_mul_of_odd_eq_zero {R : Type*} [CommRing R] (s : ℕ)
    (Ψ : Nat.Partition (2 * s) → R) {F : ℕ → R} (hF : ∀ k, F (2 * k + 1) = 0) :
    partitionTrace (2 * s) Ψ F =
      partitionTrace s (fun β ↦ Ψ (doublePartition β)) (fun k ↦ F (2 * k)) := by
  classical
  rw [partitionTrace_def, partitionTrace_def, ← Finset.sum_subset
    (Finset.subset_univ (Finset.image (doublePartition (s := s)) Finset.univ))]
  · rw [Finset.sum_image (fun β₁ _ β₂ _ h ↦ doublePartition_injective s h)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [monomial_def, doublePartition, Multiset.map_map, Function.comp_def]
  · intro α _ hnot
    have hnot_even : ¬ ∀ j ∈ α.parts, Even j := fun hev ↦ by
      obtain ⟨β, rfl⟩ := exists_doublePartition_of_even hev
      exact hnot (Finset.mem_image.mpr ⟨β, Finset.mem_univ β, rfl⟩)
    push Not at hnot_even; obtain ⟨j, hj, k, rfl⟩ := hnot_even
    rw [show monomial F α = 0 by
      rw [monomial_def]; exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨2 * k + 1, hj, hF k⟩),
      mul_zero]

end DoublingBijection

end PaperLib.Nat.Partition

/-! ### Divided Hyperbolic Sine Logarithms and Moment-Trace Theorems -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section DividedSinhLogarithm

private lemma logOf_rescale_local {A : Type*} [CommRing A] [Algebra ℚ A] (c : A)
    {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    logOf (rescale c f) = rescale c (logOf f) := by
  have : HasUniqueDiv A := .of_module_rat A
  have hcc : constantCoeff (rescale c f) = 1 := by rw [constantCoeff_rescale, hf]
  have hunit : IsUnit (rescale c f) :=
    isUnit_iff_constantCoeff.mpr (by rw [hcc]; exact isUnit_one)
  refine derivative.ext (hunit.mul_right_cancel ?_)
    (by rw [constantCoeff_logOf hcc, constantCoeff_rescale, constantCoeff_logOf hf])
  rw [← logDeriv_def, logDeriv_mul _ hcc, derivative_rescale, derivative_rescale]
  have hmul := congrArg (rescale c) (logDeriv_mul f hf)
  rw [map_mul, logDeriv_def] at hmul; rw [mul_assoc, hmul]

/-- **Formal logarithm of the divided hyperbolic sine series**:
$\log(\sinh(X)/X) = \sum_{m \ge 1} \frac{2^{2m} B_{2m}}{2m \cdot (2m)!} X^{2m}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem logOf_dividedSinh (R : Type*) [CommRing R] [Algebra ℚ R] :
    logOf (PaperLib.PowerSeries.dividedSinh R) =
      mk fun k ↦ if k = 0 then 0 else if Even k then
        algebraMap ℚ R ((2 : ℚ) ^ k * bernoulli k / ((k : ℚ) * (k ! : ℚ))) else 0 := by
  rw [← PaperLib.PowerSeries.rescale_two_dividedExp_mul_rescale_neg_one_exp,
    logOf_mul (by simp) (by simp), PaperLib.PowerSeries.logOf_rescale_dividedExp,
    PaperLib.PowerSeries.logOf_rescale_exp]
  ext (_ | _ | k)
  · simp
  · simp only [map_add, coeff_mk, coeff_C_mul, coeff_X, zero_add, one_ne_zero, ↓reduceIte,
      pow_one, bernoulli'_one, mul_one, Nat.not_even_one, Nat.factorial_one, Nat.cast_one]
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul,
      show (2 : ℚ) * (1 / 2 / 1) = 1 by norm_num, map_one, add_neg_cancel]
  · rw [show k + 1 + 1 = k + 2 by rfl, map_add, coeff_mk, coeff_mk, coeff_C_mul, coeff_X,
      ite_eq_right (by omega : k + 2 ≠ 0), ite_eq_right (by omega : k + 2 ≠ 0),
      ite_eq_right (by omega : k + 2 ≠ 1), mul_zero, add_zero,
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega : k + 2 ≠ 1)]
    rcases Nat.even_or_odd (k + 2) with hev | hodd
    · rw [ite_eq_left hev, ← map_ofNat (algebraMap ℚ R) 2, ← map_pow, ← map_mul]
      congr 1; push_cast; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), bernoulli_eq_zero_of_odd hodd (by omega)]
      simp

/-- Coefficient extraction for `PowerSeries.logOf (PaperLib.PowerSeries.dividedSinh R)`. -/
@[simp, grind =]
theorem coeff_logOf_dividedSinh (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    coeff k (logOf (PaperLib.PowerSeries.dividedSinh R)) =
      if k = 0 then 0 else if Even k then
        algebraMap ℚ R ((2 : ℚ) ^ k * bernoulli k / ((k : ℚ) * (k ! : ℚ))) else 0 := by
  rw [logOf_dividedSinh, coeff_mk]

/-- Even-degree coefficient of `PowerSeries.logOf (PaperLib.PowerSeries.dividedSinh R)`
for `1 ≤ m`. -/
theorem coeff_logOf_dividedSinh_two_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) :
    coeff (2 * m) (logOf (PaperLib.PowerSeries.dividedSinh R)) =
      algebraMap ℚ R ((2 : ℚ) ^ (2 * m) * bernoulli (2 * m) /
        (2 * (m : ℚ) * ((2 * m)! : ℚ))) := by
  rw [coeff_logOf_dividedSinh, ite_eq_right (by omega), ite_eq_left (even_two_mul m)]
  congr 1; push_cast; ring

/-- Odd-degree coefficients of `PowerSeries.logOf (PaperLib.PowerSeries.dividedSinh R)` vanish. -/
theorem coeff_logOf_dividedSinh_two_mul_add_one (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) : coeff (2 * m + 1) (logOf (PaperLib.PowerSeries.dividedSinh R)) = 0 := by
  rw [coeff_logOf_dividedSinh, ite_eq_right (by omega),
    ite_eq_right (Nat.not_even_two_mul_add_one m)]

/-- Vanishing of odd-degree coefficients of
`PowerSeries.logOf (PaperLib.PowerSeries.dividedSinh R)`. -/
theorem coeff_logOf_dividedSinh_of_odd (R : Type*) [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : Odd k) : coeff k (logOf (PaperLib.PowerSeries.dividedSinh R)) = 0 := by
  obtain ⟨m, rfl⟩ := hk; exact coeff_logOf_dividedSinh_two_mul_add_one R m

/-- **Formal logarithm of the half-rescaled divided hyperbolic sine series**:
$\log\bigl(\frac{\sinh(X/2)}{X/2}\bigr) = \sum_{m \ge 1} \frac{B_{2m}}{2m \cdot (2m)!} X^{2m}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem logOf_rescale_half_dividedSinh (R : Type*) [CommRing R] [Algebra ℚ R] :
    logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) =
      mk fun k ↦ if k = 0 then 0 else if Even k then
        algebraMap ℚ R (bernoulli k / ((k : ℚ) * (k ! : ℚ))) else 0 := by
  rw [logOf_rescale_local (algebraMap ℚ R (1 / 2)) PaperLib.PowerSeries.constantCoeff_dividedSinh,
    logOf_dividedSinh]
  ext k; rw [coeff_rescale, coeff_mk, coeff_mk]
  split_ifs with hk0 hev
  · simp
  · rw [← map_pow, ← map_mul]; congr 1
    have h2 : (1 / 2 : ℚ) ^ k * (2 : ℚ) ^ k = 1 := by
      rw [← mul_pow, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_pow]
    rw [show (1 / 2 : ℚ) ^ k * ((2 : ℚ) ^ k * bernoulli k / ((k : ℚ) * (k ! : ℚ))) =
        ((1 / 2 : ℚ) ^ k * (2 : ℚ) ^ k) * bernoulli k / ((k : ℚ) * (k ! : ℚ)) by ring, h2, one_mul]
  · simp

/-- Coefficient extraction for
`PowerSeries.logOf (PowerSeries.rescale (algebraMap ℚ R (1 / 2))
  (PaperLib.PowerSeries.dividedSinh R))`. -/
theorem coeff_logOf_rescale_half_dividedSinh (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    coeff k (logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R))) =
      if k = 0 then 0 else if Even k then
        algebraMap ℚ R (bernoulli k / ((k : ℚ) * (k ! : ℚ))) else 0 := by
  rw [logOf_rescale_half_dividedSinh, coeff_mk]

/-- Even-degree coefficient of
`PowerSeries.logOf (PowerSeries.rescale (algebraMap ℚ R (1 / 2))
  (PaperLib.PowerSeries.dividedSinh R))`
for `1 ≤ m`. -/
theorem coeff_logOf_rescale_half_dividedSinh_two_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) :
    coeff (2 * m) (logOf (rescale (algebraMap ℚ R (1 / 2))
        (PaperLib.PowerSeries.dividedSinh R))) =
      algebraMap ℚ R (bernoulli (2 * m) / (2 * (m : ℚ) * ((2 * m)! : ℚ))) := by
  rw [coeff_logOf_rescale_half_dividedSinh, ite_eq_right (by omega),
    ite_eq_left (even_two_mul m)]
  congr 1; push_cast; ring

/-- Odd-degree coefficients of `logOf (rescale (1/2) (dividedSinh R))` vanish. -/
theorem coeff_logOf_rescale_half_dividedSinh_two_mul_add_one (R : Type*) [CommRing R]
    [Algebra ℚ R] (m : ℕ) :
    coeff (2 * m + 1)
      (logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R))) = 0 := by
  rw [coeff_logOf_rescale_half_dividedSinh, ite_eq_right (by omega),
    ite_eq_right (Nat.not_even_two_mul_add_one m)]

/-- Vanishing of odd-degree coefficients of `logOf (rescale (1/2) (dividedSinh R))`. -/
theorem coeff_logOf_rescale_half_dividedSinh_of_odd (R : Type*) [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : Odd k) :
    coeff k
      (logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R))) = 0 := by
  obtain ⟨m, rfl⟩ := hk; exact coeff_logOf_rescale_half_dividedSinh_two_mul_add_one R m

end DividedSinhLogarithm

/-! ### Exponential Partition Trace with Weight `Ψ_exp` -/

section ExpTrace

private lemma inv_factorial_mul_factorial_rat_cast (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) : algebraMap ℚ R (1 / (n ! : ℚ)) * (n ! : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n !, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one]

private lemma monomial_const_mul {R : Type*} [CommSemiring R] (c : R) (F : ℕ → R) {s : ℕ}
    (β : Nat.Partition s) :
    PaperLib.Nat.Partition.monomial (fun k ↦ c * F k) β =
      c ^ β.parts.card * PaperLib.Nat.Partition.monomial F β := by
  suffices h : ∀ t : Multiset ℕ, (t.map (fun k ↦ c * F k)).prod = c ^ t.card * (t.map F).prod by
    simpa only [PaperLib.Nat.Partition.monomial_def] using h β.parts
  intro t; induction t using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]; ring

private lemma two_smul_egf_eq_egf {R : Type*} [CommRing R] [Algebra ℚ R] (Θ : ℕ → R) :
    (2 : R) • egf Θ = egf (fun j ↦ 2 * Θ j) := by
  ext n; rw [coeff_smul, coeff_egf, coeff_egf, smul_eq_mul]; ring

/-- **Exponential partition-trace expansion**: for any commutative $\mathbb{Q}$-algebra $R$ and
any sequence $\Theta : \mathbb{N} \to R$ with $\Theta(0) = 0$,
$[X^s] \exp\bigl(2 \sum_{j \ge 1} \Theta(j) \frac{X^j}{j!}\bigr) =
\mathrm{Tr}_s(\Psi_{\mathrm{exp}}; \Theta)$ for every $s \in \mathbb{N}$. -/
theorem exp_subst_two_smul_egf_eq_sum_psiExpWeight {R : Type*} [CommRing R] [Algebra ℚ R]
    {Θ : ℕ → R} (hΘ0 : Θ 0 = 0) (s : ℕ) :
    coeff s ((exp R).subst ((2 : R) • egf Θ)) =
      PaperLib.Nat.Partition.partitionTrace s
        (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiExpWeight β)) Θ := by
  have hbell := factorial_smul_coeff_exp_subst_egf_eq_completeBell (R := R) (J := fun j ↦ 2 * Θ j)
    (by simp [hΘ0]) s
  rw [← two_smul_egf_eq_egf Θ] at hbell
  have hmul := congrArg (algebraMap ℚ R (1 / (s ! : ℚ)) * ·) hbell
  rw [← mul_assoc, inv_factorial_mul_factorial_rat_cast, one_mul] at hmul
  rw [hmul, PaperLib.Nat.Partition.completeBell_def, PaperLib.Nat.Partition.partitionTrace_def,
    PaperLib.Nat.Partition.partitionTrace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [monomial_const_mul, PaperLib.Nat.Partition.psiExpWeight_eq_bellWeight_div β,
    show (PaperLib.Nat.Partition.bellWeight β : ℚ) * (2 : ℚ) ^ β.parts.card / (s ! : ℚ) =
      (1 / (s ! : ℚ)) *
        ((PaperLib.Nat.Partition.bellWeight β : ℚ) * (2 : ℚ) ^ β.parts.card) by ring]
  simp only [map_mul, map_natCast, map_pow, map_ofNat]; ring

end ExpTrace

/-! ### Bidirectional Kang--Kim--Lee Moment-Trace Dualities -/

section KangKimLeeMomentTrace

private lemma half_mul_two_eq_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]

private lemma constantCoeff_mk_if_zero {R : Type*} [CommRing R] (f : ℕ → R) :
    constantCoeff (mk fun j ↦ if j = 0 then 0 else f j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp

private lemma constantCoeff_subst_exp_mk_if_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : ℕ → R) :
    constantCoeff ((exp R).subst (mk fun j ↦ if j = 0 then 0 else f j)) = 1 :=
  constantCoeff_subst_exp (constantCoeff_mk_if_zero f)

private lemma rescale_neg_one_eq_self_of_even_coeffs {R : Type*} [CommRing R] (f : R⟦X⟧)
    (hf : ∀ k, coeff (2 * k + 1) f = 0) : rescale (-1 : R) f = f := by
  ext n; rw [coeff_rescale]
  rcases Nat.even_or_odd n with hev | ⟨k, rfl⟩
  · rw [hev.neg_one_pow, one_mul]
  · rw [hf k, mul_zero]

private lemma odd_coeff_eq_zero_of_rescale_neg_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : R⟦X⟧} (hf : rescale (-1 : R) f = f) (k : ℕ) : coeff (2 * k + 1) f = 0 := by
  have hc := congrArg (coeff (2 * k + 1)) hf
  rw [coeff_rescale, (odd_two_mul_add_one k).neg_one_pow, neg_one_mul] at hc
  have h2 : (2 : R) * coeff (2 * k + 1) f = 0 := by linear_combination -hc
  rw [← one_mul (coeff (2 * k + 1) f), ← half_mul_two_eq_one R, mul_assoc, h2, mul_zero]

private lemma odd_vanishing_of_log_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hlog : logOf (egf μ) =
      logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) +
        mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) :
    ∀ k : ℕ, Θ (2 * k + 1) = 0 := fun k ↦ by
  have hlog_ev : rescale (-1 : R) (logOf (egf μ)) = logOf (egf μ) := by
    rw [← logOf_rescale_local (-1 : R) (by simp [hμ0]),
      rescale_neg_one_eq_self_of_even_coeffs _ fun m ↦ by simp [hμ_odd m]]
  have hcoeff := odd_coeff_eq_zero_of_rescale_neg_one hlog_ev k
  rw [hlog, map_add, coeff_logOf_rescale_half_dividedSinh_two_mul_add_one, zero_add, coeff_mk,
    ite_eq_right (by omega)] at hcoeff
  have hinv : algebraMap ℚ R (((2 * k + 1)! : ℚ) / 2) *
      algebraMap ℚ R (2 / ((2 * k + 1)! : ℚ)) = 1 := by
    have hfac : (((2 * k + 1)! : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← map_mul, show (((2 * k + 1)! : ℚ) / 2) * (2 / ((2 * k + 1)! : ℚ)) = 1 by
      field_simp [hfac], map_one]
  rw [← one_mul (Θ (2 * k + 1)), ← hinv, mul_assoc, hcoeff, mul_zero]

private lemma log_combined_eq_egf {R : Type*} [CommRing R] [Algebra ℚ R]
    {Θ : ℕ → R} (hΘ_odd : ∀ k, Θ (2 * k + 1) = 0) :
    let Φ : ℕ → R := fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))
    let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
    logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) +
        (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) =
      egf J := by
  intro Φ J; ext n
  rw [map_add, coeff_logOf_rescale_half_dividedSinh, coeff_mk, coeff_egf]
  rcases n with _ | n
  · simp [J]
  · have hn0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
    rw [ite_eq_right hn0, ite_eq_right hn0]
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨m, hm⟩
    · have hev' : Even (n + 1) := ⟨k, hk⟩
      rw [ite_eq_left hev']; dsimp only [J, Φ]
      rw [ite_eq_right hn0, ite_eq_left hev', show (n + 1) / 2 = k by omega,
        show n + 1 = 2 * k by omega]
      have hfac_ne : ((2 * k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show bernoulli (2 * k) / (((2 * k : ℕ) : ℚ) * ((2 * k)! : ℚ)) =
          (1 / ((2 * k)! : ℚ)) * (2 * (bernoulli (2 * k) / (4 * (k : ℚ)))) by
          push_cast; field_simp [hfac_ne, hk_ne]; ring,
        show (2 : ℚ) / ((2 * k)! : ℚ) = (1 / ((2 * k)! : ℚ)) * 2 by ring]
      simp only [map_mul, map_ofNat]; ring
    · have hne_ev : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
      rw [ite_eq_right hne_ev, zero_add]; dsimp only [J]
      rw [ite_eq_right hn0, ite_eq_right hne_ev, mul_zero, hm, hΘ_odd m, mul_zero]

private lemma rescale_half_dividedSinh_mul_exp_subst_eq_exp_egf {R : Type*} [CommRing R]
    [Algebra ℚ R] {Θ : ℕ → R} (hΘ_odd : ∀ k, Θ (2 * k + 1) = 0) :
    let Φ : ℕ → R := fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))
    let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
    rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
        (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) =
      (exp R).subst (egf J) := by
  intro Φ J
  have hcc1 :
      constantCoeff (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) = 1 :=
    by simp
  have hcc2 := constantCoeff_subst_exp_mk_if_zero (fun j ↦ algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j)
  have hccJ : constantCoeff (egf J) = 0 := by simp [J]
  rw [← logOf_inj (by rw [map_mul, hcc1, hcc2, mul_one]) (constantCoeff_subst_exp hccJ),
    logOf_mul hcc1 hcc2, logOf_subst_exp (constantCoeff_mk_if_zero _), logOf_subst_exp hccJ,
    log_combined_eq_egf hΘ_odd]

private lemma rescale_neg_one_exp_subst_even {R : Type*} [CommRing R] [Algebra ℚ R]
    (Φ : ℕ → R) :
    let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
    rescale (-1 : R) ((exp R).subst (egf J)) = (exp R).subst (egf J) := by
  intro J
  have hccJ : constantCoeff (egf J) = 0 := by simp [J]
  have hcc_e : constantCoeff ((exp R).subst (egf J)) = 1 := constantCoeff_subst_exp hccJ
  rw [← logOf_inj (by simp [hcc_e]) hcc_e, logOf_rescale_local (-1 : R) hcc_e,
    logOf_subst_exp hccJ]
  ext k; rw [coeff_rescale, coeff_egf]
  rcases Nat.even_or_odd k with hk | ⟨m, rfl⟩
  · rw [hk.neg_one_pow, one_mul]
  · simp [J]

private lemma gen_eq_to_log_and_exp_egf {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j)) :
    let Φ : ℕ → R := fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))
    let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
    (∀ k, Θ (2 * k + 1) = 0) ∧ egf μ = (exp R).subst (egf J) := by
  have hgen' :
      egf μ = rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
        (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) := by
    simpa only [egf_def] using hgen
  have hlog :
      logOf (egf μ) =
        logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) +
          mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j := by
    rw [hgen', logOf_mul (by simp) (constantCoeff_subst_exp_mk_if_zero _),
      logOf_subst_exp (constantCoeff_mk_if_zero _)]
  have hΘ_odd := odd_vanishing_of_log_eq hμ0 hμ_odd hlog
  exact ⟨hΘ_odd, by rw [hgen', rescale_half_dividedSinh_mul_exp_subst_eq_exp_egf hΘ_odd]⟩

private lemma completeBell_double_J_eq_psiT {R : Type*} [CommRing R] [Algebra ℚ R]
    (Φ : ℕ → R) (s : ℕ) :
    let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
    PaperLib.Nat.Partition.completeBell (2 * s) J =
      PaperLib.Nat.Partition.partitionTrace s
        (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β)) Φ := by
  intro J
  rw [PaperLib.Nat.Partition.completeBell_def,
    PaperLib.Nat.Partition.partitionTrace_two_mul_of_odd_eq_zero s _ (fun k ↦ by simp [J])]
  rcases eq_or_ne s 0 with rfl | _
  · simp
  · rw [PaperLib.Nat.Partition.partitionTrace_congr (F₂ := fun k ↦ 2 * Φ k) (fun _ ↦ rfl)
        (fun k _ _ ↦ by simp [J, show 2 * k ≠ 0 by omega]),
      PaperLib.Nat.Partition.partitionTrace_def, PaperLib.Nat.Partition.partitionTrace_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [monomial_const_mul, PaperLib.Nat.Partition.psiTWeight_eq_two_pow_mul_bellWeight_double,
      map_mul, map_pow, map_ofNat, map_natCast]
    ring

private lemma mobius_bell_double_eq_two_mul_psiV {R : Type*} [CommRing R] [Algebra ℚ R]
    (μ : ℕ → R) (hμ_odd : ∀ k, μ (2 * k + 1) = 0) (s : ℕ) :
    let F : ℕ → R := fun n ↦ if n = 0 then 0 else μ n
    PaperLib.Nat.Partition.partitionTrace (2 * s)
        (fun α ↦ (PaperLib.Nat.Partition.mobiusWeight α : R) *
          (PaperLib.Nat.Partition.bellWeight α : R)) F =
      2 * PaperLib.Nat.Partition.partitionTrace s
        (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
        (fun k ↦ μ (2 * k)) := by
  intro F
  rw [PaperLib.Nat.Partition.partitionTrace_two_mul_of_odd_eq_zero s _
      (fun k ↦ by simp [F, hμ_odd k]),
    PaperLib.Nat.Partition.partitionTrace_congr (F₂ := fun k ↦ μ (2 * k)) (fun _ ↦ rfl)
      (fun k _ _ ↦ by simp [F, show 2 * k ≠ 0 by omega]),
    PaperLib.Nat.Partition.partitionTrace_def, PaperLib.Nat.Partition.partitionTrace_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hwt :
      (PaperLib.Nat.Partition.mobiusWeight (PaperLib.Nat.Partition.doublePartition β) : R) *
          (PaperLib.Nat.Partition.bellWeight (PaperLib.Nat.Partition.doublePartition β) : R) =
        2 * algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β) := by
    simpa only [map_mul, map_intCast, map_natCast, map_ofNat] using
      congrArg (algebraMap ℚ R) (PaperLib.Nat.Partition.mobius_mul_bellWeight_double β)
  rw [hwt]; ring

/-- **Kang--Kim--Lee moment-trace duality (forward and inverse pair)**:
if $\mu_0 = 1$, $\mu_{2k+1} = 0$, and
$\sum_{n \ge 0} \mu_n \frac{X^n}{n!} =
\frac{\sinh(X/2)}{X/2} \exp\bigl(2 \sum_{j \ge 1} \Theta_j \frac{X^j}{j!}\bigr)$
over a commutative $\mathbb{Q}$-algebra $R$, then
$\mu_{2s} = \mathrm{Tr}_s\bigl(\Psi_T; k \mapsto \Theta_{2k} + \frac{B_{2k}}{4k}\bigr)$
for all $s \in \mathbb{N}$ and
$\Theta_{2s} = -\frac{B_{2s}}{4s} + \mathrm{Tr}_s(\Psi_V; k \mapsto \mu_{2k})$
for all $s \ge 1$. -/
theorem kangKimLeeMomentTrace {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j)) :
    (∀ s : ℕ,
      μ (2 * s) =
        PaperLib.Nat.Partition.partitionTrace s
          (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
          (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ))))) ∧
    (∀ s : ℕ, 1 ≤ s →
      Θ (2 * s) =
        -algebraMap ℚ R (bernoulli (2 * s) / (4 * (s : ℚ))) +
          PaperLib.Nat.Partition.partitionTrace s
            (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
            (fun k ↦ μ (2 * k))) := by
  obtain ⟨_, hexp_eq⟩ := gen_eq_to_log_and_exp_egf hμ0 hμ_odd hgen
  let Φ : ℕ → R := fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))
  let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
  let F : ℕ → R := fun n ↦ if n = 0 then 0 else μ n
  have h1F : 1 + egf F = (exp R).subst (egf J) := by
    rw [← hexp_eq]; ext (_ | n) <;> simp [F, hμ0]
  refine ⟨fun s ↦ ?_, fun s hs ↦ ?_⟩
  · rcases eq_or_ne s 0 with rfl | hs0
    · simp [hμ0]
    · have hcb := coeff_egf_eq_completeBell (by simp [J]) h1F (by omega : 1 ≤ 2 * s)
      dsimp only [F] at hcb; rwa [ite_eq_right (by omega), completeBell_double_J_eq_psiT] at hcb
  · have hinv := bell_mobius_inversion (by simp [F]) (by simp [J]) h1F (by omega : 1 ≤ 2 * s)
    rw [show J (2 * s) = 2 * Φ s by simp [J, show 2 * s ≠ 0 by omega],
      mobius_bell_double_eq_two_mul_psiV μ hμ_odd s] at hinv
    have hmul := congrArg (algebraMap ℚ R (1 / 2) * ·) hinv
    rw [← mul_assoc, half_mul_two_eq_one, one_mul,
      ← mul_assoc, half_mul_two_eq_one, one_mul] at hmul
    dsimp only [Φ] at hmul; linear_combination hmul

/-- **Forward Kang--Kim--Lee moment-trace identity**: extracts the $\Psi_T$ expansion from
`PaperLib.PowerSeries.kangKimLeeMomentTrace`. -/
theorem kangKimLeeMomentTrace_forward {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j))
    (s : ℕ) :
    μ (2 * s) =
      PaperLib.Nat.Partition.partitionTrace s
        (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
        (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))) :=
  (kangKimLeeMomentTrace hμ0 hμ_odd hgen).1 s

/-- **Inverse Kang--Kim--Lee moment-trace identity**: extracts the $\Psi_V$ recovery formula
from `PaperLib.PowerSeries.kangKimLeeMomentTrace`. -/
theorem kangKimLeeMomentTrace_inverse {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j))
    {s : ℕ} (hs : 1 ≤ s) :
    Θ (2 * s) =
      -algebraMap ℚ R (bernoulli (2 * s) / (4 * (s : ℚ))) +
        PaperLib.Nat.Partition.partitionTrace s
          (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
          (fun k ↦ μ (2 * k)) :=
  (kangKimLeeMomentTrace hμ0 hμ_odd hgen).2 s hs

/-- **Bidirectional equivalence for Kang--Kim--Lee moment traces**: when both $\mu$ and $\Theta$
vanish in odd degrees with $\mu_0 = 1$, the generating series identity is equivalent to the
$\Psi_T$ forward trace formula and equivalently to the $\Psi_V$ inverse trace formula. -/
theorem kangKimLeeMomentTrace_iff {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hΘ_odd : ∀ k, Θ (2 * k + 1) = 0) :
    (mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) ↔
      ∀ s : ℕ,
        μ (2 * s) =
          PaperLib.Nat.Partition.partitionTrace s
            (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
            (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ))))) ∧
    (mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) ↔
      ∀ s : ℕ, 1 ≤ s →
        Θ (2 * s) =
          -algebraMap ℚ R (bernoulli (2 * s) / (4 * (s : ℚ))) +
            PaperLib.Nat.Partition.partitionTrace s
              (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
              (fun k ↦ μ (2 * k))) := by
  let Φ : ℕ → R := fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))
  let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
  have hJ0 : J 0 = 0 := by simp [J]
  have hRHS := rescale_half_dividedSinh_mul_exp_subst_eq_exp_egf hΘ_odd
  refine ⟨⟨fun hgen ↦ kangKimLeeMomentTrace_forward hμ0 hμ_odd hgen, fun hfwd ↦ ?_⟩,
    ⟨fun hgen _ hs ↦ kangKimLeeMomentTrace_inverse hμ0 hμ_odd hgen hs, fun hinv ↦ ?_⟩⟩
  · rw [← egf_def, hRHS]
    ext n; rcases Nat.even_or_odd n with ⟨s, rfl⟩ | ⟨k, rfl⟩
    · rw [show s + s = 2 * s by omega]
      rcases eq_or_ne s 0 with rfl | _
      · simp [hμ0]
      · have hcb := factorial_smul_coeff_exp_subst_egf_eq_completeBell (R := R) hJ0 (2 * s)
        rw [completeBell_double_J_eq_psiT, ← hfwd s] at hcb
        rw [coeff_egf, ← hcb, ← mul_assoc, inv_factorial_mul_factorial_rat_cast, one_mul]
    · rw [coeff_egf, hμ_odd k, mul_zero,
        odd_coeff_eq_zero_of_rescale_neg_one (rescale_neg_one_exp_subst_even Φ) k]
  · rw [← egf_def, hRHS]
    have hcc_μ : constantCoeff (egf μ) = 1 := by simp [hμ0]
    let J' : ℕ → R := fun n ↦ (n ! : R) * coeff n (logOf (egf μ))
    have hlog_eq : logOf (egf μ) = egf J' := by
      ext n; rw [coeff_egf, ← mul_assoc, inv_factorial_mul_factorial_rat_cast, one_mul]
    have hJ'0 : J' 0 = 0 := by simp [J', constantCoeff_logOf hcc_μ]
    let F : ℕ → R := fun m ↦ if m = 0 then 0 else μ m
    have h1F : 1 + egf F = (exp R).subst (egf J') := by
      rw [← hlog_eq, subst_exp_logOf hcc_μ]; ext (_ | n) <;> simp [F, hμ0]
    have hlog_ev : rescale (-1 : R) (logOf (egf μ)) = logOf (egf μ) := by
      rw [← logOf_rescale_local (-1 : R) hcc_μ,
        rescale_neg_one_eq_self_of_even_coeffs _ fun k ↦ by simp [hμ_odd k]]
    have hJJ' : J' = J := by
      ext (_ | n)
      · rw [hJ'0, hJ0]
      · rcases Nat.even_or_odd (n + 1) with ⟨s, _⟩ | ⟨k, hk⟩
        · have hs1 : 1 ≤ s := by omega
          have hbell := bell_mobius_inversion (by simp [F]) hJ'0 h1F (by omega : 1 ≤ 2 * s)
          rw [mobius_bell_double_eq_two_mul_psiV μ hμ_odd s,
            show PaperLib.Nat.Partition.partitionTrace s
                (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
                (fun k ↦ μ (2 * k)) = Φ s by
              dsimp only [Φ]; linear_combination -hinv s hs1]
            at hbell
          rw [show n + 1 = 2 * s by omega, hbell]; simp [J, show 2 * s ≠ 0 by omega]
        · rw [hk, show J' (2 * k + 1) = ((2 * k + 1)! : R) * coeff (2 * k + 1) (logOf (egf μ))
              from rfl, odd_coeff_eq_zero_of_rescale_neg_one hlog_ev k, mul_zero]; simp [J]
    rw [← subst_exp_logOf hcc_μ, hlog_eq, hJJ']

/-- Direct equivalence between the $\Psi_T$ forward moment expansion and the $\Psi_V$ inverse
trace formula when both $\mu$ and $\Theta$ vanish in odd degrees with $\mu_0 = 1$. -/
theorem kangKimLeeMomentTrace_forward_iff_inverse {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hΘ_odd : ∀ k, Θ (2 * k + 1) = 0) :
    (∀ s : ℕ,
      μ (2 * s) =
        PaperLib.Nat.Partition.partitionTrace s
          (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
          (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ))))) ↔
    (∀ s : ℕ, 1 ≤ s →
      Θ (2 * s) =
        -algebraMap ℚ R (bernoulli (2 * s) / (4 * (s : ℚ))) +
          PaperLib.Nat.Partition.partitionTrace s
            (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
            (fun k ↦ μ (2 * k))) :=
  have h := kangKimLeeMomentTrace_iff hμ0 hμ_odd hΘ_odd; h.1.symm.trans h.2

/-- **Logarithmic-form Kang--Kim--Lee moment-trace duality**: from the logarithmic relation
`logOf (egf μ) = logOf (rescale (1/2) (dividedSinh R)) + 2 * egf Θ`, deduces automatic
odd-vanishing `∀ k, Θ (2 * k + 1) = 0`, the exponential generating series identity, and both
the forward ($\Psi_T$) and inverse ($\Psi_V$) trace formulas. -/
theorem kangKimLeeMomentTrace_of_logOf {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ Θ : ℕ → R} (hμ0 : μ 0 = 1) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hlog :
      logOf (mk fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) +
          mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) :
    (∀ k : ℕ, Θ (2 * k + 1) = 0) ∧
    (mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
      rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
        (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j)) ∧
    (∀ s : ℕ,
      μ (2 * s) =
        PaperLib.Nat.Partition.partitionTrace s
          (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
          (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ))))) ∧
    (∀ s : ℕ, 1 ≤ s →
      Θ (2 * s) =
        -algebraMap ℚ R (bernoulli (2 * s) / (4 * (s : ℚ))) +
          PaperLib.Nat.Partition.partitionTrace s
            (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
            (fun k ↦ μ (2 * k))) := by
  have hΘ_odd := odd_vanishing_of_log_eq hμ0 hμ_odd (by simpa only [egf_def] using hlog)
  have hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst
            (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) := by
    rw [← logOf_inj (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [hμ0])
        (by rw [map_mul, constantCoeff_rescale, PaperLib.PowerSeries.constantCoeff_dividedSinh,
          constantCoeff_subst_exp_mk_if_zero, mul_one]),
      logOf_mul (by simp) (constantCoeff_subst_exp_mk_if_zero _),
      logOf_subst_exp (constantCoeff_mk_if_zero _)]
    exact hlog
  obtain ⟨hfwd, hinv⟩ := kangKimLeeMomentTrace hμ0 hμ_odd hgen
  exact ⟨hΘ_odd, hgen, hfwd, hinv⟩

/-- **Unnormalized forward Kang--Kim--Lee moment-trace identity** (for any scalar $\Phi_0 = c$ in
a commutative $\mathbb{Q}$-algebra or $q$-series ring $R$): if
$\sum_{n \ge 0} \tilde{\mu}_n \frac{X^n}{n!} =
c \cdot \frac{\sinh(X/2)}{X/2} \exp\bigl(2 \sum_{j \ge 1} \Theta_j \frac{X^j}{j!}\bigr)$
with $\Theta_{2k+1} = 0$, then $\tilde{\mu}_0 = c$, $\tilde{\mu}_{2k+1} = 0$, and
$\tilde{\mu}_{2s} = c \cdot \mathrm{Tr}_s(\Psi_T; k \mapsto \Theta_{2k} + \frac{B_{2k}}{4k})$. -/
theorem kangKimLeeMomentTrace_mul_forward {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : R) {μ Θ : ℕ → R} (hΘ_odd : ∀ k, Θ (2 * k + 1) = 0)
    (hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        C c * rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j)) :
    μ 0 = c ∧ (∀ k : ℕ, μ (2 * k + 1) = 0) ∧
      (∀ s : ℕ,
        μ (2 * s) =
          c * PaperLib.Nat.Partition.partitionTrace s
            (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
            (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ))))) := by
  let Φ : ℕ → R := fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ)))
  let J : ℕ → R := fun n ↦ if n = 0 then 0 else if Even n then 2 * Φ (n / 2) else 0
  have hJ0 : J 0 = 0 := by simp [J]
  have hgen_J : egf μ = C c * (exp R).subst (egf J) := by
    rw [egf_def, hgen, mul_assoc, rescale_half_dividedSinh_mul_exp_subst_eq_exp_egf hΘ_odd]
  have hμ_coeff : ∀ n : ℕ, μ n = c * ((n ! : R) * coeff n ((exp R).subst (egf J))) := fun n ↦ by
    have hc := congrArg (coeff n) hgen_J; rw [coeff_egf, coeff_C_mul] at hc
    have hmul := congrArg ((n ! : R) * ·) hc
    rw [← mul_assoc, mul_comm (n ! : R), inv_factorial_mul_factorial_rat_cast, one_mul] at hmul
    rw [hmul]; ring
  refine ⟨?_, fun k ↦ ?_, fun s ↦ ?_⟩
  · have hcc_e : constantCoeff ((exp R).subst (egf J)) = 1 :=
      constantCoeff_subst_exp (by simp [hJ0])
    simpa [coeff_zero_eq_constantCoeff, hcc_e] using hμ_coeff 0
  · rw [hμ_coeff (2 * k + 1),
      odd_coeff_eq_zero_of_rescale_neg_one (rescale_neg_one_exp_subst_even Φ) k,
      mul_zero, mul_zero]
  · rw [hμ_coeff (2 * s),
      factorial_smul_coeff_exp_subst_egf_eq_completeBell (R := R) hJ0 (2 * s),
      completeBell_double_J_eq_psiT]

/-- **Logarithmic dividing-out-`Φ(1; q)` Kang--Kim--Lee moment-trace duality**:
logarithmic form for an unnormalized sequence `μ` with invertible constant term `u : Rˣ`. -/
theorem kangKimLeeMomentTrace_of_logOf_div_unit {R : Type*} [CommRing R] [Algebra ℚ R]
    (u : Rˣ) {μ Θ : ℕ → R} (hμ0 : μ 0 = (u : R)) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hlog :
      logOf (C ((u⁻¹ : Rˣ) : R) * mk fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) +
          mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) :
    (∀ k : ℕ, Θ (2 * k + 1) = 0) ∧
    (mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
      C (u : R) * rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
        (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j)) ∧
    (∀ s : ℕ,
      μ (2 * s) =
        (u : R) * PaperLib.Nat.Partition.partitionTrace s
          (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
          (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ))))) ∧
    (∀ s : ℕ, 1 ≤ s →
      Θ (2 * s) =
        -algebraMap ℚ R (bernoulli (2 * s) / (4 * (s : ℚ))) +
          PaperLib.Nat.Partition.partitionTrace s
            (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
            (fun k ↦ ((u⁻¹ : Rˣ) : R) * μ (2 * k))) := by
  let ν : ℕ → R := fun n ↦ ((u⁻¹ : Rˣ) : R) * μ n
  have hmul_eq :
      C ((u⁻¹ : Rˣ) : R) * (mk fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        mk fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * ν n := by
    ext n; rw [coeff_C_mul, coeff_mk, coeff_mk]; dsimp only [ν]; ring
  rw [hmul_eq] at hlog
  obtain ⟨hΘ_odd, hgen_ν, hfwd, hinv⟩ :=
    kangKimLeeMomentTrace_of_logOf (by simp [ν, hμ0]) (fun k ↦ by simp [ν, hμ_odd k]) hlog
  have hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        C (u : R) * rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst
            (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j) := by
    have hm := congrArg (C (u : R) * ·) hgen_ν
    rw [← hmul_eq, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at hm
    rw [hm, mul_assoc]
  refine ⟨hΘ_odd, hgen, fun s ↦ ?_, hinv⟩
  have hs := congrArg ((u : R) * ·) (hfwd s)
  dsimp only [ν] at hs; rwa [← mul_assoc, Units.mul_inv, one_mul] at hs

/-- **Dividing-out-`Φ(1; q)` Kang--Kim--Lee moment-trace duality** over any commutative
$\mathbb{Q}$-algebra $R$ (such as a $q$-series ring $A\llbracket q \rrbracket$): when the
constant term $\tilde{\mu}_0 = u$ is a unit `u : Rˣ` and $\tilde{\mu}_{2k+1} = 0$, the
generating series identity with leading factor `C (u : R)` yields automatic odd-vanishing of
$\Theta$, the forward expansion for $\tilde{\mu}_{2s}$, and the inverse expansion for
$\Theta_{2s}$ in terms of the normalized moments $u^{-1} \tilde{\mu}_{2k}$. -/
theorem kangKimLeeMomentTrace_of_unit_const {R : Type*} [CommRing R] [Algebra ℚ R]
    (u : Rˣ) {μ Θ : ℕ → R} (hμ0 : μ 0 = (u : R)) (hμ_odd : ∀ k, μ (2 * k + 1) = 0)
    (hgen :
      mk (fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        C (u : R) * rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R) *
          (exp R).subst (mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j)) :
    (∀ k : ℕ, Θ (2 * k + 1) = 0) ∧
    (∀ s : ℕ,
      μ (2 * s) =
        (u : R) * PaperLib.Nat.Partition.partitionTrace s
          (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiTWeight β))
          (fun k ↦ Θ (2 * k) + algebraMap ℚ R (bernoulli (2 * k) / (4 * (k : ℚ))))) ∧
    (∀ s : ℕ, 1 ≤ s →
      Θ (2 * s) =
        -algebraMap ℚ R (bernoulli (2 * s) / (4 * (s : ℚ))) +
          PaperLib.Nat.Partition.partitionTrace s
            (fun β ↦ algebraMap ℚ R (PaperLib.Nat.Partition.psiVWeight β))
            (fun k ↦ ((u⁻¹ : Rˣ) : R) * μ (2 * k))) := by
  have hlog :
      logOf (C ((u⁻¹ : Rˣ) : R) * mk fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) * μ n) =
        logOf (rescale (algebraMap ℚ R (1 / 2)) (PaperLib.PowerSeries.dividedSinh R)) +
          mk fun j ↦ if j = 0 then 0 else algebraMap ℚ R (2 / (j ! : ℚ)) * Θ j := by
    have hmul := congrArg (C ((u⁻¹ : Rˣ) : R) * ·) hgen
    rw [← mul_assoc (C ((u⁻¹ : Rˣ) : R)), ← mul_assoc (C ((u⁻¹ : Rˣ) : R)), ← map_mul,
      Units.inv_mul, map_one, one_mul] at hmul
    rw [hmul, logOf_mul (by simp) (constantCoeff_subst_exp_mk_if_zero _),
      logOf_subst_exp (constantCoeff_mk_if_zero _)]
  obtain ⟨h1, _, h3, h4⟩ := kangKimLeeMomentTrace_of_logOf_div_unit u hμ0 hμ_odd hlog
  exact ⟨h1, h3, h4⟩

end KangKimLeeMomentTrace

/-! ### Symmetric Laurent Sums and Odd-Moment Vanishing -/

section SymmetricLaurent

/-- Over any ring $R$, an odd-power sum $\sum_{m \in S} m^r c_m$ vanishes on any negation-closed
finite set $S \subset \mathbb{Z}$ whenever $c_{-m} = c_m$ for all $m \in \mathbb{Z}$. -/
theorem sum_neg_mem_intCast_pow_mul_eq_zero_of_odd {R : Type*} [Ring R]
    (s : Finset ℤ) (hs : ∀ m ∈ s, -m ∈ s) {c : ℤ → R} (hc : ∀ m : ℤ, c (-m) = c m)
    {r : ℕ} (hr : Odd r) :
    (∑ m ∈ s, (m : R) ^ r * c m) = 0 := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (0 ≤ ·)
    (fun m : ℤ ↦ (m : R) ^ r * c m)).symm
  have hpos : (∑ m ∈ s.filter (0 ≤ ·), (m : R) ^ r * c m) =
      ∑ m ∈ s.filter (0 < ·), (m : R) ^ r * c m := by
    refine (Finset.sum_subset (fun m hm ↦ by
      simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, le_of_lt hm.2⟩) (fun m hm hnot ↦ by
      simp only [Finset.mem_filter] at hm hnot
      have h0 : ¬ 0 < m := fun h ↦ hnot ⟨hm.1, h⟩
      have : m = 0 := by omega
      simp [this, hr.pos.ne'])).symm
  have hneg : (∑ m ∈ s.filter (fun m ↦ ¬ 0 ≤ m), (m : R) ^ r * c m) =
      ∑ m ∈ s.filter (0 < ·), -((m : R) ^ r * c m) := by
    refine Finset.sum_nbij' (fun m ↦ -m) (fun m ↦ -m)
      (fun m hm ↦ by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hs m hm.1, by omega⟩)
      (fun m hm ↦ by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hs m hm.1, by omega⟩)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun m _ ↦ by
        rw [Int.cast_neg, hr.neg_pow, neg_mul, neg_neg, hc m]
  rw [hsplit, hpos, hneg, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun m _ ↦ add_neg_cancel _

/-- **Symmetric Laurent odd-moment vanishing**: for any $B \in \mathbb{Z}$, any symmetric
sequence $c : \mathbb{Z} \to R$ ($c(-m) = c(m)$), and any odd $r \in \mathbb{N}$,
$\sum_{m = -B}^{B} m^r c(m) = 0$ over any ring $R$. -/
theorem sum_Icc_neg_self_intCast_pow_mul_eq_zero_of_odd {R : Type*} [Ring R]
    (B : ℤ) {c : ℤ → R} (hc : ∀ m : ℤ, c (-m) = c m) {r : ℕ} (hr : Odd r) :
    (∑ m ∈ Finset.Icc (-B) B, (m : R) ^ r * c m) = 0 :=
  sum_neg_mem_intCast_pow_mul_eq_zero_of_odd (Finset.Icc (-B) B)
    (fun _ hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) hc hr

/-- Support-bounded variant of
`PaperLib.PowerSeries.sum_Icc_neg_self_intCast_pow_mul_eq_zero_of_odd`. -/
theorem sum_intCast_pow_mul_eq_zero_of_odd_of_support {R : Type*} [Ring R]
    (B : ℤ) {s : Finset ℤ} (hs : Finset.Icc (-B) B ⊆ s) {c : ℤ → R}
    (hc : ∀ m : ℤ, c (-m) = c m) (hsupp : ∀ m : ℤ, B < |m| → c m = 0)
    {r : ℕ} (hr : Odd r) :
    (∑ m ∈ s, (m : R) ^ r * c m) = 0 := by
  rw [← Finset.sum_subset hs fun m _ hm ↦ ?_]
  · exact sum_Icc_neg_self_intCast_pow_mul_eq_zero_of_odd B hc hr
  · rw [Finset.mem_Icc] at hm
    rw [hsupp m (by rcases le_total 0 m with hm0 | hm0 <;>
      [rw [abs_of_nonneg hm0]; rw [abs_of_nonpos hm0]] <;> omega), mul_zero]

/-- Odd-moment vanishing for a symmetric Laurent polynomial `p : LaurentPolynomial R` satisfying
`LaurentPolynomial.invert p = p`. -/
theorem sum_laurentPolynomial_coeff_intCast_pow_eq_zero_of_odd {R : Type*} [CommRing R]
    {p : LaurentPolynomial R} (hp : LaurentPolynomial.invert p = p) {r : ℕ} (hr : Odd r) :
    (p.coeff.sum fun m a ↦ (m : R) ^ r * a) = 0 := by
  have hsupp : ∀ m ∈ p.coeff.support, -m ∈ p.coeff.support := fun m hm ↦ by
    rw [Finsupp.mem_support_iff] at hm ⊢; rwa [← LaurentPolynomial.invert_apply, hp]
  rw [Finsupp.sum]
  exact sum_neg_mem_intCast_pow_mul_eq_zero_of_odd p.coeff.support hsupp
    (fun m ↦ by rw [← LaurentPolynomial.invert_apply, hp]) hr

end SymmetricLaurent

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness checking `PaperLib.PowerSeries.kangKimLeeMomentTrace` at
$\Theta = 0$ over $\mathbb{Q}$: the moments $\mu_n$ of $\mathrm{dividedSinh}(X/2)$ satisfy
$\mu_2 = 1/12$ and $\mu_4 = 1/80$, matching both the forward $\Psi_T$ trace at $s = 1, 2$ and
the inverse $\Psi_V$ recovery $\Theta_{2s} = 0$. -/
private theorem kangKimLeeMomentTrace_witness :
    let μ : ℕ → ℚ := fun n ↦ if Even n then 1 / ((2 : ℚ) ^ n * (n + 1 : ℚ)) else 0
    let Θ : ℕ → ℚ := fun _ ↦ 0
    mk (fun n ↦ (1 / (n ! : ℚ)) * μ n) =
        rescale (1 / 2 : ℚ) (PaperLib.PowerSeries.dividedSinh ℚ) *
          (exp ℚ).subst (mk fun j ↦ if j = 0 then 0 else (2 / (j ! : ℚ)) * Θ j) ∧
      μ 2 = 1 / 12 ∧ μ 4 = 1 / 80 ∧
      μ 2 = PaperLib.Nat.Partition.partitionTrace 1
        (fun β ↦ PaperLib.Nat.Partition.psiTWeight β)
        (fun k ↦ Θ (2 * k) + bernoulli (2 * k) / (4 * (k : ℚ))) ∧
      μ 4 = PaperLib.Nat.Partition.partitionTrace 2
        (fun β ↦ PaperLib.Nat.Partition.psiTWeight β)
        (fun k ↦ Θ (2 * k) + bernoulli (2 * k) / (4 * (k : ℚ))) ∧
      Θ 2 = -(bernoulli 2 / 4) +
        PaperLib.Nat.Partition.partitionTrace 1
          (fun β ↦ PaperLib.Nat.Partition.psiVWeight β) (fun k ↦ μ (2 * k)) ∧
      Θ 4 = -(bernoulli 4 / 8) +
        PaperLib.Nat.Partition.partitionTrace 2
          (fun β ↦ PaperLib.Nat.Partition.psiVWeight β) (fun k ↦ μ (2 * k)) := by
  let μ : ℕ → ℚ := fun n ↦ if Even n then 1 / ((2 : ℚ) ^ n * (n + 1 : ℚ)) else 0
  let Θ : ℕ → ℚ := fun _ ↦ 0
  have hgen :
      mk (fun n ↦ (1 / (n ! : ℚ)) * μ n) =
        rescale (1 / 2 : ℚ) (PaperLib.PowerSeries.dividedSinh ℚ) *
          (exp ℚ).subst (mk fun j ↦ if j = 0 then 0 else (2 / (j ! : ℚ)) * Θ j) := by
    rw [show (mk fun j : ℕ ↦ if j = 0 then (0 : ℚ) else (2 / (j ! : ℚ)) * Θ j) = 0 from
      by ext j; simp [Θ], subst_zero_eq_C_constantCoeff, constantCoeff_exp]
    simp only [map_one, mul_one]; ext n
    rw [coeff_mk, coeff_rescale, PaperLib.PowerSeries.coeff_dividedSinh]
    rcases Nat.even_or_odd n with hev | hodd
    · simp only [μ, ite_eq_left hev, Algebra.algebraMap_self, RingHom.id_apply,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      have h1 : (2 : ℚ) ^ n ≠ 0 := by positivity
      have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
      have h3 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [h1, h2, h3]; rw [one_div, inv_pow, mul_inv_cancel₀ h1]
    · simp [μ, Nat.not_even_iff_odd.mpr hodd]
  obtain ⟨hfwd, hinv⟩ := kangKimLeeMomentTrace (by simp [μ]) (fun k ↦ by simp [μ]) hgen
  have hinv1 := hinv 1 (by decide)
  have hinv2 := hinv 2 (by decide)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.reduceMul, Nat.cast_one,
    Nat.cast_ofNat] at hinv1 hinv2
  rw [show (4 * 1 : ℚ) = 4 by norm_num] at hinv1
  rw [show (4 * 2 : ℚ) = 8 by norm_num] at hinv2
  exact ⟨hgen,
    by change (if Even 2 then _ else _) = _; rw [ite_eq_left (by decide)]; norm_num,
    by change (if Even 4 then _ else _) = _; rw [ite_eq_left (by decide)]; norm_num,
    by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hfwd 1,
    by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hfwd 2,
    hinv1, hinv2⟩

end NonVacuity

end PaperLib.PowerSeries
