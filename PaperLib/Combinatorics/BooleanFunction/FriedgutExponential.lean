/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.FriedgutJunta

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential $p$-Biased Friedgut Junta Bound and Integral Margulis–Russo Lemma

This module refines the $p$-biased Friedgut junta theorem to an explicit exponential junta-size
bound whose base depends solely on the bias parameter $p \in (0, 1)$ (and is uniformly bounded on
compact subintervals $[a, b] \subset (0, 1)$), together with the integral Margulis–Russo lemma
guaranteeing a bias parameter $q \in [a, b]$ of total influence at most $(b - a)^{-1}$. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `BooleanFunction.friedgutJuntaExpBase`: explicit exponential base
  $B(p) = 64 \cdot 64^{32} \cdot (4 / (p(1 - p)))^{34}$ appearing in the $p$-biased Friedgut junta
  bound.

## Main results

* `BooleanFunction.one_lt_friedgutJuntaExpBase`, `BooleanFunction.one_le_friedgutJuntaExpBase`,
  `BooleanFunction.friedgutJuntaExpBase_le_on_Icc`: positivity and uniform compact-interval upper
  bounds for `BooleanFunction.friedgutJuntaExpBase`.
* `BooleanFunction.exists_junta_card_le_rpow_of_pBiasedTotalInf_le`: quantitative exponential
  $p$-biased Friedgut junta approximation with $|J| \le B(p)^{\max(C/\varepsilon, 1)}$ and
  $\mu_p(\mathcal{F} \triangle \mathcal{G}) \le \varepsilon$.
* `BooleanFunction.exists_junta_card_le_exp_of_pBiasedTotalInf_le`,
  `BooleanFunction.exists_junta_card_le_exp_lt_of_pBiasedTotalInf_le`: $C \ge 1$ and strict-error
  corollaries.
* `BooleanFunction.exists_pBiasedTotalInf_le_inv_sub`: integral Margulis–Russo lemma yielding
  $q \in [a, b]$ with $I_q(\mathcal{F}) \le (b - a)^{-1}$ for any upper set $\mathcal{F}$.
* `BooleanFunction.pBiasedTotalInf_dictator_eq_one`,
  `BooleanFunction.pBiasedMeasure_symmDiff_dictator_self`: dictator sharpness identities.

## References

* E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*,
  Combinatorica 18 (1998), no. 1, 27–35, doi:10.1007/pl00009809.
* M. Talagrand, *On Russo's approximate zero-one law*, Ann. Probab. 22 (1994), no. 3, 1576–1587,
  doi:10.1214/aop/1176988612.
* L. Russo, *An approximate zero-one law*, Z. Wahrsch. Verw. Gebiete 61 (1982), no. 1, 129–139,
  doi:10.1007/bf00537230.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  doi:10.1017/cbo9781139814782.
* C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139924160.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 3rd ed., John Wiley & Sons, 2008,
  doi:10.1002/9780470277331.

## Tags

Boolean function, Friedgut junta theorem, p-biased influence, Margulis-Russo lemma,
hypercontractivity
-/

public section
noncomputable section

namespace BooleanFunction

/-! ### Explicit Exponential Base for $p$-Biased Friedgut Junta Bounds -/

section FriedgutExpBase

/-- Explicit base $B(p) := 64 \cdot 64^{32} \cdot \bigl(4 / (p(1 - p))\bigr)^{34}$ appearing in the
exponential junta size bound $|J| \le B(p)^{C / \varepsilon}$ for $p$-biased Friedgut's theorem. -/
@[expose] def friedgutJuntaExpBase (p : ℝ) : ℝ :=
  (64 : ℝ) * (64 : ℝ) ^ (32 : ℕ) * (4 / (p * (1 - p))) ^ (34 : ℕ)

/-- Definitional unfolding of `BooleanFunction.friedgutJuntaExpBase`. -/
lemma friedgutJuntaExpBase_def (p : ℝ) :
    friedgutJuntaExpBase p = (64 : ℝ) * (64 : ℝ) ^ (32 : ℕ) * (4 / (p * (1 - p))) ^ (34 : ℕ) :=
  rfl

/-- For every $p \in (0, 1)$, the factor $4 / (p (1 - p))$ is at least $16$. -/
lemma sixteen_le_four_div_mul_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (16 : ℝ) ≤ 4 / (p * (1 - p)) := by
  have hPos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  rw [le_div_iff₀ hPos]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- For every $p \in (0, 1)$, the Friedgut exponential base is strictly greater than $1$. -/
lemma one_lt_friedgutJuntaExpBase {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 < friedgutJuntaExpBase p := by
  rw [friedgutJuntaExpBase_def]
  have h16 : (16 : ℝ) ≤ 4 / (p * (1 - p)) := sixteen_le_four_div_mul_one_sub hp0 hp1
  have hPow : (1 : ℝ) ≤ (4 / (p * (1 - p))) ^ (34 : ℕ) := one_le_pow₀ (by linarith)
  have hC : (1 : ℝ) < (64 : ℝ) * (64 : ℝ) ^ (32 : ℕ) := by norm_num
  exact lt_of_lt_of_le hC (le_mul_of_one_le_right (by positivity) hPow)

/-- For every $p \in (0, 1)$, the Friedgut exponential base is at least $1$. -/
lemma one_le_friedgutJuntaExpBase {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ friedgutJuntaExpBase p :=
  (one_lt_friedgutJuntaExpBase hp0 hp1).le

/-- Uniform upper bound on `BooleanFunction.friedgutJuntaExpBase` over any compact subinterval
$[a, b] \subseteq (0, 1)$ via $q(1 - q) \ge a (1 - b)$. -/
theorem friedgutJuntaExpBase_le_on_Icc {a b q : ℝ} (ha : 0 < a) (hb : b < 1)
    (hqa : a ≤ q) (hqb : q ≤ b) :
    friedgutJuntaExpBase q ≤
      (64 : ℝ) * (64 : ℝ) ^ (32 : ℕ) * (4 / (a * (1 - b))) ^ (34 : ℕ) := by
  rw [friedgutJuntaExpBase_def]
  have hab : 0 < a * (1 - b) := mul_pos ha (sub_pos.mpr hb)
  have hq0 : 0 < q := lt_of_lt_of_le ha hqa
  have hq1 : q < 1 := lt_of_le_of_lt hqb hb
  have hProd : a * (1 - b) ≤ q * (1 - q) := by
    have h1 : 0 ≤ 1 - b := sub_nonneg.mpr hb.le
    have h2 : 1 - b ≤ 1 - q := by linarith
    exact mul_le_mul hqa h2 h1 hq0.le
  have hDiv : 4 / (q * (1 - q)) ≤ 4 / (a * (1 - b)) :=
    div_le_div_of_nonneg_left (by norm_num) hab hProd
  have hDivNN : 0 ≤ 4 / (q * (1 - q)) := div_nonneg (by norm_num) (mul_pos hq0 (sub_pos.mpr hq1)).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDivNN hDiv 34) (by positivity)

end FriedgutExpBase

/-! ### Fourier Helpers for the Fixed-Noise Choice $\rho = \sqrt{p(1 - p)} / 2$ -/

section FixedNoiseEngine

variable {X : Type*} [DecidableEq X]

private lemma pBiasedCoordDeriv_char_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : X)
    (S A : Finset X) :
    pBiasedCoordDeriv p x (pBiasedChar p S) A =
      if x ∈ S then pBiasedChar p (S.erase x) A else 0 := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [pBiasedCoordDeriv_def]
  by_cases hxS : x ∈ S
  · simp only [hxS, ↓reduceIte]
    have hxEr : x ∉ S.erase x := Finset.notMem_erase x S
    have hIns : pBiasedChar p S (insert x A) = pBiasedPos p * pBiasedChar p (S.erase x) A := by
      conv_lhs => rw [← Finset.insert_erase hxS]
      rw [pBiasedChar_insert p hxEr, pBiasedChar_insert_notMem p hxEr]
      simp only [Finset.mem_insert_self, ↓reduceIte]
    have hEr : pBiasedChar p S (A.erase x) = pBiasedNeg p * pBiasedChar p (S.erase x) A := by
      conv_lhs => rw [← Finset.insert_erase hxS]
      rw [pBiasedChar_insert p hxEr, pBiasedChar_erase_notMem p hxEr]
      simp only [Finset.notMem_erase, ↓reduceIte]
    have hSub : pBiasedPos p - pBiasedNeg p = 1 / Real.sqrt (p * (1 - p)) := by
      rw [pBiasedPos_def, pBiasedNeg_def]
      field_simp [hσne]
      ring
    rw [hIns, hEr, ← sub_mul, hSub]
    field_simp [hσne]
  · simp only [hxS, ↓reduceIte, pBiasedChar_insert_notMem p hxS, pBiasedChar_erase_notMem p hxS,
      sub_self, mul_zero]

variable [Fintype X]

private lemma sum_filter_mem_eq_sum_filter_notMem_aux (x : X) (G : Finset X → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·), G S =
      ∑ T ∈ (Finset.univ : Finset (Finset X)).filter (x ∉ ·), G (insert x T) := by
  symm
  refine Finset.sum_bij (fun T _ ↦ insert x T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro T _; simp
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have hEr := congrArg (fun S : Finset X ↦ S.erase x) hEq
    simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using hEr
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S.erase x, by simp, Finset.insert_erase hS⟩

private lemma pBiasedFourier_coordDeriv_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : X)
    (f : Finset X → ℝ) (T : Finset X) :
    pBiasedFourier p Finset.univ (pBiasedCoordDeriv p x f) T =
      if x ∈ T then 0 else pBiasedFourier p Finset.univ f (insert x T) := by
  have hFun : pBiasedCoordDeriv p x f = fun A ↦
      ∑ S ∈ (Finset.univ : Finset X).powerset,
        (if x ∈ S then (0 : ℝ) else pBiasedFourier p Finset.univ f (insert x S)) *
          pBiasedChar p S A := by
    funext A
    have hf1 := pBiasedFourier_inversion hp0 hp1 Finset.univ f (Finset.subset_univ (insert x A))
    have hf0 := pBiasedFourier_inversion hp0 hp1 Finset.univ f (Finset.subset_univ (A.erase x))
    rw [pBiasedCoordDeriv_def, ← hf1, ← hf0, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : (∑ S ∈ (Finset.univ : Finset X).powerset,
        Real.sqrt (p * (1 - p)) *
          (pBiasedFourier p Finset.univ f S * pBiasedChar p S (insert x A) -
            pBiasedFourier p Finset.univ f S * pBiasedChar p S (A.erase x))) =
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
          pBiasedFourier p Finset.univ f S * pBiasedChar p (S.erase x) A := by
      rw [Finset.powerset_univ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hStep : Real.sqrt (p * (1 - p)) *
          (pBiasedFourier p Finset.univ f S * pBiasedChar p S (insert x A) -
            pBiasedFourier p Finset.univ f S * pBiasedChar p S (A.erase x)) =
          pBiasedFourier p Finset.univ f S * pBiasedCoordDeriv p x (pBiasedChar p S) A := by
        rw [pBiasedCoordDeriv_def]; ring
      rw [hStep, pBiasedCoordDeriv_char_aux hp0 hp1 x S A]
      split_ifs <;> ring
    rw [h1, sum_filter_mem_eq_sum_filter_notMem_aux x
      (fun S ↦ pBiasedFourier p Finset.univ f S * pBiasedChar p (S.erase x) A),
      Finset.powerset_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, Finset.erase_insert hxS]
  rw [hFun]
  exact pBiasedFourier_sum_char hp0 hp1 Finset.univ _ (Finset.subset_univ T)

private lemma pBiasedLocalExpect_noise_coordDeriv_sq_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ρ : ℝ) (x : X) (f : Finset X → ℝ) :
    pBiasedLocalExpect p Finset.univ
      (fun A ↦ pBiasedNoise p ρ Finset.univ (pBiasedCoordDeriv p x f) A ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        ρ ^ (2 * (S.card - 1)) * pBiasedFourier p Finset.univ f S ^ 2 := by
  rw [pBiasedLocalExpect_noise_sq hp0 hp1, Finset.powerset_univ,
    sum_filter_mem_eq_sum_filter_notMem_aux x
      (fun S ↦ ρ ^ (2 * (S.card - 1)) * pBiasedFourier p Finset.univ f S ^ 2),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [pBiasedFourier_coordDeriv_aux hp0 hp1 x f T]
  by_cases hxT : x ∈ T
  · simp [hxT]
  · simp [hxT, Finset.card_insert_of_notMem hxT]

private lemma sum_fourier_sq_mem_eq_coordInf_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : X)
    (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 =
      p * (1 - p) * pBiasedCoordInf p x ℱ := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hLHS : pBiasedLocalExpect p Finset.univ (fun A ↦ pBiasedCoordDeriv p x f A ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        pBiasedFourier p Finset.univ f S ^ 2 := by
    rw [pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1, Finset.powerset_univ,
      sum_filter_mem_eq_sum_filter_notMem_aux x (fun S ↦ pBiasedFourier p Finset.univ f S ^ 2),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [pBiasedFourier_coordDeriv_aux hp0 hp1 x f T]
    by_cases hxT : x ∈ T <;> simp [hxT]
  rw [← hLHS, pBiasedCoordInf_def, ← pBiasedLocalExpect_univ_indicator,
    ← pBiasedLocalExpect_const_mul]
  refine pBiasedLocalExpect_congr fun A _ ↦ ?_
  rw [pBiasedCoordDeriv_def, mul_pow, Real.sq_sqrt hlam.le]
  by_cases h1 : insert x A ∈ ℱ <;> by_cases h2 : A.erase x ∈ ℱ <;> simp [f, h1, h2]

private lemma sum_card_mul_fourier_sq_eq_totalInf_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    ∑ S : Finset X, (S.card : ℝ) *
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 =
      p * (1 - p) * pBiasedTotalInf p ℱ := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  rw [pBiasedTotalInf_def, Finset.mul_sum]
  calc ∑ S : Finset X, (S.card : ℝ) * pBiasedFourier p Finset.univ f S ^ 2
      = ∑ S : Finset X, ∑ x : X,
          if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x : X, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
          pBiasedFourier p Finset.univ f S ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
    _ = ∑ x : X, p * (1 - p) * pBiasedCoordInf p x ℱ :=
        Finset.sum_congr rfl fun x _ ↦ sum_fourier_sq_mem_eq_coordInf_aux hp0 hp1 x ℱ

private lemma sum_low_degree_coord_le_aux {p ρ θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ^ 2 ≤ p * (1 - p) / 4) (hθ : 0 < θ) (M : ℕ)
    (x : X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)]
    (hSmall : pBiasedCoordInf p x ℱ ≤ θ ^ 2) :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 ≤
      (θ / ρ ^ (2 * M)) * pBiasedCoordInf p x ℱ := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  set g : Finset X → ℝ := pBiasedCoordDeriv p x f
  set P : Set (Finset X) := {A | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)}
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlamLe : p * (1 - p) ≤ 1 := by nlinarith
  have hgSq : ∀ A ∈ (Finset.univ : Finset X).powerset,
      g A ^ 2 = if A ∈ P then Real.sqrt (p * (1 - p)) ^ 2 else 0 := fun A _ ↦ by
    dsimp only [g]
    rw [pBiasedCoordDeriv_def, mul_pow]
    by_cases h1 : insert x A ∈ ℱ <;> by_cases h2 : A.erase x ∈ ℱ <;> simp [f, P, h1, h2]
  have hDual := pBiasedLocalExpect_noise_sq_sq_le hp0 hp1 hρ Finset.univ P g hgSq
  rw [pBiasedLocalExpect_univ_indicator, ← pBiasedCoordInf_def] at hDual
  set E2 := pBiasedLocalExpect p Finset.univ (fun A ↦ pBiasedNoise p ρ Finset.univ g A ^ 2)
  set Ix := pBiasedCoordInf p x ℱ
  have hE2nn : 0 ≤ E2 :=
    pBiasedLocalExpect_nonneg ⟨hp0.le, hp1.le⟩ Finset.univ fun A _ ↦ sq_nonneg _
  have hIxnn : 0 ≤ Ix := pBiasedCoordInf_nonneg ⟨hp0.le, hp1.le⟩ x ℱ
  have hσ4 : Real.sqrt (p * (1 - p)) ^ 4 = (p * (1 - p)) ^ 2 := by
    calc Real.sqrt (p * (1 - p)) ^ 4 = (Real.sqrt (p * (1 - p)) ^ 2) ^ 2 := by ring
      _ = (p * (1 - p)) ^ 2 := by rw [Real.sq_sqrt hlam.le]
  rw [hσ4] at hDual
  have hE2Le : E2 ≤ θ * Ix := by
    have hSqLe : E2 ^ 2 ≤ (p * (1 - p) * θ * Ix) ^ 2 := by
      calc E2 ^ 2 ≤ (p * (1 - p)) ^ 2 * Ix ^ 3 := hDual
        _ = (p * (1 - p)) ^ 2 * Ix ^ 2 * Ix := by ring
        _ ≤ (p * (1 - p)) ^ 2 * Ix ^ 2 * θ ^ 2 :=
            mul_le_mul_of_nonneg_left hSmall (by positivity)
        _ = (p * (1 - p) * θ * Ix) ^ 2 := by ring
    have hStep : E2 ≤ p * (1 - p) * θ * Ix := by
      nlinarith [show 0 ≤ p * (1 - p) * θ * Ix by positivity]
    exact hStep.trans (by nlinarith [mul_nonneg hθ.le hIxnn])
  have hLow : ρ ^ (2 * M) *
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
        pBiasedFourier p Finset.univ f S ^ 2 ≤ E2 := by
    rw [show E2 = ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        ρ ^ (2 * (S.card - 1)) * pBiasedFourier p Finset.univ f S ^ 2 from
      pBiasedLocalExpect_noise_coordDeriv_sq_aux hp0 hp1 ρ x f, Finset.mul_sum]
    have hSub : (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M) ⊆
        (Finset.univ : Finset (Finset X)).filter (x ∈ ·) := fun S hS ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩
    refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hSub fun S _ _ ↦ by positivity)
    have hSM : S.card ≤ M := (Finset.mem_filter.mp hS).2.2
    have hPow : ρ ^ (2 * M) ≤ ρ ^ (2 * (S.card - 1)) :=
      pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
    exact mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
  have hρPos : 0 < ρ ^ (2 * M) := pow_pos hρ0 _
  rw [div_mul_eq_mul_div, le_div_iff₀ hρPos, mul_comm]
  exact hLow.trans hE2Le

private lemma pBiasedMeasure_symmDiff_round_le_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (J : Finset X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    let f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
    let g : Finset X → ℝ := fun A ↦
      ∑ S ∈ J.powerset, pBiasedFourier p Finset.univ f S * pBiasedChar p S A
    let 𝒢 : Set (Finset X) := {A | (1 / 2 : ℝ) ≤ g A}
    FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff ℱ 𝒢) ≤
        4 * ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J),
          pBiasedFourier p Finset.univ f S ^ 2 := by
  classical
  dsimp only
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  set g : Finset X → ℝ := fun A ↦
    ∑ S ∈ J.powerset, pBiasedFourier p Finset.univ f S * pBiasedChar p S A
  set 𝒢 : Set (Finset X) := {A | (1 / 2 : ℝ) ≤ g A}
  refine ⟨fun A B hEq ↦ ?_, ?_⟩
  · have hgEq : g A = g B := Finset.sum_congr rfl fun S hS ↦ by
      rw [pBiasedChar_congr fun x hx ↦ hEq x (Finset.mem_powerset.mp hS hx)]
    simp [𝒢, hgEq]
  · have hPt : ∀ A ∈ (Finset.univ : Finset X).powerset,
        (if A ∈ symmDiff ℱ 𝒢 then (1 : ℝ) else 0) ≤ 4 * (f A - g A) ^ 2 := fun A _ ↦ by
      by_cases hF : A ∈ ℱ <;> by_cases hG : A ∈ 𝒢
      · simp only [Set.mem_symmDiff, hF, hG, not_true_eq_false, and_false, or_self, ↓reduceIte]
        positivity
      · have hLt : g A < 1 / 2 := not_le.mp hG
        simp only [Set.mem_symmDiff, hF, hG, not_false_eq_true, and_self, false_and, or_false,
          ↓reduceIte, f]
        nlinarith
      · have hGe : (1 / 2 : ℝ) ≤ g A := hG
        simp only [Set.mem_symmDiff, hF, hG, not_false_eq_true, and_self, false_and, or_true,
          ↓reduceIte, f]
        nlinarith
      · simp only [Set.mem_symmDiff, hF, hG, false_and, or_self, ↓reduceIte]
        positivity
    have hMeas : pBiasedMeasure p (symmDiff ℱ 𝒢) ≤
        4 * pBiasedLocalExpect p Finset.univ (fun A ↦ (f A - g A) ^ 2) := by
      rw [← pBiasedLocalExpect_univ_indicator, ← pBiasedLocalExpect_const_mul]
      exact pBiasedLocalExpect_mono ⟨hp0.le, hp1.le⟩ Finset.univ hPt
    have hgRewrite : g = fun A ↦ ∑ S ∈ (Finset.univ : Finset X).powerset,
        (if S ⊆ J then pBiasedFourier p Finset.univ f S else 0) * pBiasedChar p S A := by
      funext A
      simp only [g, Finset.powerset_univ, ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1; ext S; simp
    have hFg : ∀ S : Finset X, pBiasedFourier p Finset.univ g S =
        if S ⊆ J then pBiasedFourier p Finset.univ f S else 0 := fun S ↦ by
      rw [hgRewrite]
      exact pBiasedFourier_sum_char hp0 hp1 Finset.univ _ (Finset.subset_univ S)
    have hParseval : pBiasedLocalExpect p Finset.univ (fun A ↦ (f A - g A) ^ 2) =
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J),
          pBiasedFourier p Finset.univ f S ^ 2 := by
      rw [pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1, Finset.powerset_univ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [pBiasedFourier_sub, hFg S]
      by_cases hSJ : S ⊆ J <;> simp [hSJ]
    rw [hParseval] at hMeas
    exact hMeas

private lemma cube_le_pow_sixtyFour (x : ℝ) (hx : 0 ≤ x) : x ^ 3 ≤ (64 : ℝ) ^ x := by
  have hExp : (1 : ℝ) + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hCube : x ^ 3 ≤ Real.exp (3 * x) := by
    calc x ^ 3 ≤ (1 + x) ^ 3 := pow_le_pow_left₀ hx (by linarith) 3
      _ ≤ (Real.exp x) ^ 3 := pow_le_pow_left₀ (by linarith) hExp 3
      _ = Real.exp (3 * x) := by rw [← Real.exp_nat_mul]; ring_nf
  have hLog : (3 : ℝ) ≤ Real.log 64 := by
    have hE1 : Real.exp 1 ≤ 4 := by
      have hHalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hHalfSq : (1 : ℝ) / 4 ≤ Real.exp (-1 : ℝ) := by
        calc (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 := by norm_num
          _ ≤ Real.exp (-(1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hHalf 2
          _ = Real.exp (-1 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg] at hHalfSq
      have hPos : 0 < Real.exp 1 := Real.exp_pos 1
      have hMul : (1 : ℝ) / 4 * Real.exp 1 ≤ (Real.exp 1)⁻¹ * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hHalfSq hPos.le
      rw [inv_mul_cancel₀ hPos.ne'] at hMul
      linarith
    have hE3 : Real.exp 3 ≤ 64 := by
      calc Real.exp 3 = Real.exp ((3 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
        _ ≤ 4 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le hE1 3
        _ = 64 := by norm_num
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hE3
  calc x ^ 3 ≤ Real.exp (3 * x) := hCube
    _ ≤ Real.exp (Real.log 64 * x) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hLog hx)
    _ = (64 : ℝ) ^ x := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 64)]

private lemma friedgutJunta_card_bound_aux {p C ε ρ : ℝ} {M : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hρSq : ρ ^ 2 = p * (1 - p) / 4) (hMLe : (M : ℝ) ≤ 8 * C / ε + 1) :
    C / (ε * ρ ^ (2 * M) / (8 * C)) ^ 2 ≤ friedgutJuntaExpBase p ^ max (C / ε) 1 := by
  set t : ℝ := max (C / ε) 1
  have ht1 : (1 : ℝ) ≤ t := le_max_right _ _
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hCε : C / ε ≤ t := le_max_left _ _
  have hρInvSq : (ρ ^ 2)⁻¹ = 4 / (p * (1 - p)) := by
    rw [hρSq, inv_div]
  have hDivEq :
      C / (ε * ρ ^ (2 * M) / (8 * C)) ^ 2 =
        64 * (C ^ 3 / ε ^ 2) * (4 / (p * (1 - p))) ^ (2 * M) := by
    have hρPowSq : (ρ ^ (2 * M)) ^ 2 = (ρ ^ 2) ^ (2 * M) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hInvPow : ((ρ ^ 2) ^ (2 * M))⁻¹ = (4 / (p * (1 - p))) ^ (2 * M) := by
      rw [← inv_pow, hρInvSq]
    have hεNe : ε ≠ 0 := hε0.ne'
    have hρ2Ne : (ρ ^ 2) ^ (2 * M) ≠ 0 := (pow_pos (pow_pos hρ0 2) _).ne'
    rw [div_pow, mul_pow, hρPowSq, div_div_eq_mul_div, ← hInvPow]
    field_simp [hεNe, hρ2Ne]
    ring
  have hC3 : C ^ 3 / ε ^ 2 ≤ t ^ 3 := by
    have h1 : C ^ 3 / ε ^ 2 = ε * (C / ε) ^ 3 := by field_simp [hε0.ne']
    rw [h1]
    calc ε * (C / ε) ^ 3 ≤ 1 * (C / ε) ^ 3 :=
          mul_le_mul_of_nonneg_right hε1 (by positivity)
      _ = (C / ε) ^ 3 := one_mul _
      _ ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) hCε 3
  have hCube64 : t ^ 3 ≤ ((64 : ℝ) ^ (32 : ℕ)) ^ t := by
    have h1 : t ^ 3 ≤ (64 : ℝ) ^ t := cube_le_pow_sixtyFour t ht0.le
    have h64 : (64 : ℝ) ≤ (64 : ℝ) ^ (32 : ℕ) :=
      le_self_pow₀ (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by norm_num) h64 ht0.le)
  have h2M : (2 * M : ℝ) ≤ 34 * t := by
    have h8 : 8 * C / ε = 8 * (C / ε) := by ring
    linarith [hMLe, hCε, ht1, h8]
  set A : ℝ := 4 / (p * (1 - p))
  have hA1 : (1 : ℝ) ≤ A := by
    have h16 := sixteen_le_four_div_mul_one_sub hp0 hp1
    linarith
  have hAPow : A ^ (2 * M) ≤ (A ^ (34 : ℕ)) ^ t := by
    rw [← Real.rpow_natCast A (2 * M), ← Real.rpow_natCast A 34,
      ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hA1 (by push_cast; linarith)
  have h64t : (64 : ℝ) ≤ (64 : ℝ) ^ t := by
    calc (64 : ℝ) = (64 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 64).symm
      _ ≤ (64 : ℝ) ^ t := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
  calc C / (ε * ρ ^ (2 * M) / (8 * C)) ^ 2
      = 64 * (C ^ 3 / ε ^ 2) * A ^ (2 * M) := hDivEq
    _ ≤ 64 * t ^ 3 * A ^ (2 * M) := by gcongr
    _ ≤ (64 : ℝ) ^ t * ((64 : ℝ) ^ (32 : ℕ)) ^ t * (A ^ (34 : ℕ)) ^ t := by
        have hA_nn : 0 ≤ A ^ (2 * M) := by positivity
        have h64_nn : 0 ≤ (64 : ℝ) ^ t := by positivity
        have h6432_nn : 0 ≤ ((64 : ℝ) ^ (32 : ℕ)) ^ t := by positivity
        exact mul_le_mul (mul_le_mul h64t hCube64 (by positivity) h64_nn) hAPow hA_nn
          (mul_nonneg h64_nn h6432_nn)
    _ = ((64 : ℝ) * (64 : ℝ) ^ (32 : ℕ) * A ^ (34 : ℕ)) ^ t := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
    _ = friedgutJuntaExpBase p ^ t := by rw [friedgutJuntaExpBase_def]

private lemma sum_high_degree_not_subset_le_aux {p C ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) {M : ℕ} (hMPos : (0 : ℝ) < (M : ℝ)) (hMGt : 8 * C / ε < (M : ℝ))
    (J : Finset X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)]
    (hInf : pBiasedTotalInf p ℱ ≤ C) :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 ≤ ε / 8 := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hlamLe : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hMulM : (M : ℝ) *
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
        pBiasedFourier p Finset.univ f S ^ 2 ≤ C := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
            (M : ℝ) * pBiasedFourier p Finset.univ f S ^ 2
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
            (S.card : ℝ) * pBiasedFourier p Finset.univ f S ^ 2 :=
          Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.mem_filter.mp hS).2.2.le) (sq_nonneg _)
      _ ≤ ∑ S : Finset X, (S.card : ℝ) * pBiasedFourier p Finset.univ f S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
      _ = p * (1 - p) * pBiasedTotalInf p ℱ := sum_card_mul_fourier_sq_eq_totalInf_aux hp0 hp1 ℱ
      _ ≤ 1 * C := mul_le_mul hlamLe hInf (pBiasedTotalInf_nonneg hpIcc ℱ) zero_le_one
      _ = C := one_mul C
  have hDiv : C / (M : ℝ) ≤ ε / 8 := by
    rw [div_le_div_iff₀ hMPos (by norm_num : (0 : ℝ) < 8)]
    have hStep := (div_lt_iff₀ hε0).mp hMGt
    linarith
  exact ((le_div_iff₀' hMPos).mpr hMulM).trans hDiv

private lemma sum_low_degree_not_subset_le_aux {p C ε ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC : 0 < C) (hε0 : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρBound : ρ ^ 2 ≤ p * (1 - p) / 4) (M : ℕ) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)]
    (hInf : pBiasedTotalInf p ℱ ≤ C) :
    let θ : ℝ := ε * ρ ^ (2 * M) / (8 * C)
    let J : Finset X := Finset.univ.filter (fun x : X ↦ θ ^ 2 ≤ pBiasedCoordInf p x ℱ)
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 ≤ ε / 8 := by
  dsimp only
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  set θ : ℝ := ε * ρ ^ (2 * M) / (8 * C)
  set J : Finset X := Finset.univ.filter (fun x : X ↦ θ ^ 2 ≤ pBiasedCoordInf p x ℱ)
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hθ0 : 0 < θ := div_pos (mul_pos hε0 (pow_pos hρ0 _)) (by positivity)
  have hCover :
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
          pBiasedFourier p Finset.univ f S ^ 2 ≤
        ∑ x ∈ Jᶜ, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
          pBiasedFourier p Finset.univ f S ^ 2 := by
    calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
            pBiasedFourier p Finset.univ f S ^ 2
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
            ∑ x ∈ Jᶜ, if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hNotSub : ¬ S ⊆ J := (Finset.mem_filter.mp hS).2.1
          rw [Finset.not_subset] at hNotSub
          obtain ⟨x₀, hx₀S, hx₀J⟩ := hNotSub
          have hx₀Jc : x₀ ∈ Jᶜ := Finset.mem_compl.mpr hx₀J
          calc pBiasedFourier p Finset.univ f S ^ 2
              = if x₀ ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := by simp [hx₀S]
            _ ≤ ∑ x ∈ Jᶜ, if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 :=
                Finset.single_le_sum
                  (f := fun x : X ↦ if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0)
                  (fun x _ ↦ by split_ifs <;> positivity) hx₀Jc
      _ = ∑ x ∈ Jᶜ,
            ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
              if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := Finset.sum_comm
      _ ≤ ∑ x ∈ Jᶜ,
            ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
              pBiasedFourier p Finset.univ f S ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
          intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          exact ⟨hS.2, hS.1.2⟩
  have hEach : ∑ x ∈ Jᶜ,
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
        pBiasedFourier p Finset.univ f S ^ 2 ≤
      (θ / ρ ^ (2 * M)) * C := by
    calc ∑ x ∈ Jᶜ,
            ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
              pBiasedFourier p Finset.univ f S ^ 2
        ≤ ∑ x ∈ Jᶜ, (θ / ρ ^ (2 * M)) * pBiasedCoordInf p x ℱ := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hxNotJ : x ∉ J := Finset.mem_compl.mp hx
          have hLt : pBiasedCoordInf p x ℱ < θ ^ 2 := by simpa [J] using hxNotJ
          exact sum_low_degree_coord_le_aux hp0 hp1 hρ0 hρ1 hρBound hθ0 M x ℱ hLt.le
      _ = (θ / ρ ^ (2 * M)) * ∑ x ∈ Jᶜ, pBiasedCoordInf p x ℱ := (Finset.mul_sum _ _ _).symm
      _ ≤ (θ / ρ ^ (2 * M)) * pBiasedTotalInf p ℱ := by
          rw [pBiasedTotalInf_def]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Jᶜ)
              fun x _ _ ↦ pBiasedCoordInf_nonneg hpIcc x ℱ) (by positivity)
      _ ≤ (θ / ρ ^ (2 * M)) * C := mul_le_mul_of_nonneg_left hInf (by positivity)
  have hThetaEq : (θ / ρ ^ (2 * M)) * C = ε / 8 := by
    have hρPowNe : ρ ^ (2 * M) ≠ 0 := (pow_pos hρ0 _).ne'
    dsimp [θ]
    field_simp [hρPowNe, hC.ne']
  exact (hCover.trans hEach).trans_eq hThetaEq

end FixedNoiseEngine

/-! ### Exponential $p$-Biased Friedgut Junta Theorem -/

section ExponentialJunta

variable {X : Type*} [Fintype X]

/-- **Quantitative Exponential $p$-Biased Friedgut Junta Theorem**:
for every $p \in (0, 1)$, $C > 0$, $\varepsilon \in (0, 1]$, and every set family
$\mathcal{F} \subseteq \mathcal{P}(X)$ with total $p$-biased influence
$I_p(\mathcal{F}) \le C$, there exists a coordinate set $J \subseteq X$ and a $J$-junta family
$\mathcal{G} \subseteq \mathcal{P}(X)$ such that $\mu_p(\mathcal{F} \triangle \mathcal{G}) \le
\varepsilon$ and $|J| \le \text{friedgutJuntaExpBase}(p)^{\max(C / \varepsilon,\, 1)}$.
When $C \ge \varepsilon$ (in particular when $C \ge 1$ and $\varepsilon \le 1$), the exponent is
simply $C / \varepsilon$. -/
theorem exists_junta_card_le_rpow_of_pBiasedTotalInf_le {p C ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ℱ : Set (Finset X)) (hInf : pBiasedTotalInf p ℱ ≤ C) :
    ∃ (J : Finset X) (𝒢 : Set (Finset X)),
      (J.card : ℝ) ≤ friedgutJuntaExpBase p ^ max (C / ε) 1 ∧
      FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff ℱ 𝒢) ≤ ε := by
  classical
  -- Step 1: set the fixed noise parameter `ρ`, degree cutoff `M`, threshold `τ`, and junta `J`.
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlamLe : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  let ρ : ℝ := Real.sqrt (p * (1 - p)) / 2
  have hρ0 : 0 < ρ := div_pos (Real.sqrt_pos.mpr hlam) zero_lt_two
  have hρSq : ρ ^ 2 = p * (1 - p) / 4 := by
    dsimp [ρ]; rw [div_pow, Real.sq_sqrt hlam.le]; norm_num
  have hρ1 : ρ ≤ 1 := by nlinarith [hρSq, hlamLe]
  let M : ℕ := Nat.floor (8 * C / ε) + 1
  have hMPos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMGt : 8 * C / ε < (M : ℝ) := by
    simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (8 * C / ε)
  have hMLe : (M : ℝ) ≤ 8 * C / ε + 1 := by
    have hFl : (Nat.floor (8 * C / ε) : ℝ) ≤ 8 * C / ε := Nat.floor_le (by positivity)
    dsimp [M]; push_cast; linarith
  let θ : ℝ := ε * ρ ^ (2 * M) / (8 * C)
  have hτ0 : 0 < θ ^ 2 := pow_pos (div_pos (mul_pos hε0 (pow_pos hρ0 _)) (by positivity)) 2
  let J : Finset X := Finset.univ.filter (fun x : X ↦ θ ^ 2 ≤ pBiasedCoordInf p x ℱ)
  -- Step 2: bound `|J|` via Markov's inequality and the explicit exponential base.
  have hJCardDiv : (J.card : ℝ) ≤ C / θ ^ 2 := by
    have hMul : (J.card : ℝ) * θ ^ 2 ≤ C := by
      calc (J.card : ℝ) * θ ^ 2 = ∑ _x ∈ J, θ ^ 2 := by simp
        _ ≤ ∑ x ∈ J, pBiasedCoordInf p x ℱ :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x : X, pBiasedCoordInf p x ℱ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
              fun x _ _ ↦ pBiasedCoordInf_nonneg hpIcc x ℱ
        _ = pBiasedTotalInf p ℱ := (pBiasedTotalInf_def p ℱ).symm
        _ ≤ C := hInf
    exact (le_div_iff₀ hτ0).mpr hMul
  have hCardBound : (J.card : ℝ) ≤ friedgutJuntaExpBase p ^ max (C / ε) 1 :=
    hJCardDiv.trans (friedgutJunta_card_bound_aux hp0 hp1 hC hε0 hε1 hρ0 hρSq hMLe)
  -- Step 3: split the off-`J` Fourier weight into low-degree (`|S| ≤ M`) and high-degree tails.
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  have hSplit :
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J),
          pBiasedFourier p Finset.univ f S ^ 2 =
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
            pBiasedFourier p Finset.univ f S ^ 2 +
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
            pBiasedFourier p Finset.univ f S ^ 2 := by
    rw [← Finset.sum_union]
    · congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases hSub : S ⊆ J
      · simp [hSub]
      · simp [hSub, le_or_gt]
    · refine Finset.disjoint_left.mpr fun S h1 h2 ↦ ?_
      have hLe := (Finset.mem_filter.mp h1).2.2
      have hGt := (Finset.mem_filter.mp h2).2.2
      omega
  have hHigh :
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
          pBiasedFourier p Finset.univ f S ^ 2 ≤ ε / 8 :=
    sum_high_degree_not_subset_le_aux hp0 hp1 hε0 hMPos hMGt J ℱ hInf
  have hLow :
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
          pBiasedFourier p Finset.univ f S ^ 2 ≤ ε / 8 :=
    sum_low_degree_not_subset_le_aux hp0 hp1 hC hε0 hρ0 hρ1 hρSq.le M ℱ hInf
  -- Step 4: round the Fourier truncation on `J` to a `J`-junta family and combine bounds.
  have hRound := pBiasedMeasure_symmDiff_round_le_aux hp0 hp1 J ℱ
  refine ⟨J, _, hCardBound, hRound.1, ?_⟩
  linarith [hRound.2, hSplit, hHigh, hLow]

/-- Corollary of `exists_junta_card_le_rpow_of_pBiasedTotalInf_le` when $C \ge 1$ and
$\varepsilon \in (0, 1]$: there exists a $J$-junta $\mathcal{G}$ with
$|J| \le \text{friedgutJuntaExpBase}(p)^{C / \varepsilon}$ and
$\mu_p(\mathcal{F} \triangle \mathcal{G}) \le \varepsilon$. -/
theorem exists_junta_card_le_exp_of_pBiasedTotalInf_le {p C ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hC : 1 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ℱ : Set (Finset X)) (hInf : pBiasedTotalInf p ℱ ≤ C) :
    ∃ (J : Finset X) (𝒢 : Set (Finset X)),
      (J.card : ℝ) ≤ friedgutJuntaExpBase p ^ (C / ε) ∧
      FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff ℱ 𝒢) ≤ ε := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hRatio : 1 ≤ C / ε := (one_le_div hε0).mpr (hε1.trans hC)
  obtain ⟨J, 𝒢, hCard, hDep, hDist⟩ :=
    exists_junta_card_le_rpow_of_pBiasedTotalInf_le hp0 hp1 hC0 hε0 hε1 ℱ hInf
  rw [max_eq_left hRatio] at hCard
  exact ⟨J, 𝒢, hCard, hDep, hDist⟩

/-- Strict-error exponential junta approximation for $C \ge 1$ and $\varepsilon \in (0, 1]$:
replacing $\varepsilon$ by $\varepsilon / 2$ yields $\mu_p(\mathcal{F} \triangle \mathcal{G}) <
\varepsilon$ with $|J| \le (\text{friedgutJuntaExpBase}(p)^2)^{C / \varepsilon}$. -/
theorem exists_junta_card_le_exp_lt_of_pBiasedTotalInf_le {p C ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hC : 1 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ℱ : Set (Finset X)) (hInf : pBiasedTotalInf p ℱ ≤ C) :
    ∃ (J : Finset X) (𝒢 : Set (Finset X)),
      (J.card : ℝ) ≤ (friedgutJuntaExpBase p ^ (2 : ℕ)) ^ (C / ε) ∧
      FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff ℱ 𝒢) < ε := by
  obtain ⟨J, 𝒢, hCard, hDep, hDist⟩ :=
    exists_junta_card_le_exp_of_pBiasedTotalInf_le hp0 hp1 hC (half_pos hε0) (by linarith) ℱ hInf
  refine ⟨J, 𝒢, ?_, hDep, lt_of_le_of_lt hDist (half_lt_self hε0)⟩
  have hBasePos : 0 < friedgutJuntaExpBase p := lt_of_lt_of_le zero_lt_one
    (one_le_friedgutJuntaExpBase hp0 hp1)
  have hEq : friedgutJuntaExpBase p ^ (C / (ε / 2)) =
      (friedgutJuntaExpBase p ^ (2 : ℕ)) ^ (C / ε) := by
    rw [← Real.rpow_natCast (friedgutJuntaExpBase p) 2, ← Real.rpow_mul hBasePos.le]
    congr 1
    push_cast
    ring
  rwa [hEq] at hCard

end ExponentialJunta

/-! ### Integral Margulis–Russo Lemma -/

section IntegralMargulisRusso

variable {X : Type*} [Fintype X]

/-- Continuity of the $p$-biased total influence $q \mapsto I_q(\mathcal{F})$ on $\mathbb{R}$. -/
private lemma continuous_pBiasedTotalInf_aux (ℱ : Set (Finset X)) :
    Continuous (fun q : ℝ ↦ pBiasedTotalInf q ℱ) := by
  classical
  have hFun : (fun q : ℝ ↦ pBiasedTotalInf q ℱ) =
      fun q ↦ ∑ x : X, pBiasedMeasure q {A : Finset X | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)} := by
    funext q
    rw [pBiasedTotalInf_def]
    exact Finset.sum_congr rfl fun x _ ↦ pBiasedCoordInf_def q x ℱ
  rw [hFun]
  refine Finset.induction_on (Finset.univ : Finset X) (by simpa using continuous_const) ?_
  intro x s hx ih
  simp only [Finset.sum_insert hx]
  exact (continuous_pBiasedMeasure _).add ih

/-- **Integral Margulis–Russo bound**: for every upper set $\mathcal{F} \subseteq \mathcal{P}(X)$
and every interval $[a, b] \subseteq [0, 1]$ with $a < b$, there exists $q \in [a, b]$ such that
$I_q(\mathcal{F}) \le (b - a)^{-1}$. -/
theorem exists_pBiasedTotalInf_le_inv_sub {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ q ∈ Set.Icc a b, pBiasedTotalInf q ℱ ≤ (b - a)⁻¹ := by
  by_contra hAll
  push Not at hAll
  have hCont : Continuous (fun q : ℝ ↦ pBiasedTotalInf q ℱ) := continuous_pBiasedTotalInf_aux ℱ
  have hInt : IntervalIntegrable (fun q : ℝ ↦ pBiasedTotalInf q ℱ) MeasureTheory.volume a b :=
    hCont.intervalIntegrable a b
  have hFTC : ∫ q in a..b, pBiasedTotalInf q ℱ = pBiasedMeasure b ℱ - pBiasedMeasure a ℱ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q _ ↦ hasDerivAt_pBiasedMeasure hℱ q) hInt
  have hDiffLe : pBiasedMeasure b ℱ - pBiasedMeasure a ℱ ≤ 1 := by
    have hb1 : pBiasedMeasure b ℱ ≤ 1 := pBiasedMeasure_le_one ⟨ha.trans hab.le, hb⟩ ℱ
    have ha0 : 0 ≤ pBiasedMeasure a ℱ := pBiasedMeasure_nonneg ⟨ha, hab.le.trans hb⟩ ℱ
    linarith
  have hMin : ∃ q₀ ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      pBiasedTotalInf q₀ ℱ ≤ pBiasedTotalInf q ℱ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hCont.continuousOn
  obtain ⟨q₀, hq₀, hq₀Min⟩ := hMin
  have hGt : (b - a)⁻¹ < pBiasedTotalInf q₀ ℱ := hAll q₀ hq₀
  have hConstInt : ∫ _q in a..b, pBiasedTotalInf q₀ ℱ ≤ ∫ q in a..b, pBiasedTotalInf q ℱ := by
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hInt fun q hq ↦ ?_
    exact hq₀Min q hq
  rw [intervalIntegral.integral_const, smul_eq_mul, hFTC] at hConstInt
  have hbaPos : 0 < b - a := sub_pos.mpr hab
  have hOneLt : 1 < (b - a) * pBiasedTotalInf q₀ ℱ := by
    calc (1 : ℝ) = (b - a) * (b - a)⁻¹ := (mul_inv_cancel₀ hbaPos.ne').symm
      _ < (b - a) * pBiasedTotalInf q₀ ℱ := mul_lt_mul_of_pos_left hGt hbaPos
  linarith

end IntegralMargulisRusso

/-! ### Sharpness and Dictator Witnesses -/

section DictatorWitness

/-- For a dictator family $\mathcal{D}_x = \{A \subseteq X \mid x \in A\}$ on a finite ground type
$X$, its $p$-biased total influence equals $1$ identically for every $p \in \mathbb{R}$. -/
theorem pBiasedTotalInf_dictator_eq_one {X : Type*} [Fintype X] (p : ℝ) (x : X) :
    pBiasedTotalInf p (principalUpper ({x} : Finset X)) = 1 := by
  rw [pBiasedTotalInf_principalUpper]
  simp

/-- A dictator family $\mathcal{D}_x$ depends only on $\{x\}$ and is approximated with zero error by
itself under every $p$-biased measure. -/
theorem pBiasedMeasure_symmDiff_dictator_self {X : Type*} [Fintype X] (p : ℝ) (x : X) :
    FamilyDependsOnlyOn ({x} : Finset X) (principalUpper ({x} : Finset X)) ∧
      pBiasedMeasure p (symmDiff (principalUpper ({x} : Finset X))
        (principalUpper ({x} : Finset X))) = 0 := by
  refine ⟨fun A B hAB ↦ ?_, by simp⟩
  simp only [mem_principalUpper_iff, Finset.singleton_subset_iff]
  exact hAB x (Finset.mem_singleton_self x)

end DictatorWitness

end BooleanFunction
