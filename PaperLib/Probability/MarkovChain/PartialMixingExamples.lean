module

public import PaperLib.Probability.MarkovChain.PartialMixing
public import TauCeti.Probability.MarkovChain.Examples.Cycle

import PaperLib.Probability.MarkovChain.Conductance

/-!
# Two-State Witnesses for Separation Times, Partial Mixing, and Large-Set Hitting

This module evaluates the separation-time, positive-step separation-time, partial-mixing-time,
spectral-localization, and large-set hitting-time parameters from
`PaperLib.Probability.MarkovChain.PartialMixing` on explicit two-state chains on `Fin 2`:
`swapMatrixFinTwo.lazyChain`, `flipChainFinTwo`, and the deterministic $2$-cycle Markov kernel
`cycleKernel 2`.

## Main declarations

* `PaperLib.Matrix`:
  - `PaperLib.Matrix.swapMatrixFinTwo_lazyChain_pow_apply`,
    `PaperLib.Matrix.maxSepDist_lazyChain_swapMatrixFinTwo`,
    `PaperLib.Matrix.separationTime_lazyChain_swapMatrixFinTwo`,
    `PaperLib.Matrix.stdSeparationTime_lazyChain_swapMatrixFinTwo`,
    `PaperLib.Matrix.posSeparationTime_lazyChain_swapMatrixFinTwo`,
    `PaperLib.Matrix.partialMixingTime_lazyChain_swapMatrixFinTwo`.
  - `PaperLib.Matrix.flipChainFinTwo_eq_lazyChain_lazyChain`,
    `PaperLib.Matrix.flipChainFinTwo_pow_apply`,
    `PaperLib.Matrix.maxSepDist_flipChainFinTwo`,
    `PaperLib.Matrix.stdMixingTime_flipChainFinTwo`,
    `PaperLib.Matrix.stdSeparationTime_flipChainFinTwo`,
    `PaperLib.Matrix.posSeparationTime_flipChainFinTwo_quarter`,
    `PaperLib.Matrix.partialMixingTime_flipChainFinTwo_three_four`,
    `PaperLib.Matrix.spectrum_flipChainFinTwo_mem_Icc`.
* `PaperLib.ProbabilityTheory.Kernel`:
  - `PaperLib.ProbabilityTheory.Kernel.stdLargeSetHittingTime_cycleKernel_two`.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace PaperLib.Matrix

open _root_.Matrix

private lemma quarter_lt_exp_neg_one : (1 / 4 : ℝ) < Real.exp (-1) := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  have hsq :
      (1 / 2 : ℝ) * (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
    mul_lt_mul'' hhalf hhalf (by norm_num) (by norm_num)
  rw [← Real.exp_add] at hsq
  norm_num at hsq ⊢
  exact hsq

private lemma exp_neg_one_lt_half : Real.exp (-1) < (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) h2

/-- Positive powers of `swapMatrixFinTwo.lazyChain` equal the constant $1 / 2$ matrix. -/
theorem swapMatrixFinTwo_lazyChain_pow_apply (t : ℕ) (ht : 1 ≤ t) (i j : Fin 2) :
    (swapMatrixFinTwo.lazyChain ^ t) i j = 1 / 2 := by
  induction t generalizing i j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [pow_one, lazyChain_apply]
      fin_cases i <;> fin_cases j <;> norm_num [swapMatrixFinTwo_apply]
    | succ m =>
      rw [pow_succ, _root_.Matrix.mul_apply, Fin.sum_univ_two,
        ih (Nat.succ_pos m) i 0, ih (Nat.succ_pos m) i 1]
      fin_cases j <;> norm_num [lazyChain_apply, swapMatrixFinTwo_apply]

/-- Exact separation distance of `swapMatrixFinTwo.lazyChain` with respect to the uniform
distribution on `Fin 2`. -/
theorem maxSepDist_lazyChain_swapMatrixFinTwo (t : ℕ) :
    swapMatrixFinTwo.lazyChain.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t =
      if t = 0 then 1 else 0 := by
  have hpos : ∀ y : Fin 2, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  rw [maxSepDist_eq_sup']
  have hfrom (x : Fin 2) :
      swapMatrixFinTwo.lazyChain.separationDistFrom (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x t =
        if t = 0 then 1 else 0 := by
    rw [separationDistFrom_eq_sup' _ hpos]
    cases t with
    | zero =>
      simp only [pow_zero, ↓reduceIte]
      apply le_antisymm
      · refine sup'_le _ _ fun y _ ↦ ?_
        fin_cases x <;> fin_cases y <;> norm_num [_root_.Matrix.one_apply]
      · fin_cases x
        · exact le_trans (by norm_num [_root_.Matrix.one_apply])
            (le_sup' (f := fun y : Fin 2 ↦ 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 y / (1 / 2 : ℝ))
              (mem_univ (1 : Fin 2)))
        · exact le_trans (by norm_num [_root_.Matrix.one_apply])
            (le_sup' (f := fun y : Fin 2 ↦ 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 y / (1 / 2 : ℝ))
              (mem_univ (0 : Fin 2)))
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hconst : ∀ y : Fin 2,
          1 - (swapMatrixFinTwo.lazyChain ^ (n + 1)) x y / (1 / 2 : ℝ) = 0 := fun y ↦ by
        rw [swapMatrixFinTwo_lazyChain_pow_apply (n + 1) (Nat.succ_pos n) x y]; norm_num
      apply le_antisymm
      · exact sup'_le _ _ fun y _ ↦ (hconst y).le
      · exact (hconst 0).ge.trans
          (le_sup' (f := fun y : Fin 2 ↦
            1 - (swapMatrixFinTwo.lazyChain ^ (n + 1)) x y / (1 / 2 : ℝ)) (mem_univ (0 : Fin 2)))
  simp_rw [hfrom]
  exact sup'_const univ_nonempty _

/-- Exact separation time of `swapMatrixFinTwo.lazyChain` for every threshold
$\varepsilon \in [0, 1)$. -/
theorem separationTime_lazyChain_swapMatrixFinTwo {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    separationTime swapMatrixFinTwo.lazyChain (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε = 1 := by
  have h1 : swapMatrixFinTwo.lazyChain.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 ≤ ε := by
    rw [maxSepDist_lazyChain_swapMatrixFinTwo]; simpa using hε0
  have hle : separationTime swapMatrixFinTwo.lazyChain (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε ≤ 1 :=
    separationTime_le_of_maxSepDist_le h1
  have hne : {t : ℕ |
      swapMatrixFinTwo.lazyChain.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t ≤ ε}.Nonempty :=
    ⟨1, h1⟩
  have hzero : separationTime swapMatrixFinTwo.lazyChain (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε ≠ 0 := by
    intro h0
    have hm := maxSepDist_separationTime_le hne
    rw [h0, maxSepDist_lazyChain_swapMatrixFinTwo] at hm
    simp at hm
    linarith
  omega

/-- Exact standard separation time of `swapMatrixFinTwo.lazyChain`. -/
theorem stdSeparationTime_lazyChain_swapMatrixFinTwo :
    stdSeparationTime swapMatrixFinTwo.lazyChain (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 := by
  rw [stdSeparationTime_def]
  exact separationTime_lazyChain_swapMatrixFinTwo (Real.exp_pos _).le
    (exp_neg_one_lt_half.trans (by norm_num))

/-- Exact positive-step separation time of `swapMatrixFinTwo.lazyChain` for every nonnegative
threshold $\varepsilon \ge 0$. -/
theorem posSeparationTime_lazyChain_swapMatrixFinTwo {ε : ℝ} (hε : 0 ≤ ε) :
    posSeparationTime swapMatrixFinTwo.lazyChain (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε = 1 := by
  have hmem : (1 : ℕ) ∈ {t : ℕ | 1 ≤ t ∧
      swapMatrixFinTwo.lazyChain.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t ≤ ε} :=
    ⟨le_rfl, by rw [maxSepDist_lazyChain_swapMatrixFinTwo]; simpa using hε⟩
  exact le_antisymm (posSeparationTime_le_of_maxSepDist_le hmem.1 hmem.2)
    (one_le_posSeparationTime ⟨1, hmem⟩)

/-- Exact partial mixing time of `swapMatrixFinTwo.lazyChain` whenever $0 < k$ and
$\tilde{k} \le k$. -/
theorem partialMixingTime_lazyChain_swapMatrixFinTwo {kTilde k : ℕ} (hk0 : 0 < k)
    (hk : kTilde ≤ k) :
    partialMixingTime swapMatrixFinTwo.lazyChain (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) kTilde k = 1 := by
  rw [partialMixingTime_eq_posSeparationTime _ _ _ hk0]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hle : (kTilde : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (Nat.cast_le.mpr hk)
  exact posSeparationTime_lazyChain_swapMatrixFinTwo (by linarith)

/-- `flipChainFinTwo` is the lazy chain of `swapMatrixFinTwo.lazyChain`. -/
theorem flipChainFinTwo_eq_lazyChain_lazyChain :
    flipChainFinTwo = swapMatrixFinTwo.lazyChain.lazyChain := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipChainFinTwo_apply, lazyChain_apply, swapMatrixFinTwo_apply]

/-- Closed-form $t$-step transition probabilities of `flipChainFinTwo`. -/
theorem flipChainFinTwo_pow_apply (t : ℕ) (i j : Fin 2) :
    (flipChainFinTwo ^ t) i j =
      if i = j then (1 + (1 / 2 : ℝ) ^ t) / 2 else (1 - (1 / 2 : ℝ) ^ t) / 2 := by
  induction t generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> norm_num [_root_.Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ih, flipChainFinTwo_apply, pow_succ] <;> ring

/-- Exact geometric separation distance of `flipChainFinTwo`: $s(t) = 2^{-t}$. -/
theorem maxSepDist_flipChainFinTwo (t : ℕ) :
    flipChainFinTwo.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t = (1 / 2 : ℝ) ^ t := by
  have hpos : ∀ y : Fin 2, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
  rw [maxSepDist_eq_sup']
  have hfrom (x : Fin 2) :
      flipChainFinTwo.separationDistFrom (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x t = (1 / 2 : ℝ) ^ t := by
    rw [separationDistFrom_eq_sup' _ hpos]
    apply le_antisymm
    · refine sup'_le _ _ fun y _ ↦ ?_
      rw [flipChainFinTwo_pow_apply]
      split_ifs <;> linarith
    · fin_cases x
      · refine le_trans ?_
          (le_sup' (f := fun y : Fin 2 ↦ 1 - (flipChainFinTwo ^ t) 0 y / (1 / 2 : ℝ))
            (mem_univ (1 : Fin 2)))
        rw [flipChainFinTwo_pow_apply]
        simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        linarith
      · refine le_trans ?_
          (le_sup' (f := fun y : Fin 2 ↦ 1 - (flipChainFinTwo ^ t) 1 y / (1 / 2 : ℝ))
            (mem_univ (0 : Fin 2)))
        rw [flipChainFinTwo_pow_apply]
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        linarith
  simp_rw [hfrom]
  exact sup'_const univ_nonempty _

/-- Exact standard mixing time of `flipChainFinTwo`: $t_{\mathrm{mix}} = 1$. -/
theorem stdMixingTime_flipChainFinTwo :
    stdMixingTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 := by
  rw [stdMixingTime_def]
  exact mixingTime_flipChainFinTwo_quarter

/-- Exact standard separation time of `flipChainFinTwo`: $t_{\mathrm{sep}} = 2$. -/
theorem stdSeparationTime_flipChainFinTwo :
    stdSeparationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 2 := by
  rw [stdSeparationTime_def]
  have h2 : flipChainFinTwo.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 2 ≤ Real.exp (-1) := by
    rw [maxSepDist_flipChainFinTwo]
    linarith [quarter_lt_exp_neg_one]
  have hle : separationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (Real.exp (-1)) ≤ 2 :=
    separationTime_le_of_maxSepDist_le h2
  have hne : {t : ℕ |
      flipChainFinTwo.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t ≤ Real.exp (-1)}.Nonempty :=
    ⟨2, h2⟩
  have hm := maxSepDist_separationTime_le hne
  have h0 : separationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (Real.exp (-1)) ≠ 0 := by
    intro hz
    rw [hz, maxSepDist_flipChainFinTwo] at hm
    linarith [exp_neg_one_lt_half]
  have h1 : separationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (Real.exp (-1)) ≠ 1 := by
    intro ho
    rw [ho, maxSepDist_flipChainFinTwo] at hm
    linarith [exp_neg_one_lt_half]
  omega

/-- Exact positive-step separation time of `flipChainFinTwo` at threshold $1 / 4$: equal to $2$. -/
theorem posSeparationTime_flipChainFinTwo_quarter :
    posSeparationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) = 2 := by
  have h2 : flipChainFinTwo.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 2 ≤ (1 / 4 : ℝ) := by
    rw [maxSepDist_flipChainFinTwo]; norm_num
  have hle : posSeparationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ≤ 2 :=
    posSeparationTime_le_of_maxSepDist_le (by omega) h2
  have hne : {t : ℕ | 1 ≤ t ∧
      flipChainFinTwo.maxSepDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t ≤ (1 / 4 : ℝ)}.Nonempty :=
    ⟨2, by omega, h2⟩
  have hge1 : 1 ≤ posSeparationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) :=
    one_le_posSeparationTime hne
  have hm := maxSepDist_posSeparationTime_le hne
  have h1 : posSeparationTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ≠ 1 := by
    intro ho
    rw [ho, maxSepDist_flipChainFinTwo] at hm
    norm_num at hm
  omega

/-- Exact partial mixing time of `flipChainFinTwo` at fraction $3 / 4$: equal to $2$. -/
theorem partialMixingTime_flipChainFinTwo_three_four :
    partialMixingTime flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 3 4 = 2 := by
  rw [partialMixingTime_eq_posSeparationTime _ _ _ (by omega : 0 < 4)]
  have hthresh : (1 : ℝ) - ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = (1 / 4 : ℝ) := by norm_num
  rw [hthresh]
  exact posSeparationTime_flipChainFinTwo_quarter

/-- Every complex eigenvalue of `flipChainFinTwo` is real and lies in $[0, 1]$. -/
theorem spectrum_flipChainFinTwo_mem_Icc {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (flipChainFinTwo.map Complex.ofReal)) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1 := by
  rw [flipChainFinTwo_eq_lazyChain_lazyChain] at hμ
  exact eigenvalue_mem_Icc_zero_one_of_isReversibleMeasure_lazyChain
    (isStochasticMatrix_lazyChain isStochasticMatrix_swapMatrixFinTwo)
    (isReversibleMeasure_lazyChain isReversibleMeasure_swapMatrixFinTwo)
    (fun _ ↦ by norm_num) hμ

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory.Kernel

open _root_.ProbabilityTheory.Kernel

/-- Non-vacuity witness on `Fin 2`: the deterministic $2$-cycle kernel `cycleKernel 2` has
standard large-set hitting time equal to $1$ under `uniformOn Set.univ`. -/
theorem stdLargeSetHittingTime_cycleKernel_two :
    stdLargeSetHittingTime (cycleKernel 2) (uniformOn (Set.univ : Set (Fin 2))) = 1 := by
  have hhit_ne : ∀ (u : Fin 2) (A : Set (Fin 2)), u ∉ A → A.Nonempty →
      (cycleKernel 2).meanSetHittingTime A u = 1 := by
    intro u A hu hne
    have hsucc : u + 1 ∈ A := by
      obtain ⟨v, hv⟩ := hne
      fin_cases u <;> fin_cases v
      · exact absurd hv hu
      · exact hv
      · exact hv
      · exact absurd hv hu
    rw [(cycleKernel 2).meanSetHittingTime_eq_one_add_lintegral MeasurableSet.of_discrete hu,
      cycleKernel_apply,
      lintegral_dirac' _ ((cycleKernel 2).measurable_meanSetHittingTime MeasurableSet.of_discrete),
      (cycleKernel 2).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete hsucc,
      add_zero]
  rw [stdLargeSetHittingTime_def]
  apply le_antisymm
  · rw [largeSetHittingTime_le_iff]
    intro u A hA
    by_cases hu : u ∈ A
    · rw [(cycleKernel 2).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete hu]
      exact zero_le
    · have hne : A.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, measureReal_empty] at hA
        norm_num at hA
      exact (hhit_ne u A hu hne).le
  · have h1 : (1 / 4 : ℝ) ≤ (uniformOn (Set.univ : Set (Fin 2))).real {(1 : Fin 2)} := by
      rw [uniformOn_fin_two_real_singleton]
      norm_num
    have hhit : (cycleKernel 2).meanSetHittingTime {(1 : Fin 2)} 0 = 1 :=
      hhit_ne 0 {1} (by decide) ⟨1, rfl⟩
    exact hhit.ge.trans
      (meanSetHittingTime_le_largeSetHittingTime (cycleKernel 2)
        (uniformOn (Set.univ : Set (Fin 2))) h1 0)

end PaperLib.ProbabilityTheory.Kernel
