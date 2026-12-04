module

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.Moments.Tilted

/-!
# Log-Hellinger Cumulant Generating Function, Exponential Tilting, and Hypothesis Testing

Cumulant generating functions of likelihood ratios, exponentially tilted probability families,
Kullback–Leibler variational and Bregman identities, smoothness and convexity on open finiteness
intervals, and randomized-test data processing inequalities on general measurable spaces.

## Main definitions

* `PaperLib.InformationTheory.hellingerMGF`, `PaperLib.InformationTheory.logHellingerCGF`:
  Hellinger moment and cumulant generating functions $\Lambda(s) = \log H_{1-s}(P \Vert Q)$
  (extended via $H_s(Q \Vert P)$ for $s \ge 1$).
* `PaperLib.InformationTheory.bernoulliTestKernel`: randomized binary test Markov kernel.
* `PaperLib.InformationTheory.tiltedMeasure`: exponentially tilted probability family $P_s$.

## Main results

* `PaperLib.InformationTheory.hellingerMGF_symm`, `PaperLib.InformationTheory.hellingerMGF_prod`,
  `PaperLib.InformationTheory.hellingerMGF_comp_right_le`,
  `PaperLib.InformationTheory.le_hellingerMGF_comp_right`: skew-symmetry, tensorization, finite
  sums, and data processing for Hellinger moment and cumulant generating functions.
* `PaperLib.InformationTheory.bernoulliTestKernel_le_hellingerMGF`,
  `PaperLib.InformationTheory.hellingerMGF_le_bernoulliTestKernel`,
  `PaperLib.InformationTheory.half_hellingerMGF_half_sq_le_add_error`,
  `PaperLib.InformationTheory.exists_measurableSet_add_error_le_hellingerMGF`: finite-sample
  hypothesis-testing error bounds via randomized binary test kernels.
* `PaperLib.InformationTheory.isProbabilityMeasure_tiltedMeasure`,
  `PaperLib.InformationTheory.logHellingerCGF_tiltedMeasure`,
  `PaperLib.InformationTheory.mul_toReal_klDiv_add_mul_toReal_klDiv`,
  `PaperLib.InformationTheory.klDiv_tiltedMeasure_right`,
  `PaperLib.InformationTheory.klDiv_tiltedMeasure_left`,
  `PaperLib.InformationTheory.klDiv_left_tiltedMeasure`,
  `PaperLib.InformationTheory.klDiv_right_tiltedMeasure`: tilted-reference CGF shifts and KL
  variational/Bregman identities.
* `PaperLib.InformationTheory.contDiffOn_logHellingerCGF`,
  `PaperLib.InformationTheory.hasDerivAt_logHellingerCGF`,
  `PaperLib.InformationTheory.deriv_logHellingerCGF_zero`,
  `PaperLib.InformationTheory.deriv_logHellingerCGF_one`,
  `PaperLib.InformationTheory.second_deriv_logHellingerCGF_nonneg`,
  `PaperLib.InformationTheory.convexOn_logHellingerCGF`: $C^\infty$ smoothness, endpoint KL
  derivatives, nonnegativity of the second derivative, and global convexity.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Springer, 2009,
  DOI `10.1007/978-3-642-03311-7`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006,
  DOI `10.1002/047174882x`.
* O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* H. Chernoff, *A Measure of Asymptotic Efficiency for Tests of a Hypothesis Based on the sum
  of Observations*, Ann. Math. Stat., 1952, DOI `10.1214/aoms/1177729330`.
* I. Csiszár, *I-Divergence Geometry of Probability Distributions and Minimization Problems*,
  Ann. Probab., 1975, DOI `10.1214/aop/1176996454`.
-/

public section

open MeasureTheory ProbabilityTheory Set Real InformationTheory
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

/-! ### Hellinger moment generating function -/

section HellingerMGF

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The **Hellinger moment generating function** $M(s; P \Vert Q)$ of real order $s \in \mathbb{R}$
between measures $P$ and $Q$: $P(Y)$ at $s = 0$, $H_{1-s}(P \Vert Q)$ for $s < 1$ ($s \ne 0$),
and $H_s(Q \Vert P)$ for $s \ge 1$. -/
@[expose]
noncomputable def hellingerMGF (s : ℝ) (P Q : Measure Y) : ℝ≥0∞ :=
  if s = 0 then P Set.univ
  else if s < 1 then hellingerIntegral (1 - s) P Q else hellingerIntegral s Q P

/-- Definitional unfolding of `hellingerMGF`. -/
theorem hellingerMGF_def (s : ℝ) (P Q : Measure Y) : hellingerMGF s P Q =
    if s = 0 then P Set.univ else if s < 1 then hellingerIntegral (1 - s) P Q
    else hellingerIntegral s Q P := rfl

/-- At order $s = 0$, `hellingerMGF 0 P Q = P Set.univ`. -/
@[simp, grind =]
theorem hellingerMGF_zero (P Q : Measure Y) : hellingerMGF 0 P Q = P Set.univ := by
  simp [hellingerMGF_def]

/-- At order $s = 1$, `hellingerMGF 1 P Q = hellingerIntegral 1 Q P`. -/
theorem hellingerMGF_one (P Q : Measure Y) : hellingerMGF 1 P Q = hellingerIntegral 1 Q P := by
  rw [hellingerMGF_def, ite_eq_right one_ne_zero, ite_eq_right (lt_irrefl 1)]

/-- At order $s = 1$, if $Q \ll P$, then `hellingerMGF 1 P Q = Q Set.univ`. -/
theorem hellingerMGF_one_of_ac (P Q : Measure Y) [Q.HaveLebesgueDecomposition P] (hQP : Q ≪ P) :
    hellingerMGF 1 P Q = Q Set.univ := by rw [hellingerMGF_one, hellingerIntegral_one_of_ac hQP]

/-- For $s \ne 0$ and $s < 1$, `hellingerMGF s P Q = hellingerIntegral (1 - s) P Q`. -/
theorem hellingerMGF_of_lt_one {s : ℝ} (hs0 : s ≠ 0) (hs1 : s < 1) (P Q : Measure Y) :
    hellingerMGF s P Q = hellingerIntegral (1 - s) P Q := by
  rw [hellingerMGF_def, ite_eq_right hs0, ite_eq_left hs1]

/-- For $1 \le s$, `hellingerMGF s P Q = hellingerIntegral s Q P`. -/
theorem hellingerMGF_of_one_le {s : ℝ} (hs : 1 ≤ s) (P Q : Measure Y) :
    hellingerMGF s P Q = hellingerIntegral s Q P := by
  rw [hellingerMGF_def, ite_eq_right (zero_lt_one.trans_le hs).ne', ite_eq_right (not_lt.2 hs)]

/-- For $0 < s < 1$ and $\sigma$-finite $P, Q$, `hellingerMGF s P Q = hellingerIntegral s Q P`. -/
theorem hellingerMGF_of_mem_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (P Q : Measure Y)
    [SigmaFinite P] [SigmaFinite Q] : hellingerMGF s P Q = hellingerIntegral s Q P := by
  rw [hellingerMGF_of_lt_one hs0.ne' hs1, hellingerIntegral_one_sub hs0 hs1]

/-- For $s > 0$ and $\sigma$-finite $P, Q$, `hellingerMGF s P Q = hellingerIntegral s Q P`. -/
theorem hellingerMGF_of_pos {s : ℝ} (hs : 0 < s) (P Q : Measure Y)
    [SigmaFinite P] [SigmaFinite Q] : hellingerMGF s P Q = hellingerIntegral s Q P := by
  rcases lt_or_ge s 1 with hs1 | hs1
  · exact hellingerMGF_of_mem_Ioo hs hs1 P Q
  · exact hellingerMGF_of_one_le hs1 P Q

/-- For $\sigma$-finite $P$ and $s \in \mathbb{R}$, `hellingerMGF s P P = P Set.univ`. -/
@[simp, grind =]
theorem hellingerMGF_self (s : ℝ) (P : Measure Y) [SigmaFinite P] :
    hellingerMGF s P P = P Set.univ := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one),
      hellingerIntegral_self P (by linarith)]
  · exact hellingerMGF_zero P P
  · rw [hellingerMGF_of_pos hs0, hellingerIntegral_self P hs0.le]

/-- For probability measures $P, Q$ and $0 \le s \le 1$, `hellingerMGF s P Q ≤ 1`. -/
theorem hellingerMGF_le_one {s : ℝ} (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : hellingerMGF s P Q ≤ 1 := by
  rcases hs0.eq_or_lt with rfl | hs0'
  · simp
  · rcases hs1.eq_or_lt with rfl | hs1'
    · rw [hellingerMGF_one]; exact hellingerIntegral_le_one le_rfl
    · rw [hellingerMGF_of_lt_one hs0'.ne' hs1']; exact hellingerIntegral_le_one (by linarith)

/-- For probability measures $P, Q$ and $s \le 0$ or $1 < s$, `1 ≤ hellingerMGF s P Q`. -/
theorem one_le_hellingerMGF {s : ℝ} (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hs : s ≤ 0 ∨ 1 < s) : 1 ≤ hellingerMGF s P Q := by
  rcases hs with hs0 | hs1
  · rcases hs0.eq_or_lt with rfl | hs0'
    · simp
    · rw [hellingerMGF_of_lt_one hs0'.ne (hs0'.trans zero_lt_one)]
      exact one_le_hellingerIntegral (by linarith)
  · rw [hellingerMGF_of_one_le hs1.le]; exact one_le_hellingerIntegral hs1

/-- For probability measures $P, Q$ with $Q \ll P$ and $s \le 0$ or $1 \le s$,
`1 ≤ hellingerMGF s P Q`. -/
theorem one_le_hellingerMGF_of_ac {s : ℝ} (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hs : s ≤ 0 ∨ 1 ≤ s) : 1 ≤ hellingerMGF s P Q := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [hellingerMGF_one_of_ac P Q hQP, measure_univ]
  · exact one_le_hellingerMGF P Q (hs.imp_right fun h ↦ lt_of_le_of_ne h hs1.symm)

/-- Skew-symmetry on $(0, 1)$: `hellingerMGF (1 - s) P Q = hellingerMGF s Q P`. -/
theorem hellingerMGF_symm_of_mem_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (P Q : Measure Y)
    [SigmaFinite P] [SigmaFinite Q] : hellingerMGF (1 - s) P Q = hellingerMGF s Q P := by
  rw [hellingerMGF_of_lt_one (sub_ne_zero.2 hs1.ne') (sub_lt_self 1 hs0), sub_sub_cancel,
    hellingerMGF_of_lt_one hs0.ne' hs1, hellingerIntegral_one_sub hs0 hs1]

/-- Global skew-symmetry of `hellingerMGF` under mutual absolute continuity. -/
theorem hellingerMGF_symm (P Q : Measure Y) [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (s : ℝ) : hellingerMGF (1 - s) P Q = hellingerMGF s Q P := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [hellingerMGF_of_one_le (by linarith), hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one)]
  · rw [sub_zero, hellingerMGF_one_of_ac P Q hQP, hellingerMGF_zero]
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · exact hellingerMGF_symm_of_mem_Ioo hs0 hs1 P Q
    · rw [sub_self, hellingerMGF_zero, hellingerMGF_one_of_ac Q P hPQ]
    · have hs' : 1 - s < 1 := by linarith
      rw [hellingerMGF_of_lt_one (sub_ne_zero.2 hs1.ne) hs', sub_sub_cancel,
        hellingerMGF_of_one_le hs1.le]

/-- Multiplicativity of `hellingerMGF` on product probability spaces. -/
theorem hellingerMGF_prod (s : ℝ) (P₁ Q₁ : Measure Y) (P₂ Q₂ : Measure Z)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] :
    hellingerMGF s (P₁.prod P₂) (Q₁.prod Q₂) = hellingerMGF s P₁ Q₁ * hellingerMGF s P₂ Q₂ := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · simp only [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one)]
    exact hellingerIntegral_prod_of_one_lt (by linarith) (NeZero.ne P₁) (NeZero.ne P₂)
  · simp
  · rcases le_or_gt s 1 with hs1 | hs1
    · simp only [hellingerMGF_of_pos hs0]; exact hellingerIntegral_prod_of_le_one hs0.le hs1
    · simp only [hellingerMGF_of_pos hs0]
      exact hellingerIntegral_prod_of_one_lt hs1 (NeZero.ne Q₁) (NeZero.ne Q₂)

/-- Pushforward data processing for `hellingerMGF` outside $[0, 1]$ ($s < 0$ or $1 < s$). -/
theorem hellingerMGF_map_le {s : ℝ} (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hs : s < 0 ∨ 1 < s) {g : Y → Z} (hg : Measurable g) :
    hellingerMGF s (P.map g) (Q.map g) ≤ hellingerMGF s P Q := by
  rcases hs with hs0 | hs1
  · simp only [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one)]
    exact hellingerIntegral_map_le (by linarith) hg
  · simp only [hellingerMGF_of_one_le hs1.le]; exact hellingerIntegral_map_le hs1 hg

/-- Pushforward data processing for `hellingerMGF` on $[0, 1]$ ($0 \le s \le 1$). -/
theorem hellingerMGF_le_map {s : ℝ} (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {g : Y → Z} (hg : Measurable g) :
    hellingerMGF s P Q ≤ hellingerMGF s (P.map g) (Q.map g) := by
  rcases hs0.eq_or_lt with rfl | hs0'
  · simp [Measure.map_apply hg MeasurableSet.univ]
  · simp only [hellingerMGF_of_pos hs0']; exact hellingerIntegral_le_map hs0'.le hs1 hg

/-- Isometric dilation invariance of `hellingerMGF` under a Markov kernel on the left. -/
theorem hellingerMGF_compProd_left (s : ℝ) (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (κ : Kernel Y Z) [IsMarkovKernel κ] :
    hellingerMGF s (P ⊗ₘ κ) (Q ⊗ₘ κ) = hellingerMGF s P Q := by
  have hint_eq : ∀ {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {r : ℝ} (hr : 0 < r), hellingerIntegral r (μ ⊗ₘ κ) (ν ⊗ₘ κ) = hellingerIntegral r μ ν := by
    intro μ ν _ _ r hr
    have hl : ∫⁻ p, (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) p ^ r ∂(ν ⊗ₘ κ) = ∫⁻ y, μ.rnDeriv ν y ^ r ∂ν :=
      (lintegral_congr_ae ((rnDeriv_measure_compProd_left μ ν κ).mono fun p hp ↦ by
        dsimp; rw [hp])).trans ((Measure.lintegral_compProd
          (((Measure.measurable_rnDeriv μ ν).comp measurable_fst).pow_const r)).trans (by simp))
    rcases le_or_gt r 1 with hr1 | hr1
    · simp only [hellingerIntegral_of_pos_of_le_one hr hr1, hl]
    · by_cases hμν : μ ≪ ν
      · rw [hellingerIntegral_of_one_lt_of_ac hr1
          (Measure.absolutelyContinuous_compProd_left_iff.2 hμν),
          hellingerIntegral_of_one_lt_of_ac hr1 hμν, hl]
      · rw [hellingerIntegral_of_one_lt_of_not_ac hr1
          (mt Measure.absolutelyContinuous_compProd_left_iff.1 hμν),
          hellingerIntegral_of_one_lt_of_not_ac hr1 hμν]
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · simp only [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one)]; exact hint_eq (by linarith)
  · simp
  · simp only [hellingerMGF_of_pos hs0]; exact hint_eq hs0

/-- Markov-kernel data processing for `hellingerMGF` outside $[0, 1]$ ($s < 0$ or $1 < s$). -/
theorem hellingerMGF_comp_right_le {s : ℝ} (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hs : s < 0 ∨ 1 < s) (κ : Kernel Y Z) [IsMarkovKernel κ] :
    hellingerMGF s (κ ∘ₘ P) (κ ∘ₘ Q) ≤ hellingerMGF s P Q := by
  rw [← Measure.snd_compProd P κ, ← Measure.snd_compProd Q κ, Measure.snd, Measure.snd]
  exact (hellingerMGF_map_le (P ⊗ₘ κ) (Q ⊗ₘ κ) hs measurable_snd).trans_eq
    (hellingerMGF_compProd_left s P Q κ)

/-- Markov-kernel data processing for `hellingerMGF` on $[0, 1]$ ($0 \le s \le 1$). -/
theorem le_hellingerMGF_comp_right {s : ℝ} (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (κ : Kernel Y Z) [IsMarkovKernel κ] :
    hellingerMGF s P Q ≤ hellingerMGF s (κ ∘ₘ P) (κ ∘ₘ Q) := by
  rw [← Measure.snd_compProd P κ, ← Measure.snd_compProd Q κ, Measure.snd, Measure.snd]
  exact (hellingerMGF_compProd_left s P Q κ).symm.trans_le
    (hellingerMGF_le_map (P ⊗ₘ κ) (Q ⊗ₘ κ) hs0 hs1 measurable_snd)

/-- Finite-alphabet singleton summation formula for `hellingerMGF` when $0 < s < 1$. -/
theorem hellingerMGF_fintype_of_mem_Ioo [Fintype Y] [MeasurableSingletonClass Y]
    (P Q : Measure Y) [IsFiniteMeasure Q] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    hellingerMGF s P Q = ∑ y : Y, P {y} ^ (1 - s) * Q {y} ^ s := by
  classical
  rw [hellingerMGF_of_lt_one hs0.ne' hs1,
    hellingerIntegral_fintype_of_pos_of_le_one P (sub_pos.2 hs1) (sub_le_self 1 hs0.le)]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_).trans
    (Finset.sum_congr rfl fun y _ ↦ by rw [sub_sub_cancel])
  have hQy : Q {y} = 0 := nonpos_iff_eq_zero.1
    (not_lt.1 fun h ↦ hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩))
  simp [hQy, ENNReal.zero_rpow_of_pos hs0]

/-- Finite-alphabet singleton summation formula for `hellingerMGF` under mutual AC. -/
theorem hellingerMGF_fintype [Fintype Y] [MeasurableSingletonClass Y]
    (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (s : ℝ) :
    hellingerMGF s P Q = ∑ y : Y, P {y} ^ (1 - s) * Q {y} ^ s := by
  classical
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one),
      hellingerIntegral_fintype_of_ac (sub_pos.2 (hs0.trans zero_lt_one)) hPQ]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_).trans
      (Finset.sum_congr rfl fun y _ ↦ by rw [sub_sub_cancel])
    have hQy : Q {y} = 0 := nonpos_iff_eq_zero.1
      (not_lt.1 fun h ↦ hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩))
    simp [hPQ hQy, ENNReal.zero_rpow_of_pos (show 0 < 1 - s by linarith)]
  · simp [sum_measure_singleton]
  · rcases lt_or_ge s 1 with hs1 | hs1
    · exact hellingerMGF_fintype_of_mem_Ioo P Q hs0 hs1
    · rw [hellingerMGF_of_one_le hs1, hellingerIntegral_fintype_of_ac hs0 hQP]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_).trans
        (Finset.sum_congr rfl fun y _ ↦ mul_comm _ _)
      have hPy : P {y} = 0 := nonpos_iff_eq_zero.1
        (not_lt.1 fun h ↦ hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩))
      simp [hQP hPy, ENNReal.zero_rpow_of_pos hs0]

end HellingerMGF

/-! ### Log-Hellinger cumulant generating function -/

section LogHellingerCGF

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The **log-Hellinger cumulant generating function**
$\Lambda(s; P \Vert Q) = \log M(s; P \Vert Q)$ for real order $s \in \mathbb{R}$. -/
@[expose]
noncomputable def logHellingerCGF (s : ℝ) (P Q : Measure Y) : ℝ :=
  Real.log (hellingerMGF s P Q).toReal

/-- Definitional unfolding of `logHellingerCGF`. -/
theorem logHellingerCGF_def (s : ℝ) (P Q : Measure Y) :
    logHellingerCGF s P Q = Real.log (hellingerMGF s P Q).toReal := rfl

/-- At $s = 0$, `logHellingerCGF 0 P Q = 0` for any probability measure $P$. -/
@[simp, grind =]
theorem logHellingerCGF_zero (P Q : Measure Y) [IsProbabilityMeasure P] :
    logHellingerCGF 0 P Q = 0 := by simp [logHellingerCGF_def]

/-- At $s = 1$, `logHellingerCGF 1 P Q = 0` when $Q$ is a probability measure with $Q \ll P$. -/
theorem logHellingerCGF_one (P Q : Measure Y) [SigmaFinite P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) : logHellingerCGF 1 P Q = 0 := by
  rw [logHellingerCGF_def, hellingerMGF_one_of_ac P Q hQP, measure_univ, ENNReal.toReal_one,
    Real.log_one]

/-- For any probability measure $P$ and real order $s$, `logHellingerCGF s P P = 0`. -/
@[simp, grind =]
theorem logHellingerCGF_self (s : ℝ) (P : Measure Y) [IsProbabilityMeasure P] :
    logHellingerCGF s P P = 0 := by simp [logHellingerCGF_def]

/-- Exponential reconstruction `Real.exp (logHellingerCGF s P Q) = (hellingerMGF s P Q).toReal`. -/
theorem exp_logHellingerCGF {s : ℝ} {P Q : Measure Y}
    (h0 : hellingerMGF s P Q ≠ 0) (htop : hellingerMGF s P Q ≠ ⊤) :
    Real.exp (logHellingerCGF s P Q) = (hellingerMGF s P Q).toReal :=
  Real.exp_log (ENNReal.toReal_pos h0 htop)

/-- `ENNReal.ofReal` exponential reconstruction for `logHellingerCGF`. -/
theorem ofReal_exp_logHellingerCGF {s : ℝ} {P Q : Measure Y}
    (h0 : hellingerMGF s P Q ≠ 0) (htop : hellingerMGF s P Q ≠ ⊤) :
    ENNReal.ofReal (Real.exp (logHellingerCGF s P Q)) = hellingerMGF s P Q := by
  rw [exp_logHellingerCGF h0 htop, ENNReal.ofReal_toReal htop]

/-- Nonpositivity `logHellingerCGF s P Q ≤ 0` for probability measures and $0 \le s \le 1$. -/
theorem logHellingerCGF_nonpos (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : logHellingerCGF s P Q ≤ 0 := by
  have hle := hellingerMGF_le_one P Q hs0 hs1
  rcases eq_or_ne (hellingerMGF s P Q) 0 with h0 | h0
  · simp [logHellingerCGF_def, h0]
  · exact Real.log_nonpos ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle)

/-- Nonnegativity `0 ≤ logHellingerCGF s P Q` for probability measures when $s \le 0$ or $1 < s$. -/
theorem logHellingerCGF_nonneg (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : ℝ} (hs : s ≤ 0 ∨ 1 < s) : 0 ≤ logHellingerCGF s P Q := by
  have hle := one_le_hellingerMGF P Q hs
  rcases eq_or_ne (hellingerMGF s P Q) ⊤ with htop | htop
  · simp [logHellingerCGF_def, htop]
  · exact Real.log_nonneg (by simpa using ENNReal.toReal_mono htop hle)

/-- Nonnegativity `0 ≤ logHellingerCGF s P Q` for probability measures with $Q \ll P$ when
$s \le 0$ or $1 \le s$. -/
theorem logHellingerCGF_nonneg_of_ac (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    0 ≤ logHellingerCGF s P Q := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [logHellingerCGF_one P Q hQP]
  · exact logHellingerCGF_nonneg P Q (hs.imp_right fun h ↦ lt_of_le_of_ne h hs1.symm)

/-- Skew-symmetry `logHellingerCGF (1 - s) P Q = logHellingerCGF s Q P` under mutual AC. -/
theorem logHellingerCGF_symm (P Q : Measure Y) [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (s : ℝ) : logHellingerCGF (1 - s) P Q = logHellingerCGF s Q P := by
  rw [logHellingerCGF_def, hellingerMGF_symm P Q hPQ hQP s, logHellingerCGF_def]

/-- Product additivity of `logHellingerCGF` when both factor MGFs are nonzero and finite. -/
theorem logHellingerCGF_prod (s : ℝ) (P₁ Q₁ : Measure Y) (P₂ Q₂ : Measure Z)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] (h₁₀ : hellingerMGF s P₁ Q₁ ≠ 0) (h₁top : hellingerMGF s P₁ Q₁ ≠ ⊤)
    (h₂₀ : hellingerMGF s P₂ Q₂ ≠ 0) (h₂top : hellingerMGF s P₂ Q₂ ≠ ⊤) :
    logHellingerCGF s (P₁.prod P₂) (Q₁.prod Q₂) =
      logHellingerCGF s P₁ Q₁ + logHellingerCGF s P₂ Q₂ := by
  rw [logHellingerCGF_def, hellingerMGF_prod, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos h₁₀ h₁top).ne' (ENNReal.toReal_pos h₂₀ h₂top).ne',
    logHellingerCGF_def, logHellingerCGF_def]

private lemma hellingerMGF_ne_top_of_mem_Icc {s : ℝ} (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hellingerMGF s P Q ≠ ⊤ := by
  rcases hs0.eq_or_lt with rfl | hs0'
  · simp [measure_ne_top]
  · rcases hs1.eq_or_lt with rfl | hs1'
    · rw [hellingerMGF_one, hellingerIntegral_one]
      exact (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top Q Set.univ)).ne
    · rw [hellingerMGF_of_lt_one hs0'.ne' hs1']
      exact ((hellingerIntegral_le_rpow_mul_rpow (sub_pos.2 hs1') (by linarith)).trans_lt
        (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1').le (measure_ne_top P _))
          (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 (sub_le_self 1 hs0'.le))
            (measure_ne_top Q _)))).ne

private lemma eq_zero_of_hellingerIntegral_of_one_lt_eq_zero {μ ν : Measure Z}
    [SigmaFinite μ] [SigmaFinite ν] {r : ℝ} (hr : 1 < r) (h0 : hellingerIntegral r μ ν = 0) :
    μ = 0 := by
  by_cases hac : μ ≪ ν
  · rw [hellingerIntegral_of_one_lt_of_ac hr hac,
      lintegral_eq_zero_iff ((Measure.measurable_rnDeriv _ _).pow_const _)] at h0
    rw [← Measure.measure_univ_eq_zero, ← Measure.lintegral_rnDeriv hac]
    refine (lintegral_congr_ae (h0.mono fun x hx ↦ ?_)).trans lintegral_zero
    simpa [ENNReal.rpow_eq_zero_iff, zero_lt_one.trans hr,
      not_lt.2 (zero_lt_one.trans hr).le] using hx
  · rw [hellingerIntegral_of_one_lt_of_not_ac hr hac] at h0; exact absurd h0 ENNReal.top_ne_zero

/-- Pushforward data processing for `logHellingerCGF` outside $[0, 1]$ ($s < 0$ or $1 < s$)
when `hellingerMGF s P Q ≠ ⊤`. -/
theorem logHellingerCGF_map_le {s : ℝ} (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hs : s < 0 ∨ 1 < s) (htop : hellingerMGF s P Q ≠ ⊤) {g : Y → Z} (hg : Measurable g) :
    logHellingerCGF s (P.map g) (Q.map g) ≤ logHellingerCGF s P Q := by
  have hle := hellingerMGF_map_le P Q hs hg
  have hmap_top : hellingerMGF s (P.map g) (Q.map g) ≠ ⊤ :=
    (hle.trans_lt (lt_top_iff_ne_top.2 htop)).ne
  rcases eq_or_ne (hellingerMGF s (P.map g) (Q.map g)) 0 with hmap0 | hmap0
  · rcases hs with hs0 | hs1
    · rw [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one)] at hmap0
      have hμ0 := eq_zero_of_hellingerIntegral_of_one_lt_eq_zero (by linarith) hmap0
      have hP0 : P = 0 := Measure.measure_univ_eq_zero.1 <| by
        simpa [Measure.map_apply hg MeasurableSet.univ] using congrArg (· Set.univ) hμ0
      simp [logHellingerCGF_def, hP0, hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one)]
    · rw [hellingerMGF_of_one_le hs1.le] at hmap0
      have hν0 := eq_zero_of_hellingerIntegral_of_one_lt_eq_zero hs1 hmap0
      have hQ0 : Q = 0 := Measure.measure_univ_eq_zero.1 <| by
        simpa [Measure.map_apply hg MeasurableSet.univ] using congrArg (· Set.univ) hν0
      simp [logHellingerCGF_def, hQ0, hellingerMGF_of_one_le hs1.le]
  · exact Real.log_le_log (ENNReal.toReal_pos hmap0 hmap_top) (ENNReal.toReal_mono htop hle)

/-- Pushforward data processing for `logHellingerCGF` on $[0, 1]$ ($0 \le s \le 1$) when
`hellingerMGF s P Q ≠ 0`. -/
theorem logHellingerCGF_le_map {s : ℝ} (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : hellingerMGF s P Q ≠ 0) {g : Y → Z} (hg : Measurable g) :
    logHellingerCGF s P Q ≤ logHellingerCGF s (P.map g) (Q.map g) :=
  Real.log_le_log (ENNReal.toReal_pos h0 (hellingerMGF_ne_top_of_mem_Icc P Q hs0 hs1))
    (ENNReal.toReal_mono (hellingerMGF_ne_top_of_mem_Icc (P.map g) (Q.map g) hs0 hs1)
      (hellingerMGF_le_map P Q hs0 hs1 hg))

/-- Markov-kernel data processing for `logHellingerCGF` outside $[0, 1]$ ($s < 0$ or $1 < s$)
when `hellingerMGF s P Q ≠ ⊤`. -/
theorem logHellingerCGF_comp_right_le {s : ℝ} (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hs : s < 0 ∨ 1 < s) (htop : hellingerMGF s P Q ≠ ⊤)
    (κ : Kernel Y Z) [IsMarkovKernel κ] :
    logHellingerCGF s (κ ∘ₘ P) (κ ∘ₘ Q) ≤ logHellingerCGF s P Q := by
  have hle := hellingerMGF_comp_right_le P Q hs κ
  have hmap_top : hellingerMGF s (κ ∘ₘ P) (κ ∘ₘ Q) ≠ ⊤ :=
    (hle.trans_lt (lt_top_iff_ne_top.2 htop)).ne
  exact Real.log_le_log (ENNReal.toReal_pos (zero_lt_one.trans_le
    (one_le_hellingerMGF (κ ∘ₘ P) (κ ∘ₘ Q) (hs.imp_left le_of_lt))).ne' hmap_top)
    (ENNReal.toReal_mono htop hle)

/-- Markov-kernel data processing for `logHellingerCGF` on $[0, 1]$ ($0 \le s \le 1$) when
`hellingerMGF s P Q ≠ 0`. -/
theorem le_logHellingerCGF_comp_right {s : ℝ} (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : hellingerMGF s P Q ≠ 0)
    (κ : Kernel Y Z) [IsMarkovKernel κ] :
    logHellingerCGF s P Q ≤ logHellingerCGF s (κ ∘ₘ P) (κ ∘ₘ Q) :=
  Real.log_le_log (ENNReal.toReal_pos h0 (hellingerMGF_ne_top_of_mem_Icc P Q hs0 hs1))
    (ENNReal.toReal_mono (hellingerMGF_ne_top_of_mem_Icc (κ ∘ₘ P) (κ ∘ₘ Q) hs0 hs1)
      (le_hellingerMGF_comp_right P Q hs0 hs1 κ))

end LogHellingerCGF

/-! ### Randomized-test Hellinger data processing -/

section RandomizedTestDataProcessing

variable {Y : Type*} [MeasurableSpace Y]

/-- The randomized binary test Markov kernel `bernoulliTestKernel f hf : Kernel Y Bool` mapping
$y \in Y$ to $\mathrm{Ber}(\mathrm{true}, \mathrm{false}, \max(0, \min(1, f(y))))$. -/
@[expose]
noncomputable def bernoulliTestKernel (f : Y → ℝ) (hf : Measurable f) : Kernel Y Bool where
  toFun y := bernoulliMeasure true false
    ⟨max 0 (min 1 (f y)), le_max_left 0 _, max_le zero_le_one (min_le_left 1 (f y))⟩
  measurable' := by
    rw [Measure.measurable_measure]; intro S hS; classical
    simp only [bernoulliMeasure_apply _ hS, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    split_ifs <;> fun_prop

/-- Definitional evaluation of `bernoulliTestKernel f hf` at $y \in Y$. -/
theorem bernoulliTestKernel_apply (f : Y → ℝ) (hf : Measurable f) (y : Y) :
    bernoulliTestKernel f hf y = bernoulliMeasure true false
      ⟨max 0 (min 1 (f y)), le_max_left 0 _, max_le zero_le_one (min_le_left 1 (f y))⟩ := rfl

/-- When $f(y) \in [0, 1]$, `bernoulliTestKernel f hf y = bernoulliMeasure true false ⟨f y, hy⟩`. -/
theorem bernoulliTestKernel_apply_of_mem_Icc {f : Y → ℝ} (hf : Measurable f) {y : Y}
    (hy : f y ∈ Icc 0 1) : bernoulliTestKernel f hf y = bernoulliMeasure true false ⟨f y, hy⟩ := by
  rw [bernoulliTestKernel_apply]; congr 1; ext; simp [min_eq_right hy.2, max_eq_right hy.1]

/-- `bernoulliTestKernel f hf` is a Markov kernel. -/
instance instIsMarkovKernelBernoulliTestKernel (f : Y → ℝ) (hf : Measurable f) :
    IsMarkovKernel (bernoulliTestKernel f hf) :=
  ⟨fun y ↦ by dsimp [bernoulliTestKernel]; infer_instance⟩

/-- Pushforward mass on `{true}` under `bernoulliTestKernel f hf` for $f : Y \to [0, 1]$. -/
theorem comp_bernoulliTestKernel_singleton_true (P : Measure Y) [IsProbabilityMeasure P]
    {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1) :
    (bernoulliTestKernel f hf ∘ₘ P) {true} = ENNReal.ofReal (∫ y, f y ∂P) := by
  have hint : Integrable f P := Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hf_mem)
  rw [Measure.bind_apply (MeasurableSet.singleton true) (Kernel.aemeasurable _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ (hf_mem y).1)]
  refine lintegral_congr fun y ↦ ?_
  rw [bernoulliTestKernel_apply_of_mem_Icc hf (hf_mem y),
    bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) (by simp) (by simp),
    ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]

/-- Pushforward mass on `{false}` under `bernoulliTestKernel f hf` for $f : Y \to [0, 1]$. -/
theorem comp_bernoulliTestKernel_singleton_false (P : Measure Y) [IsProbabilityMeasure P]
    {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1) :
    (bernoulliTestKernel f hf ∘ₘ P) {false} = ENNReal.ofReal (∫ y, 1 - f y ∂P) := by
  have hint : Integrable (fun y ↦ 1 - f y) P :=
    (integrable_const 1).sub (Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hf_mem))
  rw [Measure.bind_apply (MeasurableSet.singleton false) (Kernel.aemeasurable _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ sub_nonneg.2 (hf_mem y).2)]
  refine lintegral_congr fun y ↦ ?_
  rw [bernoulliTestKernel_apply_of_mem_Icc hf (hf_mem y),
    bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by simp) (by simp),
    ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private lemma bernoulliTestKernel_sum_zero (P Q : Measure Y) [IsProbabilityMeasure P]
    {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1) :
    ENNReal.ofReal (∫ y, 1 - f y ∂P) ^ (1 - (0 : ℝ)) * ENNReal.ofReal (∫ y, 1 - f y ∂Q) ^ (0 : ℝ) +
      ENNReal.ofReal (∫ y, f y ∂P) ^ (1 - (0 : ℝ)) * ENNReal.ofReal (∫ y, f y ∂Q) ^ (0 : ℝ) =
      hellingerMGF 0 P Q := by
  have hint : Integrable f P := Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hf_mem)
  have hnn₁ : 0 ≤ ∫ y, 1 - f y ∂P := integral_nonneg fun y ↦ sub_nonneg.2 (hf_mem y).2
  have hnn₂ : 0 ≤ ∫ y, f y ∂P := integral_nonneg fun y ↦ (hf_mem y).1
  simp only [sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one, ← ENNReal.ofReal_add hnn₁ hnn₂]
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
    one_mul, sub_add_cancel, ENNReal.ofReal_one, hellingerMGF_zero, measure_univ]

/-- **Supercritical randomized-test data processing ($s \le 0$)**:
$\left(\int (1 - f)\, dP\right)^{1-s}\left(\int (1 - f)\, dQ\right)^s +
\left(\int f\, dP\right)^{1-s}\left(\int f\, dQ\right)^s \le M(s; P \Vert Q)$. -/
theorem bernoulliTestKernel_le_hellingerMGF (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1)
    {s : ℝ} (hs : s ≤ 0) :
    ENNReal.ofReal (∫ y, 1 - f y ∂P) ^ (1 - s) * ENNReal.ofReal (∫ y, 1 - f y ∂Q) ^ s +
        ENNReal.ofReal (∫ y, f y ∂P) ^ (1 - s) * ENNReal.ofReal (∫ y, f y ∂Q) ^ s ≤
      hellingerMGF s P Q := by
  rcases hs.eq_or_lt with rfl | hs0
  · exact (bernoulliTestKernel_sum_zero P Q hf hf_mem).le
  · let P' := bernoulliTestKernel f hf ∘ₘ P; let Q' := bernoulliTestKernel f hf ∘ₘ Q
    have h1s : 1 < 1 - s := by linarith
    refine le_trans ?_ (hellingerMGF_comp_right_le P Q (Or.inl hs0) (bernoulliTestKernel f hf))
    rw [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one),
      hellingerIntegral_fintype_of_one_lt P' h1s]
    split_ifs with hac
    · have hsum : ∑ b : Bool, P' {b} ^ (1 - s) * Q' {b} ^ s =
          ∑ b ∈ Finset.univ.filter (fun b : Bool ↦ 0 < Q' {b}),
            P' {b} ^ (1 - s) * Q' {b} ^ s := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_).symm
        have hQb : Q' {b} = 0 := nonpos_iff_eq_zero.1
          (not_lt.1 fun h ↦ hb (Finset.mem_filter.2 ⟨Finset.mem_univ b, h⟩))
        simp [hac b hQb, ENNReal.zero_rpow_of_pos (zero_lt_one.trans h1s)]
      simp_rw [sub_sub_cancel]; rw [← hsum, Fintype.sum_bool, add_comm]
      simp only [P', Q', comp_bernoulliTestKernel_singleton_false _ hf hf_mem,
        comp_bernoulliTestKernel_singleton_true _ hf hf_mem, le_refl]
    · exact le_top

/-- **Logarithmic randomized-test error bound ($s \le 0$)**:
$(1 - s) \log \int (1 - f)\, dP \le -s \log \int (1 - f)\, dQ + \Lambda(s; P \Vert Q)$. -/
theorem mul_log_integral_sub_le_logHellingerCGF (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1)
    {s : ℝ} (hs : s ≤ 0) (hP_pos : 0 < ∫ y, 1 - f y ∂P) (hQ_pos : 0 < ∫ y, 1 - f y ∂Q)
    (htop : hellingerMGF s P Q ≠ ⊤) :
    (1 - s) * Real.log (∫ y, 1 - f y ∂P) ≤
      -s * Real.log (∫ y, 1 - f y ∂Q) + logHellingerCGF s P Q := by
  have hle : ENNReal.ofReal ((∫ y, 1 - f y ∂P) ^ (1 - s) * (∫ y, 1 - f y ∂Q) ^ s) ≤
      hellingerMGF s P Q := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hP_pos.le _),
      ← ENNReal.ofReal_rpow_of_pos hP_pos, ← ENNReal.ofReal_rpow_of_pos hQ_pos]
    exact le_self_add.trans (bernoulliTestKernel_le_hellingerMGF P Q hf hf_mem hs)
  have hprod_pos : 0 < (∫ y, 1 - f y ∂P) ^ (1 - s) * (∫ y, 1 - f y ∂Q) ^ s :=
    mul_pos (Real.rpow_pos_of_pos hP_pos _) (Real.rpow_pos_of_pos hQ_pos _)
  have htr := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_ofReal hprod_pos.le] at htr
  have hlog := Real.log_le_log hprod_pos htr
  rw [Real.log_mul (Real.rpow_pos_of_pos hP_pos _).ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
    Real.log_rpow hP_pos, Real.log_rpow hQ_pos, ← logHellingerCGF_def] at hlog
  linarith

/-- **Subcritical randomized-test data processing ($0 \le s \le 1$)**:
$M(s; P \Vert Q) \le \left(\int (1 - f)\, dP\right)^{1-s}\left(\int (1 - f)\, dQ\right)^s +
\left(\int f\, dP\right)^{1-s}\left(\int f\, dQ\right)^s$. -/
theorem hellingerMGF_le_bernoulliTestKernel (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hellingerMGF s P Q ≤
      ENNReal.ofReal (∫ y, 1 - f y ∂P) ^ (1 - s) * ENNReal.ofReal (∫ y, 1 - f y ∂Q) ^ s +
        ENNReal.ofReal (∫ y, f y ∂P) ^ (1 - s) * ENNReal.ofReal (∫ y, f y ∂Q) ^ s := by
  rcases hs0.eq_or_lt with rfl | hs0'
  · exact (bernoulliTestKernel_sum_zero P Q hf hf_mem).ge
  · let P' := bernoulliTestKernel f hf ∘ₘ P; let Q' := bernoulliTestKernel f hf ∘ₘ Q
    refine (le_hellingerMGF_comp_right P Q hs0'.le hs1 (bernoulliTestKernel f hf)).trans ?_
    rcases hs1.eq_or_lt with rfl | hs1'
    · rw [hellingerMGF_one, hellingerIntegral_fintype_of_pos_of_le_one Q' zero_lt_one le_rfl]
      simp_rw [sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one]
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le).trans_eq ?_
      rw [Fintype.sum_bool, add_comm, comp_bernoulliTestKernel_singleton_false Q hf hf_mem,
        comp_bernoulliTestKernel_singleton_true Q hf hf_mem, one_mul, one_mul]
    · rw [hellingerMGF_fintype_of_mem_Ioo P' Q' hs0' hs1', Fintype.sum_bool, add_comm]
      simp only [P', Q', comp_bernoulliTestKernel_singleton_false _ hf hf_mem,
        comp_bernoulliTestKernel_singleton_true _ hf hf_mem, le_refl]

/-- **Single-step Chernoff error bound ($0 \le s \le 1$)**:
$M(s; P \Vert Q) \le \left(\int f\, dP\right)^{1-s} + \left(\int (1 - f)\, dQ\right)^s$. -/
theorem hellingerMGF_le_rpow_add_rpow (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hellingerMGF s P Q ≤
      ENNReal.ofReal (∫ y, f y ∂P) ^ (1 - s) + ENNReal.ofReal (∫ y, 1 - f y ∂Q) ^ s := by
  have h1 : ENNReal.ofReal (∫ y, 1 - f y ∂P) ≤ 1 := by
    rw [← comp_bernoulliTestKernel_singleton_false P hf hf_mem]; exact prob_le_one
  have h2 : ENNReal.ofReal (∫ y, f y ∂Q) ≤ 1 := by
    rw [← comp_bernoulliTestKernel_singleton_true Q hf hf_mem]; exact prob_le_one
  have hterm₁ : ENNReal.ofReal (∫ y, 1 - f y ∂P) ^ (1 - s) *
      ENNReal.ofReal (∫ y, 1 - f y ∂Q) ^ s ≤ ENNReal.ofReal (∫ y, 1 - f y ∂Q) ^ s := by
    simpa using mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow h1 (sub_nonneg.2 hs1)) zero_le
  have hterm₂ : ENNReal.ofReal (∫ y, f y ∂P) ^ (1 - s) *
      ENNReal.ofReal (∫ y, f y ∂Q) ^ s ≤ ENNReal.ofReal (∫ y, f y ∂P) ^ (1 - s) := by
    simpa using mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow h2 hs0) zero_le
  exact (hellingerMGF_le_bernoulliTestKernel P Q hf hf_mem hs0 hs1).trans
    ((add_le_add hterm₁ hterm₂).trans_eq (add_comm _ _))

/-- **Quadratic Hellinger lower bound on total randomized-test error**:
$\frac{1}{2} M(1/2; P \Vert Q)^2 \le \int f\, dP + \int (1 - f)\, dQ$. -/
theorem half_hellingerMGF_half_sq_le_add_error (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : Y → ℝ} (hf : Measurable f) (hf_mem : ∀ y, f y ∈ Icc 0 1) :
    (hellingerMGF (1 / 2) P Q).toReal ^ 2 / 2 ≤ (∫ y, f y ∂P) + (∫ y, 1 - f y ∂Q) := by
  set α : ℝ := ∫ y, f y ∂P; set β : ℝ := ∫ y, 1 - f y ∂Q
  have hα₀ : 0 ≤ α := integral_nonneg fun y ↦ (hf_mem y).1
  have hβ₀ : 0 ≤ β := integral_nonneg fun y ↦ sub_nonneg.2 (hf_mem y).2
  have hle := hellingerMGF_le_rpow_add_rpow P Q hf hf_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_rpow_of_nonneg hα₀ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hβ₀ (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
  have hreal : (hellingerMGF (1 / 2) P Q).toReal ≤ Real.sqrt α + Real.sqrt β := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at htr
  have hsq : (hellingerMGF (1 / 2) P Q).toReal ^ 2 ≤ (Real.sqrt α + Real.sqrt β) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  have hcs : (Real.sqrt α + Real.sqrt β) ^ 2 ≤ 2 * (α + β) := by
    nlinarith [sq_nonneg (Real.sqrt α - Real.sqrt β), Real.mul_self_sqrt hα₀,
      Real.mul_self_sqrt hβ₀]
  linarith

/-- **Chernoff single-step achievability bound**: for $0 \le s \le 1$, there exists a measurable
event $E \subseteq Y$ such that $P(E) + Q(E^c) \le M(s; P \Vert Q)$. -/
theorem exists_measurableSet_add_error_le_hellingerMGF (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ E : Set Y, MeasurableSet E ∧ P E + Q Eᶜ ≤ hellingerMGF s P Q := by
  let ρ := P + Q; let p := P.rnDeriv ρ; let q := Q.rnDeriv ρ; let E : Set Y := {y | p y ≤ q y}
  have hmp : Measurable p := Measure.measurable_rnDeriv P ρ
  have hE : MeasurableSet E := measurableSet_le hmp (Measure.measurable_rnDeriv Q ρ)
  have hP_ac : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_ac : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  refine ⟨E, hE, ?_⟩
  rw [← Measure.setLIntegral_rnDeriv' hP_ac hE, ← Measure.setLIntegral_rnDeriv' hQ_ac hE.compl,
    ← lintegral_indicator hE, ← lintegral_indicator hE.compl,
    ← lintegral_add_left (hmp.indicator hE)]
  rcases eq_or_ne s 1 with rfl | hs_one
  · have hdiv_ae : ∀ᵐ y ∂ρ, p y ≠ 0 → Q.rnDeriv P y = q y / p y := by
      have h := @Measure.rnDeriv_eq_div Y _ Q P ρ _ _ _ hQ_ac hP_ac
      nth_rw 1 [← Measure.withDensity_rnDeriv_eq P ρ hP_ac] at h
      exact (ae_withDensity_iff hmp).1 h
    have hae : ∀ᵐ y ∂ρ, E.indicator p y + Eᶜ.indicator q y ≤ p y * Q.rnDeriv P y := by
      filter_upwards [Measure.rnDeriv_ne_top P ρ, hdiv_ae] with y hp_top hdiv
      rcases eq_or_ne (p y) 0 with hp0 | hp0
      · have hy : y ∈ E := show p y ≤ q y by simp [hp0]
        simp [hy, hp0]
      · rw [hdiv hp0]
        by_cases hy : y ∈ E
        · have hle : p y ≤ q y := hy
          rwa [indicator_of_mem hy, indicator_of_notMem (notMem_compl_iff.2 hy), add_zero,
            ENNReal.mul_div_cancel hp0 hp_top]
        · rw [indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add,
            ENNReal.mul_div_cancel hp0 hp_top]
    refine (lintegral_mono_ae hae).trans_eq ?_
    rw [hellingerMGF_one, hellingerIntegral_one,
      lintegral_rnDeriv_mul hP_ac (Measure.measurable_rnDeriv Q P).aemeasurable]
  · have hs1' : s < 1 := lt_of_le_of_ne hs1 hs_one
    rcases hs0.eq_or_lt with rfl | hs0'
    · have hpt : ∀ y : Y, E.indicator p y + Eᶜ.indicator q y ≤ p y := fun y ↦ by
        by_cases hy : y ∈ E
        · rw [indicator_of_mem hy, indicator_of_notMem (notMem_compl_iff.2 hy), add_zero]
        · rw [indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add]
          exact (not_le.1 hy).le
      exact (lintegral_mono hpt).trans_eq
        (by rw [Measure.lintegral_rnDeriv hP_ac, hellingerMGF_zero])
    · have hae : ∀ᵐ y ∂ρ, E.indicator p y + Eᶜ.indicator q y ≤ p y ^ (1 - s) * q y ^ s := by
        filter_upwards [Measure.rnDeriv_ne_top P ρ, Measure.rnDeriv_ne_top Q ρ]
          with y hp_top hq_top
        have hrpow : ∀ x : ℝ≥0∞, x ≠ ∞ → x = x ^ (1 - s) * x ^ s := fun x hx ↦ by
          rcases eq_or_ne x 0 with rfl | hx0
          · simp [ENNReal.zero_rpow_of_pos (sub_pos.2 hs1')]
          · rw [← ENNReal.rpow_add _ _ hx0 hx, sub_add_cancel, ENNReal.rpow_one]
        by_cases hy : y ∈ E
        · have hle : p y ≤ q y := hy
          rw [indicator_of_mem hy, indicator_of_notMem (notMem_compl_iff.2 hy), add_zero]
          exact (hrpow (p y) hp_top).trans_le
            (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hle hs0'.le) zero_le)
        · have hlt : q y < p y := not_le.1 hy
          rw [indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add]
          exact (hrpow (q y) hq_top).trans_le
            (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hlt.le (sub_nonneg.2 hs1'.le))
              zero_le)
      refine (lintegral_mono_ae hae).trans_eq ?_
      rw [hellingerMGF_of_lt_one hs0'.ne' hs1',
        hellingerIntegral_eq_lintegral_rnDeriv_mul hQ_ac (sub_pos.2 hs1') (by linarith)]
      congr 1; ext y; rw [sub_sub_cancel]

end RandomizedTestDataProcessing

/-! ### Exponentially tilted probability family and relative-entropy identities -/

section TiltedMeasure

variable {Y : Type*} [MeasurableSpace Y]

/-- The **exponentially tilted measure** $P_s$ of order $s \in \mathbb{R}$ between measures $P$
and $Q$, proportional to $P$ at $s = 0$, $(dP/dQ)^{1-s} dQ$ for $s < 0$, and $(dQ/dP)^s dP$ for
$s > 0$. -/
@[expose]
noncomputable def tiltedMeasure (s : ℝ) (P Q : Measure Y) : Measure Y :=
  if s = 0 then (P Set.univ)⁻¹ • P
  else if s < 0 then (hellingerMGF s P Q)⁻¹ • Q.withDensity (fun y ↦ P.rnDeriv Q y ^ (1 - s))
  else (hellingerMGF s P Q)⁻¹ • P.withDensity (fun y ↦ Q.rnDeriv P y ^ s)

/-- Definitional unfolding of `tiltedMeasure`. -/
theorem tiltedMeasure_def (s : ℝ) (P Q : Measure Y) : tiltedMeasure s P Q =
    if s = 0 then (P Set.univ)⁻¹ • P
    else if s < 0 then (hellingerMGF s P Q)⁻¹ • Q.withDensity (fun y ↦ P.rnDeriv Q y ^ (1 - s))
    else (hellingerMGF s P Q)⁻¹ • P.withDensity (fun y ↦ Q.rnDeriv P y ^ s) := rfl

/-- At $s = 0$, `tiltedMeasure 0 P Q = (P Set.univ)⁻¹ • P`. -/
@[simp, grind =]
theorem tiltedMeasure_zero (P Q : Measure Y) :
    tiltedMeasure 0 P Q = (P Set.univ)⁻¹ • P := by simp [tiltedMeasure_def]

/-- For a probability measure $P$, `tiltedMeasure 0 P Q = P`. -/
theorem tiltedMeasure_zero_of_isProbabilityMeasure (P Q : Measure Y) [IsProbabilityMeasure P] :
    tiltedMeasure 0 P Q = P := by simp

/-- For $s < 0$, `tiltedMeasure s P Q` has density proportional to $(dP/dQ)^{1-s}$ wrt $Q$. -/
theorem tiltedMeasure_of_neg {s : ℝ} (hs : s < 0) (P Q : Measure Y) :
    tiltedMeasure s P Q =
      (hellingerMGF s P Q)⁻¹ • Q.withDensity (fun y ↦ P.rnDeriv Q y ^ (1 - s)) := by
  rw [tiltedMeasure_def, ite_eq_right hs.ne, ite_eq_left hs]

/-- For $s > 0$, `tiltedMeasure s P Q` has density proportional to $(dQ/dP)^s$ wrt $P$. -/
theorem tiltedMeasure_of_pos {s : ℝ} (hs : 0 < s) (P Q : Measure Y) :
    tiltedMeasure s P Q =
      (hellingerMGF s P Q)⁻¹ • P.withDensity (fun y ↦ Q.rnDeriv P y ^ s) := by
  rw [tiltedMeasure_def, ite_eq_right hs.ne', ite_eq_right (not_lt.2 hs.le)]

/-- At $s = 1$, if $Q \ll P$, then `tiltedMeasure 1 P Q = (Q Set.univ)⁻¹ • Q`. -/
theorem tiltedMeasure_one' (P Q : Measure Y) [Q.HaveLebesgueDecomposition P] (hQP : Q ≪ P) :
    tiltedMeasure 1 P Q = (Q Set.univ)⁻¹ • Q := by
  rw [tiltedMeasure_of_pos zero_lt_one, hellingerMGF_one_of_ac P Q hQP]
  simp [Measure.withDensity_rnDeriv_eq Q P hQP]

/-- At $s = 1$, if $Q$ is a probability measure with $Q \ll P$, then `tiltedMeasure 1 P Q = Q`. -/
theorem tiltedMeasure_one (P Q : Measure Y) [SigmaFinite P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) : tiltedMeasure 1 P Q = Q := by
  rw [tiltedMeasure_one' P Q hQP, measure_univ, inv_one, one_smul]

/-- Whenever `hellingerMGF s P Q` is nonzero and finite, `tiltedMeasure s P Q` is a probability
measure. -/
theorem isProbabilityMeasure_tiltedMeasure (P Q : Measure Y) [SigmaFinite P] [SigmaFinite Q]
    {s : ℝ} (h0 : hellingerMGF s P Q ≠ 0) (htop : hellingerMGF s P Q ≠ ⊤) :
    IsProbabilityMeasure (tiltedMeasure s P Q) := by
  refine ⟨?_⟩
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have h1s : 1 < 1 - s := by linarith
    have hPQ : P ≪ Q := by
      by_contra hnot
      rw [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one),
        hellingerIntegral_of_one_lt_of_not_ac h1s hnot] at htop
      exact htop rfl
    rw [tiltedMeasure_of_neg hs0, _root_.smul_apply, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← hellingerIntegral_of_one_lt_of_ac h1s hPQ,
      ← hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one), ENNReal.inv_mul_cancel h0 htop]
  · simp only [hellingerMGF_zero] at h0 htop
    rw [tiltedMeasure_zero, _root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]
  · rw [tiltedMeasure_of_pos hs0, _root_.smul_apply, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : ∫⁻ y, Q.rnDeriv P y ^ s ∂P = hellingerMGF s P Q := by
      rcases le_or_gt s 1 with hs1 | hs1
      · rw [hellingerMGF_of_pos hs0, hellingerIntegral_of_pos_of_le_one hs0 hs1]
      · have hQP : Q ≪ P := by
          by_contra hnot
          rw [hellingerMGF_of_one_le hs1.le, hellingerIntegral_of_one_lt_of_not_ac hs1 hnot] at htop
          exact htop rfl
        rw [hellingerMGF_of_one_le hs1.le, hellingerIntegral_of_one_lt_of_ac hs1 hQP]
    rw [hint, ENNReal.inv_mul_cancel h0 htop]

private lemma ae_ofReal_exp_mul_llr_eq_rnDeriv_rpow {P Q : Measure Y} [SigmaFinite P]
    [SigmaFinite Q] (hPQ : P ≪ Q) (t : ℝ) :
    (fun y ↦ ENNReal.ofReal (Real.exp (t * llr Q P y))) =ᵐ[P] fun y ↦ Q.rnDeriv P y ^ t := by
  filter_upwards [exp_llr_of_ac' Q P hPQ, Measure.rnDeriv_pos' hPQ, Measure.rnDeriv_lt_top Q P]
    with y hexp hpos htop
  have hr : 0 < (Q.rnDeriv P y).toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  rw [← ENNReal.ofReal_toReal htop.ne, ENNReal.ofReal_rpow_of_pos hr,
    Real.rpow_def_of_pos hr t, ← hexp, Real.log_exp, mul_comm]

private lemma ae_rnDeriv_mul_inv_rpow {P Q : Measure Y} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (s : ℝ) :
    (fun y ↦ Q.rnDeriv P y * P.rnDeriv Q y ^ (1 - s)) =ᵐ[P]
      fun y ↦ ENNReal.ofReal (Real.exp (s * llr Q P y)) := by
  filter_upwards [exp_llr_of_ac' Q P hPQ, Measure.rnDeriv_pos' hPQ, Measure.rnDeriv_lt_top Q P,
    Measure.inv_rnDeriv' hPQ] with y hexp hpos htop hinv
  change (Q.rnDeriv P y)⁻¹ = P.rnDeriv Q y at hinv
  set r : ℝ := (Q.rnDeriv P y).toReal
  have hr : 0 < r := ENNReal.toReal_pos hpos.ne' htop.ne
  have hQ : Q.rnDeriv P y = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop.ne).symm
  have hP : P.rnDeriv Q y = ENNReal.ofReal r⁻¹ := by
    rw [← hinv, hQ, ENNReal.ofReal_inv_of_pos hr]
  rw [hQ, hP, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hr), ← ENNReal.ofReal_mul hr.le,
    Real.inv_rpow hr.le, Real.rpow_sub hr, Real.rpow_one, inv_div, mul_div_cancel₀ _ hr.ne',
    Real.rpow_def_of_pos hr s, ← hexp, Real.log_exp, mul_comm]

/-- Under mutual absolute continuity $P \ll Q$ and $Q \ll P$, `hellingerMGF s P Q` equals
$\int \exp(s \log(dQ/dP))\, dP$ for every $s \in \mathbb{R}$. -/
theorem hellingerMGF_eq_lintegral_exp_llr (P Q : Measure Y) [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (s : ℝ) :
    hellingerMGF s P Q = ∫⁻ y, ENNReal.ofReal (Real.exp (s * llr Q P y)) ∂P := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [hellingerMGF_of_lt_one hs0.ne (hs0.trans zero_lt_one),
      hellingerIntegral_of_one_lt_of_ac (by linarith) hPQ,
      ← lintegral_rnDeriv_mul hQP ((Measure.measurable_rnDeriv P Q).pow_const (1 - s)).aemeasurable]
    exact lintegral_congr_ae (ae_rnDeriv_mul_inv_rpow hPQ s)
  · simp
  · rw [hellingerMGF_of_pos hs0, hellingerIntegral_of_pos_of_ac hs0 hQP]
    exact lintegral_congr_ae (ae_ofReal_exp_mul_llr_eq_rnDeriv_rpow hPQ s).symm

/-- For mutually absolutely continuous probability measures $P, Q$, `hellingerMGF s P Q ≠ 0`. -/
theorem hellingerMGF_ne_zero_of_ac (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (s : ℝ) : hellingerMGF s P Q ≠ 0 := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (s * llr Q P y))) :=
    (measurable_exp.comp ((measurable_llr Q P).const_mul s)).ennreal_ofReal
  rw [hellingerMGF_eq_lintegral_exp_llr P Q hPQ hQP s, ne_eq, lintegral_eq_zero_iff hm]
  intro hae
  have h1 : (1 : ℝ≥0∞) = 0 := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂P := by simp
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (s * llr Q P y)) ∂P := by
          refine lintegral_congr_ae (hae.mono fun y hy ↦ ?_)
          simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hy
          exact absurd hy (not_le.2 (Real.exp_pos _))
      _ = 0 := (lintegral_congr_ae hae).trans lintegral_zero
  exact one_ne_zero h1

/-- Characterization of exponential integrability of $\log(dQ/dP)$ under $P$. -/
theorem integrable_exp_mul_llr_iff (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (s : ℝ) :
    Integrable (fun y ↦ Real.exp (s * llr Q P y)) P ↔ hellingerMGF s P Q ≠ ⊤ := by
  have hasm : AEStronglyMeasurable (fun y ↦ Real.exp (s * llr Q P y)) P :=
    (measurable_exp.comp ((measurable_llr Q P).const_mul s)).aestronglyMeasurable
  rw [hellingerMGF_eq_lintegral_exp_llr P Q hPQ hQP s,
    lintegral_ofReal_ne_top_iff_integrable hasm (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

/-- When `hellingerMGF s P Q ≠ ⊤`, `logHellingerCGF s P Q = ProbabilityTheory.cgf (llr Q P) P s`. -/
theorem logHellingerCGF_eq_cgf (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) {s : ℝ} (hs : hellingerMGF s P Q ≠ ⊤) :
    logHellingerCGF s P Q = ProbabilityTheory.cgf (llr Q P) P s := by
  have hint := (integrable_exp_mul_llr_iff P Q hPQ hQP s).2 hs
  have hmgf : (hellingerMGF s P Q).toReal = ProbabilityTheory.mgf (llr Q P) P s := by
    rw [hellingerMGF_eq_lintegral_exp_llr P Q hPQ hQP s, ProbabilityTheory.mgf,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  rw [logHellingerCGF_def, ProbabilityTheory.cgf, hmgf]

/-- When `hellingerMGF s P Q ≠ ⊤`, `tiltedMeasure s P Q = P.tilted (fun y ↦ s * llr Q P y)`. -/
theorem tiltedMeasure_eq_tilted (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) {s : ℝ} (hs : hellingerMGF s P Q ≠ ⊤) :
    tiltedMeasure s P Q = P.tilted (fun y ↦ s * llr Q P y) := by
  have hint := (integrable_exp_mul_llr_iff P Q hPQ hQP s).2 hs
  have hZ_pos : 0 < ∫ y, Real.exp (s * llr Q P y) ∂P := integral_exp_pos hint
  have hZ_eq : hellingerMGF s P Q = ENNReal.ofReal (∫ y, Real.exp (s * llr Q P y) ∂P) := by
    rw [hellingerMGF_eq_lintegral_exp_llr P Q hPQ hQP s,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hinv_eq : (hellingerMGF s P Q)⁻¹ =
      ENNReal.ofReal (∫ y, Real.exp (s * llr Q P y) ∂P)⁻¹ := by
    rw [hZ_eq, ENNReal.ofReal_inv_of_pos hZ_pos]
  have hsmul_wd : ENNReal.ofReal (∫ y, Real.exp (s * llr Q P y) ∂P)⁻¹ •
      P.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (s * llr Q P y))) =
      P.tilted (fun y ↦ s * llr Q P y) := by
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hZ_pos.le)]
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [tiltedMeasure_of_neg hs0, hinv_eq]
    have hQeq : Q = P.withDensity (Q.rnDeriv P) := (Measure.withDensity_rnDeriv_eq Q P hQP).symm
    conv_lhs => arg 2; arg 1; rw [hQeq]
    rw [← withDensity_mul₀ (Measure.measurable_rnDeriv Q P).aemeasurable
      ((Measure.measurable_rnDeriv P Q).pow_const (1 - s)).aemeasurable]
    exact Eq.trans (by congr 1; exact withDensity_congr_ae (ae_rnDeriv_mul_inv_rpow hPQ s)) hsmul_wd
  · simp
  · rw [tiltedMeasure_of_pos hs0, hinv_eq,
      withDensity_congr_ae (ae_ofReal_exp_mul_llr_eq_rnDeriv_rpow hPQ s).symm]
    exact hsmul_wd

/-- Under mutual AC and finiteness, `tiltedMeasure s P Q` is mutually AC with both $P$ and $Q$. -/
theorem tiltedMeasure_absolutelyContinuous (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {s : ℝ} (hs : hellingerMGF s P Q ≠ ⊤) :
    tiltedMeasure s P Q ≪ P ∧ P ≪ tiltedMeasure s P Q ∧
      tiltedMeasure s P Q ≪ Q ∧ Q ≪ tiltedMeasure s P Q := by
  rw [tiltedMeasure_eq_tilted P Q hPQ hQP hs]
  have hint := (integrable_exp_mul_llr_iff P Q hPQ hQP s).2 hs
  have h1 : P.tilted (fun y ↦ s * llr Q P y) ≪ P := tilted_absolutelyContinuous P _
  have h2 : P ≪ P.tilted (fun y ↦ s * llr Q P y) := absolutelyContinuous_tilted hint
  exact ⟨h1, h2, h1.trans hPQ, hQP.trans h2⟩

/-- **Tilted-reference CGF identity**:
$\Lambda(t; P_s \Vert Q) = \Lambda(s(1 - t) + t; P \Vert Q) - (1 - t)\Lambda(s; P \Vert Q)$. -/
theorem logHellingerCGF_tiltedMeasure (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {s t : ℝ}
    (hs : hellingerMGF s P Q ≠ ⊤) (hst : hellingerMGF (s * (1 - t) + t) P Q ≠ ⊤) :
    logHellingerCGF t (tiltedMeasure s P Q) Q =
      logHellingerCGF (s * (1 - t) + t) P Q - (1 - t) * logHellingerCGF s P Q := by
  have hPs_prob := isProbabilityMeasure_tiltedMeasure P Q
    (hellingerMGF_ne_zero_of_ac P Q hPQ hQP s) hs
  obtain ⟨_, _, hPsQ, hQPs⟩ := tiltedMeasure_absolutelyContinuous P Q hPQ hQP hs
  have hint_s := (integrable_exp_mul_llr_iff P Q hPQ hQP s).2 hs
  have hZ_eq : Real.log (∫ y, Real.exp (s * llr Q P y) ∂P) = logHellingerCGF s P Q := by
    rw [logHellingerCGF_eq_cgf P Q hPQ hQP hs, ProbabilityTheory.cgf, ProbabilityTheory.mgf]
  have hllr : llr Q (tiltedMeasure s P Q) =ᵐ[tiltedMeasure s P Q]
      fun y ↦ (1 - s) * llr Q P y + logHellingerCGF s P Q := by
    refine hPsQ.ae_eq ?_
    filter_upwards [tiltedMeasure_eq_tilted P Q hPQ hQP hs ▸ llr_tilted_right hQP hint_s] with y hy
    rw [hy, hZ_eq]; ring
  have hMGF_eq : hellingerMGF t (tiltedMeasure s P Q) Q =
      ENNReal.ofReal (Real.exp (-(1 - t) * logHellingerCGF s P Q)) *
        hellingerMGF (s * (1 - t) + t) P Q := by
    rw [hellingerMGF_eq_lintegral_exp_llr (tiltedMeasure s P Q) Q hPsQ hQPs t]
    have hcongr : ∫⁻ y, ENNReal.ofReal (Real.exp (t * llr Q (tiltedMeasure s P Q) y))
          ∂(tiltedMeasure s P Q) =
        ∫⁻ y, ENNReal.ofReal (Real.exp (t * ((1 - s) * llr Q P y + logHellingerCGF s P Q)))
          ∂(tiltedMeasure s P Q) :=
      lintegral_congr_ae (hllr.mono fun y hy ↦ by dsimp; rw [hy])
    rw [hcongr, tiltedMeasure_eq_tilted P Q hPQ hQP hs, Measure.tilted]
    refine (lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)).trans ?_
    have hexp_Z : ∫ y, Real.exp (s * llr Q P y) ∂P = Real.exp (logHellingerCGF s P Q) := by
      rw [← hZ_eq, Real.exp_log (integral_exp_pos hint_s)]
    have hpt : ∫⁻ y, ((fun x ↦ ENNReal.ofReal (Real.exp (s * llr Q P x) /
            ∫ z, Real.exp (s * llr Q P z) ∂P)) *
          fun y ↦ ENNReal.ofReal (Real.exp (t * ((1 - s) * llr Q P y + logHellingerCGF s P Q))))
          y ∂P =
        ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 - t) * logHellingerCGF s P Q)) *
          ENNReal.ofReal (Real.exp ((s * (1 - t) + t) * llr Q P y)) ∂P := by
      refine lintegral_congr fun y ↦ ?_; dsimp only [Pi.mul_apply]
      rw [hexp_Z, ← Real.exp_sub, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [hpt, lintegral_const_mul _ (by fun_prop),
      hellingerMGF_eq_lintegral_exp_llr P Q hPQ hQP (s * (1 - t) + t)]
  have hst0 := hellingerMGF_ne_zero_of_ac P Q hPQ hQP (s * (1 - t) + t)
  rw [logHellingerCGF_def, hMGF_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos hst0 hst).ne', Real.log_exp,
    ← logHellingerCGF_def]
  ring

/-- **Kullback–Leibler variational identity for exponential tilting**:
$(1 - s) D_{\mathrm{KL}}(R \Vert P) + s D_{\mathrm{KL}}(R \Vert Q) =
D_{\mathrm{KL}}(R \Vert P_s) - \Lambda(s; P \Vert Q)$. -/
theorem mul_toReal_klDiv_add_mul_toReal_klDiv (P Q R : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hRP : R ≪ P) (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hklRP : klDiv R P ≠ ⊤) (hklRQ : klDiv R Q ≠ ⊤) {s : ℝ} (hs : hellingerMGF s P Q ≠ ⊤) :
    (1 - s) * (klDiv R P).toReal + s * (klDiv R Q).toReal =
      (klDiv R (tiltedMeasure s P Q)).toReal - logHellingerCGF s P Q := by
  have hPs_prob := isProbabilityMeasure_tiltedMeasure P Q
    (hellingerMGF_ne_zero_of_ac P Q hPQ hQP s) hs
  have hint_RP : Integrable (llr R P) R := (klDiv_ne_top_iff.1 hklRP).2
  have hint_RQ : Integrable (llr R Q) R := (klDiv_ne_top_iff.1 hklRQ).2
  have hint_s := (integrable_exp_mul_llr_iff P Q hPQ hQP s).2 hs
  have hRQ : R ≪ Q := hRP.trans hPQ
  have hRPs : R ≪ tiltedMeasure s P Q :=
    hRP.trans (tiltedMeasure_absolutelyContinuous P Q hPQ hQP hs).2.1
  have hchain : llr Q P =ᵐ[R] fun y ↦ llr R P y - llr R Q y := by
    filter_upwards [hRQ.ae_eq (Measure.rnDeriv_mul_rnDeriv (κ := Q) hRP),
      Measure.rnDeriv_pos hRP, hRP.ae_le (Measure.rnDeriv_lt_top R P),
      Measure.rnDeriv_pos hRQ, hRQ.ae_le (Measure.rnDeriv_lt_top R Q),
      hRQ.ae_le (Measure.rnDeriv_pos' hQP), hRQ.ae_le (Measure.rnDeriv_lt_top P Q),
      hRP.ae_eq (Measure.inv_rnDeriv' hPQ)]
      with y hmul hRP_pos hRP_top hRQ_pos hRQ_top hPQ_pos hPQ_top hinv
    change (Q.rnDeriv P y)⁻¹ = P.rnDeriv Q y at hinv
    have h1 : 0 < (R.rnDeriv P y).toReal := ENNReal.toReal_pos hRP_pos.ne' hRP_top.ne
    have h2 : 0 < (P.rnDeriv Q y).toReal := ENNReal.toReal_pos hPQ_pos.ne' hPQ_top.ne
    have h3 : 0 < (R.rnDeriv Q y).toReal := ENNReal.toReal_pos hRQ_pos.ne' hRQ_top.ne
    have hmul' := congrArg ENNReal.toReal hmul
    simp only [Pi.mul_apply, ENNReal.toReal_mul] at hmul'
    have hinv' := congrArg ENNReal.toReal hinv
    rw [ENNReal.toReal_inv] at hinv'
    rw [llr_def, llr_def, llr_def]; dsimp only
    rw [← inv_inv ((Q.rnDeriv P y).toReal), hinv', Real.log_inv, ← hmul',
      Real.log_mul h1.ne' h2.ne']
    ring
  set g₁ : Y → ℝ := fun y ↦ (1 - s) * llr R P y; set g₂ : Y → ℝ := fun y ↦ s * llr R Q y
  have hg₁ : Integrable g₁ R := hint_RP.const_mul (1 - s)
  have hg₂ : Integrable g₂ R := hint_RQ.const_mul s
  have hsum_int : Integrable (fun y ↦ g₁ y + g₂ y) R := hg₁.add hg₂
  have hllr_Ps : llr R (tiltedMeasure s P Q) =ᵐ[R]
      fun y ↦ (g₁ y + g₂ y) + logHellingerCGF s P Q := by
    have hZ_eq : Real.log (∫ y, Real.exp (s * llr Q P y) ∂P) = logHellingerCGF s P Q := by
      rw [logHellingerCGF_eq_cgf P Q hPQ hQP hs, ProbabilityTheory.cgf, ProbabilityTheory.mgf]
    filter_upwards [tiltedMeasure_eq_tilted P Q hPQ hQP hs ▸ llr_tilted_right hRP hint_s, hchain]
      with y hy hc
    dsimp only [g₁, g₂]; rw [hy, hc, hZ_eq]; ring
  have hint_RPs : Integrable (llr R (tiltedMeasure s P Q)) R :=
    (integrable_congr hllr_Ps).2 (hsum_int.add (integrable_const _))
  rw [toReal_klDiv hRP hint_RP, toReal_klDiv hRQ hint_RQ, toReal_klDiv hRPs hint_RPs]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr_Ps, integral_add hsum_int (integrable_const _),
    integral_add hg₁ hg₂, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **Donsker–Varadhan lower bound for the log-Hellinger CGF**: for $0 \le s \le 1$,
$-\Lambda(s; P \Vert Q) \le (1 - s) D_{\mathrm{KL}}(R \Vert P) + s D_{\mathrm{KL}}(R \Vert Q)$. -/
theorem neg_logHellingerCGF_le_add_klDiv (P Q R : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hRP : R ≪ P) (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hklRP : klDiv R P ≠ ⊤) (hklRQ : klDiv R Q ≠ ⊤) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    -logHellingerCGF s P Q ≤ (1 - s) * (klDiv R P).toReal + s * (klDiv R Q).toReal := by
  rw [mul_toReal_klDiv_add_mul_toReal_klDiv P Q R hRP hPQ hQP hklRP hklRQ
    (hellingerMGF_ne_top_of_mem_Icc P Q hs0 hs1)]
  linarith [ENNReal.toReal_nonneg (a := klDiv R (tiltedMeasure s P Q))]

end TiltedMeasure

/-! ### Smoothness, derivatives, Bregman KL identities, and convexity -/

section CalculusAndConvexity

variable {Y : Type*} [MeasurableSpace Y]

private lemma Ioo_subset_interior_integrableExpSet_llr (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) :
    Ioo a b ⊆ interior (ProbabilityTheory.integrableExpSet (llr Q P) P) :=
  interior_maximal (fun _ hs ↦ ProbabilityTheory.convex_integrableExpSet.ordConnected.out
    ((integrable_exp_mul_llr_iff P Q hPQ hQP a).2 ha)
    ((integrable_exp_mul_llr_iff P Q hPQ hQP b).2 hb) (Ioo_subset_Icc_self hs)) isOpen_Ioo

private lemma logHellingerCGF_eqOn_cgf (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) :
    EqOn (fun s ↦ logHellingerCGF s P Q) (ProbabilityTheory.cgf (llr Q P) P) (Ioo a b) :=
  fun s hs ↦ logHellingerCGF_eq_cgf P Q hPQ hQP ((integrable_exp_mul_llr_iff P Q hPQ hQP s).1
    (interior_subset (Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb hs)))

/-- **$C^\infty$ smoothness of `logHellingerCGF`**: on any open interval $(a, b)$ whose endpoints
have finite `hellingerMGF`, $s \mapsto \Lambda(s; P \Vert Q)$ is $C^n$ for all $n$. -/
theorem contDiffOn_logHellingerCGF (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun s ↦ logHellingerCGF s P Q) (Ioo a b) :=
  ((ProbabilityTheory.analyticOn_cgf.contDiffOn isOpen_interior.uniqueDiffOn).mono
    (Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb)).congr
    (logHellingerCGF_eqOn_cgf P Q hPQ hQP ha hb)

/-- **First derivative of `logHellingerCGF`**: for $s \in (a, b)$ with finite endpoint MGFs,
$\Lambda'(s; P \Vert Q) = \int \log(dQ/dP)\, dP_s$. -/
theorem hasDerivAt_logHellingerCGF (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b s : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (hs : s ∈ Ioo a b) :
    HasDerivAt (fun t ↦ logHellingerCGF t P Q) (∫ y, llr Q P y ∂(tiltedMeasure s P Q)) s := by
  have hs_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb hs
  have hs_fin := (integrable_exp_mul_llr_iff P Q hPQ hQP s).1 (interior_subset hs_int)
  have hd_cgf : HasDerivAt (ProbabilityTheory.cgf (llr Q P) P)
      (∫ y, llr Q P y ∂(tiltedMeasure s P Q)) s := by
    rw [tiltedMeasure_eq_tilted P Q hPQ hQP hs_fin,
      ProbabilityTheory.integral_tilted_mul_self hs_int]
    exact (ProbabilityTheory.analyticAt_cgf hs_int).differentiableAt.hasDerivAt
  exact hd_cgf.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs)
    (logHellingerCGF_eqOn_cgf P Q hPQ hQP ha hb))

/-- **Derivative of `logHellingerCGF` at $s = 0$**: when $M(a; P \Vert Q) < \infty$ for some
$a < 0$, $\Lambda'(0; P \Vert Q) = -D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem deriv_logHellingerCGF_zero (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a : ℝ} (ha0 : a < 0)
    (ha : hellingerMGF a P Q ≠ ⊤) :
    deriv (fun t ↦ logHellingerCGF t P Q) 0 = -(klDiv P Q).toReal := by
  have h1 : hellingerMGF 1 P Q ≠ ⊤ := by
    rw [hellingerMGF_one_of_ac P Q hQP, measure_univ]; exact ENNReal.one_ne_top
  have hd := (hasDerivAt_logHellingerCGF P Q hPQ hQP ha h1 ⟨ha0, zero_lt_one⟩).deriv
  rw [tiltedMeasure_zero_of_isProbabilityMeasure] at hd
  have h0_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha h1 ⟨ha0, zero_lt_one⟩
  have hint_QP : Integrable (llr Q P) P :=
    (ProbabilityTheory.memLp_of_mem_interior_integrableExpSet h0_int 1).integrable le_rfl
  have hint_PQ : Integrable (llr P Q) P := by
    simpa using ((integrable_congr (neg_llr hPQ)).2 hint_QP).neg
  rw [hd, toReal_klDiv hPQ hint_PQ]; simp only [probReal_univ, add_sub_cancel_right]
  rw [← integral_neg]; exact (integral_congr_ae (neg_llr hPQ)).symm

/-- **Derivative of `logHellingerCGF` at $s = 1$**: when $M(b; P \Vert Q) < \infty$ for some
$b > 1$, $\Lambda'(1; P \Vert Q) = D_{\mathrm{KL}}(Q \Vert P)$. -/
theorem deriv_logHellingerCGF_one (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {b : ℝ} (hb1 : 1 < b)
    (hb : hellingerMGF b P Q ≠ ⊤) :
    deriv (fun t ↦ logHellingerCGF t P Q) 1 = (klDiv Q P).toReal := by
  have h0 : hellingerMGF 0 P Q ≠ ⊤ := by simp
  have hd := (hasDerivAt_logHellingerCGF P Q hPQ hQP h0 hb ⟨zero_lt_one, hb1⟩).deriv
  rw [tiltedMeasure_one P Q hQP] at hd
  have h1_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP h0 hb ⟨zero_lt_one, hb1⟩
  have hint_QP : Integrable (llr Q P) Q := by
    have hmem := (ProbabilityTheory.memLp_tilted_mul h1_int 1).integrable le_rfl
    rwa [← tiltedMeasure_eq_tilted P Q hPQ hQP (by
      rw [hellingerMGF_one_of_ac P Q hQP, measure_univ]; exact ENNReal.one_ne_top),
      tiltedMeasure_one P Q hQP] at hmem
  rw [hd, toReal_klDiv hQP hint_QP]; simp

private lemma toReal_klDiv_tiltedMeasure_pair (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet (llr Q P) P))
    (hθ₂ : θ₂ ∈ ProbabilityTheory.integrableExpSet (llr Q P) P) :
    (klDiv (tiltedMeasure θ₁ P Q) (tiltedMeasure θ₂ P Q)).toReal =
      logHellingerCGF θ₂ P Q - logHellingerCGF θ₁ P Q -
        (θ₂ - θ₁) * deriv (fun t ↦ logHellingerCGF t P Q) θ₁ := by
  have hθ₁_int : Integrable (fun y ↦ Real.exp (θ₁ * llr Q P y)) P := interior_subset hθ₁
  have hθ₂_int : Integrable (fun y ↦ Real.exp (θ₂ * llr Q P y)) P := hθ₂
  have hθ₁_fin := (integrable_exp_mul_llr_iff P Q hPQ hQP θ₁).1 hθ₁_int
  have hθ₂_fin := (integrable_exp_mul_llr_iff P Q hPQ hQP θ₂).1 hθ₂_int
  have hP₁ : IsProbabilityMeasure (P.tilted fun y ↦ θ₁ * llr Q P y) :=
    isProbabilityMeasure_tilted hθ₁_int
  have hP₂ : IsProbabilityMeasure (P.tilted fun y ↦ θ₂ * llr Q P y) :=
    isProbabilityMeasure_tilted hθ₂_int
  have hP₁₂_eq : (P.tilted fun y ↦ θ₁ * llr Q P y).tilted
      (fun y ↦ (θ₂ - θ₁) * llr Q P y) = P.tilted fun y ↦ θ₂ * llr Q P y := by
    rw [tilted_tilted hθ₁_int]; congr 1; ext y; simp only [Pi.add_apply]; ring
  have hX_int : Integrable (fun y ↦ (θ₂ - θ₁) * llr Q P y) (P.tilted fun y ↦ θ₁ * llr Q P y) :=
    ((ProbabilityTheory.memLp_tilted_mul hθ₁ 1).integrable le_rfl).const_mul (θ₂ - θ₁)
  have hexp_P₁ : Integrable (fun y ↦ Real.exp ((θ₂ - θ₁) * llr Q P y))
      (P.tilted fun y ↦ θ₁ * llr Q P y) := by
    rw [integrable_tilted_iff hθ₁_int]
    exact hθ₂_int.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [smul_eq_mul, ← Real.exp_add]; congr 1; ring)
  have hllr_self : Integrable (llr (P.tilted fun y ↦ θ₁ * llr Q P y)
      (P.tilted fun y ↦ θ₁ * llr Q P y)) (P.tilted fun y ↦ θ₁ * llr Q P y) :=
    (integrable_congr (llr_self _)).mpr (integrable_zero _ _ _)
  have hac : (P.tilted fun y ↦ θ₁ * llr Q P y) ≪ P.tilted fun y ↦ θ₂ * llr Q P y :=
    (tilted_absolutelyContinuous P _).trans (absolutelyContinuous_tilted hθ₂_int)
  have hllr_int : Integrable (llr (P.tilted fun y ↦ θ₁ * llr Q P y)
      (P.tilted fun y ↦ θ₂ * llr Q P y)) (P.tilted fun y ↦ θ₁ * llr Q P y) := by
    rw [← hP₁₂_eq]
    exact integrable_llr_tilted_right Measure.AbsolutelyContinuous.rfl hX_int hllr_self hexp_P₁
  have hlog_eq : Real.log (∫ y, Real.exp ((θ₂ - θ₁) * llr Q P y)
      ∂(P.tilted fun y ↦ θ₁ * llr Q P y)) =
      ProbabilityTheory.cgf (llr Q P) P θ₂ - ProbabilityTheory.cgf (llr Q P) P θ₁ := by
    change ProbabilityTheory.cgf (llr Q P) (P.tilted fun y ↦ θ₁ * llr Q P y) (θ₂ - θ₁) = _
    rw [TauCeti.cgf_tilted_mul hθ₁_int (by simpa only [add_sub_cancel] using hθ₂_int),
      add_sub_cancel]
  have hd_eq : deriv (fun t ↦ logHellingerCGF t P Q) θ₁ =
      deriv (ProbabilityTheory.cgf (llr Q P) P) θ₁ :=
    Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_interior.mem_nhds hθ₁)
      fun t ht ↦ logHellingerCGF_eq_cgf P Q hPQ hQP
        ((integrable_exp_mul_llr_iff P Q hPQ hQP t).1 (interior_subset ht)))
  rw [tiltedMeasure_eq_tilted P Q hPQ hQP hθ₁_fin,
    tiltedMeasure_eq_tilted P Q hPQ hQP hθ₂_fin,
    toReal_klDiv hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right]
  conv_lhs => rw [← hP₁₂_eq]
  rw [integral_llr_tilted_right Measure.AbsolutelyContinuous.rfl hX_int hexp_P₁ hllr_self,
    integral_congr_ae (llr_self _), integral_const_mul,
    ProbabilityTheory.integral_tilted_mul_self hθ₁, hlog_eq,
    logHellingerCGF_eq_cgf P Q hPQ hQP hθ₁_fin,
    logHellingerCGF_eq_cgf P Q hPQ hQP hθ₂_fin, hd_eq]
  simp only [Pi.zero_apply, integral_zero]; ring

/-- **Right relative entropy of a tilted measure**: for $s \in (a, b)$ with finite endpoint MGFs,
$D_{\mathrm{KL}}(P_s \Vert Q) = (s - 1)\Lambda'(s; P \Vert Q) - \Lambda(s; P \Vert Q)$. -/
theorem klDiv_tiltedMeasure_right (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b s : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (hs : s ∈ Ioo a b) :
    (klDiv (tiltedMeasure s P Q) Q).toReal =
      (s - 1) * deriv (fun t ↦ logHellingerCGF t P Q) s - logHellingerCGF s P Q := by
  have hs_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb hs
  have h1_mem : (1 : ℝ) ∈ ProbabilityTheory.integrableExpSet (llr Q P) P :=
    (integrable_exp_mul_llr_iff P Q hPQ hQP 1).2 (by
      rw [hellingerMGF_one_of_ac P Q hQP, measure_univ]; exact ENNReal.one_ne_top)
  have h := toReal_klDiv_tiltedMeasure_pair P Q hPQ hQP hs_int h1_mem
  rw [tiltedMeasure_one P Q hQP, logHellingerCGF_one P Q hQP] at h
  linarith

/-- **Left relative entropy of a tilted measure**: for $s \in (a, b)$ with finite endpoint MGFs,
$D_{\mathrm{KL}}(P_s \Vert P) = s\Lambda'(s; P \Vert Q) - \Lambda(s; P \Vert Q)$. -/
theorem klDiv_tiltedMeasure_left (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b s : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (hs : s ∈ Ioo a b) :
    (klDiv (tiltedMeasure s P Q) P).toReal =
      s * deriv (fun t ↦ logHellingerCGF t P Q) s - logHellingerCGF s P Q := by
  have hs_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb hs
  have h0_mem : (0 : ℝ) ∈ ProbabilityTheory.integrableExpSet (llr Q P) P :=
    (integrable_exp_mul_llr_iff P Q hPQ hQP 0).2 (by simp)
  have h := toReal_klDiv_tiltedMeasure_pair P Q hPQ hQP hs_int h0_mem
  rw [tiltedMeasure_zero_of_isProbabilityMeasure, logHellingerCGF_zero] at h
  linarith

/-- **Left relative entropy against a tilted measure**: for $s \in [a, b]$ with $a < 0 < b$ and
finite endpoint MGFs,
$D_{\mathrm{KL}}(P \Vert P_s) = \Lambda(s; P \Vert Q) - s \Lambda'(0; P \Vert Q)$. -/
theorem klDiv_left_tiltedMeasure (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b s : ℝ} (ha0 : a < 0) (hb0 : 0 < b)
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (hs : s ∈ Icc a b) :
    (klDiv P (tiltedMeasure s P Q)).toReal =
      logHellingerCGF s P Q - s * deriv (fun t ↦ logHellingerCGF t P Q) 0 := by
  have h0_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb ⟨ha0, hb0⟩
  have hs_mem := ProbabilityTheory.convex_integrableExpSet.ordConnected.out
    ((integrable_exp_mul_llr_iff P Q hPQ hQP a).2 ha)
    ((integrable_exp_mul_llr_iff P Q hPQ hQP b).2 hb) hs
  have h := toReal_klDiv_tiltedMeasure_pair P Q hPQ hQP h0_int hs_mem
  rw [tiltedMeasure_zero_of_isProbabilityMeasure, logHellingerCGF_zero] at h
  linarith

/-- **Right relative entropy against a tilted measure**: for $s \in [a, b]$ with $a < 1 < b$ and
finite endpoint MGFs,
$D_{\mathrm{KL}}(Q \Vert P_s) = \Lambda(s; P \Vert Q) + (1 - s)\Lambda'(1; P \Vert Q)$. -/
theorem klDiv_right_tiltedMeasure (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b s : ℝ} (ha1 : a < 1) (hb1 : 1 < b)
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (hs : s ∈ Icc a b) :
    (klDiv Q (tiltedMeasure s P Q)).toReal =
      logHellingerCGF s P Q + (1 - s) * deriv (fun t ↦ logHellingerCGF t P Q) 1 := by
  have h1_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb ⟨ha1, hb1⟩
  have hs_mem := ProbabilityTheory.convex_integrableExpSet.ordConnected.out
    ((integrable_exp_mul_llr_iff P Q hPQ hQP a).2 ha)
    ((integrable_exp_mul_llr_iff P Q hPQ hQP b).2 hb) hs
  have h := toReal_klDiv_tiltedMeasure_pair P Q hPQ hQP h1_int hs_mem
  rw [tiltedMeasure_one P Q hQP, logHellingerCGF_one P Q hQP] at h
  linarith

/-- **Second derivative equals variance under the tilted measure**: for $s \in (a, b)$ with finite
endpoint MGFs, $\Lambda''(s; P \Vert Q) = \mathrm{Var}_{P_s}(\log(dQ/dP))$. -/
theorem iteratedDeriv_two_logHellingerCGF_eq_variance (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b s : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (hs : s ∈ Ioo a b) :
    iteratedDeriv 2 (fun t ↦ logHellingerCGF t P Q) s =
      variance (llr Q P) (tiltedMeasure s P Q) := by
  have hs_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP ha hb hs
  have hs_fin := (integrable_exp_mul_llr_iff P Q hPQ hQP s).1 (interior_subset hs_int)
  have heq : iteratedDeriv 2 (fun t ↦ logHellingerCGF t P Q) s =
      iteratedDeriv 2 (ProbabilityTheory.cgf (llr Q P) P) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs)
      fun t ht ↦ Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht)
        (logHellingerCGF_eqOn_cgf P Q hPQ hQP ha hb)))
  rw [heq, tiltedMeasure_eq_tilted P Q hPQ hQP hs_fin,
    ProbabilityTheory.variance_tilted_mul hs_int]

/-- **Nonnegativity of the second derivative**: on $(a, b)$, $\Lambda''(s; P \Vert Q) \ge 0$. -/
theorem second_deriv_logHellingerCGF_nonneg (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b s : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) (hs : s ∈ Ioo a b) :
    0 ≤ (deriv^[2] (fun t ↦ logHellingerCGF t P Q)) s := by
  rw [← iteratedDeriv_eq_iterate,
    iteratedDeriv_two_logHellingerCGF_eq_variance P Q hPQ hQP ha hb hs]
  exact variance_nonneg _ _

/-- **Convexity on open finiteness intervals**: $s \mapsto \Lambda(s; P \Vert Q)$ is convex on
$(a, b)$ when $M(a; P \Vert Q) < \infty$ and $M(b; P \Vert Q) < \infty$. -/
theorem convexOn_logHellingerCGF_Ioo (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {a b : ℝ}
    (ha : hellingerMGF a P Q ≠ ⊤) (hb : hellingerMGF b P Q ≠ ⊤) :
    ConvexOn ℝ (Ioo a b) (fun s ↦ logHellingerCGF s P Q) := by
  have hcd := contDiffOn_logHellingerCGF P Q hPQ hQP ha hb 2
  have hd1 : ContDiffOn ℝ 1 (deriv (fun s ↦ logHellingerCGF s P Q)) (Ioo a b) :=
    hcd.deriv_of_isOpen isOpen_Ioo (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact convexOn_of_deriv2_nonneg' (convex_Ioo a b) (hcd.differentiableOn (by decide))
    (hd1.differentiableOn (by decide))
    (fun s hs ↦ second_deriv_logHellingerCGF_nonneg P Q hPQ hQP ha hb hs)

/-- **Global convexity of `logHellingerCGF`**: when $M(s; P \Vert Q) < \infty$ for all
$s \in \mathbb{R}$, $s \mapsto \Lambda(s; P \Vert Q)$ is convex on $\mathbb{R}$. -/
theorem convexOn_logHellingerCGF (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hfin : ∀ s : ℝ, hellingerMGF s P Q ≠ ⊤) :
    ConvexOn ℝ Set.univ (fun s ↦ logHellingerCGF s P Q) := by
  have hPQ : P ≪ Q := by
    by_contra hnot
    have h := hfin (-1)
    rw [hellingerMGF_of_lt_one (by norm_num) (by norm_num),
      hellingerIntegral_of_one_lt_of_not_ac (by norm_num) hnot] at h
    exact h rfl
  have hQP : Q ≪ P := by
    by_contra hnot
    have h := hfin 2
    rw [hellingerMGF_of_one_le (by norm_num),
      hellingerIntegral_of_one_lt_of_not_ac (by norm_num) hnot] at h
    exact h rfl
  refine convexOn_of_deriv2_nonneg' convex_univ ?_ ?_ fun s _ ↦
    second_deriv_logHellingerCGF_nonneg P Q hPQ hQP (hfin (s - 1)) (hfin (s + 1))
      ⟨sub_one_lt s, lt_add_one s⟩
  · rw [differentiableOn_univ]; intro s
    have hcd := contDiffOn_logHellingerCGF P Q hPQ hQP (hfin (s - 1)) (hfin (s + 1)) 2
    exact (hcd.differentiableOn (by decide) s ⟨sub_one_lt s, lt_add_one s⟩).differentiableAt
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨sub_one_lt s, lt_add_one s⟩) fun _ h ↦ h)
  · rw [differentiableOn_univ]; intro s
    have hcd := contDiffOn_logHellingerCGF P Q hPQ hQP (hfin (s - 1)) (hfin (s + 1)) 2
    have hd1 : ContDiffOn ℝ 1 (deriv (fun t ↦ logHellingerCGF t P Q)) (Ioo (s - 1) (s + 1)) :=
      hcd.deriv_of_isOpen isOpen_Ioo (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (hd1.differentiableOn (by decide) s ⟨sub_one_lt s, lt_add_one s⟩).differentiableAt
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨sub_one_lt s, lt_add_one s⟩) fun _ h ↦ h)

end CalculusAndConvexity

/-! ### Concrete binary Bernoulli witness -/

section Witness

/-- **Non-vacuity and strict convexity witness on `Bool`**: for $P = \mathrm{Ber}(1/3)$ and
$Q = \mathrm{Ber}(2/3)$, $\Lambda(1/2; P \Vert Q) = \log(2\sqrt{2}/3) < 0$,
$\Lambda(2; P \Vert Q) = \log(3/2) > 0$, and $\Lambda''(s; P \Vert Q) > 0$ for all $s$. -/
private theorem exists_bool_bernoulli_logHellingerCGF_witness :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      logHellingerCGF (1 / 2) P Q = Real.log (2 * Real.sqrt 2 / 3) ∧
      logHellingerCGF (1 / 2) P Q < 0 ∧ logHellingerCGF 2 P Q = Real.log (3 / 2) ∧
      0 < logHellingerCGF 2 P Q ∧
      ∀ s : ℝ, 0 < (deriv^[2] (fun t ↦ logHellingerCGF t P Q)) s := by
  let p₁ : unitInterval := ⟨1 / 3, by norm_num⟩; let p₂ : unitInterval := ⟨2 / 3, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p₁
  let Q : Measure Bool := bernoulliMeasure true false p₂
  have hPt : P {true} = ENNReal.ofReal (1 / 3) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true)
      (by simp) (by simp), ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
  have hPf : P {false} = ENNReal.ofReal (2 / 3) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by simp) (by simp), ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    congr 1; norm_num [p₁]
  have hQt : Q {true} = ENNReal.ofReal (2 / 3) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true)
      (by simp) (by simp), ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
  have hQf : Q {false} = ENNReal.ofReal (1 / 3) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by simp) (by simp), ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    congr 1; norm_num [p₂]
  have hPt0 : P {true} ≠ 0 := by rw [hPt]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hPf0 : P {false} ≠ 0 := by rw [hPf]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hQt0 : Q {true} ≠ 0 := by rw [hQt]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hQf0 : Q {false} ≠ 0 := by rw [hQf]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hAC : ∀ μ ν : Measure Bool, μ {true} ≠ 0 → μ {false} ≠ 0 → ν ≪ μ := fun μ ν ht hf ↦
    Measure.AbsolutelyContinuous.mk fun S _ hμS ↦ by
      have hS : S = ∅ := by
        ext b; simp only [mem_empty_iff_false, iff_false]; intro hb
        cases b
        · exact hf (nonpos_iff_eq_zero.1 ((measure_mono (singleton_subset_iff.2 hb)).trans_eq hμS))
        · exact ht (nonpos_iff_eq_zero.1 ((measure_mono (singleton_subset_iff.2 hb)).trans_eq hμS))
      simp [hS]
  have hPQ : P ≪ Q := hAC Q P hQt0 hQf0; have hQP : Q ≪ P := hAC P Q hPt0 hPf0
  have hne : P ≠ Q := fun heq ↦ by
    have h1 := congrArg (fun m : Measure Bool ↦ m {true}) heq
    rw [hPt, hQt, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h1; norm_num at h1
  have hMGF : ∀ s : ℝ, hellingerMGF s P Q =
      ENNReal.ofReal ((2 / 3 : ℝ) * (2 : ℝ) ^ (-s) + (1 / 3 : ℝ) * (2 : ℝ) ^ s) := fun s ↦ by
    rw [hellingerMGF_fintype P Q hPQ hQP s, Fintype.sum_bool, add_comm, hPf, hQf, hPt, hQt,
      ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
      ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have h3 : (3 : ℝ)⁻¹ ^ (1 - s) * (3 : ℝ)⁻¹ ^ s = 1 / 3 := by
      rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]; norm_num
    have hterm1 : (2 / 3 : ℝ) ^ (1 - s) * (1 / 3 : ℝ) ^ s = (2 / 3 : ℝ) * (2 : ℝ) ^ (-s) := by
      rw [show (2 / 3 : ℝ) = 2 * (3 : ℝ)⁻¹ by norm_num,
        show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num), mul_assoc, h3,
        Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]; ring
    have hterm2 : (1 / 3 : ℝ) ^ (1 - s) * (2 / 3 : ℝ) ^ s = (1 / 3 : ℝ) * (2 : ℝ) ^ s := by
      rw [show (2 / 3 : ℝ) = 2 * (3 : ℝ)⁻¹ by norm_num,
        show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num), mul_comm ((2 : ℝ) ^ s), ← mul_assoc, h3]; ring
    rw [hterm1, hterm2]
  have hCGF : ∀ s : ℝ, logHellingerCGF s P Q =
      Real.log ((2 / 3 : ℝ) * (2 : ℝ) ^ (-s) + (1 / 3 : ℝ) * (2 : ℝ) ^ s) := fun s ↦ by
    rw [logHellingerCGF_def, hMGF s, ENNReal.toReal_ofReal (by positivity)]
  have hfin : ∀ s : ℝ, hellingerMGF s P Q ≠ ⊤ := fun s ↦ by rw [hMGF s]; exact ENNReal.ofReal_ne_top
  have hval_half : logHellingerCGF (1 / 2) P Q = Real.log (2 * Real.sqrt 2 / 3) := by
    rw [hCGF (1 / 2)]; congr 1; rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith [hsq]
  have hlt_half : logHellingerCGF (1 / 2) P Q < 0 := by
    rw [hval_half]; refine Real.log_neg (by positivity) ?_
    have hsq : (2 * Real.sqrt 2 / 3) ^ 2 < 1 ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [sq_nonneg (2 * Real.sqrt 2 / 3 - 1)]
  have hval_two : logHellingerCGF 2 P Q = Real.log (3 / 2) := by rw [hCGF 2]; congr 1; norm_num
  have hgt_two : 0 < logHellingerCGF 2 P Q := by rw [hval_two]; exact Real.log_pos (by norm_num)
  have hpos_d2 : ∀ s : ℝ, 0 < (deriv^[2] (fun t ↦ logHellingerCGF t P Q)) s := fun s ↦ by
    have hs_mem : s ∈ Ioo (s - 1) (s + 1) := ⟨sub_one_lt s, lt_add_one s⟩
    rw [← iteratedDeriv_eq_iterate,
      iteratedDeriv_two_logHellingerCGF_eq_variance P Q hPQ hQP (hfin (s - 1)) (hfin (s + 1))
        hs_mem]
    refine lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm fun hvar ↦ ?_)
    have hPs_prob := isProbabilityMeasure_tiltedMeasure P Q
      (hellingerMGF_ne_zero_of_ac P Q hPQ hQP s) (hfin s)
    have hPPs := (tiltedMeasure_absolutelyContinuous P Q hPQ hQP (hfin s)).2.1
    have hs_int := Ioo_subset_interior_integrableExpSet_llr P Q hPQ hQP (hfin (s - 1))
      (hfin (s + 1)) hs_mem
    have hmem : MemLp (llr Q P) 2 (tiltedMeasure s P Q) := by
      rw [tiltedMeasure_eq_tilted P Q hPQ hQP (hfin s)]
      exact ProbabilityTheory.memLp_tilted_mul hs_int 2
    have hae_const : llr Q P =ᵐ[P] fun _ ↦ ∫ y, llr Q P y ∂(tiltedMeasure s P Q) :=
      hPPs.ae_eq (ae_eq_integral_of_variance_eq_zero hmem hvar)
    have hpt_eq : ∀ b : Bool, P {b} ≠ 0 →
        llr Q P b = ∫ y, llr Q P y ∂(tiltedMeasure s P Q) := fun b hb ↦ by
      by_contra hne_b
      exact hb (measure_mono_null (fun y hy ↦ by rw [mem_singleton_iff.1 hy]; exact hne_b)
        (ae_iff.1 hae_const))
    have hrn_t : Q.rnDeriv P true = ENNReal.ofReal 2 := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hPt0 (measure_ne_top P _), hQt, hPt,
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hrn_f : Q.rnDeriv P false = ENNReal.ofReal (1 / 2) := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hPf0 (measure_ne_top P _), hQf, hPf,
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hllr_eq : llr Q P true = llr Q P false :=
      (hpt_eq true hPt0).trans (hpt_eq false hPf0).symm
    dsimp only [llr] at hllr_eq
    rw [hrn_t, hrn_f, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), one_div, Real.log_inv] at hllr_eq
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact ⟨P, Q, inferInstance, inferInstance, hne, hval_half, hlt_half, hval_two, hgt_two, hpos_d2⟩

end Witness

end PaperLib.InformationTheory
