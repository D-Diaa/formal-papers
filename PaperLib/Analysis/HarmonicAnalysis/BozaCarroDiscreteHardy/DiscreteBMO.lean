/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomicHardy
public import PaperLib.Analysis.DiscreteBMO.BMO

import TauCeti.Analysis.MeanInequalities

/-!
# Discrete `BMO(ℤ^n)`, `H^{1, q, s}_{at}(ℤ^n)` Banach Structure, and Atom-Span Extensions

Foundational Banach structure and `BMO(ℤ^n)` theory for discrete atomic Hardy spaces on `ℤ^n`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Banach space structure on `H^{1, q, s}_{at}(ℤ^n)`**: `Norm`, `NormedAddCommGroup`,
   `NormedSpace ℂ`, and `CompleteSpace` on `DiscreteAtomicHardySpace n 1 q s`, together with
   atom-span density and continuous linear map extensionality `ext_of_ofAtom`.
2. **Discrete `BMO(ℤ^n)` and `DiscreteBMOQuotient n`**: cube mean `discreteCubeMean`, mean
   oscillation `discreteCubeMeanOsc`, `BMO` seminorms `discreteCubeBMOENorm` and
   `discreteCubeBMONorm`, 1D equivalence `discreteCubeBMOENorm_real_eq_discreteBMOSeminorm` with
   `PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm`, and completeness of `DiscreteBMOSpace n`
   and the quotient Banach space
   `DiscreteBMOQuotient n := DiscreteBMOSpace n ⧸ constBMOSubmodule n`.
3. **Atom-span functional extension (`0 < p ≤ 1`)**: density of `atomSpan n p ∞ s`,
   uniformly continuous extension `extendAtomSpanFunctional` of pairings bounded on `atomSpan`,
   and decomposition infimum bounds `norm_tsum_hasSum_decomp_le` and `inf_decomp_mul_le`.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteCubeMean`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubeMeanOsc`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubeBMOENorm`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubeBMONorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteCubeBMO`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteBMOSpace`,
  `PaperLib.BozaCarroDiscreteHardy.constBMOSubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteBMOQuotient`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteBMOQuotient.mk`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteBMOQuotient.repZeroBMO`,
  `PaperLib.BozaCarroDiscreteHardy.atomSpan`,
  `PaperLib.BozaCarroDiscreteHardy.atomSpanPairingAux`,
  `PaperLib.BozaCarroDiscreteHardy.extendAtomSpanFunctional`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.DiscreteAtomicHardySpace.instNormedAddCommGroupOne`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteAtomicHardySpace.instNormedSpaceOne`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteAtomicHardySpace.instCompleteSpaceOne`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteAtomicHardySpace.ext_of_ofAtom`.
* `PaperLib.BozaCarroDiscreteHardy.discreteCubeBMOENorm_eq_zero_iff`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubeBMOENorm_real_eq_discreteBMOSeminorm`,
  `PaperLib.BozaCarroDiscreteHardy.instCompleteSpaceDiscreteBMOSpace`.
* `PaperLib.BozaCarroDiscreteHardy.dense_atomSpan`,
  `PaperLib.BozaCarroDiscreteHardy.inf_decomp_mul_le`,
  `PaperLib.BozaCarroDiscreteHardy.mem_atomSpan_of_finite_support`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* C. Fefferman and E. M. Stein, *`H^p` spaces of several variables*, Acta Math. **129** (1972),
  137–193.
* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa Cl.
  Sci. (3) **18** (1964), 137–160.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Normed Banach Space Instances on `DiscreteAtomicHardySpace n 1 q s` -/

section HardyOneBanach

namespace DiscreteAtomicHardySpace

noncomputable instance instNormOne (n : ℕ) (q : ℝ≥0∞) (s : ℕ) :
    Norm (DiscreteAtomicHardySpace n 1 q s) where
  norm f := discreteAtomicHardyNorm n 1 q s f.toFun

/-- Definitional equation for the norm on `DiscreteAtomicHardySpace n 1 q s`. -/
theorem norm_one_def {n : ℕ} {q : ℝ≥0∞} {s : ℕ} (f : DiscreteAtomicHardySpace n 1 q s) :
    ‖f‖ = discreteAtomicHardyNorm n 1 q s f.toFun := rfl

@[simp] theorem norm_one_mk {n : ℕ} {q : ℝ≥0∞} {s : ℕ} (f : (Fin n → ℤ) → ℂ)
    (hf : MemDiscreteAtomicHardy n 1 q s f) :
    ‖(⟨f, hf⟩ : DiscreteAtomicHardySpace n 1 q s)‖ = discreteAtomicHardyNorm n 1 q s f := rfl

private lemma discreteAtomicHardyNorm_one_eq {n : ℕ} (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyNorm n 1 q s f = (discreteAtomicHardyEPow n 1 q s f).toReal := by
  rw [discreteAtomicHardyNorm_def, discreteAtomicHardyENorm_def, div_one, ENNReal.rpow_one]

noncomputable instance instNormedAddCommGroupOne {n : ℕ} {q : ℝ≥0∞} {s : ℕ}
    [Fact (1 ≤ q)] : NormedAddCommGroup (DiscreteAtomicHardySpace n 1 q s) :=
  let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  { (inferInstance : AddCommGroup (DiscreteAtomicHardySpace n 1 q s)),
    (inferInstance : MetricSpace (DiscreteAtomicHardySpace n 1 q s)) with
    norm := norm
    dist_eq := fun x y ↦ by
      rw [dist_def, norm_one_def, discreteAtomicHardyNorm_one_eq]
      have hneg : (-x + y).toFun = -(x.toFun - y.toFun) := by ext j; simp; ring
      rw [hneg, discreteAtomicHardyEPow_neg zero_lt_one] }

/-- Homogeneity of the norm on `DiscreteAtomicHardySpace n 1 q s`. -/
theorem norm_smul_one {n : ℕ} {q : ℝ≥0∞} {s : ℕ}
    (c : ℂ) (f : DiscreteAtomicHardySpace n 1 q s) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [norm_one_def, norm_one_def, smul_toFun, discreteAtomicHardyNorm_smul zero_lt_one]

noncomputable instance instNormedSpaceOne {n : ℕ} {q : ℝ≥0∞} {s : ℕ}
    [Fact (1 ≤ q)] : NormedSpace ℂ (DiscreteAtomicHardySpace n 1 q s) where
  norm_smul_le c f := (norm_smul_one c f).le

instance instCompleteSpaceOne {n : ℕ} {q : ℝ≥0∞} {s : ℕ} [Fact (1 ≤ q)] :
    CompleteSpace (DiscreteAtomicHardySpace n 1 q s) :=
  let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  inferInstance

/-- Every `(1, q, s)`-atom has norm at most `1` in `DiscreteAtomicHardySpace n 1 q s`. -/
theorem norm_ofAtom_le_one {n : ℕ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom 1 q s Q a) :
    ‖ofAtom zero_lt_one ha‖ ≤ 1 := by
  rw [norm_one_def, coe_ofAtom, discreteAtomicHardyNorm_one_eq]
  have hle := discreteAtomicHardyEPow_single_atom zero_lt_one ha (1 : ℂ)
  rw [one_smul, eNorm_one, ENNReal.one_rpow] at hle
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Continuous linear maps out of `DiscreteAtomicHardySpace n p q s` are determined on atoms. -/
theorem ext_of_ofAtom {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] [hq : Fact (1 ≤ q)]
    {G : Type*} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {T₁ T₂ : DiscreteAtomicHardySpace n p q s →L[ℂ] G}
    (h : ∀ {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
      (ha : IsDiscretePQAtom p q s Q a), T₁ (ofAtom hp₀.out ha) = T₂ (ofAtom hp₀.out ha)) :
    T₁ = T₂ := by
  ext f
  obtain ⟨lam, Q, a, hdec⟩ := (memDiscreteAtomicHardy_iff hp₀.out.le).mp f.mem
  have ht := tendsto_sub_sum_range f.mem hdec
  have ht₁ := (T₁.continuous.tendsto f).comp ht
  have ht₂ := (T₂.continuous.tendsto f).comp ht
  dsimp only [Function.comp_def] at ht₁ ht₂
  have heq : (fun N : ℕ ↦ T₁ (∑ k ∈ Finset.range N, lam k • ofAtom hp₀.out (hdec.atom k))) =
      (fun N : ℕ ↦ T₂ (∑ k ∈ Finset.range N, lam k • ofAtom hp₀.out (hdec.atom k))) := by
    ext N; simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h (hdec.atom k)]
  rw [heq] at ht₁
  exact tendsto_nhds_unique ht₁ ht₂

end DiscreteAtomicHardySpace

end HardyOneBanach

/-! ### 2. Discrete `BMO(ℤ^n)` and `DiscreteBMOQuotient n` -/

section DiscreteBMO

/-- Discrete cube mean `(Q.card : ℂ)⁻¹ * ∑ j ∈ Q, b j` on `ℤ^n`. -/
@[expose] noncomputable def discreteCubeMean {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    (Q : Finset (Fin n → ℤ)) : ℂ :=
  (Q.card : ℂ)⁻¹ * ∑ j ∈ Q, b j

/-- Definitional equation for `discreteCubeMean`. -/
theorem discreteCubeMean_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (Q : Finset (Fin n → ℤ)) :
    discreteCubeMean b Q = (Q.card : ℂ)⁻¹ * ∑ j ∈ Q, b j := rfl

@[simp] theorem discreteCubeMean_empty {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    discreteCubeMean b ∅ = 0 := by simp [discreteCubeMean_def]

@[simp] theorem discreteCubeMean_zero {n : ℕ} (Q : Finset (Fin n → ℤ)) :
    discreteCubeMean (0 : (Fin n → ℤ) → ℂ) Q = 0 := by simp [discreteCubeMean_def]

@[simp] theorem discreteCubeMean_const {n : ℕ} (c : ℂ) {Q : Finset (Fin n → ℤ)}
    (hQ : Q.Nonempty) : discreteCubeMean (fun _ ↦ c) Q = c := by
  have hcard : (Q.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.card_pos.ne'
  rw [discreteCubeMean_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard,
    one_mul]

/-- Additivity of `discreteCubeMean` in the sequence argument. -/
theorem discreteCubeMean_add {n : ℕ} (b₁ b₂ : (Fin n → ℤ) → ℂ) (Q : Finset (Fin n → ℤ)) :
    discreteCubeMean (b₁ + b₂) Q = discreteCubeMean b₁ Q + discreteCubeMean b₂ Q := by
  simp [discreteCubeMean_def, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `discreteCubeMean`. -/
theorem discreteCubeMean_smul {n : ℕ} (c : ℂ) (b : (Fin n → ℤ) → ℂ) (Q : Finset (Fin n → ℤ)) :
    discreteCubeMean (c • b) Q = c * discreteCubeMean b Q := by
  simp [discreteCubeMean_def, ← Finset.mul_sum, mul_left_comm]

@[simp] theorem discreteCubeMean_add_const {n : ℕ} (b : (Fin n → ℤ) → ℂ) (c : ℂ)
    {Q : Finset (Fin n → ℤ)} (hQ : Q.Nonempty) :
    discreteCubeMean (fun j ↦ b j + c) Q = discreteCubeMean b Q + c := by
  rw [show (fun j ↦ b j + c) = b + fun _ ↦ c from rfl, discreteCubeMean_add,
    discreteCubeMean_const c hQ]

/-- Mean oscillation `(Q.card : ℝ)⁻¹ * ∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖` on `Q`. -/
@[expose] noncomputable def discreteCubeMeanOsc {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    (Q : Finset (Fin n → ℤ)) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖

/-- Definitional equation for `discreteCubeMeanOsc`. -/
theorem discreteCubeMeanOsc_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (Q : Finset (Fin n → ℤ)) :
    discreteCubeMeanOsc b Q = (Q.card : ℝ)⁻¹ * ∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖ := rfl

/-- Nonnegativity of `discreteCubeMeanOsc`. -/
theorem discreteCubeMeanOsc_nonneg {n : ℕ} (b : (Fin n → ℤ) → ℂ) (Q : Finset (Fin n → ℤ)) :
    0 ≤ discreteCubeMeanOsc b Q :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

@[simp] theorem discreteCubeMeanOsc_empty {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    discreteCubeMeanOsc b ∅ = 0 := by simp [discreteCubeMeanOsc_def]

@[simp] theorem discreteCubeMeanOsc_zero {n : ℕ} (Q : Finset (Fin n → ℤ)) :
    discreteCubeMeanOsc (0 : (Fin n → ℤ) → ℂ) Q = 0 := by simp [discreteCubeMeanOsc_def]

@[simp] theorem discreteCubeMeanOsc_const {n : ℕ} (c : ℂ) (Q : Finset (Fin n → ℤ)) :
    discreteCubeMeanOsc (fun _ ↦ c) Q = 0 := by
  by_cases hQ : Q.Nonempty
  · simp [discreteCubeMeanOsc_def, discreteCubeMean_const c hQ]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, discreteCubeMeanOsc_empty]

@[simp] theorem discreteCubeMeanOsc_add_const {n : ℕ} (b : (Fin n → ℤ) → ℂ) (c : ℂ)
    (Q : Finset (Fin n → ℤ)) :
    discreteCubeMeanOsc (fun j ↦ b j + c) Q = discreteCubeMeanOsc b Q := by
  by_cases hQ : Q.Nonempty
  · simp [discreteCubeMeanOsc_def, discreteCubeMean_add_const b c hQ]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ]; simp

/-- Absolute homogeneity of `discreteCubeMeanOsc`. -/
theorem discreteCubeMeanOsc_smul {n : ℕ} (c : ℂ) (b : (Fin n → ℤ) → ℂ)
    (Q : Finset (Fin n → ℤ)) :
    discreteCubeMeanOsc (c • b) Q = ‖c‖ * discreteCubeMeanOsc b Q := by
  rw [discreteCubeMeanOsc_def, discreteCubeMeanOsc_def, discreteCubeMean_smul]
  have hsum : ∑ j ∈ Q, ‖c * b j - c * discreteCubeMean b Q‖ =
      ‖c‖ * ∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, norm_mul]
  change (Q.card : ℝ)⁻¹ * ∑ j ∈ Q, ‖c * b j - c * discreteCubeMean b Q‖ = _
  rw [hsum, mul_left_comm]

@[simp] theorem discreteCubeMeanOsc_neg {n : ℕ} (b : (Fin n → ℤ) → ℂ) (Q : Finset (Fin n → ℤ)) :
    discreteCubeMeanOsc (-b) Q = discreteCubeMeanOsc b Q := by
  simpa [neg_one_smul] using discreteCubeMeanOsc_smul (-1) b Q

/-- Subadditivity of `discreteCubeMeanOsc`. -/
theorem discreteCubeMeanOsc_add_le {n : ℕ} (b₁ b₂ : (Fin n → ℤ) → ℂ)
    (Q : Finset (Fin n → ℤ)) :
    discreteCubeMeanOsc (b₁ + b₂) Q ≤ discreteCubeMeanOsc b₁ Q + discreteCubeMeanOsc b₂ Q := by
  rw [discreteCubeMeanOsc_def, discreteCubeMeanOsc_def, discreteCubeMeanOsc_def,
    discreteCubeMean_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heq : (b₁ + b₂) j - (discreteCubeMean b₁ Q + discreteCubeMean b₂ Q) =
      (b₁ j - discreteCubeMean b₁ Q) + (b₂ j - discreteCubeMean b₂ Q) := by
    simp only [Pi.add_apply]; ring
  rw [heq]; exact norm_add_le _ _

/-- Comparison of `discreteCubeMeanOsc` against the mean deviation from any constant `c`. -/
theorem discreteCubeMeanOsc_le_two_mul_sub {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    {Q : Finset (Fin n → ℤ)} (hQ : Q.Nonempty) (c : ℂ) :
    discreteCubeMeanOsc b Q ≤ 2 * ((Q.card : ℝ)⁻¹ * ∑ j ∈ Q, ‖b j - c‖) := by
  have hcard : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  have hcardC : (Q.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.card_pos.ne'
  have havg : (Q.card : ℝ) * ‖c - discreteCubeMean b Q‖ ≤ ∑ j ∈ Q, ‖b j - c‖ := by
    have hdiff : c - discreteCubeMean b Q = (Q.card : ℂ)⁻¹ * ∑ j ∈ Q, (c - b j) := by
      rw [discreteCubeMean_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hcardC, one_mul]
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc,
      mul_inv_cancel₀ hcard.ne', one_mul]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_sub_rev c (b j))
  have hsum : ∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖ ≤ 2 * ∑ j ∈ Q, ‖b j - c‖ := calc
    ∑ j ∈ Q, ‖b j - discreteCubeMean b Q‖
      ≤ ∑ j ∈ Q, (‖b j - c‖ + ‖c - discreteCubeMean b Q‖) :=
        Finset.sum_le_sum fun j _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = (∑ j ∈ Q, ‖b j - c‖) + (Q.card : ℝ) * ‖c - discreteCubeMean b Q‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ∑ j ∈ Q, ‖b j - c‖ := by linarith
  rw [discreteCubeMeanOsc_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)

/-- Extended discrete `BMO(ℤ^n)` seminorm over all discrete cubes `Q ⊂ ℤ^n`. -/
@[expose] noncomputable def discreteCubeBMOENorm {n : ℕ} (b : (Fin n → ℤ) → ℂ) : ℝ≥0∞ :=
  ⨆ (Q : Finset (Fin n → ℤ)) (_ : IsDiscreteCube Q), ENNReal.ofReal (discreteCubeMeanOsc b Q)

/-- Definitional equation for `discreteCubeBMOENorm`. -/
theorem discreteCubeBMOENorm_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    discreteCubeBMOENorm b =
      ⨆ (Q : Finset (Fin n → ℤ)) (_ : IsDiscreteCube Q),
        ENNReal.ofReal (discreteCubeMeanOsc b Q) := rfl

/-- Real-valued discrete `BMO(ℤ^n)` seminorm `(discreteCubeBMOENorm b).toReal`. -/
@[expose] noncomputable def discreteCubeBMONorm {n : ℕ} (b : (Fin n → ℤ) → ℂ) : ℝ :=
  (discreteCubeBMOENorm b).toReal

/-- Definitional equation for `discreteCubeBMONorm`. -/
theorem discreteCubeBMONorm_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    discreteCubeBMONorm b = (discreteCubeBMOENorm b).toReal := rfl

/-- Nonnegativity of `discreteCubeBMONorm`. -/
theorem discreteCubeBMONorm_nonneg {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    0 ≤ discreteCubeBMONorm b :=
  ENNReal.toReal_nonneg

/-- Membership predicate for `BMO(ℤ^n)`: `b` has finite cube mean oscillation seminorm. -/
@[expose] def MemDiscreteCubeBMO {n : ℕ} (b : (Fin n → ℤ) → ℂ) : Prop :=
  discreteCubeBMOENorm b < ⊤

/-- Characterization of `MemDiscreteCubeBMO`. -/
@[grind =] theorem memDiscreteCubeBMO_iff {n : ℕ} {b : (Fin n → ℤ) → ℂ} :
    MemDiscreteCubeBMO b ↔ discreteCubeBMOENorm b < ⊤ := Iff.rfl

/-- Cube mean oscillation is bounded by `discreteCubeBMOENorm`. -/
theorem discreteCubeMeanOsc_le_discreteCubeBMOENorm {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) :
    ENNReal.ofReal (discreteCubeMeanOsc b Q) ≤ discreteCubeBMOENorm b :=
  le_iSup₂ (f := fun Q (_ : IsDiscreteCube Q) ↦ ENNReal.ofReal (discreteCubeMeanOsc b Q)) Q hQ

/-- Cube mean oscillation of `b ∈ BMO(ℤ^n)` is bounded by `discreteCubeBMONorm b`. -/
theorem discreteCubeMeanOsc_le_discreteCubeBMONorm {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) :
    discreteCubeMeanOsc b Q ≤ discreteCubeBMONorm b := by
  have h := ENNReal.toReal_mono hb.ne (discreteCubeMeanOsc_le_discreteCubeBMOENorm hQ)
  rwa [ENNReal.toReal_ofReal (discreteCubeMeanOsc_nonneg b Q)] at h

/-- Upper bound criterion for `discreteCubeBMOENorm`. -/
theorem discreteCubeBMOENorm_le {n : ℕ} {b : (Fin n → ℤ) → ℂ} {C : ℝ≥0∞}
    (h : ∀ Q : Finset (Fin n → ℤ), IsDiscreteCube Q →
      ENNReal.ofReal (discreteCubeMeanOsc b Q) ≤ C) :
    discreteCubeBMOENorm b ≤ C := iSup₂_le h

@[simp] theorem discreteCubeBMOENorm_zero {n : ℕ} :
    discreteCubeBMOENorm (0 : (Fin n → ℤ) → ℂ) = 0 := by simp [discreteCubeBMOENorm_def]

@[simp] theorem discreteCubeBMONorm_zero {n : ℕ} :
    discreteCubeBMONorm (0 : (Fin n → ℤ) → ℂ) = 0 := by simp [discreteCubeBMONorm_def]

@[simp] theorem discreteCubeBMOENorm_const {n : ℕ} (c : ℂ) :
    discreteCubeBMOENorm (fun _ : Fin n → ℤ ↦ c) = 0 := by simp [discreteCubeBMOENorm_def]

@[simp] theorem discreteCubeBMONorm_const {n : ℕ} (c : ℂ) :
    discreteCubeBMONorm (fun _ : Fin n → ℤ ↦ c) = 0 := by simp [discreteCubeBMONorm_def]

@[simp] theorem discreteCubeBMOENorm_add_const {n : ℕ} (b : (Fin n → ℤ) → ℂ) (c : ℂ) :
    discreteCubeBMOENorm (fun j ↦ b j + c) = discreteCubeBMOENorm b := by
  simp [discreteCubeBMOENorm_def]

@[simp] theorem discreteCubeBMONorm_add_const {n : ℕ} (b : (Fin n → ℤ) → ℂ) (c : ℂ) :
    discreteCubeBMONorm (fun j ↦ b j + c) = discreteCubeBMONorm b := by
  simp [discreteCubeBMONorm_def]

@[simp] theorem discreteCubeBMOENorm_neg {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    discreteCubeBMOENorm (-b) = discreteCubeBMOENorm b := by simp [discreteCubeBMOENorm_def]

@[simp] theorem discreteCubeBMONorm_neg {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    discreteCubeBMONorm (-b) = discreteCubeBMONorm b := by simp [discreteCubeBMONorm_def]

/-- Homogeneity of `discreteCubeBMOENorm`. -/
theorem discreteCubeBMOENorm_smul {n : ℕ} (c : ℂ) (b : (Fin n → ℤ) → ℂ) :
    discreteCubeBMOENorm (c • b) = ‖c‖ₑ * discreteCubeBMOENorm b := by
  simp only [discreteCubeBMOENorm_def, discreteCubeMeanOsc_smul, ENNReal.ofReal_mul (norm_nonneg c),
    ofReal_norm, ENNReal.mul_iSup]

/-- Homogeneity of `discreteCubeBMONorm`. -/
theorem discreteCubeBMONorm_smul {n : ℕ} (c : ℂ) (b : (Fin n → ℤ) → ℂ) :
    discreteCubeBMONorm (c • b) = ‖c‖ * discreteCubeBMONorm b := by
  simp [discreteCubeBMONorm_def, discreteCubeBMOENorm_smul, ENNReal.toReal_mul, ← ofReal_norm]

/-- Subadditivity of `discreteCubeBMOENorm`. -/
theorem discreteCubeBMOENorm_add_le {n : ℕ} (b₁ b₂ : (Fin n → ℤ) → ℂ) :
    discreteCubeBMOENorm (b₁ + b₂) ≤ discreteCubeBMOENorm b₁ + discreteCubeBMOENorm b₂ := by
  refine discreteCubeBMOENorm_le fun Q hQ ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (discreteCubeMeanOsc_add_le b₁ b₂ Q)).trans
    ((ENNReal.ofReal_add (discreteCubeMeanOsc_nonneg b₁ Q)
      (discreteCubeMeanOsc_nonneg b₂ Q)).trans_le
      (add_le_add (discreteCubeMeanOsc_le_discreteCubeBMOENorm hQ)
        (discreteCubeMeanOsc_le_discreteCubeBMOENorm hQ)))

/-- Discrete cube containing both lattice points `u` and `v`. -/
@[expose] def cubeContaining {n : ℕ} (u v : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  discreteCube (fun i ↦ min (u i) (v i)) (1 + Finset.univ.sup fun i ↦ (u i - v i).natAbs)

/-- `cubeContaining u v` is a valid discrete cube. -/
theorem isDiscreteCube_cubeContaining {n : ℕ} (u v : Fin n → ℤ) :
    IsDiscreteCube (cubeContaining u v) := isDiscreteCube_discreteCube _ (Nat.le_add_right 1 _)

/-- `u` belongs to `cubeContaining u v`. -/
theorem left_mem_cubeContaining {n : ℕ} (u v : Fin n → ℤ) : u ∈ cubeContaining u v := by
  rw [cubeContaining, mem_discreteCube]; intro i
  have hle := Finset.le_sup (f := fun l ↦ (u l - v l).natAbs) (Finset.mem_univ i); omega

/-- `v` belongs to `cubeContaining u v`. -/
theorem right_mem_cubeContaining {n : ℕ} (u v : Fin n → ℤ) : v ∈ cubeContaining u v := by
  rw [cubeContaining, mem_discreteCube]; intro i
  have hle := Finset.le_sup (f := fun l ↦ (u l - v l).natAbs) (Finset.mem_univ i); omega

/-- Kernel of `discreteCubeBMOENorm`: vanishing oscillation iff constant. -/
theorem discreteCubeBMOENorm_eq_zero_iff {n : ℕ} {b : (Fin n → ℤ) → ℂ} :
    discreteCubeBMOENorm b = 0 ↔ ∃ c : ℂ, b = fun _ ↦ c := by
  constructor
  · intro hz; refine ⟨b 0, funext fun j ↦ ?_⟩
    let Q := cubeContaining (0 : Fin n → ℤ) j
    have hQ := isDiscreteCube_cubeContaining (0 : Fin n → ℤ) j
    have hle : discreteCubeMeanOsc b Q ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp (le_antisymm (hz ▸ discreteCubeMeanOsc_le_discreteCubeBMOENorm hQ)
        bot_le)
    have hosc : discreteCubeMeanOsc b Q = 0 :=
      le_antisymm hle (discreteCubeMeanOsc_nonneg b Q)
    have hsum : ∑ x ∈ Q, ‖b x - discreteCubeMean b Q‖ = 0 :=
      (mul_eq_zero.mp (discreteCubeMeanOsc_def b Q ▸ hosc)).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr hQ.card_pos.ne'))
    have hzero : ∀ x ∈ Q, b x = discreteCubeMean b Q := fun x hx ↦ sub_eq_zero.mp (norm_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp hsum x hx))
    exact (hzero j (right_mem_cubeContaining 0 j)).trans
      (hzero 0 (left_mem_cubeContaining 0 j)).symm
  · rintro ⟨c, rfl⟩; exact discreteCubeBMOENorm_const c

/-- The zero sequence belongs to `BMO(ℤ^n)`. -/
theorem memDiscreteCubeBMO_zero {n : ℕ} : MemDiscreteCubeBMO (0 : (Fin n → ℤ) → ℂ) := by
  simp [MemDiscreteCubeBMO]

/-- Every constant sequence belongs to `BMO(ℤ^n)`. -/
theorem memDiscreteCubeBMO_const {n : ℕ} (c : ℂ) :
    MemDiscreteCubeBMO (fun _ : Fin n → ℤ ↦ c) := by simp [MemDiscreteCubeBMO]

/-- Closure of `MemDiscreteCubeBMO` under addition. -/
theorem MemDiscreteCubeBMO.add {n : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteCubeBMO b₁) (h₂ : MemDiscreteCubeBMO b₂) : MemDiscreteCubeBMO (b₁ + b₂) :=
  (discreteCubeBMOENorm_add_le b₁ b₂).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)

/-- Closure of `MemDiscreteCubeBMO` under scalar multiplication. -/
theorem MemDiscreteCubeBMO.smul {n : ℕ} (c : ℂ) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) : MemDiscreteCubeBMO (c • b) := by
  rw [memDiscreteCubeBMO_iff, discreteCubeBMOENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hb

/-- Closure of `MemDiscreteCubeBMO` under negation. -/
theorem MemDiscreteCubeBMO.neg {n : ℕ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b) :
    MemDiscreteCubeBMO (-b) := by rwa [memDiscreteCubeBMO_iff, discreteCubeBMOENorm_neg]

/-- Closure of `MemDiscreteCubeBMO` under subtraction. -/
theorem MemDiscreteCubeBMO.sub {n : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteCubeBMO b₁) (h₂ : MemDiscreteCubeBMO b₂) : MemDiscreteCubeBMO (b₁ - b₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Closure of `MemDiscreteCubeBMO` under shifting by a constant. -/
theorem MemDiscreteCubeBMO.add_const {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCubeBMO b) (c : ℂ) : MemDiscreteCubeBMO (fun j ↦ b j + c) := by
  rwa [memDiscreteCubeBMO_iff, discreteCubeBMOENorm_add_const]

/-- Any bounded sequence satisfies `discreteCubeBMOENorm b ≤ 2 * ENNReal.ofReal C`. -/
theorem discreteCubeBMOENorm_le_of_bdd {n : ℕ} {b : (Fin n → ℤ) → ℂ} {C : ℝ}
    (hb : ∀ j, ‖b j‖ ≤ C) :
    discreteCubeBMOENorm b ≤ 2 * ENNReal.ofReal C := by
  refine discreteCubeBMOENorm_le fun Q hQ ↦ ?_
  have hle : discreteCubeMeanOsc b Q ≤ 2 * C := by
    refine (discreteCubeMeanOsc_le_two_mul_sub b hQ.nonempty 0).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hQ.card_pos)]
    exact (Finset.sum_le_sum fun j _ ↦ by simpa using hb j).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  calc
    ENNReal.ofReal (discreteCubeMeanOsc b Q) ≤ ENNReal.ofReal (2 * C) :=
      ENNReal.ofReal_le_ofReal hle
    _ = 2 * ENNReal.ofReal C := by rw [ENNReal.ofReal_mul zero_le_two]; norm_num

/-- 1D bridge: for `a : ℤ → ℝ`, `discreteCubeBMOENorm` of its lift to `Fin 1 → ℤ` equals
`PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm a`. -/
theorem discreteCubeBMOENorm_real_eq_discreteBMOSeminorm (a : ℤ → ℝ) :
    discreteCubeBMOENorm (fun j : Fin 1 → ℤ ↦ (a (j 0) : ℂ)) =
      PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm a := by
  let b : (Fin 1 → ℤ) → ℂ := fun j ↦ (a (j 0) : ℂ)
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hbridge : ∀ (Q : Finset (Fin 1 → ℤ)) (J : Finset ℤ),
      Q.map e.toEmbedding = J → discreteCubeMeanOsc b Q = discreteMeanOsc a J := fun Q J hQJ ↦ by
    have hcard : Q.card = J.card := by rw [← hQJ, Finset.card_map]
    by_cases hQ : Q.Nonempty
    · have hJ : J.Nonempty := let ⟨j, hj⟩ := hQ; ⟨e j, hQJ ▸ Finset.mem_map_of_mem _ hj⟩
      have hsum : ∑ j ∈ Q, b j = ((∑ k ∈ J, a k : ℝ) : ℂ) := by
        rw [← hQJ, Finset.sum_map, Complex.ofReal_sum]; rfl
      have havg : discreteCubeMean b Q = (discreteIntervalAvg a J : ℂ) := by
        rw [discreteCubeMean_def, discreteIntervalAvg_of_nonempty a hJ, hsum, ← hcard,
          Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul]
      have hsum_osc : ∑ j ∈ Q, ‖b j - (discreteIntervalAvg a J : ℂ)‖ =
          ∑ k ∈ J, |a k - discreteIntervalAvg a J| := by
        conv_rhs => rw [← hQJ, Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have h0 : e.toEmbedding j = j 0 := Subsingleton.elim (default : Fin 1) 0 ▸ rfl
          dsimp only [b]; rw [h0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hQJ]
      rw [discreteCubeMeanOsc_def, discreteMeanOsc_of_nonempty a hJ, havg, ← hcard, hsum_osc,
        div_eq_inv_mul, mul_comm]
    · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
      have hJe : J = ∅ := by rw [← hQJ, hQe, Finset.map_empty]
      simp [hQe, hJe]
  rw [PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm_eq_iSup_interval]
  refine le_antisymm ?_ ?_
  · refine discreteCubeBMOENorm_le fun Q hQ ↦ ?_
    obtain ⟨u, L, hL, rfl⟩ := (isDiscreteCube_def Q).mp hQ
    let J : Finset ℤ := Finset.Icc (u 0) (u 0 + L - 1)
    have hmap : (discreteCube u L).map e.toEmbedding = J := by
      ext k; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.funUnique_apply,
        mem_discreteCube, J, Finset.mem_Icc, e, show (default : Fin 1) = 0 from rfl]
      exact ⟨fun ⟨j, hj, hjk⟩ ↦ by have := hj 0; rw [← hjk]; omega,
        fun hk ↦ ⟨fun _ ↦ k, fun i ↦ by dsimp only; rw [Fin.eq_zero i]; omega, rfl⟩⟩
    rw [hbridge (discreteCube u L) J hmap]
    exact le_iSup₂ (f := fun J (_ : IsDiscreteInterval J) ↦ ENNReal.ofReal (discreteMeanOsc a J))
      J (isDiscreteInterval_Icc (by omega))
  · refine iSup₂_le fun J hJ ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := isDiscreteInterval_iff.mp hJ
    let L : ℕ := (v - u + 1).toNat
    have hL : 1 ≤ L := by dsimp [L]; omega
    let Q := discreteCube (fun _ : Fin 1 ↦ u) L
    have hmap : Q.map e.toEmbedding = Finset.Icc u v := by
      ext k; simp only [Q, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.funUnique_apply,
        mem_discreteCube, Finset.mem_Icc, e, show (default : Fin 1) = 0 from rfl]
      exact ⟨fun ⟨j, hj, hjk⟩ ↦ by have := hj 0; dsimp [L] at this; rw [← hjk]; omega,
        fun hk ↦ ⟨fun _ ↦ k, fun _ ↦ by dsimp [L]; omega, rfl⟩⟩
    rw [← hbridge Q (Finset.Icc u v) hmap]
    exact discreteCubeMeanOsc_le_discreteCubeBMOENorm (isDiscreteCube_discreteCube _ hL)

/-- 1D membership equivalence between `MemDiscreteCubeBMO` and
`PaperLib.Analysis.DiscreteBMO.MemDiscreteBMO`. -/
theorem memDiscreteCubeBMO_real_iff_memDiscreteBMO (a : ℤ → ℝ) :
    MemDiscreteCubeBMO (fun j : Fin 1 → ℤ ↦ (a (j 0) : ℂ)) ↔
      PaperLib.Analysis.DiscreteBMO.MemDiscreteBMO a := by
  simp [memDiscreteCubeBMO_iff, discreteCubeBMOENorm_real_eq_discreteBMOSeminorm]

/-- Seminormed space `BMO(ℤ^n)` bundled as a sequence type (carrying the seminorm topology). -/
@[ext] structure DiscreteBMOSpace (n : ℕ) where
  /-- Underlying sequence on `ℤ^n`. -/
  toFun : (Fin n → ℤ) → ℂ
  /-- Proof that `toFun` has finite discrete cube mean oscillation. -/
  mem : MemDiscreteCubeBMO toFun

namespace DiscreteBMOSpace

instance instZero (n : ℕ) : Zero (DiscreteBMOSpace n) :=
  ⟨⟨0, memDiscreteCubeBMO_zero⟩⟩

instance instAdd (n : ℕ) : Add (DiscreteBMOSpace n) :=
  ⟨fun a b ↦ ⟨a.toFun + b.toFun, a.mem.add b.mem⟩⟩

instance instNeg (n : ℕ) : Neg (DiscreteBMOSpace n) :=
  ⟨fun a ↦ ⟨-a.toFun, a.mem.neg⟩⟩

instance instSub (n : ℕ) : Sub (DiscreteBMOSpace n) :=
  ⟨fun a b ↦ ⟨a.toFun - b.toFun, a.mem.sub b.mem⟩⟩

instance instSMul (n : ℕ) : SMul ℂ (DiscreteBMOSpace n) :=
  ⟨fun c a ↦ ⟨c • a.toFun, a.mem.smul c⟩⟩

@[simp] theorem zero_toFun {n : ℕ} : (0 : DiscreteBMOSpace n).toFun = 0 := rfl

@[simp] theorem add_toFun {n : ℕ} (a b : DiscreteBMOSpace n) :
    (a + b).toFun = a.toFun + b.toFun := rfl

@[simp] theorem neg_toFun {n : ℕ} (a : DiscreteBMOSpace n) : (-a).toFun = -a.toFun := rfl

@[simp] theorem sub_toFun {n : ℕ} (a b : DiscreteBMOSpace n) :
    (a - b).toFun = a.toFun - b.toFun := rfl

@[simp] theorem smul_toFun {n : ℕ} (c : ℂ) (a : DiscreteBMOSpace n) :
    (c • a).toFun = c • a.toFun := rfl

noncomputable instance instSeminormedAddCommGroup (n : ℕ) :
    SeminormedAddCommGroup (DiscreteBMOSpace n) where
  add_assoc _ _ _ := by ext j; simp [add_assoc]
  zero_add _ := by ext j; simp
  add_zero _ := by ext j; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext j; simp
  add_comm _ _ := by ext j; simp [add_comm]
  sub_eq_add_neg _ _ := by ext j; simp [sub_eq_add_neg]
  norm b := discreteCubeBMONorm b.toFun
  dist a b := discreteCubeBMONorm (a.toFun - b.toFun)
  dist_self a := by simp
  dist_comm a b := by rw [← neg_sub b.toFun a.toFun, discreteCubeBMONorm_neg]
  dist_triangle a b c := by
    have hs : a.toFun - c.toFun = (a.toFun - b.toFun) + (b.toFun - c.toFun) := by ext j; simp
    rw [hs, discreteCubeBMONorm_def, discreteCubeBMONorm_def, discreteCubeBMONorm_def]
    have ha := (a.mem.sub b.mem).ne; have hb := (b.mem.sub c.mem).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩)
      (discreteCubeBMOENorm_add_le _ _)).trans_eq (ENNReal.toReal_add ha hb)
  dist_eq a b := by
    change discreteCubeBMONorm (a.toFun - b.toFun) = discreteCubeBMONorm (-a.toFun + b.toFun)
    rw [← neg_sub b.toFun a.toFun, discreteCubeBMONorm_neg, sub_eq_add_neg, add_comm]

/-- Definitional equation for the seminorm on `DiscreteBMOSpace n`. -/
theorem norm_def {n : ℕ} (b : DiscreteBMOSpace n) :
    ‖b‖ = discreteCubeBMONorm b.toFun := rfl

instance instModule (n : ℕ) : Module ℂ (DiscreteBMOSpace n) where
  one_smul _ := by ext j; simp
  mul_smul _ _ _ := by ext j; simp [mul_assoc]
  smul_zero _ := by ext j; simp
  smul_add _ _ _ := by ext j; simp [mul_add]
  add_smul _ _ _ := by ext j; simp [add_mul]
  zero_smul _ := by ext j; simp

noncomputable instance instNormedSpace (n : ℕ) : NormedSpace ℂ (DiscreteBMOSpace n) where
  norm_smul_le c b := by rw [norm_def, norm_def, smul_toFun, discreteCubeBMONorm_smul]

end DiscreteBMOSpace

/-- The `ℂ`-submodule of constant sequences inside `DiscreteBMOSpace n`. -/
@[expose] noncomputable def constBMOSubmodule (n : ℕ) : Submodule ℂ (DiscreteBMOSpace n) where
  carrier := {b | ∃ c : ℂ, b.toFun = fun _ ↦ c}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro ⟨b₁, _⟩ ⟨b₂, _⟩ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, rfl⟩
  smul_mem' c := by rintro ⟨b, _⟩ ⟨d, rfl⟩; exact ⟨c * d, rfl⟩

/-- Membership characterization for `constBMOSubmodule n`. -/
theorem mem_constBMOSubmodule_iff {n : ℕ} {b : DiscreteBMOSpace n} :
    b ∈ constBMOSubmodule n ↔ ∃ c : ℂ, b.toFun = fun _ ↦ c := Iff.rfl

instance instIsClosedConstBMOSubmodule (n : ℕ) :
    IsClosed (constBMOSubmodule n : Set (DiscreteBMOSpace n)) := by
  have heq : (constBMOSubmodule n : Set (DiscreteBMOSpace n)) = norm ⁻¹' {0} := by
    ext b
    simp only [SetLike.mem_coe, mem_constBMOSubmodule_iff, Set.mem_preimage, Set.mem_singleton_iff,
      DiscreteBMOSpace.norm_def, discreteCubeBMONorm_def, ← discreteCubeBMOENorm_eq_zero_iff,
      ENNReal.toReal_eq_zero_iff]
    exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right b.mem.ne⟩
  rw [heq]; exact isClosed_singleton.preimage continuous_norm

/-- The quotient Banach space `BMO(ℤ^n) / ℂ` of `BMO` sequences modulo constants. -/
abbrev DiscreteBMOQuotient (n : ℕ) : Type :=
  DiscreteBMOSpace n ⧸ constBMOSubmodule n

namespace DiscreteBMOQuotient

/-- Quotient map from `MemDiscreteCubeBMO` to `DiscreteBMOQuotient`. -/
@[expose] noncomputable def mk {n : ℕ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b) :
    DiscreteBMOQuotient n := Submodule.Quotient.mk ⟨b, hb⟩

/-- Induction principle on `DiscreteBMOQuotient n` via `MemDiscreteCubeBMO` representatives. -/
theorem induction_on {n : ℕ} {P : DiscreteBMOQuotient n → Prop}
    (h : ∀ (b : (Fin n → ℤ) → ℂ) (hb : MemDiscreteCubeBMO b), P (mk hb)) :
    ∀ q : DiscreteBMOQuotient n, P q := fun q ↦ Quotient.inductionOn' q fun b ↦ h b.toFun b.mem

@[simp] theorem mk_zero {n : ℕ} : mk (n := n) memDiscreteCubeBMO_zero = 0 := rfl

/-- Compatibility of `DiscreteBMOQuotient.mk` with addition. -/
theorem mk_add {n : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ} (h₁ : MemDiscreteCubeBMO b₁)
    (h₂ : MemDiscreteCubeBMO b₂) : mk (h₁.add h₂) = mk h₁ + mk h₂ := rfl

/-- Compatibility of `DiscreteBMOQuotient.mk` with negation. -/
theorem mk_neg {n : ℕ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b) :
    mk hb.neg = -mk hb := rfl

/-- Compatibility of `DiscreteBMOQuotient.mk` with subtraction. -/
theorem mk_sub {n : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ} (h₁ : MemDiscreteCubeBMO b₁)
    (h₂ : MemDiscreteCubeBMO b₂) : mk (h₁.sub h₂) = mk h₁ - mk h₂ := rfl

/-- Compatibility of `DiscreteBMOQuotient.mk` with scalar multiplication. -/
theorem mk_smul {n : ℕ} (c : ℂ) {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b) :
    mk (hb.smul c) = c • mk hb := rfl

/-- Constant sequences represent the zero class in `DiscreteBMOQuotient n`. -/
theorem mk_const {n : ℕ} (c : ℂ) : mk (memDiscreteCubeBMO_const (n := n) c) = 0 := by
  rw [mk, Submodule.Quotient.mk_eq_zero, mem_constBMOSubmodule_iff]; exact ⟨c, rfl⟩

/-- A `BMO(ℤ^n)` class vanishes in the quotient iff its representative is constant. -/
theorem mk_eq_zero_iff {n : ℕ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b) :
    mk hb = 0 ↔ ∃ c : ℂ, b = fun _ ↦ c := by
  rw [mk, Submodule.Quotient.mk_eq_zero, mem_constBMOSubmodule_iff]

/-- Equality of quotient classes in `DiscreteBMOQuotient n` iff difference is constant. -/
theorem mk_eq_mk_iff {n : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ} (h₁ : MemDiscreteCubeBMO b₁)
    (h₂ : MemDiscreteCubeBMO b₂) : mk h₁ = mk h₂ ↔ ∃ c : ℂ, b₁ - b₂ = fun _ ↦ c := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]

@[simp] theorem norm_mk {n : ℕ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b) :
    ‖mk hb‖ = discreteCubeBMONorm b := by
  refine le_antisymm (Submodule.Quotient.norm_mk_le _ _) ?_
  change discreteCubeBMONorm b ≤ ‖((⟨b, hb⟩ : DiscreteBMOSpace n) :
    DiscreteBMOSpace n ⧸ (constBMOSubmodule n).toAddSubgroup)‖
  rw [QuotientAddGroup.le_norm_iff]
  intro m hm
  have hrel : m - ⟨b, hb⟩ ∈ constBMOSubmodule n := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    exact sub_eq_zero.mpr hm
  obtain ⟨c, hc⟩ := mem_constBMOSubmodule_iff.mp hrel
  have heq : m.toFun = fun j ↦ b j + c := funext fun j ↦ by
    have hj := congrFun hc j
    simp only [DiscreteBMOSpace.sub_toFun, Pi.sub_apply] at hj
    linear_combination hj
  rw [DiscreteBMOSpace.norm_def, heq, discreteCubeBMONorm_add_const]

/-- Canonical origin-vanishing representative of a class in `DiscreteBMOQuotient n`. -/
@[expose] noncomputable def repZeroBMO (n : ℕ) :
    DiscreteBMOQuotient n →ₗ[ℂ] ((Fin n → ℤ) → ℂ) where
  toFun q := Quotient.liftOn' q (fun b j ↦ b.toFun j - b.toFun 0) (fun b₁ b₂ h ↦ by
    obtain ⟨c, hc⟩ := mem_constBMOSubmodule_iff.mp ((Submodule.quotientRel_def _).mp h)
    ext j; have hj := congrFun hc j; have h0 := congrFun hc 0
    simp only [DiscreteBMOSpace.sub_toFun, Pi.sub_apply] at hj h0; linear_combination hj - h0)
  map_add' p q := by
    induction p using induction_on with | h b₁ h₁ => induction q using induction_on with
    | h b₂ h₂ =>
      ext j
      change (b₁ j + b₂ j) - (b₁ 0 + b₂ 0) = (b₁ j - b₁ 0) + (b₂ j - b₂ 0)
      ring
  map_smul' c p := by
    induction p using induction_on with
    | h b hb =>
      ext j
      rw [RingHom.id_apply]
      change (c * b j) - (c * b 0) = c * (b j - b 0)
      ring

@[simp] theorem repZeroBMO_mk {n : ℕ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCubeBMO b)
    (j : Fin n → ℤ) : repZeroBMO n (mk hb) j = b j - b 0 := rfl

/-- The origin-vanishing representative `repZeroBMO n q` belongs to `BMO(ℤ^n)`. -/
theorem memDiscreteCubeBMO_repZeroBMO {n : ℕ} (q : DiscreteBMOQuotient n) :
    MemDiscreteCubeBMO (repZeroBMO n q) := by
  induction q using induction_on with
  | h b hb =>
    have heq : repZeroBMO n (mk hb) = fun j ↦ b j + (-b 0) :=
      funext fun j ↦ by rw [repZeroBMO_mk]; ring
    rw [heq]
    exact hb.add_const (-b 0)

@[simp] theorem mk_repZeroBMO {n : ℕ} (q : DiscreteBMOQuotient n) :
    mk (memDiscreteCubeBMO_repZeroBMO q) = q := by
  induction q using induction_on with
  | h b hb => rw [mk_eq_mk_iff]; exact ⟨-b 0, funext fun j ↦ by simp [repZeroBMO_mk]⟩

/-- Pointwise norm estimate for the origin-vanishing representative `repZeroBMO n q`. -/
theorem norm_repZeroBMO_apply_le {n : ℕ} (q : DiscreteBMOQuotient n) (j : Fin n → ℤ) :
    ‖repZeroBMO n q j‖ ≤ ((cubeContaining (0 : Fin n → ℤ) j).card : ℝ) * ‖q‖ := by
  induction q using induction_on with
  | h b hb =>
    by_cases hj0 : j = 0
    · subst hj0; rw [repZeroBMO_mk, sub_self, norm_zero]; positivity
    · let Q := cubeContaining (0 : Fin n → ℤ) j
      have hQ := isDiscreteCube_cubeContaining (0 : Fin n → ℤ) j
      have hle1 : ‖b j - b 0‖ ≤ ‖b j - discreteCubeMean b Q‖ + ‖b 0 - discreteCubeMean b Q‖ := by
        have heq : b j - b 0 = (b j - discreteCubeMean b Q) - (b 0 - discreteCubeMean b Q) := by
          ring
        rw [heq]; exact norm_sub_le _ _
      have hsum_le : ‖b j - discreteCubeMean b Q‖ + ‖b 0 - discreteCubeMean b Q‖ ≤
          ∑ x ∈ Q, ‖b x - discreteCubeMean b Q‖ := by
        rw [← Finset.add_sum_erase Q _ (right_mem_cubeContaining 0 j),
          ← Finset.add_sum_erase (Q.erase j) _ (Finset.mem_erase.mpr
            ⟨Ne.symm hj0, left_mem_cubeContaining 0 j⟩)]
        linarith [Finset.sum_nonneg (s := (Q.erase j).erase 0)
          fun x _ ↦ norm_nonneg (b x - discreteCubeMean b Q)]
      have hosc : ∑ x ∈ Q, ‖b x - discreteCubeMean b Q‖ =
          (Q.card : ℝ) * discreteCubeMeanOsc b Q := by
        rw [discreteCubeMeanOsc_def, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hQ.card_pos.ne'), one_mul]
      rw [repZeroBMO_mk, norm_mk]
      exact (hle1.trans (hsum_le.trans_eq hosc)).trans (mul_le_mul_of_nonneg_left
        (discreteCubeMeanOsc_le_discreteCubeBMONorm hb hQ) (Nat.cast_nonneg _))

end DiscreteBMOQuotient

private lemma tendsto_finset_sum {ι α β : Type*} {l : Filter α} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

instance instCompleteSpaceDiscreteBMOSpace (n : ℕ) : CompleteSpace (DiscreteBMOSpace n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let rep : ℕ → (Fin n → ℤ) → ℂ :=
    fun m ↦ DiscreteBMOQuotient.repZeroBMO n (Submodule.Quotient.mk (u m))
  have hpt : ∀ j : Fin n → ℤ, CauchySeq fun m : ℕ ↦ rep m j := fun j ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let K : ℝ := (cubeContaining (0 : Fin n → ℤ) j).card
    have hK : 0 < K := by
      dsimp only [K]; exact_mod_cast (isDiscreteCube_cubeContaining (0 : Fin n → ℤ) j).card_pos
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / K) (div_pos hε hK)
    refine ⟨N, fun m hm r hr ↦ ?_⟩
    have hmk : (Submodule.Quotient.mk (u m) - Submodule.Quotient.mk (u r) :
        DiscreteBMOQuotient n) = DiscreteBMOQuotient.mk (u m - u r).mem := rfl
    rw [Complex.dist_eq, show rep m j - rep r j =
        DiscreteBMOQuotient.repZeroBMO n
          (Submodule.Quotient.mk (u m) - Submodule.Quotient.mk (u r)) j
        from by simp [rep, map_sub]]
    calc
      ‖DiscreteBMOQuotient.repZeroBMO n
          (Submodule.Quotient.mk (u m) - Submodule.Quotient.mk (u r)) j‖
        ≤ K * ‖Submodule.Quotient.mk (u m) - Submodule.Quotient.mk (u r)‖ :=
          DiscreteBMOQuotient.norm_repZeroBMO_apply_le _ j
      _ = K * dist (u m) (u r) := by rw [hmk, DiscreteBMOQuotient.norm_mk]; rfl
      _ < K * (ε / K) := mul_lt_mul_of_pos_left (hN m hm r hr) hK
      _ = ε := mul_div_cancel₀ _ hK.ne'
  choose bLim hbLim using fun j ↦ cauchySeq_tendsto_of_complete (hpt j)
  have hosc_bound : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ Q : Finset (Fin n → ℤ),
      IsDiscreteCube Q → discreteCubeMeanOsc (rep m - bLim) Q ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm Q hQ ↦ ?_⟩
    have hosc_r : ∀ r ≥ N, discreteCubeMeanOsc (rep m - rep r) Q ≤ ε := fun r hr ↦ by
      have hrp : rep m - rep r = DiscreteBMOQuotient.repZeroBMO n
          (DiscreteBMOQuotient.mk (u m - u r).mem) := by
        dsimp only [rep]
        rw [← map_sub, ← Submodule.Quotient.mk_sub]
        rfl
      rw [hrp]
      refine (discreteCubeMeanOsc_le_discreteCubeBMONorm
        (DiscreteBMOQuotient.memDiscreteCubeBMO_repZeroBMO _) hQ).trans ?_
      have h1 := DiscreteBMOQuotient.norm_mk (DiscreteBMOQuotient.memDiscreteCubeBMO_repZeroBMO
        (DiscreteBMOQuotient.mk (u m - u r).mem))
      rw [DiscreteBMOQuotient.mk_repZeroBMO, DiscreteBMOQuotient.norm_mk] at h1
      change discreteCubeBMONorm _ ≤ ε
      rw [← h1]
      exact (hN m hm r hr).le
    have ht_mean : Tendsto (fun r ↦ discreteCubeMean (rep m - rep r) Q)
        atTop (𝓝 (discreteCubeMean (rep m - bLim) Q)) := by
      simp only [discreteCubeMean_def]
      exact tendsto_const_nhds.mul
        (tendsto_finset_sum Q fun j _ ↦ tendsto_const_nhds.sub (hbLim j))
    have ht_osc : Tendsto (fun r ↦ discreteCubeMeanOsc (rep m - rep r) Q)
        atTop (𝓝 (discreteCubeMeanOsc (rep m - bLim) Q)) := by
      simp only [discreteCubeMeanOsc_def]
      exact tendsto_const_nhds.mul (tendsto_finset_sum Q fun j _ ↦
        ((tendsto_const_nhds.sub (hbLim j)).sub ht_mean).norm)
    exact le_of_tendsto ht_osc (eventually_atTop.mpr ⟨N, hosc_r⟩)
  obtain ⟨N₁, hN₁⟩ := hosc_bound 1 zero_lt_one
  have hbLim_mem : MemDiscreteCubeBMO bLim := by
    have hdiff : MemDiscreteCubeBMO (rep N₁ - bLim) :=
      (discreteCubeBMOENorm_le fun Q hQ ↦ ENNReal.ofReal_le_ofReal (hN₁ N₁ le_rfl Q hQ)).trans_lt
        ENNReal.ofReal_lt_top
    have heq : bLim = rep N₁ - (rep N₁ - bLim) := by ext j; simp
    rw [heq]; exact (DiscreteBMOQuotient.memDiscreteCubeBMO_repZeroBMO _).sub hdiff
  refine ⟨⟨bLim, hbLim_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hosc_bound (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hsub_eq : (u m).toFun - bLim = (fun _ ↦ (u m).toFun 0) + (rep m - bLim) := by
    ext j; change (u m).toFun j - bLim j =
      (u m).toFun 0 + (((u m).toFun j - (u m).toFun 0) - bLim j)
    ring
  change discreteCubeBMONorm ((u m).toFun - bLim) < ε
  rw [hsub_eq, discreteCubeBMONorm_def]
  have hle : discreteCubeBMOENorm ((fun _ ↦ (u m).toFun 0) + (rep m - bLim)) ≤
      ENNReal.ofReal (ε / 2) :=
    (discreteCubeBMOENorm_add_le _ _).trans (by
      rw [discreteCubeBMOENorm_const, zero_add]
      exact discreteCubeBMOENorm_le fun Q hQ ↦ ENNReal.ofReal_le_ofReal (hN m hm Q hQ))
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at htr; linarith

example : ∃ b : DiscreteBMOSpace 1, DiscreteBMOQuotient.mk b.mem ≠ 0 := by
  have hb : MemDiscreteCubeBMO (Pi.single (M := fun _ : Fin 1 → ℤ ↦ ℂ) 0 1) := by
    rw [memDiscreteCubeBMO_iff]
    refine (discreteCubeBMOENorm_le_of_bdd (C := 1) fun j ↦ ?_).trans_lt (by norm_num)
    by_cases hj : j = 0 <;> simp [hj]
  refine ⟨⟨_, hb⟩, fun h0 ↦ ?_⟩
  obtain ⟨c, hc⟩ := (DiscreteBMOQuotient.mk_eq_zero_iff hb).mp h0
  have h0eq := congrFun hc 0
  have h1eq := congrFun hc (fun _ ↦ 1)
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0eq h1eq
  exact one_ne_zero (h0eq.trans h1eq.symm)

example : ¬ MemDiscreteCubeBMO (fun j : Fin 1 → ℤ ↦ (j 0 : ℂ)) := by
  simpa using (memDiscreteCubeBMO_real_iff_memDiscreteBMO (fun k : ℤ ↦ (k : ℝ))).not.mpr
    PaperLib.Analysis.DiscreteBMO.not_memDiscreteBMO_id

end DiscreteBMO

/-! ### 3. Generic Atom-Span Extension and Decomposition Infimum Machinery (`0 < p ≤ 1`) -/

section AtomSpanExtension

/-- Submodule of finite `ℂ`-linear combinations of `(p, q, s)`-atoms in
`DiscreteAtomicHardySpace n p q s`. -/
@[expose] noncomputable def atomSpan (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) [hp₀ : Fact (0 < p)] :
    Submodule ℂ (DiscreteAtomicHardySpace n p q s) :=
  Submodule.span ℂ
    {f | ∃ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (ha : IsDiscretePQAtom p q s Q a),
      f = DiscreteAtomicHardySpace.ofAtom hp₀.out ha}

/-- Every embedded `(p, q, s)`-atom lies in `atomSpan n p q s`. -/
theorem ofAtom_mem_atomSpan {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} [hp₀ : Fact (0 < p)]
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    DiscreteAtomicHardySpace.ofAtom hp₀.out ha ∈ atomSpan n p q s :=
  Submodule.subset_span ⟨Q, a, ha, rfl⟩

/-- `atomSpan n p q s` is dense in `DiscreteAtomicHardySpace n p q s`. -/
theorem dense_atomSpan {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    [hp₀ : Fact (0 < p)] [Fact (p ≤ 1)] [Fact (1 ≤ q)] :
    Dense (atomSpan n p q s : Set (DiscreteAtomicHardySpace n p q s)) := by
  intro f; rw [mem_closure_iff_seq_limit]
  obtain ⟨lam, Q, a, hdec⟩ := (memDiscreteAtomicHardy_iff hp₀.out.le).mp f.mem
  refine ⟨fun N ↦ ∑ k ∈ Finset.range N,
      lam k • DiscreteAtomicHardySpace.ofAtom hp₀.out (hdec.atom k),
    fun N ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (ofAtom_mem_atomSpan (hdec.atom k)),
    DiscreteAtomicHardySpace.tendsto_sub_sum_range f.mem hdec⟩

/-- Every element of `atomSpan n p q s` has finite lattice support. -/
theorem finite_support_of_mem_atomSpan {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} [Fact (0 < p)]
    {g : DiscreteAtomicHardySpace n p q s} (hg : g ∈ atomSpan n p q s) :
    ∃ F : Finset (Fin n → ℤ), ∀ j ∉ F, g.toFun j = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨Q, a, ha, rfl⟩; exact ⟨Q, ha.eq_zero_of_notMem⟩
  | zero => exact ⟨∅, fun _ _ ↦ rfl⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨Fx, hFx⟩; rcases ihy with ⟨Fy, hFy⟩
    exact ⟨Fx ∪ Fy, fun j hj ↦ by
      rw [Finset.mem_union, not_or] at hj; simp [hFx j hj.1, hFy j hj.2]⟩
  | smul c x _ ihx => rcases ihx with ⟨Fx, hFx⟩; exact ⟨Fx, fun j hj ↦ by simp [hFx j hj]⟩

/-- Direct pairing `∑' j, b j * g.toFun j` on elements `g ∈ atomSpan n p ∞ s`. -/
@[expose] noncomputable def atomSpanPairingAux {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    {p : ℝ} {s : ℕ} (g : DiscreteAtomicHardySpace n p ∞ s) : ℂ :=
  ∑' j : Fin n → ℤ, b j * g.toFun j

/-- Definitional equation for `atomSpanPairingAux`. -/
theorem atomSpanPairingAux_def {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    {p : ℝ} {s : ℕ} (g : DiscreteAtomicHardySpace n p ∞ s) :
    atomSpanPairingAux b g = ∑' j : Fin n → ℤ, b j * g.toFun j := rfl

/-- Additivity of `atomSpanPairingAux b` on `atomSpan n p ∞ s`. -/
theorem atomSpanPairingAux_add {n : ℕ} (b : (Fin n → ℤ) → ℂ) {p : ℝ} {s : ℕ}
    [Fact (0 < p)] {g₁ g₂ : DiscreteAtomicHardySpace n p ∞ s}
    (hg₁ : g₁ ∈ atomSpan n p ∞ s) (hg₂ : g₂ ∈ atomSpan n p ∞ s) :
    atomSpanPairingAux b (g₁ + g₂) = atomSpanPairingAux b g₁ + atomSpanPairingAux b g₂ := by
  obtain ⟨F₁, hF₁⟩ := finite_support_of_mem_atomSpan hg₁
  obtain ⟨F₂, hF₂⟩ := finite_support_of_mem_atomSpan hg₂
  have hs₁ : Summable fun j ↦ b j * g₁.toFun j :=
    summable_of_ne_finset_zero (s := F₁) fun j hj ↦ by simp [hF₁ j hj]
  have hs₂ : Summable fun j ↦ b j * g₂.toFun j :=
    summable_of_ne_finset_zero (s := F₂) fun j hj ↦ by simp [hF₂ j hj]
  simp only [atomSpanPairingAux_def, DiscreteAtomicHardySpace.add_toFun, Pi.add_apply, mul_add]
  exact hs₁.tsum_add hs₂

/-- Scalar homogeneity of `atomSpanPairingAux b`. -/
theorem atomSpanPairingAux_smul {n : ℕ} (b : (Fin n → ℤ) → ℂ) {p : ℝ} {s : ℕ}
    [Fact (0 < p)] (c : ℂ) (g : DiscreteAtomicHardySpace n p ∞ s) :
    atomSpanPairingAux b (c • g) = c * atomSpanPairingAux b g := by
  simp only [atomSpanPairingAux_def, DiscreteAtomicHardySpace.smul_toFun, Pi.smul_apply,
    smul_eq_mul, mul_left_comm _ c, tsum_mul_left]

/-- Uniform continuity of `atomSpanPairingAux b` on `atomSpan n p ∞ s` under quasinorm bound. -/
theorem uniformContinuous_atomSpanPairingAux {n : ℕ} {p : ℝ} {s : ℕ}
    [hp₀ : Fact (0 < p)] [Fact (p ≤ 1)] (b : (Fin n → ℤ) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ g ∈ atomSpan n p ∞ s,
      ‖atomSpanPairingAux b g‖ ≤ K * discreteAtomicHardyNorm n p ∞ s g.toFun) :
    UniformContinuous (fun g : atomSpan n p ∞ s ↦ atomSpanPairingAux b g.1) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  let C : ℝ := K + 1; have hC : 0 < C := by positivity
  refine ⟨(ε / C) ^ p, Real.rpow_pos_of_pos (div_pos hε hC) p, fun g₁ g₂ hdist ↦ ?_⟩
  have hsub : (g₁.1 - g₂.1) ∈ atomSpan n p ∞ s := Submodule.sub_mem _ g₁.2 g₂.2
  have hdiff : atomSpanPairingAux b g₁.1 - atomSpanPairingAux b g₂.1 =
      atomSpanPairingAux b (g₁.1 - g₂.1) := by
    have h1 := atomSpanPairingAux_add b hsub g₂.2; rw [sub_add_cancel] at h1
    exact (eq_sub_of_add_eq h1.symm).symm
  have hnorm_lt : discreteAtomicHardyNorm n p ∞ s (g₁.1 - g₂.1).toFun < ε / C := by
    have hd : (discreteAtomicHardyEPow n p ∞ s (g₁.1.toFun - g₂.1.toFun)).toReal < (ε / C) ^ p := by
      simpa [Subtype.dist_eq, DiscreteAtomicHardySpace.dist_def] using hdist
    have hpow : discreteAtomicHardyNorm n p ∞ s (g₁.1 - g₂.1).toFun ^ p =
        (discreteAtomicHardyEPow n p ∞ s (g₁.1.toFun - g₂.1.toFun)).toReal := by
      rw [discreteAtomicHardyNorm_def, discreteAtomicHardyENorm_def, ← ENNReal.toReal_rpow,
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp₀.out.ne', Real.rpow_one]
      rfl
    rw [← hpow] at hd
    by_contra hge; push Not at hge
    linarith [Real.rpow_le_rpow (div_pos hε hC).le hge hp₀.out.le]
  rw [Complex.dist_eq, hdiff]
  calc
    ‖atomSpanPairingAux b (g₁.1 - g₂.1)‖
      ≤ K * discreteAtomicHardyNorm n p ∞ s (g₁.1 - g₂.1).toFun := hbound _ hsub
    _ ≤ C * discreteAtomicHardyNorm n p ∞ s (g₁.1 - g₂.1).toFun :=
        mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hnorm_lt hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

/-- Continuous linear extension of `atomSpanPairingAux b` from the dense subspace
`atomSpan n p ∞ s` to `DiscreteAtomicHardySpace n p ∞ s`. -/
noncomputable def extendAtomSpanFunctional {n : ℕ} {p : ℝ} {s : ℕ}
    [hp₀ : Fact (0 < p)] [Fact (p ≤ 1)] (b : (Fin n → ℤ) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ g ∈ atomSpan n p ∞ s,
      ‖atomSpanPairingAux b g‖ ≤ K * discreteAtomicHardyNorm n p ∞ s g.toFun) :
    DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ :=
  let S : Set (DiscreteAtomicHardySpace n p ∞ s) := atomSpan n p ∞ s
  have hS : Dense S := dense_atomSpan
  let f₀ : S → ℂ := fun g ↦ atomSpanPairingAux b g.1
  have hf₀_uc : UniformContinuous f₀ := uniformContinuous_atomSpanPairingAux b hK hbound
  have hext_cont : Continuous (hS.extend f₀) := (hS.uniformContinuous_extend hf₀_uc).continuous
  have hext_eq : ∀ g ∈ atomSpan n p ∞ s, hS.extend f₀ g = atomSpanPairingAux b g := fun g hg ↦ by
    simpa [f₀] using hS.extend_eq hf₀_uc.continuous ⟨g, hg⟩
  { toFun := hS.extend f₀
    map_add' := fun x y ↦ by
      have hclose : Set.EqOn (fun p : DiscreteAtomicHardySpace n p ∞ s ×
            DiscreteAtomicHardySpace n p ∞ s ↦ hS.extend f₀ (p.1 + p.2))
          (fun p ↦ hS.extend f₀ p.1 + hS.extend f₀ p.2) Set.univ := by
        have heq_on : Set.EqOn (fun p : DiscreteAtomicHardySpace n p ∞ s ×
              DiscreteAtomicHardySpace n p ∞ s ↦ hS.extend f₀ (p.1 + p.2))
            (fun p ↦ hS.extend f₀ p.1 + hS.extend f₀ p.2) (S ×ˢ S) := by
          rintro ⟨g₁, g₂⟩ ⟨hg₁, hg₂⟩; dsimp only
          rw [hext_eq _ (Submodule.add_mem _ hg₁ hg₂), hext_eq g₁ hg₁, hext_eq g₂ hg₂]
          exact atomSpanPairingAux_add b hg₁ hg₂
        rw [← (hS.prod hS).closure_eq]
        exact heq_on.closure (hext_cont.comp continuous_add)
          ((hext_cont.comp continuous_fst).add (hext_cont.comp continuous_snd))
      exact hclose (Set.mem_univ (x, y))
    map_smul' := fun c x ↦ by
      have hclose : Set.EqOn (fun q : DiscreteAtomicHardySpace n p ∞ s ↦ hS.extend f₀ (c • q))
          (fun q ↦ c * hS.extend f₀ q) Set.univ := by
        have heq_on : Set.EqOn (fun q : DiscreteAtomicHardySpace n p ∞ s ↦ hS.extend f₀ (c • q))
            (fun q ↦ c * hS.extend f₀ q) S := fun g hg ↦ by
          dsimp only; rw [hext_eq _ (Submodule.smul_mem _ c hg), hext_eq g hg]
          exact atomSpanPairingAux_smul b c g
        rw [← hS.closure_eq]
        exact heq_on.closure (hext_cont.comp (continuous_const_smul c))
          (continuous_const.mul hext_cont)
      exact hclose (Set.mem_univ x)
    cont := hext_cont }

/-- `extendAtomSpanFunctional` restricts to `atomSpanPairingAux b` on `atomSpan n p ∞ s`. -/
theorem extendAtomSpanFunctional_apply_of_mem {n : ℕ} {p : ℝ} {s : ℕ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] (b : (Fin n → ℤ) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ g ∈ atomSpan n p ∞ s,
      ‖atomSpanPairingAux b g‖ ≤ K * discreteAtomicHardyNorm n p ∞ s g.toFun)
    {g : DiscreteAtomicHardySpace n p ∞ s} (hg : g ∈ atomSpan n p ∞ s) :
    extendAtomSpanFunctional b hK hbound g = atomSpanPairingAux b g := by
  rw [extendAtomSpanFunctional]
  exact (dense_atomSpan :
      Dense (atomSpan n p ∞ s : Set (DiscreteAtomicHardySpace n p ∞ s))).extend_eq
    (uniformContinuous_atomSpanPairingAux b hK hbound).continuous ⟨g, hg⟩

/-- Evaluation of `extendAtomSpanFunctional` on a single `(p, ∞, s)`-atom. -/
theorem extendAtomSpanFunctional_ofAtom {n : ℕ} {p : ℝ} {s : ℕ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] (b : (Fin n → ℤ) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ g ∈ atomSpan n p ∞ s,
      ‖atomSpanPairingAux b g‖ ≤ K * discreteAtomicHardyNorm n p ∞ s g.toFun)
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a) :
    extendAtomSpanFunctional b hK hbound (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) =
      ∑ j ∈ Q, b j * a j := by
  rw [extendAtomSpanFunctional_apply_of_mem b hK hbound (ofAtom_mem_atomSpan ha),
    atomSpanPairingAux_def, DiscreteAtomicHardySpace.coe_ofAtom]
  exact tsum_eq_sum fun j hj ↦ by simp [ha.eq_zero_of_notMem j hj]

/-- Atomic decomposition series bound in terms of `(∑' k, ‖lam k‖ ^ p) ^ p⁻¹`. -/
theorem norm_tsum_hasSum_decomp_le {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ}
    {b : (Fin n → ℤ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ),
      IsDiscretePQAtom p ∞ s Q a → ‖∑ j ∈ Q, b j * a j‖ ≤ M)
    {f : (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ} {Q : ℕ → Finset (Fin n → ℤ)}
    {a : ℕ → (Fin n → ℤ) → ℂ}
    (hdec : IsDiscreteAtomicDecomp p ∞ s f lam Q a) {val : ℂ}
    (hval : HasSum (fun k : ℕ ↦ lam k * ∑ j ∈ Q k, b j * a k j) val) :
    ‖val‖ ≤ M * (∑' k : ℕ, ‖lam k‖ ^ p) ^ p⁻¹ := by
  have hs_norm : Summable fun k : ℕ ↦ ‖lam k * ∑ j ∈ Q k, b j * a k j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpair _ _ (hdec.atom k)) (norm_nonneg _))
      ((hdec.summable_lam hp₀ hp₁).mul_right M)
  have hsum_lam_le : ∑' k : ℕ, ‖lam k‖ ≤ (∑' k : ℕ, ‖lam k‖ ^ p) ^ p⁻¹ := by
    have hlq := ENNReal.Lq_le_Lp_tsum (fun k ↦ ‖lam k‖ₑ) hp₀ hp₁
    simp only [ENNReal.rpow_one, one_div_one] at hlq
    have he1 : (∑' k : ℕ, ‖lam k‖ₑ) = ENNReal.ofReal (∑' k : ℕ, ‖lam k‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hdec.summable_lam hp₀ hp₁)]
      exact tsum_congr fun k ↦ (ofReal_norm _).symm
    have he2 : (∑' k : ℕ, ‖lam k‖ₑ ^ p) ^ (1 / p) =
        ENNReal.ofReal ((∑' k : ℕ, ‖lam k‖ ^ p) ^ p⁻¹) := by
      rw [one_div, ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg
          (norm_nonneg _) _) (inv_nonneg.mpr hp₀.le),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hdec.summable_rpow]
      congr 1; exact tsum_congr fun k ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
    rw [he1, he2] at hlq
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (tsum_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _)).mp hlq
  calc
    ‖val‖ = ‖∑' k : ℕ, lam k * ∑ j ∈ Q k, b j * a k j‖ := by rw [hval.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖lam k * ∑ j ∈ Q k, b j * a k j‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, ‖lam k‖ * M := Summable.tsum_le_tsum (fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpair _ _ (hdec.atom k)) (norm_nonneg _))
        hs_norm ((hdec.summable_lam hp₀ hp₁).mul_right M)
    _ = M * ∑' k : ℕ, ‖lam k‖ := by rw [tsum_mul_right, mul_comm]
    _ ≤ M * (∑' k : ℕ, ‖lam k‖ ^ p) ^ p⁻¹ := mul_le_mul_of_nonneg_left hsum_lam_le hM

/-- Passing to the infimum over atomic decompositions yields `‖v‖ ≤ M * ‖f‖_{H^{p, ∞, s}}`. -/
theorem inf_decomp_mul_le {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {s : ℕ}
    {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p ∞ s f) {M : ℝ} (hM : 0 ≤ M)
    {v : ℂ}
    (hforall : ∀ (lam : ℕ → ℂ) (Q : ℕ → Finset (Fin n → ℤ)) (a : ℕ → (Fin n → ℤ) → ℂ),
      IsDiscreteAtomicDecomp p ∞ s f lam Q a → ‖v‖ ≤ M * (∑' k : ℕ, ‖lam k‖ ^ p) ^ p⁻¹) :
    ‖v‖ ≤ M * discreteAtomicHardyNorm n p ∞ s f := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · obtain ⟨lam, Q, a, hdec⟩ := (memDiscreteAtomicHardy_iff hp₀.le).mp hf
    have h0 := hforall lam Q a hdec; simp only [zero_mul] at h0
    exact h0.trans (by simp)
  · rw [discreteAtomicHardyNorm_def,
      ← Real.rpow_le_rpow_iff (norm_nonneg v) (mul_nonneg hM ENNReal.toReal_nonneg) hp₀,
      Real.mul_rpow hM ENNReal.toReal_nonneg]
    have hpow_norm : (discreteAtomicHardyENorm n p ∞ s f).toReal ^ p =
        (discreteAtomicHardyEPow n p ∞ s f).toReal := by
      rw [discreteAtomicHardyENorm_def, ← ENNReal.toReal_rpow,
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp₀.ne', Real.rpow_one]
    rw [hpow_norm]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨lam, Q, a, hdec, hlt⟩ :=
      exists_decomp_lt_add hf
        (ENNReal.ofReal_pos.mpr (div_pos hε (Real.rpow_pos_of_pos hMpos p)))
    have hsum1 : (∑' k : ℕ, ‖lam k‖ₑ ^ p) = ENNReal.ofReal (∑' k : ℕ, ‖lam k‖ ^ p) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hdec.summable_rpow]
      exact tsum_congr fun k ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
    rw [hsum1] at hlt
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.ne, ENNReal.ofReal_ne_top⟩) hlt.le
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_add hf.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_pos hε (Real.rpow_pos_of_pos hMpos p)).le] at htr
    have h1 := Real.rpow_le_rpow (norm_nonneg v) (hforall lam Q a hdec) hp₀.le
    have hsum_nn : 0 ≤ ∑' k : ℕ, ‖lam k‖ ^ p :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.mul_rpow hM (Real.rpow_nonneg hsum_nn _),
      ← Real.rpow_mul hsum_nn, inv_mul_cancel₀ hp₀.ne', Real.rpow_one] at h1
    calc
      ‖v‖ ^ p ≤ M ^ p * ∑' k : ℕ, ‖lam k‖ ^ p := h1
      _ ≤ M ^ p * ((discreteAtomicHardyEPow n p ∞ s f).toReal + ε / M ^ p) :=
          mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg hM p)
      _ = M ^ p * (discreteAtomicHardyEPow n p ∞ s f).toReal + ε := by
          rw [mul_add, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hMpos p).ne']

/-- Symmetric discrete cube centered at `0` containing a finite set `F ⊂ ℤ^n`. -/
@[expose] def cubeContainingFinset {n : ℕ} (F : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  let M : ℕ := F.sup fun j ↦ Finset.univ.sup fun i ↦ (j i).natAbs
  discreteCube (fun _ ↦ -(M : ℤ)) (2 * M + 1)

/-- `cubeContainingFinset F` is a valid discrete cube. -/
theorem isDiscreteCube_cubeContainingFinset {n : ℕ} (F : Finset (Fin n → ℤ)) :
    IsDiscreteCube (cubeContainingFinset F) := isDiscreteCube_discreteCube _ (by omega)

/-- `F` is a subset of `cubeContainingFinset F`. -/
theorem subset_cubeContainingFinset {n : ℕ} (F : Finset (Fin n → ℤ)) :
    F ⊆ cubeContainingFinset F := fun j hj ↦ by
  rw [cubeContainingFinset, mem_discreteCube]; intro i
  have h1 := Finset.le_sup (f := fun l ↦ (j l).natAbs) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := fun k ↦ Finset.univ.sup fun l ↦ (k l).natAbs) hj
  omega

/-- Every finitely supported zero-moment sequence in `H^{p, ∞, s}_{at}(ℤ^n)` lies in `atomSpan`. -/
theorem mem_atomSpan_of_finite_support {n : ℕ} {p : ℝ} {s : ℕ}
    [hp₀ : Fact (0 < p)]
    {f : DiscreteAtomicHardySpace n p ∞ s} {F : Finset (Fin n → ℤ)}
    (hF : ∀ j ∉ F, f.toFun j = 0)
    (hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ F, multiPow j β * f.toFun j = 0) :
    f ∈ atomSpan n p ∞ s := by
  let Q := cubeContainingFinset F
  have hQ := isDiscreteCube_cubeContainingFinset F
  have hFQ : F ⊆ Q := subset_cubeContainingFinset F
  have hQp : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  let M : ℝ := (Q.card : ℝ) ^ p⁻¹ * (1 + ∑ j ∈ Q, ‖f.toFun j‖)
  have hM : 0 < M := mul_pos (Real.rpow_pos_of_pos hQp _)
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let a : (Fin n → ℤ) → ℂ := (M⁻¹ : ℂ) • f.toFun
  have ha : IsDiscretePQAtom p ∞ s Q a := by
    rw [isDiscretePQAtom_top_iff]
    refine ⟨hQ, fun j hj ↦ by simp [a, hF j fun h ↦ hj (hFQ h)], fun j ↦ ?_, fun β hβ ↦ ?_⟩
    · by_cases hj : j ∈ Q
      · have hfj := (Finset.single_le_sum (fun i _ ↦ norm_nonneg (f.toFun i)) hj).trans
          (by linarith : ∑ i ∈ Q, ‖f.toFun i‖ ≤ 1 + ∑ i ∈ Q, ‖f.toFun i‖)
        dsimp only [a]
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hM, inv_mul_le_iff₀ hM, mul_comm M]
        dsimp only [M]
        rw [← mul_assoc, ← Real.rpow_add hQp, neg_add_cancel, Real.rpow_zero, one_mul]
        exact hfj
      · simp only [a, Pi.smul_apply, smul_eq_mul, hF j fun h ↦ hj (hFQ h), mul_zero, norm_zero]
        exact Real.rpow_nonneg hQp.le _
    · simp_rw [a, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (M⁻¹ : ℂ), ← Finset.mul_sum]
      rw [← Finset.sum_subset hFQ (fun j _ hjF ↦ by simp [hF j hjF]), hmom β hβ, mul_zero]
  have hf_eq : f = (M : ℂ) • DiscreteAtomicHardySpace.ofAtom hp₀.out ha := by
    ext j; simp only [a, DiscreteAtomicHardySpace.smul_toFun, DiscreteAtomicHardySpace.coe_ofAtom,
      Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM.ne'), one_mul]
  rw [hf_eq]; exact Submodule.smul_mem _ _ (ofAtom_mem_atomSpan ha)

end AtomSpanExtension

end PaperLib.BozaCarroDiscreteHardy
