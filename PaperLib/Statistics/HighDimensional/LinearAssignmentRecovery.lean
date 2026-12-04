/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Linear Assignment Exact Recovery under Perturbations and Gaussian Designs

This module establishes deterministic and high-probability exact permutation recovery guarantees
for the linear assignment problem (unlabeled linear sensing / shuffled regression) under bounded
perturbations and joint Gaussian design-noise models, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `ProbabilityTheory.gaussianReal_abs_le_le_div`: centered Gaussian anti-concentration bound
  `(gaussianReal 0 v).real (Set.Icc (-a) a) ≤ a * Real.sqrt (2 / (Real.pi * v))` for `0 < v` and
  `0 ≤ a`.
- `ProbabilityTheory.gaussianReal_abs_gt_le`: two-sided centered Gaussian tail bound
  `(gaussianReal 0 v).real {x | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * v))` for `0 < v` and
  `0 ≤ t`.
- `ProbabilityTheory.linearAssignment_exactRecovery_of_linfty_err`: deterministic exact recovery
  `πHat = πTrue` for any maximizer `πHat` of `dotProduct y (Matrix.permMatrixHom π *ᵥ sTilde)`
  whenever `y = Matrix.permMatrixHom πTrue *ᵥ s + w`, `|sTilde i - s i| ≤ Δ`,
  `|w i - w j| ≤ M`, and `2 * Δ + M < |s i - s j|` for all `i ≠ j`.
- `ProbabilityTheory.gaussian_linearAssignment_exactRecovery_tail`: joint Gaussian design and noise
  tail bound `P.real (E_err ∩ E_lap ∩ {ω | πHat ω ≠ πTrue}) ≤ 2 * δ` whenever the signal-to-noise
  ratio exceeds the separation threshold.
- `ProbabilityTheory.linearAssignment_exactRecovery_witness_fin_two`,
  `ProbabilityTheory.not_linearAssignment_exactRecovery_boundary_witness_fin_two`: concrete
  `Fin 2` exact recovery witness and boundary failure witness when strict separation `2 * Δ + M` is
  weakened to equality.

## References

- A. Pananjady, M. J. Wainwright, and T. A. Courtade, "Linear Regression With Shuffled Data:
  Statistical and Computational Limits of Permutation Recovery", IEEE Transactions on Information
  Theory (2017), doi:10.1109/TIT.2017.2776217.
- O. Collier and A. S. Dalalyan, "Minimax rates in permutation estimation for feature matching",
  Journal of Machine Learning Research (2016) / arXiv:1310.4661.
- M. Slawski and E. Ben-David, "Linear regression with sparsely permuted data", Electronic Journal
  of Statistics (2019), Theorem 3(a).
- M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press (2019),
  doi:10.1017/9781108627771.
- R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018),
  doi:10.1017/9781108231596.
-/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Centered Gaussian anti-concentration and two-sided tail bounds -/

section GaussianBounds

private lemma gaussianPDFReal_zero_le_inv_sqrt {v : ℝ≥0} (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v))
      ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _

/-- Centered Gaussian anti-concentration bound on a symmetric closed interval `[-a, a]`: for
positive variance `v > 0` and half-width `a ≥ 0`, the probability mass of `[-a, a]` under
`gaussianReal 0 v` is at most `a * √(2 / (π * v))`. -/
theorem gaussianReal_abs_le_le_div {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Set.Icc (-a) a) ≤ a * Real.sqrt (2 / (Real.pi * v)) := by
  have hv_ne : v ≠ 0 := hv.ne'
  rw [Measure.real_def, gaussianReal_apply_eq_integral 0 hv_ne,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 v x)]
  have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Icc (-a) a) volume :=
    (integrable_gaussianPDFReal 0 v).integrableOn
  have hconst : IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi * v))⁻¹)
      (Set.Icc (-a) a) volume := by
    rw [integrableOn_const_iff]
    right
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hle : ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v x ≤
      ∫ _ in Set.Icc (-a) a, (Real.sqrt (2 * Real.pi * v))⁻¹ :=
    setIntegral_mono hint hconst gaussianPDFReal_zero_le_inv_sqrt
  rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
    sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hle
  refine hle.trans_eq ?_
  have hsqrt : (2 : ℝ) * (Real.sqrt (2 * Real.pi * v))⁻¹ = Real.sqrt (2 / (Real.pi * v)) := by
    rw [Real.sqrt_div (by positivity), ← Real.sqrt_inv]
    have h1 : (2 * Real.pi * (v : ℝ))⁻¹ = (2 : ℝ)⁻¹ * (Real.pi * (v : ℝ))⁻¹ := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_inv]
    have h2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      calc (2 : ℝ) * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = Real.sqrt 2 := by field_simp
    calc (2 : ℝ) * ((Real.sqrt 2)⁻¹ * (Real.sqrt (Real.pi * v))⁻¹)
        = (2 * (Real.sqrt 2)⁻¹) * (Real.sqrt (Real.pi * v))⁻¹ := by ring
      _ = Real.sqrt 2 / Real.sqrt (Real.pi * v) := by rw [h2, div_eq_mul_inv]
  calc 2 * a * (Real.sqrt (2 * Real.pi * v))⁻¹
      = a * (2 * (Real.sqrt (2 * Real.pi * v))⁻¹) := by ring
    _ = a * Real.sqrt (2 / (Real.pi * v)) := by rw [hsqrt]

private lemma hasSubgaussianMGF_id_gaussianReal (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ ↦ x) v (gaussianReal 0 v) := by
  refine ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t, fun t ↦ ?_⟩
  change mgf id (gaussianReal 0 v) t ≤ Real.exp ((v : ℝ) * t ^ 2 / 2)
  rw [mgf_id_gaussianReal]
  simp [mul_div_assoc]

/-- Symmetric two-sided tail bound for a centered Gaussian measure: for variance `v > 0` and
threshold `t ≥ 0`, `(gaussianReal 0 v).real {x | t < |x|} ≤ 2 * exp (-t^2 / (2 * v))`. -/
theorem gaussianReal_abs_gt_le {v : ℝ≥0} (_hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) := by
  have hsub : HasSubgaussianMGF (fun x : ℝ ↦ x) v (gaussianReal 0 v) :=
    hasSubgaussianMGF_id_gaussianReal v
  have hpos : (gaussianReal 0 v).real {x : ℝ | t ≤ x} ≤ Real.exp (-t ^ 2 / (2 * v)) :=
    hsub.measure_ge_le ht
  have hneg : (gaussianReal 0 v).real {x : ℝ | t ≤ -x} ≤ Real.exp (-t ^ 2 / (2 * v)) :=
    hsub.neg.measure_ge_le ht
  have hsub_set : {x : ℝ | t < |x|} ⊆ {x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, lt_abs] at hx
    rcases hx with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  calc (gaussianReal 0 v).real {x : ℝ | t < |x|}
      ≤ (gaussianReal 0 v).real ({x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x}) :=
        measureReal_mono hsub_set
    _ ≤ (gaussianReal 0 v).real {x : ℝ | t ≤ x} + (gaussianReal 0 v).real {x : ℝ | t ≤ -x} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * v)) + Real.exp (-t ^ 2 / (2 * v)) := add_le_add hpos hneg
    _ = 2 * Real.exp (-t ^ 2 / (2 * v)) := by ring

end GaussianBounds

/-! ### 2. Deterministic exact recovery for the linear assignment problem -/

section DeterministicRecovery

private lemma permMatrixHom_mulVec_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (v : ι → ℝ) (i : ι) :
    (Matrix.permMatrixHom π *ᵥ v) i = v (π.symm i) := by
  change ((π⁻¹).permMatrix ℝ *ᵥ v) i = v (π.symm i)
  rw [Matrix.permMatrix_mulVec]
  rfl

private lemma swap_mul_symm_apply {ι : Type*} [DecidableEq ι]
    (i j : ι) (π : Equiv.Perm ι) (r : ι) :
    (Equiv.swap i j * π).symm r = π.symm (Equiv.swap i j r) := by
  apply (Equiv.swap i j * π).injective
  simp [Equiv.Perm.mul_apply]

private lemma dotProduct_permMatrixHom_swap_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y z : ι → ℝ) (π : Equiv.Perm ι) {i j : ι} (hij : i ≠ j) :
    dotProduct y (Matrix.permMatrixHom (Equiv.swap i j * π) *ᵥ z) -
        dotProduct y (Matrix.permMatrixHom π *ᵥ z) =
      (y j - y i) * (z (π.symm i) - z (π.symm j)) := by
  let π' := Equiv.swap i j * π
  have hsum : dotProduct y (Matrix.permMatrixHom π' *ᵥ z) -
      dotProduct y (Matrix.permMatrixHom π *ᵥ z) =
      ∑ r : ι, y r * (z (π'.symm r) - z (π.symm r)) := by
    simp only [dotProduct, permMatrixHom_mulVec_eval, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsum]
  have hi_mem : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hj_mem : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ _ hi_mem,
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, y r * (z (π'.symm r) - z (π.symm r)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hsymm : π'.symm r = π.symm r := by
      rw [swap_mul_symm_apply, Equiv.swap_apply_of_ne_of_ne hri hrj]
    simp [hsymm]
  have hpi : π'.symm i = π.symm j := by
    rw [swap_mul_symm_apply, Equiv.swap_apply_left]
  have hpj : π'.symm j = π.symm i := by
    rw [swap_mul_symm_apply, Equiv.swap_apply_right]
  rw [hrest, hpi, hpj, add_zero]
  ring

/-- Deterministic exact permutation recovery for the linear assignment problem: if
`y = Π_true s + w`, the surrogate vector `sTilde` satisfies `|sTilde i - s i| ≤ Δ`, the noise
differences satisfy `|w i - w j| ≤ M` (`i ≠ j`), and the true signal values are separated by
`2 * Δ + M < |s i - s j|` (`i ≠ j`), then every global maximizer `πHat` of
`π ↦ ⟨y, Π sTilde⟩` equals `πTrue`. -/
theorem linearAssignment_exactRecovery_of_linfty_err {ι : Type*} [Fintype ι] [DecidableEq ι]
    {πTrue πHat : Equiv.Perm ι} {y s sTilde w : ι → ℝ} {Δ M : ℝ}
    (hy : y = Matrix.permMatrixHom πTrue *ᵥ s + w)
    (hs : ∀ i : ι, |sTilde i - s i| ≤ Δ)
    (hw : ∀ i j : ι, i ≠ j → |w i - w j| ≤ M)
    (hsep : ∀ i j : ι, i ≠ j → 2 * Δ + M < |s i - s j|)
    (hmax : ∀ π : Equiv.Perm ι,
      dotProduct y (Matrix.permMatrixHom π *ᵥ sTilde) ≤
        dotProduct y (Matrix.permMatrixHom πHat *ᵥ sTilde)) :
    πHat = πTrue := by
  by_contra hne
  -- Step 1: Pick a moved index `a` maximizing `s` over `{k | πHat k ≠ πTrue k}`
  let moved : Finset ι := Finset.univ.filter fun k : ι ↦ πHat k ≠ πTrue k
  have hmoved : moved.Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext fun k ↦ hall k (Finset.mem_univ k))
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image moved s hmoved
  have ha_ne : πHat a ≠ πTrue a := (Finset.mem_filter.mp ha_mem).2
  -- Step 2: Identify distinct moved partners `b = πHat⁻¹ (πTrue a)` and `c = πTrue⁻¹ (πHat a)`
  let i : ι := πHat a
  let j : ι := πTrue a
  let b : ι := πHat.symm j
  let c : ι := πTrue.symm i
  have hij : i ≠ j := ha_ne
  have hba : b ≠ a := fun h ↦ hij (by
    have : πHat b = j := πHat.apply_symm_apply j
    rw [h] at this
    exact this)
  have hb_mem : b ∈ moved := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun heq ↦ hba ?_⟩
    have h1 : πTrue b = j := heq.symm.trans (πHat.apply_symm_apply j)
    exact πTrue.injective h1
  have hca : c ≠ a := fun h ↦ hij (by
    have : πTrue c = i := πTrue.apply_symm_apply i
    rw [h] at this
    exact this.symm)
  have hc_mem : c ∈ moved := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun heq ↦ hca ?_⟩
    have h1 : πHat c = i := heq.trans (πTrue.apply_symm_apply i)
    exact πHat.injective h1
  -- Step 3: Show swapping `i` and `j` strictly increases the objective, contradicting `hmax`
  have hΔ_nonneg : 0 ≤ Δ := (abs_nonneg _).trans (hs a)
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hw i j hij)
  have hsab : 2 * Δ + M < s a - s b := by
    have h1 := hsep a b hba.symm
    rwa [abs_of_nonneg (sub_nonneg.mpr (ha_max b hb_mem))] at h1
  have hsac : 2 * Δ + M < s a - s c := by
    have h1 := hsep a c hca.symm
    rwa [abs_of_nonneg (sub_nonneg.mpr (ha_max c hc_mem))] at h1
  have hsa_err := (abs_le.mp (hs a)).1
  have hsb_err := (abs_le.mp (hs b)).2
  have hw_ij := (abs_le.mp (hw i j hij)).2
  have hyi : y i = s c + w i := by
    rw [hy, Pi.add_apply, permMatrixHom_mulVec_eval]
  have hyj : y j = s a + w j := by
    rw [hy, Pi.add_apply, permMatrixHom_mulVec_eval]
    simp only [j, Equiv.symm_apply_apply]
  have h_dy : 0 < y j - y i := by linarith
  have h_ds : 0 < sTilde (πHat.symm i) - sTilde (πHat.symm j) := by
    have hi_eq : πHat.symm i = a := πHat.symm_apply_apply a
    rw [hi_eq]
    change 0 < sTilde a - sTilde b
    linarith
  have hstrict : dotProduct y (Matrix.permMatrixHom πHat *ᵥ sTilde) <
      dotProduct y (Matrix.permMatrixHom (Equiv.swap i j * πHat) *ᵥ sTilde) := by
    have hdiff := dotProduct_permMatrixHom_swap_sub y sTilde πHat hij
    have hpos : 0 < (y j - y i) * (sTilde (πHat.symm i) - sTilde (πHat.symm j)) :=
      mul_pos h_dy h_ds
    linarith
  exact not_lt_of_ge (hmax (Equiv.swap i j * πHat)) hstrict

end DeterministicRecovery

/-! ### 3. Joint Gaussian design and noise exact-recovery tail bound -/

section GaussianTail

private lemma card_offDiag_fin (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card = n * (n - 1) := by
  have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma two_mul_card_offDiag_lt_fin (n : ℕ) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n * (n - 1) := by
  let Slt := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let Sgt := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1
  let Sne := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hunion : Sne = Slt ∪ Sgt := by
    ext p
    simp only [Sne, Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hswap : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simpa [Slt, Sgt] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      exact ⟨Prod.swap q, by simpa [Slt, Sgt] using hq, Prod.swap_swap q⟩
  calc 2 * Slt.card = Slt.card + Sgt.card := by rw [hswap, two_mul]
    _ = Sne.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
    _ = n * (n - 1) := card_offDiag_fin n

/-- Joint Gaussian design and noise tail bound for linear assignment exact recovery (Slawski and
Ben-David 2019, Theorem 3(a)): if `y = Π_true s + w`, every pairwise signal difference
`s i - s j` (`i ≠ j`) is centered Gaussian with variance `2 τ²`, every pairwise noise difference
`w i - w j` (`i ≠ j`) is centered Gaussian with variance `2 σ²`, and
`n (n - 1) (2 Δ + 2 σ √(log(2 n (n - 1) / δ))) ≤ 2 δ τ √π`, then the joint failure event
`{|sTilde - s|_∞ ≤ Δ} ∩ {πHat maximizes ⟨y, Π sTilde⟩} ∩ {πHat ≠ πTrue}` has probability at most
`2 δ`. -/
theorem gaussian_linearAssignment_exactRecovery_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {πTrue : Equiv.Perm (Fin n)}
    {y s sTilde w : Ω → Fin n → ℝ} {πHat : Ω → Equiv.Perm (Fin n)}
    {σ τ Δ δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hΔ : 0 ≤ Δ) (hδ : 0 < δ)
    (hy : ∀ ω, y ω = Matrix.permMatrixHom πTrue *ᵥ s ω + w ω)
    (hs_law : ∀ i j : Fin n, i ≠ j →
      HasLaw (fun ω ↦ s ω i - s ω j) (gaussianReal 0 (2 * τ ^ 2).toNNReal) P)
    (hw_law : ∀ i j : Fin n, i ≠ j →
      HasLaw (fun ω ↦ w ω i - w ω j) (gaussianReal 0 (2 * σ ^ 2).toNNReal) P)
    (hsnr : ((n * (n - 1) : ℕ) : ℝ) *
      (2 * Δ + 2 * σ * Real.sqrt (Real.log (2 * ((n * (n - 1) : ℕ) : ℝ) / δ))) ≤
      2 * δ * τ * Real.sqrt Real.pi) :
    P.real ({ω | ∀ i : Fin n, |sTilde ω i - s ω i| ≤ Δ} ∩
      {ω | ∀ π : Equiv.Perm (Fin n),
        dotProduct (y ω) (Matrix.permMatrixHom π *ᵥ sTilde ω) ≤
          dotProduct (y ω) (Matrix.permMatrixHom (πHat ω) *ᵥ sTilde ω)} ∩
      {ω | πHat ω ≠ πTrue}) ≤ 2 * δ := by
  by_cases hn : n ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (Fin n)) := by
      have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      infer_instance
    have hemp : {ω | πHat ω ≠ πTrue} = (∅ : Set Ω) := by
      ext ω
      simp [Subsingleton.elim (πHat ω) πTrue]
    rw [hemp, Set.inter_empty, measureReal_empty]
    positivity
  · push Not at hn
    have hn_pair_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    set Npair : ℝ := ((n * (n - 1) : ℕ) : ℝ)
    have hNpair_pos : 0 < Npair := Nat.cast_pos.mpr hn_pair_pos
    set M : ℝ := 2 * σ * Real.sqrt (Real.log (2 * Npair / δ))
    have hM_nonneg : 0 ≤ M := by positivity
    set a : ℝ := 2 * Δ + M
    have ha_nonneg : 0 ≤ a := by positivity
    let Slt := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
    let Sne := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
    let BadS : Set Ω := ⋃ p ∈ Slt, {ω | |s ω p.1 - s ω p.2| ≤ a}
    let BadW : Set Ω := ⋃ p ∈ Sne, {ω | M < |w ω p.1 - w ω p.2|}
    -- Step 1: Cover the joint failure event by signal anti-concentration and noise tail events
    have hcover : {ω | ∀ i : Fin n, |sTilde ω i - s ω i| ≤ Δ} ∩
        {ω | ∀ π : Equiv.Perm (Fin n),
          dotProduct (y ω) (Matrix.permMatrixHom π *ᵥ sTilde ω) ≤
            dotProduct (y ω) (Matrix.permMatrixHom (πHat ω) *ᵥ sTilde ω)} ∩
        {ω | πHat ω ≠ πTrue} ⊆ BadS ∪ BadW := by
      intro ω ⟨⟨hs_err, hlap⟩, hne⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨hnotS, hnotW⟩
      have hs_sep : ∀ i j : Fin n, i ≠ j → a < |s ω i - s ω j| := by
        intro i j hij
        rcases ne_iff_lt_or_gt.mp hij with hlt | hgt
        · have hp : (i, j) ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have h1 : ω ∉ {ω | |s ω i - s ω j| ≤ a} := fun hmem ↦
            hnotS (Set.mem_biUnion hp hmem)
          exact lt_of_not_ge h1
        · have hp : (j, i) ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have h1 : ω ∉ {ω | |s ω j - s ω i| ≤ a} := fun hmem ↦
            hnotS (Set.mem_biUnion hp hmem)
          rw [abs_sub_comm]
          exact lt_of_not_ge h1
      have hw_bnd : ∀ i j : Fin n, i ≠ j → |w ω i - w ω j| ≤ M := by
        intro i j hij
        have hp : (i, j) ∈ Sne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have h1 : ω ∉ {ω | M < |w ω i - w ω j|} := fun hmem ↦
          hnotW (Set.mem_biUnion hp hmem)
        exact le_of_not_gt h1
      exact hne (linearAssignment_exactRecovery_of_linfty_err (hy ω) hs_err hw_bnd hs_sep hlap)
    -- Step 2: Union bound on the unordered signal-separation failure event `BadS`
    have hBadS : P.real BadS ≤ δ := by
      set vs : ℝ≥0 := (2 * τ ^ 2).toNNReal
      have hvs_coe : (vs : ℝ) = 2 * τ ^ 2 := Real.coe_toNNReal _ (by positivity)
      have hvs_pos : 0 < vs := Real.toNNReal_pos.mpr (by positivity)
      have hterm : ∀ p ∈ Slt,
          P.real {ω | |s ω p.1 - s ω p.2| ≤ a} ≤ a / (τ * Real.sqrt Real.pi) := by
        intro p hp
        have hij : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
        have hlaw := hs_law p.1 p.2 hij
        have hset : {ω | |s ω p.1 - s ω p.2| ≤ a} =
            (fun ω ↦ s ω p.1 - s ω p.2) ⁻¹' Set.Icc (-a) a := by
          ext ω
          simp [abs_le]
        calc P.real {ω | |s ω p.1 - s ω p.2| ≤ a}
            = P.real ((fun ω ↦ s ω p.1 - s ω p.2) ⁻¹' Set.Icc (-a) a) := congrArg P.real hset
          _ = (gaussianReal 0 vs).real (Set.Icc (-a) a) := hlaw.measureReal_eq measurableSet_Icc
          _ ≤ a * Real.sqrt (2 / (Real.pi * vs)) := gaussianReal_abs_le_le_div hvs_pos ha_nonneg
          _ = a / (τ * Real.sqrt Real.pi) := by
              rw [hvs_coe]
              have hsq : Real.sqrt (2 / (Real.pi * (2 * τ ^ 2))) = (τ * Real.sqrt Real.pi)⁻¹ := by
                have hdiv : 2 / (Real.pi * (2 * τ ^ 2)) = (τ * Real.sqrt Real.pi)⁻¹ ^ 2 := by
                  rw [inv_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
                  field_simp
                rw [hdiv, Real.sqrt_sq (by positivity)]
              rw [hsq, div_eq_mul_inv]
      calc P.real BadS
          ≤ ∑ p ∈ Slt, P.real {ω | |s ω p.1 - s ω p.2| ≤ a} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ Slt, a / (τ * Real.sqrt Real.pi) := Finset.sum_le_sum hterm
        _ = (Slt.card : ℝ) * (a / (τ * Real.sqrt Real.pi)) := by simp
        _ = (Npair * a) / (2 * τ * Real.sqrt Real.pi) := by
            have hcard : (Slt.card : ℝ) = Npair / 2 := by
              have h2 : (2 : ℝ) * (Slt.card : ℝ) = Npair := by
                dsimp [Npair]
                exact_mod_cast two_mul_card_offDiag_lt_fin n
              linarith
            rw [hcard]
            ring
        _ ≤ δ := by
            rw [div_le_iff₀ (by positivity)]
            linarith [hsnr]
    -- Step 3: Union bound on the ordered noise-deviation failure event `BadW`
    have hBadW : P.real BadW ≤ δ := by
      set vw : ℝ≥0 := (2 * σ ^ 2).toNNReal
      have hvw_coe : (vw : ℝ) = 2 * σ ^ 2 := Real.coe_toNNReal _ (by positivity)
      have hvw_pos : 0 < vw := Real.toNNReal_pos.mpr (by positivity)
      have hterm : ∀ p ∈ Sne,
          P.real {ω | M < |w ω p.1 - w ω p.2|} ≤ 2 * Real.exp (-M ^ 2 / (4 * σ ^ 2)) := by
        intro p hp
        have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hlaw := hw_law p.1 p.2 hij
        have hmset : MeasurableSet {x : ℝ | M < |x|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        calc P.real {ω | M < |w ω p.1 - w ω p.2|}
            = (gaussianReal 0 vw).real {x : ℝ | M < |x|} := hlaw.measureReal_eq hmset
          _ ≤ 2 * Real.exp (-M ^ 2 / (2 * vw)) := gaussianReal_abs_gt_le hvw_pos hM_nonneg
          _ = 2 * Real.exp (-M ^ 2 / (4 * σ ^ 2)) := by
              rw [hvw_coe]
              ring_nf
      have hexp_le : Npair * (2 * Real.exp (-M ^ 2 / (4 * σ ^ 2))) ≤ δ := by
        rcases le_or_gt (2 * Npair / δ) 1 with hle1 | hgt1
        · have hlog0 : Real.log (2 * Npair / δ) ≤ 0 := Real.log_nonpos (by positivity) hle1
          have hM0 : M = 0 := by simp [M, Real.sqrt_eq_zero_of_nonpos hlog0]
          rw [hM0]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
            Real.exp_zero, mul_one]
          have hdiv1 : 2 * Npair ≤ δ := (div_le_one hδ).mp hle1
          linarith
        · have hlog_pos : 0 < Real.log (2 * Npair / δ) := Real.log_pos hgt1
          have hMsq : M ^ 2 = 4 * σ ^ 2 * Real.log (2 * Npair / δ) := by
            dsimp [M]
            rw [mul_pow, Real.sq_sqrt hlog_pos.le]
            ring
          have hdiv_eq : -M ^ 2 / (4 * σ ^ 2) = -Real.log (2 * Npair / δ) := by
            rw [hMsq]
            field_simp
          rw [hdiv_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
          have hcancel : Npair * (2 * (δ / (2 * Npair))) = δ := by field_simp
          exact hcancel.le
      calc P.real BadW
          ≤ ∑ p ∈ Sne, P.real {ω | M < |w ω p.1 - w ω p.2|} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ Sne, 2 * Real.exp (-M ^ 2 / (4 * σ ^ 2)) := Finset.sum_le_sum hterm
        _ = (Sne.card : ℝ) * (2 * Real.exp (-M ^ 2 / (4 * σ ^ 2))) := by simp
        _ = Npair * (2 * Real.exp (-M ^ 2 / (4 * σ ^ 2))) := by
            have hcard : (Sne.card : ℝ) = Npair := by
              dsimp [Npair]
              exact_mod_cast card_offDiag_fin n
            rw [hcard]
        _ ≤ δ := hexp_le
    -- Step 4: Combine both union bounds
    calc P.real ({ω | ∀ i : Fin n, |sTilde ω i - s ω i| ≤ Δ} ∩
          {ω | ∀ π : Equiv.Perm (Fin n),
            dotProduct (y ω) (Matrix.permMatrixHom π *ᵥ sTilde ω) ≤
              dotProduct (y ω) (Matrix.permMatrixHom (πHat ω) *ᵥ sTilde ω)} ∩
          {ω | πHat ω ≠ πTrue})
        ≤ P.real (BadS ∪ BadW) := measureReal_mono hcover
      _ ≤ P.real BadS + P.real BadW := measureReal_union_le _ _
      _ ≤ δ + δ := add_le_add hBadS hBadW
      _ = 2 * δ := by ring

end GaussianTail

/-! ### 4. Concrete `Fin 2` exact recovery and boundary sharpness witnesses -/

section ConcreteWitnesses

private lemma perm_fin_two_eq_one_or_swap :
    ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide

/-- Concrete `Fin 2` exact recovery witness: for `s = ![0, 3]`, `sTilde = ![1, 2]` (`Δ = 1`),
`w = ![0, 0]` (`M = 0`), and `y = ![0, 3]` (`πTrue = 1`), strict separation `2 * Δ + M = 2 < 3`
holds, `πTrue = 1` maximizes `⟨y, Π sTilde⟩`, and every maximizer equals `1`. -/
theorem linearAssignment_exactRecovery_witness_fin_two :
    let s : Fin 2 → ℝ := ![0, 3]
    let sTilde : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → ℝ := Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)) *ᵥ s + w
    (∀ i : Fin 2, |sTilde i - s i| ≤ 1) ∧
    (∀ i j : Fin 2, i ≠ j → |w i - w j| ≤ 0) ∧
    (∀ i j : Fin 2, i ≠ j → 2 * (1 : ℝ) + 0 < |s i - s j|) ∧
    (∀ π : Equiv.Perm (Fin 2),
      dotProduct y (Matrix.permMatrixHom π *ᵥ sTilde) ≤
        dotProduct y (Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)) *ᵥ sTilde)) ∧
    (∀ πHat : Equiv.Perm (Fin 2),
      (∀ π : Equiv.Perm (Fin 2),
        dotProduct y (Matrix.permMatrixHom π *ᵥ sTilde) ≤
          dotProduct y (Matrix.permMatrixHom πHat *ᵥ sTilde)) →
      πHat = 1) := by
  dsimp only
  have hs : ∀ i : Fin 2, |(![1, 2] : Fin 2 → ℝ) i - (![0, 3] : Fin 2 → ℝ) i| ≤ 1 := by
    intro i
    fin_cases i <;> norm_num
  have hw : ∀ i j : Fin 2, i ≠ j → |(![0, 0] : Fin 2 → ℝ) i - (![0, 0] : Fin 2 → ℝ) j| ≤ 0 := by
    intro i j _
    fin_cases i <;> fin_cases j <;> norm_num
  have hsep : ∀ i j : Fin 2, i ≠ j →
      2 * (1 : ℝ) + 0 < |(![0, 3] : Fin 2 → ℝ) i - (![0, 3] : Fin 2 → ℝ) j| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hone : ∀ x : Fin 2, (Equiv.symm (1 : Equiv.Perm (Fin 2))) x = x := fun _ ↦ rfl
  have hmax1 : ∀ π : Equiv.Perm (Fin 2),
      dotProduct (Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)) *ᵥ (![0, 3] : Fin 2 → ℝ) +
          (![0, 0] : Fin 2 → ℝ)) (Matrix.permMatrixHom π *ᵥ (![1, 2] : Fin 2 → ℝ)) ≤
        dotProduct (Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)) *ᵥ (![0, 3] : Fin 2 → ℝ) +
          (![0, 0] : Fin 2 → ℝ))
          (Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)) *ᵥ (![1, 2] : Fin 2 → ℝ)) := by
    intro π
    simp_rw [dotProduct, Fin.sum_univ_two, Pi.add_apply, permMatrixHom_mulVec_eval]
    rcases perm_fin_two_eq_one_or_swap π with rfl | rfl <;> simp [hone]
  refine ⟨hs, hw, hsep, hmax1, fun πHat hmax ↦ ?_⟩
  exact linearAssignment_exactRecovery_of_linfty_err rfl hs hw hsep hmax

/-- Boundary sharpness witness on `Fin 2`: when strict separation `2 * Δ + M < |s i - s j|` is
weakened to boundary equality `2 * Δ + M = |s i - s j|` (`s = ![0, 2]`, `sTilde = ![1, 1]`,
`Δ = 1`, `M = 0`), the nontrivial transposition `Equiv.swap 0 1 ≠ 1` also globally maximizes
`⟨y, Π sTilde⟩`, so exact recovery fails. -/
theorem not_linearAssignment_exactRecovery_boundary_witness_fin_two :
    let s : Fin 2 → ℝ := ![0, 2]
    let sTilde : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → ℝ := Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)) *ᵥ s + w
    let πHat : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    (∀ i : Fin 2, |sTilde i - s i| ≤ 1) ∧
    (∀ i j : Fin 2, i ≠ j → |w i - w j| ≤ 0) ∧
    (∀ i j : Fin 2, i ≠ j → 2 * (1 : ℝ) + 0 = |s i - s j|) ∧
    (∀ π : Equiv.Perm (Fin 2),
      dotProduct y (Matrix.permMatrixHom π *ᵥ sTilde) ≤
        dotProduct y (Matrix.permMatrixHom πHat *ᵥ sTilde)) ∧
    πHat ≠ 1 := by
  dsimp only
  have hone : ∀ x : Fin 2, (Equiv.symm (1 : Equiv.Perm (Fin 2))) x = x := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i j _
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro π
    simp_rw [dotProduct, Fin.sum_univ_two, Pi.add_apply, permMatrixHom_mulVec_eval]
    rcases perm_fin_two_eq_one_or_swap π with rfl | rfl <;> simp [hone]
  · decide

end ConcreteWitnesses

end ProbabilityTheory
