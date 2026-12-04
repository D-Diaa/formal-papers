/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.HilbertFactorization
public import PaperLib.Analysis.GammaRadonifying.NckDuality
public import PaperLib.Analysis.GammaRadonifying.RealKhintchine
public import PaperLib.Analysis.GammaRadonifying.SchattenTypeCotype

/-!
# General Noncommutative Khintchine Inequalities (`1 < p < ∞`), Hilbert-Output Factorization, and
Schatten Gaussian Type/Cotype

This module completes the general real-exponent noncommutative Khintchine program on `S^p(K)` for
all `1 < p < ∞`, unconditional Hilbert-output factorization for all `1 < a ≤ 2` and `2 ≤ q ≤ ∞`,
and the optimal complex Gaussian type `min p 2` and Gaussian cotype `max p 2` of Schatten classes
`S^p(K)` (`1 < p < ∞`).

Specifically:
1. Combining the `1 < p ≤ 2` column/row domination upper bound (`TauCeti.nck_le_two_upper`) with
   the Hahn–Banach infimal-convolution trace-duality lower bound
   (`TauCeti.nckInfConv_le_mul_of_dual_upper`) and the `q = p / (p - 1) ≥ 2` Balakrishnan
   resolvent upper bound (`TauCeti.nck_ge_two_bounds`) proves the unconditional two-sided
   `1 < p ≤ 2` noncommutative Khintchine inequality `TauCeti.nck_le_two_bounds`.
2. Combining `TauCeti.hilbertOutputFactorization_of_nck_le_two` (`1 < a < 2`) and
   `TauCeti.hilbertOutputFactorization_two` (`a = 2`) with `TauCeti.exists_decomp_of_dual_upper`
   yields unconditional Hilbert-output factorization `TauCeti.hilbertOutputFactorization` for all
   `1 < a ≤ 2` and `2 ≤ q ≤ ∞`.
3. Combining `TauCeti.nck_ge_two_bounds` with the triangle inequality in `S^{p/2}(K)` yields
   Gaussian type `2` of `S^p(K)` (`2 ≤ p < ∞`), and Schatten–Hölder trace duality against Gaussian
   type `2` of `S^{p / (p - 1)}(K)` yields Gaussian cotype `2` of `S^p(K)` (`1 < p ≤ 2`),
   completing `TauCeti.schatten_hasGaussianType_min` and `TauCeti.schatten_hasGaussianCotype_max`
   for all `1 < p < ∞`.

## Main declarations

* `TauCeti.complexGaussianSecondMoment_le_nckInfConv`, `TauCeti.nckInfConv_le_mul_secondMoment`,
  `TauCeti.nck_le_two_bounds`: unconditional two-sided `1 < p ≤ 2` noncommutative Khintchine
  inequalities with explicit dual constant `√(⌊(p / (p - 1)) / 2⌋₊ + 1)`.
* `TauCeti.hilbertOutputFactorization`: unconditional `γ(H, S^a(K)) →L[ℂ] L^q(ν; S^a(K))`
  factorization for all `1 < a ≤ 2` and `2 ≤ q ≤ ∞` with constant depending only on `a`.
* `TauCeti.schatten_hasGaussianType_two_of_ge_two`,
  `TauCeti.schatten_hasGaussianCotype_two_of_le_two`,
  `TauCeti.schatten_hasGaussianType_min`,
  `TauCeti.schatten_hasGaussianCotype_max`: optimal Gaussian type `min p 2` and Gaussian cotype
  `max p 2` of `SchattenEnd ℂ K p` across `1 < p < ∞`, together with non-vacuity and sharpness
  witness `TauCeti.exists_schatten_gaussianType_and_not`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory
  Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology lp

namespace TauCeti

/-! ### Section 1: Two-Sided Noncommutative Khintchine Inequality for `1 < p ≤ 2` -/

section NckLeTwoBounds

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Infimal-convolution noncommutative Khintchine upper bound (`1 < p ≤ 2`,
`thm:gr-nck-general`(ii)):**
for every `1 < p ≤ 2` and every finite family `x : ι → SchattenEnd ℂ K p hp1.le`,
`complexGaussianSecondMoment x ≤ nckInfConv x`. -/
theorem complexGaussianSecondMoment_le_nckInfConv {ι : Type*} [Fintype ι] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (x : ι → SchattenEnd ℂ K p hp1.le) :
    complexGaussianSecondMoment x ≤ nckInfConv x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, z, hxyz, hlt⟩ := exists_decomp_lt_nckInfConv_add x hε
  exact (nck_le_two_upper hp1 hp2 hxyz).trans hlt.le

/-- **Infimal-convolution noncommutative Khintchine lower bound (`1 < p ≤ 2`,
`thm:gr-nck-general`(ii)):**
for every `1 < p ≤ 2` with Hölder conjugate `q = p / (p - 1) ≥ 2` and every finite family
`x : ι → SchattenEnd ℂ K p hp1.le`,
`nckInfConv x ≤ √(⌊(p / (p - 1)) / 2⌋₊ + 1) * complexGaussianSecondMoment x`. -/
theorem nckInfConv_le_mul_secondMoment {ι : Type*} [Fintype ι] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (x : ι → SchattenEnd ℂ K p hp1.le) :
    nckInfConv x ≤
      √((Nat.floor ((p / (p - 1)) / 2) : ℝ) + 1) * complexGaussianSecondMoment x := by
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp1
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    rw [le_div_iff₀ (sub_pos.2 hp1)]
    linarith
  exact nckInfConv_le_mul_of_dual_upper hpq (Real.sqrt_nonneg _)
    (fun w ↦ (nck_ge_two_bounds hq2 w).2.2) x

/-- **Two-sided noncommutative Khintchine inequality for `1 < p ≤ 2` (`thm:gr-nck-general`(ii)):**
for every `1 < p ≤ 2` and every finite family `x : ι → SchattenEnd ℂ K p hp1.le`,
`complexGaussianSecondMoment x` is equivalent to the infimal-convolution norm `nckInfConv x`:
`(√(⌊(p / (p - 1)) / 2⌋₊ + 1))⁻¹ * nckInfConv x ≤ complexGaussianSecondMoment x ≤ nckInfConv x`,
and equivalently `nckInfConv x ≤ √(⌊(p / (p - 1)) / 2⌋₊ + 1) * complexGaussianSecondMoment x`. -/
theorem nck_le_two_bounds {ι : Type*} [Fintype ι] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (x : ι → SchattenEnd ℂ K p hp1.le) :
    let B : ℝ := √((Nat.floor ((p / (p - 1)) / 2) : ℝ) + 1)
    (B⁻¹ * nckInfConv x ≤ complexGaussianSecondMoment x ∧
      complexGaussianSecondMoment x ≤ nckInfConv x) ∧
    nckInfConv x ≤ B * complexGaussianSecondMoment x := by
  intro B
  have hB_pos : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hup := complexGaussianSecondMoment_le_nckInfConv hp1 hp2 x
  have hlow := nckInfConv_le_mul_secondMoment hp1 hp2 x
  refine ⟨⟨?_, hup⟩, hlow⟩
  calc B⁻¹ * nckInfConv x
      ≤ B⁻¹ * (B * complexGaussianSecondMoment x) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.2 hB_pos.le)
    _ = complexGaussianSecondMoment x := inv_mul_cancel_left₀ hB_pos.ne' _

end NckLeTwoBounds

/-! ### Section 2: Unconditional Hilbert-Output Factorization for `1 < a ≤ 2` -/

section HilbertOutputFactorization

/-- **Unconditional Hilbert-output factorization for `1 < a ≤ 2` and `2 ≤ q ≤ ∞`
(`prop:gr-hilbert-factorization`):**
for every `1 < a ≤ 2`, there exists a constant `C_a > 0` depending only on `a` such that for
every pair of complex Hilbert spaces `H, K`, measure space `(M, ν)`, exponent `2 ≤ q ≤ ∞`, and
bounded linear operator `T : H →L[ℂ] Lp ℂ q ν`, there exists a bounded linear extension
`Φ : GammaRadonifying H (SchattenEnd ℂ K a ha1.le) →L[ℂ] Lp (SchattenEnd ℂ K a ha1.le) q ν`
acting on rank-one operators by `rankOne h x ↦ (m ↦ star ((T h) m) • x)` with
`‖Φ‖ ≤ C_a * ‖T‖`. -/
theorem hilbertOutputFactorization {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2) :
    ∃ C_a > 0,
      ∀ {H K M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [MeasurableSpace M] {ν : Measure M} {q : ℝ≥0∞}, 2 ≤ q → [Fact (1 ≤ q)] →
        ∀ (T : H →L[ℂ] Lp ℂ q ν),
          ∃ Φ : GammaRadonifying H (SchattenEnd ℂ K a ha1.le) →L[ℂ]
              Lp (SchattenEnd ℂ K a ha1.le) q ν,
            (∀ h x, (Φ (GammaRadonifying.rankOne h x) : M → SchattenEnd ℂ K a ha1.le) =ᵐ[ν]
              fun m ↦ star ((T h) m) • x) ∧
            ‖Φ‖ ≤ C_a * ‖T‖ := by
  rcases eq_or_lt_of_le ha2 with rfl | ha2_lt
  · refine ⟨1, zero_lt_one, fun {H K M} _ _ _ _ _ _ {ν q} hq _ T ↦ ?_⟩
    rw [one_mul]
    exact hilbertOutputFactorization_two hq T
  · set a' : ℝ := a / (a - 1)
    set C_a : ℝ := √((Nat.floor (a' / 2) : ℝ) + 1)
    have hCa_pos : 0 < C_a := Real.sqrt_pos.2 (by positivity)
    refine ⟨C_a, hCa_pos, fun {H K M} _ _ _ _ _ _ {ν q} hq _ T ↦ ?_⟩
    have ha_conj : a.HolderConjugate a' := .conjExponent ha1
    have ha'2 : 2 ≤ a' := by
      dsimp only [a']
      rw [le_div_iff₀ (sub_pos.2 ha1)]
      linarith
    exact hilbertOutputFactorization_of_nck_le_two ha1 ha2_lt.le hq T hCa_pos.le fun _ x _ hε ↦
      exists_decomp_of_dual_upper ha_conj hCa_pos.le (fun w ↦ (nck_ge_two_bounds ha'2 w).2.2) x hε

end HilbertOutputFactorization

/-! ### Section 3: Gaussian Type `min(p, 2)` and Gaussian Cotype `max(p, 2)` of Schatten Classes -/

section SchattenGaussianTypeCotype

private lemma gauge_schatten_colSquare_le_sqrt_sum_sq {K ι : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype ι]
    {p : ℝ} (hp : 2 ≤ p) (x : ι → SchattenEnd ℂ K p (by linarith)) :
    let hp1 : 1 ≤ p := by linarith
    ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (colSquare fun j ↦ (x j).toContinuousLinearMap)).toReal ≤
      √(∑ j : ι, ‖x j‖ ^ 2) := by
  intro hp1
  have hp_pos : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  have hmem_adj {q : ℝ} {hq1 : 1 ≤ q} {T : K →L[ℂ] K} (hT : IsSchatten q hq1 T) :
      IsSchatten q hq1 (adjoint T) := by
    refine OperatorGauge.mem_finiteSubmodule.2 ?_
    rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
    simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hT
  have hterm_eq (j : ι) :
      (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
        ((adjoint (x j).toContinuousLinearMap).comp (x j).toContinuousLinearMap) =
      ENNReal.ofReal (‖x j‖ ^ 2) := by
    have h1 := gauge_schatten_colSquare_sq hp (fun _ : Unit ↦ (x j).toContinuousLinearMap)
    have hcol1 : colSquare (fun _ : Unit ↦ (x j).toContinuousLinearMap) =
        (x j).toContinuousLinearMap.modulus := by
      rw [ContinuousLinearMap.eq_modulus_iff]
      refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.1 (colSquare_nonneg _), ?_⟩
      rw [colSquare_comp_colSquare]
      simp
    rw [hcol1, gauge_schatten_modulus, ← SchattenSpace.enorm_eq_gauge, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
    simpa only [Fintype.sum_unique] using h1.symm
  have hsum_le :
      (OperatorIdealFamily.schatten ℂ p hp1).gauge
        (colSquare fun j ↦ (x j).toContinuousLinearMap) ^ 2 ≤
      ENNReal.ofReal (∑ j : ι, ‖x j‖ ^ 2) := by
    rw [gauge_schatten_colSquare_sq hp]
    let term (j : ι) : SchattenEnd ℂ K (p / 2) hp2 :=
      ⟨(adjoint (x j).toContinuousLinearMap).comp (x j).toContinuousLinearMap,
        OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp1 hp1 hp2
          (by field_simp [hp_pos.ne']; ring)
          (hmem_adj (x j).mem_finiteSubmodule) (x j).mem_finiteSubmodule⟩
    have hclm : (∑ j : ι, term j).toContinuousLinearMap =
        ∑ j : ι, (adjoint (x j).toContinuousLinearMap).comp (x j).toContinuousLinearMap := by
      let L := OperatorGauge.Carrier.toContinuousLinearMapL
        ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).operatorGauge K K)
      simpa only [L, OperatorIdealFamily.operatorGauge_apply,
        OperatorGauge.Carrier.toContinuousLinearMapL_apply] using map_sum L term Finset.univ
    rw [← hclm, ← SchattenSpace.enorm_eq_gauge, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le Finset.univ term).trans ?_)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [SchattenSpace.norm_def]
    change ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
      ((adjoint (x j).toContinuousLinearMap).comp (x j).toContinuousLinearMap)).toReal ≤ ‖x j‖ ^ 2
    rw [hterm_eq j, ENNReal.toReal_ofReal (sq_nonneg _)]
  have htr : (((OperatorIdealFamily.schatten ℂ p hp1).gauge
      (colSquare fun j ↦ (x j).toContinuousLinearMap)).toReal) ^ 2 ≤ ∑ j : ι, ‖x j‖ ^ 2 := by
    rw [← ENNReal.toReal_pow]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hle
  exact (Real.le_sqrt ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).2 htr

private lemma gauge_schatten_rowSquare_le_sqrt_sum_sq {K ι : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype ι]
    {p : ℝ} (hp : 2 ≤ p) (x : ι → SchattenEnd ℂ K p (by linarith)) :
    let hp1 : 1 ≤ p := by linarith
    ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (rowSquare fun j ↦ (x j).toContinuousLinearMap)).toReal ≤
      √(∑ j : ι, ‖x j‖ ^ 2) := by
  intro hp1
  have h := gauge_schatten_colSquare_le_sqrt_sum_sq hp (fun j ↦ (x j).adjoint)
  simp only [SchattenSpace.toContinuousLinearMap_adjoint, ← rowSquare_eq_colSquare_adjoint,
    SchattenSpace.norm_adjoint] at h
  exact h

/-- **Gaussian type `2` (`2 ≤ p < ∞`) of Schatten classes (`thm:gr-schatten-gaussian-type`):**
for every complete complex Hilbert space `K` and `2 ≤ p`, the Schatten class
`SchattenEnd ℂ K p (by linarith)` has Gaussian type `2` with constant `√(⌊p / 2⌋₊ + 1)`. -/
theorem schatten_hasGaussianType_two_of_ge_two (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p : ℝ} (hp : 2 ≤ p) :
    HasGaussianType (SchattenEnd ℂ K p (by linarith)) 2 (√((Nat.floor (p / 2) : ℝ) + 1)) := by
  set B_p : ℝ := √((Nat.floor (p / 2) : ℝ) + 1)
  refine hasGaussianType_iff.2 ⟨Real.sqrt_nonneg _, fun n x ↦ ?_⟩
  have hup := (nck_ge_two_bounds hp x).2.2
  have hmax : max
      ((OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
        (colSquare fun j ↦ (x j).toContinuousLinearMap)).toReal
      ((OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
        (rowSquare fun j ↦ (x j).toContinuousLinearMap)).toReal ≤
      √(∑ j : Fin n, ‖x j‖ ^ 2) :=
    max_le (gauge_schatten_colSquare_le_sqrt_sum_sq hp x)
      (gauge_schatten_rowSquare_le_sqrt_sum_sq hp x)
  have hrpow : √(∑ j : Fin n, ‖x j‖ ^ 2) = (∑ j : Fin n, ‖x j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    exact congrArg (· ^ (1 / (2 : ℝ)))
      (Finset.sum_congr rfl fun j _ ↦ (Real.rpow_natCast ‖x j‖ 2).symm)
  exact hup.trans ((mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _)).trans_eq
    (congrArg (B_p * ·) hrpow))

/-- **Gaussian cotype `2` (`1 < p ≤ 2`) of Schatten classes (`thm:gr-schatten-gaussian-type`):**
for every complete complex Hilbert space `K` and `1 < p ≤ 2`, the Schatten class
`SchattenEnd ℂ K p hp1.le` has Gaussian cotype `2` with constant
`√(⌊(p / (p - 1)) / 2⌋₊ + 1)`. -/
theorem schatten_hasGaussianCotype_two_of_le_two (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    HasGaussianCotype (SchattenEnd ℂ K p hp1.le) 2
      (√((Nat.floor ((p / (p - 1)) / 2) : ℝ) + 1)) := by
  set q : ℝ := p / (p - 1)
  set C_p : ℝ := √((Nat.floor (q / 2) : ℝ) + 1)
  have hCp_nn : 0 ≤ C_p := Real.sqrt_nonneg _
  have hp_conj : p.HolderConjugate q := .conjExponent hp1
  have hq1 : 1 ≤ q := hp_conj.symm.lt.le
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    rw [le_div_iff₀ (sub_pos.2 hp1)]
    linarith
  have hp_inv_sum : 1 / p + 1 / q = 1 := by
    simpa only [one_div] using hp_conj.inv_add_inv_eq_one
  refine hasGaussianCotype_iff.2 ⟨hCp_nn, fun n x ↦ ?_⟩
  -- Step 1: Finite-rank families by Schatten–Hölder duality against Gaussian type `2` of `S^q`.
  have hfin_case : ∀ r : Fin n → SchattenEnd ℂ K p hp1.le,
      (∀ j, Module.Finite ℂ (LinearMap.range ((r j).toContinuousLinearMap : K →ₗ[ℂ] K))) →
      √(∑ j : Fin n, ‖r j‖ ^ 2) ≤ C_p * complexGaussianSecondMoment r := by
    intro r hr_fin
    set S : ℝ := ∑ j : Fin n, ‖r j‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, Real.sqrt_zero]
      exact mul_nonneg hCp_nn (complexGaussianSecondMoment_nonneg r)
    have hnorming (j : Fin n) := exists_finiteRank_norming_schatten hp_conj (hr_fin j)
    choose A hA_fin hA_gauge hA_tr using hnorming
    let A_car (j : Fin n) : SchattenEnd ℂ K q hq1 :=
      ⟨A j, mem_schatten_of_finiteRank q hq1 (hA_fin j)⟩
    let y : Fin n → SchattenEnd ℂ K q hq1 := fun j ↦ ((‖r j‖ : ℝ) : ℂ) • A_car j
    have hy_sum_le : √(∑ j : Fin n, ‖y j‖ ^ 2) ≤ √S := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
      have hA_norm : ‖A_car j‖ ≤ 1 := by rw [SchattenSpace.norm_def]; exact hA_gauge j
      have hy_norm : ‖y j‖ ≤ ‖r j‖ := by
        dsimp only [y]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (r j))]
        exact mul_le_of_le_one_right (norm_nonneg (r j)) hA_norm
      exact pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
    have hy_moment : complexGaussianSecondMoment y ≤ C_p * √S := by
      have ht := (hasGaussianType_iff.1 (schatten_hasGaussianType_two_of_ge_two K hq2)).2 n y
      have hrpow : (∑ j : Fin n, ‖y j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(∑ j : Fin n, ‖y j‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]
        exact congrArg (· ^ (1 / (2 : ℝ))) (Finset.sum_congr rfl fun j _ ↦ Real.rpow_natCast _ 2)
      rw [hrpow] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left hy_sum_le hCp_nn)
    have htr_sum : (∑ j : Fin n,
          ((adjoint (y j).toContinuousLinearMap).comp
            (r j).toContinuousLinearMap).operatorTrace) = (S : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hclm : (y j).toContinuousLinearMap = ((‖r j‖ : ℝ) : ℂ) • A j :=
        OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
      rw [hclm, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.operatorTrace_smul, hA_tr j,
        ← SchattenSpace.norm_def (r j), ← Complex.ofReal_mul, sq]
    set Ω := EuclideanSpace ℝ (Fin n × Fin 2)
    set μ := stdGaussian Ω
    let Y_fn : Ω → SchattenEnd ℂ K q hq1 := fun g ↦ ∑ j : Fin n, circGauss g j • y j
    let R_fn : Ω → SchattenEnd ℂ K p hp1.le := fun g ↦ ∑ k : Fin n, circGauss g k • r k
    have hY_mem : MemLp Y_fn 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (y j)).comp_memLp' (memLp_circGauss j 2 (by simp))
    have hR_mem : MemLp R_fn 2 μ :=
      memLp_finsetSum Finset.univ fun k _ ↦
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (r k)).comp_memLp' (memLp_circGauss k 2 (by simp))
    have hpair_eq : ∫ g : Ω, ((adjoint (Y_fn g).toContinuousLinearMap).comp
        (R_fn g).toContinuousLinearMap).operatorTrace ∂μ = (S : ℂ) := by
      have htc_jk (j k : Fin n) :
          (adjoint (y j).toContinuousLinearMap).comp (r k).toContinuousLinearMap ∈
            ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
        adjoint_comp_mem_traceClass_of_holder hp1.le hq1 hp_inv_sum (y j).mem_finiteSubmodule
          (r k).mem_finiteSubmodule
      have htoCLM {s_exp : ℝ} {hs : 1 ≤ s_exp} (v : Fin n → SchattenEnd ℂ K s_exp hs) (g : Ω) :
          (∑ j : Fin n, circGauss g j • v j).toContinuousLinearMap =
            ∑ j : Fin n, circGauss g j • (v j).toContinuousLinearMap := by
        let L := OperatorGauge.Carrier.toContinuousLinearMapL
          ((OperatorIdealFamily.schatten ℂ s_exp hs).operatorGauge K K)
        simpa only [L, OperatorGauge.Carrier.toContinuousLinearMapL_apply,
          OperatorGauge.Carrier.toContinuousLinearMap_smul] using
          map_sum L (fun j ↦ circGauss g j • v j) Finset.univ
      have hpt (g : Ω) :
          ((adjoint (Y_fn g).toContinuousLinearMap).comp
              (R_fn g).toContinuousLinearMap).operatorTrace =
            ∑ j : Fin n, ∑ k : Fin n, (conj (circGauss g j) * circGauss g k) *
              ((adjoint (y j).toContinuousLinearMap).comp
                (r k).toContinuousLinearMap).operatorTrace := by
        have hexp_op : (adjoint (Y_fn g).toContinuousLinearMap).comp
            (R_fn g).toContinuousLinearMap =
            ∑ j : Fin n, ∑ k : Fin n, (conj (circGauss g j) * circGauss g k) •
              ((adjoint (y j).toContinuousLinearMap).comp (r k).toContinuousLinearMap) := by
          dsimp only [Y_fn, R_fn]
          rw [htoCLM y g, htoCLM r g, map_sum]; ext v
          simp only [comp_apply, sum_apply, smul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, map_smulₛₗ, smul_apply, smul_smul, mul_comm]
        rw [hexp_op, ContinuousLinearMap.operatorTrace_finset_sum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ContinuousLinearMap.operatorTrace_finset_sum]
          · exact Finset.sum_congr rfl fun k _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
          · intro k _
            exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (htc_jk j k))
              (exists_hilbertBasis ℂ K).choose_spec.choose
        · intro j _
          exact ContinuousLinearMap.HasSummableDiagonalTrace.finset_sum fun k _ ↦
            ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (htc_jk j k))
              (exists_hilbertBasis ℂ K).choose_spec.choose
      have hint_jk (j k : Fin n) : Integrable (fun g : Ω ↦
          (conj (circGauss g j) * circGauss g k) *
            ((adjoint (y j).toContinuousLinearMap).comp
              (r k).toContinuousLinearMap).operatorTrace) μ := by
        have hmc : MemLp (fun g : Ω ↦ conj (circGauss g j)) 2 μ :=
          Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss j 2 (by simp))
        exact (hmc.integrable_mul (memLp_circGauss k 2 (by simp))).mul_const _
      simp_rw [hpt]
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k, ← htr_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_jk j k, Finset.sum_eq_single j]
      · rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_left rfl, one_mul]
      · intro k _ hkj
        rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_right hkj.symm, zero_mul]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hcs := norm_integral_operatorTrace_le_L2 hp1.le hq1 hp_inv_sum hY_mem hR_mem
    rw [hpair_eq, Complex.norm_real, Real.norm_of_nonneg hS_nn] at hcs
    have hmom_eq {s_exp : ℝ} {hs : 1 ≤ s_exp} (v : Fin n → SchattenEnd ℂ K s_exp hs) :
        (∫ g : Ω, ‖∑ j : Fin n, circGauss g j • v j‖ ^ 2 ∂μ).sqrt =
          complexGaussianSecondMoment v := by
      have hsq := complexGaussianSecondMoment_sq v
      simp_rw [← circGauss_def] at hsq
      rw [← hsq, Real.sqrt_sq (complexGaussianSecondMoment_nonneg v)]
    rw [hmom_eq y, hmom_eq r] at hcs
    have hS_split : √S * √S ≤ √S * (C_p * complexGaussianSecondMoment r) := by
      calc √S * √S
          = S := Real.mul_self_sqrt hS_nn
        _ ≤ complexGaussianSecondMoment y * complexGaussianSecondMoment r := hcs
        _ ≤ (C_p * √S) * complexGaussianSecondMoment r :=
            mul_le_mul_of_nonneg_right hy_moment (complexGaussianSecondMoment_nonneg r)
        _ = √S * (C_p * complexGaussianSecondMoment r) := by ring
    exact le_of_mul_le_mul_left hS_split (Real.sqrt_pos.2 hS_pos)
  -- Step 2: Density of finite-rank operators in `SchattenEnd ℂ K p hp1.le`.
  have hrpow : (∑ j : Fin n, ‖x j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(∑ j : Fin n, ‖x j‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    exact congrArg (· ^ (1 / (2 : ℝ))) (Finset.sum_congr rfl fun j _ ↦ Real.rpow_natCast _ 2)
  rw [hrpow]
  let lhs : ℝ → ℝ := fun ε ↦
    √(∑ j : Fin n, (max (‖x j‖ - ε) 0) ^ 2) - C_p * ((n : ℝ) * ε)
  have hbound : ∀ ε > 0, lhs ε ≤ C_p * complexGaussianSecondMoment x := fun ε hε ↦ by
    have hex (j : Fin n) := (x j).exists_finiteRank_norm_sub_lt hε
    choose r hr_fin hr_lt using hex
    have h1 : complexGaussianSecondMoment (x - r) ≤ (n : ℝ) * ε := by
      have ht1 :=
        (hasGaussianType_iff.1 (normedSpace_hasGaussianType_one (SchattenEnd ℂ K p hp1.le))).2
          n (x - r)
      simp only [one_mul, Real.rpow_one, div_one] at ht1
      exact ht1.trans ((Finset.sum_le_sum fun j _ ↦ (hr_lt j).le).trans (by simp))
    have htri_moment : complexGaussianSecondMoment r ≤
        complexGaussianSecondMoment x + (n : ℝ) * ε := by
      have hadd : x + -(x - r) = r := by ext j; simp
      calc complexGaussianSecondMoment r
          = complexGaussianSecondMoment (x + -(x - r)) := by rw [hadd]
        _ ≤ complexGaussianSecondMoment x + complexGaussianSecondMoment (-(x - r)) :=
            complexGaussianSecondMoment_add_le x (-(x - r))
        _ = complexGaussianSecondMoment x + complexGaussianSecondMoment (x - r) := by
            rw [complexGaussianSecondMoment_neg]
        _ ≤ complexGaussianSecondMoment x + (n : ℝ) * ε := add_le_add_right h1 _
    have hlow : √(∑ j : Fin n, (max (‖x j‖ - ε) 0) ^ 2) ≤ √(∑ j : Fin n, ‖r j‖ ^ 2) := by
      refine Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
      refine max_le ?_ (norm_nonneg _)
      have htri : ‖x j‖ ≤ ‖x j - r j‖ + ‖r j‖ := by
        simpa [sub_add_cancel] using norm_add_le (x j - r j) (r j)
      linarith [hr_lt j]
    have hmul := mul_le_mul_of_nonneg_left htri_moment hCp_nn
    linarith [hlow.trans ((hfin_case r hr_fin).trans hmul)]
  have hcont : Continuous lhs :=
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ ↦
      ((continuous_const.sub continuous_id).max continuous_const).pow 2)).sub
      (continuous_const.mul (continuous_const.mul continuous_id))
  have hlhs0 : lhs 0 = √(∑ j : Fin n, ‖x j‖ ^ 2) := by simp [lhs]
  rw [← hlhs0]
  exact le_of_tendsto ((hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    (.of_forall fun k : ℕ ↦ hbound (1 / ((k : ℝ) + 1)) (by positivity))

/-- **Unified Gaussian type `min p 2` of Schatten classes (`1 ≤ p < ∞`,
`thm:gr-schatten-gaussian-type`):**
for every `1 ≤ p < ∞`, there exists a constant `T_p > 0` depending only on `p` such that for
every complete complex Hilbert space `K`, `SchattenEnd ℂ K p hp` has Gaussian type `min p 2`
with constant `T_p`. -/
theorem schatten_hasGaussianType_min {p : ℝ} (hp : 1 ≤ p) :
    ∃ T_p > 0, ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      HasGaussianType (SchattenEnd ℂ K p hp) (min p 2) T_p := by
  rcases le_or_gt p 2 with hp2 | hp2
  · refine ⟨1, zero_lt_one, fun K _ _ _ ↦ ?_⟩
    rw [min_eq_left hp2]
    exact schatten_hasGaussianType_of_le_two K hp hp2
  · refine ⟨√((Nat.floor (p / 2) : ℝ) + 1), Real.sqrt_pos.2 (by positivity), fun K _ _ _ ↦ ?_⟩
    rw [min_eq_right hp2.le]
    exact schatten_hasGaussianType_two_of_ge_two K hp2.le

/-- **Unified Gaussian cotype `max p 2` of Schatten classes (`1 < p < ∞`,
`thm:gr-schatten-gaussian-type`):**
for every `1 < p < ∞`, there exists a constant `C_p > 0` depending only on `p` such that for
every complete complex Hilbert space `K`, `SchattenEnd ℂ K p hp.le` has Gaussian cotype `max p 2`
with constant `C_p`. -/
theorem schatten_hasGaussianCotype_max {p : ℝ} (hp : 1 < p) :
    ∃ C_p > 0, ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      HasGaussianCotype (SchattenEnd ℂ K p hp.le) (max p 2) C_p := by
  rcases le_or_gt p 2 with hp2 | hp2
  · refine ⟨√((Nat.floor ((p / (p - 1)) / 2) : ℝ) + 1), Real.sqrt_pos.2 (by positivity),
      fun K _ _ _ ↦ ?_⟩
    rw [max_eq_right hp2]
    exact schatten_hasGaussianCotype_two_of_le_two K hp hp2
  · refine ⟨1, zero_lt_one, fun K _ _ _ ↦ ?_⟩
    rw [max_eq_left hp2.le]
    exact schatten_hasGaussianCotype_of_ge_two K hp2.le

/-- **Non-vacuity and exponent-sharpness witness on a nontrivial complex Hilbert space:**
on any nontrivial complete complex Hilbert space `K`, `SchattenEnd ℂ K (4 / 3)` is `[Nontrivial]`,
satisfies `HasGaussianType` at `4 / 3` with constant `1` and `HasGaussianCotype` at `2` with
constant `√3`, while `HasGaussianType _ 3 1` and `HasGaussianCotype _ 1 1` both fail. -/
theorem exists_schatten_gaussianType_and_not (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] :
    Nontrivial (SchattenEnd ℂ K (4 / 3) (by norm_num)) ∧
      HasGaussianType (SchattenEnd ℂ K (4 / 3) (by norm_num)) (4 / 3) 1 ∧
      HasGaussianCotype (SchattenEnd ℂ K (4 / 3) (by norm_num)) 2 (√3) ∧
      ¬ HasGaussianType (SchattenEnd ℂ K (4 / 3) (by norm_num)) 3 1 ∧
      ¬ HasGaussianCotype (SchattenEnd ℂ K (4 / 3) (by norm_num)) 1 1 := by
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : K)
  let u : K := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)
  let P : SchattenEnd ℂ K (4 / 3) (by norm_num) :=
    SchattenSpace.rankOne (𝕜 := ℂ) (4 / 3) (by norm_num) u u
  have hP_norm : ‖P‖ = 1 := by rw [SchattenSpace.norm_rankOne, hu_norm, one_mul]
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_norm; norm_num at hP_norm
  have hnt : Nontrivial (SchattenEnd ℂ K (4 / 3) (by norm_num)) := ⟨⟨P, 0, hP_ne⟩⟩
  have htype : HasGaussianType (SchattenEnd ℂ K (4 / 3) (by norm_num)) (4 / 3) 1 :=
    schatten_hasGaussianType_of_le_two K (by norm_num) (by norm_num)
  have hcotype : HasGaussianCotype (SchattenEnd ℂ K (4 / 3) (by norm_num)) 2 (√3) := by
    have h := schatten_hasGaussianCotype_two_of_le_two K (p := 4 / 3) (by norm_num) (by norm_num)
    have hfloor : Nat.floor (((4 : ℝ) / 3 / ((4 : ℝ) / 3 - 1)) / 2) = 2 := by
      rw [show ((4 : ℝ) / 3 / ((4 : ℝ) / 3 - 1)) / 2 = (2 : ℝ) by norm_num]
      norm_num
    rw [hfloor, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
    exact h
  -- Isometric ray embedding `c ↦ c • P` of `ℂ` into `SchattenEnd ℂ K (4 / 3)`:
  let L_in : ℂ →L[ℂ] SchattenEnd ℂ K (4 / 3) (by norm_num) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight P
  have hLin_norm : ‖L_in‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
    simp only [L_in, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      norm_smul, hP_norm, mul_one, one_mul, le_rfl]
  let φ_out : StrongDual ℂ (SchattenEnd ℂ K (4 / 3) (by norm_num)) :=
    LinearMap.mkContinuous
      { toFun X := ⟪u, X.toContinuousLinearMap u⟫_ℂ
        map_add' X Y := by
          simp [OperatorGauge.Carrier.toContinuousLinearMap_add, inner_add_right]
        map_smul' c X := by
          simp [OperatorGauge.Carrier.toContinuousLinearMap_smul, inner_smul_right] }
      1 fun X ↦ by
        rw [one_mul]
        calc ‖⟪u, X.toContinuousLinearMap u⟫_ℂ‖
            ≤ ‖u‖ * ‖X.toContinuousLinearMap u‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖X.toContinuousLinearMap‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (X.toContinuousLinearMap.le_opNorm u) (norm_nonneg u)
          _ = ‖X.toContinuousLinearMap‖ := by rw [hu_norm, one_mul, mul_one]
          _ ≤ ‖X‖ := X.norm_toContinuousLinearMap_le
  have hφ_norm : ‖φ_out‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hφ_P : φ_out P = 1 := by
    change ⟪u, P.toContinuousLinearMap u⟫_ℂ = 1
    rw [SchattenSpace.toContinuousLinearMap_rankOne, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hmom_two : complexGaussianSecondMoment (fun _ : Fin 2 ↦ P) = √2 := by
    have h1 : complexGaussianSecondMoment (fun _ : Fin 2 ↦ P) ≤
        complexGaussianSecondMoment (fun _ : Fin 2 ↦ (1 : ℂ)) := by
      have h := L_in.complexGaussianSecondMoment_comp_le (fun _ : Fin 2 ↦ (1 : ℂ))
      simp only [L_in, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        one_smul] at h
      exact h.trans (mul_le_of_le_one_left (complexGaussianSecondMoment_nonneg _) hLin_norm)
    have h2 : complexGaussianSecondMoment (fun _ : Fin 2 ↦ (1 : ℂ)) ≤
        complexGaussianSecondMoment (fun _ : Fin 2 ↦ P) := by
      have h := φ_out.complexGaussianSecondMoment_comp_le (fun _ : Fin 2 ↦ P)
      simp only [hφ_P] at h
      exact h.trans (mul_le_of_le_one_left (complexGaussianSecondMoment_nonneg _) hφ_norm)
    rw [le_antisymm h1 h2, complexGaussianSecondMoment_innerProductSpace]
    simp
  refine ⟨hnt, htype, hcotype, ?_, ?_⟩
  · intro h3
    have hbd := (hasGaussianType_iff.1 h3).2 2 (fun _ ↦ P)
    rw [hmom_two] at hbd
    simp only [hP_norm, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, one_mul, Real.sqrt_eq_rpow] at hbd
    have hlt : (2 : ℝ) ^ (1 / (3 : ℝ)) < (2 : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    linarith
  · intro h1
    have hbd := (hasGaussianCotype_iff.1 h1).2 2 (fun _ ↦ P)
    rw [hmom_two] at hbd
    simp only [hP_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, div_one, Real.rpow_one, one_mul] at hbd
    have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hbd
    rw [Real.mul_self_sqrt (by norm_num)] at hsq
    norm_num at hsq

end SchattenGaussianTypeCotype

end TauCeti
