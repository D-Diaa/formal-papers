module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyWavelet
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyMaximal

/-!
# 1D Hilbert-Space-Valued Wavelet Square-Function Lower Bound

This module establishes the 1D Hilbert-space-valued wavelet square-function lower bound for all
$0 < p \le 1$: for any complex Hilbert space $H$, finite support $S \subseteq \mathrm{WavIdx}$,
and coefficients $c : \mathrm{WavIdx} \to H$,
$$
  \int_{\mathbb{T}} \Bigl\|\sum_{e \in S} w_e(e^{2\pi i \theta})\, c_e\Bigr\|_H^p \, d\theta
  \;\le\; C_p \int_0^1
    \Bigl(\sum_{e \in S} |I_e|^{-1}\,\|c_e\|_H^2\,\mathbf{1}_{I_e}(t)\Bigr)^{p/2} dt,
$$
where $C_p > 0$ depends only on $p$ (and is uniform over all Hilbert spaces $H$).

## Proof strategy

We partition the nonzero coefficients into disjoint dyadic level layers
$A_m = B_m \setminus B_{m+1}$ where $\Omega_m = \{t \in [0, 1) : S_{\mathrm{wav}}(t) > 2^m\}$ and
$B_m = \{e : |I_e \cap \Omega_m| > |I_e| / 2\}$. Using $p$-subadditivity ($0 < p \le 1$) across
layers, for each layer $m$ we take the maximal dyadic intervals $M_m$ of $A_m$ and split
$\mathbb{T}$ into the doubled-arc exceptional set $E_m$ (controlled by Hilbert Parseval and Young's
inequality) and $E_m^c$ (controlled by $p$-subadditivity and the rapid decay `exists_wavPoly_decay`
at order $M = \lceil 2 / p \rceil + 1$, yielding a convergent geometric tail sum).

## Main declarations

* `PolydiscHardyLower.wavSum`, `PolydiscHardyLower.wavSqFunSq`, `PolydiscHardyLower.wavSqFun`:
  1D Hilbert-valued wavelet sums and associated dyadic square function on $[0, 1)$.
* `PolydiscHardyLower.integral_norm_wavSum_sq`: exact Hilbert-space Parseval identity.
* `PolydiscHardyLower.wavLowerConst`, `PolydiscHardyLower.wavLowerConst_pos`,
  `PolydiscHardyLower.integral_norm_wavSum_rpow_le`: uniform 1D lower bound for all $0 < p \le 1$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore PolydiscHardyWavelet PolydiscHardyMaximal

namespace PolydiscHardyLower

/-! ### Section 1: Wavelet Sums, Square Function, and Hilbert Parseval -/

section WaveletSquareDefs

/-- Finite Hilbert-space-valued wavelet sum `∑ e ∈ S, wavPoly e z • c e`. -/
noncomputable def wavSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset WavIdx) (c : WavIdx → H) (z : ℂ) : H :=
  ∑ e ∈ S, wavPoly e z • c e

/-- Squared dyadic wavelet square function on `ℝ` (supported in `[0, 1)`):
`S_wav(c)(t)^2 = ∑ e ∈ S, (scaleLen e.1.1) * ‖c e‖^2 * 1_{wavInterval e}(t)`. -/
noncomputable def wavSqFunSq {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) (t : ℝ) : ℝ :=
  ∑ e ∈ S, (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t

/-- Dyadic wavelet square function `S_wav(c)(t) = sqrt (wavSqFunSq S c t)`. -/
noncomputable def wavSqFun {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) (t : ℝ) : ℝ :=
  Real.sqrt (wavSqFunSq S c t)

theorem wavSqFunSq_nonneg {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) (t : ℝ) :
    0 ≤ wavSqFunSq S c t :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) t

theorem wavSqFun_nonneg {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) (t : ℝ) :
    0 ≤ wavSqFun S c t :=
  Real.sqrt_nonneg _

@[simp]
theorem wavSqFun_sq {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) (t : ℝ) :
    wavSqFun S c t ^ 2 = wavSqFunSq S c t :=
  Real.sq_sqrt (wavSqFunSq_nonneg S c t)

theorem continuous_wavSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset WavIdx) (c : WavIdx → H) :
    Continuous (wavSum S c) :=
  continuous_finsetSum _ fun e _ ↦ (continuous_wavPoly e).smul continuous_const

theorem measurable_wavSqFunSq {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) :
    Measurable (wavSqFunSq S c) :=
  Finset.measurable_sum S fun e _ ↦
    measurable_const.indicator (measurableSet_wavInterval e)

theorem measurable_wavSqFun {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) :
    Measurable (wavSqFun S c) :=
  (measurable_wavSqFunSq S c).sqrt

theorem wavSqFunSq_le_sum {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) (t : ℝ) :
    wavSqFunSq S c t ≤ ∑ e ∈ S, (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2 :=
  Finset.sum_le_sum fun _ _ ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) t

theorem integrableOn_wavSqFun_rpow {H : Type*} [NormedAddCommGroup H]
    (S : Finset WavIdx) (c : WavIdx → H) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ wavSqFun S c t ^ p) (Set.Ico (0 : ℝ) 1) volume := by
  set M : ℝ := Real.sqrt (∑ e ∈ S, (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2)
  refine Integrable.mono' (integrableOn_const (C := M ^ p) (by simp))
    ((measurable_wavSqFun S c).pow_const p).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (wavSqFun_nonneg S c t) p)]
  exact Real.rpow_le_rpow (wavSqFun_nonneg S c t)
    (Real.sqrt_le_sqrt (wavSqFunSq_le_sum S c t)) hp.le

/-- **Exact Hilbert-space Parseval identity** for finite wavelet sums. -/
theorem integral_norm_wavSum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset WavIdx) (c : WavIdx → H) :
    ∫ θ : AddCircle (1 : ℝ), ‖wavSum S c (circleChar θ)‖ ^ 2 ∂unitCircleMeasure =
      ∑ e ∈ S, ‖c e‖ ^ 2 := by
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ‖wavSum S c (circleChar θ)‖ ^ 2 =
        (∑ e ∈ S, ∑ e' ∈ S,
          (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
            inner ℂ (c e) (c e')).re := fun θ ↦ by
    have hinner : ((‖wavSum S c (circleChar θ)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (wavSum S c (circleChar θ)) (wavSum S c (circleChar θ)) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have hre : ‖wavSum S c (circleChar θ)‖ ^ 2 =
        (inner ℂ (wavSum S c (circleChar θ)) (wavSum S c (circleChar θ))).re := by
      rw [← hinner, Complex.ofReal_re]
    rw [hre]
    congr 1
    unfold wavSum
    rw [sum_inner]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    ring
  simp_rw [hpt]
  have hint_c : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ∑ e ∈ S, ∑ e' ∈ S,
        (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
          inner ℂ (c e) (c e')) unitCircleMeasure :=
    (continuous_finsetSum _ fun e _ ↦ continuous_finsetSum _ fun e' _ ↦
      (((continuous_wavPoly e').comp continuous_circleChar).mul
        (Complex.continuous_conj.comp
          ((continuous_wavPoly e).comp continuous_circleChar))).mul
        continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_comm :
      (∫ θ : AddCircle (1 : ℝ),
        (∑ e ∈ S, ∑ e' ∈ S,
          (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
            inner ℂ (c e) (c e')).re ∂unitCircleMeasure) =
      (∫ θ : AddCircle (1 : ℝ),
        (∑ e ∈ S, ∑ e' ∈ S,
          (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
            inner ℂ (c e) (c e')) ∂unitCircleMeasure).re :=
    Complex.reCLM.integral_comp_comm hint_c
  rw [hre_comm]
  have hsum_int :
      (∫ θ : AddCircle (1 : ℝ),
        ∑ e ∈ S, ∑ e' ∈ S,
          (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
            inner ℂ (c e) (c e') ∂unitCircleMeasure) =
      ∑ e ∈ S, ((‖c e‖ ^ 2 : ℝ) : ℂ) := by
    have hint_outer : ∀ e ∈ S, Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ∑ e' ∈ S,
          (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
            inner ℂ (c e) (c e')) unitCircleMeasure := fun e _ ↦
      (continuous_finsetSum _ fun e' _ ↦
        (((continuous_wavPoly e').comp continuous_circleChar).mul
          (Complex.continuous_conj.comp
            ((continuous_wavPoly e).comp continuous_circleChar))).mul
          continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum S hint_outer]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hint_inner : ∀ e' ∈ S, Integrable (fun θ : AddCircle (1 : ℝ) ↦
        (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
          inner ℂ (c e) (c e')) unitCircleMeasure := fun e' _ ↦
      ((((continuous_wavPoly e').comp continuous_circleChar).mul
        (Complex.continuous_conj.comp
          ((continuous_wavPoly e).comp continuous_circleChar))).mul
        continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum S hint_inner]
    have hinner : ∀ e' ∈ S,
        (∫ θ : AddCircle (1 : ℝ),
          (wavPoly e' (circleChar θ) * starRingEnd ℂ (wavPoly e (circleChar θ))) *
            inner ℂ (c e) (c e') ∂unitCircleMeasure) =
        if e' = e then ((‖c e‖ ^ 2 : ℝ) : ℂ) else 0 := fun e' _ ↦ by
      rw [integral_mul_const, integral_wavPoly_mul_conj]
      split_ifs with h
      · subst h; rw [one_mul, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      · simp
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_eq_single e (fun e' _ hne ↦ by simp [hne]) (fun hnot ↦ absurd he hnot)]
    simp
  rw [hsum_int, ← Complex.ofReal_sum, Complex.ofReal_re]

end WaveletSquareDefs

/-! ### Section 3: Dyadic Interval Injectivity, Maximal Ancestors, and Scale Tail Sum -/

section DyadicGeometry

theorem wavInterval_nonempty (e : WavIdx) : (wavInterval e).Nonempty := by
  refine ⟨(e.1.2 : ℝ) / (scaleLen e.1.1 : ℝ), le_rfl, ?_⟩
  have hL : (0 : ℝ) < (scaleLen e.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  exact div_lt_div_of_pos_right (by linarith) hL

theorem scalePow_zero_eq : scalePow 0 = 2 := by
  have h := scaleLen_eq_two_pow 0
  rw [scaleLen_zero] at h
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) (by simpa using h.symm)

theorem scalePow_succ_eq (j : ℕ) : scalePow (j + 1) = j + 2 := by
  have h := scaleLen_eq_two_pow (j + 1)
  rw [scaleLen_succ] at h
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) h.symm

theorem scalePow_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : scalePow j₁ ≤ scalePow j₂ := by
  cases j₁ with
  | zero =>
    cases j₂ with
    | zero => exact le_rfl
    | succ r => rw [scalePow_zero_eq, scalePow_succ_eq]; omega
  | succ r₁ =>
    cases j₂ with
    | zero => omega
    | succ r₂ => rw [scalePow_succ_eq, scalePow_succ_eq]; omega

theorem scalePow_le_of_wavInterval_subset {e e₀ : WavIdx}
    (h : wavInterval e ⊆ wavInterval e₀) : scalePow e₀.1.1 ≤ scalePow e.1.1 := by
  have hvol := measure_mono (μ := volume) h
  rw [volume_wavInterval, volume_wavInterval] at hvol
  have hle : (1 : ℝ) / (scaleLen e.1.1 : ℝ) ≤ 1 / (scaleLen e₀.1.1 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  have hL : (scaleLen e₀.1.1 : ℝ) ≤ (scaleLen e.1.1 : ℝ) := by
    rwa [one_div_le_one_div (Nat.cast_pos.mpr (scaleLen_pos _))
      (Nat.cast_pos.mpr (scaleLen_pos _))] at hle
  have hLnat : scaleLen e₀.1.1 ≤ scaleLen e.1.1 := Nat.cast_le.mp hL
  rw [scaleLen_eq_two_pow, scaleLen_eq_two_pow] at hLnat
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hLnat

theorem eq_of_wavInterval_subset_of_scale_eq {e e₀ : WavIdx}
    (h : wavInterval e ⊆ wavInterval e₀) (hj : e.1.1 = e₀.1.1) : e = e₀ := by
  have hL : (0 : ℝ) < (scaleLen e.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have hmem : (e.1.2 : ℝ) / (scaleLen e.1.1 : ℝ) ∈ wavInterval e₀ :=
    h ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hL⟩
  have hk1 : e₀.1.2 ≤ e.1.2 := by
    have h1 := hmem.1; rw [← hj] at h1
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hL).mp h1)
  have hk2 : e.1.2 < e₀.1.2 + 1 := by
    have h2 := hmem.2; rw [← hj] at h2
    have := (div_lt_div_iff_of_pos_right hL).mp h2
    exact Nat.cast_lt.mp (by push_cast; exact this)
  exact Subtype.ext (Prod.ext hj (by omega))

theorem wavInterval_eq_of_subset_of_scalePow_eq {e e₀ : WavIdx}
    (h : wavInterval e ⊆ wavInterval e₀) (hp : scalePow e.1.1 = scalePow e₀.1.1) :
    wavInterval e = wavInterval e₀ := by
  have hL_eq : scaleLen e.1.1 = scaleLen e₀.1.1 := by
    rw [scaleLen_eq_two_pow, scaleLen_eq_two_pow, hp]
  have hL : (0 : ℝ) < (scaleLen e.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have hmem : (e.1.2 : ℝ) / (scaleLen e.1.1 : ℝ) ∈ wavInterval e₀ :=
    h ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hL⟩
  have hk1 : e₀.1.2 ≤ e.1.2 := by
    have h1 := hmem.1; rw [← hL_eq] at h1
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hL).mp h1)
  have hk2 : e.1.2 < e₀.1.2 + 1 := by
    have h2 := hmem.2; rw [← hL_eq] at h2
    have := (div_lt_div_iff_of_pos_right hL).mp h2
    exact Nat.cast_lt.mp (by push_cast; exact this)
  have hk : e.1.2 = e₀.1.2 := by omega
  rw [wavInterval_def, wavInterval_def, hL_eq, hk]

theorem abs_wavCenter_sub_le_of_subset {e e₀ : WavIdx}
    (h : wavInterval e ⊆ wavInterval e₀) :
    |wavCenter e - wavCenter e₀| ≤ 1 / (2 * (scaleLen e₀.1.1 : ℝ)) := by
  have hL : (0 : ℝ) < (scaleLen e.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have hL0 : (0 : ℝ) < (scaleLen e₀.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have hmid : ((e.1.2 : ℝ) + 1 / 2) / (scaleLen e.1.1 : ℝ) ∈ wavInterval e := by
    refine ⟨div_le_div_of_nonneg_right (by linarith) hL.le,
      div_lt_div_of_pos_right (by linarith) hL⟩
  have hmid_in := h hmid
  have hmid0 : ((e₀.1.2 : ℝ) + 1 / 2) / (scaleLen e₀.1.1 : ℝ) ∈ wavInterval e₀ := by
    refine ⟨div_le_div_of_nonneg_right (by linarith) hL0.le,
      div_lt_div_of_pos_right (by linarith) hL0⟩
  have hdiff : |((e.1.2 : ℝ) + 1 / 2) / (scaleLen e.1.1 : ℝ) -
      ((e₀.1.2 : ℝ) + 1 / 2) / (scaleLen e₀.1.1 : ℝ)| ≤ 1 / (scaleLen e₀.1.1 : ℝ) := by
    rw [abs_le]
    have hgap : ((e₀.1.2 : ℝ) + 1) / (scaleLen e₀.1.1 : ℝ) -
        (e₀.1.2 : ℝ) / (scaleLen e₀.1.1 : ℝ) = 1 / (scaleLen e₀.1.1 : ℝ) := by
      field_simp [hL0.ne']; ring
    constructor <;> linarith [hmid_in.1, hmid_in.2, hmid0.1, hmid0.2, hgap]
  have hhalf : wavCenter e - wavCenter e₀ =
      (((e.1.2 : ℝ) + 1 / 2) / (scaleLen e.1.1 : ℝ) -
       ((e₀.1.2 : ℝ) + 1 / 2) / (scaleLen e₀.1.1 : ℝ)) / 2 := by
    rw [wavCenter_def, wavCenter_def]; field_simp [hL.ne', hL0.ne']
  rw [hhalf, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  calc
    _ ≤ (1 / (scaleLen e₀.1.1 : ℝ)) / 2 := div_le_div_of_nonneg_right hdiff zero_le_two
    _ = 1 / (2 * (scaleLen e₀.1.1 : ℝ)) := by ring

/-- Inclusion-maximal wavelet indices inside a finite set `T` (breaking `j = 0` vs `j = 1`
equal-interval ties in favor of the smaller scale index `e.1.1`). -/
noncomputable def maxIdx (T : Finset WavIdx) : Finset WavIdx :=
  @Finset.filter _ (fun e ↦ ∀ e' ∈ T, wavInterval e ⊆ wavInterval e' → e.1.1 ≤ e'.1.1)
    (Classical.decPred _) T

@[simp]
theorem mem_maxIdx_iff (T : Finset WavIdx) {e : WavIdx} :
    e ∈ maxIdx T ↔ e ∈ T ∧ ∀ e' ∈ T, wavInterval e ⊆ wavInterval e' → e.1.1 ≤ e'.1.1 := by
  unfold maxIdx
  exact @Finset.mem_filter _ _ (Classical.decPred _) T e

theorem maxIdx_subset (T : Finset WavIdx) : maxIdx T ⊆ T := fun _ h ↦
  (mem_maxIdx_iff T).mp h |>.1

/-- Every element of a finite set `T : Finset WavIdx` has its interval contained in the interval of
some maximal element `e₀ ∈ maxIdx T`. -/
theorem exists_mem_maxIdx_subset (T : Finset WavIdx) {e : WavIdx} (he : e ∈ T) :
    ∃ e₀ ∈ maxIdx T, wavInterval e ⊆ wavInterval e₀ := by
  suffices h : ∀ n : ℕ, ∀ x ∈ T, x.1.1 ≤ n →
      ∃ e₀ ∈ maxIdx T, wavInterval x ⊆ wavInterval e₀ from h e.1.1 e he le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx hx0
    refine ⟨x, (mem_maxIdx_iff T).mpr ⟨hx, fun e' _ _ ↦ by omega⟩, Subset.rfl⟩
  | succ m ih =>
    intro x hx hxm
    by_cases hmax : ∀ e' ∈ T, wavInterval x ⊆ wavInterval e' → x.1.1 ≤ e'.1.1
    · exact ⟨x, (mem_maxIdx_iff T).mpr ⟨hx, hmax⟩, Subset.rfl⟩
    · push Not at hmax
      obtain ⟨e', he', hsub, hlt⟩ := hmax
      obtain ⟨e₀, he₀, hsub'⟩ := ih e' he' (by omega)
      exact ⟨e₀, he₀, hsub.trans hsub'⟩

theorem pairwiseDisjoint_maxIdx (T : Finset WavIdx) :
    Set.PairwiseDisjoint (↑(maxIdx T) : Set WavIdx) wavInterval := by
  intro e₁ he₁ e₂ he₂ hne
  simp only [Finset.mem_coe, mem_maxIdx_iff] at he₁ he₂
  rcases wavInterval_dyadic_dichotomy e₁ e₂ with hdisj | h12 | h21
  · exact hdisj
  · exfalso; apply hne
    have hle1 : e₁.1.1 ≤ e₂.1.1 := he₁.2 e₂ he₂.1 h12
    have hp_eq : scalePow e₁.1.1 = scalePow e₂.1.1 :=
      le_antisymm (scalePow_mono hle1) (scalePow_le_of_wavInterval_subset h12)
    have heq_I : wavInterval e₁ = wavInterval e₂ :=
      wavInterval_eq_of_subset_of_scalePow_eq h12 hp_eq
    have hle2 : e₂.1.1 ≤ e₁.1.1 := he₂.2 e₁ he₁.1 heq_I.symm.subset
    exact eq_of_wavInterval_subset_of_scale_eq h12 (le_antisymm hle1 hle2)
  · exfalso; apply hne
    have hle2 : e₂.1.1 ≤ e₁.1.1 := he₂.2 e₁ he₁.1 h21
    have hp_eq : scalePow e₂.1.1 = scalePow e₁.1.1 :=
      le_antisymm (scalePow_mono hle2) (scalePow_le_of_wavInterval_subset h21)
    have heq_I : wavInterval e₂ = wavInterval e₁ :=
      wavInterval_eq_of_subset_of_scalePow_eq h21 hp_eq
    have hle1 : e₁.1.1 ≤ e₂.1.1 := he₁.2 e₂ he₂.1 heq_I.symm.subset
    exact (eq_of_wavInterval_subset_of_scale_eq h21 (le_antisymm hle2 hle1)).symm

/-- Geometric scale-tail bound for intervals contained in a fixed dyadic interval `wavInterval e₀`:
`∑_{e ∈ T, I_e ⊆ I_{e₀}} L_{e₀} / L_e^2 ≤ 4 / L_{e₀}`. -/
theorem sum_scaleLen_ratio_of_subset (T : Finset WavIdx) (e₀ : WavIdx) :
    ∑ e ∈ @Finset.filter _ (fun e ↦ wavInterval e ⊆ wavInterval e₀) (Classical.decPred _) T,
      (scaleLen e₀.1.1 : ℝ) / ((scaleLen e.1.1 : ℝ) ^ 2) ≤
      4 / (scaleLen e₀.1.1 : ℝ) := by
  classical
  set F := T.filter (fun e ↦ wavInterval e ⊆ wavInterval e₀)
  set N : ℕ := (F.image (fun e ↦ scalePow e.1.1 - scalePow e₀.1.1)).sup id + 1
  have hmem_range : ∀ e ∈ F, scalePow e.1.1 - scalePow e₀.1.1 ∈ Finset.range N := fun e he ↦ by
    rw [Finset.mem_range]
    have hle : scalePow e.1.1 - scalePow e₀.1.1 ≤
        (F.image (fun e ↦ scalePow e.1.1 - scalePow e₀.1.1)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ he)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmem_range]
  have hlevel : ∀ k ∈ Finset.range N,
      (∑ e ∈ F.filter (fun e ↦ scalePow e.1.1 - scalePow e₀.1.1 = k),
        (scaleLen e₀.1.1 : ℝ) / ((scaleLen e.1.1 : ℝ) ^ 2)) ≤
      (2 / (scaleLen e₀.1.1 : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
    intro k _
    set Fk := F.filter (fun e ↦ scalePow e.1.1 - scalePow e₀.1.1 = k)
    have hscale : ∀ e ∈ Fk, scaleLen e.1.1 = 2 ^ k * scaleLen e₀.1.1 := fun e he ↦ by
      simp only [Fk, F, Finset.mem_filter] at he
      have hge := scalePow_le_of_wavInterval_subset he.1.2
      have hpeq : scalePow e.1.1 = k + scalePow e₀.1.1 := by omega
      rw [scaleLen_eq_two_pow, scaleLen_eq_two_pow, hpeq, pow_add]
    have hcard_part : ∀ (P : WavIdx → Prop) [DecidablePred P],
        (∀ e₁ ∈ Fk.filter P, ∀ e₂ ∈ Fk.filter P, e₁.1.1 = e₂.1.1) →
        ((Fk.filter P).card : ℝ) ≤ (2 : ℝ) ^ k := fun P _ hsame ↦ by
      have hdisj : Set.PairwiseDisjoint (↑(Fk.filter P) : Set WavIdx) wavInterval := by
        intro e₁ he₁ e₂ he₂ hne
        have hj : e₁.1.1 = e₂.1.1 := hsame e₁ (Finset.mem_coe.mp he₁) e₂ (Finset.mem_coe.mp he₂)
        rcases wavInterval_dyadic_dichotomy e₁ e₂ with h | h12 | h21
        · exact h
        · exact absurd (eq_of_wavInterval_subset_of_scale_eq h12 hj) hne
        · exact absurd (eq_of_wavInterval_subset_of_scale_eq h21 hj.symm).symm hne
      have hunion_sub : (⋃ e ∈ Fk.filter P, wavInterval e) ⊆ wavInterval e₀ :=
        Set.iUnion₂_subset fun e he ↦
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
      have hmeas : ∑ e ∈ Fk.filter P, volume (wavInterval e) ≤ volume (wavInterval e₀) := by
        rw [← measure_biUnion_finset hdisj (fun e _ ↦ measurableSet_wavInterval e)]
        exact measure_mono hunion_sub
      have hsum_eq : ∑ e ∈ Fk.filter P, volume (wavInterval e) =
          ENNReal.ofReal (((Fk.filter P).card : ℝ) / ((2 : ℝ) ^ k * (scaleLen e₀.1.1 : ℝ))) := by
        have hterm : ∀ e ∈ Fk.filter P, volume (wavInterval e) =
            ENNReal.ofReal (1 / ((2 : ℝ) ^ k * (scaleLen e₀.1.1 : ℝ))) := fun e he ↦ by
          rw [volume_wavInterval, hscale e (Finset.mem_filter.mp he).1]; push_cast; rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
      rw [hsum_eq, volume_wavInterval, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
      have hL0 : (0 : ℝ) < (scaleLen e₀.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [div_le_div_iff₀ (mul_pos h2k hL0) hL0] at hmeas
      nlinarith
    have hcard : (Fk.card : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have hsplit_card : Fk.card =
          (Fk.filter (fun e ↦ e.1.1 = 0)).card + (Fk.filter (fun e ↦ e.1.1 ≠ 0)).card := by
        simpa [not_not] using (Finset.card_filter_add_card_filter_not (s := Fk)
          (p := fun e ↦ e.1.1 = 0)).symm
      have hc0 : ((Fk.filter (fun e ↦ e.1.1 = 0)).card : ℝ) ≤ (2 : ℝ) ^ k :=
        hcard_part _ fun e₁ h1 e₂ h2 ↦
          (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
      have hc1 : ((Fk.filter (fun e ↦ e.1.1 ≠ 0)).card : ℝ) ≤ (2 : ℝ) ^ k :=
        hcard_part _ fun e₁ h1 e₂ h2 ↦ by
          have hf1 := Finset.mem_filter.mp h1
          have hf2 := Finset.mem_filter.mp h2
          have hp1 := (Finset.mem_filter.mp hf1.1).2
          have hp2 := (Finset.mem_filter.mp hf2.1).2
          have hge1 := scalePow_le_of_wavInterval_subset
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf1.1).1).2
          have hge2 := scalePow_le_of_wavInterval_subset
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf2.1).1).2
          have hpeq : scalePow e₁.1.1 = scalePow e₂.1.1 := by omega
          cases hj1 : e₁.1.1 with
          | zero => exact absurd hj1 hf1.2
          | succ r₁ =>
            cases hj2 : e₂.1.1 with
            | zero => exact absurd hj2 hf2.2
            | succ r₂ =>
              rw [hj1, hj2, scalePow_succ_eq, scalePow_succ_eq] at hpeq
              omega
      have : (Fk.card : ℝ) = ((Fk.filter (fun e ↦ e.1.1 = 0)).card : ℝ) +
          ((Fk.filter (fun e ↦ e.1.1 ≠ 0)).card : ℝ) := by exact_mod_cast hsplit_card
      linarith
    have hterm_eq : ∀ e ∈ Fk,
        (scaleLen e₀.1.1 : ℝ) / ((scaleLen e.1.1 : ℝ) ^ 2) =
          1 / ((2 : ℝ) ^ (2 * k) * (scaleLen e₀.1.1 : ℝ)) := fun e he ↦ by
      rw [hscale e he]
      have hL0 : (scaleLen e₀.1.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (scaleLen_pos _).ne'
      push_cast
      rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul], mul_pow]
      field_simp [hL0]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    have hL0 : (0 : ℝ) < (scaleLen e₀.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
    calc
      (Fk.card : ℝ) * (1 / ((2 : ℝ) ^ (2 * k) * (scaleLen e₀.1.1 : ℝ)))
          ≤ (2 * (2 : ℝ) ^ k) * (1 / ((2 : ℝ) ^ (2 * k) * (scaleLen e₀.1.1 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 / (scaleLen e₀.1.1 : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
            rw [one_div_pow, show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
              rw [two_mul, pow_add]]
            field_simp [hL0.ne']
  calc
    ∑ k ∈ Finset.range N, ∑ e ∈ F.filter (fun e ↦ scalePow e.1.1 - scalePow e₀.1.1 = k),
        (scaleLen e₀.1.1 : ℝ) / ((scaleLen e.1.1 : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, (2 / (scaleLen e₀.1.1 : ℝ)) * ((1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum hlevel
    _ = (2 / (scaleLen e₀.1.1 : ℝ)) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]
    _ ≤ (2 / (scaleLen e₀.1.1 : ℝ)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
          have hgeom : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
          linarith
    _ = 4 / (scaleLen e₀.1.1 : ℝ) := by ring

end DyadicGeometry

/-! ### Section 4: `p`-Subadditivity, Young's Inequality, and Layer-Cake Bound -/

section ElementaryInequalities

theorem rpow_add_le_add_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, hp0.ne']
  · have h1 : (a / (a + b)) ^ (1 : ℝ) ≤ (a / (a + b)) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hab.le)
        ((div_le_one hab).mpr (by linarith)) hp0.le hp1
    have h2 : (b / (a + b)) ^ (1 : ℝ) ≤ (b / (a + b)) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hab.le)
        ((div_le_one hab).mpr (by linarith)) hp0.le hp1
    rw [Real.rpow_one, Real.div_rpow ha hab.le] at h1
    rw [Real.rpow_one, Real.div_rpow hb hab.le] at h2
    have hsum : (1 : ℝ) ≤ a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
      linarith
    rw [← add_div, one_le_div (Real.rpow_pos_of_pos hab p)] at hsum
    exact hsum

theorem norm_sum_rpow_le {ι E : Type*} [SeminormedAddCommGroup E] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc
      ‖f a + ∑ i ∈ s, f i‖ ^ p
          ≤ (‖f a‖ + ‖∑ i ∈ s, f i‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le
      _ ≤ ‖f a‖ ^ p + ‖∑ i ∈ s, f i‖ ^ p :=
            rpow_add_le_add_rpow hp0 hp1 (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖f a‖ ^ p + ∑ i ∈ s, ‖f i‖ ^ p := add_le_add le_rfl ih

theorem rpow_le_one_add_sq_div {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) :
    a ^ p ≤ t ^ p * (1 + a ^ 2 / t ^ 2) := by
  set x : ℝ := (a / t) ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx_rpow : x ^ (p / 2) ≤ 1 + x := by
    rcases le_or_gt x 1 with hle | hgt
    · have : x ^ (p / 2) ≤ 1 ^ (p / 2) := Real.rpow_le_rpow hx0 hle (by positivity)
      rw [Real.one_rpow] at this; linarith
    · have : x ^ (p / 2) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
      rw [Real.rpow_one] at this; linarith
  have hlhs : x ^ (p / 2) = a ^ p / t ^ p := by
    dsimp [x]
    rw [← Real.rpow_natCast (a / t) 2, ← Real.rpow_mul (div_nonneg ha ht.le),
      Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring, Real.div_rpow ha ht.le]
  have hrhs : 1 + x = 1 + a ^ 2 / t ^ 2 := by dsimp [x]; rw [div_pow]
  rw [hlhs, hrhs, div_le_iff₀ (Real.rpow_pos_of_pos ht p)] at hx_rpow
  linarith

/-- Discrete dyadic layer-cake upper bound on `[0, 1)`. -/
theorem sum_two_zpow_mul_volume_le {p : ℝ} (hp0 : 0 < p) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ t, 0 ≤ g t)
    (hg_int : IntegrableOn (fun t ↦ g t ^ p) (Set.Ico (0 : ℝ) 1) volume)
    (m_min m_max : ℤ) :
    ∑ m ∈ Finset.Icc m_min m_max,
        ((2 : ℝ) ^ m) ^ p *
          (volume {t ∈ Set.Ico (0 : ℝ) 1 | (2 : ℝ) ^ m < g t}).toReal ≤
      (1 / (1 - (2 : ℝ) ^ (-p))) * ∫ t in Set.Ico (0 : ℝ) 1, g t ^ p := by
  have hq_lt : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hp0)
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr hq_lt
  have hpt : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (∑ m ∈ Finset.Icc m_min m_max,
        ({t : ℝ | (2 : ℝ) ^ m < g t}).indicator (fun _ ↦ ((2 : ℝ) ^ m) ^ p) t) ≤
      (1 / (1 - (2 : ℝ) ^ (-p))) * g t ^ p := by
    intro t _
    set S_t := (Finset.Icc m_min m_max).filter (fun m ↦ (2 : ℝ) ^ m < g t)
    have hrew : (∑ m ∈ Finset.Icc m_min m_max,
        ({t : ℝ | (2 : ℝ) ^ m < g t}).indicator (fun _ ↦ ((2 : ℝ) ^ m) ^ p) t) =
        ∑ m ∈ S_t, ((2 : ℝ) ^ m) ^ p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : (2 : ℝ) ^ m < g t
      · simp [hm]
      · simp [hm]
    rw [hrew]
    rcases S_t.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (hg_nn t) p)
    · set mstar : ℤ := S_t.max' hne
      have hmstar_mem : mstar ∈ S_t := Finset.max'_mem S_t hne
      have hmstar_lt : (2 : ℝ) ^ mstar < g t := (Finset.mem_filter.mp hmstar_mem).2
      have hmstar_ge : m_min ≤ mstar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmstar_mem).1).1
      set K : ℕ := (mstar - m_min).toNat + 1
      have hinj : ∀ m ∈ S_t, (mstar - m).toNat ∈ Finset.range K := fun m hm ↦ by
        rw [Finset.mem_range]
        have h1 : m ≤ mstar := Finset.le_max' S_t m hm
        have h2 : m_min ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        omega
      have hterm_eq : ∀ m ∈ S_t,
          ((2 : ℝ) ^ m) ^ p = ((2 : ℝ) ^ mstar) ^ p * ((2 : ℝ) ^ (-p)) ^ ((mstar - m).toNat) := by
        intro m hm
        have h1 : m ≤ mstar := Finset.le_max' S_t m hm
        set k : ℕ := (mstar - m).toNat
        have hmeq : m = mstar - (k : ℤ) := by omega
        have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ mstar * ((2 : ℝ) ^ (-(k : ℝ))) := by
          rw [hmeq, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, Real.rpow_neg zero_le_two,
            Real.rpow_natCast, div_eq_mul_inv]
        rw [hpow, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) k,
          ← Real.rpow_mul zero_le_two]
        congr 2; ring
      have hsum_le : ∑ m ∈ S_t, ((2 : ℝ) ^ m) ^ p ≤
          ∑ k ∈ Finset.range K, ((2 : ℝ) ^ mstar) ^ p * ((2 : ℝ) ^ (-p)) ^ k := by
        rw [Finset.sum_congr rfl hterm_eq]
        have hmap : ∑ m ∈ S_t, ((2 : ℝ) ^ mstar) ^ p * ((2 : ℝ) ^ (-p)) ^ ((mstar - m).toNat) =
            ∑ k ∈ S_t.image (fun m ↦ (mstar - m).toNat),
              ((2 : ℝ) ^ mstar) ^ p * ((2 : ℝ) ^ (-p)) ^ k := by
          symm
          refine Finset.sum_image fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
          have hle1 : m₁ ≤ mstar := Finset.le_max' S_t m₁ hm₁
          have hle2 : m₂ ≤ mstar := Finset.le_max' S_t m₂ hm₂
          omega
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hinj) fun k _ _ ↦ by positivity
      calc
        ∑ m ∈ S_t, ((2 : ℝ) ^ m) ^ p
            ≤ ∑ k ∈ Finset.range K, ((2 : ℝ) ^ mstar) ^ p * ((2 : ℝ) ^ (-p)) ^ k := hsum_le
        _ = ((2 : ℝ) ^ mstar) ^ p * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-p)) ^ k := by
              rw [← Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ mstar) ^ p * (1 / (1 - (2 : ℝ) ^ (-p))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq hq_lt.ne]
              have hnn : 0 ≤ ((2 : ℝ) ^ (-p)) ^ K := by positivity
              rw [show (((2 : ℝ) ^ (-p)) ^ K - 1) / ((2 : ℝ) ^ (-p) - 1) =
                  (1 - ((2 : ℝ) ^ (-p)) ^ K) / (1 - (2 : ℝ) ^ (-p)) by
                field_simp [h1q_pos.ne', (sub_neg.mpr hq_lt).ne]; ring]
              exact div_le_div_of_nonneg_right (by linarith) h1q_pos.le
        _ ≤ (1 / (1 - (2 : ℝ) ^ (-p))) * g t ^ p := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hmstar_lt.le hp0.le) (by positivity)
  have hint_m : ∀ m ∈ Finset.Icc m_min m_max,
      IntegrableOn (({t : ℝ | (2 : ℝ) ^ m < g t}).indicator (fun _ ↦ ((2 : ℝ) ^ m) ^ p))
        (Set.Ico (0 : ℝ) 1) volume := fun m _ ↦
    ((integrableOn_const (C := ((2 : ℝ) ^ m) ^ p) (by simp)).indicator
      (measurableSet_lt measurable_const hg_meas))
  have hlhs_int :
      (∫ t in Set.Ico (0 : ℝ) 1,
        ∑ m ∈ Finset.Icc m_min m_max,
          ({t : ℝ | (2 : ℝ) ^ m < g t}).indicator (fun _ ↦ ((2 : ℝ) ^ m) ^ p) t) =
      ∑ m ∈ Finset.Icc m_min m_max,
        ((2 : ℝ) ^ m) ^ p *
          (volume {t ∈ Set.Ico (0 : ℝ) 1 | (2 : ℝ) ^ m < g t}).toReal := by
    rw [integral_finsetSum _ fun m hm ↦ hint_m m hm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_set : MeasurableSet {t : ℝ | (2 : ℝ) ^ m < g t} :=
      measurableSet_lt measurable_const hg_meas
    rw [integral_indicator hm_set, Measure.restrict_restrict hm_set,
      setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    congr 3
    ext t; exact and_comm
  rw [← hlhs_int, ← integral_const_mul]
  exact setIntegral_mono_on
    (integrable_finsetSum _ fun m hm ↦ hint_m m hm)
    (hg_int.const_mul _) measurableSet_Ico hpt

end ElementaryInequalities

/-! ### Section 5: Uniform 1D Hilbert-Space-Valued Lower Bound -/

section MainLowerBound

/-- Explicit constant `wavLowerConst p` for the 1D wavelet square-function lower bound. -/
noncomputable def wavLowerConst (p : ℝ) : ℝ :=
  let M := Nat.ceil (2 / p) + 1
  let Cb := (exists_wavPoly_decay M).choose
  (32 + 32 * (2 * Cb) ^ p) / (1 - (2 : ℝ) ^ (-p))

theorem wavLowerConst_pos {p : ℝ} (hp0 : 0 < p) : 0 < wavLowerConst p := by
  unfold wavLowerConst
  have hCb : 0 ≤ (exists_wavPoly_decay (Nat.ceil (2 / p) + 1)).choose :=
    (exists_wavPoly_decay (Nat.ceil (2 / p) + 1)).choose_spec.1
  have hq_lt : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hp0)
  have hnum : 0 < 32 + 32 * (2 * (exists_wavPoly_decay (Nat.ceil (2 / p) + 1)).choose) ^ p := by
    have : 0 ≤ 32 * (2 * (exists_wavPoly_decay (Nat.ceil (2 / p) + 1)).choose) ^ p := by positivity
    linarith
  exact div_pos hnum (sub_pos.mpr hq_lt)

/-- **Uniform 1D Hilbert-space-valued wavelet square-function lower bound**: for every `0 < p ≤ 1`,
every complex Hilbert space `H`, every finite `S : Finset WavIdx`, and every `c : WavIdx → H`,
`∫ ‖wavSum S c (circleChar θ)‖ ^ p ∂unitCircleMeasure ≤`
`wavLowerConst p * ∫_{0}^{1} wavSqFun S c t ^ p dt`. -/
theorem integral_norm_wavSum_rpow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (S : Finset WavIdx) (c : WavIdx → H) :
    ∫ θ : AddCircle (1 : ℝ), ‖wavSum S c (circleChar θ)‖ ^ p ∂unitCircleMeasure ≤
      wavLowerConst p * ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S c t ^ p := by
  classical
  set S₀ : Finset WavIdx := S.filter (fun e ↦ c e ≠ 0)
  have hsum_eq : ∀ z : ℂ, wavSum S c z = wavSum S₀ c z := fun z ↦ by
    unfold wavSum
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
    simp only [S₀, Finset.mem_filter, not_and, not_not] at hnot
    rw [hnot he, smul_zero]
  rcases S₀.eq_empty_or_nonempty with hS₀_empty | hS₀_ne
  · have hzero : ∀ θ : AddCircle (1 : ℝ), ‖wavSum S c (circleChar θ)‖ ^ p = 0 := fun θ ↦ by
      rw [hsum_eq, hS₀_empty, wavSum, Finset.sum_empty, norm_zero, Real.zero_rpow hp0.ne']
    simp_rw [hzero]
    rw [integral_zero]
    exact mul_nonneg (wavLowerConst_pos hp0).le
      (setIntegral_nonneg measurableSet_Ico fun t _ ↦ Real.rpow_nonneg (wavSqFun_nonneg S c t) p)
  -- Setup decay order M = ⌈2 / p⌉ + 1 (so M * p ≥ 2) and decay constant Cb
  set M : ℕ := Nat.ceil (2 / p) + 1
  set Cb : ℝ := (exists_wavPoly_decay M).choose
  have hCb_nn : 0 ≤ Cb := (exists_wavPoly_decay M).choose_spec.1
  have hCb : ∀ (e : WavIdx) (θ : AddCircle (1 : ℝ)),
      ‖wavPoly e (circleChar θ)‖ ≤
        Cb * Real.sqrt (scaleLen e.1.1 : ℝ) *
          (1 / (1 + (scaleLen e.1.1 : ℝ) * ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M +
           1 / (1 + (scaleLen e.1.1 : ℝ) * ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖) ^ M) :=
    (exists_wavPoly_decay M).choose_spec.2
  have hMp : (2 : ℝ) ≤ (M : ℝ) * p := by
    have h1 : 2 / p ≤ (Nat.ceil (2 / p) : ℝ) := Nat.le_ceil (2 / p)
    have h2 : 2 / p ≤ (M : ℝ) := h1.trans (by dsimp [M]; push_cast; linarith)
    exact (div_le_iff₀ hp0).mp h2
  -- Define dyadic superlevel sets Ω m and index layers B m, A m
  let Ω : ℤ → Set ℝ := fun m ↦ {t ∈ Set.Ico (0 : ℝ) 1 | (2 : ℝ) ^ m < wavSqFun S c t}
  have hΩ_meas : ∀ m : ℤ, MeasurableSet (Ω m) := fun m ↦
    measurableSet_Ico.inter (measurableSet_lt measurable_const (measurable_wavSqFun S c))
  have hΩ_sub : ∀ m : ℤ, Ω m ⊆ Set.Ico (0 : ℝ) 1 := fun m _ ht ↦ ht.1
  have hΩ_fin : ∀ m : ℤ, volume (Ω m) ≠ ∞ := fun m ↦
    ne_top_of_le_ne_top (by simp) (measure_mono (hΩ_sub m))
  have hΩ_anti : ∀ {m₁ m₂ : ℤ}, m₁ ≤ m₂ → Ω m₂ ⊆ Ω m₁ := fun hle t ht ↦
    ⟨ht.1, lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num) hle) ht.2⟩
  let B : ℤ → Finset WavIdx := fun m ↦
    S₀.filter fun e ↦ (volume (wavInterval e)).toReal / 2 < (volume (wavInterval e ∩ Ω m)).toReal
  have hB_anti : ∀ {m₁ m₂ : ℤ}, m₁ ≤ m₂ → B m₂ ⊆ B m₁ := fun hle e he ↦ by
    simp only [B, Finset.mem_filter] at he ⊢
    refine ⟨he.1, lt_of_lt_of_le he.2 ?_⟩
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hΩ_fin _) (measure_mono Set.inter_subset_right))
      (measure_mono (Set.inter_subset_inter_right _ (hΩ_anti hle)))
  let A : ℤ → Finset WavIdx := fun m ↦ B m \ B (m + 1)
  -- Find finite integer range [m_min, m_max] covering all layers
  set a_min : ℝ := S₀.inf' hS₀_ne (fun e ↦ Real.sqrt (scaleLen e.1.1 : ℝ) * ‖c e‖)
  have ha_min_pos : 0 < a_min := by
    rw [Finset.lt_inf'_iff]
    intro e he
    have hc_ne : c e ≠ 0 := (Finset.mem_filter.mp he).2
    exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (scaleLen_pos _)))
      (norm_pos_iff.mpr hc_ne)
  obtain ⟨m_min, hm_min⟩ : ∃ m : ℤ, (2 : ℝ) ^ m < a_min := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / a_min)
    refine ⟨-(n : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) ha_min_pos]
    have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    linarith [show a_min⁻¹ = 1 / a_min by rw [one_div]]
  set a_max : ℝ := Real.sqrt (∑ e ∈ S, (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2)
  obtain ⟨m_max, hm_max⟩ : ∃ m : ℤ, m_min ≤ m ∧ a_max < (2 : ℝ) ^ (m + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max a_max ((2 : ℝ) ^ m_min))
    refine ⟨max m_min (n : ℤ), le_max_left _ _, ?_⟩
    have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : a_max < (2 : ℝ) ^ (n : ℤ) := by
      rw [zpow_natCast]; exact lt_of_le_of_lt (le_max_left _ _) (hn.trans hlt)
    have h2 : (2 : ℝ) ^ (n : ℤ) ≤ (2 : ℝ) ^ (max m_min (n : ℤ) + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hB_min : B m_min = S₀ := by
    ext e
    simp only [B, Finset.mem_filter, and_iff_left_iff_imp]
    intro he
    have heS : e ∈ S := (Finset.mem_filter.mp he).1
    have hsub_Ω : wavInterval e ⊆ Ω m_min := fun t ht ↦ by
      refine ⟨wavInterval_subset_Ico e ht, lt_of_lt_of_le hm_min ?_⟩
      have h1 : a_min ≤ Real.sqrt (scaleLen e.1.1 : ℝ) * ‖c e‖ := Finset.inf'_le _ he
      have h2 : (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2 ≤ wavSqFunSq S c t := by
        unfold wavSqFunSq
        have hterm : (wavInterval e).indicator
            (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t =
            (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2 := Set.indicator_of_mem ht _
        rw [← hterm]
        exact Finset.single_le_sum
          (f := fun e' ↦ (wavInterval e').indicator
            (fun _ ↦ (scaleLen e'.1.1 : ℝ) * ‖c e'‖ ^ 2) t)
          (fun e' _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) t) heS
      have h3 : Real.sqrt (scaleLen e.1.1 : ℝ) * ‖c e‖ ≤ wavSqFun S c t := by
        unfold wavSqFun
        rw [← Real.sqrt_sq (norm_nonneg (c e)), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt h2
      exact h1.trans h3
    rw [Set.inter_eq_left.mpr hsub_Ω, volume_wavInterval_toReal]
    have hpos : (0 : ℝ) < 1 / (scaleLen e.1.1 : ℝ) := by
      have := scaleLen_pos e.1.1; positivity
    linarith
  have hB_max : B (m_max + 1) = ∅ := by
    ext e
    simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro _
    have hΩ_empty : Ω (m_max + 1) = ∅ := by
      ext t
      simp only [Ω, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      exact (Real.sqrt_le_sqrt (wavSqFunSq_le_sum S c t)).trans hm_max.2.le
    rw [hΩ_empty, Set.inter_empty, measure_empty, ENNReal.toReal_zero]
    positivity
  -- Partition S₀ = ⋃_{m ∈ [m_min, m_max]} A m (pairwise disjoint)
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.Icc m_min m_max) : Set ℤ) A := by
    intro m₁ _ m₂ _ hne
    change Disjoint (A m₁) (A m₂)
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [A, Finset.mem_sdiff] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 (hB_anti (by omega) h2.1)
    · exact h2.2 (hB_anti (by omega) h1.1)
  have hA_cover : (Finset.Icc m_min m_max).biUnion A = S₀ := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_Icc, A, Finset.mem_sdiff]
    constructor
    · rintro ⟨m, _, hmem, _⟩
      exact (Finset.mem_filter.mp hmem).1
    · intro he
      let S_m := (Finset.Icc m_min m_max).filter (fun m ↦ e ∈ B m)
      have hne_m : S_m.Nonempty :=
        ⟨m_min, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm_max.1⟩, hB_min.symm ▸ he⟩⟩
      set m0 : ℤ := S_m.max' hne_m
      have hm0_mem := Finset.max'_mem S_m hne_m
      have hm0_bounds : m_min ≤ m0 ∧ m0 ≤ m_max ∧ e ∈ B m0 := by
        have hm := Finset.mem_filter.mp hm0_mem
        have hi := Finset.mem_Icc.mp hm.1
        exact ⟨hi.1, hi.2, hm.2⟩
      refine ⟨m0, ⟨hm0_bounds.1, hm0_bounds.2.1⟩, hm0_bounds.2.2, ?_⟩
      by_cases htop : m0 = m_max
      · rw [htop, hB_max]; simp
      · intro hnext
        have hle : m0 + 1 ≤ m0 := Finset.le_max' S_m (m0 + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnext⟩)
        omega
  -- Per-layer bound: ∫ ‖wavSum (A m) c (circleChar θ)‖^p ≤ (32 + 32*(2*Cb)^p) * 2^(mp) * |Ω m|
  have hlayer : ∀ m ∈ Finset.Icc m_min m_max,
      ∫ θ : AddCircle (1 : ℝ), ‖wavSum (A m) c (circleChar θ)‖ ^ p ∂unitCircleMeasure ≤
        (32 + 32 * (2 * Cb) ^ p) * ((2 : ℝ) ^ m) ^ p * (volume (Ω m)).toReal := by
    intro m _
    set Am := A m
    set Mm := maxIdx Am
    set t : ℝ := (2 : ℝ) ^ m
    have ht_pos : 0 < t := by dsimp [t]; positivity
    -- 1. Maximal intervals measure bound: ∑_{e₀ ∈ Mm} |I_{e₀}| ≤ 2 * |Ω m|
    have hMm_vol : ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal ≤ 2 * (volume (Ω m)).toReal := by
      have hdisj_inter : Set.PairwiseDisjoint (↑Mm : Set WavIdx) (fun e₀ ↦ wavInterval e₀ ∩ Ω m) :=
        fun e₁ h1 e₂ h2 hne ↦
          (pairwiseDisjoint_maxIdx Am h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
      have hsum_inter : ∑ e₀ ∈ Mm, (volume (wavInterval e₀ ∩ Ω m)).toReal ≤
          (volume (Ω m)).toReal := by
        rw [← ENNReal.toReal_sum fun e₀ _ ↦
          ne_top_of_le_ne_top (hΩ_fin m) (measure_mono Set.inter_subset_right),
          ← measure_biUnion_finset hdisj_inter fun e₀ _ ↦
            (measurableSet_wavInterval e₀).inter (hΩ_meas m)]
        exact ENNReal.toReal_mono (hΩ_fin m)
          (measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right))
      have hterm : ∀ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal ≤
          2 * (volume (wavInterval e₀ ∩ Ω m)).toReal := fun e₀ he₀ ↦ by
        have hBm : e₀ ∈ B m := (Finset.mem_sdiff.mp (maxIdx_subset Am he₀)).1
        have hgt := (Finset.mem_filter.mp hBm).2
        linarith
      calc
        ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal
            ≤ ∑ e₀ ∈ Mm, 2 * (volume (wavInterval e₀ ∩ Ω m)).toReal := Finset.sum_le_sum hterm
        _ = 2 * ∑ e₀ ∈ Mm, (volume (wavInterval e₀ ∩ Ω m)).toReal := by rw [← Finset.mul_sum]
        _ ≤ 2 * (volume (Ω m)).toReal := mul_le_mul_of_nonneg_left hsum_inter zero_le_two
    -- 2. Exceptional set Em on AddCircle 1
    let exc : WavIdx → Set (AddCircle (1 : ℝ)) := fun e₀ ↦
      Metric.ball (wavCenter e₀ : AddCircle (1 : ℝ)) (2 / (scaleLen e₀.1.1 : ℝ)) ∪
      Metric.ball (-(wavCenter e₀ : AddCircle (1 : ℝ))) (2 / (scaleLen e₀.1.1 : ℝ))
    let Em : Set (AddCircle (1 : ℝ)) := ⋃ e₀ ∈ Mm, exc e₀
    have hEm_meas : MeasurableSet Em :=
      Finset.measurableSet_biUnion Mm fun _ _ ↦
        isOpen_ball.measurableSet.union isOpen_ball.measurableSet
    have hEm_vol : (unitCircleMeasure Em).toReal ≤ 16 * (volume (Ω m)).toReal := by
      have h1 : unitCircleMeasure Em ≤ ∑ e₀ ∈ Mm, unitCircleMeasure (exc e₀) :=
        measure_biUnion_finset_le Mm exc
      have h2 : ∀ e₀ ∈ Mm, unitCircleMeasure (exc e₀) ≤
          ENNReal.ofReal (8 * (volume (wavInterval e₀)).toReal) := fun e₀ _ ↦ by
        have hL0 : (0 : ℝ) < (scaleLen e₀.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
        have hrad : 0 ≤ 2 / (scaleLen e₀.1.1 : ℝ) := by positivity
        calc
          unitCircleMeasure (exc e₀)
              ≤ unitCircleMeasure
                  (Metric.ball (wavCenter e₀ : AddCircle (1 : ℝ)) (2 / (scaleLen e₀.1.1 : ℝ))) +
                unitCircleMeasure
                  (Metric.ball (-(wavCenter e₀ : AddCircle (1 : ℝ)))
                    (2 / (scaleLen e₀.1.1 : ℝ))) := measure_union_le _ _
          _ ≤ ENNReal.ofReal (2 * (2 / (scaleLen e₀.1.1 : ℝ))) +
              ENNReal.ofReal (2 * (2 / (scaleLen e₀.1.1 : ℝ))) :=
                add_le_add (unitCircleMeasure_ball_le _ hrad) (unitCircleMeasure_ball_le _ hrad)
          _ = ENNReal.ofReal (8 * (volume (wavInterval e₀)).toReal) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), volume_wavInterval_toReal]
                congr 1; ring
      have h3 : unitCircleMeasure Em ≤
          ENNReal.ofReal (8 * ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal) := by
        calc
          unitCircleMeasure Em ≤ ∑ e₀ ∈ Mm, ENNReal.ofReal (8 * (volume (wavInterval e₀)).toReal) :=
            h1.trans (Finset.sum_le_sum h2)
          _ = ENNReal.ofReal (∑ e₀ ∈ Mm, 8 * (volume (wavInterval e₀)).toReal) :=
                (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
          _ = ENNReal.ofReal (8 * ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal) := by
                rw [Finset.mul_sum]
      calc
        (unitCircleMeasure Em).toReal
            ≤ (ENNReal.ofReal (8 * ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
        _ = 8 * ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal :=
              ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
                (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
        _ ≤ 8 * (2 * (volume (Ω m)).toReal) := mul_le_mul_of_nonneg_left hMm_vol (by norm_num)
        _ = 16 * (volume (Ω m)).toReal := by ring
    -- 3. L^2 energy bound: ∑_{e ∈ Am} ‖c e‖^2 ≤ 16 * t^2 * |Ω m|
    have hL2_Am : ∑ e ∈ Am, ‖c e‖ ^ 2 ≤ 16 * t ^ 2 * (volume (Ω m)).toReal := by
      set U := (⋃ e₀ ∈ Mm, wavInterval e₀) \ Ω (m + 1)
      have hU_meas : MeasurableSet U :=
        (Finset.measurableSet_biUnion Mm fun e₀ _ ↦ measurableSet_wavInterval e₀).diff
          (hΩ_meas (m + 1))
      have hU_vol : (volume U).toReal ≤ 2 * (volume (Ω m)).toReal := by
        have hU_sub : U ⊆ ⋃ e₀ ∈ Mm, wavInterval e₀ := Set.sdiff_subset
        have hfin : volume (⋃ e₀ ∈ Mm, wavInterval e₀) ≠ ∞ := by
          refine ne_top_of_le_ne_top (by simp : volume (Set.Ico (0 : ℝ) 1) ≠ ∞)
            (measure_mono (Set.iUnion₂_subset fun e₀ _ ↦ wavInterval_subset_Ico e₀))
        calc
          (volume U).toReal ≤ (volume (⋃ e₀ ∈ Mm, wavInterval e₀)).toReal :=
            ENNReal.toReal_mono hfin (measure_mono hU_sub)
          _ = ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal := by
            rw [measure_biUnion_finset (pairwiseDisjoint_maxIdx Am)
              fun e₀ _ ↦ measurableSet_wavInterval e₀,
              ENNReal.toReal_sum fun e₀ _ ↦ by rw [volume_wavInterval]; exact ENNReal.ofReal_ne_top]
          _ ≤ 2 * (volume (Ω m)).toReal := hMm_vol
      have hterm_c : ∀ e ∈ Am,
          ‖c e‖ ^ 2 ≤ 2 * ((scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) *
            (volume (wavInterval e \ Ω (m + 1))).toReal := fun e he ↦ by
        have hnotB : e ∉ B (m + 1) := (Finset.mem_sdiff.mp he).2
        have heS₀ : e ∈ S₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
        have hle_half : (volume (wavInterval e ∩ Ω (m + 1))).toReal ≤
            (volume (wavInterval e)).toReal / 2 := by
          simp only [B, Finset.mem_filter, heS₀, true_and, not_lt] at hnotB
          exact hnotB
        have hpart : volume (wavInterval e) =
            volume (wavInterval e ∩ Ω (m + 1)) + volume (wavInterval e \ Ω (m + 1)) := by
          have hdisj : Disjoint (wavInterval e ∩ Ω (m + 1)) (wavInterval e \ Ω (m + 1)) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
          rw [← measure_union hdisj ((measurableSet_wavInterval e).diff (hΩ_meas (m + 1))),
            Set.inter_union_sdiff]
        have hfin_e : volume (wavInterval e) ≠ ∞ := by
          rw [volume_wavInterval]; exact ENNReal.ofReal_ne_top
        have hadd_real : (volume (wavInterval e)).toReal =
            (volume (wavInterval e ∩ Ω (m + 1))).toReal +
            (volume (wavInterval e \ Ω (m + 1))).toReal := by
          rw [hpart, ENNReal.toReal_add
            (ne_top_of_le_ne_top hfin_e (measure_mono Set.inter_subset_left))
            (ne_top_of_le_ne_top hfin_e (measure_mono Set.sdiff_subset))]
        have hge_half : 1 / (2 * (scaleLen e.1.1 : ℝ)) ≤
            (volume (wavInterval e \ Ω (m + 1))).toReal := by
          rw [volume_wavInterval_toReal] at hle_half hadd_real
          have hhalf_eq : 1 / (2 * (scaleLen e.1.1 : ℝ)) =
              (1 / (scaleLen e.1.1 : ℝ)) / 2 := by ring
          linarith
        have hL : (0 : ℝ) < (scaleLen e.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
        calc
          ‖c e‖ ^ 2 = 2 * ((scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) *
              (1 / (2 * (scaleLen e.1.1 : ℝ))) := by field_simp [hL.ne']
          _ ≤ 2 * ((scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) *
              (volume (wavInterval e \ Ω (m + 1))).toReal :=
            mul_le_mul_of_nonneg_left hge_half (by positivity)
      have hint_term : ∀ e ∈ Am,
          ((scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) * (volume (wavInterval e \ Ω (m + 1))).toReal =
          ∫ x in U, (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) x := by
        intro e he
        obtain ⟨e₀, he₀, hsub⟩ := exists_mem_maxIdx_subset Am he
        have hinter : wavInterval e ∩ U = wavInterval e \ Ω (m + 1) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, U]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, Set.subset_biUnion_of_mem he₀ (hsub h1), h2⟩⟩
        rw [integral_indicator (measurableSet_wavInterval e),
          Measure.restrict_restrict (measurableSet_wavInterval e), hinter,
          setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      have hU_sub_Ico : U ⊆ Set.Ico (0 : ℝ) 1 :=
        Set.sdiff_subset.trans (Set.iUnion₂_subset fun e₀ _ ↦ wavInterval_subset_Ico e₀)
      have hU_fin : volume U ≠ ∞ :=
        ne_top_of_le_ne_top (by simp) (measure_mono hU_sub_Ico)
      have hint_each : ∀ e ∈ Am, IntegrableOn
          ((wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2))
          U volume := fun e _ ↦
        (integrableOn_const (C := (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) hU_fin).indicator
          (measurableSet_wavInterval e)
      have hsum_int :
          ∑ e ∈ Am, ((scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) *
              (volume (wavInterval e \ Ω (m + 1))).toReal ≤
            4 * t ^ 2 * (volume U).toReal := by
        rw [Finset.sum_congr rfl hint_term, ← integral_finsetSum _ hint_each]
        calc
          ∫ x in U, ∑ e ∈ Am,
              (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) x
              ≤ ∫ _ in U, (4 * t ^ 2 : ℝ) := by
                refine setIntegral_mono_on (integrable_finsetSum _ hint_each)
                  (integrableOn_const hU_fin) hU_meas fun x hx ↦ ?_
                have hAm_sub_S : Am ⊆ S := fun e he ↦
                  (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_sdiff.mp he).1).1).1
                have hle_sq : (∑ e ∈ Am,
                    (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) x) ≤
                    wavSqFunSq S c x :=
                  Finset.sum_le_sum_of_subset_of_nonneg hAm_sub_S fun _ _ _ ↦
                    Set.indicator_nonneg (fun _ _ ↦ by positivity) x
                have hx_not : x ∉ Ω (m + 1) := hx.2
                have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := hU_sub_Ico hx
                have hle_2m : wavSqFun S c x ≤ (2 : ℝ) ^ (m + 1) := by
                  simp only [Ω, Set.mem_ofPred_eq, hx_Ico, true_and, not_lt] at hx_not
                  exact hx_not
                have hsq_le : wavSqFunSq S c x ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := by
                  rw [← wavSqFun_sq]
                  exact pow_le_pow_left₀ (wavSqFun_nonneg S c x) hle_2m 2
                have h4t : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * t ^ 2 := by
                  dsimp [t]; rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
                linarith
          _ = 4 * t ^ 2 * (volume U).toReal := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      calc
        ∑ e ∈ Am, ‖c e‖ ^ 2
            ≤ ∑ e ∈ Am, 2 * ((scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) *
                (volume (wavInterval e \ Ω (m + 1))).toReal := Finset.sum_le_sum hterm_c
        _ = 2 * ∑ e ∈ Am, ((scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) *
                (volume (wavInterval e \ Ω (m + 1))).toReal := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 2 * (4 * t ^ 2 * (volume U).toReal) := mul_le_mul_of_nonneg_left hsum_int zero_le_two
        _ ≤ 2 * (4 * t ^ 2 * (2 * (volume (Ω m)).toReal)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_vol (by positivity))
                zero_le_two
        _ = 16 * t ^ 2 * (volume (Ω m)).toReal := by ring
    -- 4. Inside Em: Young's inequality + Hilbert Parseval
    have hint_Em :
        ∫ θ in Em, ‖wavSum Am c (circleChar θ)‖ ^ p ∂unitCircleMeasure ≤
          32 * t ^ p * (volume (Ω m)).toReal := by
      have hcont_F : Continuous (fun θ : AddCircle (1 : ℝ) ↦ wavSum Am c (circleChar θ)) :=
        (continuous_wavSum Am c).comp continuous_circleChar
      have hint_p : IntegrableOn (fun θ : AddCircle (1 : ℝ) ↦
          ‖wavSum Am c (circleChar θ)‖ ^ p) Em unitCircleMeasure :=
        ((hcont_F.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      have hint_sq : IntegrableOn (fun θ : AddCircle (1 : ℝ) ↦
          t ^ p * (1 + ‖wavSum Am c (circleChar θ)‖ ^ 2 / t ^ 2)) Em unitCircleMeasure :=
        ((continuous_const.mul (continuous_const.add
          ((hcont_F.norm.pow 2).div_const _))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      have hEm_fin : unitCircleMeasure Em ≠ ∞ := measure_ne_top _ _
      have hint_sq_univ : Integrable (fun θ : AddCircle (1 : ℝ) ↦
          ‖wavSum Am c (circleChar θ)‖ ^ 2) unitCircleMeasure :=
        (hcont_F.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc
        ∫ θ in Em, ‖wavSum Am c (circleChar θ)‖ ^ p ∂unitCircleMeasure
            ≤ ∫ θ in Em, t ^ p * (1 + ‖wavSum Am c (circleChar θ)‖ ^ 2 / t ^ 2)
                ∂unitCircleMeasure :=
              setIntegral_mono_on hint_p hint_sq hEm_meas fun θ _ ↦
                rpow_le_one_add_sq_div hp0 (by linarith) (norm_nonneg _) ht_pos
        _ = t ^ p * ((unitCircleMeasure Em).toReal +
              (∫ θ in Em, ‖wavSum Am c (circleChar θ)‖ ^ 2 ∂unitCircleMeasure) / t ^ 2) := by
              rw [integral_const_mul,
                integral_add (integrableOn_const hEm_fin) (hint_sq_univ.integrableOn.div_const _),
                setIntegral_const, smul_eq_mul, Measure.real_def, mul_one, integral_div]
        _ ≤ t ^ p * (16 * (volume (Ω m)).toReal +
              (∫ θ, ‖wavSum Am c (circleChar θ)‖ ^ 2 ∂unitCircleMeasure) / t ^ 2) := by
              refine mul_le_mul_of_nonneg_left (add_le_add hEm_vol ?_) (by positivity)
              exact div_le_div_of_nonneg_right
                (setIntegral_le_integral hint_sq_univ (Eventually.of_forall fun _ ↦ sq_nonneg _))
                (sq_nonneg t)
        _ = t ^ p * (16 * (volume (Ω m)).toReal + (∑ e ∈ Am, ‖c e‖ ^ 2) / t ^ 2) := by
              rw [integral_norm_wavSum_sq]
        _ ≤ t ^ p * (16 * (volume (Ω m)).toReal + (16 * t ^ 2 * (volume (Ω m)).toReal) / t ^ 2) :=
              mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (div_le_div_of_nonneg_right hL2_Am (sq_nonneg t)))
                (by positivity)
        _ = 32 * t ^ p * (volume (Ω m)).toReal := by
              field_simp [ht_pos.ne']; ring
    -- 5. Outside Em: p-subadditivity + rapid decay + scale-tail geometric sum
    have hint_Emc :
        ∫ θ in Emᶜ, ‖wavSum Am c (circleChar θ)‖ ^ p ∂unitCircleMeasure ≤
          32 * (2 * Cb) ^ p * t ^ p * (volume (Ω m)).toReal := by
      have hcont_F : Continuous (fun θ : AddCircle (1 : ℝ) ↦ wavSum Am c (circleChar θ)) :=
        (continuous_wavSum Am c).comp continuous_circleChar
      have hint_p : IntegrableOn (fun θ : AddCircle (1 : ℝ) ↦
          ‖wavSum Am c (circleChar θ)‖ ^ p) Emᶜ unitCircleMeasure :=
        ((hcont_F.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      have hint_each : ∀ e ∈ Am, IntegrableOn (fun θ : AddCircle (1 : ℝ) ↦
          ‖wavPoly e (circleChar θ) • c e‖ ^ p) Emᶜ unitCircleMeasure := fun e _ ↦
        ((((continuous_wavPoly e).comp continuous_circleChar).smul
          continuous_const).norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) |>.integrableOn
      have hsubadd :
          ∫ θ in Emᶜ, ‖wavSum Am c (circleChar θ)‖ ^ p ∂unitCircleMeasure ≤
            ∑ e ∈ Am, ∫ θ in Emᶜ, ‖wavPoly e (circleChar θ) • c e‖ ^ p ∂unitCircleMeasure := by
        rw [← integral_finsetSum _ hint_each]
        refine setIntegral_mono_on hint_p (integrable_finsetSum _ hint_each) hEm_meas.compl
          fun θ _ ↦ norm_sum_rpow_le hp0 hp1 Am (fun e ↦ wavPoly e (circleChar θ) • c e)
      -- Pointwise coeff bound: sqrt(L_e) * ‖c e‖ ≤ 2 * t for all e ∈ Am
      have hce_bound : ∀ e ∈ Am, Real.sqrt (scaleLen e.1.1 : ℝ) * ‖c e‖ ≤ 2 * t := fun e he ↦ by
        have hnotB : e ∉ B (m + 1) := (Finset.mem_sdiff.mp he).2
        have heS₀ : e ∈ S₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
        have heS : e ∈ S := (Finset.mem_filter.mp heS₀).1
        have hle_half : (volume (wavInterval e ∩ Ω (m + 1))).toReal ≤
            (volume (wavInterval e)).toReal / 2 := by
          simp only [B, Finset.mem_filter, heS₀, true_and, not_lt] at hnotB; exact hnotB
        have hfin_e : volume (wavInterval e) ≠ ∞ := by
          rw [volume_wavInterval]; exact ENNReal.ofReal_ne_top
        have hdiff_pos : 0 < (volume (wavInterval e \ Ω (m + 1))).toReal := by
          have hpart : volume (wavInterval e) =
              volume (wavInterval e ∩ Ω (m + 1)) + volume (wavInterval e \ Ω (m + 1)) := by
            have hdisj : Disjoint (wavInterval e ∩ Ω (m + 1)) (wavInterval e \ Ω (m + 1)) :=
              Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
            rw [← measure_union hdisj ((measurableSet_wavInterval e).diff (hΩ_meas (m + 1))),
              Set.inter_union_sdiff]
          have hadd_real : (volume (wavInterval e)).toReal =
              (volume (wavInterval e ∩ Ω (m + 1))).toReal +
              (volume (wavInterval e \ Ω (m + 1))).toReal := by
            rw [hpart, ENNReal.toReal_add
              (ne_top_of_le_ne_top hfin_e (measure_mono Set.inter_subset_left))
              (ne_top_of_le_ne_top hfin_e (measure_mono Set.sdiff_subset))]
          have hpos_e : 0 < (volume (wavInterval e)).toReal := by
            rw [volume_wavInterval_toReal]; have := scaleLen_pos e.1.1; positivity
          linarith
        have hdiff_ne : (wavInterval e \ Ω (m + 1)).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, measure_empty, ENNReal.toReal_zero] at hdiff_pos
          exact lt_irrefl _ hdiff_pos
        obtain ⟨x₀, hx₀_in, hx₀_not⟩ := hdiff_ne
        have hx₀_Ico : x₀ ∈ Set.Ico (0 : ℝ) 1 := wavInterval_subset_Ico e hx₀_in
        have hle_2m : wavSqFun S c x₀ ≤ (2 : ℝ) ^ (m + 1) := by
          simp only [Ω, Set.mem_ofPred_eq, hx₀_Ico, true_and, not_lt] at hx₀_not; exact hx₀_not
        have hterm_le : (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2 ≤ wavSqFunSq S c x₀ := by
          unfold wavSqFunSq
          have hterm : (wavInterval e).indicator
              (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) x₀ =
              (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2 := Set.indicator_of_mem hx₀_in _
          rw [← hterm]
          exact Finset.single_le_sum
            (f := fun e' ↦ (wavInterval e').indicator
              (fun _ ↦ (scaleLen e'.1.1 : ℝ) * ‖c e'‖ ^ 2) x₀)
            (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x₀) heS
        have h1 : Real.sqrt (scaleLen e.1.1 : ℝ) * ‖c e‖ ≤ wavSqFun S c x₀ := by
          unfold wavSqFun
          rw [← Real.sqrt_sq (norm_nonneg (c e)), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hterm_le
        have h2 : (2 : ℝ) ^ (m + 1) = 2 * t := by
          dsimp [t]; rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
        linarith
      -- Single wavelet tail bound when wavInterval e ⊆ wavInterval e₀ and e₀ ∈ Mm
      have hterm_tail : ∀ e ∈ Am, ∀ e₀ ∈ Mm, wavInterval e ⊆ wavInterval e₀ →
          ∫ θ in Emᶜ, ‖wavPoly e (circleChar θ) • c e‖ ^ p ∂unitCircleMeasure ≤
            4 * (2 * Cb) ^ p * t ^ p *
              ((scaleLen e₀.1.1 : ℝ) / ((scaleLen e.1.1 : ℝ) ^ 2)) := by
        intro e he e₀ he₀ hsub
        have hLe : (0 : ℝ) < (scaleLen e.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
        have hLe0 : (0 : ℝ) < (scaleLen e₀.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
        set r0 : ℝ := 1 / (scaleLen e₀.1.1 : ℝ)
        have hr0 : 0 < r0 := by dsimp [r0]; positivity
        have hdist_ge : ∀ θ ∈ Emᶜ,
            r0 ≤ ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖ ∧
            r0 ≤ ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖ := by
          intro θ hθ
          have hnot : θ ∉ exc e₀ := fun h ↦ hθ (Set.mem_iUnion₂.mpr ⟨e₀, he₀, h⟩)
          have hnot1 : 2 / (scaleLen e₀.1.1 : ℝ) ≤
              ‖θ - (wavCenter e₀ : AddCircle (1 : ℝ))‖ := by
            have : θ ∉ Metric.ball (wavCenter e₀ : AddCircle (1 : ℝ))
                (2 / (scaleLen e₀.1.1 : ℝ)) := fun h ↦ hnot (Or.inl h)
            rwa [Metric.mem_ball, dist_eq_norm, not_lt] at this
          have hnot2 : 2 / (scaleLen e₀.1.1 : ℝ) ≤
              ‖θ + (wavCenter e₀ : AddCircle (1 : ℝ))‖ := by
            have : θ ∉ Metric.ball (-(wavCenter e₀ : AddCircle (1 : ℝ)))
                (2 / (scaleLen e₀.1.1 : ℝ)) := fun h ↦ hnot (Or.inr h)
            rwa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt] at this
          have hcdiff : ‖((wavCenter e : AddCircle (1 : ℝ)) -
              (wavCenter e₀ : AddCircle (1 : ℝ)))‖ ≤ 1 / (2 * (scaleLen e₀.1.1 : ℝ)) := by
            have hcast : ((wavCenter e : AddCircle (1 : ℝ)) -
                (wavCenter e₀ : AddCircle (1 : ℝ))) =
                ((wavCenter e - wavCenter e₀ : ℝ) : AddCircle (1 : ℝ)) :=
              (QuotientAddGroup.mk_sub _ (wavCenter e) (wavCenter e₀)).symm
            have habs_sub := abs_wavCenter_sub_le_of_subset hsub
            have hL0_ge : (1 : ℝ) ≤ (scaleLen e₀.1.1 : ℝ) := by
              exact_mod_cast scaleLen_pos e₀.1.1
            have habs_half : |wavCenter e - wavCenter e₀| ≤ |(1 : ℝ)| / 2 := by
              rw [abs_one]
              calc
                |wavCenter e - wavCenter e₀| ≤ 1 / (2 * (scaleLen e₀.1.1 : ℝ)) := habs_sub
                _ ≤ 1 / (2 * 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
                _ = 1 / 2 := by ring
            rw [hcast, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs_half]
            exact habs_sub
          have hgap : r0 + 1 / (2 * (scaleLen e₀.1.1 : ℝ)) ≤ 2 / (scaleLen e₀.1.1 : ℝ) := by
            dsimp [r0]
            have hinv_pos : (0 : ℝ) < 1 / (scaleLen e₀.1.1 : ℝ) := by positivity
            have hdiv2 : 1 / (2 * (scaleLen e₀.1.1 : ℝ)) = (1 / (scaleLen e₀.1.1 : ℝ)) / 2 := by
              ring
            have h2div : 2 / (scaleLen e₀.1.1 : ℝ) = 2 * (1 / (scaleLen e₀.1.1 : ℝ)) := by ring
            linarith
          constructor
          · have htri := norm_sub_le (θ - (wavCenter e : AddCircle (1 : ℝ)))
              ((wavCenter e₀ : AddCircle (1 : ℝ)) - (wavCenter e : AddCircle (1 : ℝ)))
            have heq : (θ - (wavCenter e : AddCircle (1 : ℝ))) -
                ((wavCenter e₀ : AddCircle (1 : ℝ)) - (wavCenter e : AddCircle (1 : ℝ))) =
                θ - (wavCenter e₀ : AddCircle (1 : ℝ)) := by abel
            rw [heq, norm_sub_rev (wavCenter e₀ : AddCircle (1 : ℝ))
              (wavCenter e : AddCircle (1 : ℝ))] at htri
            linarith
          · have htri := norm_add_le (θ + (wavCenter e : AddCircle (1 : ℝ)))
              ((wavCenter e₀ : AddCircle (1 : ℝ)) - (wavCenter e : AddCircle (1 : ℝ)))
            have heq : (θ + (wavCenter e : AddCircle (1 : ℝ))) +
                ((wavCenter e₀ : AddCircle (1 : ℝ)) - (wavCenter e : AddCircle (1 : ℝ))) =
                θ + (wavCenter e₀ : AddCircle (1 : ℝ)) := by abel
            rw [heq, norm_sub_rev (wavCenter e₀ : AddCircle (1 : ℝ))
              (wavCenter e : AddCircle (1 : ℝ))] at htri
            linarith
        -- Pointwise decay bound on Emᶜ
        have hpt_decay : ∀ θ ∈ Emᶜ,
            ‖wavPoly e (circleChar θ) • c e‖ ^ p ≤
              (2 * Cb) ^ p * t ^ p * (1 / (scaleLen e.1.1 : ℝ) ^ 2) *
                (({θ : AddCircle (1 : ℝ) |
                    r0 ≤ ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖}).indicator
                    (fun θ ↦ 1 / ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2) θ +
                 ({θ : AddCircle (1 : ℝ) |
                    r0 ≤ ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖}).indicator
                    (fun θ ↦ 1 / ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖ ^ 2) θ) := by
          intro θ hθ
          have ⟨hd1, hd2⟩ := hdist_ge θ hθ
          have hdec := hCb e θ
          have hcoeff : Cb * Real.sqrt (scaleLen e.1.1 : ℝ) * ‖c e‖ ≤ 2 * Cb * t := by
            have := mul_le_mul_of_nonneg_left (hce_bound e he) hCb_nn
            linarith
          have hterm_pow : ∀ u : ℝ, 0 < u →
              (1 / (1 + (scaleLen e.1.1 : ℝ) * u) ^ M) ^ p ≤
                (1 / (scaleLen e.1.1 : ℝ) ^ 2) * (1 / u ^ 2) := fun u hu ↦ by
            have hbase : 1 ≤ 1 + (scaleLen e.1.1 : ℝ) * u := by nlinarith
            have hpow_ge : ((scaleLen e.1.1 : ℝ) * u) ^ 2 ≤
                ((1 + (scaleLen e.1.1 : ℝ) * u) ^ M) ^ p := by
              rw [← Real.rpow_natCast _ M, ← Real.rpow_mul (by positivity)]
              calc
                ((scaleLen e.1.1 : ℝ) * u) ^ 2 ≤ (1 + (scaleLen e.1.1 : ℝ) * u) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith) 2
                _ = (1 + (scaleLen e.1.1 : ℝ) * u) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
                _ ≤ (1 + (scaleLen e.1.1 : ℝ) * u) ^ ((M : ℝ) * p) :=
                  Real.rpow_le_rpow_of_exponent_le hbase hMp
            rw [one_div, Real.inv_rpow (by positivity), ← one_div]
            calc
              1 / ((1 + (scaleLen e.1.1 : ℝ) * u) ^ M) ^ p
                  ≤ 1 / ((scaleLen e.1.1 : ℝ) * u) ^ 2 :=
                    one_div_le_one_div_of_le (by positivity) hpow_ge
              _ = (1 / (scaleLen e.1.1 : ℝ) ^ 2) * (1 / u ^ 2) := by
                    rw [mul_pow]; ring
          have hd2' : r0 ≤ ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖ := by
            simpa [sub_neg_eq_add] using hd2
          rw [Set.indicator_of_mem hd1, Set.indicator_of_mem hd2', sub_neg_eq_add]
          calc
            ‖wavPoly e (circleChar θ) • c e‖ ^ p
                = (‖wavPoly e (circleChar θ)‖ * ‖c e‖) ^ p := by rw [norm_smul]
            _ ≤ ((2 * Cb * t) *
                  (1 / (1 + (scaleLen e.1.1 : ℝ) *
                      ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M +
                   1 / (1 + (scaleLen e.1.1 : ℝ) *
                      ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖) ^ M)) ^ p := by
                  refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
                  calc
                    ‖wavPoly e (circleChar θ)‖ * ‖c e‖
                        ≤ (Cb * Real.sqrt (scaleLen e.1.1 : ℝ) *
                            (1 / (1 + (scaleLen e.1.1 : ℝ) *
                                ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M +
                             1 / (1 + (scaleLen e.1.1 : ℝ) *
                                ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖) ^ M)) * ‖c e‖ :=
                          mul_le_mul_of_nonneg_right hdec (norm_nonneg _)
                    _ = (Cb * Real.sqrt (scaleLen e.1.1 : ℝ) * ‖c e‖) * _ := by ring
                    _ ≤ (2 * Cb * t) * _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
            _ = (2 * Cb) ^ p * t ^ p *
                  (1 / (1 + (scaleLen e.1.1 : ℝ) *
                      ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M +
                   1 / (1 + (scaleLen e.1.1 : ℝ) *
                      ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖) ^ M) ^ p := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) ht_pos.le]
            _ ≤ (2 * Cb) ^ p * t ^ p *
                  ((1 / (1 + (scaleLen e.1.1 : ℝ) *
                      ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M) ^ p +
                   (1 / (1 + (scaleLen e.1.1 : ℝ) *
                      ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖) ^ M) ^ p) :=
                  mul_le_mul_of_nonneg_left
                    (rpow_add_le_add_rpow hp0 hp1 (by positivity) (by positivity))
                    (by positivity)
            _ ≤ (2 * Cb) ^ p * t ^ p *
                  ((1 / (scaleLen e.1.1 : ℝ) ^ 2) *
                      (1 / ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2) +
                   (1 / (scaleLen e.1.1 : ℝ) ^ 2) *
                      (1 / ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add (hterm_pow _ (hr0.trans_le hd1))
                      (hterm_pow _ (hr0.trans_le hd2)))
                    (by positivity)
            _ = (2 * Cb) ^ p * t ^ p * (1 / (scaleLen e.1.1 : ℝ) ^ 2) *
                  (1 / ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2 +
                   1 / ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2) := by ring
        have hint_ind : ∀ c0 : AddCircle (1 : ℝ),
            Integrable (({θ : AddCircle (1 : ℝ) | r0 ≤ ‖θ - c0‖}).indicator
              (fun θ ↦ 1 / ‖θ - c0‖ ^ 2)) unitCircleMeasure := fun c0 ↦ by
          have hm : MeasurableSet {θ : AddCircle (1 : ℝ) | r0 ≤ ‖θ - c0‖} :=
            (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
          refine Integrable.mono' (integrable_const (1 / r0 ^ 2))
            ((measurable_const.div
              ((continuous_id.sub continuous_const).norm.measurable.pow_const 2)).indicator
              hm).aestronglyMeasurable ?_
          filter_upwards with θ
          by_cases h : r0 ≤ ‖θ - c0‖
          · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (by positivity)]
            exact one_div_le_one_div_of_le (sq_pos_of_pos hr0) (pow_le_pow_left₀ hr0.le h 2)
          · rw [Set.indicator_of_notMem h, norm_zero]; positivity
        have hint_rhs :=
          ((hint_ind (wavCenter e : AddCircle (1 : ℝ))).add
            (hint_ind (-(wavCenter e : AddCircle (1 : ℝ))))).const_mul
              ((2 * Cb) ^ p * t ^ p * (1 / (scaleLen e.1.1 : ℝ) ^ 2))
        calc
          ∫ θ in Emᶜ, ‖wavPoly e (circleChar θ) • c e‖ ^ p ∂unitCircleMeasure
              ≤ ∫ θ in Emᶜ, (2 * Cb) ^ p * t ^ p * (1 / (scaleLen e.1.1 : ℝ) ^ 2) *
                  (({θ : AddCircle (1 : ℝ) |
                      r0 ≤ ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖}).indicator
                      (fun θ ↦ 1 / ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2) θ +
                   ({θ : AddCircle (1 : ℝ) |
                      r0 ≤ ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖}).indicator
                      (fun θ ↦ 1 / ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖ ^ 2) θ)
                  ∂unitCircleMeasure :=
                setIntegral_mono_on (hint_each e he) hint_rhs.integrableOn hEm_meas.compl hpt_decay
          _ ≤ ∫ θ, (2 * Cb) ^ p * t ^ p * (1 / (scaleLen e.1.1 : ℝ) ^ 2) *
                  (({θ : AddCircle (1 : ℝ) |
                      r0 ≤ ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖}).indicator
                      (fun θ ↦ 1 / ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2) θ +
                   ({θ : AddCircle (1 : ℝ) |
                      r0 ≤ ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖}).indicator
                      (fun θ ↦ 1 / ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖ ^ 2) θ)
                  ∂unitCircleMeasure :=
                  setIntegral_le_integral hint_rhs (Eventually.of_forall fun θ ↦
                    mul_nonneg (by positivity)
                      (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) θ)
                        (Set.indicator_nonneg (fun _ _ ↦ by positivity) θ)))
          _ = (2 * Cb) ^ p * t ^ p * (1 / (scaleLen e.1.1 : ℝ) ^ 2) *
                ((∫ θ in {θ : AddCircle (1 : ℝ) |
                    r0 ≤ ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖},
                    (1 / ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖ ^ 2) ∂unitCircleMeasure) +
                 (∫ θ in {θ : AddCircle (1 : ℝ) |
                    r0 ≤ ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖},
                    (1 / ‖θ - (-(wavCenter e : AddCircle (1 : ℝ)))‖ ^ 2) ∂unitCircleMeasure)) := by
                have hm_c : ∀ c0 : AddCircle (1 : ℝ),
                    MeasurableSet {θ : AddCircle (1 : ℝ) | r0 ≤ ‖θ - c0‖} := fun c0 ↦
                  (isClosed_le continuous_const
                    (continuous_id.sub continuous_const).norm).measurableSet
                rw [integral_const_mul, integral_add (hint_ind _) (hint_ind _),
                  integral_indicator (hm_c _), integral_indicator (hm_c _)]
          _ ≤ (2 * Cb) ^ p * t ^ p * (1 / (scaleLen e.1.1 : ℝ) ^ 2) * (2 / r0 + 2 / r0) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add (integral_inv_norm_sq_outside_ball_le _ hr0)
                    (integral_inv_norm_sq_outside_ball_le _ hr0))
                  (by positivity)
          _ = 4 * (2 * Cb) ^ p * t ^ p *
                ((scaleLen e₀.1.1 : ℝ) / ((scaleLen e.1.1 : ℝ) ^ 2)) := by
                dsimp [r0]; field_simp [hLe.ne', hLe0.ne']; ring
      -- Group e ∈ Am by its unique maximal ancestor e₀ ∈ Mm
      have hgroup :
          ∑ e ∈ Am, ∫ θ in Emᶜ, ‖wavPoly e (circleChar θ) • c e‖ ^ p ∂unitCircleMeasure ≤
            ∑ e₀ ∈ Mm, ∑ e ∈ Am.filter (fun e ↦ wavInterval e ⊆ wavInterval e₀),
              ∫ θ in Emᶜ, ‖wavPoly e (circleChar θ) • c e‖ ^ p ∂unitCircleMeasure := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun _ _ _ ↦
            setIntegral_nonneg hEm_meas.compl fun _ _ ↦ by positivity
          obtain ⟨e₀, he₀, hsub⟩ := exists_mem_maxIdx_subset Am he
          exact Finset.mem_biUnion.mpr ⟨e₀, he₀, Finset.mem_filter.mpr ⟨he, hsub⟩⟩
        · intro e₁ h1 e₂ h2 hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e ha hb
          simp only [Finset.mem_filter] at ha hb
          obtain ⟨x, hx⟩ := wavInterval_nonempty e
          exact Set.disjoint_left.mp (pairwiseDisjoint_maxIdx Am h1 h2 hne) (ha.2 hx) (hb.2 hx)
      calc
        ∫ θ in Emᶜ, ‖wavSum Am c (circleChar θ)‖ ^ p ∂unitCircleMeasure
            ≤ ∑ e₀ ∈ Mm, ∑ e ∈ Am.filter (fun e ↦ wavInterval e ⊆ wavInterval e₀),
                ∫ θ in Emᶜ, ‖wavPoly e (circleChar θ) • c e‖ ^ p ∂unitCircleMeasure :=
              hsubadd.trans hgroup
        _ ≤ ∑ e₀ ∈ Mm, ∑ e ∈ Am.filter (fun e ↦ wavInterval e ⊆ wavInterval e₀),
              4 * (2 * Cb) ^ p * t ^ p *
                ((scaleLen e₀.1.1 : ℝ) / ((scaleLen e.1.1 : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun e₀ he₀ ↦ Finset.sum_le_sum fun e he ↦
                hterm_tail e (Finset.mem_filter.mp he).1 e₀ he₀ (Finset.mem_filter.mp he).2
        _ ≤ ∑ e₀ ∈ Mm, 4 * (2 * Cb) ^ p * t ^ p * (4 / (scaleLen e₀.1.1 : ℝ)) := by
              refine Finset.sum_le_sum fun e₀ _ ↦ ?_
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (sum_scaleLen_ratio_of_subset Am e₀) (by positivity)
        _ = 16 * (2 * Cb) ^ p * t ^ p * ∑ e₀ ∈ Mm, (volume (wavInterval e₀)).toReal := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
              rw [volume_wavInterval_toReal]; ring
        _ ≤ 16 * (2 * Cb) ^ p * t ^ p * (2 * (volume (Ω m)).toReal) :=
              mul_le_mul_of_nonneg_left hMm_vol (by positivity)
        _ = 32 * (2 * Cb) ^ p * t ^ p * (volume (Ω m)).toReal := by ring
    -- Combine Em and Emᶜ
    have hcont_F : Continuous (fun θ : AddCircle (1 : ℝ) ↦ wavSum Am c (circleChar θ)) :=
      (continuous_wavSum Am c).comp continuous_circleChar
    have hint_F : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ‖wavSum Am c (circleChar θ)‖ ^ p) unitCircleMeasure :=
      (hcont_F.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add_compl hEm_meas hint_F]
    linarith [hint_Em, hint_Emc]
  -- Sum over all layers m ∈ [m_min, m_max] and apply layer-cake bound
  have hdecomp : ∀ θ : AddCircle (1 : ℝ),
      wavSum S c (circleChar θ) =
        ∑ m ∈ Finset.Icc m_min m_max, wavSum (A m) c (circleChar θ) := fun θ ↦ by
    rw [hsum_eq, ← hA_cover]
    unfold wavSum
    rw [Finset.sum_biUnion hA_disj]
  have hint_S : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖wavSum S c (circleChar θ)‖ ^ p) unitCircleMeasure :=
    (((continuous_wavSum S c).comp continuous_circleChar).norm.rpow_const fun _ ↦
      Or.inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_A : ∀ m ∈ Finset.Icc m_min m_max, Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖wavSum (A m) c (circleChar θ)‖ ^ p) unitCircleMeasure := fun m _ ↦
    (((continuous_wavSum (A m) c).comp continuous_circleChar).norm.rpow_const fun _ ↦
      Or.inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    ∫ θ : AddCircle (1 : ℝ), ‖wavSum S c (circleChar θ)‖ ^ p ∂unitCircleMeasure
        ≤ ∫ θ : AddCircle (1 : ℝ),
            ∑ m ∈ Finset.Icc m_min m_max, ‖wavSum (A m) c (circleChar θ)‖ ^ p
            ∂unitCircleMeasure :=
          integral_mono hint_S (integrable_finsetSum _ hint_A) fun θ ↦ by
            rw [hdecomp θ]
            exact norm_sum_rpow_le hp0 hp1 _ _
    _ = ∑ m ∈ Finset.Icc m_min m_max,
          ∫ θ : AddCircle (1 : ℝ), ‖wavSum (A m) c (circleChar θ)‖ ^ p ∂unitCircleMeasure :=
          integral_finsetSum _ hint_A
    _ ≤ ∑ m ∈ Finset.Icc m_min m_max,
          (32 + 32 * (2 * Cb) ^ p) * ((2 : ℝ) ^ m) ^ p * (volume (Ω m)).toReal :=
          Finset.sum_le_sum hlayer
    _ = (32 + 32 * (2 * Cb) ^ p) *
          ∑ m ∈ Finset.Icc m_min m_max, ((2 : ℝ) ^ m) ^ p * (volume (Ω m)).toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (32 + 32 * (2 * Cb) ^ p) *
          ((1 / (1 - (2 : ℝ) ^ (-p))) * ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S c t ^ p) :=
          mul_le_mul_of_nonneg_left
            (sum_two_zpow_mul_volume_le hp0 (measurable_wavSqFun S c) (wavSqFun_nonneg S c)
              (integrableOn_wavSqFun_rpow S c hp0) m_min m_max)
            (by positivity)
    _ = wavLowerConst p * ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S c t ^ p := by
          unfold wavLowerConst; dsimp only [M, Cb]; ring

end MainLowerBound

end PolydiscHardyLower

end
