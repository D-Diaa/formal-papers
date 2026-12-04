module

public import PaperLib.Probability.SingularSPDE.TorusWhiteNoise
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Modifications of Mollified Periodic 1D Space-Time White Noise

This module constructs a globally $C^\infty$ sample-path modification of mollified space-time white
noise on $\mathbb{R} \times \mathbb{T}^1$ via a smooth time-slab partition of unity and 2D
Fourier expansion of the periodized parabolic mollifier kernel.

## Main results

* `ProbabilityTheory.exists_isSmoothMollifiedWhiteNoiseFor`: for every periodic 1D space-time white
  noise `W`, parabolic mollifier `ρ`, and scale `ε > 0`, there exists a smooth modification
  `ξEps` satisfying `IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps`.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal ContDiff

public section

namespace ProbabilityTheory

/-! ### Section 1: Smooth Partition of Unity and 1D Fourier Coefficient Decay -/

section PartitionAndFourier

private noncomputable def slabWeight (n : ℤ) (t : ℝ) : ℝ :=
  Real.smoothTransition (t - (n : ℝ) + 1 / 2) *
    (1 - Real.smoothTransition (t - (n : ℝ) - 1 / 2))

private lemma contDiff_slabWeight (n : ℤ) : ContDiff ℝ ∞ (slabWeight n) := by
  unfold slabWeight
  refine (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).add contDiff_const)).mul ?_
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).sub contDiff_const))

private lemma slabWeight_eq_zero_of_le (n : ℤ) {t : ℝ} (ht : t ≤ (n : ℝ) - 1 / 2) :
    slabWeight n t = 0 := by
  dsimp only [slabWeight]
  rw [Real.smoothTransition.zero_of_nonpos (x := t - (n : ℝ) + 1 / 2) (by linarith), zero_mul]

private lemma slabWeight_eq_zero_of_ge (n : ℤ) {t : ℝ} (ht : (n : ℝ) + 3 / 2 ≤ t) :
    slabWeight n t = 0 := by
  dsimp only [slabWeight]
  rw [Real.smoothTransition.one_of_one_le (x := t - (n : ℝ) - 1 / 2) (by linarith), sub_self,
    mul_zero]

private lemma slabWeight_sum_two (t : ℝ) :
    slabWeight (⌊t + 1 / 2⌋ - 1) t + slabWeight ⌊t + 1 / 2⌋ t = 1 := by
  set k : ℤ := ⌊t + 1 / 2⌋
  have hk_le := Int.floor_le (t + 1 / 2); have hk_lt := Int.lt_floor_add_one (t + 1 / 2)
  have h1 : slabWeight (k - 1) t = 1 - Real.smoothTransition (t - (k : ℝ) + 1 / 2) := by
    dsimp only [slabWeight]; push_cast
    rw [Real.smoothTransition.one_of_one_le (x := t - ((k : ℝ) - 1) + 1 / 2) (by linarith), one_mul]
    congr 2; ring
  have h2 : slabWeight k t = Real.smoothTransition (t - (k : ℝ) + 1 / 2) := by
    dsimp only [slabWeight]
    rw [Real.smoothTransition.zero_of_nonpos (x := t - (k : ℝ) - 1 / 2) (by linarith), sub_zero,
      mul_one]
  rw [h1, h2]; ring

private lemma slabWeight_eq_zero_of_ne_pair (t : ℝ) {n : ℤ}
    (h1 : n ≠ ⌊t + 1 / 2⌋ - 1) (h2 : n ≠ ⌊t + 1 / 2⌋) : slabWeight n t = 0 := by
  set k : ℤ := ⌊t + 1 / 2⌋
  have hk_le : (k : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have hk_lt : t + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · have hle : n ≤ k - 2 := by omega
    have hle' : (n : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hle
    exact slabWeight_eq_zero_of_ge n (by linarith)
  · have hge : k + 1 ≤ n := by omega
    have hge' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
    exact slabWeight_eq_zero_of_le n (by linarith)

private lemma contDiff_iteratedDeriv_fst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ iteratedDeriv m (fun r : ℝ ↦ f (r, p.2)) p.1 := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv (m + 1) (fun r : ℝ ↦ f (r, p.2)) p.1) =
        fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
          iteratedDeriv m (fun r : ℝ ↦ f (r, q.2)) q.1) p ((1 : ℝ), (0 : ℝ)) := by
      ext ⟨u, v⟩; rw [iteratedDeriv_succ]
      have hg : DifferentiableAt ℝ
          (fun q : ℝ × ℝ ↦ iteratedDeriv m (fun r : ℝ ↦ f (r, q.2)) q.1) (u, v) :=
        (ih.differentiable (by simp)).differentiableAt
      have hpair : HasDerivAt (fun r : ℝ ↦ (r, v)) ((1 : ℝ), (0 : ℝ)) u :=
        ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) v u)).hasDerivAt
      exact (hg.hasFDerivAt.comp_hasDerivAt u hpair).deriv
    rw [heq]; exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_iteratedDeriv_snd_real {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ iteratedDeriv m (fun r : ℝ ↦ f (p.1, r)) p.2 :=
  (contDiff_iteratedDeriv_fst (hf.comp (contDiff_snd.prodMk contDiff_fst)) m).comp
    (contDiff_snd.prodMk contDiff_fst)

private lemma norm_fourier_coe (T : ℝ) (n : ℤ) (x : ℝ) : ‖fourier n (x : AddCircle T)‖ = 1 := by
  rw [fourier_coe_apply, show (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑T : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_fourier_torus (n : ℤ) (x : UnitAddTorus (Fin 1)) : ‖fourier n (x 0)‖ = 1 := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0); rw [← hr]; exact norm_fourier_coe 1 n r

private lemma norm_fourier_prod_mul_le (c : ℂ) (L : ℝ) (p : ℤ × ℤ)
    (tx : ℝ × UnitAddTorus (Fin 1)) :
    |(c * (fourier p.1 (tx.1 : AddCircle L) * fourier p.2 (tx.2 0))).re| ≤ ‖c‖ ∧
    |(c * (fourier p.1 (tx.1 : AddCircle L) * fourier p.2 (tx.2 0))).im| ≤ ‖c‖ := by
  have hnorm : ‖c * (fourier p.1 (tx.1 : AddCircle L) * fourier p.2 (tx.2 0))‖ = ‖c‖ := by
    rw [norm_mul, norm_mul, norm_fourier_coe, norm_fourier_torus, mul_one, mul_one]
  exact ⟨(Complex.abs_re_le_norm _).trans hnorm.le, (Complex.abs_im_le_norm _).trans hnorm.le⟩

private lemma fourierCoeffOn_iteratedDeriv_eq {a b : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ m : ℕ, iteratedDeriv m f b = iteratedDeriv m f a) (p : ℕ)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hab f n =
      ((-(b - a : ℂ)) / (-2 * Real.pi * Complex.I * (n : ℂ))) ^ p *
        fourierCoeffOn hab (iteratedDeriv p f) n := by
  induction p with
  | zero => simp only [pow_zero, one_mul, iteratedDeriv_zero]
  | succ p ih =>
    rw [ih, pow_succ]
    have hdiff : ∀ x ∈ uIcc a b,
        HasDerivAt (iteratedDeriv p f) (iteratedDeriv (p + 1) f x) x := fun x _ ↦ by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iff_iteratedDeriv.mp hf).2 p (by simp) x).hasDerivAt
    have hint : IntervalIntegrable (iteratedDeriv (p + 1) f) volume a b :=
      ((contDiff_iff_iteratedDeriv.mp hf).1 (p + 1) (by simp)).intervalIntegrable a b
    have hstep := fourierCoeffOn_of_hasDerivAt hab hn hdiff hint
    rw [hper p, sub_self, mul_zero, zero_sub] at hstep
    rw [hstep]; ring

private lemma norm_fourierCoeffOn_le_sup {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    {M : ℝ} (hf_le : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral f n hab, norm_smul, Real.norm_eq_abs, one_div, abs_inv,
    abs_of_pos (sub_pos.mpr hab)]
  have hbound :
      ‖∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x‖ ≤ M * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le hab.le] at hx; rw [norm_smul, norm_fourier_coe, one_mul]
    exact hf_le x (Ioc_subset_Icc_self hx)
  rw [abs_of_pos (sub_pos.mpr hab)] at hbound
  calc (b - a)⁻¹ * ‖∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x‖
      ≤ (b - a)⁻¹ * (M * (b - a)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (sub_pos.mpr hab).le)
    _ = M := by field_simp [(sub_pos.mpr hab).ne']

private lemma norm_neg_two_pi_I_mul (k : ℤ) :
    ‖(-2 * ↑Real.pi * Complex.I * (k : ℂ) : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]

private lemma norm_fourierCoeffOn_decay {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hper : ∀ m : ℕ, iteratedDeriv m f b = iteratedDeriv m f a) (p : ℕ) {M : ℝ}
    (hf_le : ∀ x ∈ Icc a b, ‖iteratedDeriv p f x‖ ≤ M) {k : ℤ}
    (hk : p = 0 ∨ k ≠ 0) :
    ‖fourierCoeffOn hab f k‖ ≤ ((b - a) / Real.pi) ^ p * M / (1 + |(k : ℝ)|) ^ p := by
  rcases eq_or_ne k 0 with rfl | hkne
  · have hp0 : p = 0 := hk.resolve_right (not_not.mpr rfl)
    subst hp0; simp only [pow_zero, one_mul, div_one]
    exact norm_fourierCoeffOn_le_sup hab (fun x hx ↦ by
      simpa only [iteratedDeriv_zero] using hf_le x hx) 0
  · have hba : 0 < b - a := sub_pos.mpr hab
    rw [fourierCoeffOn_iteratedDeriv_eq hab hf hper p hkne, norm_mul, norm_pow, norm_div,
      norm_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba,
      norm_neg_two_pi_I_mul]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have hfrac :
        (b - a) / (2 * Real.pi * |(k : ℝ)|) ≤ ((b - a) / Real.pi) / (1 + |(k : ℝ)|) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi : Real.pi * (1 + |(k : ℝ)|) ≤ 2 * Real.pi * |(k : ℝ)| := by
        nlinarith [Real.pi_pos]
      nlinarith
    calc ((b - a) / (2 * Real.pi * |(k : ℝ)|)) ^ p *
            ‖fourierCoeffOn hab (iteratedDeriv p f) k‖
        ≤ (((b - a) / Real.pi) / (1 + |(k : ℝ)|)) ^ p * M :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hfrac p)
            (norm_fourierCoeffOn_le_sup hab hf_le k) (norm_nonneg _) (by positivity)
      _ = ((b - a) / Real.pi) ^ p * M / (1 + |(k : ℝ)|) ^ p := by rw [div_pow]; ring

private lemma summable_int_inv_one_add_sq :
    Summable fun j : ℤ ↦ (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2 := by
  have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    refine (h.comp_injective Nat.succ_injective).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ, one_div]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), add_comm],
    hnat.congr fun n ↦ by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n), add_comm]⟩

private lemma exists_monotone_finset_cover (ι : Type*) [Countable ι] :
    ∃ S : ℕ → Finset ι, Monotone S ∧ ∀ i : ι, ∃ N : ℕ, i ∈ S N := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.Subset.refl _, fun i ↦ isEmptyElim i⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨fun N ↦ (Finset.range N).image e,
      fun _ _ h ↦ Finset.image_subset_image (Finset.range_mono h), fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := he i
    exact ⟨k + 1, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩

private lemma tendsto_sum_of_monotone {ι E : Type*} [NormedAddCommGroup E]
    {f : ι → E} (hf : Summable f) {S : ℕ → Finset ι} (hS_mono : Monotone S)
    (hS_cov : ∀ i : ι, ∃ N : ℕ, i ∈ S N) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ S N, f i) atTop (𝓝 (∑' i, f i)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hf.hasSum δ hδ)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, F₀ ⊆ S N₀ := by
    choose g hg using hS_cov
    exact ⟨F₀.sup g, fun i hi ↦ hS_mono (Finset.le_sup hi) (hg i)⟩
  exact Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ hF₀ (S N) (hN₀.trans (hS_mono hN))⟩

private lemma tsum_prod_comm_eq {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    (∑' p : ℤ × ℤ, f p) = ∑' k : ℤ, ∑' j : ℤ, f (j, k) := by
  rw [hf.tsum_prod' (fun j ↦ hf.comp_injective (fun a b h ↦ by injection h)),
    Summable.tsum_comm' (f := fun j k ↦ f (j, k)) hf
      (fun j ↦ hf.comp_injective (fun a b h ↦ by injection h))
      (fun k ↦ hf.comp_injective (fun a b h ↦ by injection h))]

private lemma norm_iteratedDeriv_cos_sin_le (m : ℕ) (x : ℝ) :
    |iteratedDeriv m Real.cos x| ≤ 1 ∧ |iteratedDeriv m Real.sin x| ≤ 1 := by
  induction m generalizing x with
  | zero =>
    simpa only [iteratedDeriv_zero] using ⟨Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩
  | succ m ih =>
    have hcos : iteratedDeriv (m + 1) Real.cos x = -iteratedDeriv m Real.sin x := by
      rw [iteratedDeriv_succ',
        show deriv Real.cos = -Real.sin from funext fun _ ↦ Real.deriv_cos]
      exact iteratedDeriv_neg m Real.sin x
    have hsin : iteratedDeriv (m + 1) Real.sin x = iteratedDeriv m Real.cos x := by
      rw [iteratedDeriv_succ', Real.deriv_sin]
    rw [hcos, abs_neg, hsin]
    exact ⟨(ih x).2, (ih x).1⟩

private lemma norm_iteratedFDeriv_trig_comp_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgb : ∀ m x, |iteratedDeriv m g x| ≤ 1) (L : E →L[ℝ] ℝ) (m : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ m (fun w ↦ g (L w)) z‖ ≤ ‖L‖ ^ m := by
  have hcomp : iteratedFDeriv ℝ m (g ∘ L) z =
      (iteratedFDeriv ℝ m g (L z)).compContinuousLinearMap fun _ ↦ L :=
    L.iteratedFDeriv_comp_right hg z (by simp)
  change ‖iteratedFDeriv ℝ m (g ∘ L) z‖ ≤ ‖L‖ ^ m
  rw [hcomp]
  calc ‖(iteratedFDeriv ℝ m g (L z)).compContinuousLinearMap fun _ ↦ L‖
      ≤ ‖iteratedFDeriv ℝ m g (L z)‖ * ∏ _ : Fin m, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = |iteratedDeriv m g (L z)| * ‖L‖ ^ m := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
    _ ≤ 1 * ‖L‖ ^ m :=
        mul_le_mul_of_nonneg_right (hgb m (L z)) (pow_nonneg (norm_nonneg L) m)
    _ = ‖L‖ ^ m := one_mul _

private lemma iteratedDeriv_ofReal_eq (p : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : ℝ) :
    iteratedDeriv p (fun r : ℝ ↦ (f r : ℂ)) x = Complex.ofReal (iteratedDeriv p f x) := by
  induction p generalizing x with
  | zero => simp only [iteratedDeriv_zero]
  | succ p ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ (f := f),
      show iteratedDeriv p (fun r : ℝ ↦ (f r : ℂ)) =
        fun r ↦ Complex.ofReal (iteratedDeriv p f r) from funext ih]
    have hd : HasDerivAt (iteratedDeriv p f) (deriv (iteratedDeriv p f) x) x :=
      ((contDiff_iff_iteratedDeriv.mp hf).2 p (by simp) x).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv

private lemma fourier_sub_coe (T : ℝ) (n : ℤ) (u v : ℝ) :
    fourier n ((u - v : ℝ) : AddCircle T) =
      fourier n (u : AddCircle T) * fourier (-n) (v : AddCircle T) := by
  rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

end PartitionAndFourier

/-! ### Section 2: 2D Periodic Fourier Expansion of `torusPeriodizedKernel` -/

section KernelFourier

private noncomputable def kernelReal (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  torusPeriodizedKernel 1 ρ ε (p.1, torusQuotient 1 fun _ ↦ p.2)

private noncomputable def kernelSliceCoeff (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ)
    (k : ℤ) (u : ℝ) : ℂ :=
  fourierCoeffOn zero_lt_one (fun v ↦ (kernelReal ρ ε (u, v) : ℂ)) k

private noncomputable def kernel2DCoeff (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε L : ℝ)
    (hL : -L / 2 < L / 2) (p : ℤ × ℤ) : ℂ :=
  fourierCoeffOn hL (kernelSliceCoeff ρ ε p.2) p.1

private lemma exists_time_support_radius {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hcs : HasCompactSupport ρ) (ε : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (u : ℝ) (x : UnitAddTorus (Fin 1)),
      (R : ℝ) ≤ |u| → torusPeriodizedKernel 1 ρ ε (u, x) = 0 := by
  obtain ⟨R₀, hR₀⟩ :=
    (parabolicRescale_hasCompactSupport hcs ε).isCompact.isBounded.subset_closedBall 0
  let R : ℕ := Nat.ceil (max 0 R₀) + 1
  refine ⟨R, Nat.le_add_left 1 _, fun u x hu ↦ ?_⟩
  rw [torusPeriodizedKernel_apply]
  have hzero : ∀ k : Fin 1 → ℤ,
      parabolicRescale 1 ρ ε (u, torusLift x + fun i ↦ (k i : ℝ)) = 0 := fun k ↦ by
    by_contra hne
    have hmem := hR₀ (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hu_le : |u| ≤ R₀ :=
      (Real.norm_eq_abs u ▸
        (le_max_left _ _ : ‖u‖ ≤ ‖(u, torusLift x + fun i ↦ (k i : ℝ))‖)).trans hmem
    have hceil : R₀ ≤ (Nat.ceil (max 0 R₀) : ℝ) :=
      (le_max_right 0 R₀).trans (Nat.le_ceil _)
    have hR_eq : (R : ℝ) = (Nat.ceil (max 0 R₀) : ℝ) + 1 := by simp [R]
    linarith
  simp only [hzero, tsum_zero]

private lemma kernelReal_periodic (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε u v : ℝ) :
    kernelReal ρ ε (u, v + 1) = kernelReal ρ ε (u, v) := by
  dsimp only [kernelReal]; congr 2; ext i
  rw [torusQuotient_apply, torusQuotient_apply]; exact AddCircle.coe_add_period 1 v

private lemma contDiff_kernelReal {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hcs : HasCompactSupport ρ) (ε : ℝ) :
    ContDiff ℝ ∞ (kernelReal ρ ε) :=
  (contDiff_torusPeriodizedKernel_comp_quotient hcd hcs ε).comp
    (contDiff_fst.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_snd))

private lemma contDiff_kernelReal_iteratedDeriv {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hcs : HasCompactSupport ρ) (ε : ℝ) (p q : ℕ) :
    ContDiff ℝ ∞ fun uv : ℝ × ℝ ↦
      iteratedDeriv q
        (fun w : ℝ ↦ iteratedDeriv p (fun r : ℝ ↦ (kernelReal ρ ε (r, w) : ℂ)) uv.1)
        uv.2 := by
  have hF := contDiff_kernelReal hcd hcs ε
  have h1 := contDiff_iteratedDeriv_fst hF p
  have h2 := contDiff_iteratedDeriv_snd_real h1 q
  have heq : ∀ u v : ℝ,
      iteratedDeriv q
          (fun w : ℝ ↦ iteratedDeriv p (fun r : ℝ ↦ (kernelReal ρ ε (r, w) : ℂ)) u) v =
        Complex.ofReal (iteratedDeriv q
          (fun w : ℝ ↦ iteratedDeriv p (fun r : ℝ ↦ kernelReal ρ ε (r, w)) u) v) :=
    fun u v ↦ by
      have hp : ∀ w : ℝ, iteratedDeriv p (fun r : ℝ ↦ (kernelReal ρ ε (r, w) : ℂ)) u =
          Complex.ofReal (iteratedDeriv p (fun r : ℝ ↦ kernelReal ρ ε (r, w)) u) := fun w ↦
        iteratedDeriv_ofReal_eq p (hF.comp (contDiff_id.prodMk (contDiff_const (c := w)))) u
      simp_rw [hp]
      exact iteratedDeriv_ofReal_eq q
        (h1.comp ((contDiff_const (c := u)).prodMk contDiff_id)) v
  simp_rw [heq]
  exact Complex.ofRealCLM.contDiff.comp h2

private lemma kernelReal_iteratedDeriv_periodic (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ)
    (p q : ℕ) (u v : ℝ) :
    iteratedDeriv q
        (fun w : ℝ ↦ iteratedDeriv p (fun r : ℝ ↦ (kernelReal ρ ε (r, w) : ℂ)) u) (v + 1) =
      iteratedDeriv q
        (fun w : ℝ ↦ iteratedDeriv p (fun r : ℝ ↦ (kernelReal ρ ε (r, w) : ℂ)) u) v := by
  have hshift :
      (fun w : ℝ ↦ iteratedDeriv p (fun r : ℝ ↦ (kernelReal ρ ε (r, w) : ℂ)) u) ∘
        (· + 1) =
      fun w ↦ iteratedDeriv p (fun r : ℝ ↦ (kernelReal ρ ε (r, w) : ℂ)) u := by
    ext w; dsimp only [Function.comp_apply]
    congr 1; ext r; exact congrArg Complex.ofReal (kernelReal_periodic ρ ε r w)
  rw [← congrFun (iteratedDeriv_comp_add_const q _ (1 : ℝ)) v]
  exact congrFun (congrArg (iteratedDeriv q) hshift) v

private lemma fourierCoeffOn_congr_right {a b₁ b₂ : ℝ} (h1 : a < b₁) (h2 : a < b₂)
    (heq : b₁ = b₂) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn h1 f n = fourierCoeffOn h2 f n := by
  subst heq; rfl

private lemma fourierCoeffOn_swap {L : ℝ} (hL : -L / 2 < L / 2) {G : ℝ × ℝ → ℂ}
    (hG : Continuous G) (j k : ℤ) :
    fourierCoeffOn hL (fun u ↦ fourierCoeffOn zero_lt_one (fun v ↦ G (u, v)) k) j =
      fourierCoeffOn zero_lt_one (fun v ↦ fourierCoeffOn hL (fun u ↦ G (u, v)) j) k := by
  simp only [fourierCoeffOn_eq_integral]
  simp_rw [one_div, smul_eq_mul, intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_of_le zero_le_one, ← integral_smul, ← integral_const_mul,
    ← integral_smul]
  let ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (-L / 2) (L / 2))).prod (volume.restrict (Ioc (0 : ℝ) 1))
  have hK_cont : Continuous (Function.uncurry fun u v : ℝ ↦
      (L / 2 - -L / 2)⁻¹ • (fourier (-j) (u : AddCircle (L / 2 - -L / 2)) *
        (((1 : ℝ) - 0)⁻¹ • (fourier (-k) (v : AddCircle ((1 : ℝ) - 0)) * G (u, v))))) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ fourier (-j) (p.1 : AddCircle (L / 2 - -L / 2)) :=
      ((fourier (-j)).continuous.comp QuotientAddGroup.continuous_mk).comp continuous_fst
    have h2 : Continuous fun p : ℝ × ℝ ↦ fourier (-k) (p.2 : AddCircle ((1 : ℝ) - 0)) :=
      ((fourier (-k)).continuous.comp QuotientAddGroup.continuous_mk).comp continuous_snd
    exact ((h1.mul ((h2.mul hG).const_smul ((1 : ℝ) - 0)⁻¹)).const_smul
      (L / 2 - -L / 2)⁻¹).congr fun ⟨_, _⟩ ↦ rfl
  have hint_prod : Integrable (Function.uncurry fun u v : ℝ ↦
      (L / 2 - -L / 2)⁻¹ • (fourier (-j) (u : AddCircle (L / 2 - -L / 2)) *
        (((1 : ℝ) - 0)⁻¹ • (fourier (-k) (v : AddCircle ((1 : ℝ) - 0)) * G (u, v))))) ν := by
    dsimp only [ν]; rw [Measure.prod_restrict]
    exact (hK_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦
    setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  simp only [Complex.real_smul]; ring

private lemma kernel2DCoeff_decay {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hcd : ContDiff ℝ ∞ ρ)
    (hcs : HasCompactSupport ρ) {ε : ℝ} {R : ℕ}
    (hR_supp : ∀ (u : ℝ) (x : UnitAddTorus (Fin 1)), (R : ℝ) ≤ |u| →
      torusPeriodizedKernel 1 ρ ε (u, x) = 0)
    (hL : -(2 * (R : ℝ) + 6) / 2 < (2 * (R : ℝ) + 6) / 2) (m : ℕ) :
    Summable fun p : ℤ × ℤ ↦
      (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m *
        ‖kernel2DCoeff ρ ε (2 * (R : ℝ) + 6) hL p‖ := by
  let L : ℝ := 2 * (R : ℝ) + 6
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hF_smooth := contDiff_kernelReal hcd hcs ε
  have hbd : ∀ (a b : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ j k : ℤ, (a = 0 ∨ j ≠ 0) → (b = 0 ∨ k ≠ 0) →
        ‖kernel2DCoeff ρ ε L hL (j, k)‖ ≤
          M / ((1 + |(j : ℝ)|) ^ a * (1 + |(k : ℝ)|) ^ b) := by
    intro a b
    let D : ℝ × ℝ → ℂ := fun uv ↦
      iteratedDeriv a (fun r : ℝ ↦ (kernelReal ρ ε (r, uv.2) : ℂ)) uv.1
    have hD_cd : ContDiff ℝ ∞ D := by
      simpa only [D, iteratedDeriv_zero] using contDiff_kernelReal_iteratedDeriv hcd hcs ε a 0
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((contDiff_kernelReal_iteratedDeriv hcd hcs ε a b).continuous.continuousOn :
        ContinuousOn _ (Icc (-L / 2) (L / 2) ×ˢ Icc (0 : ℝ) 1))
    let M : ℝ := max 0 M₀
    refine ⟨(L / Real.pi) ^ a * (1 / Real.pi) ^ b * M, by positivity, fun j k ha hb ↦ ?_⟩
    have hinner_le : ∀ u ∈ Icc (-L / 2) (L / 2),
        ‖fourierCoeffOn zero_lt_one (fun v ↦ D (u, v)) k‖ ≤
          (1 / Real.pi) ^ b * M / (1 + |(k : ℝ)|) ^ b := fun u hu ↦ by
      have hmap : ContDiff ℝ ∞ fun v : ℝ ↦ (u, v) := (contDiff_const (c := u)).prodMk contDiff_id
      have hDv : ContDiff ℝ ∞ fun v : ℝ ↦ D (u, v) := hD_cd.comp hmap
      have hper : ∀ n : ℕ, iteratedDeriv n (fun v ↦ D (u, v)) 1 =
          iteratedDeriv n (fun v ↦ D (u, v)) 0 := fun n ↦ by
        simpa only [D, zero_add] using kernelReal_iteratedDeriv_periodic ρ ε a n u 0
      have hdec := norm_fourierCoeffOn_decay (M := M) zero_lt_one hDv hper b
        (fun v hv ↦ (hM₀ (u, v) ⟨hu, hv⟩).trans (le_max_right 0 M₀)) hb
      have hsub : ((1 : ℝ) - 0) = 1 := sub_zero 1
      rw [hsub] at hdec; exact hdec
    rcases eq_or_ne j 0 with rfl | hj
    · obtain rfl : a = 0 := ha.resolve_right (not_not.mpr rfl)
      simp only [pow_zero, one_mul, Int.cast_zero, abs_zero, add_zero]
      exact norm_fourierCoeffOn_le_sup hL (fun u hu ↦ by
        simpa only [D, kernelSliceCoeff, iteratedDeriv_zero] using hinner_le u hu) 0
    · have hswap : kernel2DCoeff ρ ε L hL (j, k) =
          ((-(L : ℂ)) / (-2 * Real.pi * Complex.I * (j : ℂ))) ^ a *
            fourierCoeffOn hL (fun u ↦ fourierCoeffOn zero_lt_one (fun v ↦ D (u, v)) k) j := by
        change fourierCoeffOn hL
          (fun u ↦ fourierCoeffOn zero_lt_one (fun v ↦ (kernelReal ρ ε (u, v) : ℂ)) k) j = _
        rw [fourierCoeffOn_swap hL (G := fun uv ↦ (kernelReal ρ ε uv : ℂ))
          (Complex.continuous_ofReal.comp hF_smooth.continuous)]
        have hinner : ∀ v : ℝ, fourierCoeffOn hL (fun u ↦ (kernelReal ρ ε (u, v) : ℂ)) j =
            ((-(L : ℂ)) / (-2 * Real.pi * Complex.I * (j : ℂ))) ^ a *
              fourierCoeffOn hL (fun u ↦ D (u, v)) j :=
          fun v ↦ by
            have hdu : ∀ n u, (R : ℝ) < |u| →
                iteratedDeriv n (fun r : ℝ ↦ (kernelReal ρ ε (r, v) : ℂ)) u = 0 :=
              fun n u hu ↦ by
                have hev : (fun r : ℝ ↦ (kernelReal ρ ε (r, v) : ℂ)) =ᶠ[𝓝 u] 0 := by
                  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu]
                    with r hr
                  simp only [Pi.zero_apply, kernelReal, hR_supp r _ hr.le, Complex.ofReal_zero]
                rw [hev.iteratedDeriv_eq n]; simp only [iteratedDeriv_const_zero]
            have hR_lt : (R : ℝ) < L / 2 := by dsimp only [L]; linarith
            have hper : ∀ n,
                iteratedDeriv n (fun r : ℝ ↦ (kernelReal ρ ε (r, v) : ℂ)) (L / 2) =
                iteratedDeriv n (fun r : ℝ ↦ (kernelReal ρ ε (r, v) : ℂ)) (-L / 2) :=
              fun n ↦ by
                rw [hdu n (L / 2) (by rw [abs_of_pos (by linarith)]; exact hR_lt),
                  hdu n (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]; exact hR_lt)]
            have hmapu : ContDiff ℝ ∞ fun u : ℝ ↦ (u, v) :=
              contDiff_id.prodMk (contDiff_const (c := v))
            have h1 := fourierCoeffOn_iteratedDeriv_eq hL
              (Complex.ofRealCLM.contDiff.comp (hF_smooth.comp hmapu)) hper a hj
            rw [show (↑(L / 2) - ↑(-L / 2) : ℂ) = (L : ℂ) by push_cast; ring] at h1
            exact h1
        simp_rw [hinner]; rw [fourierCoeffOn.const_mul]; congr 1
        exact (fourierCoeffOn_swap hL hD_cd.continuous j k).symm
      rw [hswap, norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hL_pos, norm_neg_two_pi_I_mul]
      have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      have hfrac : L / (2 * Real.pi * |(j : ℝ)|) ≤ (L / Real.pi) / (1 + |(j : ℝ)|) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi : Real.pi * (1 + |(j : ℝ)|) ≤ 2 * Real.pi * |(j : ℝ)| := by
          nlinarith [Real.pi_pos]
        nlinarith [hL_pos]
      calc (L / (2 * Real.pi * |(j : ℝ)|)) ^ a *
            ‖fourierCoeffOn hL (fun u ↦ fourierCoeffOn zero_lt_one (fun v ↦ D (u, v)) k) j‖
          ≤ ((L / Real.pi) / (1 + |(j : ℝ)|)) ^ a *
              ((1 / Real.pi) ^ b * M / (1 + |(k : ℝ)|) ^ b) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hfrac a)
              (norm_fourierCoeffOn_le_sup hL hinner_le j) (norm_nonneg _) (by positivity)
        _ = (L / Real.pi) ^ a * (1 / Real.pi) ^ b * M /
              ((1 + |(j : ℝ)|) ^ a * (1 + |(k : ℝ)|) ^ b) := by rw [div_pow]; ring
  obtain ⟨C00, hC00, h00⟩ := hbd 0 0
  obtain ⟨C10, hC10, h10⟩ := hbd (m + 2) 0
  obtain ⟨C01, hC01, h01⟩ := hbd 0 (m + 2)
  obtain ⟨C11, hC11, h11⟩ := hbd (m + 2) (m + 2)
  let C : ℝ := max (max C00 C10) (max C01 C11)
  have hC : ∀ j k : ℤ, ‖kernel2DCoeff ρ ε L hL (j, k)‖ ≤
      C / ((1 + |(j : ℝ)|) ^ (m + 2) * (1 + |(k : ℝ)|) ^ (m + 2)) := fun j k ↦ by
    rcases eq_or_ne j 0 with rfl | hj <;> rcases eq_or_ne k 0 with rfl | hk
    · simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one, div_one] using
        (h00 0 0 (.inl rfl) (.inl rfl)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, one_mul] using
        (h01 0 k (.inl rfl) (.inr hk)).trans
          (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · simpa only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using
        (h10 j 0 (.inr hj) (.inl rfl)).trans
          (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
    · exact (h11 j k (.inr hj) (.inr hk)).trans
        (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  have hprod_sum : Summable fun p : ℤ × ℤ ↦
      C * ((1 : ℝ) / (1 + |(p.1 : ℝ)|) ^ 2 * ((1 : ℝ) / (1 + |(p.2 : ℝ)|) ^ 2)) :=
    (summable_int_inv_one_add_sq.mul_of_nonneg summable_int_inv_one_add_sq
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod_sum
  have hpow : (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m ≤
      (1 + |(p.1 : ℝ)|) ^ m * (1 + |(p.2 : ℝ)|) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]) m
  have h1a : (0 : ℝ) < 1 + |(p.1 : ℝ)| := by positivity
  have h1b : (0 : ℝ) < 1 + |(p.2 : ℝ)| := by positivity
  calc (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖kernel2DCoeff ρ ε L hL p‖
      ≤ ((1 + |(p.1 : ℝ)|) ^ m * (1 + |(p.2 : ℝ)|) ^ m) *
          (C / ((1 + |(p.1 : ℝ)|) ^ (m + 2) * (1 + |(p.2 : ℝ)|) ^ (m + 2))) :=
        mul_le_mul hpow (hC p.1 p.2) (norm_nonneg _) (by positivity)
    _ = C * ((1 : ℝ) / (1 + |(p.1 : ℝ)|) ^ 2 * ((1 : ℝ) / (1 + |(p.2 : ℝ)|) ^ 2)) := by
        rw [pow_add, pow_add]; field_simp [h1a.ne', h1b.ne']

private lemma kernel2DCoeff_expansion {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hcd : ContDiff ℝ ∞ ρ)
    (hcs : HasCompactSupport ρ) {ε : ℝ} {R : ℕ}
    (hR_supp : ∀ (u : ℝ) (x : UnitAddTorus (Fin 1)), (R : ℝ) ≤ |u| →
      torusPeriodizedKernel 1 ρ ε (u, x) = 0)
    (hL : -(2 * (R : ℝ) + 6) / 2 < (2 * (R : ℝ) + 6) / 2)
    (hsum_norm : Summable fun p : ℤ × ℤ ↦ ‖kernel2DCoeff ρ ε (2 * (R : ℝ) + 6) hL p‖)
    {u : ℝ} (hu : u ∈ Icc (-(2 * (R : ℝ) + 6) / 2) ((2 * (R : ℝ) + 6) / 2)) (v : ℝ) :
    HasSum (fun p : ℤ × ℤ ↦ kernel2DCoeff ρ ε (2 * (R : ℝ) + 6) hL p *
        (fourier p.1 (u : AddCircle (2 * (R : ℝ) + 6)) * fourier p.2 (v : AddCircle (1 : ℝ))))
      (kernelReal ρ ε (u, v) : ℂ) := by
  let L : ℝ := 2 * (R : ℝ) + 6
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hF_smooth := contDiff_kernelReal hcd hcs ε
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : Fact (0 < L) := ⟨hL_pos⟩
  have hsum_v :
      HasSum (fun k : ℤ ↦ kernelSliceCoeff ρ ε k u * fourier k (v : AddCircle (1 : ℝ)))
        (kernelReal ρ ε (u, v) : ℂ) := by
    let fv : ℝ → ℂ := fun w ↦ (kernelReal ρ ε (u, w) : ℂ)
    have hfv_eq : fv 0 = fv (0 + 1) := congrArg Complex.ofReal (kernelReal_periodic ρ ε u 0).symm
    let fvC : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIoc 1 0 fv,
      AddCircle.liftIoc_continuous hfv_eq
        (Complex.continuous_ofReal.comp
          (hF_smooth.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn⟩
    have hfc_eq : ∀ k : ℤ, fourierCoeff fvC k = kernelSliceCoeff ρ ε k u := fun k ↦
      (fourierCoeff_liftIoc_eq fv k).trans
        (fourierCoeffOn_congr_right _ zero_lt_one (zero_add 1) fv k)
    have hfv_sum : Summable (fourierCoeff fvC) := by
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (((contDiff_kernelReal_iteratedDeriv hcd hcs ε 0 2).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn) (s := Icc (0 : ℝ) 1)
      let M : ℝ := max 0 M₂
      have hgk_sum : Summable fun k : ℤ ↦ ‖kernelSliceCoeff ρ ε k u‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (summable_int_inv_one_add_sq.mul_left
            ((1 / Real.pi) ^ 2 * M + ‖kernelSliceCoeff ρ ε 0 u‖))
        rcases eq_or_ne k 0 with rfl | hk
        · simp only [Int.cast_zero, abs_zero, add_zero, one_pow, div_one, mul_one]
          linarith [show 0 ≤ (1 / Real.pi) ^ 2 * M by positivity]
        · have hd := norm_fourierCoeffOn_decay zero_lt_one (f := fv)
            (Complex.ofRealCLM.contDiff.comp (hF_smooth.comp (contDiff_const.prodMk contDiff_id)))
            (fun n ↦ by simpa only [fv, zero_add, iteratedDeriv_zero] using
              kernelReal_iteratedDeriv_periodic ρ ε 0 n u 0)
            2 (fun w hw ↦ by
              simpa only [fv, Function.comp_apply, id_eq, iteratedDeriv_zero] using
                (hM₂ w hw).trans (le_max_right 0 M₂)) (Or.inr hk)
          rw [sub_zero] at hd
          calc ‖kernelSliceCoeff ρ ε k u‖
              ≤ (1 / Real.pi) ^ 2 * M / (1 + |(k : ℝ)|) ^ 2 := hd
            _ = (1 / Real.pi) ^ 2 * M * (1 / (1 + |(k : ℝ)|) ^ 2) := by ring
            _ ≤ ((1 / Real.pi) ^ 2 * M + ‖kernelSliceCoeff ρ ε 0 u‖) *
                  (1 / (1 + |(k : ℝ)|) ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (by linarith [norm_nonneg (kernelSliceCoeff ρ ε 0 u)]) (by positivity)
      exact (hgk_sum.congr fun k ↦ (congrArg norm (hfc_eq k)).symm).of_norm
    have hpt := has_pointwise_sum_fourier_series_of_summable hfv_sum (v : AddCircle (1 : ℝ))
    have hval : fvC (v : AddCircle (1 : ℝ)) = (kernelReal ρ ε (u, v) : ℂ) := by
      let m : ℤ := ⌊v⌋
      have hv_mem : v - (m : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]
        exact ⟨sub_nonneg.mpr (Int.floor_le v), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one v)⟩
      have hcoe : ((v - (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.mk_sub,
          show ((m : ℝ) : AddCircle (1 : ℝ)) = m • ((1 : ℝ) : AddCircle (1 : ℝ)) by
            rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_one],
          AddCircle.coe_period, smul_zero, sub_zero]
      dsimp only [fvC, ContinuousMap.coe_mk]
      rw [AddCircle.liftIoc_eq_liftIco hfv_eq, ← hcoe, AddCircle.liftIco_coe_apply hv_mem]
      refine congrArg Complex.ofReal ?_
      dsimp only [kernelReal]; congr 2; ext i
      rw [torusQuotient_apply, torusQuotient_apply]; exact hcoe
    rw [hval] at hpt; simpa only [hfc_eq, smul_eq_mul] using hpt
  have hsum_u : ∀ k : ℤ,
      HasSum (fun j : ℤ ↦ kernel2DCoeff ρ ε L hL (j, k) * fourier j (u : AddCircle L))
        (kernelSliceCoeff ρ ε k u) := fun k ↦ by
    have hgk_cont : Continuous (kernelSliceCoeff ρ ε k) := by
      have heq : kernelSliceCoeff ρ ε k = fun u ↦ ∫ v in (0 : ℝ)..1,
          fourier (-k) (v : AddCircle ((1 : ℝ) - 0)) • (kernelReal ρ ε (u, v) : ℂ) :=
        funext fun u ↦ by
          rw [kernelSliceCoeff, fourierCoeffOn_eq_integral]
          simp only [sub_zero, one_div, inv_one, one_smul]
      rw [heq]; refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        ((Complex.continuous_ofReal.comp hF_smooth.continuous).continuousOn :
          ContinuousOn _ (Icc (u₀ - 1) (u₀ + 1) ×ˢ Icc (0 : ℝ) 1))
      exact intervalIntegral.continuousAt_of_dominated_interval
        (F := fun u v ↦ fourier (-k) (v : AddCircle ((1 : ℝ) - 0)) • (kernelReal ρ ε (u, v) : ℂ))
        (bound := fun _ ↦ max 0 M)
        (Filter.Eventually.of_forall fun u ↦
          (((fourier (-k)).continuous.comp QuotientAddGroup.continuous_mk).smul
            (Complex.continuous_ofReal.comp
              (hF_smooth.continuous.comp
                (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
        (by
          filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
          refine .of_forall fun v hv ↦ ?_
          rw [uIoc_of_le zero_le_one] at hv; rw [norm_smul, norm_fourier_coe, one_mul]
          rw [Metric.mem_ball, Real.dist_eq] at hu
          exact (hM (u, v) ⟨⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hu).2]⟩,
            Ioc_subset_Icc_self hv⟩).trans (le_max_right 0 M))
        intervalIntegrable_const
        (.of_forall fun v _ ↦ ((Complex.continuous_ofReal.comp
          (hF_smooth.continuous.comp (continuous_id.prodMk continuous_const))).const_smul
            (fourier (-k) (v : AddCircle ((1 : ℝ) - 0)))).continuousAt)
    have hgk_eq : kernelSliceCoeff ρ ε k (-L / 2) = kernelSliceCoeff ρ ε k (-L / 2 + L) := by
      have hR_le : (R : ℝ) ≤ L / 2 := by dsimp only [L]; linarith
      have hzero : ∀ r : ℝ, (R : ℝ) ≤ |r| → kernelSliceCoeff ρ ε k r = 0 := fun r hr ↦ by
        dsimp only [kernelSliceCoeff]; rw [fourierCoeffOn_eq_integral]
        have hf0 : ∀ v : ℝ, (kernelReal ρ ε (r, v) : ℂ) = 0 := fun v ↦ by
          rw [kernelReal, hR_supp r _ hr, Complex.ofReal_zero]
        simp_rw [hf0, smul_zero, intervalIntegral.integral_zero, smul_zero]
      rw [hzero (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]; exact hR_le),
        hzero (-L / 2 + L)
          (by rw [show -L / 2 + L = L / 2 by ring, abs_of_pos (by linarith)]; exact hR_le)]
    let gkC : C(AddCircle L, ℂ) := ⟨AddCircle.liftIoc L (-L / 2) (kernelSliceCoeff ρ ε k),
      AddCircle.liftIoc_continuous hgk_eq hgk_cont.continuousOn⟩
    have hfc_eq : ∀ j : ℤ, fourierCoeff gkC j = kernel2DCoeff ρ ε L hL (j, k) := fun j ↦
      (fourierCoeff_liftIoc_eq (kernelSliceCoeff ρ ε k) j).trans
        (fourierCoeffOn_congr_right _ hL (by ring) (kernelSliceCoeff ρ ε k) j)
    have hgk_sum : Summable (fourierCoeff gkC) :=
      ((hsum_norm.comp_injective (fun a b h ↦ by injection h)).congr
        fun j ↦ (congrArg norm (hfc_eq j)).symm).of_norm
    have hpt := has_pointwise_sum_fourier_series_of_summable hgk_sum (u : AddCircle L)
    have hval : gkC (u : AddCircle L) = kernelSliceCoeff ρ ε k u := by
      dsimp only [gkC, ContinuousMap.coe_mk]
      rcases hu.1.eq_or_lt with rfl | hgt
      · rw [AddCircle.liftIoc_eq_liftIco hgk_eq]
        exact AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩
      · exact AddCircle.liftIoc_coe_apply ⟨hgt, by linarith [hu.2]⟩
    rw [hval] at hpt; simpa only [hfc_eq, smul_eq_mul] using hpt
  have hprod_sum : Summable fun p : ℤ × ℤ ↦
      kernel2DCoeff ρ ε L hL p *
        (fourier p.1 (u : AddCircle L) * fourier p.2 (v : AddCircle (1 : ℝ))) :=
    Summable.of_norm (hsum_norm.congr fun p ↦ by
      rw [norm_mul, norm_mul, norm_fourier_coe, norm_fourier_coe, mul_one, mul_one])
  have htsum_eq : (∑' p : ℤ × ℤ,
      kernel2DCoeff ρ ε L hL p *
        (fourier p.1 (u : AddCircle L) * fourier p.2 (v : AddCircle (1 : ℝ)))) =
      (kernelReal ρ ε (u, v) : ℂ) := by
    rw [tsum_prod_comm_eq hprod_sum]
    have hinner : ∀ k : ℤ, (∑' j : ℤ, kernel2DCoeff ρ ε L hL (j, k) *
        (fourier j (u : AddCircle L) * fourier k (v : AddCircle (1 : ℝ)))) =
        kernelSliceCoeff ρ ε k u * fourier k (v : AddCircle (1 : ℝ)) := fun k ↦ by
      rw [show (fun j : ℤ ↦ kernel2DCoeff ρ ε L hL (j, k) *
          (fourier j (u : AddCircle L) * fourier k (v : AddCircle (1 : ℝ)))) =
          fun j ↦ (kernel2DCoeff ρ ε L hL (j, k) * fourier j (u : AddCircle L)) *
            fourier k (v : AddCircle (1 : ℝ)) from funext fun j ↦ by ring,
        tsum_mul_right, (hsum_u k).tsum_eq]
    simp_rw [hinner]; exact hsum_v.tsum_eq
  rw [← htsum_eq]; exact hprod_sum.hasSum

private lemma kernel2DFourier_decay_and_expansion {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hcs : HasCompactSupport ρ) (ε : ℝ) :
    ∃ (R : ℕ) (c : ℤ × ℤ → ℂ), 1 ≤ R ∧
      (∀ (u : ℝ) (x : UnitAddTorus (Fin 1)), (R : ℝ) ≤ |u| →
        torusPeriodizedKernel 1 ρ ε (u, x) = 0) ∧
      (∀ m : ℕ, Summable fun p : ℤ × ℤ ↦
        (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖) ∧
      ∀ (u v : ℝ), u ∈ Icc (-(2 * (R : ℝ) + 6) / 2) ((2 * (R : ℝ) + 6) / 2) →
        HasSum (fun p : ℤ × ℤ ↦
          c p * (fourier p.1 (u : AddCircle (2 * (R : ℝ) + 6)) *
            fourier p.2 (v : AddCircle (1 : ℝ))))
          (torusPeriodizedKernel 1 ρ ε (u, torusQuotient 1 fun _ ↦ v) : ℂ) := by
  obtain ⟨R, hR1, hR_supp⟩ := exists_time_support_radius hcs ε
  have hL : -(2 * (R : ℝ) + 6) / 2 < (2 * (R : ℝ) + 6) / 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hsum_m := fun m ↦ kernel2DCoeff_decay hcd hcs hR_supp hL m
  have hsum_norm : Summable fun p : ℤ × ℤ ↦
      ‖kernel2DCoeff ρ ε (2 * (R : ℝ) + 6) hL p‖ := by
    simpa only [pow_zero, one_mul] using hsum_m 0
  exact ⟨R, kernel2DCoeff ρ ε (2 * (R : ℝ) + 6) hL, hR1, hR_supp, hsum_m,
    fun u v hu ↦ kernel2DCoeff_expansion hcd hcs hR_supp hL hsum_norm hu v⟩

end KernelFourier

/-! ### Section 3: Existence of Smooth Mollified White Noise Modifications -/

section SmoothModification

private lemma lintegral_enorm_le_of_whiteNoise_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {φ : ℝ × UnitAddTorus (Fin 1) → ℝ} {L : ℝ}
    (hφ : MemLp φ 2 (torusSpaceTimeMeasure 1))
    (hsq : ∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1 ≤ L)
    {Y : Ω → ℝ} (hae : W φ =ᵐ[μ] Y) :
    ∫⁻ om, ‖Y om‖ₑ ∂μ ≤ ENNReal.ofReal (1 + L) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hsq_eq : ∫ om, (Y om) ^ 2 ∂μ = ∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1 := by
    have h1 : ∫ om, (Y om) ^ 2 ∂μ = ∫ om, W φ om * W φ om ∂μ :=
      integral_congr_ae (by filter_upwards [hae] with om hom; rw [← hom, sq])
    rw [h1, hW.integral_mul_eq φ φ hφ hφ]; simp_rw [sq]
  have hsq_int : Integrable (fun om ↦ (Y om) ^ 2) μ := by
    have hmem : MemLp Y 2 μ := (hW.memLp_two φ).ae_eq hae
    exact (hmem.integrable_mul hmem).congr (.of_forall fun om ↦ (sq _).symm)
  have hint : Integrable (fun om ↦ 1 + (Y om) ^ 2) μ := (integrable_const 1).add hsq_int
  have hlin : ∫⁻ om, ‖Y om‖ₑ ∂μ ≤ ∫⁻ om, ENNReal.ofReal (1 + (Y om) ^ 2) ∂μ :=
    lintegral_mono fun om ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (|Y om| - 1), sq_abs (Y om)])
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    integral_add (integrable_const 1) hsq_int, integral_const, probReal_univ, one_smul,
    hsq_eq] at hlin
  exact hlin.trans (ENNReal.ofReal_le_ofReal (by linarith))

private lemma memLp_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {ν : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 ν) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (MemLp.zero : MemLp (0 : α → ℝ) 2 ν)
  | @insert j F hj ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert j F, f i x) = f j + fun x ↦ ∑ i ∈ F, f i x := by
      ext x; simp only [Finset.sum_insert hj, Pi.add_apply]
    rw [hrew]
    exact (hf j (Finset.mem_insert_self j F)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma whiteNoise_finset_sum_ae_eq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {a : ι → ℝ}
    {φ : ι → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hφ_lp : ∀ i, MemLp (φ i) 2 (torusSpaceTimeMeasure 1))
    {X : ι → Ω → ℝ} (hX_ae : ∀ i, W (φ i) =ᵐ[μ] X i) (F : Finset ι) :
    (fun om ↦ ∑ i ∈ F, a i * X i om) =ᵐ[μ] W (fun z ↦ ∑ i ∈ F, a i * φ i z) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    filter_upwards [hW.map_zero] with om hom
    simp only [Finset.sum_empty]
    exact (hom : W (fun _ ↦ 0) om = 0).symm
  | @insert j G hj ih =>
    have hG_lp : MemLp (fun z ↦ ∑ i ∈ G, a i * φ i z) 2 (torusSpaceTimeMeasure 1) :=
      memLp_finset_sum_fun G fun i _ ↦ (hφ_lp i).const_mul (a i)
    have hadd := hW.map_add (a j • φ j) (fun z ↦ ∑ i ∈ G, a i * φ i z)
      ((hφ_lp j).const_smul (a j)) hG_lp
    have hsmul := hW.map_smul (a j) (φ j) (hφ_lp j)
    have hrew : (fun z ↦ ∑ i ∈ insert j G, a i * φ i z) =
        (a j • φ j) + fun z ↦ ∑ i ∈ G, a i * φ i z := by
      ext z; simp only [Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew]
    filter_upwards [ih, hadd, hsmul, hX_ae j] with om h1 h2 h3 h4
    rw [Finset.sum_insert hj, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h1, ← h4]

private lemma whiteNoise_tsum_L2_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {a : ι → ℝ} (ha : Summable fun i ↦ |a i|)
    {φ : ι → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hφ_lp : ∀ i, MemLp (φ i) 2 (torusSpaceTimeMeasure 1))
    {ψ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hψ_lp : MemLp ψ 2 (torusSpaceTimeMeasure 1))
    {s : Set (ℝ × UnitAddTorus (Fin 1))} (hs_meas : MeasurableSet s)
    (hs_fin : torusSpaceTimeMeasure 1 s < ⊤)
    (hφ_supp : ∀ i z, z ∉ s → φ i z = 0) (hψ_supp : ∀ z, z ∉ s → ψ z = 0)
    (hφ_le_one : ∀ i z, |φ i z| ≤ 1) (hpoint : ∀ z, HasSum (fun i ↦ a i * φ i z) (ψ z))
    {X : ι → Ω → ℝ} (hX_ae : ∀ i, W (φ i) =ᵐ[μ] X i) {S : ℕ → Finset ι}
    (hS_mono : Monotone S) (hS_cov : ∀ i : ι, ∃ N : ℕ, i ∈ S N) :
    Tendsto (fun N : ℕ ↦
      ∫⁻ om, ‖W ψ om - ∑ i ∈ S N, a i * X i om‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have htail_tendsto :
      Tendsto (fun N : ℕ ↦ ∑' i : ↥(S N : Set ι)ᶜ, |a i.1|) atTop (𝓝 0) := by
    have hsum_eq : ∀ N : ℕ,
        (∑' i : ↥(S N : Set ι)ᶜ, |a i.1|) = (∑' i : ι, |a i|) - ∑ i ∈ S N, |a i| :=
      fun N ↦ by linarith [ha.sum_add_tsum_compl (s := S N)]
    simp_rw [hsum_eq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' i : ι, |a i|)).sub
        (tendsto_sum_of_monotone ha hS_mono hS_cov)
  have hterm_le : ∀ N : ℕ,
      ∫⁻ om, ‖W ψ om - ∑ i ∈ S N, a i * X i om‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal ((∑' i : ↥(S N : Set ι)ᶜ, |a i.1|) ^ 2) *
          torusSpaceTimeMeasure 1 s := by
    intro N
    let φN : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ ∑ i ∈ S N, a i * φ i z
    have hφN_lp : MemLp φN 2 (torusSpaceTimeMeasure 1) :=
      memLp_finset_sum_fun (S N) fun i _ ↦ (hφ_lp i).const_mul (a i)
    have hdiff_lp : MemLp (ψ - φN) 2 (torusSpaceTimeMeasure 1) := hψ_lp.sub hφN_lp
    have hW_diff : (fun om ↦ W ψ om - ∑ i ∈ S N, a i * X i om) =ᵐ[μ] W (ψ - φN) := by
      have hsub : W (ψ - φN) =ᵐ[μ] W ψ - W φN := by
        filter_upwards [hW.map_add ψ (-φN) hψ_lp hφN_lp.neg,
          hW.map_smul (-1 : ℝ) φN hφN_lp] with om ho1 ho2
        rw [sub_eq_add_neg ψ φN, ho1]; dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [← neg_one_smul ℝ φN, ho2]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      filter_upwards [whiteNoise_finset_sum_ae_eq hW hφ_lp hX_ae (S N), hsub] with om h1 h2
      rw [h2]; dsimp only [Pi.sub_apply]; rw [h1]
    have hlin_eq : ∫⁻ om, ‖W ψ om - ∑ i ∈ S N, a i * X i om‖ₑ ^ 2 ∂μ =
        ENNReal.ofReal (∫ z, (ψ z - φN z) ^ 2 ∂torusSpaceTimeMeasure 1) := by
      have h1 : ∫⁻ om, ‖W ψ om - ∑ i ∈ S N, a i * X i om‖ₑ ^ 2 ∂μ =
          ∫⁻ om, ENNReal.ofReal ((W (ψ - φN) om) ^ 2) ∂μ :=
        lintegral_congr_ae (by
          filter_upwards [hW_diff] with om hom
          rw [hom, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs])
      rw [h1]
      have hint_sq : Integrable (fun om ↦ (W (ψ - φN) om) ^ 2) μ :=
        ((hW.memLp_two (ψ - φN)).integrable_mul (hW.memLp_two (ψ - φN))).congr
          (.of_forall fun om ↦ (sq _).symm)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
      have hisom := hW.integral_mul_eq (ψ - φN) (ψ - φN) hdiff_lp hdiff_lp
      simp_rw [sq] at hisom ⊢; exact congrArg ENNReal.ofReal hisom
    rw [hlin_eq]
    let R_N : ℝ := ∑' i : ↥(S N : Set ι)ᶜ, |a i.1|
    have hpt_le : ∀ z, (ψ z - φN z) ^ 2 ≤ s.indicator (fun _ ↦ R_N ^ 2) z := fun z ↦ by
      by_cases hz : z ∈ s
      · rw [indicator_of_mem hz]
        have hbound_i : ∀ i : ι, ‖a i * φ i z‖ ≤ |a i| := fun i ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (hφ_le_one i z) (abs_nonneg _)).trans_eq (mul_one _)
        have hsum_z : Summable fun i : ι ↦ a i * φ i z :=
          Summable.of_norm_bounded (g := fun i ↦ |a i|) ha hbound_i
        have hrem : ψ z - φN z = ∑' i : ↥(S N : Set ι)ᶜ, a i.1 * φ i.1 z := by
          have h1 := hsum_z.sum_add_tsum_compl (s := S N)
          rw [(hpoint z).tsum_eq] at h1; dsimp only [φN]; linarith
        rw [hrem, ← sq_abs]
        have hcomp_prod : Summable fun i : ↥(S N : Set ι)ᶜ ↦ ‖a i.1 * φ i.1 z‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hbound_i i.1) (ha.subtype _)
        have habs : |∑' i : ↥(S N : Set ι)ᶜ, a i.1 * φ i.1 z| ≤ R_N :=
          (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hcomp_prod).trans
            (hcomp_prod.tsum_le_tsum (fun i ↦ hbound_i i.1) (ha.subtype _))
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      · rw [indicator_of_notMem hz, hψ_supp z hz,
          show φN z = 0 from Finset.sum_eq_zero fun i _ ↦ by rw [hφ_supp i z hz, mul_zero],
          sub_zero, zero_pow two_ne_zero]
    have hint_rhs : Integrable (s.indicator fun _ ↦ R_N ^ 2) (torusSpaceTimeMeasure 1) :=
      (integrable_indicator_iff hs_meas).mpr (integrableOn_const hs_fin.ne)
    have hle_int := integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint_rhs
      (.of_forall hpt_le)
    rw [integral_indicator hs_meas, setIntegral_const, Measure.real_def, smul_eq_mul,
      mul_comm] at hle_int
    calc ENNReal.ofReal (∫ z, (ψ z - φN z) ^ 2 ∂torusSpaceTimeMeasure 1)
        ≤ ENNReal.ofReal (R_N ^ 2 * (torusSpaceTimeMeasure 1 s).toReal) :=
          ENNReal.ofReal_le_ofReal hle_int
      _ = ENNReal.ofReal (R_N ^ 2) * torusSpaceTimeMeasure 1 s := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hs_fin.ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      have hsq :
          Tendsto (fun N : ℕ ↦ (∑' i : ↥(S N : Set ι)ᶜ, |a i.1|) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero] using htail_tendsto.pow 2
      simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using
        ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp hsq)
          (Or.inr hs_fin.ne))
    (.of_forall fun _ ↦ bot_le) (.of_forall hterm_le)

private lemma whiteNoise_tsum_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {ι : Type*} [Countable ι]
    {a : ι → ℝ} (ha : Summable fun i ↦ |a i|)
    {φ : ι → ℝ × UnitAddTorus (Fin 1) → ℝ} {L : ℝ}
    (hφ_lp : ∀ i, MemLp (φ i) 2 (torusSpaceTimeMeasure 1))
    (hφ_bound : ∀ i, ∫ z, (φ i z) ^ 2 ∂torusSpaceTimeMeasure 1 ≤ L)
    {ψ : ℝ × UnitAddTorus (Fin 1) → ℝ} (hψ_lp : MemLp ψ 2 (torusSpaceTimeMeasure 1))
    {s : Set (ℝ × UnitAddTorus (Fin 1))} (hs_meas : MeasurableSet s)
    (hs_fin : torusSpaceTimeMeasure 1 s < ⊤)
    (hφ_supp : ∀ i z, z ∉ s → φ i z = 0) (hψ_supp : ∀ z, z ∉ s → ψ z = 0)
    (hφ_le_one : ∀ i z, |φ i z| ≤ 1) (hpoint : ∀ z, HasSum (fun i ↦ a i * φ i z) (ψ z))
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_ae : ∀ i, W (φ i) =ᵐ[μ] X i) :
    (fun om ↦ ∑' i, a i * X i om) =ᵐ[μ] W ψ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hsum_ae : ∀ᵐ om ∂μ, Summable fun i ↦ |a i| * |X i om| := by
    have hlt : ∫⁻ om, (∑' i, ‖a i * X i om‖ₑ) ∂μ < ⊤ := by
      rw [lintegral_tsum fun i ↦ ((hX_meas i).const_mul (a i)).eNorm.aemeasurable]
      calc ∑' i, ∫⁻ om, ‖a i * X i om‖ₑ ∂μ
          ≤ ∑' i, ENNReal.ofReal |a i| * ENNReal.ofReal (1 + L) := by
            refine CompleteLattice.summable.tsum_le_tsum (fun i ↦ ?_) CompleteLattice.summable
            simp_rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (a i)]
            rw [lintegral_const_mul _ (hX_meas i).eNorm]
            exact mul_le_mul' le_rfl
              (lintegral_enorm_le_of_whiteNoise_ae hW (hφ_lp i) (hφ_bound i) (hX_ae i))
        _ = ENNReal.ofReal (∑' i, |a i|) * ENNReal.ofReal (1 + L) := by
            rw [ENNReal.tsum_mul_right,
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) ha]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum fun i ↦
      ((hX_meas i).const_mul (a i)).eNorm) hlt.ne] with om hom
    exact (ENNReal.summable_toReal hom.ne).congr fun i ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), abs_mul]
  obtain ⟨S, hS_mono, hS_cov⟩ := exists_monotone_finset_cover ι
  have hL2_tendsto := whiteNoise_tsum_L2_tendsto hW ha hφ_lp hψ_lp hs_meas hs_fin
    hφ_supp hψ_supp hφ_le_one hpoint hX_ae hS_mono hS_cov
  have htend_sum_ae : ∀ᵐ om ∂μ,
      Tendsto (fun N : ℕ ↦ ∑ i ∈ S N, a i * X i om) atTop
        (𝓝 (∑' i, a i * X i om)) := by
    filter_upwards [hsum_ae] with om hom
    have hsum_om : Summable fun i ↦ a i * X i om :=
      Summable.of_norm (hom.congr fun i ↦ by rw [Real.norm_eq_abs, abs_mul])
    exact tendsto_sum_of_monotone hsum_om hS_mono hS_cov
  have hfatou : ∫⁻ om, ‖W ψ om - ∑' i, a i * X i om‖ₑ ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ om, ‖W ψ om - ∑' i, a i * X i om‖ₑ ^ 2 ∂μ
        = ∫⁻ om, liminf (fun N : ℕ ↦
            ‖W ψ om - ∑ i ∈ S N, a i * X i om‖ₑ ^ 2) atTop ∂μ :=
          lintegral_congr_ae (by
            filter_upwards [htend_sum_ae] with om hom
            exact (((ENNReal.continuous_pow 2).tendsto _).comp
              ((continuous_eNorm.tendsto _).comp (tendsto_const_nhds.sub hom))).liminf_eq.symm)
      _ ≤ liminf (fun N : ℕ ↦
            ∫⁻ om, ‖W ψ om - ∑ i ∈ S N, a i * X i om‖ₑ ^ 2 ∂μ) atTop :=
          lintegral_liminf_le' fun N ↦
            (((hW.memLp_two ψ).aemeasurable.sub
              (Finset.measurable_sum (S N) fun i _ ↦
                (hX_meas i).const_mul (a i)).aemeasurable).eNorm.pow_const 2)
      _ = 0 := hL2_tendsto.liminf_eq
  have haemeas_sum : AEMeasurable (fun om ↦ ∑' i, a i * X i om) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun N ↦ (Finset.measurable_sum (S N) fun i _ ↦
        (hX_meas i).const_mul (a i)).aemeasurable) htend_sum_ae
  have hzero_ae := (lintegral_eq_zero_iff'
    (((hW.memLp_two ψ).aemeasurable.sub haemeas_sum).eNorm.pow_const 2)).mp hfatou
  filter_upwards [hzero_ae] with om hom
  exact (sub_eq_zero.mp (eNorm_eq_zero.mp (by by_contra hne; exact pow_ne_zero 2 hne hom))).symm

private noncomputable def slabCoeffRe (c : ℤ × ℤ → ℂ) (L : ℝ) (p : ℤ × ℤ)
    (tx : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  (c p * (fourier p.1 (tx.1 : AddCircle L) * fourier p.2 (tx.2 0))).re

private noncomputable def slabCoeffIm (c : ℤ × ℤ → ℂ) (L : ℝ) (p : ℤ × ℤ)
    (tx : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  (c p * (fourier p.1 (tx.1 : AddCircle L) * fourier p.2 (tx.2 0))).im

private noncomputable def slabBasisRe (a L : ℝ) (p : ℤ × ℤ)
    (sy : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  if sy.1 ∈ Icc a (a + L) then
    (fourier (-p.1) (sy.1 : AddCircle L) * fourier (-p.2) (sy.2 0)).re
  else 0

private noncomputable def slabBasisIm (a L : ℝ) (p : ℤ × ℤ)
    (sy : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  if sy.1 ∈ Icc a (a + L) then
    -(fourier (-p.1) (sy.1 : AddCircle L) * fourier (-p.2) (sy.2 0)).im
  else 0

private lemma abs_slabBasis_le_one (a L : ℝ) (p : ℤ × ℤ) (sy : ℝ × UnitAddTorus (Fin 1)) :
    |slabBasisRe a L p sy| ≤ 1 ∧ |slabBasisIm a L p sy| ≤ 1 := by
  dsimp only [slabBasisRe, slabBasisIm]
  split_ifs
  · have h := norm_fourier_prod_mul_le 1 L (-p.1, -p.2) sy
    simp only [one_mul, norm_one] at h
    exact ⟨h.1, by rw [abs_neg]; exact h.2⟩
  · exact ⟨by norm_num, by norm_num⟩

private lemma fourierSeries_slab_contDiff {L : ℝ} (hL1 : 1 ≤ L) (c : ℤ × ℤ → ℂ)
    (xRe xIm : ℤ × ℤ → ℝ)
    (hsum : ∀ m : ℕ, Summable fun p : ℤ × ℤ ↦
      (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖ * (|xRe p| + |xIm p|)) :
    ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
      ∑' p : ℤ × ℤ, (slabCoeffRe c L p (w.1, torusQuotient 1 w.2) * xRe p +
        slabCoeffIm c L p (w.1, torusQuotient 1 w.2) * xIm p) := by
  have hL_pos : 0 < L := by linarith
  let Λ : ℤ × ℤ → (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ := fun p ↦
    (2 * Real.pi * ((p.1 : ℝ) / L)) • ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ) +
      (2 * Real.pi * (p.2 : ℝ)) •
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ)))
  have hΛ_norm : ∀ p : ℤ × ℤ,
      ‖Λ p‖ ≤ 2 * Real.pi * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) := fun p ↦ by
    have h1 : ‖ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [ContinuousLinearMap.coe_fst', one_mul, Prod.norm_def]; exact le_max_left _ _
    have h2 : ‖(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply, one_mul, Prod.norm_def]
        exact (norm_le_pi_norm w.2 0).trans (le_max_right _ _)
    calc ‖Λ p‖
        ≤ |2 * Real.pi * ((p.1 : ℝ) / L)| * 1 + |2 * Real.pi * (p.2 : ℝ)| * 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = 2 * Real.pi * (|(p.1 : ℝ)| / L + |(p.2 : ℝ)|) := by
          rw [mul_one, mul_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
            abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_pos hL_pos]; ring
      _ ≤ 2 * Real.pi * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) :=
          mul_le_mul_of_nonneg_left
            (by linarith [div_le_self (abs_nonneg (p.1 : ℝ)) hL1]) (by positivity)
  have hterm_eq : ∀ (p : ℤ × ℤ) (w : ℝ × (Fin 1 → ℝ)),
      slabCoeffRe c L p (w.1, torusQuotient 1 w.2) * xRe p +
        slabCoeffIm c L p (w.1, torusQuotient 1 w.2) * xIm p =
        ((c p).re * xRe p + (c p).im * xIm p) * Real.cos (Λ p w) +
          ((c p).re * xIm p - (c p).im * xRe p) * Real.sin (Λ p w) := fun p w ↦ by
    dsimp only [slabCoeffRe, slabCoeffIm]
    rw [torusQuotient_apply, fourier_coe_apply, fourier_coe_apply, Complex.ofReal_one, div_one,
      ← Complex.exp_add]
    have harg : 2 * ↑Real.pi * Complex.I * ↑p.1 * ↑w.1 / ↑L +
        2 * ↑Real.pi * Complex.I * ↑p.2 * ↑(w.2 0) = ((Λ p w : ℝ) : ℂ) * Complex.I := by
      dsimp only [Λ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.mul_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero]
    ring
  simp_rw [hterm_eq]
  let v : ℕ → ℤ × ℤ → ℝ := fun m p ↦ 2 * (2 * Real.pi) ^ m *
    ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖ * (|xRe p| + |xIm p|))
  refine contDiff_tsum (v := v)
    (fun p ↦ (contDiff_const.mul (Real.contDiff_cos.comp (Λ p).contDiff)).add
      (contDiff_const.mul (Real.contDiff_sin.comp (Λ p).contDiff)))
    (fun m _ ↦ (hsum m).mul_left (2 * (2 * Real.pi) ^ m)) fun m p w _ ↦ ?_
  let a1 : ℝ := (c p).re * xRe p + (c p).im * xIm p
  let a2 : ℝ := (c p).re * xIm p - (c p).im * xRe p
  have hcos_cd : ContDiff ℝ ∞ (Real.cos ∘ Λ p) := Real.contDiff_cos.comp (Λ p).contDiff
  have hsin_cd : ContDiff ℝ ∞ (Real.sin ∘ Λ p) := Real.contDiff_sin.comp (Λ p).contDiff
  change ‖iteratedFDeriv ℝ m ((fun z ↦ a1 * (Real.cos ∘ Λ p) z) +
    fun z ↦ a2 * (Real.sin ∘ Λ p) z) w‖ ≤ v m p
  rw [iteratedFDeriv_add_apply ((contDiff_const.mul hcos_cd).contDiffAt.of_le (by simp))
      ((contDiff_const.mul hsin_cd).contDiffAt.of_le (by simp))]
  change ‖iteratedFDeriv ℝ m (fun z ↦ a1 • (Real.cos ∘ Λ p) z) w +
      iteratedFDeriv ℝ m (fun z ↦ a2 • (Real.sin ∘ Λ p) z) w‖ ≤ v m p
  rw [iteratedFDeriv_const_smul_apply' (hcos_cd.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (hsin_cd.contDiffAt.of_le (by simp))]
  have hre := Complex.abs_re_le_norm (c p)
  have him := Complex.abs_im_le_norm (c p)
  have ha1 : |a1| ≤ ‖c p‖ * (|xRe p| + |xIm p|) :=
    ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans
      (by nlinarith [abs_nonneg (xRe p), abs_nonneg (xIm p)])
  have ha2 : |a2| ≤ ‖c p‖ * (|xRe p| + |xIm p|) :=
    ((abs_sub _ _).trans (by rw [abs_mul, abs_mul])).trans
      (by nlinarith [abs_nonneg (xRe p), abs_nonneg (xIm p)])
  have hΛm : ‖Λ p‖ ^ m ≤ (2 * Real.pi) ^ m * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hΛ_norm p) m
  calc ‖a1 • iteratedFDeriv ℝ m (Real.cos ∘ Λ p) w +
        a2 • iteratedFDeriv ℝ m (Real.sin ∘ Λ p) w‖
      ≤ ‖c p‖ * (|xRe p| + |xIm p|) * ‖Λ p‖ ^ m +
        ‖c p‖ * (|xRe p| + |xIm p|) * ‖Λ p‖ ^ m := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add
          (mul_le_mul ha1 (norm_iteratedFDeriv_trig_comp_clm Real.contDiff_cos
            (fun k y ↦ (norm_iteratedDeriv_cos_sin_le k y).1) (Λ p) m w)
            (norm_nonneg _) (by positivity))
          (mul_le_mul ha2 (norm_iteratedFDeriv_trig_comp_clm Real.contDiff_sin
            (fun k y ↦ (norm_iteratedDeriv_cos_sin_le k y).2) (Λ p) m w)
            (norm_nonneg _) (by positivity))
    _ ≤ 2 * (‖c p‖ * (|xRe p| + |xIm p|)) *
          ((2 * Real.pi) ^ m * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m) := by
        rw [← two_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hΛm (by positivity)
    _ = v m p := by dsimp only [v]; ring

private lemma slab_fourier_hasSum_kernel {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {ε : ℝ} {R : ℕ}
    {c : ℤ × ℤ → ℂ}
    (hR_supp : ∀ (u : ℝ) (x : UnitAddTorus (Fin 1)), (R : ℝ) ≤ |u| →
      torusPeriodizedKernel 1 ρ ε (u, x) = 0)
    (hsum0 : Summable fun p : ℤ × ℤ ↦ ‖c p‖)
    (hexp : ∀ (u v : ℝ), u ∈ Icc (-(2 * (R : ℝ) + 6) / 2) ((2 * (R : ℝ) + 6) / 2) →
      HasSum (fun p : ℤ × ℤ ↦ c p *
          (fourier p.1 (u : AddCircle (2 * (R : ℝ) + 6)) * fourier p.2 (v : AddCircle (1 : ℝ))))
        (torusPeriodizedKernel 1 ρ ε (u, torusQuotient 1 fun _ ↦ v) : ℂ))
    {n : ℤ} {t : ℝ} (ht : t ∈ Icc ((n : ℝ) - 1) ((n : ℝ) + 2)) (x : UnitAddTorus (Fin 1))
    (sy : ℝ × UnitAddTorus (Fin 1)) :
    HasSum (fun i : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦
      Sum.elim (fun p ↦ slabCoeffRe c (2 * (R : ℝ) + 6) p (t, x))
        (fun p ↦ slabCoeffIm c (2 * (R : ℝ) + 6) p (t, x)) i *
      Sum.elim (slabBasisRe ((n : ℝ) - (R : ℝ) - 2) (2 * (R : ℝ) + 6))
        (slabBasisIm ((n : ℝ) - (R : ℝ) - 2) (2 * (R : ℝ) + 6)) i sy)
      (torusPeriodizedKernel 1 ρ ε (t - sy.1, x - sy.2)) := by
  let L : ℝ := 2 * (R : ℝ) + 6
  let a : ℝ := (n : ℝ) - (R : ℝ) - 2
  rcases sy with ⟨s, y⟩
  by_cases hs : s ∈ Icc a (a + L)
  · obtain ⟨rx, hrx⟩ := QuotientAddGroup.mk_surjective (x 0)
    obtain ⟨ry, hry⟩ := QuotientAddGroup.mk_surjective (y 0)
    have hxy : x - y = torusQuotient 1 fun _ ↦ rx - ry := by
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [Pi.sub_apply, torusQuotient_apply, ← hrx, ← hry, QuotientAddGroup.mk_sub]
    have hu_case : ∃ u' : ℝ, u' ∈ Icc (-L / 2) (L / 2) ∧
        ((u' : AddCircle L) = ((t - s : ℝ) : AddCircle L)) ∧
        torusPeriodizedKernel 1 ρ ε (u', x - y) =
          torusPeriodizedKernel 1 ρ ε (t - s, x - y) := by
      by_cases h1 : t - s ∈ Icc (-L / 2) (L / 2)
      · exact ⟨t - s, h1, rfl, rfl⟩
      · dsimp only [a, L] at hs ⊢
        have hRn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        rcases lt_or_ge (t - s) (-(2 * (R : ℝ) + 6) / 2) with hlt | hge
        · refine ⟨t - s + (2 * (R : ℝ) + 6), ⟨by linarith [hs.2, ht.1], by linarith⟩,
            AddCircle.coe_add_period _ _, ?_⟩
          rw [hR_supp (t - s + (2 * (R : ℝ) + 6)) (x - y)
              (by rw [abs_of_pos (by linarith [hs.2, ht.1])]; linarith [hs.2, ht.1]),
            hR_supp (t - s) (x - y) (by rw [abs_of_neg (by linarith)]; linarith)]
        · have hgt : (2 * (R : ℝ) + 6) / 2 < t - s := by
            by_contra hle; exact h1 ⟨hge, not_lt.mp hle⟩
          refine ⟨t - s - (2 * (R : ℝ) + 6), ⟨by linarith, by linarith [hs.1, ht.2]⟩,
            by
              conv_rhs => rw [← sub_add_cancel (t - s) (2 * (R : ℝ) + 6)]
              exact (AddCircle.coe_add_period _ _).symm, ?_⟩
          rw [hR_supp (t - s - (2 * (R : ℝ) + 6)) (x - y)
              (by rw [abs_of_neg (by linarith [hs.1, ht.2])]; linarith [hs.1, ht.2]),
            hR_supp (t - s) (x - y) (by rw [abs_of_pos (by linarith)]; linarith)]
    obtain ⟨u', hu'_mem, hu'_coe, hu'_eq⟩ := hu_case
    have hexp_c := hexp u' (rx - ry) hu'_mem
    rw [← hxy, hu'_eq] at hexp_c
    have hexp_re : HasSum (fun p : ℤ × ℤ ↦
        (c p * (fourier p.1 (u' : AddCircle L) *
          fourier p.2 ((rx - ry : ℝ) : AddCircle (1 : ℝ)))).re)
        (torusPeriodizedKernel 1 ρ ε (t - s, x - y)) := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hexp_c
    have hterm_re : ∀ p : ℤ × ℤ,
        (c p * (fourier p.1 (u' : AddCircle L) *
          fourier p.2 ((rx - ry : ℝ) : AddCircle (1 : ℝ)))).re =
        slabCoeffRe c L p (t, x) * slabBasisRe a L p (s, y) +
          slabCoeffIm c L p (t, x) * slabBasisIm a L p (s, y) := fun p ↦ by
      rw [hu'_coe, fourier_sub_coe L p.1 t s, fourier_sub_coe 1 p.2 rx ry, hrx, hry, show
          c p * ((fourier p.1 (t : AddCircle L) * fourier (-p.1) (s : AddCircle L)) *
            (fourier p.2 (x 0) * fourier (-p.2) (y 0))) =
          (c p * (fourier p.1 (t : AddCircle L) * fourier p.2 (x 0))) *
            (fourier (-p.1) (s : AddCircle L) * fourier (-p.2) (y 0)) by ring, Complex.mul_re]
      dsimp only [slabCoeffRe, slabCoeffIm, slabBasisRe, slabBasisIm]
      simp only [hs, ↓reduceIte]; ring
    simp_rw [hterm_re] at hexp_re
    have hsum_re : Summable fun p ↦ slabCoeffRe c L p (t, x) * slabBasisRe a L p (s, y) :=
      Summable.of_norm_bounded (g := fun p ↦ ‖c p‖) hsum0 fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (norm_fourier_prod_mul_le (c p) L p (t, x)).1
          (abs_slabBasis_le_one a L p (s, y)).1 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    have hsum_im : Summable fun p ↦ slabCoeffIm c L p (t, x) * slabBasisIm a L p (s, y) :=
      Summable.of_norm_bounded (g := fun p ↦ ‖c p‖) hsum0 fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (norm_fourier_prod_mul_le (c p) L p (t, x)).2
          (abs_slabBasis_le_one a L p (s, y)).2 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    have hcomb : HasSum (fun i : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦
        Sum.elim (fun p ↦ slabCoeffRe c L p (t, x)) (fun p ↦ slabCoeffIm c L p (t, x)) i *
        Sum.elim (slabBasisRe a L) (slabBasisIm a L) i (s, y))
        ((∑' p, slabCoeffRe c L p (t, x) * slabBasisRe a L p (s, y)) +
          ∑' p, slabCoeffIm c L p (t, x) * slabBasisIm a L p (s, y)) :=
      HasSum.sum hsum_re.hasSum hsum_im.hasSum
    rw [← hsum_re.tsum_add hsum_im, hexp_re.tsum_eq] at hcomb; exact hcomb
  · have habs : (R : ℝ) ≤ |t - s| := by
      dsimp only [a, L] at hs
      by_cases h1 : (n : ℝ) - (R : ℝ) - 2 ≤ s
      · have h2 : ¬ s ≤ (n : ℝ) - (R : ℝ) - 2 + (2 * (R : ℝ) + 6) :=
          fun h ↦ hs ⟨h1, h⟩
        push Not at h2; rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
      · push Not at h1; rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    rw [hR_supp (t - s) (x - y) habs]
    have h0 : (fun i : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦
        Sum.elim (fun p ↦ slabCoeffRe c L p (t, x)) (fun p ↦ slabCoeffIm c L p (t, x)) i *
        Sum.elim (slabBasisRe a L) (slabBasisIm a L) i (s, y)) = 0 := funext fun i ↦ by
      cases i <;> simp [slabBasisRe, slabBasisIm, hs]
    rw [h0]; exact hasSum_zero

private lemma slabBasis_memLp_and_sq_le (a : ℝ) {L : ℝ} (hL_pos : 0 < L) (p : ℤ × ℤ) :
    (MemLp (slabBasisRe a L p) 2 (torusSpaceTimeMeasure 1) ∧
      ∫ z, (slabBasisRe a L p z) ^ 2 ∂torusSpaceTimeMeasure 1 ≤ L) ∧
    (MemLp (slabBasisIm a L p) 2 (torusSpaceTimeMeasure 1) ∧
      ∫ z, (slabBasisIm a L p z) ^ 2 ∂torusSpaceTimeMeasure 1 ≤ L) := by
  let S : Set (ℝ × UnitAddTorus (Fin 1)) := Icc a (a + L) ×ˢ univ
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hS_vol : torusSpaceTimeMeasure 1 S = ENNReal.ofReal L := by
    change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) S = _
    dsimp only [S]
    rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left, measure_univ, mul_one]
  have hcont_c : Continuous fun sy : ℝ × UnitAddTorus (Fin 1) ↦
      fourier (-p.1) (sy.1 : AddCircle L) * fourier (-p.2) (sy.2 0) :=
    (((fourier (-p.1)).continuous.comp QuotientAddGroup.continuous_mk).comp continuous_fst).mul
      (((fourier (-p.2)).continuous.comp
        (continuous_apply (0 : Fin 1) : Continuous fun x : UnitAddTorus (Fin 1) ↦ x 0)).comp
        continuous_snd)
  have hmk : ∀ (g : ℝ × UnitAddTorus (Fin 1) → ℝ), Measurable g →
      (∀ sy, sy ∉ S → g sy = 0) → (∀ sy, |g sy| ≤ 1) →
      MemLp g 2 (torusSpaceTimeMeasure 1) ∧
        ∫ z, (g z) ^ 2 ∂torusSpaceTimeMeasure 1 ≤ L := fun g hg hsupp hle ↦ by
    have hfin : torusSpaceTimeMeasure 1 S ≠ ⊤ := by rw [hS_vol]; exact ENNReal.ofReal_lt_top.ne
    refine ⟨MemLp.mono (memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℝ) (Or.inr hfin))
      hg.aestronglyMeasurable (.of_forall fun sy ↦ ?_), ?_⟩
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hsy : sy ∈ S
      · rw [indicator_of_mem hsy, abs_one]; exact hle sy
      · rw [indicator_of_notMem hsy, hsupp sy hsy, abs_zero]
    · have hint : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (torusSpaceTimeMeasure 1) :=
        (integrable_indicator_iff hS_meas).mpr (integrableOn_const hfin)
      calc ∫ z, (g z) ^ 2 ∂torusSpaceTimeMeasure 1
          ≤ ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂torusSpaceTimeMeasure 1 :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint
              (.of_forall fun sy ↦ by
                dsimp only
                by_cases hsy : sy ∈ S
                · rw [indicator_of_mem hsy, ← sq_abs]
                  exact (pow_le_pow_left₀ (abs_nonneg _) (hle sy) 2).trans (by norm_num)
                · rw [indicator_of_notMem hsy, hsupp sy hsy, zero_pow two_ne_zero])
        _ = L := by
            rw [integral_indicator hS_meas, setIntegral_const, Measure.real_def,
              hS_vol, ENNReal.toReal_ofReal hL_pos.le, smul_eq_mul, mul_one]
  refine ⟨hmk _ (Measurable.ite (measurableSet_Icc.preimage measurable_fst)
      (Complex.continuous_re.measurable.comp hcont_c.measurable) measurable_const)
      (fun _ h ↦ ite_eq_right (fun h' ↦ False.elim (h ⟨h', trivial⟩)))
      (fun sy ↦ (abs_slabBasis_le_one _ _ p sy).1),
    hmk _ (Measurable.ite (measurableSet_Icc.preimage measurable_fst)
      ((Complex.continuous_im.measurable.comp hcont_c.measurable).neg) measurable_const)
      (fun _ h ↦ ite_eq_right (fun h' ↦ False.elim (h ⟨h', trivial⟩)))
      (fun sy ↦ (abs_slabBasis_le_one _ _ p sy).2)⟩

/-- **Existence of smooth modifications of mollified 1D periodic space-time white noise**:
given any centered periodic white noise `W` on $\mathbb{R} \times \mathbb{T}^1$, parabolic
mollifier `ρ`, and scale `ε > 0`, there exists a globally $C^\infty$ modification `ξEps`
satisfying `IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps`. -/
theorem exists_isSmoothMollifiedWhiteNoiseFor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (_hε : 0 < ε) :
    ∃ ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
      IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps := by
  classical
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  obtain ⟨R, c, hR1, hR_supp, hsum_m, hexp⟩ :=
    kernel2DFourier_decay_and_expansion hρ.1 hρ.2.1 ε
  let L : ℝ := 2 * (R : ℝ) + 6
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let aSlab : ℤ → ℝ := fun n ↦ (n : ℝ) - (R : ℝ) - 2
  let slabSet : ℤ → Set (ℝ × UnitAddTorus (Fin 1)) :=
    fun n ↦ Icc (aSlab n) (aSlab n + L) ×ˢ univ
  have hslab_meas : ∀ n, MeasurableSet (slabSet n) := fun _ ↦
    measurableSet_Icc.prod MeasurableSet.univ
  have hslab_vol : ∀ n, torusSpaceTimeMeasure 1 (slabSet n) = ENNReal.ofReal L := fun n ↦ by
    change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) (slabSet n) = _
    dsimp only [slabSet]
    rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left, measure_univ, mul_one]
  have hbasis_lp_sq := fun n p ↦ slabBasis_memLp_and_sq_le (aSlab n) hL_pos p
  let XRe : ℤ → ℤ × ℤ → Ω → ℝ := fun n p ↦
    (hW.memLp_two _).aestronglyMeasurable.aemeasurable.mk (W (slabBasisRe (aSlab n) L p))
  let XIm : ℤ → ℤ × ℤ → Ω → ℝ := fun n p ↦
    (hW.memLp_two _).aestronglyMeasurable.aemeasurable.mk (W (slabBasisIm (aSlab n) L p))
  have hXRe_meas : ∀ n p, Measurable (XRe n p) := fun _ _ ↦
    (hW.memLp_two _).aestronglyMeasurable.aemeasurable.measurable_mk
  have hXIm_meas : ∀ n p, Measurable (XIm n p) := fun _ _ ↦
    (hW.memLp_two _).aestronglyMeasurable.aemeasurable.measurable_mk
  have hXRe_ae : ∀ n p, W (slabBasisRe (aSlab n) L p) =ᵐ[μ] XRe n p := fun _ _ ↦
    (hW.memLp_two _).aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hXIm_ae : ∀ n p, W (slabBasisIm (aSlab n) L p) =ᵐ[μ] XIm n p := fun _ _ ↦
    (hW.memLp_two _).aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hXabs_meas : ∀ n p, Measurable fun om ↦ |XRe n p om| + |XIm n p om| := fun n p ↦
    (continuous_abs.measurable.comp (hXRe_meas n p)).add
      (continuous_abs.measurable.comp (hXIm_meas n p))
  let goodSet : Set Ω := {om : Ω | ∀ (n : ℤ) (m : ℕ), Summable fun p : ℤ × ℤ ↦
    (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖ * (|XRe n p om| + |XIm n p om|)}
  have hgood_ae : ∀ᵐ om ∂μ, om ∈ goodSet := by
    have hall : ∀ᵐ om ∂μ, ∀ q : ℤ × ℕ, Summable fun p : ℤ × ℤ ↦
        (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ q.2 * ‖c p‖ *
          (|XRe q.1 p om| + |XIm q.1 p om|) := by
      rw [ae_all_iff]; intro ⟨n, m⟩
      have hX_abs : ∀ p, ∫⁻ om, ‖|XRe n p om| + |XIm n p om|‖ₑ ∂μ ≤
          ENNReal.ofReal (2 * (1 + L)) := fun p ↦ by
        calc ∫⁻ om, ‖|XRe n p om| + |XIm n p om|‖ₑ ∂μ
            ≤ ∫⁻ om, (‖XRe n p om‖ₑ + ‖XIm n p om‖ₑ) ∂μ := lintegral_mono fun om ↦ by
              rw [Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
                ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs,
                ← Real.eNorm_eq_ofReal_abs]
          _ = (∫⁻ om, ‖XRe n p om‖ₑ ∂μ) + (∫⁻ om, ‖XIm n p om‖ₑ ∂μ) :=
              lintegral_add_left (hXRe_meas n p).eNorm _
          _ ≤ ENNReal.ofReal (1 + L) + ENNReal.ofReal (1 + L) := add_le_add
              (lintegral_enorm_le_of_whiteNoise_ae hW (hbasis_lp_sq n p).1.1
                (hbasis_lp_sq n p).1.2 (hXRe_ae n p))
              (lintegral_enorm_le_of_whiteNoise_ae hW (hbasis_lp_sq n p).2.1
                (hbasis_lp_sq n p).2.2 (hXIm_ae n p))
          _ = ENNReal.ofReal (2 * (1 + L)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
      have hlt : ∫⁻ om, (∑' p : ℤ × ℤ,
          ENNReal.ofReal ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖) *
            ‖|XRe n p om| + |XIm n p om|‖ₑ) ∂μ < ⊤ := by
        rw [lintegral_tsum fun p ↦ ((hXabs_meas n p).eNorm.const_mul _).aemeasurable]
        calc ∑' p : ℤ × ℤ, ∫⁻ om, ENNReal.ofReal ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖) *
                  ‖|XRe n p om| + |XIm n p om|‖ₑ ∂μ
            ≤ ∑' p : ℤ × ℤ, ENNReal.ofReal ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖) *
                ENNReal.ofReal (2 * (1 + L)) :=
              CompleteLattice.summable.tsum_le_tsum (fun p ↦ by
                rw [lintegral_const_mul _ (hXabs_meas n p).eNorm]
                exact mul_le_mul' le_rfl (hX_abs p)) CompleteLattice.summable
          _ = ENNReal.ofReal (∑' p : ℤ × ℤ, (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖) *
                ENNReal.ofReal (2 * (1 + L)) := by
              rw [ENNReal.tsum_mul_right,
                ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_m m)]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      filter_upwards [ae_lt_top (Measurable.tsum fun p ↦
        (hXabs_meas n p).eNorm.const_mul _) hlt.ne] with om hom
      exact (ENNReal.summable_toReal hom.ne).congr fun p ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (a := |XRe n p om| + |XIm n p om|)
          (add_nonneg (abs_nonneg _) (abs_nonneg _)), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
    filter_upwards [hall] with om hom n m; exact hom (n, m)
  have hgood_meas : MeasurableSet goodSet := by
    have hrew : goodSet = ⋂ (q : ℤ × ℕ), ⋃ (M : ℕ), ⋂ (F : Finset (ℤ × ℤ)),
        {om : Ω | ∑ p ∈ F, (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ q.2 * ‖c p‖ *
          (|XRe q.1 p om| + |XIm q.1 p om|) ≤ (M : ℝ)} := by
      ext om; simp only [goodSet, mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine ⟨fun h ⟨n, m⟩ ↦ ?_, fun h n m ↦ ?_⟩
      · obtain ⟨M, hM⟩ := exists_nat_ge (∑' p : ℤ × ℤ,
          (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ m * ‖c p‖ * (|XRe n p om| + |XIm n p om|))
        exact ⟨M, fun F ↦ ((h n m).sum_le_tsum F (fun _ _ ↦ by positivity)).trans hM⟩
      · obtain ⟨M, hM⟩ := h (n, m); exact summable_of_sum_le (fun _ ↦ by positivity) hM
    rw [hrew]
    refine MeasurableSet.iInter fun ⟨n, m⟩ ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun F ↦ measurableSet_le
        (Finset.measurable_sum F fun p _ ↦ (hXabs_meas n p).const_mul _) measurable_const
  let slabField : ℤ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ := fun n om tx ↦
    if om ∈ goodSet then
      ∑' p : ℤ × ℤ, (slabCoeffRe c L p tx * XRe n p om + slabCoeffIm c L p tx * XIm n p om)
    else 0
  let ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ := fun om tx ↦
    slabWeight (⌊tx.1 + 1 / 2⌋ - 1) tx.1 * slabField (⌊tx.1 + 1 / 2⌋ - 1) om tx +
      slabWeight ⌊tx.1 + 1 / 2⌋ tx.1 * slabField ⌊tx.1 + 1 / 2⌋ om tx
  refine ⟨ξEps, ?_, ?_, ?_⟩
  · filter_upwards [hgood_ae] with om hom
    have hslab_smooth : ∀ n : ℤ, ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
        slabField n om (w.1, torusQuotient 1 w.2) := fun n ↦ by
      simp only [slabField, hom, ↓reduceIte]
      exact fourierSeries_slab_contDiff (by dsimp only [L]; linarith) c
        (fun p ↦ XRe n p om) (fun p ↦ XIm n p om) (hom n)
    rw [contDiff_iff_contDiffAt]; intro ⟨t₀, y₀⟩
    let k₀ : ℤ := ⌊t₀⌋; let S₀ : Finset ℤ := Finset.Icc (k₀ - 2) (k₀ + 2)
    have hfin_cd : ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
        ∑ n ∈ S₀, slabWeight n w.1 * slabField n om (w.1, torusQuotient 1 w.2) :=
      ContDiff.sum fun n _ ↦ ((contDiff_slabWeight n).comp contDiff_fst).mul (hslab_smooth n)
    refine hfin_cd.contDiffAt.congr_of_eventuallyEq ?_
    have hmem : (t₀, y₀) ∈ Ioo ((k₀ : ℝ) - 1) ((k₀ : ℝ) + 2) ×ˢ (univ : Set (Fin 1 → ℝ)) :=
      ⟨⟨by linarith [Int.floor_le t₀], by linarith [Int.lt_floor_add_one t₀]⟩, mem_univ _⟩
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem] with ⟨t, y⟩ ⟨ht, _⟩
    dsimp only [ξEps]; set k : ℤ := ⌊t + 1 / 2⌋
    have hk_ge : k₀ - 1 ≤ k :=
      Int.le_floor.mpr (by push_cast; linarith [ht.1] : ((k₀ - 1 : ℤ) : ℝ) ≤ t + 1 / 2)
    have hk_le : k ≤ k₀ + 2 := by
      have h3 : k < k₀ + 3 := by
        exact_mod_cast (Int.floor_le _).trans_lt (by push_cast; linarith [ht.2] :
          t + 1 / 2 < ((k₀ + 3 : ℤ) : ℝ))
      omega
    rw [Finset.sum_eq_add (a := k - 1) (b := k) (by omega)
      (fun n _ ⟨h1, h2⟩ ↦ by rw [slabWeight_eq_zero_of_ne_pair t h1 h2, zero_mul])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
  · intro tx
    obtain ⟨S, hS_mono, hS_cov⟩ := exists_monotone_finset_cover (ℤ × ℤ)
    have hslab_meas_om : ∀ n : ℤ, Measurable fun om ↦ slabField n om tx := fun n ↦ by
      let G : ℕ → Ω → ℝ := fun N om ↦ if om ∈ goodSet then
        ∑ p ∈ S N, (slabCoeffRe c L p tx * XRe n p om + slabCoeffIm c L p tx * XIm n p om) else 0
      refine measurable_of_tendsto_metrizable (f := G)
        (fun N ↦ Measurable.ite hgood_meas (Finset.measurable_sum _ fun p _ ↦
          ((hXRe_meas n p).const_mul _).add ((hXIm_meas n p).const_mul _)) measurable_const)
        (tendsto_pi_nhds.mpr fun om ↦ ?_)
      dsimp only [G, slabField]
      by_cases hom : om ∈ goodSet
      · simp only [hom, ↓reduceIte]
        have hsum_om : Summable fun p : ℤ × ℤ ↦
            slabCoeffRe c L p tx * XRe n p om + slabCoeffIm c L p tx * XIm n p om := by
          refine Summable.of_norm_bounded (g := fun p ↦ 2 *
              ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 0 * ‖c p‖ * (|XRe n p om| + |XIm n p om|)))
            ((hom n 0).mul_left 2) fun p ↦ ?_
          have hcf := norm_fourier_prod_mul_le (c p) L p tx
          rw [Real.norm_eq_abs, pow_zero, one_mul]; dsimp only [slabCoeffRe, slabCoeffIm]
          calc |(c p * (fourier p.1 (tx.1 : AddCircle L) * fourier p.2 (tx.2 0))).re *
                  XRe n p om +
                (c p * (fourier p.1 (tx.1 : AddCircle L) * fourier p.2 (tx.2 0))).im *
                  XIm n p om|
              ≤ ‖c p‖ * |XRe n p om| + ‖c p‖ * |XIm n p om| :=
                ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans
                  (add_le_add (mul_le_mul_of_nonneg_right hcf.1 (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right hcf.2 (abs_nonneg _)))
            _ ≤ 2 * (‖c p‖ * (|XRe n p om| + |XIm n p om|)) := by
                nlinarith [norm_nonneg (c p), abs_nonneg (XRe n p om), abs_nonneg (XIm n p om)]
        exact tendsto_sum_of_monotone hsum_om hS_mono hS_cov
      · simp only [hom, ↓reduceIte]; exact tendsto_const_nhds
    exact ((hslab_meas_om _).const_mul _).add ((hslab_meas_om _).const_mul _)
  · intro ⟨t, x⟩
    let ψ : ℝ × UnitAddTorus (Fin 1) → ℝ := fun sy ↦
      torusPeriodizedKernel 1 ρ ε (t - sy.1, x - sy.2)
    have hψ_cont : Continuous ψ := by
      have hcomp : Continuous ((torusPeriodizedKernel 1 ρ ε) ∘ Prod.map id (torusQuotient 1)) := by
        have heq : (torusPeriodizedKernel 1 ρ ε) ∘ Prod.map id (torusQuotient 1) =
            fun w ↦ torusPeriodizedKernel 1 ρ ε (w.1, torusQuotient 1 w.2) :=
          funext fun ⟨_, _⟩ ↦ rfl
        rw [heq]; exact (contDiff_torusPeriodizedKernel_comp_quotient hρ.1 hρ.2.1 ε).continuous
      have hq := (IsOpenQuotientMap.id.prodMap
        (isOpenQuotientMap_torusQuotient 1)).isQuotientMap.continuous_iff.mpr hcomp
      exact hq.comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
    have hsum0 : Summable fun p : ℤ × ℤ ↦ ‖c p‖ := by simpa only [pow_zero, one_mul] using hsum_m 0
    have hslab_ae : ∀ n : ℤ, t ∈ Icc ((n : ℝ) - 1) ((n : ℝ) + 2) →
        (fun om ↦ slabField n om (t, x)) =ᵐ[μ] W ψ := fun n ht ↦ by
      have hψ_supp : ∀ sy, sy ∉ slabSet n → ψ sy = 0 := fun ⟨s, y⟩ hsy ↦ by
        have hs : s ∉ Icc (aSlab n) (aSlab n + L) := fun hs ↦ hsy ⟨hs, mem_univ y⟩
        dsimp only [aSlab, L] at hs
        refine hR_supp (t - s) (x - y) ?_
        by_cases h1 : (n : ℝ) - (R : ℝ) - 2 ≤ s
        · have h2 : ¬ s ≤ (n : ℝ) - (R : ℝ) - 2 + (2 * (R : ℝ) + 6) := fun h ↦ hs ⟨h1, h⟩
          push Not at h2; rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
        · push Not at h1; rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      have hψ_lp : MemLp ψ 2 (torusSpaceTimeMeasure 1) := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
          (hψ_cont.continuousOn : ContinuousOn ψ (slabSet n))
        refine MemLp.mono (memLp_indicator_const 2 (hslab_meas n).nullMeasurableSet (max 0 M)
          (Or.inr (by rw [hslab_vol n]; exact ENNReal.ofReal_lt_top.ne)))
          hψ_cont.aestronglyMeasurable (.of_forall fun sy ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hsy : sy ∈ slabSet n
        · rw [indicator_of_mem hsy, abs_of_nonneg (le_max_left 0 M)]
          exact (Real.norm_eq_abs _ ▸ hM sy hsy).trans (le_max_right 0 M)
        · rw [indicator_of_notMem hsy, hψ_supp sy hsy, abs_zero]
      have ha_sum : Summable fun i : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦
          |Sum.elim (fun p ↦ slabCoeffRe c L p (t, x)) (fun p ↦ slabCoeffIm c L p (t, x)) i| :=
        Summable.sum _
          (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
            (fun p ↦ (norm_fourier_prod_mul_le (c p) L p (t, x)).1) hsum0)
          (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
            (fun p ↦ (norm_fourier_prod_mul_le (c p) L p (t, x)).2) hsum0)
      have htsum_ae := whiteNoise_tsum_ae_eq hW ha_sum
        (φ := Sum.elim (slabBasisRe (aSlab n) L) (slabBasisIm (aSlab n) L))
        (Sum.rec (fun p ↦ (hbasis_lp_sq n p).1.1) (fun p ↦ (hbasis_lp_sq n p).2.1))
        (Sum.rec (fun p ↦ (hbasis_lp_sq n p).1.2) (fun p ↦ (hbasis_lp_sq n p).2.2))
        hψ_lp (hslab_meas n) (by rw [hslab_vol n]; exact ENNReal.ofReal_lt_top)
        (Sum.rec (fun _ _ hsy ↦ ite_eq_right fun h ↦ False.elim (hsy ⟨h, mem_univ _⟩))
          (fun _ _ hsy ↦ ite_eq_right fun h ↦ False.elim (hsy ⟨h, mem_univ _⟩)))
        hψ_supp
        (Sum.rec (fun p sy ↦ (abs_slabBasis_le_one _ _ p sy).1)
          (fun p sy ↦ (abs_slabBasis_le_one _ _ p sy).2))
        (slab_fourier_hasSum_kernel hR_supp hsum0 hexp ht x) (X := Sum.elim (XRe n) (XIm n))
        (Sum.rec (hXRe_meas n) (hXIm_meas n)) (Sum.rec (hXRe_ae n) (hXIm_ae n))
      filter_upwards [hgood_ae, htsum_ae] with om hom hts
      dsimp only [slabField]; simp only [hom, ↓reduceIte]; rw [← hts]
      have hsum_re : Summable fun p ↦ slabCoeffRe c L p (t, x) * XRe n p om :=
        Summable.of_norm_bounded (hom n 0) fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, pow_zero, one_mul]
          exact mul_le_mul (norm_fourier_prod_mul_le (c p) L p (t, x)).1
            (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) (norm_nonneg _)
      have hsum_im : Summable fun p ↦ slabCoeffIm c L p (t, x) * XIm n p om :=
        Summable.of_norm_bounded (hom n 0) fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, pow_zero, one_mul]
          exact mul_le_mul (norm_fourier_prod_mul_le (c p) L p (t, x)).2
            (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) (norm_nonneg _)
      rw [hsum_re.tsum_add hsum_im]
      exact (HasSum.sum hsum_re.hasSum hsum_im.hasSum).tsum_eq.symm
    set k : ℤ := ⌊t + 1 / 2⌋
    have hk_le := Int.floor_le (t + 1 / 2); have hk_lt := Int.lt_floor_add_one (t + 1 / 2)
    filter_upwards [hslab_ae (k - 1) (by push_cast; constructor <;> linarith),
      hslab_ae k ⟨by linarith, by linarith⟩] with om h1 h2
    dsimp only [ξEps]; rw [h1, h2, ← add_mul, slabWeight_sum_two t, one_mul]

end SmoothModification

end ProbabilityTheory
