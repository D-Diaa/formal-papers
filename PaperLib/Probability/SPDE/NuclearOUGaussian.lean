module

public import PaperLib.Probability.SPDE.GaussianProjectiveProcess
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance

/-!
# Hilbert-Space-Valued Centered Gaussian Processes

This module reconstructs a Hilbert-space-valued process from a projective-limit coordinate
Gaussian measure on `[0, T] × ι` via an orthonormal Hilbert basis `b`, proves almost-sure `ℓ²`
membership and `edist` measurability, establishes the Kolmogorov–Chentsov `(4, 2)` fourth-moment
increment estimate, and proves `L²`-convergence of finite basis inner-product expansions under
standard Lean axioms.
-/

public section

open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Topology

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section HilbertProcess

variable {ι : Type*} [Countable ι]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Hilbert-space-valued process reconstructed from coordinate samples in an orthonormal basis `b`,
falling back to `0` on the null event where the coordinate sequence is not square-summable. -/
noncomputable def hilbertBasisProcess {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    (t : Set.Icc (0 : ℝ) T) (ω : (Set.Icc (0 : ℝ) T × ι) → ℝ) : H₁ := by
  classical
  exact if h : Memℓp (fun i : ι ↦ ω (t, i)) 2 then b.repr.symm ⟨fun i ↦ ω (t, i), h⟩ else 0

omit [Countable ι] in
/-- Evaluation of `hilbertBasisProcess` when the coordinate sequence at time `t` lies in `ℓ²`. -/
theorem hilbertBasisProcess_of_memLp {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    (t : Set.Icc (0 : ℝ) T) (ω : (Set.Icc (0 : ℝ) T × ι) → ℝ)
    (h : Memℓp (fun i : ι ↦ ω (t, i)) 2) :
    hilbertBasisProcess b t ω = b.repr.symm ⟨fun i ↦ ω (t, i), h⟩ := by
  classical
  unfold hilbertBasisProcess
  split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma measurable_ennreal_tsum {Ω : Type*} [MeasurableSpace Ω]
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ ∑' i : ι, f i ω) := by
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω) :
    ∫ ω, f ω * g ω ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  set a := ∫ ω, g ω ^ 2 ∂P
  set b := ∫ ω, f ω * g ω ∂P
  set d := ∫ ω, f ω ^ 2 ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hd : 0 ≤ d := integral_nonneg fun _ ↦ sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun ω ↦ mul_nonneg (hf_nn ω) (hg_nn ω)
  have hquad : ∀ c : ℝ, 0 ≤ a * c ^ 2 - 2 * b * c + d := by
    intro c
    have h0 : 0 ≤ ∫ ω, (f ω - c * g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (f ω - c * g ω) ^ 2 = f ω ^ 2 - (2 * c) * (f ω * g ω) + c ^ 2 * g ω ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp] at h0
    rw [integral_add (f := fun ω ↦ f ω ^ 2 - (2 * c) * (f ω * g ω))
        (g := fun ω ↦ c ^ 2 * g ω ^ 2)
        (hf2.sub (hfg.const_mul (2 * c))) (hg2.const_mul (c ^ 2)),
      integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ (2 * c) * (f ω * g ω))
        hf2 (hfg.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hsq : b ^ 2 ≤ a * d := by
    by_cases ha0 : a = 0
    · by_contra hgt
      push Not at hgt
      have hbpos : 0 < b := by nlinarith
      have hbad := hquad ((d + 1) / (2 * b))
      rw [ha0, zero_mul, zero_sub] at hbad
      have hsimp : 2 * b * ((d + 1) / (2 * b)) = d + 1 := by field_simp
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbad := hquad (b / a)
      have h1 : a * (b / a) ^ 2 - 2 * b * (b / a) + d = d - b ^ 2 / a := by field_simp; ring
      rw [h1] at hbad
      have h2 : b ^ 2 / a ≤ d := by linarith
      exact (div_le_iff₀ hapos).mp h2 |>.trans_eq (mul_comm _ _)
  rw [← Real.sqrt_mul hd]
  calc b = √(b ^ 2) := (Real.sqrt_sq hb).symm
    _ ≤ √(d * a) := Real.sqrt_le_sqrt (by linarith)

private lemma lintegral_coord_sq_tsum_le {T : ℝ}
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (t : Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2)
        ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) ≤
      ENNReal.ofReal (C₀ * ∑' i : ι, w i) := by
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have hmeas : ∀ i : ι, Measurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
      ENNReal.ofReal ((ω (t, i)) ^ 2)) := fun i ↦
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply (t, i)).pow_const 2)
  rw [lintegral_tsum fun i ↦ (hmeas i).aemeasurable]
  have hterm : ∀ i : ι, ∫⁻ ω, ENNReal.ofReal ((ω (t, i)) ^ 2) ∂P ≤ ENNReal.ofReal (C₀ * w i) := by
    intro i
    let I : Finset (Set.Icc (0 : ℝ) T × ι) := {(t, i)}
    have hmem_i : MemLp (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (t, i)) 2 P :=
      ((hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
          ⟨(t, i), Finset.mem_singleton_self _⟩)).memLp_two
    rw [← ofReal_integral_eq_lintegral_ofReal hmem_i.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hsq : ∫ ω, (ω (t, i)) ^ 2 ∂P = K (t, i) (t, i) := by
      simp_rw [sq]
      exact integral_mul_eval_centeredGaussianProcessMeasure hK_symm hK_psd (t, i) (t, i)
    rw [hsq]
    exact ENNReal.ofReal_le_ofReal (hK_var t i)
  calc ∑' i : ι, ∫⁻ ω, ENNReal.ofReal ((ω (t, i)) ^ 2) ∂P
      ≤ ∑' i : ι, ENNReal.ofReal (C₀ * w i) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' i : ι, C₀ * w i) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg hC₀ (hw_nn i))
          (hw_sum.mul_left C₀)).symm
    _ = ENNReal.ofReal (C₀ * ∑' i : ι, w i) := by rw [tsum_mul_left]

/-- Almost surely under `centeredGaussianProcessMeasure`, the coordinate sequence at time `t`
belongs to `ℓ²(ι)` when the diagonal covariance is dominated by a summable weight `w`. -/
theorem ae_memLp_hilbertBasisProcess {T : ℝ}
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (t : Set.Icc (0 : ℝ) T) :
    ∀ᵐ ω ∂(centeredGaussianProcessMeasure K hK_symm hK_psd),
      Memℓp (fun i : ι ↦ ω (t, i)) 2 := by
  have hmeas : ∀ i : ι, Measurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
      ENNReal.ofReal ((ω (t, i)) ^ 2)) := fun i ↦
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply (t, i)).pow_const 2)
  have hlint : ∫⁻ ω, ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2)
      ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) < ∞ :=
    lt_of_le_of_lt (lintegral_coord_sq_tsum_le hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t)
      ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (measurable_ennreal_tsum hmeas) hlint.ne] with ω hω
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hnn : (∑' i : ι, ((Real.toNNReal ((ω (t, i)) ^ 2) : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
    simpa [ENNReal.ofReal] using hω.ne
  have hsumm : Summable (fun i : ι ↦ (ω (t, i)) ^ 2) :=
    (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hnn).congr fun i ↦
      Real.coe_toNNReal _ (sq_nonneg _)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsumm

omit [Countable ι] in
private lemma lp_sub_norm_sq {f g : ι → ℝ} (hf : Memℓp f 2) (hg : Memℓp g 2) :
    ‖(⟨f, hf⟩ : lp (fun _ : ι ↦ ℝ) 2) - ⟨g, hg⟩‖ ^ 2 = ∑' i : ι, (f i - g i) ^ 2 := by
  let v : lp (fun _ : ι ↦ ℝ) 2 := ⟨f, hf⟩ - ⟨g, hg⟩
  have hsub := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsub
  rw [hsub]
  congr 1

omit [Countable ι] in
private lemma summable_sq_of_memLp {f : ι → ℝ} (hf : Memℓp f 2) :
    Summable (fun i : ι ↦ f i ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hf
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hf

/-- Measurability of pairwise distances of `hilbertBasisProcess`. -/
theorem aemeasurable_edist_hilbertBasisProcess {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (s t : Set.Icc (0 : ℝ) T) :
    AEMeasurable (fun ω ↦ edist (hilbertBasisProcess b s ω) (hilbertBasisProcess b t ω))
      (centeredGaussianProcessMeasure K hK_symm hK_psd) := by
  have hmeas_sum : Measurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
      (∑' i : ι, ENNReal.ofReal ((ω (s, i) - ω (t, i)) ^ 2)) ^ ((1 : ℝ) / 2)) :=
    (measurable_ennreal_tsum fun i ↦ ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply (s, i)).sub (measurable_pi_apply (t, i))).pow_const 2)).pow_const _
  refine hmeas_sum.aemeasurable.congr ?_
  filter_upwards [ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var s,
    ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t] with ω hs ht
  rw [hilbertBasisProcess_of_memLp b s ω hs, hilbertBasisProcess_of_memLp b t ω ht,
    edist_dist, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
  let v_diff : lp (fun _ : ι ↦ ℝ) 2 :=
    (⟨fun i ↦ ω (s, i), hs⟩ : lp (fun _ : ι ↦ ℝ) 2) - ⟨fun i ↦ ω (t, i), ht⟩
  have hnorm_sq : ‖v_diff‖ ^ 2 = ∑' i : ι, (ω (s, i) - ω (t, i)) ^ 2 := lp_sub_norm_sq hs ht
  have hsumm : Summable (fun i : ι ↦ (ω (s, i) - ω (t, i)) ^ 2) :=
    summable_sq_of_memLp (hs.sub ht)
  change (∑' i : ι, ENNReal.ofReal ((ω (s, i) - ω (t, i)) ^ 2)) ^ ((1 : ℝ) / 2) =
    ENNReal.ofReal ‖v_diff‖
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm, ← hnorm_sq,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

omit [Countable ι] in
private lemma lintegral_coord_diff_prod_sq_le {T : ℝ}
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hK_inc : ∀ (s t : Set.Icc (0 : ℝ) T) (i : ι),
      K (s, i) (s, i) - 2 * K (s, i) (t, i) + K (t, i) (t, i) ≤
        C₁ * |(s : ℝ) - (t : ℝ)| * w i)
    (s t : Set.Icc (0 : ℝ) T) (i j : ι) :
    ∫⁻ ω, ENNReal.ofReal ((ω (s, i) - ω (t, i)) ^ 2 * (ω (s, j) - ω (t, j)) ^ 2)
        ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) ≤
      ENNReal.ofReal (3 * C₁ ^ 2 * (w i * w j) * |(s : ℝ) - (t : ℝ)| ^ 2) := by
  classical
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have h4_int : ∀ k : ι,
      Integrable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ((ω (s, k) - ω (t, k)) ^ 2) ^ 2) P := by
    intro k
    let I : Finset (Set.Icc (0 : ℝ) T × ι) := {(s, k), (t, k)}
    let sk : I := ⟨(s, k), Finset.mem_insert_self _ _⟩
    let tk : I := ⟨(t, k), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    let Lk : (I → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) sk -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) tk
    have hG : HasGaussianLaw (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (s, k) - ω (t, k)) P := by
      simpa [Lk, sk, tk] using
        (hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map_fun Lk
    have hsq4 := (hG.memLp (p := 4) (by norm_num)).integrable_norm_rpow (by norm_num)
      ENNReal.ofNat_ne_top
    refine hsq4.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  have hprod_int : Integrable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
      (ω (s, i) - ω (t, i)) ^ 2 * (ω (s, j) - ω (t, j)) ^ 2) P := by
    refine ((h4_int i).add (h4_int j)).mono'
      (((measurable_pi_apply (s, i)).sub (measurable_pi_apply (t, i))).pow_const 2 |>.mul
        (((measurable_pi_apply (s, j)).sub (measurable_pi_apply (t, j))).pow_const
          2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg ((ω (s, i) - ω (t, i)) ^ 2 - (ω (s, j) - ω (t, j)) ^ 2)]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcs := integral_mul_le_sqrt_mul_sqrt (h4_int i) (h4_int j) hprod_int
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hbd_k : ∀ k : ι,
      √(∫ ω, ((ω (s, k) - ω (t, k)) ^ 2) ^ 2 ∂P) ≤ √3 * (C₁ * |(s : ℝ) - (t : ℝ)| * w k) := by
    intro k
    have hpow4 : ∫ ω, ((ω (s, k) - ω (t, k)) ^ 2) ^ 2 ∂P =
        3 * (K (s, k) (s, k) - 2 * K (s, k) (t, k) + K (t, k) (t, k)) ^ 2 := by
      simp_rw [← pow_mul]
      exact integral_sub_pow_four_centeredGaussianProcessMeasure hK_symm hK_psd (s, k) (t, k)
    rw [hpow4, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    have hnn : 0 ≤ K (s, k) (s, k) - 2 * K (s, k) (t, k) + K (t, k) (t, k) := by
      have h2 := integral_mul_eval_centeredGaussianProcessMeasure hK_symm hK_psd
      have hvar0 : 0 ≤ ∫ ω, (ω (s, k) - ω (t, k)) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      let I : Finset (Set.Icc (0 : ℝ) T × ι) := {(s, k), (t, k)}
      have hm1 : MemLp (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (s, k)) 2 P :=
        ((hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
            ⟨(s, k), Finset.mem_insert_self _ _⟩)).memLp_two
      have hm2 : MemLp (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (t, k)) 2 P :=
        ((hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
            ⟨(t, k), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)).memLp_two
      have hexp : ∀ ω : (Set.Icc (0 : ℝ) T × ι) → ℝ,
          (ω (s, k) - ω (t, k)) ^ 2 =
            ω (s, k) * ω (s, k) - 2 * (ω (s, k) * ω (t, k)) + ω (t, k) * ω (t, k) :=
        fun _ ↦ by ring
      simp_rw [hexp] at hvar0
      rw [integral_add
          (f := fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
            ω (s, k) * ω (s, k) - 2 * (ω (s, k) * ω (t, k)))
          (g := fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (t, k) * ω (t, k))
          ((hm1.integrable_mul hm1).sub ((hm1.integrable_mul hm2).const_mul 2))
          (hm2.integrable_mul hm2),
        integral_sub (f := fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (s, k) * ω (s, k))
          (g := fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ 2 * (ω (s, k) * ω (t, k)))
          (hm1.integrable_mul hm1) ((hm1.integrable_mul hm2).const_mul 2),
        integral_const_mul, h2, h2, h2] at hvar0
      exact hvar0
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hK_inc s t k) (Real.sqrt_nonneg 3)
  calc ∫ ω, (ω (s, i) - ω (t, i)) ^ 2 * (ω (s, j) - ω (t, j)) ^ 2 ∂P
      ≤ √(∫ ω, ((ω (s, i) - ω (t, i)) ^ 2) ^ 2 ∂P) *
          √(∫ ω, ((ω (s, j) - ω (t, j)) ^ 2) ^ 2 ∂P) := hcs
    _ ≤ (√3 * (C₁ * |(s : ℝ) - (t : ℝ)| * w i)) *
          (√3 * (C₁ * |(s : ℝ) - (t : ℝ)| * w j)) :=
        mul_le_mul (hbd_k i) (hbd_k j) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg hC₁ (abs_nonneg _)) (hw_nn i)))
    _ = (√3 * √3) * C₁ ^ 2 * (w i * w j) * |(s : ℝ) - (t : ℝ)| ^ 2 := by ring
    _ = 3 * C₁ ^ 2 * (w i * w j) * |(s : ℝ) - (t : ℝ)| ^ 2 := by
        rw [Real.mul_self_sqrt (by norm_num)]

/-- Kolmogorov–Chentsov `(4, 2)` fourth-moment bound for `hilbertBasisProcess`. -/
theorem lintegral_edist_pow_four_hilbertBasisProcess_le {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (hK_inc : ∀ (s t : Set.Icc (0 : ℝ) T) (i : ι),
      K (s, i) (s, i) - 2 * K (s, i) (t, i) + K (t, i) (t, i) ≤
        C₁ * |(s : ℝ) - (t : ℝ)| * w i)
    (s t : Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, edist (hilbertBasisProcess b s ω) (hilbertBasisProcess b t ω) ^ (4 : ℝ)
        ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) ≤
      (Real.toNNReal (3 * C₁ ^ 2 * (∑' i : ι, w i) ^ 2) : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have hae : (fun ω ↦ edist (hilbertBasisProcess b s ω) (hilbertBasisProcess b t ω) ^ (4 : ℝ)) =ᵐ[P]
      fun ω ↦ ∑' p : ι × ι,
        ENNReal.ofReal ((ω (s, p.1) - ω (t, p.1)) ^ 2 * (ω (s, p.2) - ω (t, p.2)) ^ 2) := by
    filter_upwards [ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var s,
      ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t] with ω hs ht
    rw [hilbertBasisProcess_of_memLp b s ω hs, hilbertBasisProcess_of_memLp b t ω ht,
      edist_dist, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    let v_diff : lp (fun _ : ι ↦ ℝ) 2 :=
      (⟨fun i ↦ ω (s, i), hs⟩ : lp (fun _ : ι ↦ ℝ) 2) - ⟨fun i ↦ ω (t, i), ht⟩
    have hnorm_sq : ‖v_diff‖ ^ 2 = ∑' i : ι, (ω (s, i) - ω (t, i)) ^ 2 := lp_sub_norm_sq hs ht
    have hsumm : Summable (fun i : ι ↦ (ω (s, i) - ω (t, i)) ^ 2) :=
      summable_sq_of_memLp (hs.sub ht)
    change ENNReal.ofReal ‖v_diff‖ ^ (4 : ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v_diff) (by positivity),
      show ‖v_diff‖ ^ (4 : ℝ) = (‖v_diff‖ ^ 2) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num,
      hnorm_sq, sq, tsum_mul_tsum_of_summable_norm (hsumm.norm) (hsumm.norm)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hsumm.mul_of_nonneg hsumm (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _))
  rw [lintegral_congr_ae hae]
  have hmeas_p : ∀ p : ι × ι, AEMeasurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
      ENNReal.ofReal ((ω (s, p.1) - ω (t, p.1)) ^ 2 * (ω (s, p.2) - ω (t, p.2)) ^ 2)) P :=
    fun p ↦ (ENNReal.measurable_ofReal.comp
      ((((measurable_pi_apply (s, p.1)).sub (measurable_pi_apply (t, p.1))).pow_const 2).mul
        (((measurable_pi_apply (s, p.2)).sub (measurable_pi_apply (t, p.2))).pow_const
          2))).aemeasurable
  rw [lintegral_tsum hmeas_p]
  calc ∑' p : ι × ι,
        ∫⁻ ω, ENNReal.ofReal ((ω (s, p.1) - ω (t, p.1)) ^ 2 * (ω (s, p.2) - ω (t, p.2)) ^ 2) ∂P
      ≤ ∑' p : ι × ι, ENNReal.ofReal (3 * C₁ ^ 2 * (w p.1 * w p.2) * |(s : ℝ) - (t : ℝ)| ^ 2) :=
        tsum_le_tsum fun p ↦ lintegral_coord_diff_prod_sq_le hK_symm hK_psd hC₁ hw_nn hK_inc s t
          p.1 p.2
    _ = ENNReal.ofReal (∑' p : ι × ι, 3 * C₁ ^ 2 * (w p.1 * w p.2) * |(s : ℝ) - (t : ℝ)| ^ 2) := by
        have hprod_sum : Summable (fun p : ι × ι ↦ w p.1 * w p.2) :=
          hw_sum.mul_of_nonneg hw_sum hw_nn hw_nn
        have hscaled : Summable (fun p : ι × ι ↦
            3 * C₁ ^ 2 * (w p.1 * w p.2) * |(s : ℝ) - (t : ℝ)| ^ 2) :=
          (hprod_sum.mul_left (3 * C₁ ^ 2)).mul_right (|(s : ℝ) - (t : ℝ)| ^ 2)
        exact (ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by
          have := mul_nonneg (hw_nn p.1) (hw_nn p.2); positivity) hscaled).symm
    _ = ENNReal.ofReal (3 * C₁ ^ 2 * (∑' i : ι, w i) ^ 2 * |(s : ℝ) - (t : ℝ)| ^ 2) := by
        congr 1
        have hmul : ∑' p : ι × ι, w p.1 * w p.2 = (∑' i : ι, w i) ^ 2 := by
          rw [sq, tsum_mul_tsum_of_summable_norm hw_sum.norm hw_sum.norm]
        rw [tsum_mul_right, tsum_mul_left, hmul]
    _ = (Real.toNNReal (3 * C₁ ^ 2 * (∑' i : ι, w i) ^ 2) : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_mul (by positivity), edist_dist, Subtype.dist_eq, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
          show |(s : ℝ) - (t : ℝ)| ^ (2 : ℝ) = |(s : ℝ) - (t : ℝ)| ^ 2 by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        rfl

omit [Countable ι] in
private lemma tendsto_tsum_tail_sq_zero [DecidableEq ι] {c : ι → ℝ}
    (hc : Summable (fun i : ι ↦ c i ^ 2))
    (F : ℕ → Finset ι) (hF_cover : ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N, i ∈ F n) :
    Tendsto (fun n ↦ ∑' i : ι, if i ∈ F n then (0 : ℝ) else c i ^ 2) atTop (𝓝 0) := by
  have hfin_tend : Tendsto (fun n ↦ ∑ i ∈ F n, c i ^ 2) atTop (𝓝 (∑' i : ι, c i ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hc.hasSum ε hε
    choose N hN using hF_cover
    refine ⟨s.sup N, fun n hn ↦ ?_⟩
    have hsub : s ⊆ F n := fun i hi ↦ hN i n ((Finset.le_sup hi).trans hn)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hc.sum_le_tsum (F n) fun _ _ ↦ sq_nonneg _)),
      neg_sub]
    have hle := hc.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hmono : ∑ i ∈ s, c i ^ 2 ≤ ∑ i ∈ F n, c i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hs' := hs s le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hs'
    linarith
  have hrew : ∀ n, (∑' i : ι, if i ∈ F n then (0 : ℝ) else c i ^ 2) =
      (∑' i : ι, c i ^ 2) - ∑ i ∈ F n, c i ^ 2 := fun n ↦ by
    have hfin : Summable (fun i : ι ↦ if i ∈ F n then c i ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := F n) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hrem : Summable (fun i : ι ↦ if i ∈ F n then (0 : ℝ) else c i ^ 2) := by
      refine (hc.sub hfin).congr fun i ↦ ?_
      by_cases hi : i ∈ F n <;> simp [hi]
    have hadd := hfin.tsum_add hrem
    have hsum_eq : ∑' i : ι, ((if i ∈ F n then c i ^ 2 else 0) +
        (if i ∈ F n then 0 else c i ^ 2)) = ∑' i : ι, c i ^ 2 := by
      congr 1; ext i; by_cases hi : i ∈ F n <;> simp [hi]
    have hfin_eq : ∑' i : ι, (if i ∈ F n then c i ^ 2 else 0) = ∑ i ∈ F n, c i ^ 2 := by
      rw [tsum_eq_sum (s := F n) (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi)]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    linarith
  simp_rw [hrew]
  have hsub := (tendsto_const_nhds (x := ∑' i : ι, c i ^ 2)).sub hfin_tend
  rw [sub_self] at hsub
  exact hsub

omit [Countable ι] in
private lemma sq_tail_inner_le [DecidableEq ι] {c x : ι → ℝ} (hc : Memℓp c 2) (hx : Memℓp x 2)
    (s : Finset ι) :
    ((∑ i ∈ s, c i * x i) - ∑' i : ι, c i * x i) ^ 2 ≤
      (∑' i : ι, if i ∈ s then (0 : ℝ) else c i ^ 2) * ∑' i : ι, x i ^ 2 := by
  have hc_sq : Summable (fun i : ι ↦ c i ^ 2) := summable_sq_of_memLp hc
  have hx_sq : Summable (fun i : ι ↦ x i ^ 2) := summable_sq_of_memLp hx
  have hprod : Summable (fun i : ι ↦ c i * x i) := by
    refine Summable.of_norm_bounded (hc_sq.add hx_sq) fun i ↦ ?_
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|c i| - |x i|), abs_mul (c i) (x i), sq_abs (c i), sq_abs (x i)]
  have hsub_eq : (∑' i : ι, c i * x i) - (∑ i ∈ s, c i * x i) =
      ∑' i : ι, if i ∈ s then (0 : ℝ) else c i * x i := by
    have hfin : Summable (fun i : ι ↦ if i ∈ s then c i * x i else 0) :=
      summable_of_ne_finset_zero (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hrem : Summable (fun i : ι ↦ if i ∈ s then (0 : ℝ) else c i * x i) := by
      refine (hprod.sub hfin).congr fun i ↦ ?_
      by_cases hi : i ∈ s <;> simp [hi]
    have hadd := hfin.tsum_add hrem
    have hsum_eq : ∑' i : ι, ((if i ∈ s then c i * x i else 0) +
        (if i ∈ s then 0 else c i * x i)) = ∑' i : ι, c i * x i := by
      congr 1; ext i; by_cases hi : i ∈ s <;> simp [hi]
    have hfin_eq : ∑' i : ι, (if i ∈ s then c i * x i else 0) = ∑ i ∈ s, c i * x i := by
      rw [tsum_eq_sum (s := s) (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi)]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    linarith
  rw [← neg_sq, neg_sub, hsub_eq]
  have hv_mem : Memℓp (fun i : ι ↦ if i ∈ s then (0 : ℝ) else c i) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine hc_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    by_cases hi : i ∈ s <;> simp [hi, Real.norm_eq_abs, sq_nonneg]
  let v_tail : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ if i ∈ s then 0 else c i, hv_mem⟩
  let w_vec : lp (fun _ : ι ↦ ℝ) 2 := ⟨x, hx⟩
  have hcs_sq : ⟪v_tail, w_vec⟫_ℝ ^ 2 ≤ ‖v_tail‖ ^ 2 * ‖w_vec‖ ^ 2 := by
    rw [← sq_abs ⟪v_tail, w_vec⟫_ℝ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v_tail w_vec) 2
  have hinner_v : ⟪v_tail, w_vec⟫_ℝ = ∑' i : ι, if i ∈ s then (0 : ℝ) else c i * x i := by
    rw [lp.inner_eq_tsum (𝕜 := ℝ)]
    congr 1; ext i; by_cases hi : i ∈ s <;> simp [v_tail, w_vec, hi, mul_comm]
  have hnorm_v : ‖v_tail‖ ^ 2 = ∑' i : ι, if i ∈ s then (0 : ℝ) else c i ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v_tail
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    rw [h]; congr 1; ext i; by_cases hi : i ∈ s <;> simp [v_tail, hi]
  have hnorm_w : ‖w_vec‖ ^ 2 = ∑' i : ι, x i ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w_vec
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    exact h
  rwa [hinner_v, hnorm_v, hnorm_w] at hcs_sq

/-- `L²(P)` convergence of finite basis expansions to `ω ↦ ⟪hilbertBasisProcess b t ω, u⟫_ℝ`. -/
theorem tendsto_L2_inner_hilbertBasisProcess {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (F : ℕ → Finset ι) (hF_cover : ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N, i ∈ F n)
    (t : Set.Icc (0 : ℝ) T) (u : H₁) :
    AEStronglyMeasurable (fun ω ↦ ⟪hilbertBasisProcess b t ω, u⟫_ℝ)
        (centeredGaussianProcessMeasure K hK_symm hK_psd) ∧
      MemLp (fun ω ↦ ⟪hilbertBasisProcess b t ω, u⟫_ℝ) 2
        (centeredGaussianProcessMeasure K hK_symm hK_psd) ∧
      Tendsto (fun n ↦ eLpNorm
        (fun ω ↦ (∑ i ∈ F n, (b.repr u i) * ω (t, i)) - ⟪hilbertBasisProcess b t ω, u⟫_ℝ) 2
        (centeredGaussianProcessMeasure K hK_symm hK_psd))
        atTop (𝓝 0) := by
  classical
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have hS_meas : ∀ n : ℕ, Measurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
      ∑ i ∈ F n, (b.repr u i) * ω (t, i)) := fun n ↦
    Finset.measurable_sum (F n) fun i _ ↦ measurable_const.mul (measurable_pi_apply (t, i))
  have htail_0 : Tendsto (fun n ↦ ∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2)
      atTop (𝓝 0) :=
    tendsto_tsum_tail_sq_zero (summable_sq_of_memLp (lp.memℓp (b.repr u))) F hF_cover
  have hinner_eq : ∀ ω : (Set.Icc (0 : ℝ) T × ι) → ℝ, Memℓp (fun i : ι ↦ ω (t, i)) 2 →
      ⟪hilbertBasisProcess b t ω, u⟫_ℝ = ∑' i : ι, (b.repr u i) * ω (t, i) := by
    intro ω hω
    rw [hilbertBasisProcess_of_memLp b t ω hω, ← b.repr.inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
    have hlp := lp.inner_eq_tsum (𝕜 := ℝ)
      (⟨fun i ↦ ω (t, i), hω⟩ : lp (fun _ : ι ↦ ℝ) 2) (b.repr u)
    simpa [mul_comm] using hlp
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ F n, (b.repr u i) * ω (t, i)) atTop
      (𝓝 ⟪hilbertBasisProcess b t ω, u⟫_ℝ) := by
    filter_upwards [ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t] with ω hω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq0 : Tendsto (fun n ↦
        ((∑ i ∈ F n, (b.repr u i) * ω (t, i)) - ⟪hilbertBasisProcess b t ω, u⟫_ℝ) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa using htail_0.mul_const (∑' i : ι, (ω (t, i)) ^ 2))
      rw [hinner_eq ω hω]
      exact sq_tail_inner_le (lp.memℓp (b.repr u)) hω (F n)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hmeas_inner : AEStronglyMeasurable (fun ω ↦ ⟪hilbertBasisProcess b t ω, u⟫_ℝ) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hS_meas n).aestronglyMeasurable) hpt
  have hlint_ω2 := lintegral_coord_sq_tsum_le hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t
  have hmem_inner : MemLp (fun ω ↦ ⟪hilbertBasisProcess b t ω, u⟫_ℝ) 2 P := by
    change eLpNorm (fun ω ↦ ⟪hilbertBasisProcess b t ω, u⟫_ℝ) 2 P < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas_inner]
    simp only [ENNReal.toReal_ofNat]
    have hae_le : (fun ω ↦ ‖⟪hilbertBasisProcess b t ω, u⟫_ℝ‖ₑ ^ (2 : ℝ)) ≤ᵐ[P]
        fun ω ↦ ENNReal.ofReal (‖u‖ ^ 2) * ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2) := by
      filter_upwards [ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t]
        with ω hω
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        show |⟪hilbertBasisProcess b t ω, u⟫_ℝ| ^ (2 : ℝ) = ⟪hilbertBasisProcess b t ω, u⟫_ℝ ^ 2
          by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs],
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_sq_of_memLp hω),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcs2 : ⟪hilbertBasisProcess b t ω, u⟫_ℝ ^ 2 ≤
          ‖hilbertBasisProcess b t ω‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← sq_abs ⟪hilbertBasisProcess b t ω, u⟫_ℝ, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ u) 2
      have hnormX : ‖hilbertBasisProcess b t ω‖ ^ 2 = ∑' i : ι, (ω (t, i)) ^ 2 := by
        rw [hilbertBasisProcess_of_memLp b t ω hω, LinearIsometryEquiv.norm_map]
        have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (⟨fun i ↦ ω (t, i), hω⟩ : lp (fun _ : ι ↦ ℝ) 2)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
        exact h
      rw [hnormX] at hcs2
      linarith
    have hbound : ∫⁻ ω, ‖⟪hilbertBasisProcess b t ω, u⟫_ℝ‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (‖u‖ ^ 2 * (C₀ * ∑' i : ι, w i)) := by
      calc ∫⁻ ω, ‖⟪hilbertBasisProcess b t ω, u⟫_ℝ‖ₑ ^ (2 : ℝ) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (‖u‖ ^ 2) * ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2) ∂P :=
            lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (‖u‖ ^ 2) * ∫⁻ ω, ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2) ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (C₀ * ∑' i : ι, w i) := by gcongr
        _ = ENNReal.ofReal (‖u‖ ^ 2 * (C₀ * ∑' i : ι, w i)) :=
            (ENNReal.ofReal_mul (sq_nonneg _)).symm
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  refine ⟨hmeas_inner, hmem_inner, ?_⟩
  have hupper : Tendsto (fun n ↦
      ENNReal.ofReal ((∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2) *
        (C₀ * ∑' i : ι, w i)) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦
        (∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2) *
          (C₀ * ∑' i : ι, w i)) atTop (𝓝 0) := by
      simpa using htail_0.mul_const (C₀ * ∑' i : ι, w i)
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simp only [ENNReal.ofReal_zero] at h1
    have h2 := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0 |>.comp h1
    rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
    fun n ↦ ?_
  have hmeas_diff : AEStronglyMeasurable
      (fun ω ↦ (∑ i ∈ F n, (b.repr u i) * ω (t, i)) - ⟪hilbertBasisProcess b t ω, u⟫_ℝ) P :=
    (hS_meas n).aestronglyMeasurable.sub hmeas_inner
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas_diff]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hae_le : (fun ω ↦ ‖(∑ i ∈ F n, (b.repr u i) * ω (t, i)) -
      ⟪hilbertBasisProcess b t ω, u⟫_ℝ‖ₑ ^ (2 : ℝ)) ≤ᵐ[P]
      fun ω ↦ ENNReal.ofReal (∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2) *
        ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2) := by
    filter_upwards [ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      show |(∑ i ∈ F n, (b.repr u i) * ω (t, i)) - ⟪hilbertBasisProcess b t ω, u⟫_ℝ| ^ (2 : ℝ) =
        ((∑ i ∈ F n, (b.repr u i) * ω (t, i)) - ⟪hilbertBasisProcess b t ω, u⟫_ℝ) ^ 2 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs],
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_sq_of_memLp hω),
      ← ENNReal.ofReal_mul (tsum_nonneg fun i ↦ by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hinner_eq ω hω]
    exact sq_tail_inner_le (lp.memℓp (b.repr u)) hω (F n)
  calc ∫⁻ ω, ‖(∑ i ∈ F n, (b.repr u i) * ω (t, i)) - ⟪hilbertBasisProcess b t ω, u⟫_ℝ‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2) *
          ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2) ∂P := lintegral_mono_ae hae_le
    _ = ENNReal.ofReal (∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2) *
          ∫⁻ ω, ∑' i : ι, ENNReal.ofReal ((ω (t, i)) ^ 2) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2) *
          ENNReal.ofReal (C₀ * ∑' i : ι, w i) := by gcongr
    _ = ENNReal.ofReal ((∑' i : ι, if i ∈ F n then (0 : ℝ) else (b.repr u i) ^ 2) *
          (C₀ * ∑' i : ι, w i)) :=
        (ENNReal.ofReal_mul (tsum_nonneg fun i ↦ by split_ifs <;> positivity)).symm

end HilbertProcess

end PaperLib.ProbabilityTheory
