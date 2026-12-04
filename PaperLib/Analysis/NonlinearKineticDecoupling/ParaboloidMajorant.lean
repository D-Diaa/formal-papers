module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidWeights

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weighted Parabolic Rescaling and Cap Majorants

Exact-exponent weighted parabolic rescaling and locally constant / tube-constant cap majorants
`F_τ` and `G_τ` for the Bourgain–Demeter ball inflation and multiscale iteration.

## Main declarations

* `MeasureTheory.norm_parabolicRescaleCLE_symm_le`,
  `MeasureTheory.lintegral_comp_parabolicRescaleCLE`.
* `MeasureTheory.rescaleWeightConst`, `MeasureTheory.weightedParabolicRescaling`.
* `MeasureTheory.capMajorant`, `MeasureTheory.smoothedCapMajorant`.
* `MeasureTheory.enorm_sq_le_capMajorant`, `MeasureTheory.cap_l2_le_smoothedCapMajorant`,
  `MeasureTheory.smoothedCapMajorant_tube_const`,
  `MeasureTheory.setLIntegral_smoothedCapMajorant_rpow_le`.
-/

@[expose] public section

open Set Function Finset Filter
open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace Convolution
open scoped SchwartzMap

namespace MeasureTheory

/-! ### Exact-exponent weighted parabolic rescaling -/

section WeightedRescaling

/-- Operator norm bound for the inverse parabolic automorphism `(parabolicRescaleCLE c₀ hσ).symm`
when `|c₀ i| ≤ 1` and `0 < σ ≤ 1`. -/
lemma norm_parabolicRescaleCLE_symm_le {d : ℕ} {c₀ : Fin d → ℝ} (hc₀ : ∀ i, |c₀ i| ≤ 1)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖(parabolicRescaleCLE c₀ hσ0.ne').symm y‖ ≤
      3 * ((d + 1 : ℕ) : ℝ) * (σ ^ 2)⁻¹ * ‖y‖ := by
  have hσ2_pos : 0 < σ ^ 2 := pow_pos hσ0 2
  have hinv_le : σ⁻¹ ≤ (σ ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hσ0 hσ2_pos]; nlinarith
  have hcoord : ∀ j : Fin (d + 1),
      |((parabolicRescaleCLE c₀ hσ0.ne').symm y) j| ≤ 3 * (σ ^ 2)⁻¹ * ‖y‖ := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hval : ((parabolicRescaleCLE c₀ hσ0.ne').symm y) (Fin.last d) =
          (σ ^ 2)⁻¹ * y (Fin.last d) := parabolicRescaleCLE_symm_last c₀ hσ0.ne' y
      rw [hval, abs_mul, abs_of_pos (inv_pos.2 hσ2_pos)]
      have hy : |y (Fin.last d)| ≤ ‖y‖ := PiLp.norm_apply_le y (Fin.last d)
      nlinarith [inv_pos.2 hσ2_pos, norm_nonneg y]
    · have hval : ((parabolicRescaleCLE c₀ hσ0.ne').symm y) (Fin.castSucc i) =
          σ⁻¹ * y (Fin.castSucc i) - 2 * c₀ i * ((σ ^ 2)⁻¹ * y (Fin.last d)) :=
        parabolicRescaleCLE_symm_castSucc c₀ hσ0.ne' y i
      rw [hval]
      have hy1 : |y (Fin.castSucc i)| ≤ ‖y‖ := PiLp.norm_apply_le y (Fin.castSucc i)
      have hy2 : |y (Fin.last d)| ≤ ‖y‖ := PiLp.norm_apply_le y (Fin.last d)
      have htri : |σ⁻¹ * y (Fin.castSucc i) - 2 * c₀ i * ((σ ^ 2)⁻¹ * y (Fin.last d))| ≤
          |σ⁻¹ * y (Fin.castSucc i)| + |2 * c₀ i * ((σ ^ 2)⁻¹ * y (Fin.last d))| :=
        abs_sub _ _
      have h1 : |σ⁻¹ * y (Fin.castSucc i)| ≤ (σ ^ 2)⁻¹ * ‖y‖ := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hσ0)]
        exact mul_le_mul hinv_le hy1 (abs_nonneg _) (inv_nonneg.2 hσ2_pos.le)
      have h2 : |2 * c₀ i * ((σ ^ 2)⁻¹ * y (Fin.last d))| ≤ 2 * (σ ^ 2)⁻¹ * ‖y‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
          abs_of_pos (inv_pos.2 hσ2_pos)]
        have hc := hc₀ i
        have hmul1 : |c₀ i| * ((σ ^ 2)⁻¹ * |y (Fin.last d)|) ≤ 1 * ((σ ^ 2)⁻¹ * ‖y‖) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left hy2 (inv_nonneg.2 hσ2_pos.le))
            (by positivity) zero_le_one
        linarith
      linarith
  have hRHS_nn : 0 ≤ 3 * ((d + 1 : ℕ) : ℝ) * (σ ^ 2)⁻¹ * ‖y‖ := by positivity
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hRHS_nn]
  calc ∑ j : Fin (d + 1), ‖((parabolicRescaleCLE c₀ hσ0.ne').symm y) j‖ ^ 2
      ≤ ∑ _j : Fin (d + 1), (3 * (σ ^ 2)⁻¹ * ‖y‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (((parabolicRescaleCLE c₀ hσ0.ne').symm y) j),
            show 0 ≤ 3 * (σ ^ 2)⁻¹ * ‖y‖ by positivity]) (hcoord j)
    _ = ((d + 1 : ℕ) : ℝ) * (3 * (σ ^ 2)⁻¹ * ‖y‖) ^ 2 := by simp
    _ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * (3 * (σ ^ 2)⁻¹ * ‖y‖) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
        have hd2 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
    _ = (3 * ((d + 1 : ℕ) : ℝ) * (σ ^ 2)⁻¹ * ‖y‖) ^ 2 := by ring

/-- Change of variables in `lintegral` along `parabolicRescaleCLE c₀ hσ`
(no measurability needed). -/
lemma lintegral_comp_parabolicRescaleCLE {d : ℕ} (c₀ : Fin d → ℝ) {σ : ℝ} (hσ0 : 0 < σ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞) :
    ∫⁻ x, g (parabolicRescaleCLE c₀ hσ0.ne' x) =
      ENNReal.ofReal ((σ ^ (d + 2))⁻¹) * ∫⁻ y, g y := by
  set B := parabolicRescaleCLE c₀ hσ0.ne'
  have hmap := map_cle_volume B
  rw [parabolicRescaleCLE_det, abs_of_pos (pow_pos hσ0 (d + 2))] at hmap
  calc ∫⁻ x, g (B x)
      = ∫⁻ y, g y ∂(Measure.map B.toHomeomorph.toMeasurableEquiv volume) :=
          (lintegral_map_equiv g B.toHomeomorph.toMeasurableEquiv).symm
    _ = ∫⁻ y, g y ∂(ENNReal.ofReal ((σ ^ (d + 2))⁻¹) • volume) := by rw [hmap]
    _ = ENNReal.ofReal ((σ ^ (d + 2))⁻¹) * ∫⁻ y, g y := by simp

/-- Change of variables in `lintegral` via `(parabolicRescaleCLE c₀ hσ).symm`. -/
lemma lintegral_eq_mul_lintegral_parabolicRescaleCLE_symm {d : ℕ} (c₀ : Fin d → ℝ)
    {σ : ℝ} (hσ0 : 0 < σ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞) :
    ∫⁻ x, f x =
      ENNReal.ofReal ((σ ^ (d + 2))⁻¹) * ∫⁻ y, f ((parabolicRescaleCLE c₀ hσ0.ne').symm y) := by
  have h := lintegral_comp_parabolicRescaleCLE c₀ hσ0
    (fun y ↦ f ((parabolicRescaleCLE c₀ hσ0.ne').symm y))
  simpa using h

/-- Uniform constant for `weightedParabolicRescaling`, independent of `p ∈ [2, ∞)`, `σ ∈ (0, 1]`,
`M`, `R`, `c₀`, `x₀`, and `D`. -/
noncomputable def rescaleWeightConst (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + 3 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ E) *
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
    ENNReal.ofReal ((3 * ((d + 1 : ℕ) : ℝ)) ^ E) *
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
    latticeSumConst (d + 1) E *
    localWeightConst d (2 * E)

/-- `rescaleWeightConst d E` is finite whenever `d + 1 < E`. -/
lemma rescaleWeightConst_ne_top {d : ℕ} {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) :
    rescaleWeightConst d E ≠ ∞ := by
  have h2E : ((d + 1 : ℕ) : ℝ) < 2 * E := by
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
    linarith
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
      (latticeSumConst_ne_top hE))
    (localWeightConst_ne_top h2E)

/-- **Exact-exponent weighted parabolic rescaling**: transfers global `(ℓ², L^p)` decoupling at
scale `M` to weighted `(ℓ², L^p)` decoupling under `polyMeasure E x₀ R` for caps mapped by
`paraboloidFreqMap c₀ σ` into `paraboloidCap d M`, whenever `M² ≤ σ² R`, preserving the exact
weight exponent `E` with a constant independent of `σ`, `M`, `R`, `c₀`, `x₀`, `p`, and `D`. -/
theorem weightedParabolicRescaling {d M : ℕ} (hM : 1 ≤ M) {ι : Type*}
    (s : Finset ι) {S : ι → Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {c₀ : Fin d → ℝ} (hc₀ : ∀ i, |c₀ i| ≤ 1)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (e : ι → (Fin d → Fin M)) (he_inj : Set.InjOn e s)
    (hmap : ∀ i ∈ s, ∀ ξ ∈ S i, paraboloidFreqMap c₀ σ ξ ∈ paraboloidCap d M (e i))
    {E R : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) (hR : (M : ℝ) ^ 2 ≤ σ ^ 2 * R)
    {p D : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ∞)
    (hdec : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin M ↦ fourierSupportedIn (paraboloidCap d M k)) 2 p D volume)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    HasLpDecoupling s (fun i ↦ fourierSupportedIn (S i)) 2 p
      (rescaleWeightConst d E * D) (polyMeasure E x₀ R) := by
  classical
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  have hd_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hE0 : 0 ≤ E := hd_pos.le.trans hE.le
  have h2E : ((d + 1 : ℕ) : ℝ) < 2 * E := by linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hR'pos : 0 < σ ^ 2 * R := (pow_pos hMpos 2).trans_le hR
  have hRpos : 0 < R := by
    have hσ2 : 0 < σ ^ 2 := pow_pos hσ0 2
    nlinarith
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp2).ne'
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  have hpR2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp2
  have hpR0 : 0 < p.toReal := by linarith
  have h1div_nn : 0 ≤ 1 / p.toReal := by positivity
  have h2div_nn : 0 ≤ 2 / p.toReal := by positivity
  have h1div_le1 : 1 / p.toReal ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num) hpR2).trans (by norm_num)
  set B := parabolicRescaleCLE c₀ hσ0.ne'
  set R' : ℝ := σ ^ 2 * R
  set J : ℝ≥0∞ := ENNReal.ofReal ((σ ^ (d + 2))⁻¹)
  set y₀ : EuclideanSpace ℝ (Fin (d + 1)) := B x₀
  let cgrid : (Fin (d + 1) → ℤ) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun m ↦ y₀ + R' • toEuclidInt m
  let A₀ : ℝ := 3 * ((d + 1 : ℕ) : ℝ)
  have hA₀_ge1 : 1 ≤ A₀ := by simp only [A₀]; linarith
  have hB_dist : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)),
      ‖B.symm u - B.symm v‖ / R ≤ A₀ * (‖u - v‖ / R') := fun u v ↦ by
    have hsub : B.symm u - B.symm v = B.symm (u - v) := (map_sub B.symm u v).symm
    rw [hsub]
    have hnb := norm_parabolicRescaleCLE_symm_le hc₀ hσ0 hσ1 (u - v)
    calc ‖B.symm (u - v)‖ / R
        ≤ (A₀ * (σ ^ 2)⁻¹ * ‖u - v‖) / R := div_le_div_of_nonneg_right hnb hRpos.le
      _ = A₀ * (‖u - v‖ / R') := by
          simp only [R']
          have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ0.ne'
          field_simp
  intro f _hfLp hfS
  have hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) volume :=
    fun i hi ↦ (hfS i hi).1.aestronglyMeasurable
  have hsum_meas : AEStronglyMeasurable (∑ i ∈ s, f i) volume :=
    Finset.aestronglyMeasurable_sum s fun i hi ↦ hf_meas i hi
  -- Push forward each `f i` to `g (e i)` supported on `paraboloidCap d M (e i)`
  let g : (Fin d → Fin M) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun k ↦
    if h : ∃ i ∈ s, e i = k then parabolicPushforward c₀ hσ0.ne' (f h.choose) else 0
  have hg_eq : ∀ i ∈ s, g (e i) = parabolicPushforward c₀ hσ0.ne' (f i) := fun i hi ↦ by
    have hex : ∃ i' ∈ s, e i' = e i := ⟨i, hi, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    rw [he_inj hex.choose_spec.1 hi hex.choose_spec.2]
  have hg_zero : ∀ k : Fin d → Fin M, k ∉ s.image e → g k = 0 := fun k hk ↦ by
    have hnot : ¬ ∃ i ∈ s, e i = k := fun ⟨i, hi, hik⟩ ↦ hk (Finset.mem_image.2 ⟨i, hi, hik⟩)
    simp [g, hnot]
  have hgS : ∀ k : Fin d → Fin M, g k ∈ fourierSupportedIn (paraboloidCap d M k) := fun k ↦ by
    by_cases hex : ∃ i ∈ s, e i = k
    · obtain ⟨i, hi, rfl⟩ := hex
      rw [hg_eq i hi]
      exact parabolicPushforward_mem_fourierSupportedIn c₀ hσ0.ne' (hmap i hi) (hfS i hi)
    · simp only [g, hex, ↓reduceDIte]
      exact zero_mem_fourierSupportedIn _
  have hgLp_vol : ∀ k : Fin d → Fin M, MemLp (g k) p volume := fun k ↦
    memLp_of_fourierSupportedIn_bounded (isBounded_paraboloidCap hM k) (hgS k) hp1
  have hg_meas : ∀ k : Fin d → Fin M, AEStronglyMeasurable (g k) volume :=
    fun k ↦ (hgS k).1.aestronglyMeasurable
  have hsum_g : ∑ k : Fin d → Fin M, g k = parabolicPushforward c₀ hσ0.ne' (∑ i ∈ s, f i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (s.image e)) (fun k _ hk ↦ hg_zero k hk),
      Finset.sum_image (fun a ha b hb hab ↦ he_inj ha hb hab), parabolicPushforward_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hg_eq i hi
  have hnorm_sum : ∀ y, ‖(∑ i ∈ s, f i) (B.symm y)‖ₑ = ‖(∑ k : Fin d → Fin M, g k) y‖ₑ := fun y ↦ by
    rw [hsum_g, enorm_parabolicPushforward]
  have hnorm_i : ∀ i ∈ s, ∀ y, ‖f i (B.symm y)‖ₑ = ‖g (e i) y‖ₑ := fun i hi y ↦ by
    rw [hg_eq i hi, enorm_parabolicPushforward]
  set K₁ : ℝ≥0∞ := ENNReal.ofReal ((1 + 3 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ E) *
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E))
  set Dloc : ℝ≥0∞ := localWeightConst d (2 * E) * D
  let hterm : (Fin (d + 1) → ℤ) → ι → ℝ≥0∞ := fun m i ↦
    pbdWeight E x₀ R (B.symm (cgrid m)) *
      ∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight (2 * E) (cgrid m) R' y
  have hm_step : ∀ m : Fin (d + 1) → ℤ,
      ∫⁻ y in euclidCube (cgrid m) R',
          ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y) ≤
        K₁ * Dloc ^ p.toReal * (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
    intro m
    have hpt : ∀ y ∈ euclidCube (cgrid m) R',
        ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y) ≤
          K₁ * pbdWeight E x₀ R (B.symm (cgrid m)) *
            (‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
              pbdWeight (2 * E) (cgrid m) R' y) := by
      intro y hy
      have hw1 : pbdWeight E x₀ R (B.symm y) ≤
          ENNReal.ofReal ((1 + 3 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ E) *
            pbdWeight E x₀ R (B.symm (cgrid m)) := by
        have hp := pbdWeight_peetre hE0 x₀ hRpos (B.symm y) (B.symm (cgrid m))
        rw [mul_comm] at hp
        refine hp.trans (mul_le_mul_left ?_ _)
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (by linarith [div_nonneg (norm_nonneg (B.symm y - B.symm (cgrid m))) hRpos.le]) ?_ hE0)
        have hdiv : ‖y - cgrid m‖ / R' ≤ ((d + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ hR'pos).2 (norm_sub_le_dim_mul_of_mem_euclidCube hR'pos.le hy)
        have hbd := hB_dist y (cgrid m)
        have hcalc : A₀ * ((d + 1 : ℕ) : ℝ) = 3 * ((d + 1 : ℕ) : ℝ) ^ 2 := by simp only [A₀]; ring
        nlinarith
      have hw2 : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
            pbdWeight (2 * E) (cgrid m) R' y := by
        have hge := polyWeight_ge_on_euclidCube (by linarith : 0 ≤ 2 * E) hR'pos hy
        have hmul : ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
            ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (-(2 * E))) = 1 := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        rw [← hmul]
        exact mul_le_mul_right hge _
      calc ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)
          ≤ ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
              (ENNReal.ofReal ((1 + 3 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ E) *
                pbdWeight E x₀ R (B.symm (cgrid m))) := mul_le_mul_right hw1 _
        _ = ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
              ENNReal.ofReal ((1 + 3 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ E) *
              pbdWeight E x₀ R (B.symm (cgrid m)) * 1 := by ring
        _ ≤ ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
              ENNReal.ofReal ((1 + 3 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ E) *
              pbdWeight E x₀ R (B.symm (cgrid m)) *
              (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
                pbdWeight (2 * E) (cgrid m) R' y) := mul_le_mul_right hw2 _
        _ = K₁ * pbdWeight E x₀ R (B.symm (cgrid m)) *
              (‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
                pbdWeight (2 * E) (cgrid m) R' y) := by simp only [K₁]; ring
    have hloc := localWeightedDecoupling hM h2E hR hp2 hptop hdec (cgrid m) g
      (fun k _ ↦ memLp_polyMeasure_of_memLp_volume (by linarith) (cgrid m) hR'pos (hgLp_vol k))
      (fun k _ ↦ hgS k)
    have hsum_g_meas : AEStronglyMeasurable (∑ k : Fin d → Fin M, g k) volume :=
      Finset.aestronglyMeasurable_sum _ fun k _ ↦ hg_meas k
    have hloc_pow : ∫⁻ y, ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
          pbdWeight (2 * E) (cgrid m) R' y ≤
        Dloc ^ p.toReal *
          (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal *
            pbdWeight (2 * E) (cgrid m) R' y) ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
      rw [eLpNorm_polyMeasure (cgrid m) hR'pos hp0 hptop hsum_g_meas,
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top] at hloc
      have hpow := ENNReal.rpow_le_rpow hloc hpR0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hpR0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hpR0.le, ← ENNReal.rpow_mul,
        show (2 : ℝ≥0∞).toReal = 2 by simp, one_div_mul_eq_div] at hpow
      refine hpow.trans_eq ?_
      congr 2
      have hsum_sub : ∑ k : Fin d → Fin M,
            eLpNorm (g k) p (polyMeasure (2 * E) (cgrid m) R') ^ (2 : ℝ) =
          ∑ k ∈ s.image e,
            eLpNorm (g k) p (polyMeasure (2 * E) (cgrid m) R') ^ (2 : ℝ) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
        rw [hg_zero k hk, eLpNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [hsum_sub, Finset.sum_image (fun a ha b hb hab ↦ he_inj ha hb hab)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eLpNorm_polyMeasure (cgrid m) hR'pos hp0 hptop (hg_meas (e i)), ← ENNReal.rpow_mul,
        one_div_mul_eq_div]
    have hpush : pbdWeight E x₀ R (B.symm (cgrid m)) *
          (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal *
            pbdWeight (2 * E) (cgrid m) R' y) ^ (2 / p.toReal)) ^ (p.toReal / 2) =
        (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
      have hw_eq : pbdWeight E x₀ R (B.symm (cgrid m)) =
          (pbdWeight E x₀ R (B.symm (cgrid m)) ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
        rw [← ENNReal.rpow_mul, show (2 / p.toReal) * (p.toReal / 2) = 1 by field_simp,
          ENNReal.rpow_one]
      conv_lhs => rw [hw_eq]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ p.toReal / 2),
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ h2div_nn]
    calc ∫⁻ y in euclidCube (cgrid m) R',
            ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)
        ≤ ∫⁻ y in euclidCube (cgrid m) R',
            K₁ * pbdWeight E x₀ R (B.symm (cgrid m)) *
              (‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
                pbdWeight (2 * E) (cgrid m) R' y) :=
          setLIntegral_mono' (measurableSet_euclidCube _ _) hpt
      _ ≤ ∫⁻ y, K₁ * pbdWeight E x₀ R (B.symm (cgrid m)) *
            (‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
              pbdWeight (2 * E) (cgrid m) R' y) := setLIntegral_le_lintegral _ _
      _ = K₁ * pbdWeight E x₀ R (B.symm (cgrid m)) *
            ∫⁻ y, ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal *
              pbdWeight (2 * E) (cgrid m) R' y :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            (polyWeight_ne_top _ _ _ _))
      _ ≤ K₁ * pbdWeight E x₀ R (B.symm (cgrid m)) *
            (Dloc ^ p.toReal *
              (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal *
                pbdWeight (2 * E) (cgrid m) R' y) ^ (2 / p.toReal)) ^ (p.toReal / 2)) :=
          mul_le_mul_right hloc_pow _
      _ = K₁ * Dloc ^ p.toReal *
            (pbdWeight E x₀ R (B.symm (cgrid m)) *
              (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal *
                pbdWeight (2 * E) (cgrid m) R' y) ^ (2 / p.toReal)) ^ (p.toReal / 2)) := by
          ring
      _ = K₁ * Dloc ^ p.toReal * (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
          rw [hpush]
  -- Sum `hterm m i` over `m`, canceling `2 * E → E` via Peetre + `hB_dist`
  set K₂ : ℝ≥0∞ := ENNReal.ofReal (A₀ ^ E) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
    latticeSumConst (d + 1) E
  have htsum_term : ∀ i ∈ s,
      (∑' m : Fin (d + 1) → ℤ, hterm m i) ≤
        K₂ * ∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y) := by
    intro i _
    have hstep1 : ∀ m : Fin (d + 1) → ℤ,
        hterm m i ≤ ∫⁻ y, ENNReal.ofReal (A₀ ^ E) *
          (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) *
          pbdWeight E (cgrid m) R' y := by
      intro m
      simp only [hterm]
      rw [← lintegral_const_mul' _ _ (polyWeight_ne_top _ _ _ _)]
      refine lintegral_mono fun y ↦ ?_
      have hpeet : pbdWeight E x₀ R (B.symm (cgrid m)) * pbdWeight (2 * E) (cgrid m) R' y ≤
          ENNReal.ofReal (A₀ ^ E) * pbdWeight E x₀ R (B.symm y) *
            pbdWeight E (cgrid m) R' y := by
        have hb : 0 < 1 + ‖y - cgrid m‖ / R' := by
          linarith [div_nonneg (norm_nonneg (y - cgrid m)) hR'pos.le]
        have hp := pbdWeight_peetre hE0 x₀ hRpos (B.symm (cgrid m)) (B.symm y)
        have h1 : 1 + ‖B.symm (cgrid m) - B.symm y‖ / R ≤ A₀ * (1 + ‖y - cgrid m‖ / R') := by
          have hbd := hB_dist (cgrid m) y
          rw [norm_sub_rev (cgrid m) y] at hbd
          nlinarith
        have hp' : pbdWeight E x₀ R (B.symm (cgrid m)) ≤
            pbdWeight E x₀ R (B.symm y) * ENNReal.ofReal (A₀ ^ E) *
              ENNReal.ofReal ((1 + ‖y - cgrid m‖ / R') ^ E) := by
          calc pbdWeight E x₀ R (B.symm (cgrid m))
              ≤ pbdWeight E x₀ R (B.symm y) *
                  ENNReal.ofReal ((1 + ‖B.symm (cgrid m) - B.symm y‖ / R) ^ E) := hp
            _ ≤ pbdWeight E x₀ R (B.symm y) *
                  ENNReal.ofReal ((A₀ * (1 + ‖y - cgrid m‖ / R')) ^ E) :=
                mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
                  (by linarith [div_nonneg (norm_nonneg (B.symm (cgrid m) - B.symm y)) hRpos.le])
                  h1 hE0)) _
            _ = pbdWeight E x₀ R (B.symm y) * ENNReal.ofReal (A₀ ^ E) *
                  ENNReal.ofReal ((1 + ‖y - cgrid m‖ / R') ^ E) := by
                rw [Real.mul_rpow (by linarith) hb.le,
                  ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) E), mul_assoc]
        have hcan : ENNReal.ofReal ((1 + ‖y - cgrid m‖ / R') ^ E) *
            pbdWeight E (cgrid m) R' y = 1 := by
          rw [polyWeight_def, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), ← Real.rpow_add hb,
            add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        have h2E_eq : pbdWeight (2 * E) (cgrid m) R' y =
            pbdWeight E (cgrid m) R' y * pbdWeight E (cgrid m) R' y := by
          rw [two_mul, polyWeight_add_exp E E (cgrid m) hR'pos y]
        calc pbdWeight E x₀ R (B.symm (cgrid m)) * pbdWeight (2 * E) (cgrid m) R' y
            ≤ (pbdWeight E x₀ R (B.symm y) * ENNReal.ofReal (A₀ ^ E) *
                ENNReal.ofReal ((1 + ‖y - cgrid m‖ / R') ^ E)) *
                (pbdWeight E (cgrid m) R' y * pbdWeight E (cgrid m) R' y) := by
              rw [h2E_eq]; exact mul_le_mul_left hp' _
          _ = ENNReal.ofReal (A₀ ^ E) * pbdWeight E x₀ R (B.symm y) *
                pbdWeight E (cgrid m) R' y *
                (ENNReal.ofReal ((1 + ‖y - cgrid m‖ / R') ^ E) *
                  pbdWeight E (cgrid m) R' y) := by ring
          _ = ENNReal.ofReal (A₀ ^ E) * pbdWeight E x₀ R (B.symm y) *
                pbdWeight E (cgrid m) R' y := by rw [hcan, mul_one]
      calc pbdWeight E x₀ R (B.symm (cgrid m)) *
            (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight (2 * E) (cgrid m) R' y)
          = ‖g (e i) y‖ₑ ^ p.toReal *
              (pbdWeight E x₀ R (B.symm (cgrid m)) * pbdWeight (2 * E) (cgrid m) R' y) := by ring
        _ ≤ ‖g (e i) y‖ₑ ^ p.toReal *
              (ENNReal.ofReal (A₀ ^ E) * pbdWeight E x₀ R (B.symm y) *
                pbdWeight E (cgrid m) R' y) := mul_le_mul_right hpeet _
        _ = ENNReal.ofReal (A₀ ^ E) *
              (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) *
              pbdWeight E (cgrid m) R' y := by ring
    have hmeas_wB : Measurable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        pbdWeight E x₀ R (B.symm y)) :=
      (measurable_polyWeight E x₀ hRpos).comp B.symm.continuous.measurable
    have hmeas_int : ∀ m : Fin (d + 1) → ℤ,
        AEMeasurable (fun y ↦ ENNReal.ofReal (A₀ ^ E) *
          (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) *
          pbdWeight E (cgrid m) R' y) volume := fun m ↦
      (((((hg_meas (e i)).eNorm.pow_const p.toReal).mul hmeas_wB.aemeasurable).const_mul _).mul
        (measurable_polyWeight E (cgrid m) hR'pos).aemeasurable)
    calc ∑' m : Fin (d + 1) → ℤ, hterm m i
        ≤ ∑' m : Fin (d + 1) → ℤ, ∫⁻ y, ENNReal.ofReal (A₀ ^ E) *
            (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) *
            pbdWeight E (cgrid m) R' y := tsum_le_tsum hstep1
      _ = ∫⁻ y, ∑' m : Fin (d + 1) → ℤ, ENNReal.ofReal (A₀ ^ E) *
            (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) *
            pbdWeight E (cgrid m) R' y := (lintegral_tsum hmeas_int).symm
      _ ≤ ∫⁻ y, K₂ * (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) := by
          refine lintegral_mono fun y ↦ ?_
          rw [ENNReal.tsum_mul_left]
          calc ENNReal.ofReal (A₀ ^ E) * (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) *
                ∑' m : Fin (d + 1) → ℤ, pbdWeight E (cgrid m) R' y
              ≤ ENNReal.ofReal (A₀ ^ E) *
                  (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) *
                  (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E) :=
                mul_le_mul_right (tsum_polyWeight_shift_le hE0 y₀ hR'pos y) _
            _ = K₂ * (‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) := by
                simp only [K₂]; ring
      _ = K₂ * ∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            (latticeSumConst_ne_top hE))
  -- Combine via `tsum_finset_rpow_swap_le` and change variables back via `J`
  rw [eLpNorm_polyMeasure x₀ hRpos hp0 hptop hsum_meas,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  have hlhs_cv : ∫⁻ x, ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal * pbdWeight E x₀ R x =
      J * ∫⁻ y, ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y) := by
    rw [lintegral_eq_mul_lintegral_parabolicRescaleCLE_symm c₀ hσ0]
    congr 1; exact lintegral_congr fun y ↦ by rw [hnorm_sum y]
  have hrhs_cv : ∀ i ∈ s,
      eLpNorm (f i) p (polyMeasure E x₀ R) ^ (2 : ℝ) =
        J ^ (2 / p.toReal) *
          (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^ (2 / p.toReal) := by
    intro i hi
    rw [eLpNorm_polyMeasure x₀ hRpos hp0 hptop (hf_meas i hi), ← ENNReal.rpow_mul,
      one_div_mul_eq_div, lintegral_eq_mul_lintegral_parabolicRescaleCLE_symm c₀ hσ0,
      ENNReal.mul_rpow_of_nonneg _ _ h2div_nn]
    congr 2; exact lintegral_congr fun y ↦ by rw [hnorm_i i hi y]
  have hrhs_eq : (∑ i ∈ s, eLpNorm (f i) p (polyMeasure E x₀ R) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      J ^ (1 / p.toReal) *
        (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
          (2 / p.toReal)) ^ (1 / (2 : ℝ)) := by
    have hsum : ∑ i ∈ s, eLpNorm (f i) p (polyMeasure E x₀ R) ^ (2 : ℝ) =
        J ^ (2 / p.toReal) *
          ∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
            (2 / p.toReal) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hrhs_cv
    rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 / p.toReal) * (1 / 2) = 1 / p.toReal by field_simp]
  have hK1_ge1 : 1 ≤ K₁ := by
    have ha : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 3 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ E) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow (by linarith [sq_nonneg ((d + 1 : ℕ) : ℝ)]) hE0)
    have hb : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) (by linarith))
    simpa [K₁] using mul_le_mul' ha hb
  have hK2_ge1 : 1 ≤ K₂ := by
    have ha : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (A₀ ^ E) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hA₀_ge1 hE0)
    have hb : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) hE0)
    have hc : 1 ≤ latticeSumConst (d + 1) E := one_le_latticeSumConst (d + 1) E
    simpa [K₂] using mul_le_mul' (mul_le_mul' ha hb) hc
  have hconst_le : K₁ ^ (1 / p.toReal) * Dloc * K₂ ^ (1 / p.toReal) ≤
      rescaleWeightConst d E * D := by
    have hk1 : K₁ ^ (1 / p.toReal) ≤ K₁ := by
      calc K₁ ^ (1 / p.toReal)
          ≤ K₁ ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hK1_ge1 h1div_le1
        _ = K₁ := ENNReal.rpow_one _
    have hk2 : K₂ ^ (1 / p.toReal) ≤ K₂ := by
      calc K₂ ^ (1 / p.toReal)
          ≤ K₂ ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hK2_ge1 h1div_le1
        _ = K₂ := ENNReal.rpow_one _
    calc K₁ ^ (1 / p.toReal) * Dloc * K₂ ^ (1 / p.toReal)
        ≤ K₁ * Dloc * K₂ := mul_le_mul' (mul_le_mul_left hk1 _) hk2
      _ = rescaleWeightConst d E * D := by simp only [K₁, K₂, Dloc, A₀, rescaleWeightConst]; ring
  rw [hlhs_cv, hrhs_eq, ENNReal.mul_rpow_of_nonneg _ _ h1div_nn]
  calc J ^ (1 / p.toReal) *
        (∫⁻ y, ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
          (1 / p.toReal)
      = J ^ (1 / p.toReal) *
          (∑' m : Fin (d + 1) → ℤ, ∫⁻ y in euclidCube (cgrid m) R',
            ‖(∑ k : Fin d → Fin M, g k) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
              (1 / p.toReal) := by rw [lintegral_tile_int y₀ hR'pos]
    _ ≤ J ^ (1 / p.toReal) *
          (∑' m : Fin (d + 1) → ℤ,
            K₁ * Dloc ^ p.toReal *
              (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2)) ^ (1 / p.toReal) := by
          gcongr with m; exact hm_step m
    _ = J ^ (1 / p.toReal) * (K₁ ^ (1 / p.toReal) * Dloc *
          (∑' m : Fin (d + 1) → ℤ,
            (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2)) ^ (1 / p.toReal)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ h1div_nn,
            ENNReal.mul_rpow_of_nonneg _ _ h1div_nn, ← ENNReal.rpow_mul,
            mul_one_div_cancel hpR0.ne', ENNReal.rpow_one]
    _ ≤ J ^ (1 / p.toReal) * (K₁ ^ (1 / p.toReal) * Dloc *
          (∑ i ∈ s, (∑' m : Fin (d + 1) → ℤ, hterm m i) ^ (2 / p.toReal)) ^ (1 / (2 : ℝ))) :=
          mul_le_mul_right (mul_le_mul_right (tsum_finset_rpow_swap_le s hpR2 hterm) _) _
    _ ≤ J ^ (1 / p.toReal) * (K₁ ^ (1 / p.toReal) * Dloc *
          (∑ i ∈ s, (K₂ * ∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
            (2 / p.toReal)) ^ (1 / (2 : ℝ))) := by
          refine mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow
            (Finset.sum_le_sum fun i hi ↦ ENNReal.rpow_le_rpow (htsum_term i hi) h2div_nn)
            (by norm_num)) _) _
    _ = (K₁ ^ (1 / p.toReal) * Dloc * K₂ ^ (1 / p.toReal)) *
          (J ^ (1 / p.toReal) *
            (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
              (2 / p.toReal)) ^ (1 / (2 : ℝ))) := by
          have hpull : (∑ i ∈ s,
                (K₂ * ∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
                  (2 / p.toReal)) ^ (1 / (2 : ℝ)) =
              K₂ ^ (1 / p.toReal) *
                (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
                  (2 / p.toReal)) ^ (1 / (2 : ℝ)) := by
            have hsum : ∑ i ∈ s,
                  (K₂ * ∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
                    (2 / p.toReal) =
                K₂ ^ (2 / p.toReal) *
                  ∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
                    (2 / p.toReal) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ ENNReal.mul_rpow_of_nonneg _ _ h2div_nn
            rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              show (2 / p.toReal) * (1 / 2) = 1 / p.toReal by field_simp]
          rw [hpull]; ring
    _ ≤ rescaleWeightConst d E * D *
          (J ^ (1 / p.toReal) *
            (∑ i ∈ s, (∫⁻ y, ‖g (e i) y‖ₑ ^ p.toReal * pbdWeight E x₀ R (B.symm y)) ^
              (2 / p.toReal)) ^ (1 / (2 : ℝ))) := mul_le_mul_left hconst_le _

end WeightedRescaling

/-! ### Reproducing Schwartz kernels and locally constant / tube-constant cap majorants -/

section CapMajorant

/-- Weighted Jensen / Hölder inequality for `lintegral` when `1 ≤ r`:
`(∫⁻ x, f x * w x)^r ≤ (∫⁻ x, f x ^ r * w x) * (∫⁻ x, w x)^(r - 1)`. -/
lemma lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {r : ℝ} (hr : 1 ≤ r) {f w : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hw : AEMeasurable w μ) :
    (∫⁻ x, f x * w x ∂μ) ^ r ≤
      (∫⁻ x, f x ^ r * w x ∂μ) * (∫⁻ x, w x ∂μ) ^ (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · simp
  set q : ℝ := r / (r - 1)
  have hrpos : 0 < r := zero_lt_one.trans hgt
  have hrm1 : 0 < r - 1 := sub_pos.2 hgt
  have hqpos : 0 < q := div_pos hrpos hrm1
  have hrq : r.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hgt, ?_⟩
    simp only [q]
    field_simp
    ring
  have hsplit : (fun x ↦ f x * w x) =
      (f * fun x ↦ w x ^ (1 / r)) * (fun x ↦ w x ^ (1 / q)) := by
    ext x
    simp only [Pi.mul_apply, mul_assoc]
    congr 1
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      one_div, one_div, hrq.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrq
    (hf.mul (hw.pow_const (1 / r))) (hw.pow_const (1 / q))
  rw [← hsplit] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold hrpos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hrpos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hrpos.ne', ENNReal.rpow_one,
    show (1 / q) * r = r - 1 by simp only [q]; field_simp] at hpow
  refine hpow.trans_eq ?_
  congr 1
  · refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hrpos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hrpos.ne', ENNReal.rpow_one]
  · congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hqpos.ne', ENNReal.rpow_one]

/-- Smooth radial bump equal to `1` on `Metric.closedBall 0 (d + 2)` and supported inside
`Metric.ball 0 (d + 3)`. -/
noncomputable def unitReproBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d + 1))) where
  rIn := (d : ℝ) + 2
  rOut := (d : ℝ) + 3
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Complex-valued compactly supported smooth cutoff equal to `1` on `closedBall 0 (d + 2)`. -/
noncomputable def unitReproFreq (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
  fun ξ ↦ ((unitReproBump d ξ : ℝ) : ℂ)

/-- `unitReproFreq d` has compact support. -/
lemma unitReproFreq_hasCompactSupport (d : ℕ) : HasCompactSupport (unitReproFreq d) :=
  (unitReproBump d).hasCompactSupport.comp_left Complex.ofReal_zero

/-- `unitReproFreq d` is infinitely differentiable. -/
lemma unitReproFreq_contDiff (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (unitReproFreq d) :=
  Complex.ofRealCLM.contDiff.comp (unitReproBump d).contDiff

/-- Canonical Schwartz reproducing kernel on `ℝ^{d + 1}` with `𝓕 (unitReproKernel d) = 1`
on `Metric.closedBall 0 (d + 2)`. -/
noncomputable def unitReproKernel (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  𝓕⁻ ((unitReproFreq_hasCompactSupport d).toSchwartzMap (unitReproFreq_contDiff d))

/-- `𝓕 (unitReproKernel d) ξ = 1` on `Metric.closedBall 0 (d + 2)`. -/
lemma fourier_unitReproKernel_eq_one (d : ℕ) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((d : ℝ) + 2)) :
    𝓕 ((unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ξ = 1 := by
  have hF : 𝓕 (unitReproKernel d) =
      (unitReproFreq_hasCompactSupport d).toSchwartzMap (unitReproFreq_contDiff d) := by
    simp [unitReproKernel, FourierTransform.fourier_fourierInv_eq]
  have hpt : 𝓕 ((unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ξ =
      unitReproFreq d ξ := by
    have h1 := congrFun (congrArg DFunLike.coe hF) ξ
    simpa [SchwartzMap.fourier_coe] using h1
  rw [hpt, unitReproFreq, (unitReproBump d).one_of_mem_closedBall hξ, Complex.ofReal_one]

/-- `𝓕 (unitReproKernel d) ξ = 0` outside `Metric.ball 0 (d + 3)`. -/
lemma fourier_unitReproKernel_eq_zero (d : ℕ) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ((d : ℝ) + 3)) :
    𝓕 ((unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ξ = 0 := by
  have hF : 𝓕 (unitReproKernel d) =
      (unitReproFreq_hasCompactSupport d).toSchwartzMap (unitReproFreq_contDiff d) := by
    simp [unitReproKernel, FourierTransform.fourier_fourierInv_eq]
  have hpt : 𝓕 ((unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ξ =
      unitReproFreq d ξ := by
    have h1 := congrFun (congrArg DFunLike.coe hF) ξ
    simpa [SchwartzMap.fourier_coe] using h1
  have h0 : unitReproBump d ξ = 0 := by
    by_contra hne
    have hmem : ξ ∈ Function.support (unitReproBump d) := hne
    rw [(unitReproBump d).support_eq] at hmem
    exact hξ hmem
  rw [hpt, unitReproFreq, h0, Complex.ofReal_zero]

/-- Polynomial decay constant `C ≥ 1` for `unitReproKernel d` at exponent `2 * E`. -/
noncomputable def reproDecayConst (d : ℕ) (E : ℝ) : ℝ :=
  (schwartz_polyWeight_decay (unitReproKernel d) (2 * E)).choose

/-- The reproducing-kernel decay constant satisfies `1 ≤ reproDecayConst d E`. -/
lemma one_le_reproDecayConst (d : ℕ) (E : ℝ) : 1 ≤ reproDecayConst d E :=
  (schwartz_polyWeight_decay (unitReproKernel d) (2 * E)).choose_spec.1

/-- Pointwise decay of `unitReproKernel d` at exponent `2 * E`. -/
lemma norm_unitReproKernel_le (d : ℕ) (E : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖unitReproKernel d z‖ ≤ reproDecayConst d E * (1 + ‖z‖) ^ (-(2 * E)) :=
  (schwartz_polyWeight_decay (unitReproKernel d) (2 * E)).choose_spec.2 z

/-- Any `ρ`-cap at center `c` maps under `paraboloidFreqMap c ρ` into `closedBall 0 (d + 2)`. -/
lemma paraboloidFreqMap_mem_closedBall {d : ℕ} (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ_proj : ∀ i : Fin d, |ξ (Fin.castSucc i) - c i| ≤ ρ)
    (hξ_ht : |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ ρ ^ 2) :
    paraboloidFreqMap c ρ ξ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((d : ℝ) + 2) := by
  set η := paraboloidFreqMap c ρ ξ
  have hη_coord : ∀ i : Fin d, |η (Fin.castSucc i)| ≤ 1 := fun i ↦ by
    simp only [η, paraboloidFreqMap_castSucc, abs_mul, abs_of_pos (inv_pos.2 hρ)]
    calc ρ⁻¹ * |ξ (Fin.castSucc i) - c i| ≤ ρ⁻¹ * ρ :=
          mul_le_mul_of_nonneg_left (hξ_proj i) (inv_nonneg.2 hρ.le)
      _ = 1 := inv_mul_cancel₀ hρ.ne'
  have hη_ht : |η (Fin.last d) - ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2| ≤ 1 := by
    simp only [η]
    rw [paraboloidFreqMap_height, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hρ 2))]
    calc (ρ ^ 2)⁻¹ * |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2|
        ≤ (ρ ^ 2)⁻¹ * ρ ^ 2 := mul_le_mul_of_nonneg_left hξ_ht (inv_nonneg.2 (pow_pos hρ 2).le)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hρ.ne')
  have hsum_sq : ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2 ≤ (d : ℝ) := by
    calc ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (η (Fin.castSucc i))]) (hη_coord i)
      _ = (d : ℝ) := by simp
  have hη_last : |η (Fin.last d)| ≤ (d : ℝ) + 1 := by
    have hsum_nn : 0 ≤ ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_le] at hη_ht ⊢
    constructor <;> linarith
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by positivity)]
  rw [Fin.sum_univ_castSucc]
  have hlast_sq : ‖η (Fin.last d)‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
    rw [Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (η (Fin.last d))]) hη_last
  have hfirst_sq : ∑ i : Fin d, ‖η (Fin.castSucc i)‖ ^ 2 ≤ (d : ℝ) := by
    simpa [Real.norm_eq_abs, sq_abs] using hsum_sq
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- Locally constant (on dual tubes) cap majorant `F_τ(x)` at frequency center `c` and scale `ρ`. -/
noncomputable def capMajorant {d : ℕ} (E : ℝ) (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ ^ (d + 2)) *
    ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) *
      pbdWeight (2 * E) (parabolicRescaleCLE c hρ.ne' x) 1 (parabolicRescaleCLE c hρ.ne' z)

/-- `ρ⁻¹`-smoothed cap majorant `G_τ(x)` used in Bourgain–Demeter ball inflation. -/
noncomputable def smoothedCapMajorant {d : ℕ} (E : ℝ) (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ ^ (d + 1)) *
    ∫⁻ y, capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y

/-- The cap majorant of the zero function vanishes identically. -/
@[simp] lemma capMajorant_zero {d : ℕ} (E : ℝ) (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    capMajorant E c hρ (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x = 0 := by
  simp [capMajorant]

/-- The smoothed cap majorant of the zero function vanishes identically. -/
@[simp] lemma smoothedCapMajorant_zero {d : ℕ} (E : ℝ) (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    smoothedCapMajorant E c hρ (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x = 0 := by
  simp [smoothedCapMajorant]

/-- `capMajorant E c hρ f` is measurable whenever `f` is `AEStronglyMeasurable`. -/
lemma measurable_capMajorant {d : ℕ} (E : ℝ) (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : AEStronglyMeasurable f volume) :
    Measurable (capMajorant E c hρ f) := by
  set B := parabolicRescaleCLE c hρ.ne'
  have hmk : capMajorant E c hρ f = capMajorant E c hρ (hf.mk f) := by
    ext x
    simp only [capMajorant]
    congr 1
    refine lintegral_congr_ae (hf.ae_eq_mk.mono fun z hz ↦ ?_)
    dsimp only; rw [hz]
  rw [hmk]
  have hjoint : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
      EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖hf.mk f p.2‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B p.1) 1 (B p.2)) := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖hf.mk f p.2‖ₑ ^ (2 : ℝ)) :=
      ((hf.stronglyMeasurable_mk.eNorm.pow_const (2 : ℝ)).comp measurable_snd)
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ pbdWeight (2 * E) (B p.1) 1 (B p.2)) := by
      simp_rw [polyWeight_def]
      refine ENNReal.continuous_ofReal.comp (Continuous.rpow_const ?_ fun p ↦ Or.inl ?_)
      · have hc : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
            EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖B p.2 - B p.1‖ / 1) :=
          ((B.continuous.comp continuous_snd).sub
            (B.continuous.comp continuous_fst)).norm.div_const 1
        exact continuous_const.add hc
      · linarith [div_nonneg (norm_nonneg (B p.2 - B p.1)) zero_le_one]
    exact h1.mul h2.measurable
  exact (hjoint.lintegral_prod_right').const_mul _

/-- `smoothedCapMajorant E c hρ f` is measurable whenever `f` is `AEStronglyMeasurable`. -/
lemma measurable_smoothedCapMajorant {d : ℕ} (E : ℝ) (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : AEStronglyMeasurable f volume) :
    Measurable (smoothedCapMajorant E c hρ f) := by
  have hjoint : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
      EuclideanSpace ℝ (Fin (d + 1)) ↦
      capMajorant E c hρ f p.2 * pbdWeight E p.1 ρ⁻¹ p.2) := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ capMajorant E c hρ f p.2) :=
      (measurable_capMajorant E c hρ hf).comp measurable_snd
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ pbdWeight E p.1 ρ⁻¹ p.2) := by
      simp_rw [polyWeight_def]
      refine ENNReal.continuous_ofReal.comp (Continuous.rpow_const ?_ fun p ↦ Or.inl ?_)
      · exact continuous_const.add ((continuous_snd.sub continuous_fst).norm.div_const ρ⁻¹)
      · linarith [div_nonneg (norm_nonneg (p.2 - p.1)) (inv_nonneg.2 hρ.le)]
    exact h1.mul h2.measurable
  exact (hjoint.lintegral_prod_right').const_mul _

/-- Constant in `enorm_sq_le_capMajorant`. -/
noncomputable def capReproConst (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
    (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) * latticeSumConst (d + 1) (2 * E))

/-- `capReproConst d E` is finite whenever `d + 1 < 2 * E`. -/
lemma capReproConst_ne_top {d : ℕ} {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < 2 * E) :
    capReproConst d E ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top hE))

/-- **Reproducing pointwise bound**: if `f ∈ fourierSupportedIn S` for a `ρ`-cap `S` at `c`,
then `‖f x‖ₑ² ≤ capReproConst d E * capMajorant E c hρ f x` for a.e. `x`. -/
lemma enorm_sq_le_capMajorant {d : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : Fin d → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS_proj : ∀ ξ ∈ S, ∀ i : Fin d, |ξ (Fin.castSucc i) - c i| ≤ ρ)
    (hS_ht : ∀ ξ ∈ S, |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ ρ ^ 2)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : f ∈ fourierSupportedIn S) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖f x‖ₑ ^ (2 : ℝ) ≤ capReproConst d E * capMajorant E c hρ f x := by
  set B := parabolicRescaleCLE c hρ.ne'
  let g := parabolicPushforward c hρ.ne' f
  have hg_supp : g ∈ fourierSupportedIn
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((d : ℝ) + 2)) :=
    parabolicPushforward_mem_fourierSupportedIn c hρ.ne'
      (fun ξ hξ ↦ paraboloidFreqMap_mem_closedBall c hρ (hS_proj ξ hξ) (hS_ht ξ hξ)) hf
  have hg_ae : g =ᵐ[volume]
      g ⋆[ContinuousLinearMap.mul ℂ ℂ] (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :=
    ae_eq_convolution_of_fourier_eq_one Metric.isBounded_closedBall hg_supp (unitReproKernel d)
      (fun ξ hξ ↦ fourier_unitReproKernel_eq_one d hξ)
  have hconv_le : ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
      ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) y‖ₑ ^ (2 : ℝ) ≤
        capReproConst d E *
          ∫⁻ u, ‖g u‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) y 1 u := by
    intro y
    have hC0 : 0 ≤ reproDecayConst d E := zero_le_one.trans (one_le_reproDecayConst d E)
    have hpt1 : ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) y‖ₑ ≤
        ENNReal.ofReal (reproDecayConst d E) *
          ∫⁻ u, ‖g u‖ₑ * pbdWeight (2 * E) y 1 u := by
      rw [convolution_def]
      calc ‖∫ u, g u * unitReproKernel d (y - u)‖ₑ
          ≤ ∫⁻ u, ‖g u * unitReproKernel d (y - u)‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ u, ENNReal.ofReal (reproDecayConst d E) *
              (‖g u‖ₑ * pbdWeight (2 * E) y 1 u) := by
            refine lintegral_mono fun u ↦ ?_
            rw [eNorm_mul]
            have hψ : ‖unitReproKernel d (y - u)‖ₑ ≤
                ENNReal.ofReal (reproDecayConst d E) * pbdWeight (2 * E) y 1 u := by
              rw [← ofReal_norm, polyWeight_def, ← ENNReal.ofReal_mul hC0, div_one, norm_sub_rev]
              exact ENNReal.ofReal_le_ofReal (norm_unitReproKernel_le d E (y - u))
            calc ‖g u‖ₑ * ‖unitReproKernel d (y - u)‖ₑ
                ≤ ‖g u‖ₑ * (ENNReal.ofReal (reproDecayConst d E) * pbdWeight (2 * E) y 1 u) :=
                  mul_le_mul_right hψ _
              _ = ENNReal.ofReal (reproDecayConst d E) * (‖g u‖ₑ * pbdWeight (2 * E) y 1 u) := by
                  ring
        _ = ENNReal.ofReal (reproDecayConst d E) * ∫⁻ u, ‖g u‖ₑ * pbdWeight (2 * E) y 1 u :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hhold := lintegral_mul_rpow_le (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (r := 2) one_le_two hg_supp.1.aestronglyMeasurable.eNorm
      (measurable_polyWeight (2 * E) y zero_lt_one).aemeasurable
    have hw_int : ∫⁻ u, pbdWeight (2 * E) y 1 u ≤
        ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) * latticeSumConst (d + 1) (2 * E) := by
      simpa using lintegral_polyWeight_le (by linarith : 0 ≤ 2 * E) y zero_lt_one
    calc ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ]
            (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) y‖ₑ ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (reproDecayConst d E) *
            ∫⁻ u, ‖g u‖ₑ * pbdWeight (2 * E) y 1 u) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hpt1 (by norm_num)
      _ = ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
            (∫⁻ u, ‖g u‖ₑ * pbdWeight (2 * E) y 1 u) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ ≤ ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
            ((∫⁻ u, ‖g u‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) y 1 u) *
              (∫⁻ u, pbdWeight (2 * E) y 1 u) ^ ((2 : ℝ) - 1)) :=
          mul_le_mul_right hhold _
      _ ≤ ENNReal.ofReal (reproDecayConst d E) ^ (2 : ℝ) *
            ((∫⁻ u, ‖g u‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) y 1 u) *
              (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
                latticeSumConst (d + 1) (2 * E))) := by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
          exact mul_le_mul_right (mul_le_mul_right hw_int _) _
      _ = capReproConst d E * ∫⁻ u, ‖g u‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) y 1 u := by
          simp only [capReproConst]; ring
  -- Pull `hg_ae` back along `B` via `QuasiMeasurePreserving`
  have hmap := map_cle_volume B
  rw [parabolicRescaleCLE_det, abs_of_pos (pow_pos hρ (d + 2))] at hmap
  have hqmp : QuasiMeasurePreserving B volume volume := by
    refine ⟨B.continuous.measurable.aemeasurable,
      Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_⟩
    have hmap' : Measure.map B volume = ENNReal.ofReal ((ρ ^ (d + 2))⁻¹) • volume := hmap
    rw [hmap']
    simp [h0]
  have hq_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      g (B x) = (g ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) (B x) :=
    hqmp.ae hg_ae
  filter_upwards [hq_ae] with x hx
  have hfx : ‖f x‖ₑ = ‖g (B x)‖ₑ := by
    simp only [g, B, enorm_parabolicPushforward, ContinuousLinearEquiv.symm_apply_apply]
  have hcap : ∫⁻ u, ‖g u‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B x) 1 u =
      capMajorant E c hρ f x := by
    have hcv := lintegral_comp_parabolicRescaleCLE c hρ
      (fun u ↦ ‖g u‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B x) 1 u)
    have hmul := congrArg (ENNReal.ofReal (ρ ^ (d + 2)) * ·) hcv
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hρ (d + 2)).le,
      mul_inv_cancel₀ (pow_ne_zero (d + 2) hρ.ne'), ENNReal.ofReal_one, one_mul] at hmul
    rw [← hmul, capMajorant]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    simp only [g, B, enorm_parabolicPushforward, ContinuousLinearEquiv.symm_apply_apply]
  rw [hfx, hx, ← hcap]
  exact hconv_le (B x)

/-- Constant for Property 1 (`cap_l2_le_smoothedCapMajorant`). -/
noncomputable def capMajorantL2Const (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  capReproConst d E * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E)

/-- `capMajorantL2Const d E` is finite whenever `d + 1 < 2 * E`. -/
lemma capMajorantL2Const_ne_top {d : ℕ} {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < 2 * E) :
    capMajorantL2Const d E ≠ ∞ :=
  ENNReal.mul_ne_top (capReproConst_ne_top hE) ENNReal.ofReal_ne_top

/-- **Property 1 of `smoothedCapMajorant`**: for any `x ∈ euclidCube c_q ρ⁻¹`, the `ρ⁻¹`-local
weighted `L²` average of `f` on `c_q` is bounded by `capMajorantL2Const d E * G_τ(x)`. -/
theorem cap_l2_le_smoothedCapMajorant {d : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : Fin d → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS_proj : ∀ ξ ∈ S, ∀ i : Fin d, |ξ (Fin.castSucc i) - c i| ≤ ρ)
    (hS_ht : ∀ ξ ∈ S, |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ ρ ^ 2)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : f ∈ fourierSupportedIn S)
    {c_q x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ euclidCube c_q ρ⁻¹) :
    ENNReal.ofReal (ρ ^ (d + 1)) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_q ρ⁻¹ y ≤
      capMajorantL2Const d E * smoothedCapMajorant E c hρ f x := by
  have hdist : ‖c_q - x‖ ≤ ((d + 1 : ℕ) : ℝ) * ρ⁻¹ := by
    rw [norm_sub_rev]
    exact norm_sub_le_dim_mul_of_mem_euclidCube (inv_nonneg.2 hρ.le) hx
  have hae := enorm_sq_le_capMajorant hE c hρ hS_proj hS_ht hf
  have hint : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_q ρ⁻¹ y ≤
      capMajorantL2Const d E * ∫⁻ y, capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y := by
    calc ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_q ρ⁻¹ y
        ≤ ∫⁻ y, capMajorantL2Const d E * (capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y) := by
          refine lintegral_mono_ae (hae.mono fun y hy ↦ ?_)
          have hw := polyWeight_le_of_dist hE (inv_pos.2 hρ) hdist y
          calc ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_q ρ⁻¹ y
              ≤ (capReproConst d E * capMajorant E c hρ f y) *
                  (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * pbdWeight E x ρ⁻¹ y) :=
                mul_le_mul' hy hw
            _ = capMajorantL2Const d E * (capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y) := by
                simp only [capMajorantL2Const]; ring
      _ = capMajorantL2Const d E * ∫⁻ y, capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y :=
          lintegral_const_mul _ ((measurable_capMajorant E c hρ hf.1.aestronglyMeasurable).mul
            (measurable_polyWeight E x (inv_pos.2 hρ)))
  rw [smoothedCapMajorant]
  calc ENNReal.ofReal (ρ ^ (d + 1)) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) * pbdWeight E c_q ρ⁻¹ y
      ≤ ENNReal.ofReal (ρ ^ (d + 1)) *
          (capMajorantL2Const d E * ∫⁻ y, capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y) :=
        mul_le_mul_right hint _
    _ = capMajorantL2Const d E *
          (ENNReal.ofReal (ρ ^ (d + 1)) * ∫⁻ y, capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y) := by
        ring

/-- **Property 2 of `smoothedCapMajorant`** (tube constancy): if `‖B_τ(x - x')‖ ≤ A`, then
`G_τ(x) ≤ (1 + A)^{2E} * G_τ(x')`. -/
theorem smoothedCapMajorant_tube_const {d : ℕ} {E A : ℝ} (hE : 0 ≤ E) (c : Fin d → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    {x x' : EuclideanSpace ℝ (Fin (d + 1))}
    (hB : ‖parabolicRescaleCLE c hρ.ne' (x - x')‖ ≤ A) :
    smoothedCapMajorant E c hρ f x ≤
      ENNReal.ofReal ((1 + A) ^ (2 * E)) * smoothedCapMajorant E c hρ f x' := by
  set B := parabolicRescaleCLE c hρ.ne'
  have hF_shift : ∀ u : EuclideanSpace ℝ (Fin (d + 1)),
      capMajorant E c hρ f (u + (x - x')) ≤
        ENNReal.ofReal ((1 + A) ^ (2 * E)) * capMajorant E c hρ f u := fun u ↦ by
    simp only [capMajorant]
    have hdist : ‖B (u + (x - x')) - B u‖ ≤ A * 1 := by
      rw [map_add, add_sub_cancel_left, mul_one]; exact hB
    calc ENNReal.ofReal (ρ ^ (d + 2)) *
          ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B (u + (x - x'))) 1 (B z)
        ≤ ENNReal.ofReal (ρ ^ (d + 2)) *
            ∫⁻ z, ENNReal.ofReal ((1 + A) ^ (2 * E)) *
              (‖f z‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B u) 1 (B z)) := by
          refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
          have hw := polyWeight_le_of_dist (by linarith : 0 ≤ 2 * E) zero_lt_one hdist (B z)
          calc ‖f z‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B (u + (x - x'))) 1 (B z)
              ≤ ‖f z‖ₑ ^ (2 : ℝ) *
                  (ENNReal.ofReal ((1 + A) ^ (2 * E)) * pbdWeight (2 * E) (B u) 1 (B z)) :=
                mul_le_mul_right hw _
            _ = ENNReal.ofReal ((1 + A) ^ (2 * E)) *
                  (‖f z‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B u) 1 (B z)) := by ring
      _ = ENNReal.ofReal ((1 + A) ^ (2 * E)) *
            (ENNReal.ofReal (ρ ^ (d + 2)) *
              ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B u) 1 (B z)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
  simp only [smoothedCapMajorant]
  rw [← lintegral_add_right_eq_self
    (fun y ↦ capMajorant E c hρ f y * pbdWeight E x ρ⁻¹ y) (x - x')]
  calc ENNReal.ofReal (ρ ^ (d + 1)) *
        ∫⁻ u, capMajorant E c hρ f (u + (x - x')) * pbdWeight E x ρ⁻¹ (u + (x - x'))
      ≤ ENNReal.ofReal (ρ ^ (d + 1)) *
          ∫⁻ u, ENNReal.ofReal ((1 + A) ^ (2 * E)) *
            (capMajorant E c hρ f u * pbdWeight E x' ρ⁻¹ u) := by
        refine mul_le_mul_right (lintegral_mono fun u ↦ ?_) _
        have hsub : u + (x - x') - x = u - x' := by abel
        have hw_eq : pbdWeight E x ρ⁻¹ (u + (x - x')) = pbdWeight E x' ρ⁻¹ u := by
          simp only [polyWeight_def, hsub]
        rw [hw_eq, ← mul_assoc]
        exact mul_le_mul_left (hF_shift u) _
    _ = ENNReal.ofReal ((1 + A) ^ (2 * E)) *
          (ENNReal.ofReal (ρ ^ (d + 1)) *
            ∫⁻ u, capMajorant E c hρ f u * pbdWeight E x' ρ⁻¹ u) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring

/-- Constant for Property 3 (`setLIntegral_smoothedCapMajorant_rpow_le`). -/
noncomputable def smoothedCapMajorantRpowConst (d : ℕ) (E r t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E) ^ (r - 1) *
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
    tileWeightConst (d + 1) E *
    ENNReal.ofReal ((2 * t) ^ E) *
    (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
      latticeSumConst (d + 1) (2 * E)) ^ (r - 1) *
    ENNReal.ofReal ((3 * ((d + 1 : ℕ) : ℝ)) ^ E) *
    (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E)

/-- `smoothedCapMajorantRpowConst d E r t` is finite whenever `d + 1 < E` and `1 ≤ r`. -/
lemma smoothedCapMajorantRpowConst_ne_top {d : ℕ} {E r t : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) (hr : 1 ≤ r) :
    smoothedCapMajorantRpowConst d E r t ≠ ∞ := by
  have h2E : ((d + 1 : ℕ) : ℝ) < 2 * E := by
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
    linarith
  have hrm1 : 0 ≤ r - 1 := sub_nonneg.2 hr
  have hW1 : ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top hE)
  have hW2 : ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) *
      latticeSumConst (d + 1) (2 * E) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top h2E)
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hrm1 hW1) ENNReal.ofReal_ne_top)
            (tileWeightConst_ne_top hE))
          ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hrm1 hW2))
      ENNReal.ofReal_ne_top)
    hW1

/-- **Property 3 of `smoothedCapMajorant`**: for `1 ≤ r`, `1 ≤ t`, `0 < ρ ≤ 1`, `|c i| ≤ 1`, and
`E > d + 1`, the `L^r` integral of `G_τ` over a cube of side `t * ρ⁻²` is bounded by
`C(d, E, r, t) * ∫⁻ z, ‖f z‖ₑ^{2r} w_{c_Q, ρ⁻²}^{(E)}(z)`. -/
theorem setLIntegral_smoothedCapMajorant_rpow_le {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, |c i| ≤ 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {E r t : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E)
    (hr : 1 ≤ r) (ht : 1 ≤ t) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : AEStronglyMeasurable f volume) (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫⁻ x in euclidCube c_Q (t * (ρ ^ 2)⁻¹), smoothedCapMajorant E c hρ0 f x ^ r ≤
      smoothedCapMajorantRpowConst d E r t *
        ∫⁻ z, ‖f z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z := by
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  have hd_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hE0 : 0 ≤ E := hd_pos.le.trans hE.le
  have h2E : ((d + 1 : ℕ) : ℝ) < 2 * E := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrm1 : 0 ≤ r - 1 := sub_nonneg.2 hr
  have hρinv : 0 < ρ⁻¹ := inv_pos.2 hρ0
  set R : ℝ := (ρ ^ 2)⁻¹
  have hRpos : 0 < R := inv_pos.2 (pow_pos hρ0 2)
  set B := parabolicRescaleCLE c hρ0.ne'
  set W₁ : ℝ≥0∞ := ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E
  set W₂ : ℝ≥0∞ :=
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E)) * latticeSumConst (d + 1) (2 * E)
  have hW1_ne : W₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top hE)
  have hW2_ne : W₂ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top h2E)
  -- Step 1: Pointwise Hölder bound on `(smoothedCapMajorant E c hρ0 f x) ^ r`
  have hG_rpow : ∀ x, smoothedCapMajorant E c hρ0 f x ^ r ≤
      W₁ ^ (r - 1) * (ENNReal.ofReal (ρ ^ (d + 1)) *
        ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E x ρ⁻¹ y) := by
    intro x
    rw [smoothedCapMajorant, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    have hhold := lintegral_mul_rpow_le (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) hr
      (measurable_capMajorant E c hρ0 hf).aemeasurable
      (measurable_polyWeight E x hρinv).aemeasurable
    have hw_int : ENNReal.ofReal (ρ ^ (d + 1)) * ∫⁻ y, pbdWeight E x ρ⁻¹ y ≤ W₁ := by
      have hl := lintegral_polyWeight_le hE0 x hρinv
      calc ENNReal.ofReal (ρ ^ (d + 1)) * ∫⁻ y, pbdWeight E x ρ⁻¹ y
          ≤ ENNReal.ofReal (ρ ^ (d + 1)) *
              (ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) * W₁) := by
            simpa only [W₁, mul_assoc] using mul_le_mul_right hl _
        _ = (ENNReal.ofReal (ρ ^ (d + 1)) * ENNReal.ofReal ((ρ⁻¹) ^ (d + 1))) * W₁ := by ring
        _ = W₁ := by
            rw [← ENNReal.ofReal_mul (pow_pos hρ0 (d + 1)).le, ← mul_pow,
              mul_inv_cancel₀ hρ0.ne', one_pow, ENNReal.ofReal_one, one_mul]
    have hρsplit : ENNReal.ofReal (ρ ^ (d + 1)) ^ r =
        ENNReal.ofReal (ρ ^ (d + 1)) ^ (r - 1) * ENNReal.ofReal (ρ ^ (d + 1)) := by
      have hadd := ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (ρ ^ (d + 1))) (r - 1) 1 hrm1
        zero_le_one
      rwa [sub_add_cancel, ENNReal.rpow_one] at hadd
    calc ENNReal.ofReal (ρ ^ (d + 1)) ^ r *
          (∫⁻ y, capMajorant E c hρ0 f y * pbdWeight E x ρ⁻¹ y) ^ r
        ≤ ENNReal.ofReal (ρ ^ (d + 1)) ^ r *
            ((∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E x ρ⁻¹ y) *
              (∫⁻ y, pbdWeight E x ρ⁻¹ y) ^ (r - 1)) := mul_le_mul_right hhold _
      _ = (ENNReal.ofReal (ρ ^ (d + 1)) * ∫⁻ y, pbdWeight E x ρ⁻¹ y) ^ (r - 1) *
            (ENNReal.ofReal (ρ ^ (d + 1)) *
              ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E x ρ⁻¹ y) := by
          rw [hρsplit, ENNReal.mul_rpow_of_nonneg _ _ hrm1]; ring
      _ ≤ W₁ ^ (r - 1) * (ENNReal.ofReal (ρ ^ (d + 1)) *
            ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E x ρ⁻¹ y) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hw_int hrm1) _
  -- Step 2: Tile `euclidCube c_Q (t * R)` by `K^(d+1)` cubes of side `ρ⁻¹`
  set K : ℕ := Nat.ceil (t * ρ⁻¹)
  have htρ_ge1 : 1 ≤ t * ρ⁻¹ := by
    have h1 : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ0 |>.2 hρ1
    nlinarith
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by
    intro h0
    have := Nat.le_ceil (t * ρ⁻¹)
    simp only [K] at h0; rw [h0] at this; norm_num at this; linarith)
  have htR_le : t * R ≤ (K : ℝ) * ρ⁻¹ := by
    have h1 : t * ρ⁻¹ ≤ (K : ℝ) := Nat.le_ceil _
    calc t * R = (t * ρ⁻¹) * ρ⁻¹ := by simp only [R]; field_simp
      _ ≤ (K : ℝ) * ρ⁻¹ := mul_le_mul_of_nonneg_right h1 hρinv.le
  have hKρ_le : (K : ℝ) * ρ⁻¹ ≤ (2 * t) * R := by
    have h1 : (K : ℝ) < t * ρ⁻¹ + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (K : ℝ) ≤ 2 * (t * ρ⁻¹) := by linarith
    calc (K : ℝ) * ρ⁻¹ ≤ (2 * (t * ρ⁻¹)) * ρ⁻¹ := mul_le_mul_of_nonneg_right h2 hρinv.le
      _ = (2 * t) * R := by simp only [R]; field_simp
  have hcov : euclidCube c_Q (t * R) ⊆
      ⋃ m : Fin (d + 1) → Fin K, euclidCube (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ := by
    intro x hx
    rw [mem_iUnion]
    have hcoord : ∀ j : Fin (d + 1), ∃ k : Fin K,
        c_Q j + ρ⁻¹ * ((k : ℕ) : ℝ) ≤ x j ∧ x j < c_Q j + ρ⁻¹ * ((k : ℕ) : ℝ) + ρ⁻¹ := by
      intro j
      have hj := hx j
      set n : ℕ := ⌊(x j - c_Q j) / ρ⁻¹⌋.toNat
      have hdiv_nn : 0 ≤ (x j - c_Q j) / ρ⁻¹ := div_nonneg (by linarith [hj.1]) hρinv.le
      have hfl_nn : 0 ≤ ⌊(x j - c_Q j) / ρ⁻¹⌋ := Int.floor_nonneg.2 hdiv_nn
      have hn_cast : (n : ℝ) = (⌊(x j - c_Q j) / ρ⁻¹⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hlt_K : n < K := by
        have hlt_R : (n : ℝ) < (K : ℝ) := by
          rw [hn_cast]
          have h1 : (⌊(x j - c_Q j) / ρ⁻¹⌋ : ℝ) ≤ (x j - c_Q j) / ρ⁻¹ := Int.floor_le _
          have h2 : (x j - c_Q j) / ρ⁻¹ < (K : ℝ) := by
            rw [div_lt_iff₀ hρinv]; linarith [hj.2]
          linarith
        exact_mod_cast hlt_R
      refine ⟨⟨n, hlt_K⟩, ?_, ?_⟩
      · have h1 : (n : ℝ) ≤ (x j - c_Q j) / ρ⁻¹ := by rw [hn_cast]; exact Int.floor_le _
        have h2 : (n : ℝ) * ρ⁻¹ ≤ x j - c_Q j := (le_div_iff₀ hρinv).1 h1
        linarith
      · have h1 : (x j - c_Q j) / ρ⁻¹ < (n : ℝ) + 1 := by
          rw [hn_cast]; exact Int.lt_floor_add_one _
        have h2 : x j - c_Q j < ((n : ℝ) + 1) * ρ⁻¹ := (div_lt_iff₀ hρinv).1 h1
        linarith
    choose m hm using hcoord
    refine ⟨m, fun j ↦ ?_⟩
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidNat_apply] using hm j
  have hstep2 : ∫⁻ x in euclidCube c_Q (t * R), smoothedCapMajorant E c hρ0 f x ^ r ≤
      (W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
        tileWeightConst (d + 1) E * ENNReal.ofReal ((2 * t) ^ E)) *
        ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y := by
    have hcube_bound : ∀ m : Fin (d + 1) → Fin K,
        ∫⁻ x in euclidCube (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹,
            smoothedCapMajorant E c hρ0 f x ^ r ≤
          W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
            ∫⁻ y, capMajorant E c hρ0 f y ^ r *
              pbdWeight E (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ y := by
      intro m
      set c_m := c_Q + ρ⁻¹ • toEuclidNat m
      have hpt : ∀ x ∈ euclidCube c_m ρ⁻¹,
          smoothedCapMajorant E c hρ0 f x ^ r ≤
            W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              (ENNReal.ofReal (ρ ^ (d + 1)) *
                ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y) := by
        intro x hx
        have hdist : ‖x - c_m‖ ≤ ((d + 1 : ℕ) : ℝ) * ρ⁻¹ :=
          norm_sub_le_dim_mul_of_mem_euclidCube hρinv.le hx
        have hint : ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E x ρ⁻¹ y ≤
            ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun y ↦ ?_
          have hw := polyWeight_le_of_dist hE0 hρinv hdist y
          calc capMajorant E c hρ0 f y ^ r * pbdWeight E x ρ⁻¹ y
              ≤ capMajorant E c hρ0 f y ^ r *
                  (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * pbdWeight E c_m ρ⁻¹ y) :=
                mul_le_mul_right hw _
            _ = ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                  (capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y) := by ring
        calc smoothedCapMajorant E c hρ0 f x ^ r
            ≤ W₁ ^ (r - 1) * (ENNReal.ofReal (ρ ^ (d + 1)) *
                ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E x ρ⁻¹ y) := hG_rpow x
          _ ≤ W₁ ^ (r - 1) * (ENNReal.ofReal (ρ ^ (d + 1)) *
                (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                  ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y)) :=
              mul_le_mul_right (mul_le_mul_right hint _) _
          _ = W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                (ENNReal.ofReal (ρ ^ (d + 1)) *
                  ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y) := by ring
      calc ∫⁻ x in euclidCube c_m ρ⁻¹, smoothedCapMajorant E c hρ0 f x ^ r
          ≤ ∫⁻ _x in euclidCube c_m ρ⁻¹,
              W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                (ENNReal.ofReal (ρ ^ (d + 1)) *
                  ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y) :=
            setLIntegral_mono' (measurableSet_euclidCube _ _) hpt
        _ = W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              (ENNReal.ofReal (ρ ^ (d + 1)) *
                ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y) *
              ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) := by
            rw [setLIntegral_const, volume_euclidCube _ hρinv.le]
        _ = W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              ((ENNReal.ofReal (ρ ^ (d + 1)) * ENNReal.ofReal ((ρ⁻¹) ^ (d + 1))) *
                ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y) := by ring
        _ = W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_m ρ⁻¹ y := by
            rw [← ENNReal.ofReal_mul (pow_pos hρ0 (d + 1)).le, ← mul_pow,
              mul_inv_cancel₀ hρ0.ne', one_pow, ENNReal.ofReal_one, one_mul]
    have hcov_int : ∫⁻ x in euclidCube c_Q (t * R), smoothedCapMajorant E c hρ0 f x ^ r ≤
        ∑ m : Fin (d + 1) → Fin K,
          ∫⁻ x in euclidCube (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹,
            smoothedCapMajorant E c hρ0 f x ^ r := by
      calc ∫⁻ x in euclidCube c_Q (t * R), smoothedCapMajorant E c hρ0 f x ^ r
          ≤ ∫⁻ x in ⋃ m : Fin (d + 1) → Fin K,
              euclidCube (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹,
              smoothedCapMajorant E c hρ0 f x ^ r := lintegral_mono_set hcov
        _ ≤ ∑' m : Fin (d + 1) → Fin K,
              ∫⁻ x in euclidCube (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹,
                smoothedCapMajorant E c hρ0 f x ^ r := lintegral_iUnion_le _ _
        _ = ∑ m : Fin (d + 1) → Fin K,
              ∫⁻ x in euclidCube (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹,
                smoothedCapMajorant E c hρ0 f x ^ r := tsum_fintype _
    have hsum_int : ∑ m : Fin (d + 1) → Fin K,
          ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ y =
        ∫⁻ y, capMajorant E c hρ0 f y ^ r *
          ∑ m : Fin (d + 1) → Fin K, pbdWeight E (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ y := by
      rw [← lintegral_finsetSum (f := fun m y ↦
          capMajorant E c hρ0 f y ^ r * pbdWeight E (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ y)
        Finset.univ (fun m _ ↦ ((measurable_capMajorant E c hρ0 hf).pow_const r).mul
          (measurable_polyWeight E _ hρinv))]
      exact lintegral_congr fun y ↦ (Finset.mul_sum _ _ _).symm
    calc ∫⁻ x in euclidCube c_Q (t * R), smoothedCapMajorant E c hρ0 f x ^ r
        ≤ ∑ m : Fin (d + 1) → Fin K,
            W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              ∫⁻ y, capMajorant E c hρ0 f y ^ r *
                pbdWeight E (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ y :=
          hcov_int.trans (Finset.sum_le_sum fun m _ ↦ hcube_bound m)
      _ = W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
            ∫⁻ y, capMajorant E c hρ0 f y ^ r *
              ∑ m : Fin (d + 1) → Fin K, pbdWeight E (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ y := by
          rw [← Finset.mul_sum, hsum_int]
      _ ≤ W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
            ∫⁻ y, (tileWeightConst (d + 1) E * ENNReal.ofReal ((2 * t) ^ E)) *
              (capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y) := by
          refine mul_le_mul_right (lintegral_mono fun y ↦ ?_) _
          have htile := sum_polyWeight_tile_le (Nat.succ_pos d) hK_ge1 hE.le c_Q hρinv y
          have hrad : pbdWeight E c_Q ((K : ℝ) * ρ⁻¹) y ≤
              ENNReal.ofReal ((2 * t) ^ E) * pbdWeight E c_Q R y :=
            (polyWeight_mono_radius hE0 c_Q (mul_pos (Nat.cast_pos.2 hK_ge1) hρinv) hKρ_le y).trans
              (polyWeight_scale_radius hE0 c_Q hRpos (by linarith) y)
          calc capMajorant E c hρ0 f y ^ r *
                ∑ m : Fin (d + 1) → Fin K, pbdWeight E (c_Q + ρ⁻¹ • toEuclidNat m) ρ⁻¹ y
              ≤ capMajorant E c hρ0 f y ^ r *
                  (tileWeightConst (d + 1) E *
                    (ENNReal.ofReal ((2 * t) ^ E) * pbdWeight E c_Q R y)) :=
                mul_le_mul_right (htile.trans (mul_le_mul_right hrad _)) _
            _ = (tileWeightConst (d + 1) E * ENNReal.ofReal ((2 * t) ^ E)) *
                  (capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y) := by ring
      _ = (W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
            tileWeightConst (d + 1) E * ENNReal.ofReal ((2 * t) ^ E)) *
            ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (tileWeightConst_ne_top hE)
            ENNReal.ofReal_ne_top)]
          ring
  -- Step 3: Bound `∫⁻ y, F_τ(y)^r * pbdWeight E c_Q R y` via Hölder + Peetre + Tonelli
  have hF_rpow : ∀ y, capMajorant E c hρ0 f y ^ r ≤
      W₂ ^ (r - 1) * (ENNReal.ofReal (ρ ^ (d + 2)) *
        ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight (2 * E) (B y) 1 (B z)) := by
    intro y
    rw [capMajorant, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    have hmeas_wB : Measurable (fun z ↦ pbdWeight (2 * E) (B y) 1 (B z)) :=
      (measurable_polyWeight (2 * E) (B y) zero_lt_one).comp B.continuous.measurable
    have hhold := lintegral_mul_rpow_le (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) hr
      (hf.eNorm.pow_const (2 : ℝ)) hmeas_wB.aemeasurable
    have hw_int : ENNReal.ofReal (ρ ^ (d + 2)) *
        ∫⁻ z, pbdWeight (2 * E) (B y) 1 (B z) ≤ W₂ := by
      rw [lintegral_comp_parabolicRescaleCLE c hρ0 (fun u ↦ pbdWeight (2 * E) (B y) 1 u),
        ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hρ0 (d + 2)).le,
        mul_inv_cancel₀ (pow_ne_zero (d + 2) hρ0.ne'), ENNReal.ofReal_one, one_mul]
      simpa only [W₂, one_pow, ENNReal.ofReal_one, one_mul] using
        lintegral_polyWeight_le (by linarith : 0 ≤ 2 * E) (B y) zero_lt_one
    have hρsplit : ENNReal.ofReal (ρ ^ (d + 2)) ^ r =
        ENNReal.ofReal (ρ ^ (d + 2)) ^ (r - 1) * ENNReal.ofReal (ρ ^ (d + 2)) := by
      have hadd := ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (ρ ^ (d + 2))) (r - 1) 1 hrm1
        zero_le_one
      rwa [sub_add_cancel, ENNReal.rpow_one] at hadd
    have hmk_eq : ∫⁻ z, (‖f z‖ₑ ^ (2 : ℝ)) ^ r * pbdWeight (2 * E) (B y) 1 (B z) =
        ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight (2 * E) (B y) 1 (B z) :=
      lintegral_congr_ae (hf.ae_eq_mk.mono fun z hz ↦ by
        dsimp only; rw [hz, ← ENNReal.rpow_mul])
    calc ENNReal.ofReal (ρ ^ (d + 2)) ^ r *
          (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) * pbdWeight (2 * E) (B y) 1 (B z)) ^ r
        ≤ ENNReal.ofReal (ρ ^ (d + 2)) ^ r *
            ((∫⁻ z, (‖f z‖ₑ ^ (2 : ℝ)) ^ r * pbdWeight (2 * E) (B y) 1 (B z)) *
              (∫⁻ z, pbdWeight (2 * E) (B y) 1 (B z)) ^ (r - 1)) := mul_le_mul_right hhold _
      _ = (ENNReal.ofReal (ρ ^ (d + 2)) * ∫⁻ z, pbdWeight (2 * E) (B y) 1 (B z)) ^ (r - 1) *
            (ENNReal.ofReal (ρ ^ (d + 2)) *
              ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight (2 * E) (B y) 1 (B z)) := by
          rw [hmk_eq, hρsplit, ENNReal.mul_rpow_of_nonneg _ _ hrm1]; ring
      _ ≤ W₂ ^ (r - 1) * (ENNReal.ofReal (ρ ^ (d + 2)) *
            ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight (2 * E) (B y) 1 (B z)) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hw_int hrm1) _
  let A₀ : ℝ := 3 * ((d + 1 : ℕ) : ℝ)
  have hA₀_ge1 : 1 ≤ A₀ := by simp only [A₀]; linarith
  have hpeet : ∀ y z : EuclideanSpace ℝ (Fin (d + 1)),
      pbdWeight (2 * E) (B y) 1 (B z) * pbdWeight E c_Q R y ≤
        ENNReal.ofReal (A₀ ^ E) * pbdWeight E c_Q R z * pbdWeight E (B y) 1 (B z) := by
    intro y z
    have hdist : ‖y - z‖ / R ≤ A₀ * ‖B z - B y‖ := by
      have hsub : y - z = B.symm (B y - B z) := by rw [← map_sub]; simp
      rw [hsub]
      have hnb := norm_parabolicRescaleCLE_symm_le hc hρ0 hρ1 (B y - B z)
      rw [norm_sub_rev] at hnb
      calc ‖B.symm (B y - B z)‖ / R
          ≤ (A₀ * (ρ ^ 2)⁻¹ * ‖B z - B y‖) / R := div_le_div_of_nonneg_right hnb hRpos.le
        _ = A₀ * ‖B z - B y‖ := by
            simp only [R]; field_simp [pow_ne_zero 2 hρ0.ne']
    have hb : 0 < 1 + ‖B z - B y‖ := by linarith [norm_nonneg (B z - B y)]
    have h1 : 1 + ‖y - z‖ / R ≤ A₀ * (1 + ‖B z - B y‖) := by nlinarith
    have hp := pbdWeight_peetre hE0 c_Q hRpos y z
    have hp' : pbdWeight E c_Q R y ≤
        pbdWeight E c_Q R z * ENNReal.ofReal (A₀ ^ E) *
          ENNReal.ofReal ((1 + ‖B z - B y‖) ^ E) := by
      calc pbdWeight E c_Q R y
          ≤ pbdWeight E c_Q R z * ENNReal.ofReal ((1 + ‖y - z‖ / R) ^ E) := hp
        _ ≤ pbdWeight E c_Q R z * ENNReal.ofReal ((A₀ * (1 + ‖B z - B y‖)) ^ E) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
              (by linarith [div_nonneg (norm_nonneg (y - z)) hRpos.le]) h1 hE0)) _
        _ = pbdWeight E c_Q R z * ENNReal.ofReal (A₀ ^ E) *
              ENNReal.ofReal ((1 + ‖B z - B y‖) ^ E) := by
            rw [Real.mul_rpow (by linarith) hb.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) E), mul_assoc]
    have hcan : ENNReal.ofReal ((1 + ‖B z - B y‖) ^ E) * pbdWeight E (B y) 1 (B z) = 1 := by
      rw [polyWeight_def, div_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _),
        ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    have h2E_eq : pbdWeight (2 * E) (B y) 1 (B z) =
        pbdWeight E (B y) 1 (B z) * pbdWeight E (B y) 1 (B z) := by
      rw [two_mul, polyWeight_add_exp E E (B y) zero_lt_one (B z)]
    calc pbdWeight (2 * E) (B y) 1 (B z) * pbdWeight E c_Q R y
        ≤ (pbdWeight E (B y) 1 (B z) * pbdWeight E (B y) 1 (B z)) *
            (pbdWeight E c_Q R z * ENNReal.ofReal (A₀ ^ E) *
              ENNReal.ofReal ((1 + ‖B z - B y‖) ^ E)) := by
          rw [h2E_eq]; exact mul_le_mul_right hp' _
      _ = ENNReal.ofReal (A₀ ^ E) * pbdWeight E c_Q R z * pbdWeight E (B y) 1 (B z) *
            (ENNReal.ofReal ((1 + ‖B z - B y‖) ^ E) * pbdWeight E (B y) 1 (B z)) := by ring
      _ = ENNReal.ofReal (A₀ ^ E) * pbdWeight E c_Q R z * pbdWeight E (B y) 1 (B z) := by
          rw [hcan, mul_one]
  have hjoint : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
      EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖hf.mk f p.2‖ₑ ^ (2 * r) * pbdWeight E c_Q R p.2 *
        pbdWeight E (B p.1) 1 (B p.2)) := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦
        ‖hf.mk f p.2‖ₑ ^ (2 * r) * pbdWeight E c_Q R p.2) :=
      ((hf.stronglyMeasurable_mk.eNorm.pow_const (2 * r)).mul
        (measurable_polyWeight E c_Q hRpos)).comp measurable_snd
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ pbdWeight E (B p.1) 1 (B p.2)) := by
      simp_rw [polyWeight_def]
      refine ENNReal.continuous_ofReal.comp (Continuous.rpow_const ?_ fun p ↦ Or.inl ?_)
      · exact continuous_const.add (((B.continuous.comp continuous_snd).sub
          (B.continuous.comp continuous_fst)).norm.div_const 1)
      · linarith [div_nonneg (norm_nonneg (B p.2 - B p.1)) zero_le_one]
    exact h1.mul h2.measurable
  have hstep3 : ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y ≤
      W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * W₁ *
        ∫⁻ z, ‖f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z := by
    have hinner : ∀ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y ≤
        W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * ENNReal.ofReal (ρ ^ (d + 2)) *
          ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
            pbdWeight E (B y) 1 (B z) := fun y ↦ by
      calc capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y
          ≤ (W₂ ^ (r - 1) * (ENNReal.ofReal (ρ ^ (d + 2)) *
              ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight (2 * E) (B y) 1 (B z))) *
              pbdWeight E c_Q R y := mul_le_mul_left (hF_rpow y) _
        _ = W₂ ^ (r - 1) * ENNReal.ofReal (ρ ^ (d + 2)) *
              (pbdWeight E c_Q R y *
                ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight (2 * E) (B y) 1 (B z)) := by ring
        _ = W₂ ^ (r - 1) * ENNReal.ofReal (ρ ^ (d + 2)) *
              ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) *
                (pbdWeight (2 * E) (B y) 1 (B z) * pbdWeight E c_Q R y) := by
            rw [← lintegral_const_mul' _ _ (polyWeight_ne_top _ _ _ _)]
            congr 1; exact lintegral_congr fun z ↦ by ring
        _ ≤ W₂ ^ (r - 1) * ENNReal.ofReal (ρ ^ (d + 2)) *
              ∫⁻ z, ENNReal.ofReal (A₀ ^ E) *
                (‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
                  pbdWeight E (B y) 1 (B z)) := by
            refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
            calc ‖hf.mk f z‖ₑ ^ (2 * r) *
                  (pbdWeight (2 * E) (B y) 1 (B z) * pbdWeight E c_Q R y)
                ≤ ‖hf.mk f z‖ₑ ^ (2 * r) *
                    (ENNReal.ofReal (A₀ ^ E) * pbdWeight E c_Q R z *
                      pbdWeight E (B y) 1 (B z)) := mul_le_mul_right (hpeet y z) _
              _ = ENNReal.ofReal (A₀ ^ E) *
                    (‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
                      pbdWeight E (B y) 1 (B z)) := by ring
        _ = W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * ENNReal.ofReal (ρ ^ (d + 2)) *
              ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
                pbdWeight E (B y) 1 (B z) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
    have hswap := lintegral_lintegral_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
      (f := fun y z ↦ ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
        pbdWeight E (B y) 1 (B z)) hjoint.aemeasurable
    have hconst_ne : W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * ENNReal.ofReal (ρ ^ (d + 2)) ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hrm1 hW2_ne) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    calc ∫⁻ y, capMajorant E c hρ0 f y ^ r * pbdWeight E c_Q R y
        ≤ ∫⁻ y, W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * ENNReal.ofReal (ρ ^ (d + 2)) *
            ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
              pbdWeight E (B y) 1 (B z) := lintegral_mono hinner
      _ = W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * ENNReal.ofReal (ρ ^ (d + 2)) *
            ∫⁻ y, ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
              pbdWeight E (B y) 1 (B z) := lintegral_const_mul' _ _ hconst_ne
      _ = W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * ENNReal.ofReal (ρ ^ (d + 2)) *
            ∫⁻ z, ∫⁻ y, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
              pbdWeight E (B y) 1 (B z) := by rw [hswap]
      _ = W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) *
            ∫⁻ z, ‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z *
              (ENNReal.ofReal (ρ ^ (d + 2)) * ∫⁻ y, pbdWeight E (B y) 1 (B z)) := by
          rw [mul_assoc (W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E)),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun z ↦ ?_
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top)
            (polyWeight_ne_top _ _ _ _))]
          ring
      _ ≤ W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) *
            ∫⁻ z, W₁ * (‖hf.mk f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z) := by
          refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
          have hy_int : ENNReal.ofReal (ρ ^ (d + 2)) * ∫⁻ y, pbdWeight E (B y) 1 (B z) ≤ W₁ := by
            have hcomm : ∫⁻ y, pbdWeight E (B y) 1 (B z) =
                ∫⁻ y, pbdWeight E (B z) 1 (B y) :=
              lintegral_congr fun y ↦ polyWeight_comm E (B y) (B z) 1
            rw [hcomm, lintegral_comp_parabolicRescaleCLE c hρ0 (fun u ↦ pbdWeight E (B z) 1 u),
              ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hρ0 (d + 2)).le,
              mul_inv_cancel₀ (pow_ne_zero (d + 2) hρ0.ne'), ENNReal.ofReal_one, one_mul]
            simpa only [W₁, one_pow, ENNReal.ofReal_one, one_mul] using
              lintegral_polyWeight_le hE0 (B z) zero_lt_one
          rw [mul_comm W₁]
          exact mul_le_mul_right hy_int _
      _ = W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * W₁ *
            ∫⁻ z, ‖f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z := by
          rw [lintegral_const_mul' _ _ hW1_ne, ← mul_assoc]
          congr 1
          exact lintegral_congr_ae (hf.ae_eq_mk.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  -- Combine Step 2 and Step 3
  calc ∫⁻ x in euclidCube c_Q (t * R), smoothedCapMajorant E c hρ0 f x ^ r
      ≤ (W₁ ^ (r - 1) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
          tileWeightConst (d + 1) E * ENNReal.ofReal ((2 * t) ^ E)) *
          (W₂ ^ (r - 1) * ENNReal.ofReal (A₀ ^ E) * W₁ *
            ∫⁻ z, ‖f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z) :=
        hstep2.trans (mul_le_mul_right hstep3 _)
    _ = smoothedCapMajorantRpowConst d E r t *
          ∫⁻ z, ‖f z‖ₑ ^ (2 * r) * pbdWeight E c_Q R z := by
        simp only [smoothedCapMajorantRpowConst, W₁, W₂, A₀]; ring

end CapMajorant

end MeasureTheory
