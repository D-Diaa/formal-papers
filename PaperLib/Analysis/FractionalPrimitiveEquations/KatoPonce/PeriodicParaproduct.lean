module

public import PaperLib.Analysis.FractionalPrimitiveEquations.KatoPonce.PeriodicDyadic
public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier

import PaperLib.Analysis.FractionalPrimitiveEquations.KatoPonce.PeriodicSquareFunction
import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Periodic Bony Paraproduct Estimates on $\mathbb{T}$

Littlewood–Paley paraproduct pairing estimates on the one-dimensional unit torus
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) against finite trigonometric polynomials:
three-factor Hölder bounds, a discrete geometric Schur test, spectral-support projections for
products of periodic Schwartz multipliers, and uniform $N$-independent bounds for the low-high,
low-diagonal, and high-high Bony paraproduct blocks.

## Main declarations

- `trigPoly`, `trigPolyFracLaplacian`: finite trigonometric polynomials on `UnitAddCircle` and
  their spectral fractional Laplacians.
- `exists_lowHigh_pairing_le`: uniform low-high paraproduct pairing bound via the dyadic low-pass
  maximal function and weighted Littlewood–Paley square functions.
- `integral_zero_zero_pairing_eq_zero`, `exists_zero_low_pairing_le`: vanishing of the $(0, 0)$
  mode pairing and uniform Young–Hölder bound for the $(0, 1)$ and $(0, 2)$ diagonal blocks.
- `exists_highHigh_pairing_le`: uniform high-high diagonal paraproduct pairing bound via the
  discrete geometric Schur test, the dyadic block maximal function, and weighted square functions.
-/

@[expose] public section

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal NNReal ComplexConjugate FourierTransform SchwartzMap

private lemma volume_eq_haar_para :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma eLpNorm_ofReal_eq_para (f : UnitAddCircle → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x : UnitAddCircle ↦ (f x : ℂ)) p volume = eLpNorm f p volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_congr_eNorm_ae (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf) hf
      (Eventually.of_forall fun x ↦ by simp [eNorm_eq_nnNorm])
  · have hfC : ¬ AEStronglyMeasurable (fun x : UnitAddCircle ↦ (f x : ℂ)) volume := fun h ↦
      hf (Complex.reCLM.continuous.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hfC]

private lemma memLp_ofReal_iff_para (f : UnitAddCircle → ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) p volume ↔ MemLp f p volume := by
  simp only [memLp_iff, eLpNorm_ofReal_eq_para]

private lemma lintegral_mul_mul_le_eLpNorm {p q r r' : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] [ENNReal.HolderConjugate r r'] (hr0 : 0 < r)
    {A B C : UnitAddCircle → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    ∫⁻ x : UnitAddCircle, A x * B x * C x ≤
      eLpNorm A p volume * eLpNorm B q volume * eLpNorm C r' volume := by
  have hABC : Measurable (A * B * C) := (hA.mul hB).mul hC
  calc ∫⁻ x : UnitAddCircle, A x * B x * C x
      = eLpNorm (A * B * C) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hABC.aestronglyMeasurable]
        simp only [Pi.mul_apply, eNorm_eq_self]
    _ ≤ eLpNorm (A * B) r volume * eLpNorm C r' volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos zero_lt_one
    _ ≤ (eLpNorm A p volume * eLpNorm B q volume) * eLpNorm C r' volume :=
        mul_le_mul' (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos hr0) le_rfl

private lemma lintegral_enorm_fourierInv_lt_top (σ : 𝓢(ℝ, ℂ)) :
    ∫⁻ t : ℝ, ‖(𝓕⁻ σ) t‖ₑ < ∞ := by
  have hint : Integrable (fun t : ℝ ↦ (𝓕⁻ σ) t) volume := (𝓕⁻ σ).integrable
  simpa [HasFiniteIntegral] using hint.2

/-! ### Finite Trigonometric Polynomials -/

/-- Finite complex trigonometric polynomial $\sum_{n \in F} c_n e^{2\pi i n x}$ on
`UnitAddCircle`. -/
noncomputable def trigPoly (F : Finset ℤ) (c : ℤ → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ n ∈ F, c n * fourier (T := 1) n x

/-- Pointwise evaluation formula for `trigPoly`. -/
@[simp] lemma trigPoly_apply (F : Finset ℤ) (c : ℤ → ℂ) (x : UnitAddCircle) :
    trigPoly F c x = ∑ n ∈ F, c n * fourier (T := 1) n x := rfl

/-- Spectral fractional Laplacian $\sum_{n \in F} (2\pi|n|)^s c_n e^{2\pi i n x}$ of a finite
trigonometric polynomial on `UnitAddCircle`. -/
noncomputable def trigPolyFracLaplacian (s : ℝ) (F : Finset ℤ) (c : ℤ → ℂ)
    (x : UnitAddCircle) : ℂ :=
  ∑ n ∈ F, (fracLaplacianSymbol s n : ℂ) * c n * fourier (T := 1) n x

/-- Pointwise evaluation formula for `trigPolyFracLaplacian`. -/
@[simp] lemma trigPolyFracLaplacian_apply (s : ℝ) (F : Finset ℤ) (c : ℤ → ℂ)
    (x : UnitAddCircle) :
    trigPolyFracLaplacian s F c x =
      ∑ n ∈ F, (fracLaplacianSymbol s n : ℂ) * c n * fourier (T := 1) n x := rfl

/-- Continuity of `trigPoly F c` on `UnitAddCircle`. -/
lemma continuous_trigPoly (F : Finset ℤ) (c : ℤ → ℂ) : Continuous (trigPoly F c) :=
  continuous_finsetSum F fun n _ ↦ continuous_const.mul (fourier (T := 1) n).continuous

/-- Continuity of `trigPolyFracLaplacian s F c` on `UnitAddCircle`. -/
lemma continuous_trigPolyFracLaplacian (s : ℝ) (F : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (trigPolyFracLaplacian s F c) :=
  continuous_finsetSum F fun n _ ↦ continuous_const.mul (fourier (T := 1) n).continuous

/-- Every finite trigonometric polynomial belongs to $L^p(\mathbb{T})$ for all
$p \in [0, \infty]$. -/
lemma memLp_trigPoly (F : Finset ℤ) (c : ℤ → ℂ) (p : ℝ≥0∞) :
    MemLp (trigPoly F c) p volume := by
  have hcont := continuous_trigPoly F c
  rcases isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable M (Eventually.of_forall fun x ↦ hM x (mem_univ x))

/-- Exact Fourier coefficients of `trigPoly F c`. -/
lemma fourierCoeff_trigPoly (F : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (T := 1) (trigPoly F c) k = if k ∈ F then c k else 0 := by
  have hfun : trigPoly F c = ∑ n ∈ F, fun x : UnitAddCircle ↦ c n * fourier (T := 1) n x := by
    ext x
    simp [trigPoly]
  have hint : ∀ n ∈ F, Integrable (fun x : UnitAddCircle ↦ c n * fourier (T := 1) n x)
      haarAddCircle := fun n _ ↦
    (continuous_const.mul (fourier (T := 1) n).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hfun, congr_fun (fourierCoeff.sum F _ hint) k, Finset.sum_apply]
  have hterm : ∀ n ∈ F,
      fourierCoeff (T := 1) (fun x : UnitAddCircle ↦ c n * fourier (T := 1) n x) k =
        if n = k then c k else 0 := fun n _ ↦ by
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    split_ifs with hnk
    · subst hnk; simp
    · simp [Pi.single_eq_of_ne (Ne.symm hnk)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Exact Fourier coefficients of `trigPolyFracLaplacian s F c`. -/
lemma fourierCoeff_trigPolyFracLaplacian (s : ℝ) (F : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (T := 1) (trigPolyFracLaplacian s F c) k =
      (fracLaplacianSymbol s k : ℂ) * fourierCoeff (T := 1) (trigPoly F c) k := by
  have hdef : trigPolyFracLaplacian s F c =
      trigPoly F (fun n ↦ (fracLaplacianSymbol s n : ℂ) * c n) := rfl
  rw [hdef, fourierCoeff_trigPoly, fourierCoeff_trigPoly]
  split_ifs <;> simp

/-! ### Discrete Cauchy–Schwarz and Geometric Schur Test -/

private lemma ennreal_sum_mul_le_sq_rpow {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞)
    (ha : ∀ i ∈ s, a i ≠ ∞) (hb : ∀ i ∈ s, b i ≠ ∞) :
    ∑ i ∈ s, a i * b i ≤
      (∑ i ∈ s, a i ^ 2) ^ (2⁻¹ : ℝ) * (∑ i ∈ s, b i ^ 2) ^ (2⁻¹ : ℝ) := by
  have hcs : (∑ i ∈ s, (a i).toReal * (b i).toReal) ^ 2 ≤
      (∑ i ∈ s, (a i).toReal ^ 2) * (∑ i ∈ s, (b i).toReal ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ (a i).toReal) (fun i ↦ (b i).toReal)
  have hreal : ∑ i ∈ s, (a i).toReal * (b i).toReal ≤
      (∑ i ∈ s, (a i).toReal ^ 2) ^ (2⁻¹ : ℝ) * (∑ i ∈ s, (b i).toReal ^ 2) ^ (2⁻¹ : ℝ) := by
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, one_div] at hsqrt
    exact hsqrt
  have hL : ∑ i ∈ s, a i * b i = ENNReal.ofReal (∑ i ∈ s, (a i).toReal * (b i).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha i hi),
      ENNReal.ofReal_toReal (hb i hi)]
  have hA : ∑ i ∈ s, a i ^ 2 = ENNReal.ofReal (∑ i ∈ s, (a i).toReal ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sq, sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha i hi)]
  have hB : ∑ i ∈ s, b i ^ 2 = ENNReal.ofReal (∑ i ∈ s, (b i).toReal ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sq, sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb i hi)]
  have hA_rpow : ENNReal.ofReal (∑ i ∈ s, (a i).toReal ^ 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal ((∑ i ∈ s, (a i).toReal ^ 2) ^ (2⁻¹ : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  have hB_rpow : ENNReal.ofReal (∑ i ∈ s, (b i).toReal ^ 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal ((∑ i ∈ s, (b i).toReal ^ 2) ^ (2⁻¹ : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  rw [hL, hA, hB, hA_rpow, hB_rpow,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma sum_schur_rpow_real {s : ℝ} (hs : 0 < s) (N : ℕ) (v w : ℕ → ℝ)
    (hv : ∀ m, 0 ≤ v m) (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ Finset.range N,
        (∑ m ∈ Finset.range (a + 4),
          (2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)) * v m) * w a ≤
      (1 - (2 : ℝ) ^ (-s))⁻¹ *
        (∑ m ∈ Finset.range (N + 3), v m ^ 2) ^ (2⁻¹ : ℝ) *
        (∑ a ∈ Finset.range N, w a ^ 2) ^ (2⁻¹ : ℝ) := by
  set ρ : ℝ := (2 : ℝ) ^ (-s)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hinner : ∀ a ∈ Finset.range N,
      ∑ m ∈ Finset.range (a + 4),
        (2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)) * v m =
      ∑ d ∈ Finset.range (N + 3),
        ρ ^ d * (if d ≤ a + 3 then v (a + 3 - d) else 0) := by
    intro a ha
    rw [Finset.mem_range] at ha
    have href : ∑ m ∈ Finset.range (a + 4),
        (2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)) * v m =
        ∑ d ∈ Finset.range (a + 4), ρ ^ d * v (a + 3 - d) := by
      rw [← Finset.sum_range_reflect (fun m ↦ (2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)) * v m)
        (a + 4)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      have hsub1 : a + 4 - 1 - d = a + 3 - d := by omega
      have hsub2 : a + 3 - (a + 3 - d) = d := by omega
      rw [hsub1, hsub2]
      congr 1
      rw [← Real.rpow_natCast ρ d, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [href]
    have hsub_range : Finset.range (a + 4) ⊆ Finset.range (N + 3) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub_range]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      have hle : d ≤ a + 3 := by omega
      simp [hle]
    · intro d _ hd_not
      rw [Finset.mem_range] at hd_not
      have hnot : ¬ d ≤ a + 3 := by omega
      simp [hnot]
  have hswap : ∑ a ∈ Finset.range N,
      (∑ m ∈ Finset.range (a + 4),
        (2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)) * v m) * w a =
      ∑ d ∈ Finset.range (N + 3),
        ρ ^ d * ∑ a ∈ Finset.range N, (if d ≤ a + 3 then v (a + 3 - d) else 0) * w a := by
    calc ∑ a ∈ Finset.range N,
          (∑ m ∈ Finset.range (a + 4),
            (2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)) * v m) * w a
        = ∑ a ∈ Finset.range N,
            (∑ d ∈ Finset.range (N + 3),
              ρ ^ d * (if d ≤ a + 3 then v (a + 3 - d) else 0)) * w a :=
          Finset.sum_congr rfl fun a ha ↦ by rw [hinner a ha]
      _ = ∑ a ∈ Finset.range N, ∑ d ∈ Finset.range (N + 3),
            ρ ^ d * ((if d ≤ a + 3 then v (a + 3 - d) else 0) * w a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ = ∑ d ∈ Finset.range (N + 3), ∑ a ∈ Finset.range N,
            ρ ^ d * ((if d ≤ a + 3 then v (a + 3 - d) else 0) * w a) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hshift_sq : ∀ d : ℕ,
      ∑ a ∈ Finset.range N, (if d ≤ a + 3 then v (a + 3 - d) else 0) ^ 2 ≤
        ∑ m ∈ Finset.range (N + 3), v m ^ 2 := fun d ↦ by
    have hfilt : ∑ a ∈ Finset.range N, (if d ≤ a + 3 then v (a + 3 - d) else 0) ^ 2 =
        ∑ a ∈ (Finset.range N).filter (fun a ↦ d ≤ a + 3), v (a + 3 - d) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    rw [hfilt]
    have hinj : Set.InjOn (fun a : ℕ ↦ a + 3 - d)
        (((Finset.range N).filter (fun a ↦ d ≤ a + 3) : Finset ℕ) : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      omega
    have himg : ((Finset.range N).filter (fun a ↦ d ≤ a + 3)).image (fun a ↦ a + 3 - d) ⊆
        Finset.range (N + 3) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_image (f := fun m ↦ v m ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ sq_nonneg _
  have hcs_d : ∀ d : ℕ,
      ∑ a ∈ Finset.range N, (if d ≤ a + 3 then v (a + 3 - d) else 0) * w a ≤
        (∑ m ∈ Finset.range (N + 3), v m ^ 2) ^ (2⁻¹ : ℝ) *
          (∑ a ∈ Finset.range N, w a ^ 2) ^ (2⁻¹ : ℝ) := fun d ↦ by
    have hnn : 0 ≤ ∑ a ∈ Finset.range N, (if d ≤ a + 3 then v (a + 3 - d) else 0) * w a :=
      Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity [hv (a + 3 - d), hw a]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun a ↦ if d ≤ a + 3 then v (a + 3 - d) else 0) w
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, one_div] at hsqrt
    exact hsqrt.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hshift_sq d) (by positivity))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
  have hgeom : ∑ d ∈ Finset.range (N + 3), ρ ^ d ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ_lt.ne]
    have hnum : ρ ^ (N + 3) - 1 = -(1 - ρ ^ (N + 3)) := by ring
    have hden : ρ - 1 = -(1 - ρ) := by ring
    rw [hnum, hden, neg_div_neg_eq, div_le_iff₀ h1mρ, inv_mul_cancel₀ h1mρ.ne']
    linarith [pow_nonneg hρ_pos.le (N + 3)]
  calc ∑ d ∈ Finset.range (N + 3),
        ρ ^ d * ∑ a ∈ Finset.range N, (if d ≤ a + 3 then v (a + 3 - d) else 0) * w a
      ≤ ∑ d ∈ Finset.range (N + 3),
          ρ ^ d * ((∑ m ∈ Finset.range (N + 3), v m ^ 2) ^ (2⁻¹ : ℝ) *
            (∑ a ∈ Finset.range N, w a ^ 2) ^ (2⁻¹ : ℝ)) :=
        Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hcs_d d) (pow_nonneg hρ_pos.le d)
    _ = (∑ d ∈ Finset.range (N + 3), ρ ^ d) *
          ((∑ m ∈ Finset.range (N + 3), v m ^ 2) ^ (2⁻¹ : ℝ) *
            (∑ a ∈ Finset.range N, w a ^ 2) ^ (2⁻¹ : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - ρ)⁻¹ * ((∑ m ∈ Finset.range (N + 3), v m ^ 2) ^ (2⁻¹ : ℝ) *
          (∑ a ∈ Finset.range N, w a ^ 2) ^ (2⁻¹ : ℝ)) :=
        mul_le_mul_of_nonneg_right hgeom (mul_nonneg
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
    _ = _ := by ring

private lemma sum_schur_rpow_ennreal {s : ℝ} (hs : 0 < s) (N : ℕ) (v w : ℕ → ℝ≥0∞)
    (hv : ∀ m ∈ Finset.range (N + 3), v m ≠ ∞) (hw : ∀ a ∈ Finset.range N, w a ≠ ∞) :
    ∑ a ∈ Finset.range N,
        (∑ m ∈ Finset.range (a + 4),
          ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s))) * v m) * w a ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-s))⁻¹) *
        (∑ m ∈ Finset.range (N + 3), v m ^ 2) ^ (2⁻¹ : ℝ) *
        (∑ a ∈ Finset.range N, w a ^ 2) ^ (2⁻¹ : ℝ) := by
  have hreal := sum_schur_rpow_real hs N (fun m ↦ (v m).toReal) (fun a ↦ (w a).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
  have h1mρ : 0 ≤ (1 - (2 : ℝ) ^ (-s))⁻¹ := by
    have hlt : (2 : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
    exact inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  have hL : ∑ a ∈ Finset.range N,
        (∑ m ∈ Finset.range (a + 4),
          ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s))) * v m) * w a =
      ENNReal.ofReal (∑ a ∈ Finset.range N,
        (∑ m ∈ Finset.range (a + 4),
          (2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)) * (v m).toReal) * (w a).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ENNReal.ofReal_toReal (hw a ha),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at ha hm
    have hm' : m ∈ Finset.range (N + 3) := Finset.mem_range.mpr (by omega)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hv m hm')]
  have hV : ∑ m ∈ Finset.range (N + 3), v m ^ 2 =
      ENNReal.ofReal (∑ m ∈ Finset.range (N + 3), (v m).toReal ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [sq, sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hv m hm)]
  have hW : ∑ a ∈ Finset.range N, w a ^ 2 =
      ENNReal.ofReal (∑ a ∈ Finset.range N, (w a).toReal ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [sq, sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw a ha)]
  have hV_rpow : ENNReal.ofReal (∑ m ∈ Finset.range (N + 3), (v m).toReal ^ 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal ((∑ m ∈ Finset.range (N + 3), (v m).toReal ^ 2) ^ (2⁻¹ : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  have hW_rpow : ENNReal.ofReal (∑ a ∈ Finset.range N, (w a).toReal ^ 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal ((∑ a ∈ Finset.range N, (w a).toReal ^ 2) ^ (2⁻¹ : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  rw [hL, hV, hW, hV_rpow, hW_rpow,
    ← ENNReal.ofReal_mul h1mρ,
    ← ENNReal.ofReal_mul (mul_nonneg h1mρ (Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### Spectral Support Projections and Weighted Block Identities -/

private lemma fourierCoeff_mul_periodicSchwartzOp_eq_zero {σ₁ σ₂ : 𝓢(ℝ, ℂ)}
    {R₁ R₂ : ℝ} (hR₁ : ∀ k : ℤ, R₁ ≤ |(k : ℝ)| → σ₁ (k : ℝ) = 0)
    (hR₂ : ∀ k : ℤ, R₂ ≤ |(k : ℝ)| → σ₂ (k : ℝ) = 0)
    (u v : UnitAddCircle → ℂ) {m : ℤ}
    (hm : ∀ k₁ k₂ : ℤ, σ₁ (k₁ : ℝ) ≠ 0 → σ₂ (k₂ : ℝ) ≠ 0 → k₁ + k₂ ≠ m) :
    fourierCoeff (T := 1)
      (fun x : UnitAddCircle ↦ periodicSchwartzOp σ₁ u x * periodicSchwartzOp σ₂ v x) m = 0 := by
  set M₁ : ℕ := Nat.ceil (max R₁ 0)
  set M₂ : ℕ := Nat.ceil (max R₂ 0)
  set s₁ : Finset ℤ := Finset.Icc (-(M₁ : ℤ)) M₁
  set s₂ : Finset ℤ := Finset.Icc (-(M₂ : ℤ)) M₂
  have hs₁ : ∀ k ∉ s₁, σ₁ (k : ℝ) = 0 := fun k hk ↦ by
    apply hR₁ k
    simp only [s₁, Finset.mem_Icc, not_and_or, not_le] at hk
    have hceil : R₁ ≤ (M₁ : ℝ) := (le_max_left R₁ 0).trans (Nat.le_ceil _)
    rcases hk with hlt | hgt
    · have : (M₁ : ℝ) < -(k : ℝ) := by exact_mod_cast (by omega : (M₁ : ℤ) < -k)
      linarith [neg_le_abs (k : ℝ)]
    · have : (M₁ : ℝ) < (k : ℝ) := by exact_mod_cast hgt
      linarith [le_abs_self (k : ℝ)]
  have hs₂ : ∀ k ∉ s₂, σ₂ (k : ℝ) = 0 := fun k hk ↦ by
    apply hR₂ k
    simp only [s₂, Finset.mem_Icc, not_and_or, not_le] at hk
    have hceil : R₂ ≤ (M₂ : ℝ) := (le_max_left R₂ 0).trans (Nat.le_ceil _)
    rcases hk with hlt | hgt
    · have : (M₂ : ℝ) < -(k : ℝ) := by exact_mod_cast (by omega : (M₂ : ℤ) < -k)
      linarith [neg_le_abs (k : ℝ)]
    · have : (M₂ : ℝ) < (k : ℝ) := by exact_mod_cast hgt
      linarith [le_abs_self (k : ℝ)]
  set term : ℤ × ℤ → UnitAddCircle → ℂ := fun p x ↦
    (σ₁ (p.1 : ℝ) * fourierCoeff (T := 1) u p.1 *
      (σ₂ (p.2 : ℝ) * fourierCoeff (T := 1) v p.2)) * fourier (T := 1) (p.1 + p.2) x
  have hprod : (fun x : UnitAddCircle ↦ periodicSchwartzOp σ₁ u x * periodicSchwartzOp σ₂ v x) =
      ∑ p ∈ s₁ ×ˢ s₂, term p := by
    ext x
    rw [periodicSchwartzOp_eq_finset_sum σ₁ u hs₁ x, periodicSchwartzOp_eq_finset_sum σ₂ v hs₂ x,
      Finset.sum_mul, Finset.sum_apply, Finset.sum_product]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [term, fourier_add]; ring
  have hint_term : ∀ p ∈ s₁ ×ˢ s₂, Integrable (term p) haarAddCircle := fun p _ ↦
    (continuous_const.mul (fourier (T := 1) (p.1 + p.2)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hprod, congr_fun (fourierCoeff.sum (s₁ ×ˢ s₂) term hint_term) m, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  simp only [term]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases h1 : σ₁ (p.1 : ℝ) = 0
  · simp [h1]
  · by_cases h2 : σ₂ (p.2 : ℝ) = 0
    · simp [h2]
    · have hne := hm p.1 p.2 h1 h2
      simp [Pi.single_eq_of_ne (Ne.symm hne)]

private lemma integral_mul_trigPolyFracLaplacian_eq_sum {s : ℝ} (hs : 0 < s)
    {A : UnitAddCircle → ℂ} (hA : Continuous A)
    (F : Finset ℤ) (c : ℤ → ℂ) (M : Finset ℕ)
    (hM : ∀ n ∈ F, n ≠ 0 → fourierCoeff (T := 1) A (-n) ≠ 0 →
      ∑ i ∈ M, dyadicBlockSymbol i (n : ℝ) = 1) :
    ∫ x : UnitAddCircle, A x * trigPolyFracLaplacian s F c x =
      ∑ i ∈ M, ∫ x : UnitAddCircle,
        A x * periodicSchwartzOp (dyadicBlockSymbol i) (trigPolyFracLaplacian s F c) x := by
  have hLHS : ∫ x : UnitAddCircle, A x * trigPolyFracLaplacian s F c x =
      ∑ n ∈ F, ((fracLaplacianSymbol s n : ℂ) * c n) * fourierCoeff (T := 1) A (-n) := by
    have hre : (fun x : UnitAddCircle ↦ A x * trigPolyFracLaplacian s F c x) =
        fun x ↦ ∑ n ∈ F, ((fracLaplacianSymbol s n : ℂ) * c n) *
          (fourier (T := 1) (-(-n)) x * A x) := by
      ext x
      simp only [trigPolyFracLaplacian, Finset.mul_sum, neg_neg]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hre, integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, volume_eq_haar_para]
      rfl
    · intro n _
      exact (continuous_const.mul ((fourier (-(-n))).continuous.mul hA)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hRHS_i : ∀ i : ℕ,
      ∫ x : UnitAddCircle,
          A x * periodicSchwartzOp (dyadicBlockSymbol i) (trigPolyFracLaplacian s F c) x =
        ∑ n ∈ F, dyadicBlockSymbol i (n : ℝ) *
          ((fracLaplacianSymbol s n : ℂ) * c n) * fourierCoeff (T := 1) A (-n) := fun i ↦ by
    have hblock : ∀ x : UnitAddCircle,
        periodicSchwartzOp (dyadicBlockSymbol i) (trigPolyFracLaplacian s F c) x =
          ∑ n ∈ F, (dyadicBlockSymbol i (n : ℝ) * ((fracLaplacianSymbol s n : ℂ) * c n)) *
            fourier (T := 1) n x := fun x ↦ by
      rw [periodicSchwartzOp_apply, tsum_eq_sum (s := F)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [fourierCoeff_trigPolyFracLaplacian, fourierCoeff_trigPoly]
        simp only [hn, ↓reduceIte]
      · intro n hn
        rw [fourierCoeff_trigPolyFracLaplacian, fourierCoeff_trigPoly]
        simp [hn]
    have hre : (fun x : UnitAddCircle ↦
        A x * periodicSchwartzOp (dyadicBlockSymbol i) (trigPolyFracLaplacian s F c) x) =
        fun x ↦ ∑ n ∈ F, (dyadicBlockSymbol i (n : ℝ) * ((fracLaplacianSymbol s n : ℂ) * c n)) *
          (fourier (T := 1) (-(-n)) x * A x) := by
      ext x
      rw [hblock x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by simp only [neg_neg]; ring
    rw [hre, integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, volume_eq_haar_para]
      rfl
    · intro n _
      exact (continuous_const.mul ((fourier (-(-n))).continuous.mul hA)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hLHS]
  calc ∑ n ∈ F, ((fracLaplacianSymbol s n : ℂ) * c n) * fourierCoeff (T := 1) A (-n)
      = ∑ n ∈ F, (∑ i ∈ M, dyadicBlockSymbol i (n : ℝ)) *
          ((fracLaplacianSymbol s n : ℂ) * c n) * fourierCoeff (T := 1) A (-n) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        by_cases hn0 : n = 0
        · subst hn0
          rw [fracLaplacianSymbol_zero_freq_of_ne hs.ne']; simp
        · by_cases hfc : fourierCoeff (T := 1) A (-n) = 0
          · simp [hfc]
          · rw [hM n hn hn0 hfc, one_mul]
    _ = ∑ n ∈ F, ∑ i ∈ M,
          dyadicBlockSymbol i (n : ℝ) * ((fracLaplacianSymbol s n : ℂ) * c n) *
            fourierCoeff (T := 1) A (-n) := by
        refine Finset.sum_congr rfl fun n _ ↦ by
          rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i ∈ M, ∑ n ∈ F,
          dyadicBlockSymbol i (n : ℝ) * ((fracLaplacianSymbol s n : ℂ) * c n) *
            fourierCoeff (T := 1) A (-n) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ (hRHS_i i).symm

private lemma periodicSchwartzOp_dyadicBlock_succ_trigPolyFracLaplacian (s : ℝ) (i : ℕ)
    (F : Finset ℤ) (c : ℤ → ℂ) (x : UnitAddCircle) :
    periodicSchwartzOp (dyadicBlockSymbol (i + 1)) (trigPolyFracLaplacian s F c) x =
      ((((2 : ℝ) ^ i) ^ s : ℝ) : ℂ) *
        periodicSchwartzOp (weightedDyadicSymbol s i) (trigPoly F c) x := by
  simp only [periodicSchwartzOp_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [fourierCoeff_trigPolyFracLaplacian, weightedDyadicSymbol_int_eq s i k]
  have hcancel : ((((2 : ℝ) ^ i) ^ s : ℝ) : ℂ) * ((((2 : ℝ) ^ i) ^ (-s) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  calc dyadicBlockSymbol (i + 1) (k : ℝ) *
        ((fracLaplacianSymbol s k : ℂ) * fourierCoeff (T := 1) (trigPoly F c) k) *
        fourier (T := 1) k x
      = 1 * (dyadicBlockSymbol (i + 1) (k : ℝ) * (fracLaplacianSymbol s k : ℂ) *
          fourierCoeff (T := 1) (trigPoly F c) k * fourier (T := 1) k x) := by ring
    _ = ((((2 : ℝ) ^ i) ^ s : ℝ) : ℂ) *
          (((((2 : ℝ) ^ i) ^ (-s) : ℝ) : ℂ) * (fracLaplacianSymbol s k : ℂ) *
            dyadicBlockSymbol (i + 1) (k : ℝ) * fourierCoeff (T := 1) (trigPoly F c) k *
            fourier (T := 1) k x) := by
        rw [← hcancel]; ring

private lemma periodicSchwartzOp_dyadicBlock_succ_eq_inv_weighted {s : ℝ} (j : ℕ)
    {g : UnitAddCircle → ℝ}
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g)
    (x : UnitAddCircle) :
    periodicSchwartzOp (dyadicBlockSymbol (j + 1)) (fun z ↦ (g z : ℂ)) x =
      ((((2 : ℝ) ^ j) ^ (-s) : ℝ) : ℂ) *
        periodicSchwartzOp (weightedDyadicSymbol (-s) j)
          (fun z ↦ (circleFracLaplacian s g z : ℂ)) x := by
  rw [periodicSchwartzOp_weightedDyadicSymbol_neg_fracLaplacian j hdom x, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

/-! ### Low-High Paraproduct Estimate -/

/-- Uniform $N$-independent low-high Bony paraproduct pairing bound against finite trigonometric
polynomials on `UnitAddCircle`. -/
theorem exists_lowHigh_pairing_le {s : ℝ} (hs : 0 < s)
    {r p q r' : ℝ≥0∞} [ENNReal.HolderTriple p q r] [ENNReal.HolderConjugate r r']
    (hr1 : 1 < r) (hp1 : 1 < p) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hr'1 : 1 < r') (hr'_top : r' ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (f g : UnitAddCircle → ℝ),
      MemLp f p volume →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g →
      MemLp (circleFracLaplacian s g) q volume →
      ∀ (F : Finset ℤ) (c : ℤ → ℂ),
        ‖∑ m ∈ Finset.range (N - 2),
          ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicLowPassSymbol m) (fun z ↦ (f z : ℂ)) x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) (fun z ↦ (g z : ℂ)) x) *
            trigPolyFracLaplacian s F c x‖ₑ ≤
        C * eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
          eLpNorm (trigPoly F c) r' volume := by
  obtain ⟨C_M, hC_M⟩ := exists_eLpNorm_iSup_dyadicLowPass_le hp1
  obtain ⟨C_g, hC_g⟩ := exists_eLpNorm_weightedDyadicSquare_le (-s) hq1 hq_top
  obtain ⟨C_h, hC_h⟩ := exists_eLpNorm_weightedDyadicSquare_le s hr'1 hr'_top
  set C_s : ℝ≥0 := ⟨(2 : ℝ) ^ s, by positivity⟩
  refine ⟨4 * C_s * C_M * C_g * C_h, fun N f g hfp hdomg hLgq F c ↦ ?_⟩
  set fC : UnitAddCircle → ℂ := fun z ↦ (f z : ℂ)
  set gC : UnitAddCircle → ℂ := fun z ↦ (g z : ℂ)
  set LgC : UnitAddCircle → ℂ := fun z ↦ (circleFracLaplacian s g z : ℂ)
  set h : UnitAddCircle → ℂ := trigPoly F c
  set Lh : UnitAddCircle → ℂ := trigPolyFracLaplacian s F c
  have hfC_p : MemLp fC p volume := (memLp_ofReal_iff_para f p).mpr hfp
  have hLgC_q : MemLp LgC q volume := (memLp_ofReal_iff_para _ q).mpr hLgq
  have hh_r' : MemLp h r' volume := memLp_trigPoly F c r'
  have hproj : ∀ m : ℕ,
      ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) * Lh x =
        ∑ d ∈ Finset.range 4, ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
          periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x := fun m ↦ by
    set A : UnitAddCircle → ℂ := fun x ↦
      periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
        periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x
    have hA_cont : Continuous A :=
      (continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)
    set M : Finset ℕ := (Finset.range 4).image (fun d ↦ m + d + 1)
    have hM_eq := integral_mul_trigPolyFracLaplacian_eq_sum hs hA_cont F c M fun n _ _ hfc ↦ by
      have hex : ∃ k₁ k₂ : ℤ,
          dyadicLowPassSymbol m (k₁ : ℝ) ≠ 0 ∧
            dyadicBlockSymbol (m + 3) (k₂ : ℝ) ≠ 0 ∧ k₁ + k₂ = -n := by
        by_contra hno
        push Not at hno
        exact hfc (fourierCoeff_mul_periodicSchwartzOp_eq_zero
          (fun k hk ↦ dyadicLowPassSymbol_eq_zero_of_le_abs hk)
          (fun k hk ↦ dyadicBlockSymbol_eq_zero_of_le_abs hk) fC gC hno)
      rcases hex with ⟨k₁, k₂, h1, h2, hsum⟩
      have hk₁ : |(k₁ : ℝ)| < (2 : ℝ) ^ m * (3 / 4) := by
        by_contra hge; push Not at hge
        exact h1 (dyadicLowPassSymbol_eq_zero_of_le_abs hge)
      have hk₂_lo : (2 : ℝ) ^ (m + 2) * (1 / 2) < |(k₂ : ℝ)| := by
        by_contra hle; push Not at hle
        exact h2 (dyadicBlockSymbol_succ_eq_zero_of_abs_le (j := m + 2) hle)
      have hk₂_hi : |(k₂ : ℝ)| < (2 : ℝ) ^ (m + 3) * (3 / 4) := by
        by_contra hge; push Not at hge
        exact h2 (dyadicBlockSymbol_eq_zero_of_le_abs hge)
      have habs_n : |(n : ℝ)| = |(k₁ : ℝ) + (k₂ : ℝ)| := by
        have hcast : (k₁ : ℝ) + (k₂ : ℝ) = -(n : ℝ) := by exact_mod_cast hsum
        rw [hcast, abs_neg]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hn_lo : (2 : ℝ) ^ m * (3 / 4) ≤ |(n : ℝ)| := by
        have htri : |(k₂ : ℝ)| - |(k₁ : ℝ)| ≤ |(k₁ : ℝ) + (k₂ : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (k₂ : ℝ) (-(k₁ : ℝ))
          simpa [sub_neg_eq_add, add_comm] using this
        have hpow2 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
        rw [habs_n]; linarith
      have hn_hi : |(n : ℝ)| ≤ (2 : ℝ) ^ (m + 4) * (1 / 2) := by
        have htri : |(k₁ : ℝ) + (k₂ : ℝ)| ≤ |(k₁ : ℝ)| + |(k₂ : ℝ)| := abs_add_le _ _
        have hpow3 : (2 : ℝ) ^ (m + 3) = 8 * (2 : ℝ) ^ m := by ring
        have hpow4 : (2 : ℝ) ^ (m + 4) = 16 * (2 : ℝ) ^ m := by ring
        rw [habs_n]; linarith
      have hlow0 : dyadicLowPassSymbol m (n : ℝ) = 0 :=
        dyadicLowPassSymbol_eq_zero_of_le_abs hn_lo
      have hhi1 : dyadicLowPassSymbol (m + 4) (n : ℝ) = 1 :=
        dyadicLowPassSymbol_eq_one_of_abs_le hn_hi
      have hsum_img : ∑ i ∈ M, dyadicBlockSymbol i (n : ℝ) =
          ∑ d ∈ Finset.range 4, dyadicBlockSymbol (m + d + 1) (n : ℝ) :=
        Finset.sum_image fun _ _ _ _ hab ↦ by omega
      rw [hsum_img]
      have htel : ∑ d ∈ Finset.range 4, dyadicBlockSymbol (m + d + 1) (n : ℝ) =
          dyadicLowPassSymbol (m + 4) (n : ℝ) - dyadicLowPassSymbol m (n : ℝ) := by
        have hstep : ∀ k : ℕ,
            ∑ d ∈ Finset.range k, dyadicBlockSymbol (m + d + 1) (n : ℝ) =
              dyadicLowPassSymbol (m + k) (n : ℝ) - dyadicLowPassSymbol m (n : ℝ) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, show m + (k + 1) = (m + k) + 1 by omega,
              dyadicBlockSymbol_succ_apply]
            ring
        exact hstep 4
      rw [htel, hhi1, hlow0, sub_zero]
    rw [hM_eq]
    exact Finset.sum_image fun _ _ _ _ hab ↦ by omega
  have hswap : ∑ m ∈ Finset.range (N - 2),
      ∫ x : UnitAddCircle,
        (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
          periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) * Lh x =
      ∑ d ∈ Finset.range 4, ∑ m ∈ Finset.range (N - 2),
        ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
          periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x := by
    rw [Finset.sum_congr rfl fun m _ ↦ hproj m, Finset.sum_comm]
  rw [hswap]
  set M_f : UnitAddCircle → ℝ≥0∞ := fun x ↦
    ⨆ j : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol j) fC x‖ₑ
  set S_g : UnitAddCircle → ℝ≥0∞ := fun x ↦
    (∑ j ∈ Finset.range N,
      ‖periodicSchwartzOp (weightedDyadicSymbol (-s) j) LgC x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  set S_h : UnitAddCircle → ℝ≥0∞ := fun x ↦
    (∑ j ∈ Finset.range (N + 1),
      ‖periodicSchwartzOp (weightedDyadicSymbol s j) h x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hMf_meas : Measurable M_f :=
    Measurable.iSup fun j ↦ (continuous_periodicSchwartzOp _ fC).measurable.eNorm
  have hSg_meas : Measurable S_g :=
    (Finset.measurable_sum _ fun j _ ↦
      ((continuous_periodicSchwartzOp _ LgC).measurable.eNorm).pow_const 2).pow_const _
  have hSh_meas : Measurable S_h :=
    (Finset.measurable_sum _ fun j _ ↦
      ((continuous_periodicSchwartzOp _ h).measurable.eNorm).pow_const 2).pow_const _
  have hCs_eq : (C_s : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ s) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hterm_d : ∀ d ∈ Finset.range 4,
      ‖∑ m ∈ Finset.range (N - 2),
        ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
          periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ ≤
      (C_s : ℝ≥0∞) * (C_M * eLpNorm f p volume) *
        (C_g * eLpNorm (circleFracLaplacian s g) q volume) *
        (C_h * eLpNorm h r' volume) := by
    intro d hd
    rw [Finset.mem_range] at hd
    have hpt : ∀ x : UnitAddCircle,
        ∑ m ∈ Finset.range (N - 2),
          ‖(periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
            periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ ≤
          (C_s : ℝ≥0∞) * (M_f x * S_g x * S_h x) := fun x ↦ by
      have hterm_m : ∀ m ∈ Finset.range (N - 2),
          ‖(periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
            periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ ≤
          (C_s : ℝ≥0∞) * M_f x *
            (‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ *
              ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ) := fun m _ ↦ by
        rw [show m + 3 = (m + 2) + 1 by omega,
          periodicSchwartzOp_dyadicBlock_succ_eq_inv_weighted (m + 2) hdomg x,
          periodicSchwartzOp_dyadicBlock_succ_trigPolyFracLaplacian s (m + d) F c x,
          eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul]
        have hpow_le : ‖((((2 : ℝ) ^ (m + 2)) ^ (-s) : ℝ) : ℂ)‖ₑ *
            ‖((((2 : ℝ) ^ (m + d)) ^ s : ℝ) : ℂ)‖ₑ ≤ (C_s : ℝ≥0∞) := by
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_of_nonneg (by positivity),
            Complex.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          have hr_eq : ((2 : ℝ) ^ (m + 2)) ^ (-s) * ((2 : ℝ) ^ (m + d)) ^ s =
              (2 : ℝ) ^ (((d : ℝ) - 2) * s) := by
            rw [← Real.rpow_natCast (2 : ℝ) (m + 2), ← Real.rpow_natCast (2 : ℝ) (m + d),
              ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
            congr 1; push_cast; ring
          rw [hr_eq, hCs_eq]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          have hd3 : (d : ℝ) ≤ 3 := by exact_mod_cast (by omega : d ≤ 3)
          nlinarith
        have hMf_le : ‖periodicSchwartzOp (dyadicLowPassSymbol m) fC x‖ₑ ≤ M_f x :=
          le_iSup (fun j ↦ ‖periodicSchwartzOp (dyadicLowPassSymbol j) fC x‖ₑ) m
        calc ‖periodicSchwartzOp (dyadicLowPassSymbol m) fC x‖ₑ *
              (‖((((2 : ℝ) ^ (m + 2)) ^ (-s) : ℝ) : ℂ)‖ₑ *
                ‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ) *
              (‖((((2 : ℝ) ^ (m + d)) ^ s : ℝ) : ℂ)‖ₑ *
                ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ)
            = (‖((((2 : ℝ) ^ (m + 2)) ^ (-s) : ℝ) : ℂ)‖ₑ *
                ‖((((2 : ℝ) ^ (m + d)) ^ s : ℝ) : ℂ)‖ₑ) *
              ‖periodicSchwartzOp (dyadicLowPassSymbol m) fC x‖ₑ *
              (‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ *
                ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ) := by ring
          _ ≤ (C_s : ℝ≥0∞) * M_f x *
              (‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ *
                ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ) := by gcongr
      have hcs := ennreal_sum_mul_le_sq_rpow (Finset.range (N - 2))
        (fun m ↦ ‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ)
        (fun m ↦ ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ)
        (fun _ _ ↦ eNorm_ne_top) (fun _ _ ↦ eNorm_ne_top)
      have hg_sub : ∑ m ∈ Finset.range (N - 2),
            ‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ ^ 2 ≤
          ∑ j ∈ Finset.range N,
            ‖periodicSchwartzOp (weightedDyadicSymbol (-s) j) LgC x‖ₑ ^ 2 := by
        have hinj : Set.InjOn (fun m : ℕ ↦ m + 2) (Finset.range (N - 2) : Set ℕ) :=
          fun _ _ _ _ heq ↦ by dsimp only at heq; omega
        rw [← Finset.sum_image
          (f := fun j ↦ ‖periodicSchwartzOp (weightedDyadicSymbol (-s) j) LgC x‖ₑ ^ 2) hinj]
        refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
        rw [Finset.mem_image] at hj
        rcases hj with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm ⊢; omega
      have hh_sub : ∑ m ∈ Finset.range (N - 2),
            ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ ^ 2 ≤
          ∑ j ∈ Finset.range (N + 1),
            ‖periodicSchwartzOp (weightedDyadicSymbol s j) h x‖ₑ ^ 2 := by
        have hinj : Set.InjOn (fun m : ℕ ↦ m + d) (Finset.range (N - 2) : Set ℕ) :=
          fun _ _ _ _ heq ↦ by dsimp only at heq; omega
        rw [← Finset.sum_image
          (f := fun j ↦ ‖periodicSchwartzOp (weightedDyadicSymbol s j) h x‖ₑ ^ 2) hinj]
        refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
        rw [Finset.mem_image] at hj
        rcases hj with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm ⊢; omega
      calc ∑ m ∈ Finset.range (N - 2),
            ‖(periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
              periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ
          ≤ ∑ m ∈ Finset.range (N - 2),
              (C_s : ℝ≥0∞) * M_f x *
                (‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ *
                  ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ) :=
            Finset.sum_le_sum hterm_m
        _ = (C_s : ℝ≥0∞) * M_f x * ∑ m ∈ Finset.range (N - 2),
              ‖periodicSchwartzOp (weightedDyadicSymbol (-s) (m + 2)) LgC x‖ₑ *
                ‖periodicSchwartzOp (weightedDyadicSymbol s (m + d)) h x‖ₑ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (C_s : ℝ≥0∞) * M_f x * (S_g x * S_h x) := by
            gcongr
            exact hcs.trans (mul_le_mul'
              (ENNReal.rpow_le_rpow hg_sub (by positivity))
              (ENNReal.rpow_le_rpow hh_sub (by positivity)))
        _ = (C_s : ℝ≥0∞) * (M_f x * S_g x * S_h x) := by ring
    calc ‖∑ m ∈ Finset.range (N - 2),
            ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
              periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ
        ≤ ∑ m ∈ Finset.range (N - 2),
            ‖∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
              periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (N - 2),
            ∫⁻ x : UnitAddCircle,
              ‖(periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                  periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
                periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ :=
          Finset.sum_le_sum fun _ _ ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x : UnitAddCircle, ∑ m ∈ Finset.range (N - 2),
            ‖(periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
              periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ := by
          rw [lintegral_finsetSum]
          intro m _
          exact (((continuous_periodicSchwartzOp _ fC).mul
            (continuous_periodicSchwartzOp _ gC)).mul
            (continuous_periodicSchwartzOp _ Lh)).measurable.eNorm
      _ ≤ ∫⁻ x : UnitAddCircle, (C_s : ℝ≥0∞) * (M_f x * S_g x * S_h x) := lintegral_mono hpt
      _ = (C_s : ℝ≥0∞) * ∫⁻ x : UnitAddCircle, M_f x * S_g x * S_h x :=
          lintegral_const_mul _ ((hMf_meas.mul hSg_meas).mul hSh_meas)
      _ ≤ (C_s : ℝ≥0∞) * (eLpNorm M_f p volume * eLpNorm S_g q volume * eLpNorm S_h r' volume) := by
          gcongr
          exact lintegral_mul_mul_le_eLpNorm (zero_lt_one.trans hr1) hMf_meas hSg_meas hSh_meas
      _ ≤ (C_s : ℝ≥0∞) *
            ((C_M * eLpNorm fC p volume) * (C_g * eLpNorm LgC q volume) *
              (C_h * eLpNorm h r' volume)) := by
          gcongr
          · exact hC_M fC hfC_p
          · exact hC_g N LgC hLgC_q
          · exact hC_h (N + 1) h hh_r'
      _ = (C_s : ℝ≥0∞) * (C_M * eLpNorm f p volume) *
            (C_g * eLpNorm (circleFracLaplacian s g) q volume) *
            (C_h * eLpNorm h r' volume) := by
          rw [eLpNorm_ofReal_eq_para, eLpNorm_ofReal_eq_para]; ring
  calc ‖∑ d ∈ Finset.range 4, ∑ m ∈ Finset.range (N - 2),
          ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
            periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ
      ≤ ∑ d ∈ Finset.range 4,
          ‖∑ m ∈ Finset.range (N - 2),
            ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) *
              periodicSchwartzOp (dyadicBlockSymbol (m + d + 1)) Lh x‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.range 4,
          (C_s : ℝ≥0∞) * (C_M * eLpNorm f p volume) *
            (C_g * eLpNorm (circleFracLaplacian s g) q volume) *
            (C_h * eLpNorm h r' volume) := Finset.sum_le_sum hterm_d
    _ = ((4 * C_s * C_M * C_g * C_h : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume *
          eLpNorm (circleFracLaplacian s g) q volume * eLpNorm h r' volume := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

/-! ### Low-Diagonal and High-High Diagonal Paraproduct Estimates -/

/-- The $(0, 0)$ frequency block product has zero pairing against $\Lambda_h^s h$ for $s > 0$. -/
theorem integral_zero_zero_pairing_eq_zero {s : ℝ} (hs : 0 < s)
    (f g : UnitAddCircle → ℂ) (F : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x : UnitAddCircle,
      (periodicSchwartzOp (dyadicBlockSymbol 0) f x *
        periodicSchwartzOp (dyadicBlockSymbol 0) g x) *
      trigPolyFracLaplacian s F c x = 0 := by
  have hcont : Continuous (fun x : UnitAddCircle ↦
      periodicSchwartzOp (dyadicBlockSymbol 0) f x *
        periodicSchwartzOp (dyadicBlockSymbol 0) g x) :=
    (continuous_periodicSchwartzOp _ f).mul (continuous_periodicSchwartzOp _ g)
  have h := integral_mul_trigPolyFracLaplacian_eq_sum hs hcont F c ∅ fun n _ hn0 hfc ↦ by
    exfalso
    refine hfc (fourierCoeff_mul_periodicSchwartzOp_eq_zero
      (fun k hk ↦ dyadicBlockSymbol_eq_zero_of_le_abs hk)
      (fun k hk ↦ dyadicBlockSymbol_eq_zero_of_le_abs hk) f g fun k₁ k₂ h1 h2 ↦ ?_)
    have hk₁ : k₁ = 0 := by
      by_contra hne; rw [dyadicBlockSymbol_zero_int] at h1; simp [hne] at h1
    have hk₂ : k₂ = 0 := by
      by_contra hne; rw [dyadicBlockSymbol_zero_int] at h2; simp [hne] at h2
    subst hk₁; subst hk₂; omega
  simpa using h

/-- Uniform Young–Hölder pairing bound for the $(0, 1)$ and $(0, 2)$ diagonal blocks. -/
theorem exists_zero_low_pairing_le {s : ℝ} (hs : 0 < s)
    {r p q r' : ℝ≥0∞} [ENNReal.HolderTriple p q r] [ENNReal.HolderConjugate r r']
    (hr1 : 1 < r) (hp1 : 1 < p) (hq1 : 1 < q) (hr'1 : 1 < r') :
    ∃ C : ℝ≥0, ∀ (f g : UnitAddCircle → ℝ),
      MemLp f p volume →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g →
      MemLp (circleFracLaplacian s g) q volume →
      ∀ (F : Finset ℤ) (c : ℤ → ℂ),
        ‖∑ b ∈ Finset.range 2,
          ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicBlockSymbol 0) (fun z ↦ (f z : ℂ)) x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) (fun z ↦ (g z : ℂ)) x) *
            trigPolyFracLaplacian s F c x‖ₑ ≤
        C * eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
          eLpNorm (trigPoly F c) r' volume := by
  set L0 : ℝ≥0∞ := ∫⁻ t : ℝ, ‖(𝓕⁻ (dyadicBlockSymbol 0)) t‖ₑ
  set Lg : ℕ → ℝ≥0∞ := fun b ↦ ∫⁻ t : ℝ, ‖(𝓕⁻ (weightedDyadicSymbol (-s) b)) t‖ₑ
  set Lh : ℕ → ℝ≥0∞ := fun m ↦ ∫⁻ t : ℝ, ‖(𝓕⁻ (weightedDyadicSymbol s m)) t‖ₑ
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * L0 *
    (∑ b ∈ Finset.range 2, Lg b) * (∑ m ∈ Finset.range 3, Lh m)
  have hK_ne_top : K ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_fourierInv_lt_top _).ne)
      (ENNReal.sum_ne_top.mpr fun b _ ↦ (lintegral_enorm_fourierInv_lt_top _).ne))
      (ENNReal.sum_ne_top.mpr fun m _ ↦ (lintegral_enorm_fourierInv_lt_top _).ne)
  refine ⟨K.toNNReal, fun f g hfp hdomg hLgq F c ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK_ne_top]
  set fC : UnitAddCircle → ℂ := fun z ↦ (f z : ℂ)
  set gC : UnitAddCircle → ℂ := fun z ↦ (g z : ℂ)
  set LgC : UnitAddCircle → ℂ := fun z ↦ (circleFracLaplacian s g z : ℂ)
  set h : UnitAddCircle → ℂ := trigPoly F c
  set Lh_poly : UnitAddCircle → ℂ := trigPolyFracLaplacian s F c
  have hfC_p : MemLp fC p volume := (memLp_ofReal_iff_para f p).mpr hfp
  have hLgC_q : MemLp LgC q volume := (memLp_ofReal_iff_para _ q).mpr hLgq
  have hh_r' : MemLp h r' volume := memLp_trigPoly F c r'
  have hterm_b : ∀ b ∈ Finset.range 2,
      ‖∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh_poly x‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * L0 * Lg b * (∑ m ∈ Finset.range 3, Lh m) *
          eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
          eLpNorm h r' volume := by
    intro b hb
    rw [Finset.mem_range] at hb
    set A : UnitAddCircle → ℂ := fun x ↦
      periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
        periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x
    have hA_cont : Continuous A :=
      (continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)
    set M : Finset ℕ := (Finset.range 3).image (· + 1)
    have hproj : ∫ x : UnitAddCircle, A x * Lh_poly x =
        ∑ m ∈ Finset.range 3, ∫ x : UnitAddCircle,
          A x * periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh_poly x := by
      have hM_eq := integral_mul_trigPolyFracLaplacian_eq_sum hs hA_cont F c M fun n _ hn0 hfc ↦ by
        have hex : ∃ k₁ k₂ : ℤ,
            dyadicBlockSymbol 0 (k₁ : ℝ) ≠ 0 ∧
              dyadicBlockSymbol (b + 1) (k₂ : ℝ) ≠ 0 ∧ k₁ + k₂ = -n := by
          by_contra hno; push Not at hno
          exact hfc (fourierCoeff_mul_periodicSchwartzOp_eq_zero
            (fun k hk ↦ dyadicBlockSymbol_eq_zero_of_le_abs hk)
            (fun k hk ↦ dyadicBlockSymbol_eq_zero_of_le_abs hk) fC gC hno)
        rcases hex with ⟨k₁, k₂, h1, h2, hsum⟩
        have hk₁ : k₁ = 0 := by
          by_contra hne; rw [dyadicBlockSymbol_zero_int] at h1; simp [hne] at h1
        have hk₂ : |(k₂ : ℝ)| < (2 : ℝ) ^ (b + 1) * (3 / 4) := by
          by_contra hge; push Not at hge
          exact h2 (dyadicBlockSymbol_eq_zero_of_le_abs hge)
        have hn_hi : |(n : ℝ)| ≤ (2 : ℝ) ^ 3 * (1 / 2) := by
          have hcast : (k₂ : ℝ) = -(n : ℝ) := by
            subst hk₁; exact_mod_cast (by simpa using hsum : k₂ = -n)
          have hpow : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ 2 :=
            pow_le_pow_right₀ one_le_two (by omega)
          rw [← abs_neg (n : ℝ), ← hcast]
          linarith
        have hhi1 : dyadicLowPassSymbol 3 (n : ℝ) = 1 :=
          dyadicLowPassSymbol_eq_one_of_abs_le hn_hi
        have hsum_img : ∑ i ∈ M, dyadicBlockSymbol i (n : ℝ) =
            ∑ m ∈ Finset.range 3, dyadicBlockSymbol (m + 1) (n : ℝ) :=
          Finset.sum_image fun _ _ _ _ hab ↦ by omega
        rw [hsum_img]
        have htel : (∑ m ∈ Finset.range 3, dyadicBlockSymbol (m + 1) (n : ℝ)) +
            dyadicBlockSymbol 0 (n : ℝ) = dyadicLowPassSymbol 3 (n : ℝ) := by
          rw [← Finset.sum_range_succ' (fun j ↦ dyadicBlockSymbol j (n : ℝ)) 3,
            sum_dyadicBlockSymbol_range]
        rw [dyadicBlockSymbol_zero_int] at htel
        simp only [hn0, ↓reduceIte, add_zero] at htel
        rw [htel, hhi1]
      rw [hM_eq]
      exact Finset.sum_image fun _ _ _ _ hab ↦ by omega
    rw [hproj]
    have hterm_m : ∀ m ∈ Finset.range 3,
        ‖∫ x : UnitAddCircle,
            A x * periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh_poly x‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * L0 * Lg b * Lh m *
            eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
            eLpNorm h r' volume := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hpow_le : ‖((((2 : ℝ) ^ b) ^ (-s) : ℝ) : ℂ)‖ₑ *
          ‖((((2 : ℝ) ^ m) ^ s : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) := by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_of_nonneg (by positivity),
          Complex.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        have hr_eq : ((2 : ℝ) ^ b) ^ (-s) * ((2 : ℝ) ^ m) ^ s =
            (2 : ℝ) ^ (((m : ℝ) - (b : ℝ)) * s) := by
          rw [← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_natCast (2 : ℝ) m,
            ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
          congr 1; ring
        rw [hr_eq]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
      calc ‖∫ x : UnitAddCircle,
              A x * periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh_poly x‖ₑ
          ≤ ∫⁻ x : UnitAddCircle,
              ‖A x * periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh_poly x‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ x : UnitAddCircle, ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) *
              (‖periodicSchwartzOp (dyadicBlockSymbol 0) fC x‖ₑ *
                ‖periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC x‖ₑ *
                ‖periodicSchwartzOp (weightedDyadicSymbol s m) h x‖ₑ) := by
            refine lintegral_mono fun x ↦ ?_
            simp only [A]
            rw [periodicSchwartzOp_dyadicBlock_succ_eq_inv_weighted b hdomg x,
              periodicSchwartzOp_dyadicBlock_succ_trigPolyFracLaplacian s m F c x,
              eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul]
            calc ‖periodicSchwartzOp (dyadicBlockSymbol 0) fC x‖ₑ *
                  (‖((((2 : ℝ) ^ b) ^ (-s) : ℝ) : ℂ)‖ₑ *
                    ‖periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC x‖ₑ) *
                  (‖((((2 : ℝ) ^ m) ^ s : ℝ) : ℂ)‖ₑ *
                    ‖periodicSchwartzOp (weightedDyadicSymbol s m) h x‖ₑ)
                = (‖((((2 : ℝ) ^ b) ^ (-s) : ℝ) : ℂ)‖ₑ *
                    ‖((((2 : ℝ) ^ m) ^ s : ℝ) : ℂ)‖ₑ) *
                  (‖periodicSchwartzOp (dyadicBlockSymbol 0) fC x‖ₑ *
                    ‖periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC x‖ₑ *
                    ‖periodicSchwartzOp (weightedDyadicSymbol s m) h x‖ₑ) := by ring
              _ ≤ _ := mul_le_mul' hpow_le le_rfl
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) *
              ∫⁻ x : UnitAddCircle,
                ‖periodicSchwartzOp (dyadicBlockSymbol 0) fC x‖ₑ *
                  ‖periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC x‖ₑ *
                  ‖periodicSchwartzOp (weightedDyadicSymbol s m) h x‖ₑ :=
            lintegral_const_mul _
              ((((continuous_periodicSchwartzOp _ fC).measurable.eNorm).mul
                ((continuous_periodicSchwartzOp _ LgC).measurable.eNorm)).mul
                ((continuous_periodicSchwartzOp _ h).measurable.eNorm))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) *
              (eLpNorm (periodicSchwartzOp (dyadicBlockSymbol 0) fC) p volume *
                eLpNorm (periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC) q volume *
                eLpNorm (periodicSchwartzOp (weightedDyadicSymbol s m) h) r' volume) := by
            gcongr
            calc ∫⁻ x : UnitAddCircle,
                    ‖periodicSchwartzOp (dyadicBlockSymbol 0) fC x‖ₑ *
                      ‖periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC x‖ₑ *
                      ‖periodicSchwartzOp (weightedDyadicSymbol s m) h x‖ₑ
                ≤ eLpNorm (fun x ↦ ‖periodicSchwartzOp (dyadicBlockSymbol 0) fC x‖ₑ) p volume *
                    eLpNorm (fun x ↦ ‖periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC x‖ₑ)
                      q volume *
                    eLpNorm (fun x ↦ ‖periodicSchwartzOp (weightedDyadicSymbol s m) h x‖ₑ)
                      r' volume :=
                  lintegral_mul_mul_le_eLpNorm (zero_lt_one.trans hr1)
                    (continuous_periodicSchwartzOp _ fC).measurable.eNorm
                    (continuous_periodicSchwartzOp _ LgC).measurable.eNorm
                    (continuous_periodicSchwartzOp _ h).measurable.eNorm
              _ = _ := by
                  rw [eLpNorm_eNorm _ (continuous_periodicSchwartzOp _ fC).aestronglyMeasurable,
                    eLpNorm_eNorm _ (continuous_periodicSchwartzOp _ LgC).aestronglyMeasurable,
                    eLpNorm_eNorm _ (continuous_periodicSchwartzOp _ h).aestronglyMeasurable]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) *
              ((L0 * eLpNorm fC p volume) * (Lg b * eLpNorm LgC q volume) *
                (Lh m * eLpNorm h r' volume)) := by
            gcongr
            · exact eLpNorm_periodicSchwartzOp_le _ hp1.le hfC_p
            · exact eLpNorm_periodicSchwartzOp_le _ hq1.le hLgC_q
            · exact eLpNorm_periodicSchwartzOp_le _ hr'1.le hh_r'
        _ = _ := by
            rw [eLpNorm_ofReal_eq_para, eLpNorm_ofReal_eq_para]; ring
    calc ‖∑ m ∈ Finset.range 3, ∫ x : UnitAddCircle,
            A x * periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh_poly x‖ₑ
        ≤ ∑ m ∈ Finset.range 3, ‖∫ x : UnitAddCircle,
            A x * periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh_poly x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range 3,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * L0 * Lg b * Lh m *
              eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
              eLpNorm h r' volume := Finset.sum_le_sum hterm_m
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * L0 * Lg b * (∑ m ∈ Finset.range 3, Lh m) *
            eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
            eLpNorm h r' volume := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc ‖∑ b ∈ Finset.range 2,
          ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh_poly x‖ₑ
      ≤ ∑ b ∈ Finset.range 2,
          ‖∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh_poly x‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range 2,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * L0 * Lg b * (∑ m ∈ Finset.range 3, Lh m) *
            eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
            eLpNorm h r' volume := Finset.sum_le_sum hterm_b
    _ = K * eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
          eLpNorm h r' volume := by
        simp only [K]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm

private lemma card_band_filter_le_five (N a : ℕ) :
    ((Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2)).card ≤ 5 := by
  have hsub : (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2) ⊆
      Finset.Icc (a - 2) (a + 2) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_Icc]
    omega
  calc ((Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2)).card
      ≤ (Finset.Icc (a - 2) (a + 2)).card := Finset.card_le_card hsub
    _ = a + 2 + 1 - (a - 2) := Nat.card_Icc _ _
    _ ≤ 5 := by omega

private lemma sum_band_sq_le (N : ℕ) (u : ℕ → ℝ≥0∞) (hu : ∀ b ∈ Finset.range N, u b ≠ ∞) :
    (∑ a ∈ Finset.range N,
      (∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b) ^ 2) ^ (2⁻¹ : ℝ) ≤
      5 * (∑ b ∈ Finset.range N, u b ^ 2) ^ (2⁻¹ : ℝ) := by
  have hrow : ∀ a ∈ Finset.range N,
      (∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b) ^ 2 ≤
        5 * ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b ^ 2 := by
    intro a _
    set S := (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2)
    have hcs := ennreal_sum_mul_le_sq_rpow S (fun _ ↦ (1 : ℝ≥0∞)) u
      (fun _ _ ↦ ENNReal.one_ne_top) (fun b hb ↦ hu b (Finset.mem_filter.mp hb).1)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq := pow_le_pow_left' hcs 2
    have h1 : ((S.card : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = (S.card : ℝ≥0∞) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have h2 : ((∑ i ∈ S, u i ^ 2) ^ (2⁻¹ : ℝ)) ^ 2 = ∑ i ∈ S, u i ^ 2 := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [mul_pow, h1, h2] at hsq
    exact hsq.trans (mul_le_mul' (by exact_mod_cast card_band_filter_le_five N a) le_rfl)
  have hsum : ∑ a ∈ Finset.range N,
      (∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b) ^ 2 ≤
      25 * ∑ b ∈ Finset.range N, u b ^ 2 := by
    calc ∑ a ∈ Finset.range N,
          (∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b) ^ 2
        ≤ ∑ a ∈ Finset.range N,
            5 * ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b ^ 2 :=
          Finset.sum_le_sum hrow
      _ = 5 * ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            if a ≤ b + 2 ∧ b ≤ a + 2 then u b ^ 2 else 0 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_filter _ _
      _ = 5 * ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N,
            if a ≤ b + 2 ∧ b ≤ a + 2 then u b ^ 2 else 0 := by rw [Finset.sum_comm]
      _ = 5 * ∑ b ∈ Finset.range N,
            (((Finset.range N).filter (fun a ↦ b ≤ a + 2 ∧ a ≤ b + 2)).card : ℝ≥0∞) * u b ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [show (∑ a ∈ Finset.range N, if a ≤ b + 2 ∧ b ≤ a + 2 then u b ^ 2 else 0) =
              ∑ a ∈ Finset.range N, if b ≤ a + 2 ∧ a ≤ b + 2 then u b ^ 2 else 0 from
            Finset.sum_congr rfl fun a _ ↦ by simp only [and_comm]]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * ∑ b ∈ Finset.range N, 5 * u b ^ 2 := by
          gcongr with b _
          exact_mod_cast card_band_filter_le_five N b
      _ = 25 * ∑ b ∈ Finset.range N, u b ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]; norm_num
  calc (∑ a ∈ Finset.range N,
          (∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b) ^ 2) ^ (2⁻¹ : ℝ)
      ≤ (25 * ∑ b ∈ Finset.range N, u b ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ = (25 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (∑ b ∈ Finset.range N, u b ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = 5 * (∑ b ∈ Finset.range N, u b ^ 2) ^ (2⁻¹ : ℝ) := by
        congr 1
        rw [show (25 : ℝ≥0∞) = (5 : ℝ≥0∞) ^ (2 : ℕ) by norm_num, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

/-- Uniform $N$-independent high-high diagonal Bony paraproduct pairing bound against finite
trigonometric polynomials on `UnitAddCircle`. -/
theorem exists_highHigh_pairing_le {s : ℝ} (hs : 0 < s)
    {r p q r' : ℝ≥0∞} [ENNReal.HolderTriple p q r] [ENNReal.HolderConjugate r r']
    (hr1 : 1 < r) (hp1 : 1 < p) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hr'1 : 1 < r') (hr'_top : r' ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (f g : UnitAddCircle → ℝ),
      MemLp f p volume →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g →
      MemLp (circleFracLaplacian s g) q volume →
      ∀ (F : Finset ℤ) (c : ℤ → ℂ),
        ‖∑ a ∈ Finset.range N,
          ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
            ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) (fun z ↦ (f z : ℂ)) x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) (fun z ↦ (g z : ℂ)) x) *
              trigPolyFracLaplacian s F c x‖ₑ ≤
        C * eLpNorm f p volume * eLpNorm (circleFracLaplacian s g) q volume *
          eLpNorm (trigPoly F c) r' volume := by
  obtain ⟨C_blk, hC_blk⟩ := exists_eLpNorm_iSup_dyadicBlock_le hp1
  obtain ⟨C_g, hC_g⟩ := exists_eLpNorm_weightedDyadicSquare_le (-s) hq1 hq_top
  obtain ⟨C_h, hC_h⟩ := exists_eLpNorm_weightedDyadicSquare_le s hr'1 hr'_top
  have h1mρ_pos : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs))
  set C_5s : ℝ≥0 := ⟨(2 : ℝ) ^ (5 * s), by positivity⟩
  set C_sch : ℝ≥0 := ⟨(1 - (2 : ℝ) ^ (-s))⁻¹, inv_nonneg.mpr h1mρ_pos.le⟩
  have hC5s_eq : (C_5s : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (5 * s)) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hCsch_eq : ENNReal.ofReal ((1 - (2 : ℝ) ^ (-s))⁻¹) = (C_sch : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr h1mρ_pos.le)
  refine ⟨5 * C_5s * C_sch * C_blk * C_g * C_h, fun N f g hfp hdomg hLgq F c ↦ ?_⟩
  set fC : UnitAddCircle → ℂ := fun z ↦ (f z : ℂ)
  set gC : UnitAddCircle → ℂ := fun z ↦ (g z : ℂ)
  set LgC : UnitAddCircle → ℂ := fun z ↦ (circleFracLaplacian s g z : ℂ)
  set h : UnitAddCircle → ℂ := trigPoly F c
  set Lh : UnitAddCircle → ℂ := trigPolyFracLaplacian s F c
  have hfC_p : MemLp fC p volume := (memLp_ofReal_iff_para f p).mpr hfp
  have hLgC_q : MemLp LgC q volume := (memLp_ofReal_iff_para _ q).mpr hLgq
  have hh_r' : MemLp h r' volume := memLp_trigPoly F c r'
  have hproj : ∀ a b : ℕ, b ≤ a + 2 →
      ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x =
        ∑ m ∈ Finset.range (a + 4), ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
          periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x := fun a b hba ↦ by
    set A : UnitAddCircle → ℂ := fun x ↦
      periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
        periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x
    have hA_cont : Continuous A :=
      (continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)
    set M : Finset ℕ := (Finset.range (a + 4)).image (· + 1)
    have hM_eq := integral_mul_trigPolyFracLaplacian_eq_sum hs hA_cont F c M fun n _ hn0 hfc ↦ by
      have hex : ∃ k₁ k₂ : ℤ,
          dyadicBlockSymbol (a + 1) (k₁ : ℝ) ≠ 0 ∧
            dyadicBlockSymbol (b + 1) (k₂ : ℝ) ≠ 0 ∧ k₁ + k₂ = -n := by
        by_contra hno; push Not at hno
        exact hfc (fourierCoeff_mul_periodicSchwartzOp_eq_zero
          (fun k hk ↦ dyadicBlockSymbol_eq_zero_of_le_abs hk)
          (fun k hk ↦ dyadicBlockSymbol_eq_zero_of_le_abs hk) fC gC hno)
      rcases hex with ⟨k₁, k₂, h1, h2, hsum⟩
      have hk₁ : |(k₁ : ℝ)| < (2 : ℝ) ^ (a + 1) * (3 / 4) := by
        by_contra hge; push Not at hge
        exact h1 (dyadicBlockSymbol_eq_zero_of_le_abs hge)
      have hk₂ : |(k₂ : ℝ)| < (2 : ℝ) ^ (b + 1) * (3 / 4) := by
        by_contra hge; push Not at hge
        exact h2 (dyadicBlockSymbol_eq_zero_of_le_abs hge)
      have hn_hi : |(n : ℝ)| ≤ (2 : ℝ) ^ (a + 4) * (1 / 2) := by
        have hcast : (k₁ : ℝ) + (k₂ : ℝ) = -(n : ℝ) := by exact_mod_cast hsum
        have htri : |(n : ℝ)| ≤ |(k₁ : ℝ)| + |(k₂ : ℝ)| := by
          rw [← abs_neg (n : ℝ), ← hcast]; exact abs_add_le _ _
        have hpow_b : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ (a + 3) :=
          pow_le_pow_right₀ one_le_two (by omega)
        have hpow1 : (2 : ℝ) ^ (a + 1) = 2 * (2 : ℝ) ^ a := by ring
        have hpow3 : (2 : ℝ) ^ (a + 3) = 8 * (2 : ℝ) ^ a := by ring
        have hpow4 : (2 : ℝ) ^ (a + 4) = 16 * (2 : ℝ) ^ a := by ring
        have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
        linarith
      have hhi1 : dyadicLowPassSymbol (a + 4) (n : ℝ) = 1 :=
        dyadicLowPassSymbol_eq_one_of_abs_le hn_hi
      have hsum_img : ∑ i ∈ M, dyadicBlockSymbol i (n : ℝ) =
          ∑ m ∈ Finset.range (a + 4), dyadicBlockSymbol (m + 1) (n : ℝ) :=
        Finset.sum_image fun _ _ _ _ hab ↦ by omega
      rw [hsum_img]
      have htel : (∑ m ∈ Finset.range (a + 4), dyadicBlockSymbol (m + 1) (n : ℝ)) +
          dyadicBlockSymbol 0 (n : ℝ) = dyadicLowPassSymbol (a + 4) (n : ℝ) := by
        rw [← Finset.sum_range_succ' (fun j ↦ dyadicBlockSymbol j (n : ℝ)) (a + 4),
          sum_dyadicBlockSymbol_range]
      rw [dyadicBlockSymbol_zero_int] at htel
      simp only [hn0, ↓reduceIte, add_zero] at htel
      rw [htel, hhi1]
    rw [hM_eq]
    exact Finset.sum_image fun _ _ _ _ hab ↦ by omega
  set M_f : UnitAddCircle → ℝ≥0∞ := fun x ↦
    ⨆ j : ℕ, ‖periodicSchwartzOp (dyadicBlockSymbol j) fC x‖ₑ
  set S_g : UnitAddCircle → ℝ≥0∞ := fun x ↦
    (∑ j ∈ Finset.range N,
      ‖periodicSchwartzOp (weightedDyadicSymbol (-s) j) LgC x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  set S_h : UnitAddCircle → ℝ≥0∞ := fun x ↦
    (∑ j ∈ Finset.range (N + 3),
      ‖periodicSchwartzOp (weightedDyadicSymbol s j) h x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hMf_meas : Measurable M_f :=
    Measurable.iSup fun j ↦ (continuous_periodicSchwartzOp _ fC).measurable.eNorm
  have hSg_meas : Measurable S_g :=
    (Finset.measurable_sum _ fun j _ ↦
      ((continuous_periodicSchwartzOp _ LgC).measurable.eNorm).pow_const 2).pow_const _
  have hSh_meas : Measurable S_h :=
    (Finset.measurable_sum _ fun j _ ↦
      ((continuous_periodicSchwartzOp _ h).measurable.eNorm).pow_const 2).pow_const _
  have hpt : ∀ x : UnitAddCircle,
      ∑ a ∈ Finset.range N,
        ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
          ∑ m ∈ Finset.range (a + 4),
            ‖(periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
              periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x‖ₑ ≤
        (5 * C_5s * C_sch : ℝ≥0∞) * (M_f x * S_g x * S_h x) := fun x ↦ by
    set u : ℕ → ℝ≥0∞ := fun b ↦ ‖periodicSchwartzOp (weightedDyadicSymbol (-s) b) LgC x‖ₑ
    set v : ℕ → ℝ≥0∞ := fun m ↦ ‖periodicSchwartzOp (weightedDyadicSymbol s m) h x‖ₑ
    set w : ℕ → ℝ≥0∞ := fun a ↦
      ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2), u b
    have hterm_abm : ∀ a ∈ Finset.range N,
        ∀ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
        ∀ m ∈ Finset.range (a + 4),
          ‖(periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
            periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x‖ₑ ≤
          (C_5s : ℝ≥0∞) * M_f x *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s))) * v m * u b) := by
      intro a _ b hb m hm
      rw [Finset.mem_filter] at hb
      rw [Finset.mem_range] at hm
      rw [periodicSchwartzOp_dyadicBlock_succ_eq_inv_weighted b hdomg x,
        periodicSchwartzOp_dyadicBlock_succ_trigPolyFracLaplacian s m F c x,
        eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul]
      have hpow_le : ‖((((2 : ℝ) ^ b) ^ (-s) : ℝ) : ℂ)‖ₑ *
          ‖((((2 : ℝ) ^ m) ^ s : ℝ) : ℂ)‖ₑ ≤
          (C_5s : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s))) := by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_of_nonneg (by positivity),
          Complex.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
          hC5s_eq, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_natCast (2 : ℝ) m,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hsub_cast : ((a + 3 - m : ℕ) : ℝ) = (a : ℝ) + 3 - (m : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]; norm_num
        have hab : (a : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast hb.2.1
        rw [hsub_cast]
        nlinarith
      have hMf_le : ‖periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x‖ₑ ≤ M_f x :=
        le_iSup (fun j ↦ ‖periodicSchwartzOp (dyadicBlockSymbol j) fC x‖ₑ) (a + 1)
      calc ‖periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x‖ₑ *
            (‖((((2 : ℝ) ^ b) ^ (-s) : ℝ) : ℂ)‖ₑ * u b) *
            (‖((((2 : ℝ) ^ m) ^ s : ℝ) : ℂ)‖ₑ * v m)
          = (‖((((2 : ℝ) ^ b) ^ (-s) : ℝ) : ℂ)‖ₑ * ‖((((2 : ℝ) ^ m) ^ s : ℝ) : ℂ)‖ₑ) *
            ‖periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x‖ₑ * (v m * u b) := by ring
        _ ≤ ((C_5s : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s)))) *
            M_f x * (v m * u b) := by gcongr
        _ = (C_5s : ℝ≥0∞) * M_f x *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s))) * v m * u b) := by ring
    have hschur := sum_schur_rpow_ennreal hs N v w (fun _ _ ↦ eNorm_ne_top)
      (fun a _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ eNorm_ne_top)
    rw [hCsch_eq] at hschur
    have hband := sum_band_sq_le N u (fun _ _ ↦ eNorm_ne_top)
    calc ∑ a ∈ Finset.range N,
          ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
            ∑ m ∈ Finset.range (a + 4),
              ‖(periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                  periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
                periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x‖ₑ
        ≤ ∑ a ∈ Finset.range N,
            ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
              ∑ m ∈ Finset.range (a + 4),
                (C_5s : ℝ≥0∞) * M_f x *
                  (ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s))) * v m * u b) :=
          Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
            Finset.sum_le_sum fun m hm ↦ hterm_abm a ha b hb m hm
      _ = (C_5s : ℝ≥0∞) * M_f x *
            ∑ a ∈ Finset.range N,
              (∑ m ∈ Finset.range (a + 4),
                ENNReal.ofReal ((2 : ℝ) ^ (-(((a + 3 - m : ℕ) : ℝ) * s))) * v m) * w a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [w]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ (C_5s : ℝ≥0∞) * M_f x *
            ((C_sch : ℝ≥0∞) * S_h x *
              (∑ a ∈ Finset.range N, w a ^ 2) ^ (2⁻¹ : ℝ)) := by
          gcongr
      _ ≤ (C_5s : ℝ≥0∞) * M_f x * ((C_sch : ℝ≥0∞) * S_h x * (5 * S_g x)) := by
          gcongr
      _ = (5 * C_5s * C_sch : ℝ≥0∞) * (M_f x * S_g x * S_h x) := by ring
  have hrew : ∑ a ∈ Finset.range N,
      ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
        ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
            periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x =
      ∑ a ∈ Finset.range N,
        ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
          ∑ m ∈ Finset.range (a + 4),
            ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
              periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦
      hproj a b (Finset.mem_filter.mp hb).2.2
  rw [hrew]
  calc ‖∑ a ∈ Finset.range N,
          ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
            ∑ m ∈ Finset.range (a + 4),
              ∫ x : UnitAddCircle,
                (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                  periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
                periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x‖ₑ
      ≤ ∑ a ∈ Finset.range N,
          ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
            ∑ m ∈ Finset.range (a + 4),
              ‖∫ x : UnitAddCircle,
                (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                  periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
                periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x‖ₑ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ eNorm_sum_le _ _))
    _ ≤ ∑ a ∈ Finset.range N,
          ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
            ∑ m ∈ Finset.range (a + 4),
              ∫⁻ x : UnitAddCircle,
                ‖(periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                    periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
                  periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x‖ₑ :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x : UnitAddCircle,
          ∑ a ∈ Finset.range N,
            ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
              ∑ m ∈ Finset.range (a + 4),
                ‖(periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                    periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) *
                  periodicSchwartzOp (dyadicBlockSymbol (m + 1)) Lh x‖ₑ := by
        rw [lintegral_finsetSum]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [lintegral_finsetSum]
            intro m _
            exact (((continuous_periodicSchwartzOp _ fC).mul
              (continuous_periodicSchwartzOp _ gC)).mul
              (continuous_periodicSchwartzOp _ Lh)).measurable.eNorm
          · intro b _
            exact Finset.measurable_sum _ fun m _ ↦
              (((continuous_periodicSchwartzOp _ fC).mul
                (continuous_periodicSchwartzOp _ gC)).mul
                (continuous_periodicSchwartzOp _ Lh)).measurable.eNorm
        · intro a _
          exact Finset.measurable_sum _ fun b _ ↦
            Finset.measurable_sum _ fun m _ ↦
              (((continuous_periodicSchwartzOp _ fC).mul
                (continuous_periodicSchwartzOp _ gC)).mul
                (continuous_periodicSchwartzOp _ Lh)).measurable.eNorm
    _ ≤ ∫⁻ x : UnitAddCircle, (5 * C_5s * C_sch : ℝ≥0∞) * (M_f x * S_g x * S_h x) :=
        lintegral_mono hpt
    _ = (5 * C_5s * C_sch : ℝ≥0∞) * ∫⁻ x : UnitAddCircle, M_f x * S_g x * S_h x :=
        lintegral_const_mul _ ((hMf_meas.mul hSg_meas).mul hSh_meas)
    _ ≤ (5 * C_5s * C_sch : ℝ≥0∞) *
          (eLpNorm M_f p volume * eLpNorm S_g q volume * eLpNorm S_h r' volume) := by
        gcongr
        exact lintegral_mul_mul_le_eLpNorm (zero_lt_one.trans hr1) hMf_meas hSg_meas hSh_meas
    _ ≤ (5 * C_5s * C_sch : ℝ≥0∞) *
          ((C_blk * eLpNorm fC p volume) * (C_g * eLpNorm LgC q volume) *
            (C_h * eLpNorm h r' volume)) := by
        gcongr
        · exact hC_blk fC hfC_p
        · exact hC_g N LgC hLgC_q
        · exact hC_h (N + 3) h hh_r'
    _ = ((5 * C_5s * C_sch * C_blk * C_g * C_h : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume *
          eLpNorm (circleFracLaplacian s g) q volume * eLpNorm h r' volume := by
        rw [eLpNorm_ofReal_eq_para, eLpNorm_ofReal_eq_para]
        push_cast; ring

end FractionalPrimitiveEquations
