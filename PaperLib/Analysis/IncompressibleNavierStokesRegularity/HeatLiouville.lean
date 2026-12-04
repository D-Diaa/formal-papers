module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Heat Liouville Uniqueness in $L^{3/2}(\mathbb{R}^3)$

Any function $h \in L^{3/2}(\mathbb{R}^3)$ satisfying $\int_{\mathbb{R}^3} h \, \Delta \phi = 0$
for the countable family of cutoff heat kernels $\phi = \chi_N \cdot K_r(x_0 - \cdot)$ with rational
centers $x_0 \in \mathbb{Q}^3$, rational times $r \in \mathbb{Q}_{>0}$, and $N \in \mathbb{N}$
vanishes almost everywhere on $\mathbb{R}^3$.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped Convolution ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-- Canonical rational-coordinate point in `Vec3`. -/
def ratVec3 (q : Fin 3 → ℚ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ (q i : ℝ)

private lemma integrable_mul_three_halves_three {f g : Vec3 → ℝ}
    (hf : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) (volume : Measure Vec3))
    (hg : MemLp g 3 (volume : Measure Vec3)) :
    Integrable (fun x ↦ f x * g x) (volume : Measure Vec3) := by
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) 3 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num),
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  exact @MemLp.integrable_mul Vec3 _ volume ℝ _ (ENNReal.ofReal (3 / 2 : ℝ)) 3 f g hf hg htriple

private lemma memLp_fderiv_heatKernel_three {r : ℝ} (hr : 0 < r) :
    MemLp (fun y : Vec3 ↦ ‖fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) y‖) 3
      (volume : Measure Vec3) := by
  obtain ⟨C, -, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := Vec3) 1
  have hm : AEStronglyMeasurable
      (fun y : Vec3 ↦ ‖fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) y‖) volume :=
    ((TauCeti.contDiff_heatKernel (E := Vec3) r (k := ∞)).continuous_fderiv
      (by simp)).norm.aestronglyMeasurable
  have hK2 : MemLp (fun y : Vec3 ↦ C * r ^ (-(1 : ℝ) / 2) *
      TauCeti.heatKernel (2 * r) y) 3 volume :=
    (TauCeti.memLp_heatKernel (by positivity)).const_mul _
  refine hK2.mono' hm (Eventually.of_forall fun y ↦ ?_)
  have h1 := hC r hr y
  rw [norm_iteratedFDeriv_one] at h1
  rw [norm_norm]
  simpa using h1

private lemma memLp_laplacian_heatKernel_three {r : ℝ} (hr : 0 < r) :
    MemLp (Δ (TauCeti.heatKernel r : Vec3 → ℝ)) 3 (volume : Measure Vec3) := by
  have h2r : 0 < 2 * r := by positivity
  obtain ⟨C₁, -, hC₁⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := Vec3) h2r 2
  let A : ℝ := (1 / (4 * r ^ 2) + 3 / (2 * r)) * 2 ^ (3 / 2 : ℝ) * C₁
  have hm : AEStronglyMeasurable (Δ (TauCeti.heatKernel r : Vec3 → ℝ)) volume :=
    ((TauCeti.contDiff_heatKernel (E := Vec3) r (k := ∞)).of_le
      (by simp)).continuous_laplacian.aestronglyMeasurable
  have hK4 : MemLp (fun y : Vec3 ↦ A * TauCeti.heatKernel (4 * r) y) 3 volume :=
    (TauCeti.memLp_heatKernel (by positivity)).const_mul _
  refine hK4.mono' hm (Eventually.of_forall fun y ↦ ?_)
  have hK := TauCeti.heatKernel_pos hr y
  have hK2 := TauCeti.heatKernel_pos h2r y
  have hcomp : TauCeti.heatKernel r y ≤ 2 ^ (3 / 2 : ℝ) * TauCeti.heatKernel (2 * r) y := by
    refine (TauCeti.heatKernel_le_mul_heatKernel (s' := 2 * r) hr (by linarith) y).trans ?_
    have hdim : (Module.finrank ℝ Vec3 : ℝ) = 3 := by simp
    rw [hdim]
    refine mul_le_mul_of_nonneg_right ?_ hK2.le
    rw [show 2 * r / r = (2 : ℝ) by field_simp]
  have h1 : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
  have h2 : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
  have hcoef : |‖y‖ ^ 2 / (4 * r ^ 2) - 3 / (2 * r)| ≤
      (1 / (4 * r ^ 2) + 3 / (2 * r)) * (1 + ‖y‖) ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc ‖y‖ ^ 2 / (4 * r ^ 2) + 3 / (2 * r)
        ≤ (1 + ‖y‖) ^ 2 / (4 * r ^ 2) + 3 / (2 * r) * (1 + ‖y‖) ^ 2 :=
          add_le_add (div_le_div_of_nonneg_right h1 (by positivity))
            (le_mul_of_one_le_right (by positivity) h2)
      _ = (1 / (4 * r ^ 2) + 3 / (2 * r)) * (1 + ‖y‖) ^ 2 := by ring
  rw [TauCeti.laplacian_heatKernel, show (Module.finrank ℝ Vec3 : ℝ) = 3 by simp,
    Real.norm_eq_abs, abs_mul, abs_of_pos hK]
  calc |‖y‖ ^ 2 / (4 * r ^ 2) - 3 / (2 * r)| * TauCeti.heatKernel r y
      ≤ (1 / (4 * r ^ 2) + 3 / (2 * r)) * (1 + ‖y‖) ^ 2 *
          (2 ^ (3 / 2 : ℝ) * TauCeti.heatKernel (2 * r) y) :=
        mul_le_mul hcoef hcomp hK.le (by positivity)
    _ = (1 / (4 * r ^ 2) + 3 / (2 * r)) * 2 ^ (3 / 2 : ℝ) *
          ((1 + ‖y‖) ^ 2 * TauCeti.heatKernel (2 * r) y) := by ring
    _ ≤ (1 / (4 * r ^ 2) + 3 / (2 * r)) * 2 ^ (3 / 2 : ℝ) *
          (C₁ * TauCeti.heatKernel (2 * (2 * r)) y) :=
        mul_le_mul_of_nonneg_left (hC₁ y) (by positivity)
    _ = A * TauCeti.heatKernel (4 * r) y := by
        rw [show 2 * (2 * r) = 4 * r by ring]; dsimp [A]; ring

private lemma eq_zero_of_convolution_heatKernel_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne : p ≠ (∞ : ℝ≥0∞)) {h : Vec3 → ℝ} (hh : MemLp h p (volume : Measure Vec3))
    (hall : ∀ {r : ℝ}, 0 < r → ∀ x : Vec3, (TauCeti.heatKernel r ⋆ h) x = 0) :
    h =ᵐ[volume] 0 := by
  have hconv0 : ∀ r : ℝ, 0 < r →
      TauCeti.convolutionLp hp_ne (TauCeti.heatKernel r) volume (hh.toLp h) = 0 := fun r hr ↦ by
    apply Lp.ext
    refine (TauCeti.convolutionLp_ae_eq_convolution hp_ne
      (TauCeti.integrable_heatKernel hr) hh).trans ?_
    filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure Vec3)] with x hx0
    rw [hall hr x, hx0]; rfl
  have htend := TauCeti.tendsto_convolutionLp_heatKernel hp_ne (hh.toLp h)
  have htend0 : Tendsto (fun r : ℝ ↦
      TauCeti.convolutionLp hp_ne (TauCeti.heatKernel r) volume (hh.toLp h)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ (hconv0 r hr).symm)
  have hLp0 : hh.toLp h = 0 := tendsto_nhds_unique htend htend0
  refine hh.coeFn_toLp.symm.trans ?_
  rw [hLp0]
  exact Lp.coeFn_zero ℝ p volume

private lemma integral_mul_laplacian_heatKernel_eq_zero_of_seq {h : Vec3 → ℝ}
    (hh : MemLp h (ENNReal.ofReal (3 / 2 : ℝ)) (volume : Measure Vec3))
    {C : ℝ} {χ : ℕ → Vec3 → ℝ}
    (hχ_cd : ∀ N : ℕ, ContDiff ℝ ∞ (χ N))
    (hχ_1 : ∀ (N : ℕ) (y : Vec3), ‖y‖ < (N : ℝ) + 1 → χ N =ᶠ[𝓝 y] fun _ ↦ 1)
    (hχ_grad : ∀ (N : ℕ) (y : Vec3), ‖fderiv ℝ (χ N) y‖ ≤ C / ((N : ℝ) + 1))
    (hχ_Δ : ∀ (N : ℕ) (y : Vec3), ‖Δ (χ N) y‖ ≤ C / ((N : ℝ) + 1) ^ 2)
    (hχ_01 : ∀ (N : ℕ) (y : Vec3), χ N y ∈ Icc (0 : ℝ) 1)
    (x₀ : Vec3) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ N : ℕ,
      ∫ y : Vec3, h y * Δ (fun y ↦ χ N y * TauCeti.heatKernel r (x₀ - y)) y = 0) :
    ∫ y : Vec3, h y * Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y) = 0 := by
  let C' : ℝ := max C 0
  let Φ : Vec3 → ℝ := fun y ↦ TauCeti.heatKernel r (x₀ - y)
  have hΦ_eq : Φ = fun y ↦ TauCeti.heatKernel r (y - x₀) := funext fun y ↦ by
    dsimp [Φ]; rw [← TauCeti.heatKernel_neg, neg_sub]
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    (TauCeti.contDiff_heatKernel (E := Vec3) r).comp (contDiff_const.sub contDiff_id)
  have hΦ_mem : MemLp Φ 3 (volume : Measure Vec3) := by
    rw [hΦ_eq]
    exact (TauCeti.memLp_heatKernel hr).comp_measurePreserving
      (measurePreserving_sub_right volume x₀)
  have hDΦ_mem : MemLp (fun y ↦ ‖fderiv ℝ Φ y‖) 3 (volume : Measure Vec3) := by
    have hfd : ∀ y, fderiv ℝ Φ y = -(fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y)) :=
      fun y ↦ by
        have hsub : HasFDerivAt (fun z : Vec3 ↦ x₀ - z) (-ContinuousLinearMap.id ℝ Vec3) y :=
          (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x₀
        have h1 : HasFDerivAt Φ
            ((fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y)).comp
              (-(ContinuousLinearMap.id ℝ Vec3))) y :=
          ((TauCeti.contDiff_heatKernel r (k := ∞)).differentiable (by simp)
            (x₀ - y)).hasFDerivAt.comp y hsub
        simpa using h1.fderiv
    have heq : (fun y ↦ ‖fderiv ℝ Φ y‖) =
        fun y ↦ ‖fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) (y - x₀)‖ := funext fun y ↦ by
      rw [hfd y, norm_neg]
      have hd := (TauCeti.contDiff_heatKernel (E := Vec3) r (k := ∞)).differentiable (by simp)
      have hcomp := (hd (-(x₀ - y))).hasFDerivAt.comp (x₀ - y) ((hasFDerivAt_id (x₀ - y)).neg)
      have hKneg : (fun z : Vec3 ↦ TauCeti.heatKernel r (-z)) = TauCeti.heatKernel r :=
        funext (TauCeti.heatKernel_neg r)
      have hfdneg : fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) (-(y - x₀)) =
          -(fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) (y - x₀)) := by
        have hcomp_eq : fderiv ℝ (fun z : Vec3 ↦ TauCeti.heatKernel r (-z)) (x₀ - y) =
            (fderiv ℝ (TauCeti.heatKernel r : Vec3 → ℝ) (-(x₀ - y))).comp
              (-ContinuousLinearMap.id ℝ Vec3) := hcomp.fderiv
        rw [hKneg, neg_sub] at hcomp_eq
        simpa [neg_sub] using hcomp_eq
      rw [← neg_sub y x₀, hfdneg, norm_neg]
    rw [heq]
    exact (memLp_fderiv_heatKernel_three hr).comp_measurePreserving
      (measurePreserving_sub_right volume x₀)
  have hΔΦ_eq : ∀ y, Δ Φ y = Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y) := fun y ↦ by
    rw [hΦ_eq]
    have htr :=
      congrFun (TauCeti.laplacian_comp_add_right (TauCeti.heatKernel r : Vec3 → ℝ) (-x₀)) y
    rw [← sub_eq_add_neg] at htr
    refine htr.trans ?_
    rw [TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel,
      ← TauCeti.heatKernel_neg r (x₀ - y), neg_sub, norm_sub_rev]
  have hΔΦ_mem : MemLp (Δ Φ) 3 (volume : Measure Vec3) := by
    have hbase : MemLp (fun y ↦ Δ (TauCeti.heatKernel r : Vec3 → ℝ) (y - x₀)) 3 volume :=
      (memLp_laplacian_heatKernel_three hr).comp_measurePreserving
        (measurePreserving_sub_right volume x₀)
    refine hbase.ae_eq (Eventually.of_forall fun y ↦ ?_)
    rw [hΔΦ_eq y, TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel,
      ← TauCeti.heatKernel_neg r (x₀ - y), neg_sub, norm_sub_rev]
  have hbound_int : Integrable
      (fun y ↦ |h y| * (|Δ Φ y| + 2 * C' * ‖fderiv ℝ Φ y‖ + C' * |Φ y|)) volume := by
    have hL3 : MemLp (fun y ↦ |Δ Φ y| + 2 * C' * ‖fderiv ℝ Φ y‖ + C' * |Φ y|) 3 volume :=
      ((hΔΦ_mem.abs.add (hDΦ_mem.const_mul (2 * C'))).add (hΦ_mem.abs.const_mul C'))
    exact integrable_mul_three_halves_three hh.abs hL3
  have hconv : Tendsto (fun N : ℕ ↦ ∫ y : Vec3, h y * Δ (fun y ↦ χ N y * Φ y) y)
      atTop (𝓝 (∫ y : Vec3, h y * Δ Φ y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ |h y| * (|Δ Φ y| + 2 * C' * ‖fderiv ℝ Φ y‖ + C' * |Φ y|))
      (fun N ↦ ?_) hbound_int ?_ ?_
    · have hprod_cd : ContDiff ℝ ∞ (fun y ↦ χ N y * Φ y) := (hχ_cd N).mul hΦ_cd
      exact hh.aestronglyMeasurable.mul
        ((hprod_cd.of_le (by simp)).continuous_laplacian.aestronglyMeasurable)
    · intro N
      filter_upwards with y
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hleib_y := (((hχ_cd N).of_le (by simp)).contDiffAt (x := y)).laplacian_fun_mul
        ((hΦ_cd.of_le (by simp)).contDiffAt (x := y))
      have hχy : |χ N y| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_01 N y).1], (hχ_01 N y).2⟩
      have hgN : ‖∇ (χ N) y‖ ≤ C' := by
        rw [gradient, LinearIsometryEquiv.norm_map]
        exact (hχ_grad N y).trans ((div_le_div_of_nonneg_right (le_max_left C 0)
          (by linarith)).trans (div_le_self (le_max_right C 0) hN1))
      have hgΦ : ‖∇ Φ y‖ = ‖fderiv ℝ Φ y‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      have hΔN : |Δ (χ N) y| ≤ C' := by
        rw [← Real.norm_eq_abs]
        have hsq : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
        exact (hχ_Δ N y).trans ((div_le_div_of_nonneg_right (le_max_left C 0)
          (by positivity)).trans (div_le_self (le_max_right C 0) hsq))
      rw [Real.norm_eq_abs, abs_mul, hleib_y, mul_comm (Φ y) (Δ (χ N) y)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |χ N y * Δ Φ y + 2 * ⟪∇ (χ N) y, ∇ Φ y⟫ + Δ (χ N) y * Φ y|
          ≤ |χ N y * Δ Φ y + 2 * ⟪∇ (χ N) y, ∇ Φ y⟫| + |Δ (χ N) y * Φ y| := abs_add_le _ _
        _ ≤ (|χ N y * Δ Φ y| + |2 * ⟪∇ (χ N) y, ∇ Φ y⟫|) + |Δ (χ N) y * Φ y| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (1 * |Δ Φ y| + 2 * (‖∇ (χ N) y‖ * ‖∇ Φ y‖)) + C' * |Φ y| := by
            rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_right hχy (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)))
              (mul_le_mul_of_nonneg_right hΔN (abs_nonneg _))
        _ ≤ |Δ Φ y| + 2 * (C' * ‖fderiv ℝ Φ y‖) + C' * |Φ y| := by
            rw [one_mul, hgΦ]
            gcongr
        _ = |Δ Φ y| + 2 * C' * ‖fderiv ℝ Φ y‖ + C' * |Φ y| := by ring
    · filter_upwards with y
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖y‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun N hN ↦ ?_)
      have hyN : ‖y‖ < (N : ℝ) + 1 :=
        hN₀.trans_le (le_add_of_le_of_nonneg (Nat.cast_le.mpr hN) zero_le_one)
      have hev : (fun z ↦ χ N z * Φ z) =ᶠ[𝓝 y] Φ :=
        (hχ_1 N y hyN).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz, one_mul]
      dsimp only
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
  have heq0 : ∫ y : Vec3, h y * Δ Φ y = 0 :=
    tendsto_nhds_unique (hconv.congr' (Eventually.of_forall fun N ↦ hzero N))
      tendsto_const_nhds
  simpa only [hΔΦ_eq] using heq0

/-- **Heat Liouville Uniqueness in $L^{3/2}(\mathbb{R}^3)$.** -/
theorem ae_eq_zero_of_integral_mul_laplacian_cutoff_heatKernel_eq_zero {h : Vec3 → ℝ}
    (hh : MemLp h (ENNReal.ofReal (3 / 2 : ℝ)) (volume : Measure Vec3))
    {C : ℝ} {χ : ℕ → Vec3 → ℝ}
    (hχ_cd : ∀ N : ℕ, ContDiff ℝ ∞ (χ N))
    (hχ_1 : ∀ (N : ℕ) (y : Vec3), ‖y‖ < (N : ℝ) + 1 → χ N =ᶠ[𝓝 y] fun _ ↦ 1)
    (hχ_grad : ∀ (N : ℕ) (y : Vec3), ‖fderiv ℝ (χ N) y‖ ≤ C / ((N : ℝ) + 1))
    (hχ_Δ : ∀ (N : ℕ) (y : Vec3), ‖Δ (χ N) y‖ ≤ C / ((N : ℝ) + 1) ^ 2)
    (hχ_01 : ∀ (N : ℕ) (y : Vec3), χ N y ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ (q : Fin 3 → ℚ) (r : ℚ), 0 < r → ∀ N : ℕ,
      ∫ y : Vec3, h y * Δ (fun y ↦ χ N y * TauCeti.heatKernel (r : ℝ) (ratVec3 q - y)) y = 0) :
    h =ᵐ[volume] 0 := by
  have hrat_eq : ∀ (q : Fin 3 → ℚ) {r : ℝ}, 0 < r →
      (TauCeti.heatKernel r ⋆ h) (ratVec3 q) = 0 := by
    intro q r₀ hr₀
    let x₀ := ratVec3 q
    let F : ℝ → ℝ := fun r ↦ ∫ y : Vec3, TauCeti.heatKernel r (x₀ - y) * h y
    have hdom_ball : ∀ r : ℝ, 0 < r → ∃ A : ℝ, 0 ≤ A ∧
        (∀ s ∈ ball r (r / 2), ∀ y : Vec3,
          |Δ (TauCeti.heatKernel s : Vec3 → ℝ) (x₀ - y)| ≤
            A * TauCeti.heatKernel (4 * r) (x₀ - y)) ∧
        Integrable (fun y : Vec3 ↦ A * TauCeti.heatKernel (4 * r) (x₀ - y) * |h y|) volume := by
      intro r hr
      have h2t : 0 < 2 * r := by positivity
      obtain ⟨C₁, hC₁0, hC₁⟩ :=
        TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := Vec3) h2t 2
      let A : ℝ := (1 / r ^ 2 + 3 / r) * 4 ^ (3 / 2 : ℝ) * C₁
      have hA : 0 ≤ A := by positivity
      refine ⟨A, hA, fun s hs y ↦ ?_, ?_⟩
      · rw [mem_ball, Real.dist_eq, abs_lt] at hs
        have hs1 : r / 2 < s := by linarith [hs.1]
        have hs2 : s ≤ 2 * r := by linarith [hs.2]
        have hspos : 0 < s := by linarith
        have hK := TauCeti.heatKernel_pos hspos (x₀ - y)
        have hcomp : TauCeti.heatKernel s (x₀ - y) ≤
            4 ^ (3 / 2 : ℝ) * TauCeti.heatKernel (2 * r) (x₀ - y) := by
          refine (TauCeti.heatKernel_le_mul_heatKernel hspos hs2 (x₀ - y)).trans ?_
          have hdim : (Module.finrank ℝ Vec3 : ℝ) = 3 := by simp
          rw [hdim]
          refine mul_le_mul_of_nonneg_right ?_ (TauCeti.heatKernel_pos h2t _).le
          exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hspos).2 (by linarith))
            (by positivity)
        have h1 : ‖x₀ - y‖ ^ 2 / (4 * s ^ 2) ≤ ‖x₀ - y‖ ^ 2 / r ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
        have h2 : 3 / (2 * s) ≤ 3 / r := div_le_div_of_nonneg_left (by positivity) hr (by linarith)
        have h3 : ‖x₀ - y‖ ^ 2 ≤ (1 + ‖x₀ - y‖) ^ 2 := by nlinarith [norm_nonneg (x₀ - y)]
        have h4 : 1 ≤ (1 + ‖x₀ - y‖) ^ 2 := by nlinarith [norm_nonneg (x₀ - y)]
        have hcoef : |‖x₀ - y‖ ^ 2 / (4 * s ^ 2) - 3 / (2 * s)| ≤
            (1 / r ^ 2 + 3 / r) * (1 + ‖x₀ - y‖) ^ 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          calc ‖x₀ - y‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)
              ≤ ‖x₀ - y‖ ^ 2 / r ^ 2 + 3 / r := add_le_add h1 h2
            _ ≤ (1 + ‖x₀ - y‖) ^ 2 / r ^ 2 + 3 / r * (1 + ‖x₀ - y‖) ^ 2 :=
                add_le_add (div_le_div_of_nonneg_right h3 (by positivity))
                  (le_mul_of_one_le_right (by positivity) h4)
            _ = (1 / r ^ 2 + 3 / r) * (1 + ‖x₀ - y‖) ^ 2 := by ring
        rw [TauCeti.laplacian_heatKernel, show (Module.finrank ℝ Vec3 : ℝ) = 3 by simp,
          abs_mul, abs_of_pos hK]
        calc |‖x₀ - y‖ ^ 2 / (4 * s ^ 2) - 3 / (2 * s)| * TauCeti.heatKernel s (x₀ - y)
            ≤ (1 / r ^ 2 + 3 / r) * (1 + ‖x₀ - y‖) ^ 2 *
                (4 ^ (3 / 2 : ℝ) * TauCeti.heatKernel (2 * r) (x₀ - y)) :=
              mul_le_mul hcoef hcomp hK.le (by positivity)
          _ = (1 / r ^ 2 + 3 / r) * 4 ^ (3 / 2 : ℝ) *
                ((1 + ‖x₀ - y‖) ^ 2 * TauCeti.heatKernel (2 * r) (x₀ - y)) := by ring
          _ ≤ (1 / r ^ 2 + 3 / r) * 4 ^ (3 / 2 : ℝ) *
                (C₁ * TauCeti.heatKernel (2 * (2 * r)) (x₀ - y)) :=
              mul_le_mul_of_nonneg_left (hC₁ (x₀ - y)) (by positivity)
          _ = A * TauCeti.heatKernel (4 * r) (x₀ - y) := by
              rw [show 2 * (2 * r) = 4 * r by ring]; ring
      · have hK4_mem : MemLp (fun y : Vec3 ↦ A * TauCeti.heatKernel (4 * r) (x₀ - y)) 3 volume := by
          have hcomp : (fun y : Vec3 ↦ A * TauCeti.heatKernel (4 * r) (x₀ - y)) =
              fun y ↦ A * TauCeti.heatKernel (4 * r) (y - x₀) := funext fun y ↦ by
            rw [← TauCeti.heatKernel_neg, neg_sub]
          rw [hcomp]
          exact ((TauCeti.memLp_heatKernel (by positivity)).comp_measurePreserving
            (measurePreserving_sub_right volume x₀)).const_mul A
        exact (integrable_mul_three_halves_three hh.abs hK4_mem).congr
          (Eventually.of_forall fun y ↦ by simp only [Pi.abs_apply]; ring)
    have hderiv_F : ∀ r : ℝ, 0 < r →
        HasDerivAt F (∫ y : Vec3, Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y) * h y) r := by
      intro r hr
      obtain ⟨A, -, hbound_dom, hbound_int⟩ := hdom_ball r hr
      have hΔ_mem : MemLp (fun y : Vec3 ↦ Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y))
          3 volume := by
        have hcomp : (fun y : Vec3 ↦ Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y)) =
            fun y ↦ Δ (TauCeti.heatKernel r : Vec3 → ℝ) (y - x₀) := funext fun y ↦ by
          rw [TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel,
            ← TauCeti.heatKernel_neg r (x₀ - y), neg_sub, norm_sub_rev]
        rw [hcomp]
        exact (memLp_laplacian_heatKernel_three hr).comp_measurePreserving
          (measurePreserving_sub_right volume x₀)
      have hKs_int : Integrable (fun y : Vec3 ↦ TauCeti.heatKernel r (x₀ - y) * h y) volume := by
        have hcomp : (fun y : Vec3 ↦ TauCeti.heatKernel r (x₀ - y)) =
            fun y ↦ TauCeti.heatKernel r (y - x₀) := funext fun y ↦ by
          rw [← TauCeti.heatKernel_neg, neg_sub]
        have hmem : MemLp (fun y : Vec3 ↦ TauCeti.heatKernel r (x₀ - y)) 3 volume := by
          rw [hcomp]
          exact (TauCeti.memLp_heatKernel hr).comp_measurePreserving
            (measurePreserving_sub_right volume x₀)
        exact (integrable_mul_three_halves_three hh hmem).congr
          (Eventually.of_forall fun y ↦ by dsimp only; ring)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds r (half_pos hr))
        (F' := fun s y ↦ Δ (TauCeti.heatKernel s : Vec3 → ℝ) (x₀ - y) * h y)
        (bound := fun y ↦ A * TauCeti.heatKernel (4 * r) (x₀ - y) * |h y|)
        (Filter.Eventually.of_forall fun s ↦
          (((TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hh.aestronglyMeasurable))
        hKs_int
        (hΔ_mem.aestronglyMeasurable.mul hh.aestronglyMeasurable)
        ?_ hbound_int ?_).2
      · filter_upwards with y s hs
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound_dom s hs y) (abs_nonneg _)
      · filter_upwards with y s hs
        rw [mem_ball, Real.dist_eq, abs_lt] at hs
        exact (TauCeti.hasDerivAt_heatKernel (by linarith [hs.1]) (x₀ - y)).mul_const (h y)
    have hcont_deriv : ContinuousOn
        (fun r : ℝ ↦ ∫ y : Vec3, h y * Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y)) (Ioi 0) := by
      intro r hr
      have hr0 : 0 < r := hr
      obtain ⟨A, -, hbound_dom, hbound_int⟩ := hdom_ball r hr0
      refine (continuousAt_of_dominated (F := fun s y ↦
          h y * Δ (TauCeti.heatKernel s : Vec3 → ℝ) (x₀ - y))
        (bound := fun y ↦ A * TauCeti.heatKernel (4 * r) (x₀ - y) * |h y|) ?_ ?_
        hbound_int ?_).continuousWithinAt
      · refine Filter.Eventually.of_forall fun s ↦ ?_
        have hΔs_cont :
            Continuous (fun y : Vec3 ↦ Δ (TauCeti.heatKernel s : Vec3 → ℝ) (x₀ - y)) := by
          have heq : (fun y : Vec3 ↦ Δ (TauCeti.heatKernel s : Vec3 → ℝ) (x₀ - y)) =
              fun y ↦ (‖x₀ - y‖ ^ 2 / (4 * s ^ 2) - 3 / (2 * s)) *
                TauCeti.heatKernel s (x₀ - y) := funext fun y ↦ by
            rw [TauCeti.laplacian_heatKernel, show (Module.finrank ℝ Vec3 : ℝ) = 3 by simp]
          rw [heq]
          exact (((continuous_const.sub continuous_id).norm.pow 2 |>.div_const _).sub
            continuous_const).mul ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp
              (continuous_const.sub continuous_id))
        exact hh.aestronglyMeasurable.mul hΔs_cont.aestronglyMeasurable
      · filter_upwards [ball_mem_nhds r (half_pos hr0)] with s hs
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, mul_comm |h y|]
        exact mul_le_mul_of_nonneg_right (hbound_dom s hs y) (abs_nonneg _)
      · filter_upwards with y
        refine ContinuousAt.mul continuousAt_const ?_
        have heq : (fun s : ℝ ↦ Δ (TauCeti.heatKernel s : Vec3 → ℝ) (x₀ - y)) =ᶠ[𝓝 r]
            fun s ↦ (‖x₀ - y‖ ^ 2 / (4 * s ^ 2) - 3 / (2 * s)) *
              TauCeti.heatKernel s (x₀ - y) :=
          Filter.Eventually.of_forall fun s ↦ by
            dsimp only
            rw [TauCeti.laplacian_heatKernel, show (Module.finrank ℝ Vec3 : ℝ) = 3 by simp]
        rw [continuousAt_congr heq]
        refine ContinuousAt.mul ?_ ?_
        · refine ContinuousAt.sub ?_ ?_
          · exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
              (by positivity)
          · exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
        · have heqK : (fun s : ℝ ↦ TauCeti.heatKernel s (x₀ - y)) =
              fun s ↦ (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖x₀ - y‖ ^ 2 / (4 * s)) :=
            funext fun s ↦ by
              rw [TauCeti.heatKernel_apply, show (Module.finrank ℝ Vec3 : ℝ) = 3 by simp]
          rw [heqK]
          refine ContinuousAt.mul ?_ (ContinuousAt.rexp ?_)
          · exact (continuousAt_const.mul continuousAt_id).rpow continuousAt_const
              (Or.inl (mul_pos (by positivity) hr0).ne')
          · exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
    have hrat_zero : ∀ r : ℚ, 0 < r →
        ∫ y : Vec3, h y * Δ (TauCeti.heatKernel (r : ℝ) : Vec3 → ℝ) (x₀ - y) = 0 :=
      fun r hr_rat ↦ integral_mul_laplacian_heatKernel_eq_zero_of_seq hh hχ_cd hχ_1 hχ_grad
        hχ_Δ hχ_01 x₀ (Rat.cast_pos.mpr hr_rat) (hzero q r hr_rat)
    have hderiv_zero : ∀ r ∈ Ioi (0 : ℝ), deriv F r = 0 := fun r hr ↦ by
      have hr0 : 0 < r := hr
      rw [(hderiv_F r hr0).deriv]
      have heq_swap : ∫ y : Vec3, Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y) * h y =
          ∫ y : Vec3, h y * Δ (TauCeti.heatKernel r : Vec3 → ℝ) (x₀ - y) :=
        integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [heq_swap]
      set g : ℝ → ℝ := fun s ↦ ∫ y : Vec3, h y * Δ (TauCeti.heatKernel s : Vec3 → ℝ) (x₀ - y)
      by_contra hne
      have hpos : 0 < |g r| := abs_pos.mpr hne
      obtain ⟨δ, hδ, hδ_ball⟩ := (Metric.continuousOn_iff.mp hcont_deriv) r hr0 (|g r| / 2)
        (half_pos hpos)
      have hlo : max (r / 2) (r - δ / 2) < r + δ / 2 := max_lt (by linarith) (by linarith)
      obtain ⟨q₀, hq1, hq2⟩ := exists_rat_btwn hlo
      have hq_pos_r : (0 : ℝ) < (q₀ : ℝ) := lt_of_lt_of_le (by positivity) (le_of_lt
        ((le_max_left _ _).trans_lt hq1))
      have hq_pos : 0 < q₀ := Rat.cast_pos.mp hq_pos_r
      have hq_dist : dist (q₀ : ℝ) r < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right (r / 2) (r - δ / 2)).trans_lt hq1], by linarith⟩
      have hdiff := hδ_ball (q₀ : ℝ) hq_pos_r hq_dist
      dsimp only [g] at hdiff
      rw [hrat_zero q₀ hq_pos, Real.dist_eq, zero_sub, abs_neg] at hdiff
      linarith
    have hF_const : F r₀ = F 1 := by
      have hdiff : DifferentiableOn ℝ F (Ioi 0) := fun r hr ↦
        (hderiv_F r hr).differentiableAt.differentiableWithinAt
      exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hdiff hderiv_zero
        hr₀ zero_lt_one
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      let E₁ : ℝ := (∫ y : Vec3, |h y| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
      have hF_le : ∀ r : ℝ, 0 < r →
          ‖F r‖ ≤ E₁ * ((4 * Real.pi * r) ^ (-((3 : ℝ) / 2) * (1 - 1 / 3))) := fun r hr ↦ by
        have hcomp : (fun y : Vec3 ↦ TauCeti.heatKernel r (x₀ - y)) =
            fun y ↦ TauCeti.heatKernel r (y - x₀) := funext fun y ↦ by
          rw [← TauCeti.heatKernel_neg, neg_sub]
        have hmemK : MemLp (fun y : Vec3 ↦ TauCeti.heatKernel r (x₀ - y))
            (ENNReal.ofReal 3) volume := by
          rw [hcomp, ENNReal.ofReal_ofNat]
          exact (TauCeti.memLp_heatKernel hr).comp_measurePreserving
            (measurePreserving_sub_right volume x₀)
        have hle := integral_mul_norm_le_Lp_mul_Lq hpq hh hmemK
        have hF_abs : ‖F r‖ ≤ ∫ y : Vec3, ‖h y‖ * ‖TauCeti.heatKernel r (x₀ - y)‖ := by
          rw [Real.norm_eq_abs]
          refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
          filter_upwards with y
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        have hK_pow : (∫ y : Vec3, ‖TauCeti.heatKernel r (x₀ - y)‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
            (4 * Real.pi * r) ^ (-((3 : ℝ) / 2) * (1 - 1 / 3)) := by
          have hL3 := TauCeti.eLpNorm_heatKernel_le (E := Vec3) hr
            (by norm_num : (1 : ℝ≥0∞) ≤ 3)
          rw [show (Module.finrank ℝ Vec3 : ℝ) = 3 by simp,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
              (TauCeti.contDiff_heatKernel (k := 0) r).continuous.aestronglyMeasurable] at hL3
          have htoReal : (3 : ℝ≥0∞).toReal = 3 := by norm_num
          rw [htoReal] at hL3
          have hcomp_norm : (fun y : Vec3 ↦ ‖TauCeti.heatKernel r (x₀ - y)‖ ^ (3 : ℝ)) =
              fun y ↦ ‖TauCeti.heatKernel r (y - x₀)‖ ^ (3 : ℝ) := funext fun y ↦ by
            rw [← TauCeti.heatKernel_neg, neg_sub]
          have hnorm3 : (∫ y : Vec3, ‖TauCeti.heatKernel r (x₀ - y)‖ ^ (3 : ℝ)) =
              ∫ y : Vec3, ‖TauCeti.heatKernel r y‖ ^ (3 : ℝ) := by
            rw [hcomp_norm]
            exact integral_sub_right_eq_self (fun y : Vec3 ↦ ‖TauCeti.heatKernel r y‖ ^ (3 : ℝ)) x₀
          rw [hnorm3]
          have hK_int3 : Integrable (fun y : Vec3 ↦ ‖TauCeti.heatKernel r y‖ ^ (3 : ℝ)) volume := by
            simpa [htoReal] using (TauCeti.memLp_heatKernel (q := 3) hr).integrable_norm_rpow
              (by norm_num) (by norm_num)
          have hcast : (fun y : Vec3 ↦ ‖TauCeti.heatKernel r y‖ₑ ^ (3 : ℝ)) =
              fun y ↦ ENNReal.ofReal (‖TauCeti.heatKernel r y‖ ^ (3 : ℝ)) := by
            ext y
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          rw [hcast, ← ofReal_integral_eq_lintegral_ofReal hK_int3
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hL3
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa [neg_div] using hL3)
        have hnorm_h : (∫ y : Vec3, ‖h y‖ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) = E₁ := by
          dsimp [E₁]; norm_num
        refine hF_abs.trans (hle.trans ?_)
        rw [hnorm_h]
        exact mul_le_mul_of_nonneg_left hK_pow (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      have htend0 : Tendsto (fun r : ℝ ↦ E₁ * (4 * Real.pi * r) ^ (-((3 : ℝ) / 2) * (1 - 1 / 3)))
          atTop (𝓝 0) := by
        have hneg : -((3 : ℝ) / 2) * (1 - 1 / 3) = -1 := by norm_num
        simp_rw [hneg]
        rw [show (0 : ℝ) = E₁ * 0 by ring]
        refine tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop zero_lt_one).comp ?_)
        exact tendsto_id.const_mul_atTop (by positivity)
      exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono hF_le) htend0
    have hF_at_1 : F 1 = 0 := by
      have hconst' : Tendsto F atTop (𝓝 (F 1)) :=
        tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ by
          have hdiff : DifferentiableOn ℝ F (Ioi 0) := fun s hs ↦
            (hderiv_F s hs).differentiableAt.differentiableWithinAt
          exact (isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hdiff
            hderiv_zero hr zero_lt_one).symm)
      exact tendsto_nhds_unique hconst' hF_lim
    have hF_r₀ : F r₀ = 0 := hF_const.trans hF_at_1
    rw [convolution_def]
    have hsub_eq : (∫ t : Vec3, ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel r₀ t)
          (h (x₀ - t))) = F r₀ := by
      change (∫ t : Vec3, TauCeti.heatKernel r₀ t * h (x₀ - t)) =
        ∫ y : Vec3, TauCeti.heatKernel r₀ (x₀ - y) * h y
      have hswap : (∫ y : Vec3, TauCeti.heatKernel r₀ (x₀ - y) * h y) =
          ∫ t : Vec3, TauCeti.heatKernel r₀ (x₀ - (x₀ - t)) * h (x₀ - t) :=
        (integral_sub_left_eq_self (fun y : Vec3 ↦ TauCeti.heatKernel r₀ (x₀ - y) * h y)
          volume x₀).symm
      rw [hswap]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp
    exact hsub_eq.trans hF_r₀
  have hall_eq : ∀ {r : ℝ}, 0 < r → ∀ x : Vec3, (TauCeti.heatKernel r ⋆ h) x = 0 := by
    intro r hr x
    have hcont : Continuous (TauCeti.heatKernel r ⋆ h) := by
      have heq_conv : (TauCeti.heatKernel r ⋆ h) =
          fun z : Vec3 ↦ ∫ w : Vec3, TauCeti.heatKernel r (z - w) * h w :=
        funext fun z ↦ by
          rw [convolution_def]
          have hswap : (∫ w : Vec3, TauCeti.heatKernel r (z - w) * h w) =
              ∫ t : Vec3, TauCeti.heatKernel r (z - (z - t)) * h (z - t) :=
            (integral_sub_left_eq_self (fun w : Vec3 ↦ TauCeti.heatKernel r (z - w) * h w)
              volume z).symm
          rw [hswap]
          exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp)
      rw [heq_conv, continuous_iff_continuousAt]
      intro y
      let C : ℝ := 2 ^ (3 / 2 : ℝ) * Real.exp (1 / (2 * r))
      have hC0 : 0 ≤ C := by positivity
      have hK2_int : Integrable (fun w : Vec3 ↦ C * TauCeti.heatKernel (2 * r) (y - w) * |h w|)
          volume := by
        have hcomp : (fun w : Vec3 ↦ C * TauCeti.heatKernel (2 * r) (y - w)) =
            fun w ↦ C * TauCeti.heatKernel (2 * r) (w - y) := funext fun w ↦ by
          rw [← TauCeti.heatKernel_neg, neg_sub]
        have hK2_mem : MemLp (fun w : Vec3 ↦ C * TauCeti.heatKernel (2 * r) (y - w)) 3 volume := by
          rw [hcomp]
          exact ((TauCeti.memLp_heatKernel (by positivity)).comp_measurePreserving
            (measurePreserving_sub_right volume y)).const_mul C
        exact (integrable_mul_three_halves_three hh.abs hK2_mem).congr
          (Eventually.of_forall fun w ↦ by simp only [Pi.abs_apply]; ring)
      refine continuousAt_of_dominated (F := fun z w ↦ TauCeti.heatKernel r (z - w) * h w)
        (bound := fun w ↦ C * TauCeti.heatKernel (2 * r) (y - w) * |h w|) ?_ ?_ hK2_int ?_
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        have hKz_mem : MemLp (fun w : Vec3 ↦ TauCeti.heatKernel r (z - w)) 3 volume := by
          have hcomp : (fun w : Vec3 ↦ TauCeti.heatKernel r (z - w)) =
              fun w ↦ TauCeti.heatKernel r (w - z) := funext fun w ↦ by
            rw [← TauCeti.heatKernel_neg, neg_sub]
          rw [hcomp]
          exact (TauCeti.memLp_heatKernel hr).comp_measurePreserving
            (measurePreserving_sub_right volume z)
        exact ((integrable_mul_three_halves_three hh hKz_mem).congr
          (Eventually.of_forall fun w ↦ by dsimp only; ring)).aestronglyMeasurable
      · filter_upwards [ball_mem_nhds y zero_lt_one] with z hz
        filter_upwards with w
        rw [mem_ball, dist_eq_norm] at hz
        have hsq : ‖y - w‖ ^ 2 ≤ 2 * ‖z - w‖ ^ 2 + 2 := by
          have htri : ‖y - w‖ ≤ ‖z - y‖ + ‖z - w‖ := by
            calc ‖y - w‖ = ‖(y - z) + (z - w)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖y - z‖ + ‖z - w‖ := norm_add_le _ _
              _ = ‖z - y‖ + ‖z - w‖ := by rw [norm_sub_rev]
          have h1 : ‖y - w‖ ^ 2 ≤ (‖z - y‖ + ‖z - w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have h2 : ‖z - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - y), hz]
          nlinarith [sq_nonneg (‖z - y‖ - ‖z - w‖)]
        have hexp : Real.exp (-‖z - w‖ ^ 2 / (4 * r)) ≤
            Real.exp (1 / (2 * r)) * Real.exp (-‖y - w‖ ^ 2 / (4 * (2 * r))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hdiv : -‖z - w‖ ^ 2 / (4 * r) ≤
              1 / (2 * r) + -‖y - w‖ ^ 2 / (4 * (2 * r)) := by
            rw [show -‖z - w‖ ^ 2 / (4 * r) = (-2 * ‖z - w‖ ^ 2) / (8 * r) by ring,
              show 1 / (2 * r) + -‖y - w‖ ^ 2 / (4 * (2 * r)) = (4 - ‖y - w‖ ^ 2) / (8 * r)
                by ring]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          exact hdiv
        have hK_le : TauCeti.heatKernel r (z - w) ≤ C * TauCeti.heatKernel (2 * r) (y - w) := by
          rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
            show (Module.finrank ℝ Vec3 : ℝ) = 3 by simp]
          have h2pow : (4 * Real.pi * (2 * r)) ^ (-(3 : ℝ) / 2) =
              (2 : ℝ) ^ (-(3 : ℝ) / 2) * (4 * Real.pi * r) ^ (-(3 : ℝ) / 2) := by
            rw [show 4 * Real.pi * (2 * r) = (2 : ℝ) * (4 * Real.pi * r) by ring]
            exact Real.mul_rpow (by norm_num) (by positivity)
          have hconst : (4 * Real.pi * r) ^ (-(3 : ℝ) / 2) =
              (2 : ℝ) ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * r)) ^ (-(3 : ℝ) / 2) := by
            rw [h2pow, ← mul_assoc, ← Real.rpow_add (by norm_num),
              show (3 / 2 : ℝ) + -(3 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero, one_mul]
          rw [hconst]
          calc (2 : ℝ) ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * r)) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖z - w‖ ^ 2 / (4 * r))
              ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * r)) ^ (-(3 : ℝ) / 2) *
                  (Real.exp (1 / (2 * r)) * Real.exp (-‖y - w‖ ^ 2 / (4 * (2 * r)))) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = C * ((4 * Real.pi * (2 * r)) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-‖y - w‖ ^ 2 / (4 * (2 * r)))) := by dsimp [C]; ring
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hr (z - w))]
        exact mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)
      · filter_upwards with w
        exact (((TauCeti.contDiff_heatKernel (k := 0) r).continuous.comp
          (continuous_id.sub continuous_const)).continuousAt).mul continuousAt_const
    rw [Metric.continuous_iff] at hcont
    by_contra hne
    have hpos : 0 < |(TauCeti.heatKernel r ⋆ h) x| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hδ_ball⟩ := hcont x (|(TauCeti.heatKernel r ⋆ h) x| / 2) (half_pos hpos)
    have hrat_dense : ∀ i : Fin 3, ∃ q : ℚ, |x i - (q : ℝ)| < δ / 3 := fun i ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - δ / 3 < x i + δ / 3 by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hrat_dense
    have hdist : dist (ratVec3 q) x < δ := by
      rw [PiLp.dist_eq_of_L2]
      have hsum : ∑ i : Fin 3, dist (ratVec3 q i) (x i) ^ 2 < (δ / 3) ^ 2 * 3 := by
        calc ∑ i : Fin 3, dist (ratVec3 q i) (x i) ^ 2
            < ∑ _i : Fin 3, (δ / 3) ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              fun i _ ↦ by
                rw [Real.dist_eq, abs_sub_comm, sq_abs]
                have hqi : |x i - ratVec3 q i| < δ / 3 := hq i
                rw [abs_lt] at hqi
                exact sq_lt_sq' (by linarith) (by linarith)
          _ = (δ / 3) ^ 2 * 3 := by simp [Finset.sum_const, Finset.card_univ]; ring
      calc Real.sqrt (∑ i : Fin 3, dist (ratVec3 q i) (x i) ^ 2)
          < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (hsum.trans_le (by nlinarith))
        _ = δ := Real.sqrt_sq hδ.le
    have hdiff := hδ_ball (ratVec3 q) hdist
    rw [hrat_eq q hr, Real.dist_eq, zero_sub, abs_neg] at hdiff
    linarith
  let p : ℝ≥0∞ := ENNReal.ofReal (3 / 2 : ℝ)
  have hp1 : Fact (1 ≤ p) := ⟨by
    dsimp [p]; rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
  exact @eq_zero_of_convolution_heatKernel_eq_zero p hp1 ENNReal.ofReal_ne_top h hh hall_eq

end IncompressibleNavierStokes
