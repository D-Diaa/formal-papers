module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MorreyZero
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Poincare1D
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp Sobolev `p`-Poincaré and First Dirichlet `p`-Eigenvalues on 1D Intervals

This module bridges the 1D Picone/Poincaré inequalities of
`PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Poincare1D` to the Sobolev spaces
`W^{1,p}_0((a, b))` and the variational first Dirichlet $p$-eigenvalue `firstPEigenvalue` on open
intervals in `EuclideanSpace ℝ (Fin 1)`:

1. **General Poincaré-to-eigenvalue lower bound**:
   `PLaplacian.firstPEigenvalue_ge_of_supportsPPoincare` deduces
   $C_P^{-p} \le \lambda_{1,p}(\Omega)$ from any `SupportsPPoincare` constant $C_P > 0$ admitting
   a normalized zero-trace element.
2. **Canonical 1D interval `intervalOpen1D`**: identification with `unitIntervalBallR1` on
   `(-1, 1)`, nonemptiness, boundedness, and embedding of the scaled `Real.sinP` eigenmode into
   `W^{1,p}_0((a, b))`.
3. **Sharp Sobolev `p`-Poincaré and exact eigenvalue**: `supportsPPoincare_intervalOpen1D` with
   sharp constant `(b - a) / eigenPiP p.toReal`, exact evaluation
   `firstPEigenvalue volume (intervalOpen1D a b) p = (eigenPiP p.toReal / (b - a)) ^ p.toReal`
   (including `p = 2` and `unitIntervalBallR1`), sharp `sinP` witness, and non-improvability
   counterexample `not_supportsPPoincare_intervalOpen1D_of_lt`.

## Main declarations

* `PLaplacian.firstPEigenvalue_ge_of_supportsPPoincare`,
  `PLaplacian.intervalOpen1D`, `PLaplacian.intervalOpen1D_def`,
  `PLaplacian.mem_intervalOpen1D_iff`, `PLaplacian.intervalOpen1D_neg_one_one`,
  `PLaplacian.nonempty_intervalOpen1D`, `PLaplacian.isBounded_intervalOpen1D`,
  `PLaplacian.supportsPPoincare_intervalOpen1D`,
  `PLaplacian.exists_sharp_sinP_witness_intervalOpen1D`,
  `PLaplacian.firstPEigenvalue_intervalOpen1D`, `PLaplacian.firstPEigenvalue_intervalOpen1D_two`,
  `PLaplacian.firstPEigenvalue_unitIntervalBallR1`,
  `PLaplacian.not_supportsPPoincare_intervalOpen1D_of_lt`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PLaplacian

section GeneralLowerBound

/-- Any positive $p$-Poincaré constant $C > 0$ on $\Omega$ admitting an $L^p$-normalized
zero-trace element yields the lower eigenvalue bound $C^{-p} \le \lambda_{1,p}(\Omega)$. -/
theorem firstPEigenvalue_ge_of_supportsPPoincare {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {C : ℝ} (hC : 0 < C)
    (hP : SupportsPPoincare m Ω p C)
    (hne : ∃ u : W1p0 m Ω p, eLpNorm (W1p.value (u : W1p m Ω p)) p (m.restrict Ω) = 1) :
    C⁻¹ ^ p.toReal ≤ firstPEigenvalue m Ω p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨u₀, hu₀⟩ := hne
  rw [firstPEigenvalue_def, pqFirstEigenvalue_def]
  refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_
  rintro r ⟨v, hv1, rfl⟩
  have hv_norm1 : ‖W1p.value (v : W1p m Ω p)‖ = 1 := by
    rw [Lp.norm_def, hv1, ENNReal.toReal_one]
  have hv_bound := (supportsPPoincare_iff.mp hP).2 v.property
  rw [hv_norm1] at hv_bound
  have hv_grad_ge : C⁻¹ ≤ ‖W1p.gradient (v : W1p m Ω p)‖ := by
    calc C⁻¹ = C⁻¹ * 1 := (mul_one _).symm
      _ ≤ C⁻¹ * (C * ‖W1p.gradient (v : W1p m Ω p)‖) :=
          mul_le_mul_of_nonneg_left hv_bound (inv_nonneg.mpr hC.le)
      _ = ‖W1p.gradient (v : W1p m Ω p)‖ := inv_mul_cancel_left₀ hC.ne' _
  rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient (v : W1p m Ω p))]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hC.le) hv_grad_ge hpr0.le

end GeneralLowerBound

section IntervalEigenvalue1D

/-- The canonical open interval `(a, b)` in `EuclideanSpace ℝ (Fin 1)`. -/
def intervalOpen1D (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo a b},
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous⟩

/-- Definitional unfolding of `intervalOpen1D a b`. -/
theorem intervalOpen1D_def (a b : ℝ) :
    (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo a b} := by
  rfl

/-- Membership characterization for `intervalOpen1D a b`. -/
@[simp, grind =]
theorem mem_intervalOpen1D_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ intervalOpen1D a b ↔ a < x 0 ∧ x 0 < b :=
  Iff.rfl

/-- `intervalOpen1D (-1) 1` coincides with `unitIntervalBallR1 = Metric.ball 0 1`. -/
theorem intervalOpen1D_neg_one_one : intervalOpen1D (-1) 1 = unitIntervalBallR1 := by
  ext x
  rw [SetLike.mem_coe, mem_intervalOpen1D_iff, unitIntervalBallR1_def, Opens.coe_mk,
    Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_lt]

/-- Nonemptiness of `intervalOpen1D a b` for `a < b`. -/
theorem nonempty_intervalOpen1D {a b : ℝ} (hab : a < b) :
    (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (a + b) / 2),
    by simp only [SetLike.mem_coe, mem_intervalOpen1D_iff]; constructor <;> linarith⟩

/-- Boundedness of `intervalOpen1D a b`. -/
theorem isBounded_intervalOpen1D (a b : ℝ) :
    IsBounded (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max |a| |b|, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_intervalOpen1D_iff] at hx
  have hnorm : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_le]
  constructor
  · linarith [neg_abs_le a, le_max_left |a| |b|]
  · linarith [le_abs_self b, le_max_right |a| |b|]

private def lineToE1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun x := x 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  norm_map' t := by rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma lineToE1_measurePreserving : MeasurePreserving lineToE1 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma setIntegral_intervalOpen1D_eq {a b : ℝ} (hab : a ≤ b)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))), f x =
      ∫ t in a..b, f (lineToE1 t) := by
  have hpre : lineToE1 ⁻¹' (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) = Ioo a b := by
    ext t; rw [Set.mem_preimage, SetLike.mem_coe, mem_intervalOpen1D_iff]; rfl
  have hmp := lineToE1_measurePreserving.setIntegral_preimage_emb
    lineToE1.toHomeomorph.measurableEmbedding f
    (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))
  rw [hpre] at hmp
  rw [← hmp, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma norm_gradient_lineToE1 {g : EuclideanSpace ℝ (Fin 1) → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (lineToE1 t)) :
    ‖∇ g (lineToE1 t)‖ = |deriv (fun s ↦ g (lineToE1 s)) t| := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  have hcomp : fderiv ℝ (fun s ↦ g (lineToE1 s)) t =
      (fderiv ℝ g (lineToE1 t)).comp lineToE1.toContinuousLinearMap :=
    HasFDerivAt.fderiv (hg.hasFDerivAt.comp t lineToE1.toContinuousLinearEquiv.hasFDerivAt)
  have hop : ‖(fderiv ℝ g (lineToE1 t)).comp lineToE1.toContinuousLinearMap‖ =
      ‖fderiv ℝ g (lineToE1 t)‖ :=
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ lineToE1
  rw [← hop, ← hcomp, ← Real.norm_eq_abs, ← norm_deriv_eq_norm_fderiv]

private lemma sinP_mode_contDiff {p a b : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.sinP p (Real.piP p * (x 0 - a) / (b - a))) := by
  have haff : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.piP p * (x 0 - a) / (b - a)) := by
    have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
    have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.piP p * (x 0 - a) * (b - a)⁻¹) :=
      (contDiff_const.mul (h0.sub contDiff_const)).mul contDiff_const
    simpa only [div_eq_mul_inv] using h1
  exact (Real.contDiff_one_sinP hp).comp haff

private lemma sinP_mode_w1p0 {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p,
      W1p.value (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p)
        =ᵐ[volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))]
          (fun x ↦ Real.sinP p.toReal (Real.piP p.toReal * (x 0 - a) / (b - a))) ∧
      W1p.gradient (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p)
        =ᵐ[volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))]
          ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦
            Real.sinP p.toReal (Real.piP p.toReal * (x 0 - a) / (b - a))) := by
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    Real.sinP p.toReal (Real.piP p.toReal * (x 0 - a) / (b - a))
  have hg_cd : ContDiff ℝ 1 g := sinP_mode_contDiff hp_real
  have hK : IsCompact (closure (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    (isBounded_intervalOpen1D a b).isCompact_closure
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := intervalOpen1D a b) (p := p) isOpen_univ hg_cd.contDiffOn hK
    subset_closure (subset_univ _)
  have hv_mem : v ∈ w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (intervalOpen1D a b) p := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top (isBounded_intervalOpen1D a b)
      hg_cd.continuous.continuousOn (fun x hx ↦ ?_) hv
    have hx_cl : x ∈ closure (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) := hx.1
    have hx_not : x ∉ (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) := by
      simpa only [(intervalOpen1D a b).isOpen.interior_eq] using hx.2
    have hx_Icc : x 0 ∈ Icc a b := by
      have hsub : closure (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) ⊆
          {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc a b} := by
        refine closure_minimal (fun y hy ↦ Ioo_subset_Icc_self hy) ?_
        exact isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
      exact hsub hx_cl
    have hcases : x 0 = a ∨ x 0 = b := by
      by_contra hne
      push Not at hne
      exact hx_not ⟨lt_of_le_of_ne hx_Icc.1 (Ne.symm hne.1),
        lt_of_le_of_ne hx_Icc.2 hne.2⟩
    rcases hcases with hxa | hxb
    · dsimp only [g]; rw [hxa, sub_self, mul_zero, zero_div, Real.sinP_zero hp_real]
    · dsimp only [g]; rw [hxb, mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne', Real.sinP_piP hp_real]
  exact ⟨⟨v, hv_mem⟩, hv, hg⟩

/-- **Sharp Sobolev $p$-Poincaré inequality on `(a, b)`**: for $1 < p < \infty$ and $a < b$, the
open interval `intervalOpen1D a b` in `EuclideanSpace ℝ (Fin 1)` supports `SupportsPPoincare`
with the sharp constant `(b - a) / eigenPiP p.toReal`. -/
theorem supportsPPoincare_intervalOpen1D {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    SupportsPPoincare (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p
      ((b - a) / eigenPiP p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hp_real
  have hba : 0 < b - a := sub_pos.mpr hab
  have heig : 0 < eigenPiP p.toReal := eigenPiP_pos hp_real
  set C : ℝ := (b - a) / eigenPiP p.toReal
  rw [supportsPPoincare_iff]
  refine ⟨div_nonneg hba.le heig.le, ?_⟩
  have hclosedL : IsClosed {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (intervalOpen1D a b) p | ‖W1p.valueL v‖ ≤ C * ‖W1p.gradientL v‖} :=
    isClosed_le (W1p.valueL (mu := volume) (Omega := intervalOpen1D a b) (p := p)).continuous.norm
      ((W1p.gradientL (mu := volume) (Omega := intervalOpen1D a b)
        (p := p)).continuous.norm.const_mul _)
  have hclosed : IsClosed {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (intervalOpen1D a b) p | ‖W1p.value v‖ ≤ C * ‖W1p.gradient v‖} := by
    simpa only [W1p.valueL_apply, W1p.gradientL_apply] using hclosedL
  intro u hu
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hu
  let w := W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (intervalOpen1D a b) p φ
  let g : ℝ → ℝ := fun t ↦ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineToE1 t)
  have hg_cd : ContDiff ℝ 1 g := (φ.contDiff.of_le (by simp)).comp lineToE1.contDiff
  have hga : g a = 0 := by
    dsimp only [g]
    by_contra hne
    have hmem : lineToE1 a ∈ (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) :=
      φ.tsupport_subset (subset_tsupport _ hne)
    rw [SetLike.mem_coe, mem_intervalOpen1D_iff] at hmem
    simp [lineToE1] at hmem
  have hgb : g b = 0 := by
    dsimp only [g]
    by_contra hne
    have hmem : lineToE1 b ∈ (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))) :=
      φ.tsupport_subset (subset_tsupport _ hne)
    rw [SetLike.mem_coe, mem_intervalOpen1D_iff] at hmem
    simp [lineToE1] at hmem
  have hpoinc := poincare1D_full_of_contDiff hp_real hab hg_cd hga hgb
  have hval_norm : ‖W1p.value w‖ ^ p.toReal = ∫ t in a..b, |g t| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.value w),
      ← setIntegral_intervalOpen1D_eq hab.le (fun x ↦ |φ x| ^ p.toReal)]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume)
      (Omega := intervalOpen1D a b) (p := p) φ] with x hx
    rw [hx, Real.norm_eq_abs]
  have hgrad_norm : ‖W1p.gradient w‖ ^ p.toReal = ∫ t in a..b, |deriv g t| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient w)]
    have hcongr1 : ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
          ‖W1p.gradient w x‖ ^ p.toReal =
        ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ p.toReal := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_ofTestFunctionₗ (mu := volume)
          (Omega := intervalOpen1D a b) (p := p) φ ▸
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := intervalOpen1D a b) p φ]
        with x hx
      rw [hx]
    have hcongr2 : ∫ t in a..b, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineToE1 t)‖ ^ p.toReal =
        ∫ t in a..b, |deriv g t| ^ p.toReal := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [norm_gradient_lineToE1 ((φ.contDiff.differentiable (by simp)) (lineToE1 t))]
    rw [hcongr1, setIntegral_intervalOpen1D_eq hab.le, hcongr2]
  rw [← hval_norm, ← hgrad_norm, ← Real.mul_rpow (div_pos heig hba).le (norm_nonneg _)] at hpoinc
  have hmul : (eigenPiP p.toReal / (b - a)) * ‖W1p.value w‖ ≤ ‖W1p.gradient w‖ :=
    (Real.rpow_le_rpow_iff (mul_nonneg (div_pos heig hba).le (norm_nonneg _)) (norm_nonneg _)
      hpr0).mp hpoinc
  calc ‖W1p.value w‖ = C * ((eigenPiP p.toReal / (b - a)) * ‖W1p.value w‖) := by
        dsimp only [C]; field_simp [heig.ne', hba.ne']
    _ ≤ C * ‖W1p.gradient w‖ := mul_le_mul_of_nonneg_left hmul (div_nonneg hba.le heig.le)

/-- **Non-vacuity and sharpness witness on `intervalOpen1D a b`**: for $a < b$ and $1 < p < \infty$,
there exists a nonzero $u \in W^{1,p}_0((a, b))$ attaining exact equality in both the sharp
$p$-Poincaré inequality and the Rayleigh quotient for `firstPEigenvalue`. -/
theorem exists_sharp_sinP_witness_intervalOpen1D {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p,
      (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p) ≠ 0 ∧
      0 < ‖W1p.value (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (intervalOpen1D a b) p)‖ ∧
      ‖W1p.value (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p)‖ =
        ((b - a) / eigenPiP p.toReal) *
          ‖W1p.gradient (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
            (intervalOpen1D a b) p)‖ ∧
      ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
          ‖W1p.gradient (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
            (intervalOpen1D a b) p) x‖ ^ p.toReal =
        (eigenPiP p.toReal / (b - a)) ^ p.toReal *
          ‖W1p.value (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1)))
            (intervalOpen1D a b) p)‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hp_real
  have hba : 0 < b - a := sub_pos.mpr hab
  have heig : 0 < eigenPiP p.toReal := eigenPiP_pos hp_real
  obtain ⟨u, hu_val, hu_grad⟩ := sinP_mode_w1p0 hab hp1 hp_top
  let g : ℝ → ℝ := fun t ↦ Real.sinP p.toReal (Real.piP p.toReal * (t - a) / (b - a))
  have hval_int : ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
      |W1p.value (u : W1p volume (intervalOpen1D a b) p) x| ^ p.toReal =
      ∫ t in a..b, |g t| ^ p.toReal := by
    have hcongr : ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
          |W1p.value (u : W1p volume (intervalOpen1D a b) p) x| ^ p.toReal =
        ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
          |Real.sinP p.toReal (Real.piP p.toReal * (x 0 - a) / (b - a))| ^ p.toReal :=
      integral_congr_ae (hu_val.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr, setIntegral_intervalOpen1D_eq hab.le]
    rfl
  have hgrad_int : ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
      ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p) x‖ ^ p.toReal =
      ∫ t in a..b, |deriv g t| ^ p.toReal := by
    have hcongr : ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
          ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p) x‖ ^ p.toReal =
        ∫ x in (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))),
          ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
            Real.sinP p.toReal (Real.piP p.toReal * (y 0 - a) / (b - a))) x‖ ^ p.toReal :=
      integral_congr_ae (hu_grad.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr, setIntegral_intervalOpen1D_eq hab.le]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_gradient_lineToE1
      (((sinP_mode_contDiff hp_real).differentiable one_ne_zero) (lineToE1 t))]
    rfl
  have hu_norm_eq : ‖W1p.value (u : W1p volume (intervalOpen1D a b) p)‖ ^ p.toReal =
      ∫ t in a..b, |g t| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
      (W1p.value (u : W1p volume (intervalOpen1D a b) p))]
    simpa only [Real.norm_eq_abs] using hval_int
  have hu_grad_eq : ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p)‖ ^ p.toReal =
      ∫ t in a..b, |deriv g t| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
      (W1p.gradient (u : W1p volume (intervalOpen1D a b) p))]
    exact hgrad_int
  have hu_pos_int : 0 < ∫ t in a..b, |g t| ^ p.toReal := integral_abs_sinP_full_pos hp_real hab
  have hu_norm_pos : 0 < ‖W1p.value (u : W1p volume (intervalOpen1D a b) p)‖ := by
    by_contra! hle
    have h0 : ‖W1p.value (u : W1p volume (intervalOpen1D a b) p)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, Real.zero_rpow hpr0.ne'] at hu_norm_eq
    exact hu_pos_int.ne' hu_norm_eq.symm
  have hu_ne : (u : W1p volume (intervalOpen1D a b) p) ≠ 0 := by
    intro h0
    have hval0 : W1p.value (u : W1p volume (intervalOpen1D a b) p) = 0 := by
      rw [h0, ← W1p.valueL_apply, map_zero]
    rw [hval0, norm_zero] at hu_norm_pos
    exact lt_irrefl 0 hu_norm_pos
  have hray := integral_abs_deriv_sinP_full_eq hp_real hab
  have hgrad_rpow : ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p)‖ ^ p.toReal =
      ((eigenPiP p.toReal / (b - a)) *
        ‖W1p.value (u : W1p volume (intervalOpen1D a b) p)‖) ^ p.toReal := by
    rw [Real.mul_rpow (div_pos heig hba).le (norm_nonneg _), hu_grad_eq, hu_norm_eq]
    exact hray
  have hgrad_mul : ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p)‖ =
      (eigenPiP p.toReal / (b - a)) * ‖W1p.value (u : W1p volume (intervalOpen1D a b) p)‖ :=
    (Real.rpow_left_inj (norm_nonneg _) (mul_nonneg (div_pos heig hba).le (norm_nonneg _))
      hpr0.ne').mp hgrad_rpow
  have hpoinc_eq : ‖W1p.value (u : W1p volume (intervalOpen1D a b) p)‖ =
      ((b - a) / eigenPiP p.toReal) *
        ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p)‖ := by
    rw [hgrad_mul]; field_simp [heig.ne', hba.ne']
  refine ⟨u, hu_ne, hu_norm_pos, hpoinc_eq, ?_⟩
  rw [hgrad_int, hray, hu_norm_eq]

private lemma eLpNorm_smul_inv_eq_one {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p)
    (hpos : 0 < eLpNorm (W1p.value (u : W1p volume (intervalOpen1D a b) p)) p
      (volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))))
    (hfin : eLpNorm (W1p.value (u : W1p volume (intervalOpen1D a b) p)) p
      (volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))) < ∞) :
    let c : ℝ := (eLpNorm (W1p.value (u : W1p volume (intervalOpen1D a b) p)) p
      (volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))))).toReal
    eLpNorm (W1p.value ((c⁻¹ • u : W1p0 volume (intervalOpen1D a b) p) :
        W1p volume (intervalOpen1D a b) p)) p
      (volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))) = 1 := by
  intro c
  have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hae : (W1p.value ((c⁻¹ • u : W1p0 volume (intervalOpen1D a b) p) :
        W1p volume (intervalOpen1D a b) p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))]
      c⁻¹ • (W1p.value (u : W1p volume (intervalOpen1D a b) p) :
        EuclideanSpace ℝ (Fin 1) → ℝ) := by
    rw [Submodule.coe_smul_of_tower]
    exact W1p.value_smul_ae c⁻¹ (u : W1p volume (intervalOpen1D a b) p)
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul,
    Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le), ← ENNReal.ofReal_toReal hfin.ne,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one]

/-- **Exact first Dirichlet $p$-Laplace eigenvalue on `(a, b)`**: for $1 < p < \infty$ and
$a < b$,
$$\lambda_{1,p}\bigl((a, b)\bigr) = \left(\frac{\pi_p^{\mathrm{eig}}}{b - a}\right)^p.$$ -/
theorem firstPEigenvalue_intervalOpen1D {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    firstPEigenvalue (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p =
      (eigenPiP p.toReal / (b - a)) ^ p.toReal := by
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hba : 0 < b - a := sub_pos.mpr hab
  have heig : 0 < eigenPiP p.toReal := eigenPiP_pos hp_real
  obtain ⟨u, _, hu_pos, _, hray⟩ := exists_sharp_sinP_witness_intervalOpen1D hab hp1 hp_top
  have heLp_pos : 0 < eLpNorm (W1p.value (u : W1p volume (intervalOpen1D a b) p)) p
      (volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rw [← Lp.eNorm_def, eNorm_pos, ← norm_pos_iff]
    exact hu_pos
  have heLp_fin : eLpNorm (W1p.value (u : W1p volume (intervalOpen1D a b) p)) p
      (volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1)))) < ∞ :=
    (Lp.memLp _).eLpNorm_lt_top
  have hupper : firstPEigenvalue (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (intervalOpen1D a b) p ≤ (eigenPiP p.toReal / (b - a)) ^ p.toReal := by
    rw [firstPEigenvalue_def]
    have hle := pqFirstEigenvalue_le_of_eLpNorm_ne_zero u heLp_pos heLp_fin
    rw [← Lp.norm_def, hray, mul_div_cancel_right₀ _
      (Real.rpow_pos_of_pos hu_pos _).ne'] at hle
    exact hle
  have hlower : (eigenPiP p.toReal / (b - a)) ^ p.toReal ≤
      firstPEigenvalue (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p := by
    have hpoinc := supportsPPoincare_intervalOpen1D hab hp1 hp_top
    set c : ℝ := (eLpNorm (W1p.value (u : W1p volume (intervalOpen1D a b) p)) p
      (volume.restrict (intervalOpen1D a b : Set (EuclideanSpace ℝ (Fin 1))))).toReal
    have hge := firstPEigenvalue_ge_of_supportsPPoincare hp1 hp_top (div_pos hba heig) hpoinc
      ⟨c⁻¹ • u, eLpNorm_smul_inv_eq_one u heLp_pos heLp_fin⟩
    simpa only [inv_div] using hge
  exact le_antisymm hupper hlower

/-- Exact first Dirichlet Laplacian eigenvalue on `(a, b)` for `p = 2`:
$\lambda_{1,2}\bigl((a, b)\bigr) = \bigl(\pi / (b - a)\bigr)^2$. -/
theorem firstPEigenvalue_intervalOpen1D_two {a b : ℝ} (hab : a < b) :
    firstPEigenvalue (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) 2 =
      (Real.pi / (b - a)) ^ 2 := by
  have h := firstPEigenvalue_intervalOpen1D (p := (2 : ℝ≥0∞)) hab (by norm_num) ENNReal.ofNat_ne_top
  simpa only [ENNReal.toReal_ofNat, eigenPiP_two, Real.rpow_two] using h

/-- Exact first Dirichlet $p$-Laplace eigenvalue on the 1D unit ball `unitIntervalBallR1 = (-1, 1)`
for $1 < p < \infty$: $\lambda_{1,p}((-1, 1)) = (\pi_p^{\mathrm{eig}} / 2)^p$. -/
theorem firstPEigenvalue_unitIntervalBallR1 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    firstPEigenvalue (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1 p =
      (eigenPiP p.toReal / 2) ^ p.toReal := by
  rw [← intervalOpen1D_neg_one_one, firstPEigenvalue_intervalOpen1D (by norm_num) hp1 hp_top]
  norm_num

/-- **Sharpness counterexample**: no constant strictly smaller than `(b - a) / eigenPiP p.toReal`
can support `SupportsPPoincare` on `intervalOpen1D a b` for $a < b$ and $1 < p < \infty$. -/
theorem not_supportsPPoincare_intervalOpen1D_of_lt {a b C : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (hC : C < (b - a) / eigenPiP p.toReal) :
    ¬ SupportsPPoincare (volume : Measure (EuclideanSpace ℝ (Fin 1))) (intervalOpen1D a b) p C := by
  intro hP
  obtain ⟨u, _, hu_pos, hu_eq, _⟩ := exists_sharp_sinP_witness_intervalOpen1D hab hp1 hp_top
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have heig : 0 < eigenPiP p.toReal := eigenPiP_pos hp_real
  have hba : 0 < b - a := sub_pos.mpr hab
  have hgrad_pos : 0 < ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p)‖ := by
    by_contra! hle
    have h0 : ‖W1p.gradient (u : W1p volume (intervalOpen1D a b) p)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hu_eq
    linarith
  have hbound := (supportsPPoincare_iff.mp hP).2 u.property
  rw [hu_eq] at hbound
  have hlt := mul_lt_mul_of_pos_right hC hgrad_pos
  linarith

end IntervalEigenvalue1D

end PLaplacian

end
