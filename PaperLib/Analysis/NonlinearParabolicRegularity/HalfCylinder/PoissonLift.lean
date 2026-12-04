module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Distribution.TestFunction.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.Lp
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.Wkp.Interpolation

/-!
# Divergence Lifting on Euclidean Balls via the Shifted Laplacian Resolvent

Constructs a divergence lifting `F ↦ G` on `B(0, R) ⊆ ℝ^{m+1}` from `L^{2(m+1)}(B(0, R))` into
`C^{0,1/2}(B(0, R); ℝ^{m+1})` solving `div G = -F` weakly, via `(-Δ + 1)⁻¹` on Schwartz space,
Calderón–Zygmund `L^{2(m+1)}` Hessian bounds, Morrey's embedding, and a 1D axial antiderivative.

## Main declarations

* `TauCeti.PDE.exists_holderOnWith_divergenceLift_ball`: `L^{2(m+1)} → C^{0,1/2}` divergence
  lifting on `ball 0 R ⊆ EuclideanSpace ℝ (Fin (m + 1))`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian LineDeriv
  NNReal SchwartzMap Topology

/-! ### Section 1: Schwartz `L^{2(m+1)}` contractivity and `C^{1,1/2}` resolvent bounds -/

section SchwartzResolvent

variable {m : ℕ}

/-- Pointwise `(k + 1)`-th power of a real Schwartz function, built via `SchwartzMap.pairing`. -/
private def schwartzPow : ℕ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ) →
    𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)
  | 0, f => f
  | k + 1, f => SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f (schwartzPow k f)

private lemma schwartzPow_apply (k : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    schwartzPow k f x = f x ^ (k + 1) := by
  induction k with
  | zero => simp [schwartzPow]
  | succ k ih =>
    simp only [schwartzPow, SchwartzMap.pairing_apply, ContinuousLinearMap.mul_apply', ih,
      pow_succ']

private lemma lineDerivOp_schwartzPow (k : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))
    (v x : EuclideanSpace ℝ (Fin (m + 1))) :
    ∂_{v} (schwartzPow k f) x = ((k + 1 : ℕ) : ℝ) * f x ^ k * ∂_{v} f x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun :
      (schwartzPow k f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = fun y ↦ f y ^ (k + 1) :=
    funext (schwartzPow_apply k f)
  rw [hfun]
  have hhd := (hasDerivAt_pow (k + 1) (f x)).hasFDerivAt.comp x f.differentiableAt.hasFDerivAt
  change HasFDerivAt (fun y ↦ f y ^ (k + 1)) _ x at hhd
  rw [hhd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- `L^{2(m+1)}` contractivity of `SchwartzMap.laplacianResolvent 1`:
`‖(-Δ + 1)⁻¹ F‖_{L^{2(m+1)}} ≤ ‖F‖_{L^{2(m+1)}}`. -/
private lemma eLpNorm_laplacianResolvent_le (F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
    eLpNorm (⇑(SchwartzMap.laplacianResolvent (1 : ℝ) F)) (2 * (m + 1) : ℕ) volume ≤
      eLpNorm (⇑F) (2 * (m + 1) : ℕ) volume := by
  set ψ := SchwartzMap.laplacianResolvent (1 : ℝ) F
  set p : ℕ := 2 * (m + 1)
  have hp_pos : 0 < p := by positivity
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have heq : -Δ ψ + (1 : ℝ) • ψ = F := SchwartzMap.neg_laplacian_laplacianResolvent_add_smul
    one_pos F
  set b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  -- Multiply `-Δψ + ψ = F` by `ψ^{2m+1}` and integrate by parts.
  set g := schwartzPow (2 * m) ψ
  have hg_apply : ∀ x, g x = ψ x ^ (2 * m + 1) := schwartzPow_apply (2 * m) ψ
  have hibp : ∫ x, g x * (Δ ψ) x =
      -∑ i, ∫ x, (∂_{b i} g) x * (∂_{b i} ψ) x := by
    simpa [ContinuousLinearMap.mul_apply'] using
      SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum (μ := volume) b g ψ
        (ContinuousLinearMap.mul ℝ ℝ)
  have hnonneg : 0 ≤ ∑ i, ∫ x, (∂_{b i} g) x * (∂_{b i} ψ) x := by
    refine Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ ?_
    rw [lineDerivOp_schwartzPow]
    have hpow : 0 ≤ ψ x ^ (2 * m) := by rw [pow_mul]; positivity
    have hrew : ((2 * m + 1 : ℕ) : ℝ) * ψ x ^ (2 * m) * (∂_{b i} ψ) x * (∂_{b i} ψ) x =
        ((2 * m + 1 : ℕ) : ℝ) * ψ x ^ (2 * m) * ((∂_{b i} ψ) x) ^ 2 := by ring
    rw [hrew]
    positivity
  have hInt1 : Integrable (fun x ↦ g x * (Δ ψ) x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g (Δ ψ)).integrable
  have hInt2 : Integrable (fun x ↦ g x * ψ x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g ψ).integrable
  have hIntF : Integrable (fun x ↦ g x * F x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g F).integrable
  have hmul_eq : (fun x ↦ g x * F x) = fun x ↦ -(g x * (Δ ψ) x) + g x * ψ x := by
    funext x
    have hx := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ) ↦ u x) heq
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, one_mul] at hx
    rw [← hx]
    ring
  have hle_int : ∫ x, ψ x ^ p ≤ ∫ x, |F x| * |ψ x| ^ (2 * m + 1) := by
    have h1 : ∫ x, g x * ψ x ≤ ∫ x, g x * F x := by
      have hInt1_neg : Integrable (fun x ↦ -(g x * (Δ ψ) x)) volume := hInt1.neg
      rw [hmul_eq, integral_add hInt1_neg hInt2, integral_neg, hibp, neg_neg]
      linarith
    have h2 : ∫ x, g x * ψ x = ∫ x, ψ x ^ p := by
      congr 1 with x
      rw [hg_apply, ← pow_succ, show 2 * m + 1 + 1 = p by simp only [p]; omega]
    have h3 : ∫ x, g x * F x ≤ ∫ x, |F x| * |ψ x| ^ (2 * m + 1) := by
      refine integral_mono hIntF ?_ fun x ↦ ?_
      · refine (hIntF.norm).congr (.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, hg_apply, abs_pow, mul_comm]
      · rw [hg_apply]
        calc ψ x ^ (2 * m + 1) * F x ≤ |ψ x ^ (2 * m + 1) * F x| := le_abs_self _
          _ = |F x| * |ψ x| ^ (2 * m + 1) := by rw [abs_mul, abs_pow, mul_comm]
    linarith
  -- Convert to `lintegral` and apply Hölder's inequality with exponents `p` and `p / (p - 1)`.
  have hψ_nonneg : ∀ x, 0 ≤ ψ x ^ p := fun x ↦ by
    change 0 ≤ ψ x ^ (2 * (m + 1))
    rw [pow_mul]
    positivity
  have hψ_pow_eq : ∀ x, ψ x ^ p = |ψ x| ^ p := fun x ↦ by
    change ψ x ^ (2 * (m + 1)) = |ψ x| ^ (2 * (m + 1))
    rw [pow_mul, pow_mul, sq_abs]
  have hψ_int_pow : Integrable (fun x ↦ ψ x ^ p) volume := by
    refine hInt2.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hg_apply, ← pow_succ, show 2 * m + 1 + 1 = p by simp only [p]; omega]
  have hFψ_int : Integrable (fun x ↦ |F x| * |ψ x| ^ (2 * m + 1)) volume := by
    refine hIntF.norm.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, hg_apply, abs_pow, mul_comm]
  have hlint_le : ∫⁻ x, ‖ψ x‖ₑ ^ (p : ℝ) ≤
      ∫⁻ x, ‖F x‖ₑ * ‖ψ x‖ₑ ^ ((2 * m + 1 : ℕ) : ℝ) := by
    have hL : ∫⁻ x, ‖ψ x‖ₑ ^ (p : ℝ) = ENNReal.ofReal (∫ x, ψ x ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψ_int_pow (.of_forall hψ_nonneg)]
      refine lintegral_congr fun x ↦ ?_
      rw [hψ_pow_eq, ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_pow (abs_nonneg _)]
    have hR : ∫⁻ x, ‖F x‖ₑ * ‖ψ x‖ₑ ^ ((2 * m + 1 : ℕ) : ℝ) =
        ENNReal.ofReal (∫ x, |F x| * |ψ x| ^ (2 * m + 1)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFψ_int (.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs,
        Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hL, hR]
    exact ENNReal.ofReal_le_ofReal hle_int
  -- Hölder's inequality on the RHS with `p` and `q = p / (p - 1)`.
  set q : ℝ := (p : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
  have hconj : Real.HolderConjugate (p : ℝ) q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · have : (2 : ℝ) ≤ (p : ℝ) := by
        have : 2 ≤ p := by omega
        exact_mod_cast this
      linarith
    · simp only [q, p]
      have h1 : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * m + 1 : ℕ) : ℝ) + 1 = ((2 * (m + 1) : ℕ) : ℝ) := by push_cast; ring
      field_simp
      linarith
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    F.continuous.aemeasurable.eNorm
    ((ψ.continuous.aemeasurable.eNorm).pow_const ((2 * m + 1 : ℕ) : ℝ))
  have hrpow_simp : ∀ x,
      (‖ψ x‖ₑ ^ ((2 * m + 1 : ℕ) : ℝ)) ^ q = ‖ψ x‖ₑ ^ (p : ℝ) := fun x ↦ by
    rw [← ENNReal.rpow_mul]
    congr 1
    simp only [q]
    have hpos : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [hrpow_simp] at hholder
  set Iψ : ℝ≥0∞ := ∫⁻ x, ‖ψ x‖ₑ ^ (p : ℝ)
  set IF : ℝ≥0∞ := ∫⁻ x, ‖F x‖ₑ ^ (p : ℝ)
  have hIψ_lt : Iψ ≠ ⊤ := by
    have hmem : MemLp (⇑ψ) (p : ℝ≥0∞) volume := ψ.memLp p volume
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top
      ψ.continuous.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_natCast] at hlt
    change Iψ ^ (1 / (p : ℝ)) < ⊤ at hlt
    have hinv : (0 : ℝ) < 1 / (p : ℝ) := by positivity
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hinv] at hlt
    exact lt_irrefl ⊤ hlt
  have hI_le : Iψ ≤ IF ^ (1 / (p : ℝ)) * Iψ ^ (1 / q) := hlint_le.trans hholder
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top ψ.continuous.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top F.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast]
  change Iψ ^ (1 / (p : ℝ)) ≤ IF ^ (1 / (p : ℝ))
  by_cases hIψ0 : Iψ = 0
  · rw [hIψ0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  · have hsplit : Iψ = Iψ ^ (1 / (p : ℝ)) * Iψ ^ (1 / q) := by
      rw [← ENNReal.rpow_add _ _ hIψ0 hIψ_lt]
      simp only [one_div]
      rw [hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hI_le' : Iψ ^ (1 / (p : ℝ)) * Iψ ^ (1 / q) ≤
        IF ^ (1 / (p : ℝ)) * Iψ ^ (1 / q) := hsplit.symm.trans_le hI_le
    have hq_ne0 : Iψ ^ (1 / q) ≠ 0 := by
      intro h
      rw [ENNReal.rpow_eq_zero_iff] at h
      rcases h with ⟨h0, _⟩ | ⟨htop, _⟩
      · exact hIψ0 h0
      · exact hIψ_lt htop
    have hq_neTop : Iψ ^ (1 / q) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hIψ_lt
    have hmul : Iψ ^ (1 / (p : ℝ)) * Iψ ^ (1 / q) * (Iψ ^ (1 / q))⁻¹ ≤
        IF ^ (1 / (p : ℝ)) * Iψ ^ (1 / q) * (Iψ ^ (1 / q))⁻¹ := by gcongr
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hq_ne0 hq_neTop, mul_one, mul_one] at hmul

/-- Building a whole-space `W^{1,p}` element from a real Schwartz function. -/
private def schwartzToW1p (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) ⊤ p := by
  have hu_mem :
      MemLp (⇑u) p (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))) := by
    simpa using u.memLp p volume
  have hgrad_mem : MemLp (∇ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) p
      (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))) := by
    have hfd_mem : MemLp (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) p volume :=
      (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ u).memLp p volume
    have hgrad_eq : ∇ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm ∘
          fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := rfl
    rw [Opens.coe_top, Measure.restrict_univ, hgrad_eq]
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm.toContinuousLinearMap.comp_memLp' hfd_mem
  refine W1p.mk (hu_mem.toLp _) (hgrad_mem.toLp _) ?_
  have hweak := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤)
    ((u.smooth ⊤).of_le (by simp)).contDiffOn
  refine (hweak.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [hgrad_mem.coeFn_toLp] with x hx
  rw [hx]

/-- Morrey `C^{0,1/2}` bound for a real Schwartz function in terms of `‖u‖_{L^p}` and
`‖Du‖_{L^p}` at `p = 2(m + 1)`. -/
private lemma exists_schwartz_holder_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ),
      (∀ x, |u x| ≤ C * ((eLpNorm (⇑u) (2 * (m + 1) : ℕ) volume).toReal +
        (eLpNorm (fderiv ℝ (u : _ → ℝ)) (2 * (m + 1) : ℕ) volume).toReal)) ∧
      HolderWith
        (C * ((eLpNorm (⇑u) (2 * (m + 1) : ℕ) volume).toReal +
          (eLpNorm (fderiv ℝ (u : _ → ℝ)) (2 * (m + 1) : ℕ) volume).toReal)).toNNReal
        (1 / 2) (⇑u) := by
  set p : ℝ≥0 := ((2 * (m + 1) : ℕ) : ℝ≥0)
  have hp1 : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by
    change (1 : ℝ≥0∞) ≤ ((2 * (m + 1) : ℕ) : ℝ≥0∞)
    exact_mod_cast (show 1 ≤ 2 * (m + 1) by omega)⟩
  have hp_gt : (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) : ℝ≥0) < p := by
    rw [finrank_euclideanSpace_fin]
    change ((m + 1 : ℕ) : ℝ≥0) < ((2 * (m + 1) : ℕ) : ℝ≥0)
    exact_mod_cast (show m + 1 < 2 * (m + 1) by omega)
  have hα_eq : (1 - finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) / p : ℝ≥0) = 1 / 2 := by
    rw [finrank_euclideanSpace_fin]
    apply NNReal.eq
    have hle : ((m + 1 : ℕ) : ℝ≥0) / p ≤ 1 := by
      have hp_pos : (0 : ℝ≥0) < p := by
        change (0 : ℝ≥0) < ((2 * (m + 1) : ℕ) : ℝ≥0)
        exact_mod_cast (show 0 < 2 * (m + 1) by omega)
      rw [div_le_one hp_pos]
      change ((m + 1 : ℕ) : ℝ≥0) ≤ ((2 * (m + 1) : ℕ) : ℝ≥0)
      exact_mod_cast (show m + 1 ≤ 2 * (m + 1) by omega)
    rw [NNReal.coe_sub hle]
    push_cast [p]
    have hm : (0 : ℝ) < m + 1 := by positivity
    field_simp
    ring
  set T := W1p.morreyEmbedding (E := EuclideanSpace ℝ (Fin (m + 1))) (mu := volume) hp_gt
  refine ⟨‖T‖ + 1, by positivity, fun u ↦ ?_⟩
  set U := schwartzToW1p (m := m) (p : ℝ≥0∞) u
  have hval_ae_top : (W1p.value U : _ → ℝ) =ᵐ[volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
        Set (EuclideanSpace ℝ (Fin (m + 1))))] ⇑u := by
    have h := MemLp.coeFn_toLp (f := ⇑u) (p := (p : ℝ≥0∞))
      (μ := volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
        Set (EuclideanSpace ℝ (Fin (m + 1)))))
      (by simpa using u.memLp (p : ℝ≥0∞) volume)
    simpa only [U, schwartzToW1p, W1p.value_mk] using h
  have hval_ae : W1p.value U =ᵐ[volume] ⇑u := by simpa using hval_ae_top
  have hgrad_ae_top : (W1p.gradient U : _ → _) =ᵐ[volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
        Set (EuclideanSpace ℝ (Fin (m + 1))))]
      ∇ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    have hfd_mem :
        MemLp (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) (p : ℝ≥0∞) volume :=
      (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ u).memLp
        (p : ℝ≥0∞) volume
    have hgrad_mem : MemLp (∇ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) (p : ℝ≥0∞)
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
          Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin (m + 1)))).symm.toContinuousLinearMap.comp_memLp' hfd_mem
    simpa only [U, schwartzToW1p, W1p.gradient_mk] using hgrad_mem.coeFn_toLp
  have hTU_eq : ∀ x, T U x = u x := by
    have hae : (⇑(T U) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume] ⇑u :=
      (W1p.value_ae_eq_morreyEmbedding hp_gt U).symm.trans hval_ae
    exact fun x ↦ congrFun (Measure.eq_of_ae_eq hae (T U).continuous u.continuous) x
  have hnorm_U : ‖U‖ ≤ (eLpNorm (⇑u) (2 * (m + 1) : ℕ) volume).toReal +
      (eLpNorm (fderiv ℝ (u : _ → ℝ)) (2 * (m + 1) : ℕ) volume).toReal := by
    have h1 : ‖U‖ ≤ ‖W1p.value U‖ + ‖W1p.gradient U‖ :=
      W1p.norm_le_norm_value_add_norm_gradient U
    have hsub : volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
          Set (EuclideanSpace ℝ (Fin (m + 1)))) = volume := by
      simp
    have hval_norm : ‖W1p.value U‖ = (eLpNorm (⇑u) (2 * (m + 1) : ℕ) volume).toReal := by
      rw [Lp.norm_def]
      congr 1
      rw [eLpNorm_congr_ae hval_ae_top, hsub]
      simp [p]
    have hgrad_norm : ‖W1p.gradient U‖ =
        (eLpNorm (fderiv ℝ (u : _ → ℝ)) (2 * (m + 1) : ℕ) volume).toReal := by
      rw [Lp.norm_def]
      congr 1
      have hcongr : eLpNorm (W1p.gradient U : _ → _) (p : ℝ≥0∞)
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
            Set (EuclideanSpace ℝ (Fin (m + 1))))) =
          eLpNorm (fderiv ℝ (u : _ → ℝ)) (p : ℝ≥0∞)
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
              Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
          ((u.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable ?_
        filter_upwards [hgrad_ae_top] with x hx
        rw [hx, norm_gradient_eq_norm_fderiv]
      rw [hcongr, hsub]
      simp [p]
    linarith
  have hTU_norm : ‖T U‖ ≤ (‖T‖ + 1) *
      ((eLpNorm (⇑u) (2 * (m + 1) : ℕ) volume).toReal +
        (eLpNorm (fderiv ℝ (u : _ → ℝ)) (2 * (m + 1) : ℕ) volume).toReal) := by
    calc ‖T U‖ ≤ ‖T‖ * ‖U‖ := T.le_opNorm U
      _ ≤ (‖T‖ + 1) * ‖U‖ := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm_U (by positivity)
  have hdist_g :
      ∀ {α : ℝ≥0} (hα : α = 1 / 2)
        (g : HolderSpace α (EuclideanSpace ℝ (Fin (m + 1))) ℝ),
        (∀ x, g x = u x) →
        ‖g‖ ≤ (‖T‖ + 1) *
          ((eLpNorm (⇑u) (2 * (m + 1) : ℕ) volume).toReal +
            (eLpNorm (fderiv ℝ (u : _ → ℝ)) (2 * (m + 1) : ℕ) volume).toReal) →
        HolderWith (((‖T‖ + 1) *
          ((eLpNorm (⇑u) (2 * (m + 1) : ℕ) volume).toReal +
            (eLpNorm (fderiv ℝ (u : _ → ℝ)) (2 * (m + 1) : ℕ) volume).toReal)).toNNReal)
          (1 / 2) (⇑u) := by
    intro α hα g hg_eq hg_norm
    have hα_real : (α : ℝ) = 1 / 2 := by simpa using congrArg NNReal.toReal hα
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    refine holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    have hd : dist (g x) (g y) ≤ ‖g‖ * dist x y ^ (α : ℝ) := by
      simpa [coe_nnNorm] using g.holderWith_nnnorm.dist_le x y
    rw [hg_eq x, hg_eq y, hα_real] at hd
    rw [hhalf, Real.coe_toNNReal _ (by positivity)]
    exact hd.trans (mul_le_mul_of_nonneg_right hg_norm (Real.rpow_nonneg dist_nonneg _))
  refine ⟨fun x ↦ ?_, hdist_g hα_eq (T U) hTU_eq hTU_norm⟩
  rw [← hTU_eq x, ← Real.norm_eq_abs]
  exact (HolderSpace.norm_apply_le (T U) x).trans hTU_norm

/-- Full `C^{1,1/2}` bound for `ψ = (-Δ + 1)⁻¹ F` on Schwartz space in terms of
`‖F‖_{L^{2(m+1)}}`. -/
private lemma exists_resolvent_c1Half_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ),
      let ψ := SchwartzMap.laplacianResolvent (1 : ℝ) F
      let N := (eLpNorm (⇑F) (2 * (m + 1) : ℕ) volume).toReal
      (∀ x, |ψ x| ≤ C * N) ∧
      HolderWith (C * N).toNNReal (1 / 2) (⇑ψ) ∧
      (∀ x, ‖∇ (ψ : _ → ℝ) x‖ ≤ C * N) ∧
      HolderWith (C * N).toNNReal (1 / 2) (∇ (ψ : _ → ℝ)) := by
  set p : ℝ≥0∞ := ((2 * (m + 1) : ℕ) : ℝ≥0∞)
  have hp1 : 1 < p := by
    change (1 : ℝ≥0∞) < ((2 * (m + 1) : ℕ) : ℝ≥0∞)
    exact_mod_cast (show 1 < 2 * (m + 1) by omega)
  have hp_top : p ≠ ⊤ := ENNReal.natCast_ne_top _
  obtain ⟨Ccz, hcz⟩ := exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real
    (V := EuclideanSpace ℝ (Fin (m + 1))) hp1 hp_top
  obtain ⟨Cm, hCm, hm⟩ := exists_schwartz_holder_bound m
  set d : ℝ := ((m + 1 : ℕ) : ℝ)
  set C₂ : ℝ := 2 * (Ccz : ℝ)
  set C₁ : ℝ := C₂ + d ^ 2
  set C₀ : ℝ := max (Cm * (1 + C₁)) ((m + 1 : ℕ) * (Cm * (C₁ + C₂)))
  refine ⟨C₀ + 1, by positivity, fun F ↦ ?_⟩
  set ψ := SchwartzMap.laplacianResolvent (1 : ℝ) F
  set N := (eLpNorm (⇑F) p volume).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hF_fin : eLpNorm (⇑F) p volume ≠ ⊤ := (F.memLp p volume).eLpNorm_ne_top
  have hψ_fin : eLpNorm (⇑ψ) p volume ≠ ⊤ := (ψ.memLp p volume).eLpNorm_ne_top
  have hψ_lp : eLpNorm (⇑ψ) p volume ≤ eLpNorm (⇑F) p volume :=
    eLpNorm_laplacianResolvent_le F
  have hΔ_eq :
      (⇑(Δ ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) : _ → ℝ) = ⇑ψ - ⇑F := by
    funext x
    have hx := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ) ↦ u x)
      (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul one_pos F)
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, one_mul] at hx
    simp only [Pi.sub_apply]
    linarith
  have hΔ_lp : eLpNorm (⇑(Δ ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))) p volume ≤
      2 * eLpNorm (⇑F) p volume := by
    rw [hΔ_eq]
    calc eLpNorm (⇑ψ - ⇑F) p volume ≤ eLpNorm (⇑ψ) p volume + eLpNorm (⇑F) p volume :=
          eLpNorm_sub_le hp1.le
      _ ≤ eLpNorm (⇑F) p volume + eLpNorm (⇑F) p volume := by gcongr
      _ = 2 * eLpNorm (⇑F) p volume := by rw [two_mul]
  have hD2_lp : eLpNorm (iteratedFDeriv ℝ 2 (⇑ψ)) p volume ≤
      ENNReal.ofReal C₂ * eLpNorm (⇑F) p volume := by
    calc eLpNorm (iteratedFDeriv ℝ 2 (⇑ψ)) p volume
        ≤ (Ccz : ℝ≥0∞) *
            eLpNorm (⇑(Δ ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))) p volume := hcz ψ
      _ ≤ (Ccz : ℝ≥0∞) * (2 * eLpNorm (⇑F) p volume) := by gcongr
      _ = ENNReal.ofReal C₂ * eLpNorm (⇑F) p volume := by
          rw [← mul_assoc]
          congr 1
          rw [show C₂ = (Ccz : ℝ) * 2 by simp [C₂]; ring,
            ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  have hD2_fderiv : eLpNorm (fderiv ℝ (fderiv ℝ (⇑ψ))) p volume =
      eLpNorm (iteratedFDeriv ℝ 2 (⇑ψ)) p volume := by
    refine eLpNorm_congr_norm_ae
      (((ψ.smooth ⊤).fderiv_right (m := 1) (by simp)).continuous_fderiv
        one_ne_zero).aestronglyMeasurable
      ((ψ.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [← norm_iteratedFDeriv_one (fderiv ℝ (⇑ψ)), norm_iteratedFDeriv_fderiv]
  have hD1_lp : eLpNorm (fderiv ℝ (⇑ψ)) p volume ≤
      ENNReal.ofReal C₁ * eLpNorm (⇑F) p volume := by
    have hinterp :=
      ((ψ.smooth ⊤).of_le (by simp)).eLpNorm_fderiv_le (mu := volume) hp1.le one_pos
    rw [finrank_euclideanSpace_fin, div_one, ENNReal.ofReal_one, one_mul, hD2_fderiv] at hinterp
    calc eLpNorm (fderiv ℝ (⇑ψ)) p volume
        ≤ eLpNorm (iteratedFDeriv ℝ 2 (⇑ψ)) p volume +
            ENNReal.ofReal (d ^ 2) * eLpNorm (⇑ψ) p volume := hinterp
      _ ≤ ENNReal.ofReal C₂ * eLpNorm (⇑F) p volume +
            ENNReal.ofReal (d ^ 2) * eLpNorm (⇑F) p volume := by gcongr
      _ = ENNReal.ofReal C₁ * eLpNorm (⇑F) p volume := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hψ_toReal : (eLpNorm (⇑ψ) p volume).toReal ≤ N :=
    ENNReal.toReal_mono hF_fin hψ_lp
  have hD1_toReal : (eLpNorm (fderiv ℝ (⇑ψ)) p volume).toReal ≤ C₁ * N := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_fin) hD1_lp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hD2_toReal : (eLpNorm (fderiv ℝ (fderiv ℝ (⇑ψ))) p volume).toReal ≤ C₂ * N := by
    rw [hD2_fderiv]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_fin) hD2_lp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  -- Morrey bound for `ψ` itself.
  obtain ⟨hψ_sup, hψ_hol⟩ := hm ψ
  have hψ_rhs :
      Cm * ((eLpNorm (⇑ψ) p volume).toReal + (eLpNorm (fderiv ℝ (⇑ψ)) p volume).toReal) ≤
        (C₀ + 1) * N := by
    calc Cm * ((eLpNorm (⇑ψ) p volume).toReal + (eLpNorm (fderiv ℝ (⇑ψ)) p volume).toReal)
        ≤ Cm * (N + C₁ * N) := by gcongr
      _ = Cm * (1 + C₁) * N := by ring
      _ ≤ (C₀ + 1) * N := by gcongr; exact (le_max_left _ _).trans (by linarith)
  -- Morrey bound for each coordinate `∂_{e_i} ψ`.
  set e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let dψi : Fin (m + 1) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ) := fun i ↦ ∂_{e i} ψ
  have hcoord : ∀ i : Fin (m + 1),
      (∀ x, |(dψi i) x| ≤ Cm * (C₁ + C₂) * N) ∧
      HolderWith (Cm * (C₁ + C₂) * N).toNNReal (1 / 2) (⇑(dψi i)) := by
    intro i
    obtain ⟨hsup_i, hhol_i⟩ := hm (dψi i)
    have hnorm_i : eLpNorm (⇑(dψi i)) p volume ≤ eLpNorm (fderiv ℝ (⇑ψ)) p volume := by
      refine eLpNorm_mono (dψi i).continuous.aestronglyMeasurable fun x ↦ ?_
      change ‖(∂_{e i} ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) x‖ ≤ _
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      simpa [e.orthonormal.1 i] using (fderiv ℝ (⇑ψ) x).le_opNorm (e i)
    have hfd_i : eLpNorm (fderiv ℝ (⇑(dψi i))) p volume ≤
        eLpNorm (fderiv ℝ (fderiv ℝ (⇑ψ))) p volume := by
      refine eLpNorm_mono
        (((dψi i).smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable fun x ↦ ?_
      have hfun : (⇑(dψi i) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =
          fun y ↦ fderiv ℝ (⇑ψ) y (e i) := funext fun y ↦
        SchwartzMap.lineDerivOp_apply_eq_fderiv (e i) ψ y
      have hdiff : DifferentiableAt ℝ (fderiv ℝ (⇑ψ)) x :=
        ((ψ.smooth ⊤).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
      have hcomp : fderiv ℝ (⇑(dψi i)) x =
          (ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ (⇑ψ)) x) := by
        rw [hfun]
        exact
          ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      rw [hcomp]
      calc ‖(ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ (⇑ψ)) x)‖
          ≤ ‖ContinuousLinearMap.apply ℝ ℝ (e i)‖ *
              ‖fderiv ℝ (fderiv ℝ (⇑ψ)) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖e i‖ * ‖fderiv ℝ (fderiv ℝ (⇑ψ)) x‖ := by
            gcongr
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦
              (L.le_opNorm (e i)).trans_eq (mul_comm _ _)
        _ = ‖fderiv ℝ (fderiv ℝ (⇑ψ)) x‖ := by rw [e.orthonormal.1 i, one_mul]
    have hD1_fin : eLpNorm (fderiv ℝ (⇑ψ)) p volume ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_fin) hD1_lp
    have hD2_fin : eLpNorm (fderiv ℝ (fderiv ℝ (⇑ψ))) p volume ≠ ⊤ := by
      rw [hD2_fderiv]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_fin) hD2_lp
    have hrhs_i : Cm * ((eLpNorm (⇑(dψi i)) p volume).toReal +
        (eLpNorm (fderiv ℝ (⇑(dψi i))) p volume).toReal) ≤ Cm * (C₁ + C₂) * N := by
      have h1 := (ENNReal.toReal_mono hD1_fin hnorm_i).trans hD1_toReal
      have h2 := (ENNReal.toReal_mono hD2_fin hfd_i).trans hD2_toReal
      calc Cm * ((eLpNorm (⇑(dψi i)) p volume).toReal +
              (eLpNorm (fderiv ℝ (⇑(dψi i))) p volume).toReal)
          ≤ Cm * (C₁ * N + C₂ * N) := by gcongr
        _ = Cm * (C₁ + C₂) * N := by ring
    refine ⟨fun x ↦ (hsup_i x).trans hrhs_i, fun x y ↦ (hhol_i x y).trans ?_⟩
    gcongr
  -- Assemble the vector gradient `∇ψ` from its coordinates `∂_{e_i} ψ`.
  have hgrad_coord : ∀ x (i : Fin (m + 1)),
      (∇ (ψ : _ → ℝ) x) i = (dψi i) x := fun x i ↦ by
    change (∇ (ψ : _ → ℝ) x) i =
      (∂_{e i} ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, ← inner_gradient_left,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [e, dotProduct]
  have hnorm_sum : ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      ‖v‖ ≤ ∑ i : Fin (m + 1), |v i| := by
    intro v
    conv_lhs => rw [← e.sum_repr' v]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [e, dotProduct, Pi.single_apply]
  refine ⟨fun x ↦ (hψ_sup x).trans hψ_rhs,
    fun x y ↦ (hψ_hol x y).trans (by gcongr), ?_, ?_⟩
  · intro x
    calc ‖∇ (ψ : _ → ℝ) x‖
        ≤ ∑ i : Fin (m + 1), |(∇ (ψ : _ → ℝ) x) i| := hnorm_sum _
      _ = ∑ i : Fin (m + 1), |(dψi i) x| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hgrad_coord]
      _ ≤ ∑ _i : Fin (m + 1), Cm * (C₁ + C₂) * N :=
          Finset.sum_le_sum fun i _ ↦ (hcoord i).1 x
      _ = ((m + 1 : ℕ) : ℝ) * (Cm * (C₁ + C₂)) * N := by simp [mul_assoc]
      _ ≤ (C₀ + 1) * N := by gcongr; exact (le_max_right _ _).trans (by linarith)
  · refine holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [dist_eq_norm]
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    calc ‖∇ (ψ : _ → ℝ) x - ∇ (ψ : _ → ℝ) y‖
        ≤ ∑ i : Fin (m + 1),
            |(∇ (ψ : _ → ℝ) x - ∇ (ψ : _ → ℝ) y) i| := hnorm_sum _
      _ = ∑ i : Fin (m + 1), dist ((dψi i) x) ((dψi i) y) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [PiLp.sub_apply, hgrad_coord, hgrad_coord, Real.dist_eq]
      _ ≤ ∑ _i : Fin (m + 1),
            ((Cm * (C₁ + C₂) * N).toNNReal : ℝ) * dist x y ^ (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h := (hcoord i).2.dist_le x y
            rwa [hhalf] at h
      _ = ((m + 1 : ℕ) : ℝ) * (Cm * (C₁ + C₂) * N) * dist x y ^ (1 / 2 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.coe_toNNReal _ (by positivity)]
          ring
      _ ≤ (((C₀ + 1) * N).toNNReal : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
          rw [Real.coe_toNNReal _ (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          calc ((m + 1 : ℕ) : ℝ) * (Cm * (C₁ + C₂) * N)
              = ((m + 1 : ℕ) : ℝ) * (Cm * (C₁ + C₂)) * N := by ring
            _ ≤ (C₀ + 1) * N := by gcongr; exact (le_max_right _ _).trans (by linarith)

/-! ### Section 2: 1D axial antiderivative and divergence lift `L^{2(m+1)} → C^{0,1/2}` -/

/-- Continuous linear equivalence `ℝ × ℝ^m ≃L[ℝ] ℝ^{m+1}` inserting coordinate `0`. -/
private def consEquivL (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
    invFun := fun x ↦ (x 0, WithLp.toLp 2 (fun j : Fin m ↦ x j.succ))
    map_add' := fun p q ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    map_smul' := fun c p ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    left_inv := fun ⟨s, y⟩ ↦ by
      ext <;> simp
    right_inv := fun x ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    continuous_toFun := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      refine Fin.cases continuous_fst (fun j ↦ ?_) i
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    continuous_invFun := by
      refine ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk ?_
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j ↦ (continuous_apply j.succ).comp (PiLp.continuous_ofLp 2 _)) }

@[simp]
private lemma consEquivL_apply_zero (m : ℕ) (s : ℝ) (y' : EuclideanSpace ℝ (Fin m)) :
    consEquivL m (s, y') 0 = s := rfl

@[simp]
private lemma consEquivL_apply_succ (m : ℕ) (s : ℝ)
    (y' : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    consEquivL m (s, y') j.succ = y' j := rfl

/-- Measurable equivalence underlying `consEquivL m`, built from measure-preserving blocks. -/
private def consMeasEquiv (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)))

private lemma consMeasEquiv_apply (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    consMeasEquiv m p = consEquivL m p := by
  rcases p with ⟨s, y⟩
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [consMeasEquiv, consEquivL, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  · simp only [consMeasEquiv, consEquivL, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl

private lemma measurePreserving_consMeasEquiv (m : ℕ) :
    MeasurePreserving (consMeasEquiv m) volume volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm)
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
  exact (h3.comp h2).comp h1

/-- The axial antiderivative `h_ψ(x) = ∫_0^{x_0} ψ(x + (t - x_0) e_0) dt`
along coordinate `0`. -/
private def axialAntideriv (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ∫ t in (0 : ℝ)..(x 0),
    ψ (x + (t - x 0) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))

private lemma axialAntideriv_eq_cons (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (s : ℝ) (y' : EuclideanSpace ℝ (Fin m)) :
    axialAntideriv ψ (consEquivL m (s, y')) =
      ∫ t in (0 : ℝ)..s, ψ (consEquivL m (t, y')) := by
  simp only [axialAntideriv, consEquivL_apply_zero]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single]

private lemma continuous_axialAntideriv (ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
    Continuous (axialAntideriv (⇑ψ)) := by
  set E_cons := consEquivL m
  have hcomp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      axialAntideriv (⇑ψ) (E_cons p)) := by
    have hrew : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ axialAntideriv (⇑ψ) (E_cons p)) =
        fun p ↦ ∫ t in (0 : ℝ)..p.1, ψ (E_cons (t, p.2)) :=
      funext fun ⟨s, y'⟩ ↦ axialAntideriv_eq_cons (⇑ψ) s y'
    rw [hrew]
    exact continuous_iff_continuousAt.2 fun ⟨s₀, y₀⟩ ↦ by
      refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
      set B' := max ‖ψ.toBoundedContinuousFunction‖ 1
      have hB' : ∀ z, |ψ z| ≤ B' := fun z ↦ by
        have h1 : |ψ z| ≤ ‖ψ.toBoundedContinuousFunction‖ := by
          simpa [Real.norm_eq_abs, SchwartzMap.toBoundedContinuousFunction_apply] using
            ψ.toBoundedContinuousFunction.norm_coe_le_norm z
        exact h1.trans (le_max_left _ _)
      have huc : UniformContinuous (⇑ψ) := by
        have h := ZeroAtInftyContinuousMap.uniformContinuous ψ.toZeroAtInfty
        rwa [show (⇑ψ.toZeroAtInfty : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = ⇑ψ from
          funext fun z ↦ SchwartzMap.toZeroAtInfty_apply ψ z] at h
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuous_iff.1 huc
        (ε / (2 * (|s₀| + 2))) (by positivity)
      set δ := min (min δ₁ 1) (ε / (2 * B'))
      refine ⟨δ, by positivity, fun ⟨s, y'⟩ hdist ↦ ?_⟩
      have hs_dist : |s - s₀| < δ := by
        have := (le_max_left (dist s s₀) (dist y' y₀)).trans_lt hdist
        rwa [Real.dist_eq] at this
      have hy_dist : dist y' y₀ < δ :=
        (le_max_right (dist s s₀) (dist y' y₀)).trans_lt hdist
      have hc1 : IntervalIntegrable (fun t ↦ ψ (E_cons (t, y'))) volume 0 s₀ :=
        (ψ.continuous.comp (E_cons.continuous.comp (continuous_id.prodMk continuous_const)))
          |>.intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun t ↦ ψ (E_cons (t, y₀))) volume 0 s₀ :=
        (ψ.continuous.comp (E_cons.continuous.comp (continuous_id.prodMk continuous_const)))
          |>.intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun t ↦ ψ (E_cons (t, y'))) volume s₀ s :=
        (ψ.continuous.comp (E_cons.continuous.comp (continuous_id.prodMk continuous_const)))
          |>.intervalIntegrable _ _
      have hsplit : (∫ t in (0 : ℝ)..s, ψ (E_cons (t, y'))) -
          (∫ t in (0 : ℝ)..s₀, ψ (E_cons (t, y₀))) =
          (∫ t in (0 : ℝ)..s₀, (ψ (E_cons (t, y')) - ψ (E_cons (t, y₀)))) +
            ∫ t in s₀..s, ψ (E_cons (t, y')) := by
        rw [intervalIntegral.integral_sub hc1 hc2,
          ← intervalIntegral.integral_add_adjacent_intervals hc1 hc3]
        ring
      rw [Real.dist_eq, hsplit]
      have hterm1 : |∫ t in (0 : ℝ)..s₀, (ψ (E_cons (t, y')) - ψ (E_cons (t, y₀)))| ≤
          (ε / (2 * (|s₀| + 2))) * |s₀| := by
        have h : ‖∫ t in (0 : ℝ)..s₀, (ψ (E_cons (t, y')) - ψ (E_cons (t, y₀)))‖ ≤
            (ε / (2 * (|s₀| + 2))) * |s₀ - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            refine (hδ₁_spec ?_).le
            have heq_d : dist (E_cons (t, y')) (E_cons (t, y₀)) = dist y' y₀ := by
              rw [dist_eq_norm, dist_eq_norm, ← map_sub]
              simp [E_cons, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
            rw [heq_d]
            exact hy_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        simpa [Real.norm_eq_abs] using h
      have hterm2 : |∫ t in s₀..s, ψ (E_cons (t, y'))| ≤ B' * |s - s₀| := by
        have h : ‖∫ t in s₀..s, ψ (E_cons (t, y'))‖ ≤ B' * |s - s₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            simpa [Real.norm_eq_abs] using hB' _
        simpa [Real.norm_eq_abs] using h
      have h1_lt : (ε / (2 * (|s₀| + 2))) * |s₀| < ε / 2 := by
        have hden : (0 : ℝ) < 2 * (|s₀| + 2) := by positivity
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden two_pos]
        nlinarith [abs_nonneg s₀]
      have h2_lt : B' * |s - s₀| < ε / 2 := by
        have hB'_pos : 0 < B' := by positivity
        calc B' * |s - s₀| < B' * δ := by gcongr
          _ ≤ B' * (ε / (2 * B')) := by gcongr; exact min_le_right _ _
          _ = ε / 2 := by field_simp
      calc |(∫ t in (0 : ℝ)..s₀, (ψ (E_cons (t, y')) - ψ (E_cons (t, y₀)))) +
              ∫ t in s₀..s, ψ (E_cons (t, y'))|
          ≤ |∫ t in (0 : ℝ)..s₀, (ψ (E_cons (t, y')) - ψ (E_cons (t, y₀)))| +
              |∫ t in s₀..s, ψ (E_cons (t, y'))| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hterm1.trans_lt h1_lt) (hterm2.trans_lt h2_lt)
        _ = ε := add_halves ε
  simpa [Function.comp_def] using hcomp.comp E_cons.symm.continuous

private lemma integral_axialAntideriv_mul_lineDeriv
    (ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ)) :
    ∫ x, axialAntideriv (⇑ψ) x *
        ⟪EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ),
          ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ =
      -∫ x, ψ x * φ x := by
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hinner : ∀ x, ⟪e₀, ∇ (φ : _ → ℝ) x⟫_ℝ =
      lineDeriv ℝ (φ : _ → ℝ) x e₀ := fun x ↦ by
    rw [real_inner_comm, inner_gradient_left,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  simp_rw [hinner]
  -- Transport both sides via `consMeasEquiv m : ℝ × ℝ^m ≃ᵐ ℝ^{m+1}`.
  set E_cons := consEquivL m
  have hmp := measurePreserving_consMeasEquiv m
  have hL : ∫ x, axialAntideriv (⇑ψ) x * lineDeriv ℝ (φ : _ → ℝ) x e₀ =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin m),
        axialAntideriv (⇑ψ) (E_cons p) * lineDeriv ℝ (φ : _ → ℝ) (E_cons p) e₀ := by
    rw [← hmp.integral_comp'
      (g := fun x ↦ axialAntideriv (⇑ψ) x * lineDeriv ℝ (φ : _ → ℝ) x e₀)]
    simp_rw [consMeasEquiv_apply]
    rfl
  have hR : ∫ x, ψ x * φ x =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin m), ψ (E_cons p) * φ (E_cons p) := by
    rw [← hmp.integral_comp' (g := fun x ↦ ψ x * φ x)]
    simp_rw [consMeasEquiv_apply]
    rfl
  rw [hL, hR]
  -- Choose `M > 0` so `tsupport φ ⊆ ball 0 M`.
  obtain ⟨M, hM_pos, hM_sub⟩ : ∃ M : ℝ, 0 < M ∧
      tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ⊆ ball 0 M := by
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
    refine ⟨max M 0 + 1, by positivity,
      hM.trans (closedBall_subset_ball (by linarith [le_max_left M 0]))⟩
  -- Both integrands are continuous with compact support, hence integrable on `ℝ × ℝ^m`.
  have hcont_h : Continuous (axialAntideriv (⇑ψ)) := continuous_axialAntideriv ψ
  have hsupp_L : HasCompactSupport
      (fun x ↦ axialAntideriv (⇑ψ) x * lineDeriv ℝ (φ : _ → ℝ) x e₀) :=
    (φ.hasCompactSupport.fderiv ℝ).mono fun x hx ↦ by
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h0
      apply hx
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, h0]
      simp
  have hcont_L : Continuous
      (fun x ↦ axialAntideriv (⇑ψ) x * lineDeriv ℝ (φ : _ → ℝ) x e₀) := by
    refine hcont_h.mul ?_
    have heq_ld : (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x e₀) =
        fun x ↦ fderiv ℝ (φ : _ → ℝ) x e₀ :=
      funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq_ld]
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint_L : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      axialAntideriv (⇑ψ) (E_cons p) *
        lineDeriv ℝ (φ : _ → ℝ) (E_cons p) e₀) volume := by
    have hcomp := (hmp.integrable_comp_emb (consMeasEquiv m).measurableEmbedding).2
      (hcont_L.integrable_of_hasCompactSupport hsupp_L)
    simpa [Function.comp_def, consMeasEquiv_apply, E_cons] using hcomp
  have hint_R : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      ψ (E_cons p) * φ (E_cons p)) volume := by
    have hcomp := (hmp.integrable_comp_emb (consMeasEquiv m).measurableEmbedding).2
      ((ψ.continuous.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left)
    simpa [Function.comp_def, consMeasEquiv_apply, E_cons] using hcomp
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_L, integral_prod_symm _ hint_R,
    ← integral_neg]
  refine integral_congr_ae (.of_forall fun y' ↦ ?_)
  -- For fixed `y'`, apply 1D integration by parts on `[-M, M]`.
  set u1 : ℝ → ℝ := fun s ↦ axialAntideriv (⇑ψ) (E_cons (s, y'))
  set v1 : ℝ → ℝ := fun s ↦ φ (E_cons (s, y'))
  set u1' : ℝ → ℝ := fun s ↦ ψ (E_cons (s, y'))
  set v1' : ℝ → ℝ := fun s ↦ lineDeriv ℝ (φ : _ → ℝ) (E_cons (s, y')) e₀
  have hu1_deriv : ∀ s, HasDerivAt u1 (u1' s) s := fun s ↦ by
    have hfun : u1 = fun t ↦ ∫ r in (0 : ℝ)..t, u1' r := funext fun t ↦
      axialAntideriv_eq_cons (⇑ψ) t y'
    rw [hfun]
    have hc : Continuous u1' :=
      ψ.continuous.comp (E_cons.continuous.comp (continuous_id.prodMk continuous_const))
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
  have hv1_deriv : ∀ s, HasDerivAt v1 (v1' s) s := fun s ↦ by
    have hpath : HasDerivAt (fun t : ℝ ↦ E_cons (t, y')) e₀ s := by
      have hlin : (fun t : ℝ ↦ E_cons (t, y')) = fun t ↦ t • e₀ + E_cons (0, y') := by
        funext t
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;>
          simp [E_cons, e₀, EuclideanSpace.single]
      rw [hlin]
      simpa using ((hasDerivAt_id s).smul_const e₀).add_const (E_cons (0, y'))
    have hcomp : HasDerivAt (fun t ↦ φ (E_cons (t, y')))
        (fderiv ℝ (φ : _ → ℝ) (E_cons (s, y')) e₀) s :=
      (φ.contDiff.differentiable (by simp) (E_cons (s, y'))).hasFDerivAt.comp_hasDerivAt s hpath
    rw [show v1' s = fderiv ℝ (φ : _ → ℝ) (E_cons (s, y')) e₀ from
      (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
    exact hcomp
  have hv1_vanish : ∀ s, M ≤ |s| → v1 s = 0 ∧ v1' s = 0 := fun s hs ↦ by
    have hnot : E_cons (s, y') ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      intro hmem
      have hball := hM_sub hmem
      rw [mem_ball_zero_iff] at hball
      have hcoord : |s| ≤ ‖E_cons (s, y')‖ := by
        have := PiLp.norm_apply_le (E_cons (s, y')) (0 : Fin (m + 1))
        simpa [E_cons, Real.norm_eq_abs] using this
      linarith
    exact ⟨image_eq_zero_of_notMem_tsupport (f := (φ : _ → ℝ)) hnot,
      by simp [v1', lineDeriv_of_notMem_tsupport hnot]⟩
  have hsupp_u1v1' : ∫ s : ℝ, u1 s * v1' s = ∫ s in (-M)..M, u1 s * v1' s := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have : M ≤ |s| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with h | h
      · exact (le_abs_self (-s)).trans_eq (abs_neg s) |>.trans' (by linarith)
      · exact h.le.trans (le_abs_self s)
    simp [(hv1_vanish s this).2]
  have hsupp_u1'v1 : ∫ s : ℝ, u1' s * v1 s = ∫ s in (-M)..M, u1' s * v1 s := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have : M ≤ |s| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with h | h
      · exact (le_abs_self (-s)).trans_eq (abs_neg s) |>.trans' (by linarith)
      · exact h.le.trans (le_abs_self s)
    simp [(hv1_vanish s this).1]
  change ∫ s : ℝ, u1 s * v1' s = -(∫ s : ℝ, u1' s * v1 s)
  rw [hsupp_u1v1', hsupp_u1'v1]
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -M) (b := M)
    (fun s _ ↦ hu1_deriv s) (fun s _ ↦ hv1_deriv s)
    ((ψ.continuous.comp (E_cons.continuous.comp (continuous_id.prodMk continuous_const)))
      |>.intervalIntegrable _ _)
    ((by
      have hc : Continuous v1' := by
        have heq_v1' : v1' = fun s ↦ fderiv ℝ (φ : _ → ℝ) (E_cons (s, y')) e₀ :=
          funext fun s ↦ (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv
        rw [heq_v1']
        exact ((φ.contDiff.continuous_fderiv (by simp)).comp
          (E_cons.continuous.comp (continuous_id.prodMk continuous_const))).clm_apply
            continuous_const
      exact hc.intervalIntegrable _ _))
  have hM1 : v1 M = 0 := (hv1_vanish M (by rw [abs_of_pos hM_pos])).1
  have hM2 : v1 (-M) = 0 := (hv1_vanish (-M) (by rw [abs_neg, abs_of_pos hM_pos])).1
  rw [hM1, hM2] at hibp1
  linarith

/-- **Divergence lifting `L^{2(m+1)}(B(0, R)) → C^{0,1/2}(B(0, R); ℝ^{m+1})`.**
For every `m : ℕ` and `R > 0`, there exists `C > 0` such that every `F ∈ L^{2(m+1)}(B(0, R))`
admits a vector field `G` on `B(0, R)` with `‖G x‖ ≤ C ‖F‖_{L^{2(m+1)}(B(0, R))}` for
`x ∈ B(0, R)`, `HolderOnWith (C ‖F‖_{L^{2(m+1)}(B(0, R))}).toNNReal (1 / 2) G (B(0, R))`, and
`∫_{B(0, R)} ⟨G, ∇φ⟩ = ∫_{B(0, R)} F φ` for every `φ ∈ 𝓓(B(0, R), ℝ)`. -/
theorem exists_holderOnWith_divergenceLift_ball (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      MemLp F (2 * (m + 1) : ℕ)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) →
      ∃ G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          ‖G x‖ ≤ C * (eLpNorm F (2 * (m + 1) : ℕ)
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))).toReal) ∧
        HolderOnWith
          (C * (eLpNorm F (2 * (m + 1) : ℕ)
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))).toReal).toNNReal
          (1 / 2) G (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) ∧
        ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
            ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, F x * φ x := by
  set p : ℝ≥0∞ := ((2 * (m + 1) : ℕ) : ℝ≥0∞)
  have hp_top : p ≠ ⊤ := ENNReal.natCast_ne_top _
  have hp1 : 1 ≤ p := by
    change (1 : ℝ≥0∞) ≤ ((2 * (m + 1) : ℕ) : ℝ≥0∞)
    exact_mod_cast (show 1 ≤ 2 * (m + 1) by omega)
  obtain ⟨C₀, hC₀, hres⟩ := exists_resolvent_c1Half_bound m
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  set C : ℝ := C₀ * (1 + R + √(2 * R))
  have hC : 0 < C := by positivity
  -- Define the linear lift `L(f) = ∇ψ - axialAntideriv ψ • e₀` on Schwartz space.
  let liftS (f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun x ↦
    ∇ (SchwartzMap.laplacianResolvent (1 : ℝ) f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
      axialAntideriv (⇑(SchwartzMap.laplacianResolvent (1 : ℝ) f)) x • e₀
  -- Linearity of `liftS` on subtraction.
  have hliftS_sub : ∀ (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))
      (x : EuclideanSpace ℝ (Fin (m + 1))),
      liftS (f₁ - f₂) x = liftS f₁ x - liftS f₂ x := by
    intro f₁ f₂ x
    set ψ₁ := SchwartzMap.laplacianResolvent (1 : ℝ) f₁
    set ψ₂ := SchwartzMap.laplacianResolvent (1 : ℝ) f₂
    have hψ_sub : SchwartzMap.laplacianResolvent (1 : ℝ) (f₁ - f₂) = ψ₁ - ψ₂ :=
      map_sub _ _ _
    have hgrad_sub :
        ∇ ((ψ₁ - ψ₂ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) : _ → ℝ) x =
          ∇ (ψ₁ : _ → ℝ) x - ∇ (ψ₂ : _ → ℝ) x := by
      have hfun : ((ψ₁ - ψ₂ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) : _ → ℝ) =
          (ψ₁ : _ → ℝ) - (ψ₂ : _ → ℝ) := rfl
      rw [hfun, TauCeti.gradient_sub ψ₁.differentiableAt ψ₂.differentiableAt]
    have hanti_sub : axialAntideriv (⇑(ψ₁ - ψ₂)) x =
        axialAntideriv (⇑ψ₁) x - axialAntideriv (⇑ψ₂) x := by
      simp only [axialAntideriv, sub_apply]
      exact intervalIntegral.integral_sub
        ((ψ₁.continuous.comp (by fun_prop)).intervalIntegrable _ _)
        ((ψ₂.continuous.comp (by fun_prop)).intervalIntegrable _ _)
    simp only [liftS, hψ_sub, hgrad_sub, hanti_sub, sub_smul]
    abel
  -- Norm and `1/2`-Hölder bounds for `liftS f` on `ball 0 R`.
  have hliftS_bdd : ∀ (f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)),
      let N := (eLpNorm (⇑f) p volume).toReal
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖liftS f x‖ ≤ C * N) ∧
      HolderOnWith (C * N).toNNReal (1 / 2) (liftS f)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) := by
    intro f
    set ψ := SchwartzMap.laplacianResolvent (1 : ℝ) f
    set N := (eLpNorm (⇑f) p volume).toReal
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    obtain ⟨hψ_sup, hψ_hol, hg_sup, hg_hol⟩ := hres f
    have hN_eq : (eLpNorm (⇑f) (2 * (m + 1) : ℕ) volume).toReal = N := by
      simp [N, p]
    rw [hN_eq] at hψ_sup hψ_hol hg_sup hg_hol
    have hanti_sup : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        |axialAntideriv (⇑ψ) x| ≤ R * (C₀ * N) := by
      intro x hx
      have hx0 : |x 0| ≤ R := by
        have h1 : |x 0| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        exact h1.trans (mem_ball_zero_iff.1 hx).le
      have h : ‖∫ t in (0 : ℝ)..(x 0), ψ (x + (t - x 0) • e₀)‖ ≤
          (C₀ * N) * |x 0 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
          simpa [Real.norm_eq_abs] using hψ_sup _
      rw [Real.norm_eq_abs, sub_zero] at h
      calc |axialAntideriv (⇑ψ) x|
          ≤ C₀ * N * |x 0| := h
        _ ≤ C₀ * N * R := mul_le_mul_of_nonneg_left hx0 (by positivity)
        _ = R * (C₀ * N) := by ring
    have hanti_hol : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        |axialAntideriv (⇑ψ) x - axialAntideriv (⇑ψ) y| ≤
          (R + √(2 * R)) * (C₀ * N) * dist x y ^ (1 / 2 : ℝ) := by
      intro x hx y hy
      have hx0 : |x 0| ≤ R := by
        have h1 : |x 0| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        exact h1.trans (mem_ball_zero_iff.1 hx).le
      have hxy_le : dist x y ≤ 2 * R := by
        calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
          _ ≤ R + R := add_le_add (mem_ball.1 hx).le
              (by rw [dist_comm]; exact (mem_ball.1 hy).le)
          _ = 2 * R := by ring
      have hdiff0 : |x 0 - y 0| ≤ dist x y := by
        rw [dist_eq_norm]
        have h := PiLp.norm_apply_le (x - y) 0
        simpa [Real.norm_eq_abs] using h
      have hperp : ∀ t : ℝ,
          dist (x + (t - x 0) • e₀) (y + (t - y 0) • e₀) ≤ dist x y := fun t ↦ by
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have h0 : (x + (t - x 0) • e₀ - (y + (t - y 0) • e₀)) 0 = 0 := by
            simp [e₀, EuclideanSpace.single]
          rw [h0, norm_zero, zero_pow two_ne_zero]
          positivity
        · simp [e₀, EuclideanSpace.single]
      have hc1 : IntervalIntegrable (fun t ↦ ψ (x + (t - x 0) • e₀)) volume 0 (x 0) :=
        (ψ.continuous.comp (by fun_prop)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun t ↦ ψ (y + (t - y 0) • e₀)) volume 0 (x 0) :=
        (ψ.continuous.comp (by fun_prop)).intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun t ↦ ψ (y + (t - y 0) • e₀)) volume (x 0) (y 0) :=
        (ψ.continuous.comp (by fun_prop)).intervalIntegrable _ _
      have hsplit : axialAntideriv (⇑ψ) x - axialAntideriv (⇑ψ) y =
          (∫ t in (0 : ℝ)..(x 0), (ψ (x + (t - x 0) • e₀) - ψ (y + (t - y 0) • e₀))) -
            ∫ t in (x 0)..(y 0), ψ (y + (t - y 0) • e₀) := by
        simp only [axialAntideriv]
        rw [intervalIntegral.integral_sub hc1 hc2,
          ← intervalIntegral.integral_add_adjacent_intervals hc2 hc3]
        ring
      rw [hsplit]
      have h1 : |∫ t in (0 : ℝ)..(x 0),
          (ψ (x + (t - x 0) • e₀) - ψ (y + (t - y 0) • e₀))| ≤
          R * (C₀ * N * dist x y ^ (1 / 2 : ℝ)) := by
        have hint : ‖∫ t in (0 : ℝ)..(x 0),
            (ψ (x + (t - x 0) • e₀) - ψ (y + (t - y 0) • e₀))‖ ≤
            (C₀ * N * dist x y ^ (1 / 2 : ℝ)) * |x 0 - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            have hH := hψ_hol.dist_le (x + (t - x 0) • e₀) (y + (t - y 0) • e₀)
            rw [Real.coe_toNNReal _ (by positivity)] at hH
            have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
            rw [hhalf] at hH
            refine hH.trans ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg (hperp t) (by norm_num)) (by positivity)
        rw [Real.norm_eq_abs, sub_zero] at hint
        calc |∫ t in (0 : ℝ)..(x 0),
                (ψ (x + (t - x 0) • e₀) - ψ (y + (t - y 0) • e₀))|
            ≤ C₀ * N * dist x y ^ (1 / 2 : ℝ) * |x 0| := hint
          _ ≤ C₀ * N * dist x y ^ (1 / 2 : ℝ) * R :=
              mul_le_mul_of_nonneg_left hx0 (by positivity)
          _ = R * (C₀ * N * dist x y ^ (1 / 2 : ℝ)) := by ring
      have h2 : |∫ t in (x 0)..(y 0), ψ (y + (t - y 0) • e₀)| ≤
          √(2 * R) * (C₀ * N) * dist x y ^ (1 / 2 : ℝ) := by
        have hint : ‖∫ t in (x 0)..(y 0), ψ (y + (t - y 0) • e₀)‖ ≤
            (C₀ * N) * |y 0 - x 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            simpa [Real.norm_eq_abs] using hψ_sup _
        rw [Real.norm_eq_abs, abs_sub_comm] at hint
        have hrpow : dist x y ≤ √(2 * R) * dist x y ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          have h12 : dist x y = dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add' dist_nonneg (by norm_num)]
            norm_num
          conv_lhs => rw [h12]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow dist_nonneg hxy_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
            (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) _)
        calc |∫ t in (x 0)..(y 0), ψ (y + (t - y 0) • e₀)|
            ≤ C₀ * N * |x 0 - y 0| := hint
          _ ≤ C₀ * N * dist x y := mul_le_mul_of_nonneg_left hdiff0 (by positivity)
          _ ≤ C₀ * N * (√(2 * R) * dist x y ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ = √(2 * R) * (C₀ * N) * dist x y ^ (1 / 2 : ℝ) := by ring
      calc |(∫ t in (0 : ℝ)..(x 0),
                (ψ (x + (t - x 0) • e₀) - ψ (y + (t - y 0) • e₀))) -
              ∫ t in (x 0)..(y 0), ψ (y + (t - y 0) • e₀)|
          ≤ |∫ t in (0 : ℝ)..(x 0),
                (ψ (x + (t - x 0) • e₀) - ψ (y + (t - y 0) • e₀))| +
              |∫ t in (x 0)..(y 0), ψ (y + (t - y 0) • e₀)| := abs_sub _ _
        _ ≤ R * (C₀ * N * dist x y ^ (1 / 2 : ℝ)) +
              √(2 * R) * (C₀ * N) * dist x y ^ (1 / 2 : ℝ) := add_le_add h1 h2
        _ = (R + √(2 * R)) * (C₀ * N) * dist x y ^ (1 / 2 : ℝ) := by ring
    refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · calc ‖liftS f x‖
          ≤ ‖∇ (ψ : _ → ℝ) x‖ + ‖axialAntideriv (⇑ψ) x • e₀‖ :=
            norm_sub_le _ _
        _ = ‖∇ (ψ : _ → ℝ) x‖ + |axialAntideriv (⇑ψ) x| := by
            rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
        _ ≤ C₀ * N + R * (C₀ * N) := add_le_add (hg_sup x) (hanti_sup x hx)
        _ ≤ C * N := by
            have : (0 : ℝ) ≤ √(2 * R) * (C₀ * N) := by positivity
            simp only [C]; linarith
    · rw [dist_eq_norm]
      have hsub_eq : liftS f x - liftS f y =
          (∇ (ψ : _ → ℝ) x - ∇ (ψ : _ → ℝ) y) -
            (axialAntideriv (⇑ψ) x - axialAntideriv (⇑ψ) y) • e₀ := by
        simp only [liftS, sub_smul]; abel
      rw [hsub_eq, Real.coe_toNNReal _ (by positivity)]
      have hg_d : ‖∇ (ψ : _ → ℝ) x - ∇ (ψ : _ → ℝ) y‖ ≤
          C₀ * N * dist x y ^ (1 / 2 : ℝ) := by
        have h := hg_hol.dist_le x y
        rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
        have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
        rwa [hhalf] at h
      have hhalf' : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [hhalf']
      calc ‖(∇ (ψ : _ → ℝ) x - ∇ (ψ : _ → ℝ) y) -
              (axialAntideriv (⇑ψ) x - axialAntideriv (⇑ψ) y) • e₀‖
          ≤ ‖∇ (ψ : _ → ℝ) x - ∇ (ψ : _ → ℝ) y‖ +
              |axialAntideriv (⇑ψ) x - axialAntideriv (⇑ψ) y| := by
            refine (norm_sub_le _ _).trans_eq ?_
            rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
        _ ≤ C₀ * N * dist x y ^ (1 / 2 : ℝ) +
              (R + √(2 * R)) * (C₀ * N) * dist x y ^ (1 / 2 : ℝ) :=
            add_le_add hg_d (hanti_hol x hx y hy)
        _ = C * N * dist x y ^ (1 / 2 : ℝ) := by simp only [C]; ring
  -- Weak divergence identity on Schwartz functions.
  have hliftS_weak : ∀ (f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))
      (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ)),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        ⟪liftS f x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, f x * φ x := by
    intro f φ
    set ψ := SchwartzMap.laplacianResolvent (1 : ℝ) f
    let φ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ) :=
      TestFunction.monoCLM ℝ φ
    have hφ_coe : (φ_top : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = (φ : _ → ℝ) := by
      simp [φ_top]
    have hts : tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ⊆ ball 0 R :=
      φ.tsupport_subset
    rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ (liftS f) hts]
    have hRHS : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, f x * φ x =
        ∫ x, f x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts h))]
    rw [hRHS]
    -- Split `⟪∇ψ - h e₀, ∇φ⟫ = ⟪∇ψ, ∇φ⟫ - h ⟪e₀, ∇φ⟫`.
    have hsplit_int : ∫ x, ⟪liftS f x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        (∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ (φ : _ → ℝ) x⟫_ℝ) -
          ∫ x, axialAntideriv (⇑ψ) x * ⟪e₀, ∇ (φ : _ → ℝ) x⟫_ℝ := by
      have h1 : Integrable (fun x ↦ ⟪∇ (ψ : _ → ℝ) x, ∇ (φ : _ → ℝ) x⟫_ℝ)
          volume := by
        refine (((ψ.smooth ⊤).continuous_gradient (by simp)).inner
          (φ.contDiff.continuous_gradient (by simp))).integrable_of_hasCompactSupport ?_
        exact (φ.hasCompactSupport.fderiv ℝ).mono fun x hx ↦ by
          simp only [Function.mem_support, ne_eq] at hx ⊢
          intro h0; apply hx; simp [gradient, h0]
      have h2 : Integrable
          (fun x ↦ axialAntideriv (⇑ψ) x * ⟪e₀, ∇ (φ : _ → ℝ) x⟫_ℝ) volume := by
        have hsupp : HasCompactSupport
            (fun x ↦ axialAntideriv (⇑ψ) x * ⟪e₀, ∇ (φ : _ → ℝ) x⟫_ℝ) :=
          (φ.hasCompactSupport.fderiv ℝ).mono fun x hx ↦ by
            simp only [Function.mem_support, ne_eq] at hx ⊢
            intro h0; apply hx; simp [gradient, h0]
        refine (Continuous.integrable_of_hasCompactSupport ?_ hsupp)
        exact (continuous_axialAntideriv ψ).mul
          (continuous_const.inner (φ.contDiff.continuous_gradient (by simp)))
      simp_rw [liftS, inner_sub_left, real_inner_smul_left]
      exact integral_sub h1 h2
    rw [hsplit_int]
    -- First term: `∫ ⟨∇ψ, ∇φ⟩ = -∫ (Δψ) φ`.
    set φS : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ) :=
      φ.hasCompactSupport.toSchwartzMap φ.contDiff
    have hφS : ∀ x, φS x = φ x := HasCompactSupport.toSchwartzMap_toFun _ _
    have hgrad_ibp : ∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        -∫ x, (Δ ψ) x * φ x := by
      set b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
      have hgreen := SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum (μ := volume)
        b φS ψ (ContinuousLinearMap.mul ℝ ℝ)
      simp only [ContinuousLinearMap.mul_apply'] at hgreen
      have hInt_pair : ∀ i, Integrable (fun x ↦ (∂_{b i} φS) x * (∂_{b i} ψ) x) volume :=
        fun i ↦ (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
          (∂_{b i} φS) (∂_{b i} ψ)).integrable.congr (.of_forall fun x ↦ by simp)
      have hL_eq : ∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ (φ : _ → ℝ) x⟫_ℝ =
          ∑ i, ∫ x, (∂_{b i} φS) x * (∂_{b i} ψ) x := by
        rw [← integral_finsetSum _ fun i _ ↦ hInt_pair i]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
          show (φS : _ → ℝ) = (φ : _ → ℝ) from funext hφS,
          ← inner_gradient_left, ← inner_gradient_left,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp [b, dotProduct]
      have hgreen' : ∑ i, ∫ x, (∂_{b i} φS) x * (∂_{b i} ψ) x =
          -∫ x, φS x * (Δ ψ) x := by linarith
      rw [hL_eq, hgreen']
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφS, mul_comm]
    have hanti_ibp : ∫ x, axialAntideriv (⇑ψ) x * ⟪e₀, ∇ (φ : _ → ℝ) x⟫_ℝ =
        -∫ x, ψ x * φ x := by
      simpa [hφ_coe] using integral_axialAntideriv_mul_lineDeriv ψ φ_top
    rw [hgrad_ibp, hanti_ibp, sub_neg_eq_add]
    have hIntΔ : Integrable (fun x ↦ (Δ ψ) x * φ x) volume :=
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (Δ ψ) φS).integrable.congr
        (.of_forall fun x ↦ by dsimp only; simp [hφS])
    have hIntψ : Integrable (fun x ↦ ψ x * φ x) volume :=
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) ψ φS).integrable.congr
        (.of_forall fun x ↦ by dsimp only; simp [hφS])
    have hIntΔ_neg : Integrable (fun x ↦ -((Δ ψ) x * φ x)) volume := hIntΔ.neg
    rw [← integral_neg, ← integral_add hIntΔ_neg hIntψ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hx := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ) ↦ u x)
      (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul one_pos f)
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, one_mul] at hx
    rw [← hx]
    ring
  -- Density extension from Schwartz functions to any `F ∈ L^{2(m+1)}(ball 0 R)`.
  refine ⟨C, hC, fun {F} hF ↦ ?_⟩
  set Fext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R).indicator F
  have hFext_mem : MemLp Fext p volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hF
  have hFext_eLp : eLpNorm Fext p volume =
      eLpNorm F p (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet
  -- Approximate `Fext` in `L^p(volume)` by a sequence of Schwartz functions `fk`.
  have hex_seq : ∀ k : ℕ, ∃ f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ),
      (eLpNorm (⇑f - Fext) p volume).toReal ≤ (1 : ℝ) / (k + 1) := fun k ↦ by
    obtain ⟨g, hg1, hg2, hg3⟩ := hFext_mem.exist_eLpNorm_sub_le hp_top hp1
      (show (0 : ℝ) < 1 / (k + 1) by positivity)
    refine ⟨hg1.toSchwartzMap hg2, ?_⟩
    have heq : (⇑(hg1.toSchwartzMap hg2) : _ → ℝ) - Fext = -(Fext - g) := by
      ext z; simp [HasCompactSupport.toSchwartzMap_toFun]
    rw [heq, eLpNorm_neg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg3
  choose fk hfk_eLp using hex_seq
  have hfk_tendsto :
      Tendsto (fun k ↦ (eLpNorm (⇑(fk k) - Fext) p volume).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hfk_eLp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hfk_norm_tendsto :
      Tendsto (fun k ↦ (eLpNorm (⇑(fk k)) p volume).toReal) atTop
        (𝓝 (eLpNorm F p
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))).toReal) := by
    rw [← hFext_eLp, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hfin1 : eLpNorm (⇑(fk k) - Fext) p volume ≠ ⊤ :=
      ((fk k).memLp p volume |>.sub hFext_mem).eLpNorm_ne_top
    have hfinF : eLpNorm Fext p volume ≠ ⊤ := hFext_mem.eLpNorm_ne_top
    have hfink : eLpNorm (⇑(fk k)) p volume ≠ ⊤ := ((fk k).memLp p volume).eLpNorm_ne_top
    have hle1 : (eLpNorm (⇑(fk k)) p volume).toReal ≤
        (eLpNorm Fext p volume).toReal + (eLpNorm (⇑(fk k) - Fext) p volume).toReal := by
      have htri : eLpNorm (⇑(fk k)) p volume ≤
          eLpNorm Fext p volume + eLpNorm (⇑(fk k) - Fext) p volume := by
        have hrew : (⇑(fk k) : _ → ℝ) = Fext + (⇑(fk k) - Fext) := by ext z; simp
        conv_lhs => rw [hrew]
        exact eLpNorm_add_le hp1
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinF, hfin1⟩) htri
      rwa [ENNReal.toReal_add hfinF hfin1] at h
    have hle2 : (eLpNorm Fext p volume).toReal ≤
        (eLpNorm (⇑(fk k)) p volume).toReal + (eLpNorm (⇑(fk k) - Fext) p volume).toReal := by
      have htri : eLpNorm Fext p volume ≤
          eLpNorm (⇑(fk k)) p volume + eLpNorm (⇑(fk k) - Fext) p volume := by
        have hrew : Fext = ⇑(fk k) - (⇑(fk k) - Fext) := by ext z; simp
        conv_lhs => rw [hrew]
        exact eLpNorm_sub_le hp1
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfink, hfin1⟩) htri
      rwa [ENNReal.toReal_add hfink hfin1] at h
    have habs : |(eLpNorm (⇑(fk k)) p volume).toReal - (eLpNorm Fext p volume).toReal| ≤
        (eLpNorm (⇑(fk k) - Fext) p volume).toReal :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hstep : (1 : ℝ) / (k + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    exact (habs.trans (hfk_eLp k)).trans_lt (hstep.trans_lt hK)
  -- `liftS (fk k)` is uniformly Cauchy on `ball 0 R`.
  have hcauchy_pt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      CauchySeq (fun k ↦ liftS (fk k) x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * C) by positivity)
    refine ⟨K, fun j hj l hl ↦ ?_⟩
    rw [dist_eq_norm, ← hliftS_sub]
    have hdiff_lp : (eLpNorm (⇑(fk j - fk l)) p volume).toReal ≤ 2 / ((K : ℝ) + 1) := by
      have h1 : eLpNorm (⇑(fk j - fk l)) p volume ≤
          eLpNorm (⇑(fk j) - Fext) p volume + eLpNorm (⇑(fk l) - Fext) p volume := by
        have hrew : (⇑(fk j - fk l) : _ → ℝ) = (⇑(fk j) - Fext) - (⇑(fk l) - Fext) := by
          ext z; simp
        rw [hrew]
        exact eLpNorm_sub_le hp1
      have hfin1 : eLpNorm (⇑(fk j) - Fext) p volume ≠ ⊤ :=
        ((fk j).memLp p volume |>.sub hFext_mem).eLpNorm_ne_top
      have hfin2 : eLpNorm (⇑(fk l) - Fext) p volume ≠ ⊤ :=
        ((fk l).memLp p volume |>.sub hFext_mem).eLpNorm_ne_top
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) h1
      rw [ENNReal.toReal_add hfin1 hfin2] at h2
      have hj' : (1 : ℝ) / (j + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
      have hl' : (1 : ℝ) / (l + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hl)
      have hadd : (1 : ℝ) / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) = 2 / ((K : ℝ) + 1) := by ring
      linarith [hfk_eLp j, hfk_eLp l]
    calc ‖liftS (fk j - fk l) x‖ ≤ C * (eLpNorm (⇑(fk j - fk l)) p volume).toReal :=
          (hliftS_bdd (fk j - fk l)).1 x hx
      _ ≤ C * (2 / ((K : ℝ) + 1)) := by gcongr
      _ = 2 * C * (1 / ((K : ℝ) + 1)) := by ring
      _ < 2 * C * (ε / (2 * C)) := by gcongr
      _ = ε := by field_simp
  -- Define pointwise limit `G x` on `ball 0 R`.
  let G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ limUnder atTop (fun k ↦ liftS (fk k) x)
  have hG_lim : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      Tendsto (fun k ↦ liftS (fk k) x) atTop (𝓝 (G x)) := fun x hx ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy_pt x hx))
  have hG_unif : TendstoUniformlyOn (fun k ↦ liftS (fk k)) G atTop
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * C) by positivity)
    refine Filter.eventually_atTop.2 ⟨K, fun k hk x hx ↦ ?_⟩
    have hle : dist (G x) (liftS (fk k) x) ≤ C * (2 / ((K : ℝ) + 1)) := by
      refine le_of_tendsto ((hG_lim x hx).dist tendsto_const_nhds) ?_
      refine Filter.eventually_atTop.2 ⟨K, fun j hj ↦ ?_⟩
      rw [dist_eq_norm, ← hliftS_sub]
      have hdiff_lp : (eLpNorm (⇑(fk j - fk k)) p volume).toReal ≤ 2 / ((K : ℝ) + 1) := by
        have h1 : eLpNorm (⇑(fk j - fk k)) p volume ≤
            eLpNorm (⇑(fk j) - Fext) p volume + eLpNorm (⇑(fk k) - Fext) p volume := by
          have hrew : (⇑(fk j - fk k) : _ → ℝ) = (⇑(fk j) - Fext) - (⇑(fk k) - Fext) := by
            ext z; simp
          rw [hrew]; exact eLpNorm_sub_le hp1
        have hfin1 := ((fk j).memLp p volume |>.sub hFext_mem).eLpNorm_ne_top
        have hfin2 := ((fk k).memLp p volume |>.sub hFext_mem).eLpNorm_ne_top
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) h1
        rw [ENNReal.toReal_add hfin1 hfin2] at h2
        have hj' : (1 : ℝ) / (j + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
        have hk' : (1 : ℝ) / (k + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
        have hadd : (1 : ℝ) / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) =
            2 / ((K : ℝ) + 1) := by ring
        linarith [hfk_eLp j, hfk_eLp k]
      exact ((hliftS_bdd (fk j - fk k)).1 x hx).trans (mul_le_mul_of_nonneg_left hdiff_lp hC.le)
    calc dist (G x) (liftS (fk k) x) ≤ C * (2 / ((K : ℝ) + 1)) := hle
      _ = 2 * C * (1 / ((K : ℝ) + 1)) := by ring
      _ < 2 * C * (ε / (4 * C)) := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x hx
    exact le_of_tendsto_of_tendsto ((hG_lim x hx).norm) (hfk_norm_tendsto.const_mul C)
      (.of_forall fun k ↦ (hliftS_bdd (fk k)).1 x hx)
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    refine le_of_tendsto_of_tendsto ((hG_lim x hx).dist (hG_lim y hy))
      ((hfk_norm_tendsto.const_mul C).mul_const (dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)))
      (.of_forall fun k ↦ ?_)
    have hH := (hliftS_bdd (fk k)).2.dist_le hx hy
    rwa [Real.coe_toNNReal _ (by positivity)] at hH
  · intro φ
    have hLHS : Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        ⟪liftS (fk k) x, ∇ (φ : _ → ℝ) x⟫_ℝ) atTop
        (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          ⟪G x, ∇ (φ : _ → ℝ) x⟫_ℝ)) := by
      -- Dominated convergence on `ball 0 R` using uniform convergence + bounded `∇φ`.
      obtain ⟨Mφ₀, hMφ₀⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R).exists_bound_of_continuousOn
          (φ.contDiff.continuous_gradient (by simp)).continuousOn
      set Mφ := max Mφ₀ 0
      have hgradφ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          ‖∇ (φ : _ → ℝ) x‖ ≤ Mφ := fun x hx ↦
        (hMφ₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      obtain ⟨Nsup, hNsup⟩ :
          ∃ Nsup : ℝ, ∀ k, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
            ‖liftS (fk k) x‖ ≤ Nsup := by
        obtain ⟨B, hB⟩ := hfk_norm_tendsto.isBoundedUnder_le
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 hB
        set Bmax := max B (Finset.sup' (Finset.range (K₀ + 1)) ⟨0, by simp⟩
          fun k ↦ (eLpNorm (⇑(fk k)) p volume).toReal)
        refine ⟨C * Bmax, fun k x hx ↦ ((hliftS_bdd (fk k)).1 x hx).trans
          (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
        by_cases hk : K₀ ≤ k
        · exact (hK₀ k hk).trans (le_max_left _ _)
        · exact (Finset.le_sup' (f := fun j ↦ (eLpNorm (⇑(fk j)) p volume).toReal)
            (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Nsup * Mφ) ?_ ?_ ?_ ?_
      · intro k
        exact (((hliftS_bdd (fk k)).2.continuousOn (by norm_num)).inner
          (φ.contDiff.continuous_gradient (by simp)).continuousOn).aestronglyMeasurable
          measurableSet_ball
      · exact integrableOn_const (hs := measure_ball_lt_top.ne)
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hNsup k x hx) (hgradφ x hx) (norm_nonneg _)
            ((norm_nonneg _).trans (hNsup k x hx)))
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact (hG_lim x hx).inner tendsto_const_nhds
    have hRHS : Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        fk k x * φ x) atTop
        (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, F x * φ x)) := by
      -- Bound `∫_B |fk k - F| * |φ|` via `‖φ‖_∞ * vol(B)^{1-1/p} * ‖fk k - F‖_{L^p}`.
      set B := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R
      have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [B] using measure_ball_lt_top⟩
      obtain ⟨Mφ₀, hMφ₀⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R).exists_bound_of_continuousOn
          φ.continuous.continuousOn
      set Mφ := max Mφ₀ 0
      have hMφ : 0 ≤ Mφ := le_max_right _ _
      have hφ_bdd : ∀ x ∈ B, |φ x| ≤ Mφ := fun x hx ↦
        (Real.norm_eq_abs (φ x) ▸ hMφ₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      have hF_int : IntegrableOn (fun x ↦ F x * φ x) B volume := by
        refine (((hF.integrable hp1).mono_measure le_rfl).bdd_mul (c := Mφ)
          φ.continuous.aestronglyMeasurable ?_).congr (.of_forall fun x ↦ mul_comm _ _)
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        simpa [Real.norm_eq_abs] using hφ_bdd x hx
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hvol_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
      set V := (volume B).toReal ^ (1 - 1 / p.toReal)
      have hlim_zero : Tendsto (fun k ↦ Mφ * V * (eLpNorm (⇑(fk k) - Fext) p volume).toReal)
          atTop (𝓝 0) := by simpa using hfk_tendsto.const_mul (Mφ * V)
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hlim_zero) ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hfk_int : IntegrableOn (fun x ↦ fk k x * φ x) B volume :=
        (((fk k).continuous.mul φ.continuous).continuousOn).integrableOn_compact
          (isCompact_closedBall 0 R) |>.mono_set ball_subset_closedBall
      rw [Real.dist_eq, ← integral_sub hfk_int hF_int]
      have hsub_le : |∫ x in B, (fk k x * φ x - F x * φ x)| ≤
          Mφ * ∫ x in B, |fk k x - F x| := by
        calc |∫ x in B, (fk k x * φ x - F x * φ x)|
            ≤ ∫ x in B, |fk k x * φ x - F x * φ x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in B, Mφ * |fk k x - F x| := by
              refine integral_mono_ae (hfk_int.sub hF_int).abs
                ((((((fk k).memLp p volume).restrict _).integrable hp1).sub
                  (hF.integrable hp1)).abs.const_mul Mφ) ?_
              filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
              rw [← sub_mul, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hφ_bdd x hx) (abs_nonneg _)
          _ = Mφ * ∫ x in B, |fk k x - F x| := integral_const_mul _ _
      have hL1_le_Lp : ∫ x in B, |fk k x - F x| ≤
          V * (eLpNorm (⇑(fk k) - Fext) p volume).toReal := by
        have h1 : eLpNorm (⇑(fk k) - F) 1 (volume.restrict B) ≤
            volume B ^ (1 - (p.toReal)⁻¹) * eLpNorm (⇑(fk k) - F) p (volume.restrict B) := by
          have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1
            (((fk k).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable))
            (μ := volume.restrict B)
          simpa [Measure.restrict_apply_univ, one_div, mul_comm] using this
        have hLHS_eq : (eLpNorm (⇑(fk k) - F) 1 (volume.restrict B)).toReal =
            ∫ x in B, |fk k x - F x| := by
          rw [eLpNorm_one_eq_lintegral_eNorm]
          · simp_rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
            rw [← ofReal_integral_eq_lintegral_ofReal]
            · rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
            · exact (((((fk k).memLp p volume).restrict _).integrable hp1).sub
                (hF.integrable hp1)).abs
            · exact .of_forall fun _ ↦ abs_nonneg _
          · exact (fk k).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable
        have heLp_eq : eLpNorm (⇑(fk k) - F) p (volume.restrict B) ≤
            eLpNorm (⇑(fk k) - Fext) p volume := by
          rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
          refine eLpNorm_mono ((aestronglyMeasurable_indicator_iff measurableSet_ball).2
            ((fk k).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable)) fun x ↦ ?_
          by_cases hx : x ∈ B
          · simp [Fext, B, hx]
          · simp [B, hx]
        have h2 : eLpNorm (⇑(fk k) - F) 1 (volume.restrict B) ≤
            volume B ^ (1 - (p.toReal)⁻¹) * eLpNorm (⇑(fk k) - Fext) p volume :=
          h1.trans (by gcongr)
        have hfin_R :
            volume B ^ (1 - (p.toReal)⁻¹) * eLpNorm (⇑(fk k) - Fext) p volume ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by
            have : (1 : ℝ) ≤ p.toReal := by
              rw [show p.toReal = ((2 * (m + 1) : ℕ) : ℝ) from ENNReal.toReal_natCast _]
              exact_mod_cast (show 1 ≤ 2 * (m + 1) by omega)
            linarith [inv_le_one_of_one_le₀ this]) hvol_fin)
            (((fk k).memLp p volume).sub hFext_mem).eLpNorm_ne_top
        have h3 := ENNReal.toReal_mono hfin_R h2
        rw [hLHS_eq, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h3
        simpa [V, B, one_div] using h3
      have hbound : |∫ x in B, (fk k x * φ x - F x * φ x)| ≤
          Mφ * V * (eLpNorm (⇑(fk k) - Fext) p volume).toReal :=
        hsub_le.trans ((mul_le_mul_of_nonneg_left hL1_le_Lp hMφ).trans_eq (mul_assoc _ _ _).symm)
      have hK' := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK'
      exact hbound.trans_lt hK'
    have hLHS' : Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        fk k x * φ x) atTop (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          ⟪G x, ∇ (φ : _ → ℝ) x⟫_ℝ)) := by simpa only [← hliftS_weak] using hLHS
    exact tendsto_nhds_unique hLHS' hRHS

end SchwartzResolvent

end TauCeti.PDE
