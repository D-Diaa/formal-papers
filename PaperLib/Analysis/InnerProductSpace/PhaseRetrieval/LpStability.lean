module

public import PaperLib.Analysis.InnerProductSpace.PhaseRetrieval.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Phase Retrieval Stability in `L²(μ)` and Orthogonal Reduction

Reusable theory for `σ`-Hölder and Lipschitz stable phase retrieval on subsets and linear
subspaces of `Lp 𝕜 2 μ` (`[RCLike 𝕜]`), together with the orthogonal reduction theorem and the
Hölder-to-Lipschitz upgrade on linear subspaces.

## Main declarations

- **Pointwise modulus in `L²(μ)` (`PaperLib.MeasureTheory.Lp`)**: `Lp.absLp`, `Lp.absLp_def`,
  `Lp.absLp_ae_eq`, `Lp.norm_absLp`, `Lp.absLp_zero`, `Lp.absLp_smul`, `Lp.absLp_smul_unit`,
  `Lp.norm_sub_absLp_sq_eq_integral`, `Lp.norm_sub_absLp_le_norm_sub`,
  `Lp.norm_sub_absLp_le_phaseDist`.
- **Stability predicates in `L²(μ)` (`PaperLib.MeasureTheory`)**:
  `HasHolderStablePhaseRetrieval`, `hasHolderStablePhaseRetrieval_def`,
  `hasHolderStablePhaseRetrieval_iff`, `HasStablePhaseRetrieval`, `hasStablePhaseRetrieval_def`,
  `hasStablePhaseRetrieval_iff`, `hasStablePhaseRetrieval_iff_hasHolderStablePhaseRetrieval_one`,
  `HasHolderStablePhaseRetrieval.mono`, `HasStablePhaseRetrieval.mono`.
- **Orthogonal reduction and Hölder-to-Lipschitz upgrade (`PaperLib.MeasureTheory`)**:
  `orthogonal_reduction`, `HasHolderStablePhaseRetrieval.hasStablePhaseRetrieval_of_submodule`.
- **Real `L²` subspace and subset sharpness witnesses (`PaperLib.MeasureTheory`)**:
  `zeroSumSubspaceFin3`, `hasStablePhaseRetrieval_zeroSumSubspaceFin3`,
  `not_hasStablePhaseRetrieval_zeroSumSubspaceFin3_of_lt`, `holderBranchFin2`,
  `holderNotLipschitzSubsetFin2`, `hasHolderStablePhaseRetrieval_holderNotLipschitzSubsetFin2`,
  `not_hasStablePhaseRetrieval_holderNotLipschitzSubsetFin2`.

## References

* R. Alaifari and P. Grohs, *Phase Retrieval in the General Setting of Continuous Frames for
  Banach Spaces*, SIAM J. Math. Anal. 49 (2017), no. 3, 1895–1911, `doi:10.1137/16m1071481`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, `doi:10.1007/978-0-387-70914-7`.
* J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert
  spaces*, Trans. Amer. Math. Soc. Ser. B (2016), `doi:10.1090/btran/12`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
* P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase Retrieval: Uniqueness and Stability*,
  SIAM Rev. 62 (2020), no. 2, 301–350, `doi:10.1137/19m1256865`.
-/

open _root_.InnerProductSpace _root_.MeasureTheory PaperLib.InnerProductSpace Filter Set Topology
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace PaperLib.MeasureTheory

public noncomputable section

/-! ### Pointwise modulus in `L²(μ)` -/

section AbsLp

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pointwise modulus `ω ↦ ‖f ω‖` of an element `f : Lp 𝕜 2 μ`, viewed as an element of
`Lp ℝ 2 μ`. -/
def Lp.absLp (f : Lp 𝕜 2 μ) : Lp ℝ 2 μ :=
  (_root_.MeasureTheory.Lp.memLp f).norm.toLp (fun ω ↦ ‖f ω‖)

/-- Definitional equation for `PaperLib.MeasureTheory.Lp.absLp`. -/
theorem Lp.absLp_def (f : Lp 𝕜 2 μ) :
    Lp.absLp f = (_root_.MeasureTheory.Lp.memLp f).norm.toLp (fun ω ↦ ‖f ω‖) := by rfl

/-- Almost-everywhere evaluation of `Lp.absLp f`. -/
theorem Lp.absLp_ae_eq (f : Lp 𝕜 2 μ) :
    (Lp.absLp f : Ω → ℝ) =ᵐ[μ] fun ω ↦ ‖f ω‖ :=
  (_root_.MeasureTheory.Lp.memLp f).norm.coeFn_toLp

@[simp] theorem Lp.norm_absLp (f : Lp 𝕜 2 μ) : ‖Lp.absLp f‖ = ‖f‖ := by
  rw [_root_.MeasureTheory.Lp.norm_def, _root_.MeasureTheory.Lp.norm_def,
    eLpNorm_congr_ae (Lp.absLp_ae_eq f), eLpNorm_norm]
  exact _root_.MeasureTheory.Lp.aestronglyMeasurable f

@[simp] theorem Lp.absLp_zero : Lp.absLp (0 : Lp 𝕜 2 μ) = 0 := by
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [Lp.absLp_ae_eq (0 : Lp 𝕜 2 μ), _root_.MeasureTheory.Lp.coeFn_zero 𝕜 2 μ,
    _root_.MeasureTheory.Lp.coeFn_zero ℝ 2 μ] with ω h1 h2 h3
  rw [h1, h2, h3]
  simp

@[simp] theorem Lp.absLp_smul (c : 𝕜) (f : Lp 𝕜 2 μ) :
    Lp.absLp (c • f) = ‖c‖ • Lp.absLp f := by
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [Lp.absLp_ae_eq (c • f), _root_.MeasureTheory.Lp.coeFn_smul c f,
    _root_.MeasureTheory.Lp.coeFn_smul ‖c‖ (Lp.absLp f), Lp.absLp_ae_eq f] with ω h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, norm_smul, smul_eq_mul]

/-- Invariance of `Lp.absLp` under unit-modulus scalar multiplication. -/
theorem Lp.absLp_smul_unit {α : 𝕜} (hα : ‖α‖ = 1) (f : Lp 𝕜 2 μ) :
    Lp.absLp (α • f) = Lp.absLp f := by
  simp [hα]

/-- Squared `L²(μ)` norm of `Lp.absLp f - Lp.absLp g` expressed as an integral. -/
theorem Lp.norm_sub_absLp_sq_eq_integral (f g : Lp 𝕜 2 μ) :
    ‖Lp.absLp f - Lp.absLp g‖ ^ 2 = ∫ ω, (‖f ω‖ - ‖g ω‖) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [_root_.MeasureTheory.Lp.coeFn_sub (Lp.absLp f) (Lp.absLp g), Lp.absLp_ae_eq f,
    Lp.absLp_ae_eq g] with ω hsub hf hg
  rw [hsub, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma integrable_sq_sub_norm (f g : Lp 𝕜 2 μ) :
    Integrable (fun ω ↦ (‖f ω‖ - ‖g ω‖) ^ 2) μ := by
  have hint : Integrable (fun ω ↦ ⟪(Lp.absLp f - Lp.absLp g) ω,
      (Lp.absLp f - Lp.absLp g) ω⟫_ℝ) μ :=
    L2.integrable_inner (Lp.absLp f - Lp.absLp g) (Lp.absLp f - Lp.absLp g)
  refine hint.congr ?_
  filter_upwards [_root_.MeasureTheory.Lp.coeFn_sub (Lp.absLp f) (Lp.absLp g), Lp.absLp_ae_eq f,
    Lp.absLp_ae_eq g] with ω hsub hf hg
  rw [hsub, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Contraction bound `‖Lp.absLp f - Lp.absLp g‖ ≤ ‖f - g‖`. -/
theorem Lp.norm_sub_absLp_le_norm_sub (f g : Lp 𝕜 2 μ) :
    ‖Lp.absLp f - Lp.absLp g‖ ≤ ‖f - g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Lp.norm_sub_absLp_sq_eq_integral]
  have hnorm_sq : ‖f - g‖ ^ 2 = ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ := by
    have hre : ‖f - g‖ ^ 2 = RCLike.re (∫ ω, ⟪(f - g) ω, (f - g) ω⟫_𝕜 ∂μ) := by
      rw [← L2.inner_def, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hre, ← integral_re (L2.integrable_inner (𝕜 := 𝕜) (f - g) (f - g))]
    refine integral_congr_ae ?_
    filter_upwards [_root_.MeasureTheory.Lp.coeFn_sub f g] with ω hsub
    rw [hsub, Pi.sub_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hint_fg : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ := by
    have hint := (L2.integrable_inner (𝕜 := 𝕜) (f - g) (f - g)).re
    refine hint.congr ?_
    filter_upwards [_root_.MeasureTheory.Lp.coeFn_sub f g] with ω hsub
    rw [hsub, Pi.sub_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hnorm_sq]
  refine integral_mono_ae (integrable_sq_sub_norm f g) hint_fg (ae_of_all _ fun ω ↦ ?_)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (f ω) (g ω)) 2

/-- Phase-quotient contraction bound `‖Lp.absLp f - Lp.absLp g‖ ≤ phaseDist 𝕜 f g`. -/
theorem Lp.norm_sub_absLp_le_phaseDist (f g : Lp 𝕜 2 μ) :
    ‖Lp.absLp f - Lp.absLp g‖ ≤ phaseDist 𝕜 f g := by
  obtain ⟨α, hα, hdist⟩ := exists_phaseDist_eq 𝕜 f g
  rw [hdist, ← Lp.absLp_smul_unit hα g]
  exact Lp.norm_sub_absLp_le_norm_sub f (α • g)

end AbsLp

/-! ### `σ`-Hölder and Lipschitz stable phase retrieval in `L²(μ)` -/

section StabilityPredicates

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω}

variable (𝕜) in
/-- A subset `V ⊆ Lp 𝕜 2 μ` does **`σ`-Hölder stable phase retrieval with constant `C`** if
`0 < σ ≤ 1`, `1 ≤ C`, and for all `f, g ∈ V`,
`phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖ ^ σ * (‖f‖ + ‖g‖) ^ (1 - σ)`. -/
def HasHolderStablePhaseRetrieval (V : Set (Lp 𝕜 2 μ)) (σ C : ℝ) : Prop :=
  0 < σ ∧ σ ≤ 1 ∧ 1 ≤ C ∧ ∀ f ∈ V, ∀ g ∈ V,
    phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖ ^ σ * (‖f‖ + ‖g‖) ^ (1 - σ)

variable (𝕜) in
/-- Definitional equation for `PaperLib.MeasureTheory.HasHolderStablePhaseRetrieval`. -/
theorem hasHolderStablePhaseRetrieval_def (V : Set (Lp 𝕜 2 μ)) (σ C : ℝ) :
    HasHolderStablePhaseRetrieval 𝕜 V σ C =
      (0 < σ ∧ σ ≤ 1 ∧ 1 ≤ C ∧ ∀ f ∈ V, ∀ g ∈ V,
        phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖ ^ σ * (‖f‖ + ‖g‖) ^ (1 - σ)) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.HasHolderStablePhaseRetrieval`. -/
@[grind =] theorem hasHolderStablePhaseRetrieval_iff {V : Set (Lp 𝕜 2 μ)} {σ C : ℝ} :
    HasHolderStablePhaseRetrieval 𝕜 V σ C ↔
      0 < σ ∧ σ ≤ 1 ∧ 1 ≤ C ∧ ∀ f ∈ V, ∀ g ∈ V,
        phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖ ^ σ * (‖f‖ + ‖g‖) ^ (1 - σ) := by rfl

variable (𝕜) in
/-- A subset `V ⊆ Lp 𝕜 2 μ` does **`C`-Lipschitz stable phase retrieval** if `1 ≤ C` and for all
`f, g ∈ V`, `phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖`. -/
def HasStablePhaseRetrieval (V : Set (Lp 𝕜 2 μ)) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ f ∈ V, ∀ g ∈ V,
    phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖

variable (𝕜) in
/-- Definitional equation for `PaperLib.MeasureTheory.HasStablePhaseRetrieval`. -/
theorem hasStablePhaseRetrieval_def (V : Set (Lp 𝕜 2 μ)) (C : ℝ) :
    HasStablePhaseRetrieval 𝕜 V C =
      (1 ≤ C ∧ ∀ f ∈ V, ∀ g ∈ V,
        phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.HasStablePhaseRetrieval`. -/
@[grind =] theorem hasStablePhaseRetrieval_iff {V : Set (Lp 𝕜 2 μ)} {C : ℝ} :
    HasStablePhaseRetrieval 𝕜 V C ↔
      1 ≤ C ∧ ∀ f ∈ V, ∀ g ∈ V,
        phaseDist 𝕜 f g ≤ C * ‖Lp.absLp f - Lp.absLp g‖ := by rfl

/-- Lipschitz stable phase retrieval is equivalent to `1`-Hölder stable phase retrieval. -/
theorem hasStablePhaseRetrieval_iff_hasHolderStablePhaseRetrieval_one
    {V : Set (Lp 𝕜 2 μ)} {C : ℝ} :
    HasStablePhaseRetrieval 𝕜 V C ↔ HasHolderStablePhaseRetrieval 𝕜 V 1 C := by
  simp only [hasStablePhaseRetrieval_iff, hasHolderStablePhaseRetrieval_iff, zero_lt_one, le_rfl,
    true_and, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]

/-- Monotonicity of `HasHolderStablePhaseRetrieval` under shrinking `V` and increasing `C`. -/
theorem HasHolderStablePhaseRetrieval.mono {V V' : Set (Lp 𝕜 2 μ)} {σ C C' : ℝ}
    (h : HasHolderStablePhaseRetrieval 𝕜 V σ C) (hV : V' ⊆ V) (hC : C ≤ C') :
    HasHolderStablePhaseRetrieval 𝕜 V' σ C' := by
  rcases h with ⟨hσ0, hσ1, hC1, hbound⟩
  refine ⟨hσ0, hσ1, hC1.trans hC, fun f hf g hg ↦ (hbound f (hV hf) g (hV hg)).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _)

/-- Monotonicity of `HasStablePhaseRetrieval` under shrinking `V` and increasing `C`. -/
theorem HasStablePhaseRetrieval.mono {V V' : Set (Lp 𝕜 2 μ)} {C C' : ℝ}
    (h : HasStablePhaseRetrieval 𝕜 V C) (hV : V' ⊆ V) (hC : C ≤ C') :
    HasStablePhaseRetrieval 𝕜 V' C' :=
  hasStablePhaseRetrieval_iff_hasHolderStablePhaseRetrieval_one.mpr
    ((hasStablePhaseRetrieval_iff_hasHolderStablePhaseRetrieval_one.mp h).mono hV hC)

end StabilityPredicates

/-! ### Orthogonal reduction theorem in `L²(μ)` -/

section OrthogonalReduction

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω}

private lemma exists_unit_inner_eq_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f g : H) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ ⟪f, α • g⟫_𝕜 = (‖⟪f, g⟫_𝕜‖ : 𝕜) := by
  by_cases hfg : ⟪f, g⟫_𝕜 = 0
  · exact ⟨1, norm_one, by simp [hfg]⟩
  · set z := ⟪f, g⟫_𝕜
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr hfg
    refine ⟨conj z / (‖z‖ : 𝕜), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hz, div_self hz.ne']
    · rw [inner_smul_right, div_mul_eq_mul_div, RCLike.conj_mul, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_div, sq, mul_div_cancel_right₀ _ hz.ne']

private lemma phaseDist_pos_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {f g : H} (hlin : LinearIndependent 𝕜 ![f, g]) :
    0 < phaseDist 𝕜 f g := by
  refine lt_of_le_of_ne phaseDist_nonneg (Ne.symm fun h0 ↦ ?_)
  obtain ⟨α, _, hfg⟩ := phaseDist_eq_zero_iff.mp h0
  have hdep := Fintype.linearIndependent_iff.mp hlin ![1, -α] (by
    rw [Fin.sum_univ_two]
    simp [hfg])
  have h1 : (1 : 𝕜) = 0 := hdep 0
  exact one_ne_zero h1

private lemma abs_norm_sub_norm_linear_comb_le (a b : 𝕜) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |‖a - (t : 𝕜) • b‖ - ‖b - (t : 𝕜) • a‖| ≤ (1 + t) * |‖a‖ - ‖b‖| := by
  set x := ‖a - (t : 𝕜) • b‖
  set y := ‖b - (t : 𝕜) • a‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  by_cases hxy : x + y = 0
  · have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    rw [hx, hy, sub_self, abs_zero]
    positivity
  have hxy_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx0 hy0) (Ne.symm hxy)
  have hsq_a : x ^ 2 = ‖a‖ ^ 2 - 2 * t * RCLike.re ⟪a, b⟫_𝕜 + t ^ 2 * ‖b‖ ^ 2 := by
    dsimp only [x]
    rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, ← RCLike.real_smul_eq_coe_mul,
      RCLike.smul_re, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0, mul_pow]
    ring
  have hsq_b : y ^ 2 = ‖b‖ ^ 2 - 2 * t * RCLike.re ⟪b, a⟫_𝕜 + t ^ 2 * ‖a‖ ^ 2 := by
    dsimp only [y]
    rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, ← RCLike.real_smul_eq_coe_mul,
      RCLike.smul_re, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0, mul_pow]
    ring
  have hre_symm : RCLike.re ⟪b, a⟫_𝕜 = RCLike.re ⟪a, b⟫_𝕜 := by
    rw [← inner_conj_symm, RCLike.conj_re]
  have hdiff_sq : x ^ 2 - y ^ 2 = (1 - t) * (1 + t) * (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by
    rw [hsq_a, hsq_b, hre_symm]
    ring
  have hx_ge : ‖a‖ - t * ‖b‖ ≤ x := by
    have h := norm_sub_norm_le a ((t : 𝕜) • b)
    rwa [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0] at h
  have hy_ge : ‖b‖ - t * ‖a‖ ≤ y := by
    have h := norm_sub_norm_le b ((t : 𝕜) • a)
    rwa [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0] at h
  have hsum_ge : (1 - t) * (‖a‖ + ‖b‖) ≤ x + y := by linarith
  have hprod : |x - y| * (x + y) ≤ (1 + t) * |‖a‖ - ‖b‖| * (x + y) := by
    calc |x - y| * (x + y) = |x - y| * |x + y| := by rw [abs_of_pos hxy_pos]
      _ = |(x - y) * (x + y)| := (abs_mul _ _).symm
      _ = |x ^ 2 - y ^ 2| := by ring_nf
      _ = |(1 - t) * (1 + t) * (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖)| := by rw [hdiff_sq]
      _ = (1 + t) * |‖a‖ - ‖b‖| * ((1 - t) * (‖a‖ + ‖b‖)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr ht1),
          abs_of_pos (by linarith : 0 < 1 + t),
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        ring
      _ ≤ (1 + t) * |‖a‖ - ‖b‖| * (x + y) :=
        mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg (by linarith) (abs_nonneg _))
  exact le_of_mul_le_mul_right hprod hxy_pos

/-- **Orthogonal reduction theorem in `L²(μ)`**: for any `𝕜`-linearly independent
`f, g : Lp 𝕜 2 μ`, there exist orthogonal `f', g' ∈ Submodule.span 𝕜 {f, g}` preserving the phase
quotient distance `phaseDist 𝕜 f g = phaseDist 𝕜 f' g'` while contracting the modulus `L²`-distance
`‖Lp.absLp f' - Lp.absLp g'‖ ≤ ‖Lp.absLp f - Lp.absLp g‖`. -/
theorem orthogonal_reduction {f g : Lp 𝕜 2 μ} (hlin : LinearIndependent 𝕜 ![f, g]) :
    ∃ f' ∈ Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)),
      ∃ g' ∈ Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)),
        ⟪f', g'⟫_𝕜 = 0 ∧
        phaseDist 𝕜 f g = phaseDist 𝕜 f' g' ∧
        ‖Lp.absLp f' - Lp.absLp g'‖ ≤ ‖Lp.absLp f - Lp.absLp g‖ := by
  have hd_pos : 0 < phaseDist 𝕜 f g := phaseDist_pos_of_linearIndependent hlin
  obtain ⟨α₀, hα₀_norm, hα₀_inner⟩ := exists_unit_inner_eq_norm (𝕜 := 𝕜) f g
  set g₀ : Lp 𝕜 2 μ := α₀ • g
  have hg₀_norm : ‖g₀‖ = ‖g‖ := by simp [g₀, norm_smul, hα₀_norm]
  have hfg₀_inner : ⟪f, g₀⟫_𝕜 = (‖⟪f, g⟫_𝕜‖ : 𝕜) := hα₀_inner
  have hg₀f_inner : ⟪g₀, f⟫_𝕜 = (‖⟪f, g⟫_𝕜‖ : 𝕜) := by
    rw [← inner_conj_symm, hfg₀_inner, RCLike.conj_ofReal]
  have hnorm_sub : ‖f - g₀‖ = phaseDist 𝕜 f g := by
    refine (sq_eq_sq₀ (norm_nonneg _) phaseDist_nonneg).mp ?_
    rw [norm_sub_sq (𝕜 := 𝕜), phaseDist_sq_eq, hg₀_norm, hfg₀_inner, RCLike.ofReal_re]
    ring
  let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2) * ‖⟪f, g⟫_𝕜‖ - t * (‖f‖ ^ 2 + ‖g‖ ^ 2)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_zero : 0 ≤ φ 0 := by simp [φ]
  have hφ_one : φ 1 < 0 := by
    have hval : φ 1 = - phaseDist 𝕜 f g ^ 2 := by
      simp only [φ, phaseDist_sq_eq]
      ring
    rw [hval]
    nlinarith [sq_pos_of_pos hd_pos]
  obtain ⟨t₀, ⟨ht₀_0, ht₀_le1⟩, hφ_t₀⟩ : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, φ t₀ = 0 :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hφ_cont.continuousOn
      ⟨hφ_one.le, hφ_zero⟩
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le1 fun h1 ↦ by linarith [h1 ▸ hφ_t₀]
  have h1t_pos : 0 < 1 + t₀ := by linarith
  set c : 𝕜 := (((1 + t₀)⁻¹ : ℝ) : 𝕜)
  set f' : Lp 𝕜 2 μ := c • (f - (t₀ : 𝕜) • g₀)
  set g' : Lp 𝕜 2 μ := c • (g₀ - (t₀ : 𝕜) • f)
  have hf_mem : f ∈ Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)) :=
    Submodule.subset_span (Set.mem_insert f {g})
  have hg_mem : g ∈ Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)) :=
    Submodule.subset_span (Set.mem_insert_of_mem f (Set.mem_singleton g))
  have hg₀_mem : g₀ ∈ Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)) :=
    Submodule.smul_mem _ α₀ hg_mem
  have hf'_mem : f' ∈ Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)) :=
    Submodule.smul_mem _ c (Submodule.sub_mem _ hf_mem (Submodule.smul_mem _ _ hg₀_mem))
  have hg'_mem : g' ∈ Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)) :=
    Submodule.smul_mem _ c (Submodule.sub_mem _ hg₀_mem (Submodule.smul_mem _ _ hf_mem))
  have horth : ⟪f', g'⟫_𝕜 = 0 := by
    have hinner_num : ⟪f - (t₀ : 𝕜) • g₀, g₀ - (t₀ : 𝕜) • f⟫_𝕜 = (φ t₀ : 𝕜) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_right f f (t₀ : 𝕜), inner_smul_left g₀ g₀ (t₀ : 𝕜),
        inner_smul_left g₀ ((t₀ : 𝕜) • f) (t₀ : 𝕜), inner_smul_right g₀ f (t₀ : 𝕜),
        RCLike.conj_ofReal, hfg₀_inner, hg₀f_inner,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hg₀_norm]
      simp only [φ]
      push_cast
      ring
    rw [show f' = c • (f - (t₀ : 𝕜) • g₀) from rfl, show g' = c • (g₀ - (t₀ : 𝕜) • f) from rfl,
      inner_smul_left, inner_smul_right, hinner_num, hφ_t₀, RCLike.ofReal_zero, mul_zero,
      mul_zero]
  have hsub_eq : f' - g' = f - g₀ := by
    have hc_mul : c * ((1 + t₀ : ℝ) : 𝕜) = 1 := by
      dsimp only [c]
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ h1t_pos.ne', RCLike.ofReal_one]
    calc f' - g' = c • ((f - (t₀ : 𝕜) • g₀) - (g₀ - (t₀ : 𝕜) • f)) := (smul_sub c _ _).symm
      _ = c • (((1 + t₀ : ℝ) : 𝕜) • (f - g₀)) := by
        congr 1
        push_cast
        rw [add_smul, one_smul, smul_sub]
        abel
      _ = (c * ((1 + t₀ : ℝ) : 𝕜)) • (f - g₀) := (mul_smul c _ _).symm
      _ = f - g₀ := by rw [hc_mul, one_smul]
  have hdist_eq : phaseDist 𝕜 f g = phaseDist 𝕜 f' g' := by
    refine (sq_eq_sq₀ phaseDist_nonneg phaseDist_nonneg).mp ?_
    have horth_sub : ‖f' - g'‖ ^ 2 = ‖f'‖ ^ 2 + ‖g'‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, sub_zero]
    rw [phaseDist_orthogonal horth, ← horth_sub, hsub_eq, hnorm_sub]
  have habs_le : ‖Lp.absLp f' - Lp.absLp g'‖ ≤ ‖Lp.absLp f - Lp.absLp g‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Lp.norm_sub_absLp_sq_eq_integral, Lp.norm_sub_absLp_sq_eq_integral]
    refine integral_mono_ae (integrable_sq_sub_norm f' g') (integrable_sq_sub_norm f g) ?_
    filter_upwards [_root_.MeasureTheory.Lp.coeFn_smul c (f - (t₀ : 𝕜) • g₀),
      _root_.MeasureTheory.Lp.coeFn_sub f ((t₀ : 𝕜) • g₀),
      _root_.MeasureTheory.Lp.coeFn_smul (t₀ : 𝕜) g₀,
      _root_.MeasureTheory.Lp.coeFn_smul c (g₀ - (t₀ : 𝕜) • f),
      _root_.MeasureTheory.Lp.coeFn_sub g₀ ((t₀ : 𝕜) • f),
      _root_.MeasureTheory.Lp.coeFn_smul (t₀ : 𝕜) f,
      _root_.MeasureTheory.Lp.coeFn_smul α₀ g] with ω hf1 hf2 hf3 hg1 hg2 hg3 hg₀_ae
    have hf'ω : f' ω = c • (f ω - (t₀ : 𝕜) • g₀ ω) := by
      rw [show f' ω = (c • (f - (t₀ : 𝕜) • g₀)) ω from rfl, hf1, Pi.smul_apply, hf2,
        Pi.sub_apply, hf3, Pi.smul_apply]
    have hg'ω : g' ω = c • (g₀ ω - (t₀ : 𝕜) • f ω) := by
      rw [show g' ω = (c • (g₀ - (t₀ : 𝕜) • f)) ω from rfl, hg1, Pi.smul_apply, hg2,
        Pi.sub_apply, hg3, Pi.smul_apply]
    have hg₀ω : ‖g₀ ω‖ = ‖g ω‖ := by
      rw [show g₀ ω = (α₀ • g) ω from rfl, hg₀_ae, Pi.smul_apply, norm_smul, hα₀_norm, one_mul]
    have hc_norm : ‖c‖ = (1 + t₀)⁻¹ := by
      dsimp only [c]
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h1t_pos)]
    have hpt : |‖f' ω‖ - ‖g' ω‖| ≤ |‖f ω‖ - ‖g ω‖| := by
      rw [hf'ω, hg'ω, norm_smul, norm_smul, hc_norm, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr h1t_pos), ← hg₀ω]
      calc (1 + t₀)⁻¹ * |‖f ω - (t₀ : 𝕜) • g₀ ω‖ - ‖g₀ ω - (t₀ : 𝕜) • f ω‖|
          ≤ (1 + t₀)⁻¹ * ((1 + t₀) * |‖f ω‖ - ‖g₀ ω‖|) :=
            mul_le_mul_of_nonneg_left
              (abs_norm_sub_norm_linear_comb_le (f ω) (g₀ ω) ht₀_0 ht₀_lt1)
              (inv_nonneg.mpr h1t_pos.le)
        _ = |‖f ω‖ - ‖g₀ ω‖| := by rw [← mul_assoc, inv_mul_cancel₀ h1t_pos.ne', one_mul]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpt 2
  exact ⟨f', hf'_mem, g', hg'_mem, horth, hdist_eq, habs_le⟩

end OrthogonalReduction

/-! ### Hölder-to-Lipschitz upgrade on linear subspaces -/

section HolderImpliesLipschitz

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω}

private lemma phaseDist_le_norm_sub_absLp_of_not_linearIndependent {f g : Lp 𝕜 2 μ}
    (hdep : ¬ LinearIndependent 𝕜 ![f, g]) :
    phaseDist 𝕜 f g ≤ ‖Lp.absLp f - Lp.absLp g‖ := by
  by_cases hf : f = 0
  · subst hf
    simp
  by_cases hg : g = 0
  · subst hg
    simp
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, i, hci⟩ := hdep
  rw [Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have hc1 : c 1 ≠ 0 := fun hc1_zero ↦ by
    have hc0 : c 0 = 0 := by
      have h0 : c 0 • f = 0 := by simpa [hc1_zero] using hsum
      exact (smul_eq_zero.mp h0).resolve_right hf
    fin_cases i
    · exact hci hc0
    · exact hci hc1_zero
  set r : 𝕜 := -(c 1)⁻¹ * c 0
  have hg_eq : g = r • f := by
    have h1 : c 1 • g = -(c 0 • f) := eq_neg_of_add_eq_zero_right hsum
    calc g = (c 1)⁻¹ • (c 1 • g) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
      _ = (c 1)⁻¹ • (-(c 0 • f)) := by rw [h1]
      _ = r • f := by rw [smul_neg, smul_smul]; simp [r]
  have hr : r ≠ 0 := fun hr0 ↦ hg (by simpa [hr0] using hg_eq)
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  set α : 𝕜 := (‖r‖ : 𝕜) / r
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hr_pos, div_self hr_pos.ne']
  have hαr : α * r = (‖r‖ : 𝕜) := div_mul_cancel₀ _ hr
  have hpd : phaseDist 𝕜 f g ≤ |1 - ‖r‖| * ‖f‖ := by
    calc phaseDist 𝕜 f g ≤ ‖f - α • g‖ := phaseDist_le_norm_sub hα_norm
      _ = ‖((1 - ‖r‖ : ℝ) : 𝕜) • f‖ := by
        rw [hg_eq, smul_smul, hαr, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
      _ = |1 - ‖r‖| * ‖f‖ := by rw [norm_smul, RCLike.norm_ofReal]
  have habs : ‖Lp.absLp f - Lp.absLp g‖ = |1 - ‖r‖| * ‖f‖ := by
    have hsub : Lp.absLp f - Lp.absLp g = (1 - ‖r‖) • Lp.absLp f := by
      rw [hg_eq, Lp.absLp_smul, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, Lp.norm_absLp]
  exact hpd.trans_eq habs.symm

/-- **Hölder stability implies Lipschitz stability on linear subspaces**: if a `𝕜`-linear subspace
`V : Submodule 𝕜 (Lp 𝕜 2 μ)` satisfies `σ`-Hölder stable phase retrieval with constant `C`, then
`V` satisfies Lipschitz stable phase retrieval with constant `(4 * C) ^ (1 / σ)`. -/
theorem HasHolderStablePhaseRetrieval.hasStablePhaseRetrieval_of_submodule
    {V : Submodule 𝕜 (Lp 𝕜 2 μ)} {σ C : ℝ}
    (h : HasHolderStablePhaseRetrieval 𝕜 (V : Set (Lp 𝕜 2 μ)) σ C) :
    HasStablePhaseRetrieval 𝕜 (V : Set (Lp 𝕜 2 μ)) ((4 * C) ^ (1 / σ)) := by
  rcases h with ⟨hσ0, hσ1, hC1, hbound⟩
  have h4C_ge1 : (1 : ℝ) ≤ 4 * C := by linarith
  have h4C_pos : 0 < 4 * C := by linarith
  have hinv_pos : 0 < 1 / σ := div_pos one_pos hσ0
  have hconst_ge1 : (1 : ℝ) ≤ (4 * C) ^ (1 / σ) := Real.one_le_rpow h4C_ge1 hinv_pos.le
  refine hasStablePhaseRetrieval_iff.mpr ⟨hconst_ge1, fun f hf g hg ↦ ?_⟩
  by_cases hlin : LinearIndependent 𝕜 ![f, g]
  · obtain ⟨f', hf'_span, g', hg'_span, horth, hdist_eq, habs_le⟩ := orthogonal_reduction hlin
    have hspan_le : Submodule.span 𝕜 ({f, g} : Set (Lp 𝕜 2 μ)) ≤ V := by
      refine Submodule.span_le.mpr ?_
      intro x hx
      rcases hx with rfl | hx
      · exact hf
      · exact (Set.mem_singleton_iff.mp hx) ▸ hg
    have hf' : f' ∈ (V : Set (Lp 𝕜 2 μ)) := hspan_le hf'_span
    have hg' : g' ∈ (V : Set (Lp 𝕜 2 μ)) := hspan_le hg'_span
    set d := phaseDist 𝕜 f' g'
    set Δ := ‖Lp.absLp f' - Lp.absLp g'‖
    have hd_nonneg : 0 ≤ d := phaseDist_nonneg
    have hΔ_nonneg : 0 ≤ Δ := norm_nonneg _
    have hd_le : d ≤ (4 * C) ^ (1 / σ) * Δ := by
      by_cases hd0 : d = 0
      · rw [hd0]
        positivity
      have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      have hnorm_f' : ‖f'‖ ≤ d := by
        refine (sq_le_sq₀ (norm_nonneg _) hd_nonneg).mp ?_
        rw [show d ^ 2 = ‖f'‖ ^ 2 + ‖g'‖ ^ 2 from phaseDist_orthogonal horth]
        nlinarith [sq_nonneg ‖g'‖]
      have hnorm_g' : ‖g'‖ ≤ d := by
        refine (sq_le_sq₀ (norm_nonneg _) hd_nonneg).mp ?_
        rw [show d ^ 2 = ‖f'‖ ^ 2 + ‖g'‖ ^ 2 from phaseDist_orthogonal horth]
        nlinarith [sq_nonneg ‖f'‖]
      have hsum_le : ‖f'‖ + ‖g'‖ ≤ 2 * d := by linarith
      have h1s_nonneg : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
      have h2pow : (2 : ℝ) ^ (1 - σ) ≤ 4 := by
        calc (2 : ℝ) ^ (1 - σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
          _ ≤ 4 := by norm_num
      have hstep : d ≤ (4 * C) * Δ ^ σ * d ^ (1 - σ) := by
        calc d ≤ C * Δ ^ σ * (‖f'‖ + ‖g'‖) ^ (1 - σ) := hbound f' hf' g' hg'
          _ ≤ C * Δ ^ σ * (2 * d) ^ (1 - σ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum_le
                h1s_nonneg)
              (mul_nonneg (by linarith) (Real.rpow_nonneg hΔ_nonneg _))
          _ = (C * (2 : ℝ) ^ (1 - σ)) * Δ ^ σ * d ^ (1 - σ) := by
            rw [Real.mul_rpow (by norm_num) hd_nonneg]
            ring
          _ ≤ (4 * C) * Δ ^ σ * d ^ (1 - σ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_nonneg _)
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hΔ_nonneg _)
            nlinarith [h2pow]
      have hdsplit : d = d ^ σ * d ^ (1 - σ) := by
        rw [← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_one]
      have hd_rpow : d ^ σ ≤ (4 * C) * Δ ^ σ := by
        refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hd_pos (1 - σ))
        rwa [← hdsplit]
      have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hd_nonneg _) hd_rpow hinv_pos.le
      rw [← Real.rpow_mul hd_nonneg, mul_one_div_cancel hσ0.ne', Real.rpow_one,
        Real.mul_rpow h4C_pos.le (Real.rpow_nonneg hΔ_nonneg _), ← Real.rpow_mul hΔ_nonneg,
        mul_one_div_cancel hσ0.ne', Real.rpow_one] at hfinal
      exact hfinal
    rw [hdist_eq]
    exact hd_le.trans (mul_le_mul_of_nonneg_left habs_le (by linarith))
  · exact (phaseDist_le_norm_sub_absLp_of_not_linearIndependent hlin).trans
      (le_mul_of_one_le_left (norm_nonneg _) hconst_ge1)

end HolderImpliesLipschitz

/-! ### Real `L²` subspace and subset sharpness witnesses -/

section Witnesses

private lemma ae_count_eq_top {n : ℕ} :
    ae (Measure.count : Measure (Fin n)) = ⊤ :=
  ae_eq_top.mpr fun i ↦ by simp

private lemma lp_count_add_apply {n : ℕ} (f g : Lp ℝ 2 (Measure.count : Measure (Fin n)))
    (i : Fin n) : (f + g) i = f i + g i := by
  have h := _root_.MeasureTheory.Lp.coeFn_add f g
  rw [Filter.EventuallyEq, ae_count_eq_top] at h
  exact Filter.eventually_top.mp h i

private lemma lp_count_sub_apply {n : ℕ} (f g : Lp ℝ 2 (Measure.count : Measure (Fin n)))
    (i : Fin n) : (f - g) i = f i - g i := by
  have h := _root_.MeasureTheory.Lp.coeFn_sub f g
  rw [Filter.EventuallyEq, ae_count_eq_top] at h
  exact Filter.eventually_top.mp h i

private lemma lp_count_smul_apply {n : ℕ} (c : ℝ)
    (f : Lp ℝ 2 (Measure.count : Measure (Fin n))) (i : Fin n) : (c • f) i = c * f i := by
  have h := _root_.MeasureTheory.Lp.coeFn_smul c f
  rw [Filter.EventuallyEq, ae_count_eq_top] at h
  exact Filter.eventually_top.mp h i

private lemma lp_count_zero_apply {n : ℕ} (i : Fin n) :
    (0 : Lp ℝ 2 (Measure.count : Measure (Fin n))) i = 0 := by
  have h := _root_.MeasureTheory.Lp.coeFn_zero ℝ 2 (Measure.count : Measure (Fin n))
  rw [Filter.EventuallyEq, ae_count_eq_top] at h
  exact Filter.eventually_top.mp h i

private lemma memLp_fin_count {n : ℕ} (f : Fin n → ℝ) :
    MemLp f 2 (Measure.count : Measure (Fin n)) :=
  (memLp_two_iff_integrable_sq_norm (Measurable.of_discrete.aestronglyMeasurable)).mpr
    (Integrable.of_finite)

private def toLpFin {n : ℕ} (f : Fin n → ℝ) : Lp ℝ 2 (Measure.count : Measure (Fin n)) :=
  (memLp_fin_count f).toLp f

private lemma toLpFin_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (toLpFin f) i = f i := by
  have h := (memLp_fin_count f).coeFn_toLp
  rw [Filter.EventuallyEq, ae_count_eq_top] at h
  exact Filter.eventually_top.mp h i

private lemma lp_count_norm_sq {n : ℕ} (f : Lp ℝ 2 (Measure.count : Measure (Fin n))) :
    ‖f‖ ^ 2 = ∑ i : Fin n, (f i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_count]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma lp_count_inner {n : ℕ} (f g : Lp ℝ 2 (Measure.count : Measure (Fin n))) :
    ⟪f, g⟫_ℝ = ∑ i : Fin n, f i * g i := by
  rw [L2.inner_def, integral_count]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma lp_count_norm_sub_absLp_sq {n : ℕ}
    (f g : Lp ℝ 2 (Measure.count : Measure (Fin n))) :
    ‖Lp.absLp f - Lp.absLp g‖ ^ 2 = ∑ i : Fin n, (|f i| - |g i|) ^ 2 := by
  rw [Lp.norm_sub_absLp_sq_eq_integral, integral_count]
  simp [Real.norm_eq_abs]

/-- The 2-dimensional zero-sum linear subspace
`{y ∈ Lp ℝ 2 (Measure.count : Measure (Fin 3)) | y 0 + y 1 + y 2 = 0}`. -/
def zeroSumSubspaceFin3 : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 3))) where
  carrier := {y | y 0 + y 1 + y 2 = 0}
  add_mem' {y z} hy hz := by
    change (y + z) 0 + (y + z) 1 + (y + z) 2 = 0
    simp only [lp_count_add_apply]
    linarith [show y 0 + y 1 + y 2 = 0 from hy, show z 0 + z 1 + z 2 = 0 from hz]
  zero_mem' := by
    change (0 : Lp ℝ 2 (Measure.count : Measure (Fin 3))) 0 +
      (0 : Lp ℝ 2 (Measure.count : Measure (Fin 3))) 1 +
      (0 : Lp ℝ 2 (Measure.count : Measure (Fin 3))) 2 = 0
    simp only [lp_count_zero_apply, add_zero]
  smul_mem' c {y} hy := by
    change (c • y) 0 + (c • y) 1 + (c • y) 2 = 0
    simp only [lp_count_smul_apply]
    have hy' : y 0 + y 1 + y 2 = 0 := hy
    linarith [show c * (y 0 + y 1 + y 2) = 0 by rw [hy', mul_zero]]

@[simp] theorem mem_zeroSumSubspaceFin3_iff (y : Lp ℝ 2 (Measure.count : Measure (Fin 3))) :
    y ∈ zeroSumSubspaceFin3 ↔ y 0 + y 1 + y 2 = 0 := Iff.rfl

private lemma sign_sub_sq_eq_abs_sub_sq (a b : ℝ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (a - s * b) ^ 2 = (|a| - |b|) ^ 2 := by
  by_cases hab : 0 ≤ a * b
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hmul : |a| * |b| = a * b := by rw [← abs_mul, abs_of_nonneg hab]
    nlinarith [sq_abs a, sq_abs b, hmul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hmul : |a| * |b| = -(a * b) := by rw [← abs_mul, abs_of_neg (lt_of_not_ge hab)]
    nlinarith [sq_abs a, sq_abs b, hmul]

private lemma zero_sum_three_bound {a₀ a₁ a₂ b₀ b₁ b₂ s : ℝ}
    (ha : a₀ + a₁ + a₂ = 0) (hb : b₀ + b₁ + b₂ = 0)
    (h0 : (a₀ - s * b₀) ^ 2 = (|a₀| - |b₀|) ^ 2)
    (h1 : (a₁ - s * b₁) ^ 2 = (|a₁| - |b₁|) ^ 2) :
    (a₀ - s * b₀) ^ 2 + (a₁ - s * b₁) ^ 2 + (a₂ - s * b₂) ^ 2 ≤
      3 * ((|a₀| - |b₀|) ^ 2 + (|a₁| - |b₁|) ^ 2 + (|a₂| - |b₂|) ^ 2) := by
  have h2 : a₂ - s * b₂ = -((a₀ - s * b₀) + (a₁ - s * b₁)) := by
    linear_combination ha - s * hb
  have h2sq : (a₂ - s * b₂) ^ 2 ≤ 2 * ((a₀ - s * b₀) ^ 2 + (a₁ - s * b₁) ^ 2) := by
    rw [h2]
    nlinarith [sq_nonneg ((a₀ - s * b₀) - (a₁ - s * b₁))]
  nlinarith [sq_nonneg (|a₂| - |b₂|)]

/-- The zero-sum subspace `zeroSumSubspaceFin3 ⊆ Lp ℝ 2 (Measure.count : Measure (Fin 3))` does
`√3`-Lipschitz stable phase retrieval. -/
theorem hasStablePhaseRetrieval_zeroSumSubspaceFin3 :
    HasStablePhaseRetrieval ℝ
      (zeroSumSubspaceFin3 : Set (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) √3 := by
  have h1_le : (1 : ℝ) ≤ √3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine hasStablePhaseRetrieval_iff.mpr ⟨h1_le, fun y hy z hz ↦ ?_⟩
  have hy0 : y 0 + y 1 + y 2 = 0 := hy
  have hz0 : z 0 + z 1 + z 2 = 0 := hz
  obtain ⟨s₀, hs₀_pm, hs₀_eq⟩ := sign_sub_sq_eq_abs_sub_sq (y 0) (z 0)
  obtain ⟨s₁, hs₁_pm, hs₁_eq⟩ := sign_sub_sq_eq_abs_sub_sq (y 1) (z 1)
  obtain ⟨s₂, hs₂_pm, hs₂_eq⟩ := sign_sub_sq_eq_abs_sub_sq (y 2) (z 2)
  have hex : ∃ s : ℝ, |s| = 1 ∧ ‖y - s • z‖ ^ 2 ≤ 3 * ‖Lp.absLp y - Lp.absLp z‖ ^ 2 := by
    have hnorm_s (s : ℝ) : ‖y - s • z‖ ^ 2 =
        (y 0 - s * z 0) ^ 2 + (y 1 - s * z 1) ^ 2 + (y 2 - s * z 2) ^ 2 := by
      rw [lp_count_norm_sq, Fin.sum_univ_three]
      simp only [lp_count_sub_apply, lp_count_smul_apply]
    have habs_s : ‖Lp.absLp y - Lp.absLp z‖ ^ 2 =
        (|y 0| - |z 0|) ^ 2 + (|y 1| - |z 1|) ^ 2 + (|y 2| - |z 2|) ^ 2 := by
      rw [lp_count_norm_sub_absLp_sq, Fin.sum_univ_three]
    have hpm_abs : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := by
      rintro s (rfl | rfl) <;> norm_num
    by_cases h01 : s₀ = s₁
    · refine ⟨s₀, hpm_abs hs₀_pm, ?_⟩
      rw [hnorm_s, habs_s]
      exact zero_sum_three_bound hy0 hz0 hs₀_eq (h01 ▸ hs₁_eq)
    · by_cases h02 : s₀ = s₂
      · refine ⟨s₀, hpm_abs hs₀_pm, ?_⟩
        rw [hnorm_s, habs_s]
        have hperm := zero_sum_three_bound (a₀ := y 0) (a₁ := y 2) (a₂ := y 1)
          (b₀ := z 0) (b₁ := z 2) (b₂ := z 1) (s := s₀) (by linarith) (by linarith)
          hs₀_eq (h02 ▸ hs₂_eq)
        linarith
      · have h12 : s₁ = s₂ := by
          rcases hs₀_pm with rfl | rfl <;> rcases hs₁_pm with rfl | rfl <;>
            rcases hs₂_pm with rfl | rfl <;> simp_all
        refine ⟨s₁, hpm_abs hs₁_pm, ?_⟩
        rw [hnorm_s, habs_s]
        have hperm := zero_sum_three_bound (a₀ := y 1) (a₁ := y 2) (a₂ := y 0)
          (b₀ := z 1) (b₁ := z 2) (b₂ := z 0) (s := s₁) (by linarith) (by linarith)
          hs₁_eq (h12 ▸ hs₂_eq)
        linarith
  obtain ⟨s, hs_abs, hs_sq⟩ := hex
  have hle_norm : phaseDist ℝ y z ≤ ‖y - s • z‖ :=
    phaseDist_le_norm_sub (by simpa [Real.norm_eq_abs] using hs_abs)
  refine hle_norm.trans ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3)
    (norm_nonneg _))).mp ?_)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact hs_sq

/-- Strict sharpness bound on `zeroSumSubspaceFin3`: no Lipschitz stability constant
`C < √((3 + √3) / 2)` works on `zeroSumSubspaceFin3` (in particular, `C = 1` fails). -/
theorem not_hasStablePhaseRetrieval_zeroSumSubspaceFin3_of_lt {C : ℝ}
    (hC : C < √((3 + √3) / 2)) :
    ¬ HasStablePhaseRetrieval ℝ
      (zeroSumSubspaceFin3 : Set (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) C := by
  intro hspr
  rcases hasStablePhaseRetrieval_iff.mp hspr with ⟨hC1, hbound⟩
  let y : Lp ℝ 2 (Measure.count : Measure (Fin 3)) := toLpFin ![1, 1, -2]
  let z : Lp ℝ 2 (Measure.count : Measure (Fin 3)) := toLpFin ![√3, -√3, 0]
  have hy_mem : y ∈ (zeroSumSubspaceFin3 : Set (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) := by
    change y 0 + y 1 + y 2 = 0
    simp only [y, toLpFin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hz_mem : z ∈ (zeroSumSubspaceFin3 : Set (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) := by
    change z 0 + z 1 + z 2 = 0
    simp only [z, toLpFin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hyz_inner : ⟪y, z⟫_ℝ = 0 := by
    rw [lp_count_inner, Fin.sum_univ_three]
    simp only [y, z, toLpFin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hy_norm : ‖y‖ ^ 2 = 6 := by
    rw [lp_count_norm_sq, Fin.sum_univ_three]
    simp only [y, toLpFin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hz_norm : ‖z‖ ^ 2 = 6 := by
    rw [lp_count_norm_sq, Fin.sum_univ_three]
    simp only [z, toLpFin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hsq3]
  have hpd_sq : phaseDist ℝ y z ^ 2 = 12 := by
    rw [phaseDist_orthogonal hyz_inner, hy_norm, hz_norm]
    norm_num
  have habs_sq : ‖Lp.absLp y - Lp.absLp z‖ ^ 2 = 12 - 4 * √3 := by
    rw [lp_count_norm_sub_absLp_sq, Fin.sum_univ_three]
    simp only [y, z, toLpFin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3)]
    norm_num
    nlinarith [hsq3]
  have hsqrt3_lt : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have habs_pos : 0 < 12 - 4 * √3 := by linarith
  have hC_sq_lt : C ^ 2 < (3 + √3) / 2 := by
    have h := pow_lt_pow_left₀ hC (by linarith) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h
  have hsq_le : phaseDist ℝ y z ^ 2 ≤ C ^ 2 * ‖Lp.absLp y - Lp.absLp z‖ ^ 2 := by
    have h := pow_le_pow_left₀ phaseDist_nonneg (hbound y hy_mem z hz_mem) 2
    rwa [mul_pow] at h
  rw [hpd_sq, habs_sq] at hsq_le
  have hstrict : C ^ 2 * (12 - 4 * √3) < ((3 + √3) / 2) * (12 - 4 * √3) :=
    mul_lt_mul_of_pos_right hC_sq_lt habs_pos
  have hprod_eq : ((3 + √3) / 2) * (12 - 4 * √3) = 12 := by nlinarith [hsq3]
  linarith [hprod_eq]

/-- Two-branch parametrization in `Lp ℝ 2 (Measure.count : Measure (Fin 2))` mapping `t ≥ 0` to
`(1, t)` and `t < 0` to `(1 + t ^ 2, t)`. -/
def holderBranchFin2 (t : ℝ) : Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  toLpFin (if 0 ≤ t then ![1, t] else ![1 + t ^ 2, t])

/-- Non-linear curve `{holderBranchFin2 t | t ∈ [-1, 1]}` in
`Lp ℝ 2 (Measure.count : Measure (Fin 2))`, showing that linearity is necessary in
`HasHolderStablePhaseRetrieval.hasStablePhaseRetrieval_of_submodule`. -/
def holderNotLipschitzSubsetFin2 : Set (Lp ℝ 2 (Measure.count : Measure (Fin 2))) :=
  holderBranchFin2 '' Set.Icc (-1 : ℝ) 1

private lemma holderBranchFin2_zero_nonneg {t : ℝ} (ht : 0 ≤ t) :
    holderBranchFin2 t 0 = 1 := by
  simp [holderBranchFin2, toLpFin_apply, ht]

private lemma holderBranchFin2_zero_neg {t : ℝ} (ht : t < 0) :
    holderBranchFin2 t 0 = 1 + t ^ 2 := by
  simp [holderBranchFin2, toLpFin_apply, not_le.mpr ht]

private lemma holderBranchFin2_one (t : ℝ) : holderBranchFin2 t 1 = t := by
  by_cases ht : 0 ≤ t <;> simp [holderBranchFin2, toLpFin_apply, ht]

private lemma one_le_norm_holderBranchFin2 (t : ℝ) : 1 ≤ ‖holderBranchFin2 t‖ := by
  refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
  rw [lp_count_norm_sq, Fin.sum_univ_two, one_pow, holderBranchFin2_one]
  by_cases ht : 0 ≤ t
  · rw [holderBranchFin2_zero_nonneg ht]
    nlinarith [sq_nonneg t]
  · rw [holderBranchFin2_zero_neg (lt_of_not_ge ht)]
    nlinarith [sq_nonneg t]

private lemma holder_pair_bound {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    phaseDist ℝ (holderBranchFin2 a) (holderBranchFin2 b) ≤
      4 * ‖Lp.absLp (holderBranchFin2 a) - Lp.absLp (holderBranchFin2 b)‖ ^ ((1 : ℝ) / 2) := by
  set fa := holderBranchFin2 a
  set fb := holderBranchFin2 b
  set Δ := ‖Lp.absLp fa - Lp.absLp fb‖
  have hΔ_nonneg : 0 ≤ Δ := norm_nonneg _
  have hgoal_of_sq : ‖fa - fb‖ ^ 2 ≤ 16 * Δ →
      phaseDist ℝ fa fb ≤ 4 * Δ ^ ((1 : ℝ) / 2) := fun hsq ↦ by
    refine (phaseDist_le_norm_sub_self (𝕜 := ℝ) fa fb).trans ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hΔ_nonneg _))).mp ?_
    rw [mul_pow, ← Real.rpow_natCast (Δ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hΔ_nonneg]
    norm_num
    exact hsq
  have hnorm_sub_sq : ‖fa - fb‖ ^ 2 = (fa 0 - fb 0) ^ 2 + (a - b) ^ 2 := by
    rw [lp_count_norm_sq, Fin.sum_univ_two]
    simp only [lp_count_sub_apply, fa, fb, holderBranchFin2_one]
  have hΔ_sq : Δ ^ 2 = (|fa 0| - |fb 0|) ^ 2 + (|a| - |b|) ^ 2 := by
    rw [lp_count_norm_sub_absLp_sq, Fin.sum_univ_two]
    simp [fa, fb, holderBranchFin2_one]
  have hfa0_pos : 0 ≤ fa 0 := by
    by_cases h : 0 ≤ a
    · rw [show fa 0 = 1 from holderBranchFin2_zero_nonneg h]; norm_num
    · rw [show fa 0 = 1 + a ^ 2 from holderBranchFin2_zero_neg (lt_of_not_ge h)]; positivity
  have hfb0_pos : 0 ≤ fb 0 := by
    by_cases h : 0 ≤ b
    · rw [show fb 0 = 1 from holderBranchFin2_zero_nonneg h]; norm_num
    · rw [show fb 0 = 1 + b ^ 2 from holderBranchFin2_zero_neg (lt_of_not_ge h)]; positivity
  have hcross : ∀ {t u : ℝ}, 0 ≤ t → t ≤ 1 → 0 < u → u ≤ 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ^ 2 = u ^ 4 + (t - u) ^ 2 → u ^ 4 + (t + u) ^ 2 ≤ 16 * δ := by
    intro t u ht0 ht1 hu0 hu1 δ hδ0 hδsq
    have hu2_le : u ^ 2 ≤ δ := (sq_le_sq₀ (sq_nonneg u) hδ0).mp (by nlinarith [sq_nonneg (t - u)])
    have htu_abs : |t - u| ≤ δ := (sq_le_sq₀ (abs_nonneg _) hδ0).mp (by
      rw [sq_abs]
      nlinarith [sq_nonneg (u ^ 2)])
    have htu_le1 : |t - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htu_sq_le : (t - u) ^ 2 ≤ δ := by
      calc (t - u) ^ 2 = |t - u| * |t - u| := by rw [← sq, sq_abs]
        _ ≤ 1 * |t - u| := mul_le_mul_of_nonneg_right htu_le1 (abs_nonneg _)
        _ = |t - u| := one_mul _
        _ ≤ δ := htu_abs
    have hu4_le : u ^ 4 ≤ u ^ 2 := by
      nlinarith [sq_nonneg u, mul_nonneg hu0.le (sub_nonneg.mpr hu1)]
    have hsum_sq : (t + u) ^ 2 ≤ 2 * (t - u) ^ 2 + 8 * u ^ 2 := by
      nlinarith [sq_nonneg (t - 3 * u)]
    linarith
  apply hgoal_of_sq
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · have hsame : ‖fa - fb‖ ^ 2 = Δ ^ 2 := by
      rw [hnorm_sub_sq, hΔ_sq, abs_of_nonneg hfa0_pos, abs_of_nonneg hfb0_pos,
        abs_of_nonneg ha0, abs_of_nonneg hb0]
    have hΔ_le2 : Δ ≤ 2 := (sq_le_sq₀ hΔ_nonneg (by norm_num)).mp (by
      rw [hΔ_sq, abs_of_nonneg hfa0_pos, abs_of_nonneg hfb0_pos,
        show fa 0 = 1 from holderBranchFin2_zero_nonneg ha0,
        show fb 0 = 1 from holderBranchFin2_zero_nonneg hb0,
        abs_of_nonneg ha0, abs_of_nonneg hb0]
      nlinarith [ha.2, hb.2])
    nlinarith
  · have hΔ_eq : Δ ^ 2 = (-b) ^ 4 + (a - (-b)) ^ 2 := by
      rw [hΔ_sq, abs_of_nonneg hfa0_pos, abs_of_nonneg hfb0_pos,
        show fa 0 = 1 from holderBranchFin2_zero_nonneg ha0,
        show fb 0 = 1 + b ^ 2 from holderBranchFin2_zero_neg hb0,
        abs_of_nonneg ha0, abs_of_neg hb0]
      ring
    have hnorm_eq : ‖fa - fb‖ ^ 2 = (-b) ^ 4 + (a + (-b)) ^ 2 := by
      rw [hnorm_sub_sq, show fa 0 = 1 from holderBranchFin2_zero_nonneg ha0,
        show fb 0 = 1 + b ^ 2 from holderBranchFin2_zero_neg hb0]
      ring
    rw [hnorm_eq]
    exact hcross ha0 ha.2 (neg_pos.mpr hb0) (by linarith [hb.1]) hΔ_nonneg hΔ_eq
  · have hΔ_eq : Δ ^ 2 = (-a) ^ 4 + (b - (-a)) ^ 2 := by
      rw [hΔ_sq, abs_of_nonneg hfa0_pos, abs_of_nonneg hfb0_pos,
        show fa 0 = 1 + a ^ 2 from holderBranchFin2_zero_neg ha0,
        show fb 0 = 1 from holderBranchFin2_zero_nonneg hb0,
        abs_of_neg ha0, abs_of_nonneg hb0]
      ring
    have hnorm_eq : ‖fa - fb‖ ^ 2 = (-a) ^ 4 + (b + (-a)) ^ 2 := by
      rw [hnorm_sub_sq, show fa 0 = 1 + a ^ 2 from holderBranchFin2_zero_neg ha0,
        show fb 0 = 1 from holderBranchFin2_zero_nonneg hb0]
      ring
    rw [hnorm_eq]
    exact hcross hb0 hb.2 (neg_pos.mpr ha0) (by linarith [ha.1]) hΔ_nonneg hΔ_eq
  · have hsame : ‖fa - fb‖ ^ 2 = Δ ^ 2 := by
      rw [hnorm_sub_sq, hΔ_sq, abs_of_nonneg hfa0_pos, abs_of_nonneg hfb0_pos,
        abs_of_neg ha0, abs_of_neg hb0]
      ring
    have hΔ_le2 : Δ ≤ 2 := (sq_le_sq₀ hΔ_nonneg (by norm_num)).mp (by
      rw [hΔ_sq, abs_of_nonneg hfa0_pos, abs_of_nonneg hfb0_pos,
        show fa 0 = 1 + a ^ 2 from holderBranchFin2_zero_neg ha0,
        show fb 0 = 1 + b ^ 2 from holderBranchFin2_zero_neg hb0,
        abs_of_neg ha0, abs_of_neg hb0]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1]
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1]
      nlinarith [sq_nonneg a, sq_nonneg b, ha.1, hb.1])
    nlinarith

/-- The non-linear subset `holderNotLipschitzSubsetFin2` satisfies `(1 / 2)`-Hölder stable phase
retrieval with constant `4`. -/
theorem hasHolderStablePhaseRetrieval_holderNotLipschitzSubsetFin2 :
    HasHolderStablePhaseRetrieval ℝ holderNotLipschitzSubsetFin2 (1 / 2) 4 := by
  refine hasHolderStablePhaseRetrieval_iff.mpr ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hsum_ge1 : (1 : ℝ) ≤ ‖holderBranchFin2 a‖ + ‖holderBranchFin2 b‖ := by
    linarith [one_le_norm_holderBranchFin2 a, one_le_norm_holderBranchFin2 b]
  have hrpow_ge1 : (1 : ℝ) ≤ (‖holderBranchFin2 a‖ + ‖holderBranchFin2 b‖) ^ (1 - (1 : ℝ) / 2) :=
    Real.one_le_rpow hsum_ge1 (by norm_num)
  calc phaseDist ℝ (holderBranchFin2 a) (holderBranchFin2 b)
      ≤ 4 * ‖Lp.absLp (holderBranchFin2 a) - Lp.absLp (holderBranchFin2 b)‖ ^ ((1 : ℝ) / 2) :=
        holder_pair_bound ha hb
    _ = 4 * ‖Lp.absLp (holderBranchFin2 a) - Lp.absLp (holderBranchFin2 b)‖ ^
          ((1 : ℝ) / 2) * 1 :=
        (mul_one _).symm
    _ ≤ 4 * ‖Lp.absLp (holderBranchFin2 a) - Lp.absLp (holderBranchFin2 b)‖ ^ ((1 : ℝ) / 2) *
          (‖holderBranchFin2 a‖ + ‖holderBranchFin2 b‖) ^ (1 - (1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity)

/-- The non-linear subset `holderNotLipschitzSubsetFin2` fails `C`-Lipschitz stable phase retrieval
for every `C : ℝ`, demonstrating that linearity is necessary in
`HasHolderStablePhaseRetrieval.hasStablePhaseRetrieval_of_submodule`. -/
theorem not_hasStablePhaseRetrieval_holderNotLipschitzSubsetFin2 (C : ℝ) :
    ¬ HasStablePhaseRetrieval ℝ holderNotLipschitzSubsetFin2 C := by
  intro hspr
  rcases hasStablePhaseRetrieval_iff.mp hspr with ⟨hC1, hbound⟩
  set t : ℝ := (C + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hft_mem : holderBranchFin2 t ∈ holderNotLipschitzSubsetFin2 :=
    ⟨t, ⟨by linarith, ht_le1⟩, rfl⟩
  have hfnt_mem : holderBranchFin2 (-t) ∈ holderNotLipschitzSubsetFin2 :=
    ⟨-t, ⟨by linarith, by linarith⟩, rfl⟩
  have hinner : ⟪holderBranchFin2 t, holderBranchFin2 (-t)⟫_ℝ = 1 := by
    rw [lp_count_inner, Fin.sum_univ_two, holderBranchFin2_zero_nonneg ht_pos.le,
      holderBranchFin2_zero_neg (neg_lt_zero.mpr ht_pos), holderBranchFin2_one,
      holderBranchFin2_one]
    ring
  have hpd_sq : phaseDist ℝ (holderBranchFin2 t) (holderBranchFin2 (-t)) ^ 2 =
      t ^ 4 + 4 * t ^ 2 := by
    rw [phaseDist_sq_eq, hinner, Real.norm_eq_abs, abs_one, lp_count_norm_sq, lp_count_norm_sq,
      Fin.sum_univ_two, Fin.sum_univ_two, holderBranchFin2_zero_nonneg ht_pos.le,
      holderBranchFin2_zero_neg (neg_lt_zero.mpr ht_pos), holderBranchFin2_one,
      holderBranchFin2_one]
    ring
  have hpd_ge : 2 * t ≤ phaseDist ℝ (holderBranchFin2 t) (holderBranchFin2 (-t)) := by
    refine (sq_le_sq₀ (by linarith) phaseDist_nonneg).mp ?_
    rw [hpd_sq]
    nlinarith [sq_nonneg (t ^ 2)]
  have habs_eq :
      ‖Lp.absLp (holderBranchFin2 t) - Lp.absLp (holderBranchFin2 (-t))‖ = t ^ 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg t)).mp ?_
    rw [lp_count_norm_sub_absLp_sq, Fin.sum_univ_two, holderBranchFin2_zero_nonneg ht_pos.le,
      holderBranchFin2_zero_neg (neg_lt_zero.mpr ht_pos), holderBranchFin2_one,
      holderBranchFin2_one, abs_one, abs_of_pos (by positivity : 0 < 1 + (-t) ^ 2), abs_neg,
      abs_of_pos ht_pos]
    ring
  have hle := hbound _ hft_mem _ hfnt_mem
  rw [habs_eq] at hle
  have h2t_le : 2 * t ≤ C * t ^ 2 := hpd_ge.trans hle
  have h2_le : 2 ≤ C * t := by
    refine le_of_mul_le_mul_right ?_ ht_pos
    linarith [h2t_le, show C * t * t = C * t ^ 2 by ring]
  have hCt_lt1 : C * t < 1 := by
    dsimp only [t]
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  linarith

end Witnesses

end

end PaperLib.MeasureTheory
