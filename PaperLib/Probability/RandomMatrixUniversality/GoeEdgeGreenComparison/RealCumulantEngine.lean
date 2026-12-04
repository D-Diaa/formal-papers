module

public import PaperLib.Probability.RandomMatrixUniversality.InterpCumulantEngine
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Interpolated Real Wigner--GOE Cumulant Expansion Engine

standard Lean axioms Stein--Cumulant engine for interpolated real symmetric (`β = 1`)
Wigner--GOE matrices
`M(θ) = cos θ • A + sin θ • G`. Every entry of `α • A + β • G` is real (`IsRealSymmetricEnsemble`)
and varies strictly along `Matrix.symmElementary a k`, with GOE variances `N⁻¹` (`a ≠ k`) and
`2 * N⁻¹` (`a = k`).

## Main declarations

* `ProbabilityTheory.IsInterpolatedRealWigner`,
  `ProbabilityTheory.realSymmetric_eq_sum_symmElementary`.
* `ProbabilityTheory.IsInterpolatedRealWigner.isHermitian_interp`, `isRealSymmetric_interp`,
  `measurable_interp`, `integrable_interp_entry_mul_of_bdd`.
* `ProbabilityTheory.norm_integral_real_lincomb_mul_offDiag_sub_expansion_le`,
  `norm_integral_real_mul_offDiag_sub_expansion_le`,
  `norm_integral_real_deriv_offDiag_sub_expansion_le`.
* `ProbabilityTheory.norm_integral_real_lincomb_mul_diag_sub_expansion_le`,
  `norm_integral_real_mul_diag_sub_expansion_le`,
  `norm_integral_real_deriv_diag_sub_expansion_le`.
* `ProbabilityTheory.abs_integral_real_deriv_offDiag_sub_expansion_le`,
  `abs_integral_real_deriv_diag_sub_expansion_le`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexRCE (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Real Symmetric Basis Decomposition and Interpolated Wigner--GOE Data -/
section RealWignerSetup

/-- Decomposition of any Hermitian matrix with real entries (`(W i j).im = 0`) into real
combinations of diagonal and strictly upper-triangular `Matrix.symmElementary` basis matrices. -/
theorem realSymmetric_eq_sum_symmElementary {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.IsHermitian) (hreal : ∀ i j, (W i j).im = 0) :
    W = ∑ a : Fin N, (W a a).re • Matrix.symmElementary a a +
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (W p.1 p.2).re • Matrix.symmElementary p.1 p.2 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  have hre_eq (u v : Fin N) : ((W u v).re : ℂ) = W u v :=
    Complex.ext rfl (by simpa using (hreal u v).symm)
  have hsymm (u v : Fin N) : (W u v).re = (W v u).re := by
    simpa [Complex.star_def] using (congrArg Complex.re (hW.apply u v)).symm
  have hdiag : (∑ a : Fin N, ((W a a).re : ℂ) * Matrix.symmElementary a a i j) =
      if i = j then W i j else 0 := by
    by_cases hij : i = j
    · subst hij; simp [Matrix.symmElementary_self, Matrix.single_apply, hre_eq i i]
    · have h (a : Fin N) : ¬(a = i ∧ a = j) := fun h ↦ hij (h.1.symm.trans h.2)
      simp [Matrix.symmElementary_self, hij, h]
  have hoff_lt {u v : Fin N} (huv : u < v) :
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        ((W p.1 p.2).re : ℂ) * Matrix.symmElementary p.1 p.2 u v) = ((W u v).re : ℂ) := by
    rw [Finset.sum_eq_single (u, v)]
    · have hnot : ¬(v = u ∧ u = v) := fun h ↦ (ne_of_lt huv) h.2
      rw [Matrix.symmElementary_of_ne (ne_of_lt huv), Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply]; simp [hnot]
    · intro p hp hpuv; have hp_lt := (Finset.mem_filter.mp hp).2
      have hnot1 : ¬(p.1 = u ∧ p.2 = v) := fun h ↦ hpuv (Prod.ext h.1 h.2)
      have hnot2 : ¬(p.2 = u ∧ p.1 = v) := fun h ↦ lt_asymm (h.1 ▸ h.2 ▸ hp_lt) huv
      rw [Matrix.symmElementary_of_ne (ne_of_lt hp_lt), Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply]; simp [hnot1, hnot2]
    · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) hmem
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        ((W p.1 p.2).re : ℂ) * Matrix.symmElementary p.1 p.2 i j) =
      if i = j then 0 else W i j := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      have hnot1 : ¬(p.1 = i ∧ p.2 = i) := fun h ↦ hpne (h.1.trans h.2.symm)
      have hnot2 : ¬(p.2 = i ∧ p.1 = i) := fun h ↦ hpne (h.2.trans h.1.symm)
      rw [Matrix.symmElementary_of_ne hpne, Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply]; simp [hnot1, hnot2]
    · simp only [hij, ↓reduceIte]; rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hoff_lt hlt, hre_eq i j]
      · have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            ((W p.1 p.2).re : ℂ) * Matrix.symmElementary p.1 p.2 i j) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
              ((W p.1 p.2).re : ℂ) * Matrix.symmElementary p.1 p.2 j i :=
          Finset.sum_congr rfl fun p hp ↦ by
            rw [Matrix.symmElementary_of_ne (ne_of_lt (Finset.mem_filter.mp hp).2)]
            simp only [Matrix.add_apply, Matrix.single_apply, and_comm]; ring
        rw [hswap, hoff_lt hgt, hsymm j i, hre_eq i j]
  rw [hdiag, hoff]; split_ifs <;> simp

/-- Abstract probabilistic specification of an interpolated real symmetric (`β = 1`) Wigner--GOE
pair `(A, G)` with `M(θ) = cos θ • A + sin θ • G`, entry bound `R` on `A`, diagonal variance bound
`c₂ / N`, and uniform `√N`-scaled coordinate moment bounds `μ`. -/
structure IsInterpolatedRealWigner {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (A G : Ω → Matrix (Fin N) (Fin N) ℂ) (θ c₂ R : ℝ) (μ : ℕ → ℝ) : Prop where
  hA_herm : ∀ ω, (A ω).IsHermitian
  hG_herm : ∀ ω, (G ω).IsHermitian
  hA_real : IsRealSymmetricEnsemble A
  hG_real : IsRealSymmetricEnsemble G
  hA_meas : ∀ i j, Measurable fun ω ↦ A ω i j
  hG_meas : ∀ i j, Measurable fun ω ↦ G ω i j
  hR_nonneg : 0 ≤ R
  hc₂_nonneg : 0 ≤ c₂
  hμ_nonneg : ∀ r, 0 ≤ μ r
  hA_re_indep : ∀ a k, IndepFun (fun ω ↦ (A ω a k).re)
    (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
      (Real.cos θ * (A ω a k).re) • Matrix.symmElementary a k) P
  hG_re_indep : ∀ a k, IndepFun (fun ω ↦ (G ω a k).re)
    (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
      (Real.sin θ * (G ω a k).re) • Matrix.symmElementary a k) P
  hA_re_mean : ∀ a k, ∫ ω, (A ω a k).re ∂P = 0
  hA_re_var_off : ∀ a k, a ≠ k → ∫ ω, ((A ω a k).re) ^ 2 ∂P = (N : ℝ)⁻¹
  hA_re_var_diag : ∀ a, ∫ ω, ((A ω a a).re) ^ 2 ∂P ≤ c₂ / (N : ℝ)
  hA_re_bound : ∀ ω a k, |(A ω a k).re| ≤ R
  hA_re_mom : ∀ r a k, ∫ ω, |Real.sqrt N * (A ω a k).re| ^ r ∂P ≤ μ r
  hG_re_law_diag : ∀ a,
    P.map (fun ω ↦ (G ω a a).re) = gaussianReal 0 ⟨2 * (N : ℝ)⁻¹, by positivity⟩
  hG_re_law_off : ∀ a k, a ≠ k →
    P.map (fun ω ↦ (G ω a k).re) = gaussianReal 0 ⟨(N : ℝ)⁻¹, by positivity⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω}
  {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}

/-- Every realization of `cos θ • A ω + sin θ • G ω` is Hermitian. -/
theorem IsInterpolatedRealWigner.isHermitian_interp
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (ω : Ω) :
    (Real.cos θ • A ω + Real.sin θ • G ω).IsHermitian :=
  ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
    ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))

/-- Every real linear combination `ω ↦ α • A ω + β • G ω` satisfies `IsRealSymmetricEnsemble`. -/
theorem IsInterpolatedRealWigner.isRealSymmetric_lincomb
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (α β : ℝ) :
    IsRealSymmetricEnsemble (fun ω ↦ α • A ω + β • G ω) := by
  rw [isRealSymmetricEnsemble_def]; intro ω i j
  have hA := (isRealSymmetricEnsemble_def A).mp hdata.hA_real ω i j
  have hG := (isRealSymmetricEnsemble_def G).mp hdata.hG_real ω i j
  simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hA, hG]

/-- The interpolated ensemble `ω ↦ cos θ • A ω + sin θ • G ω` satisfies
`IsRealSymmetricEnsemble`. -/
theorem IsInterpolatedRealWigner.isRealSymmetric_interp
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) :
    IsRealSymmetricEnsemble (fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω) :=
  hdata.isRealSymmetric_lincomb (Real.cos θ) (Real.sin θ)

/-- Exact real-entry formula `(α • A ω + β • G ω) a k = ((α * (A ω a k).re + β * (G ω a k).re) : ℂ)`
for an interpolated real Wigner pair. -/
theorem IsInterpolatedRealWigner.lincomb_apply_eq_ofReal
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (α β : ℝ) (ω : Ω) (a k : Fin N) :
    (α • A ω + β • G ω) a k = ((α * (A ω a k).re + β * (G ω a k).re : ℝ) : ℂ) := by
  have hA : A ω a k = ((A ω a k).re : ℂ) :=
    Complex.ext rfl (by simpa using (isRealSymmetricEnsemble_def A).mp hdata.hA_real ω a k)
  have hG : G ω a k = ((G ω a k).re : ℂ) :=
    Complex.ext rfl (by simpa using (isRealSymmetricEnsemble_def G).mp hdata.hG_real ω a k)
  conv_lhs =>
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.real_smul, hA, hG]
  push_cast; ring

/-- Measurability of the interpolated real Wigner--GOE matrix `ω ↦ cos θ • A ω + sin θ • G ω`. -/
theorem IsInterpolatedRealWigner.measurable_interp
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) :
    Measurable fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω := by
  refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦ ?_
  rw [show (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) u v) =
      fun ω ↦ (Real.cos θ : ℂ) * A ω u v + (Real.sin θ : ℂ) * G ω u v from funext fun ω ↦ by
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]]
  exact (measurable_const.mul (hdata.hA_meas u v)).add (measurable_const.mul (hdata.hG_meas u v))

private lemma integrable_gaussian_mul_of_bdd {X : Ω → ℝ} {g : Ω → ℂ} {v : ℝ≥0} {Kg : ℝ}
    (hX : Measurable X) (hXlaw : P.map X = gaussianReal 0 v) (hg_meas : Measurable g)
    (hg_bdd : ∀ ω, ‖g ω‖ ≤ Kg) (c : ℝ) : Integrable (fun ω ↦ ((c * X ω : ℝ) : ℂ) * g ω) P := by
  have h1g : Integrable (fun x : ℝ ↦ |x|) (P.map X) := by
    rw [hXlaw]; simpa only [id_eq, Real.norm_eq_abs] using
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp))).norm
  have h1X : Integrable (fun ω ↦ |X ω|) P := by
    rwa [integrable_map_measure continuous_abs.aestronglyMeasurable hX.aemeasurable] at h1g
  exact (h1X.const_mul (|c| * Kg)).mono'
    ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hX)).mul
      hg_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hg_bdd ω) (by positivity)).trans_eq (by ring))

private lemma integrable_bounded_mul_of_bdd [IsProbabilityMeasure P] {X : Ω → ℝ} {g : Ω → ℂ}
    {Kg : ℝ} (hR : 0 ≤ R) (hX : Measurable X) (hXb : ∀ ω, |X ω| ≤ R) (hg_meas : Measurable g)
    (hg_bdd : ∀ ω, ‖g ω‖ ≤ Kg) (c : ℝ) : Integrable (fun ω ↦ ((c * X ω : ℝ) : ℂ) * g ω) P :=
  (integrable_const (|c| * R * Kg)).mono'
    ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hX)).mul
      hg_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hXb ω) (abs_nonneg c)) (hg_bdd ω)
        (norm_nonneg _) (mul_nonneg (abs_nonneg c) hR))

/-- Integrability of `(α • A ω + β • G ω) a j * g ω` for any bounded measurable complex-valued
random variable `g`. -/
theorem IsInterpolatedRealWigner.integrable_lincomb_entry_mul_of_bdd [IsProbabilityMeasure P]
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (α β : ℝ)
    (g : Ω → ℂ) {Kg : ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ ω, ‖g ω‖ ≤ Kg) (a j : Fin N) :
    Integrable (fun ω ↦ (α • A ω + β • G ω) a j * g ω) P := by
  have hAre := Complex.continuous_re.measurable.comp (hdata.hA_meas a j)
  have hGre := Complex.continuous_re.measurable.comp (hdata.hG_meas a j)
  rw [show (fun ω ↦ (α • A ω + β • G ω) a j * g ω) =
      fun ω ↦ ((α * (A ω a j).re : ℝ) : ℂ) * g ω + ((β * (G ω a j).re : ℝ) : ℂ) * g ω from
    funext fun ω ↦ by rw [hdata.lincomb_apply_eq_ofReal α β ω a j, Complex.ofReal_add, add_mul]]
  refine (integrable_bounded_mul_of_bdd hdata.hR_nonneg hAre
    (fun ω ↦ hdata.hA_re_bound ω a j) hg_meas hg_bdd α).add ?_
  by_cases haj : a = j
  · subst haj; exact integrable_gaussian_mul_of_bdd hGre (hdata.hG_re_law_diag a) hg_meas hg_bdd β
  · exact integrable_gaussian_mul_of_bdd hGre (hdata.hG_re_law_off a j haj) hg_meas hg_bdd β

/-- Integrability of `(cos θ • A ω + sin θ • G ω) a j * g ω` for any bounded measurable
complex-valued random variable `g`. -/
theorem IsInterpolatedRealWigner.integrable_interp_entry_mul_of_bdd [IsProbabilityMeasure P]
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ)
    (g : Ω → ℂ) {Kg : ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ ω, ‖g ω‖ ≤ Kg) (a j : Fin N) :
    Integrable (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) a j * g ω) P :=
  hdata.integrable_lincomb_entry_mul_of_bdd (Real.cos θ) (Real.sin θ) g hg_meas hg_bdd a j

end RealWignerSetup

/-! ### Section 2: Single-Coordinate Stein--Cumulant Master Expansions (`β = 1`) -/
section RealMasterExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω}
  {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}

private lemma iteratedDeriv_comp_smul_shift_rce {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {Y B : Matrix (Fin N) (Fin N) ℂ} {c x : ℝ} {ℓ : ℕ}
    (hf : ContDiff ℝ (ℓ : ℕ∞) (fun t : ℝ ↦ f (Y + t • B))) :
    iteratedDeriv ℓ (fun s : ℝ ↦ f (Y + (c * s) • B)) x =
      (c ^ ℓ : ℝ) • iteratedDeriv ℓ (fun t : ℝ ↦ f ((Y + (c * x) • B) + t • B)) 0 := by
  have h1 := congrFun (iteratedDeriv_comp_const_smul (n := ℓ) hf c) x
  rw [show (fun t : ℝ ↦ f ((Y + (c * x) • B) + t • B)) =
      fun t ↦ (fun u : ℝ ↦ f (Y + u • B)) (t + c * x) from funext fun t ↦ by
    rw [add_assoc, ← add_smul, add_comm t],
    congrFun (iteratedDeriv_comp_add_const ℓ (fun u : ℝ ↦ f (Y + u • B)) (c * x)) 0, zero_add]
  exact h1

private lemma continuous_f_shift_rce {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (c : ℝ) :
    Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart p.2 + (c * p.1) • B)) := by
  rw [show (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart p.2 + (c * p.1) • B)) =
      fun p ↦ f (hermPart (hermPart p.2 + (c * p.1) • B)) from funext fun p ↦ by
    rw [hermPart_eq_self ((isHermitian_hermPart p.2).add (hB.smul (by simp [IsSelfAdjoint])))]]
  exact hf_cont.comp ((continuous_hermPart.comp continuous_snd).add
    ((continuous_const.mul continuous_fst).smul continuous_const))

private lemma integrable_iteratedDeriv_shift_prod_rce
    {μ_prod : Measure (ℝ × Matrix (Fin N) (Fin N) ℂ)} [IsFiniteMeasure μ_prod]
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    {ℓ : ℕ} (c : ℝ) (hf_cd : ∀ y, ContDiff ℝ (ℓ : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • B))
    (hd_cont : Continuous fun y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0)
    (hd_bdd : ∃ K, ∀ y (t : ℝ), ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K) :
    Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun s : ℝ ↦ f (hermPart p.2 + (c * s) • B)) p.1) μ_prod := by
  obtain ⟨Kd, hKd⟩ := hd_bdd
  have hdeq (p : ℝ × Matrix (Fin N) (Fin N) ℂ) :
      iteratedDeriv ℓ (fun s : ℝ ↦ f (hermPart p.2 + (c * s) • B)) p.1 =
        (c ^ ℓ : ℝ) • iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0 :=
    iteratedDeriv_comp_smul_shift_rce (hf_cd p.2)
  have hcont : Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun s : ℝ ↦ f (hermPart p.2 + (c * s) • B)) p.1) := by
    rw [show (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun s : ℝ ↦ f (hermPart p.2 + (c * s) • B)) p.1) = fun p ↦ (c ^ ℓ : ℝ) •
          iteratedDeriv ℓ (fun t : ℝ ↦
            f (hermPart (hermPart p.2 + (c * p.1) • B) + t • B)) 0 from funext fun p ↦ by
      rw [hdeq p, hermPart_eq_self ((isHermitian_hermPart p.2).add
        (hB.smul (by simp [IsSelfAdjoint])))]]
    exact (continuous_const (y := (c ^ ℓ : ℝ))).smul (hd_cont.comp
      ((continuous_hermPart.comp continuous_snd).add
        ((continuous_const.mul continuous_fst).smul continuous_const)))
  refine (integrable_const (|c| ^ ℓ * Kd)).mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [hdeq p, norm_smul, Real.norm_eq_abs, abs_pow,
    show (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) =
      fun t : ℝ ↦ (fun u : ℝ ↦ f (hermPart p.2 + u • B)) (t + c * p.1) from funext fun t ↦ by
      rw [add_assoc, ← add_smul, add_comm t],
    congrFun (iteratedDeriv_comp_add_const ℓ (fun u : ℝ ↦ f (hermPart p.2 + u • B))
      (c * p.1)) 0, zero_add]
  exact mul_le_mul_of_nonneg_left (hKd p.2 (c * p.1)) (pow_nonneg (abs_nonneg c) ℓ)

private lemma norm_le_of_eq_ofReal_mul {α B : ℝ} {z w : ℂ} (heq : z = (α : ℂ) * w)
    (hw : ‖w‖ ≤ B) : ‖z‖ ≤ |α| * B := by
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg α)

private lemma norm_sub_sub_of_add_eq {zM zA d sumTerm : ℂ} {cA cG c1 K : ℝ}
    (hM : zM = zA + (cG : ℂ) * d) (hc1 : cA + cG = c1)
    (hA : ‖zA - (cA : ℂ) * d - sumTerm‖ ≤ K) : ‖zM - (c1 : ℂ) * d - sumTerm‖ ≤ K := by
  have h : zM - (c1 : ℂ) * d - sumTerm = zA - (cA : ℂ) * d - sumTerm := by
    rw [hM, ← hc1, Complex.ofReal_add]; ring
  rwa [h]

private lemma mul_rem_le_of_abs_le_one {X : Ω → ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {S : Matrix (Fin N) (Fin N) ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} {α c : ℝ}
    (hα : |α| ≤ 1) (hMS0 : ∀ y, 0 ≤ M_S y) :
    |α| * ((∫ ω, M_S (M ω - (c * X ω) • S) ∂P) *
      cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P)) ≤
    (∫ ω, M_S (M ω - (c * X ω) • S) ∂P) *
      cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P) :=
  mul_le_of_le_one_left (mul_nonneg (integral_nonneg fun _ ↦ hMS0 _)
    (cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) r))
    hα

variable [IsProbabilityMeasure P]

private lemma norm_integral_coord_cumulant_le_rce {X : Ω → ℝ} {Y : Ω → Matrix (Fin N) (Fin N) ℂ}
    {B : Matrix (Fin N) (Fin N) ℂ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {M_rem : Matrix (Fin N) (Fin N) ℂ → ℝ} {α c : ℝ} {L : ℕ} (hL : 2 ≤ L) (hB : B.IsHermitian)
    (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hY_herm : ∀ ω, (Y ω).IsHermitian) (hX0 : ∫ ω, X ω ∂P = 0) (hXR : ∀ ω, |X ω| ≤ R)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • B))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous fun y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ), ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K)
    (hM_meas : Measurable M_rem) (hM_bdd : ∃ K, ∀ y, |M_rem y| ≤ K)
    (hM : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦ f (hermPart y + (c * s) • B)) t‖ ≤ M_rem y) :
    ‖∫ ω, ((α * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P -
        ((α * c * ∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L, (((α * c ^ ℓ * momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P)‖ ≤
      |α| * (∫ ω, M_rem (Y ω) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P) := by
  let g : ℝ × Matrix (Fin N) (Fin N) ℂ → ℂ := fun p ↦ f (hermPart p.2 + (c * p.1) • B)
  have hg_cd (y : Matrix (Fin N) (Fin N) ℂ) : ContDiff ℝ (L : ℕ) (fun s : ℝ ↦ g (s, y)) :=
    (hf_cd y).comp ((contDiff_const (c := c)).mul contDiff_id)
  obtain ⟨Kf, hKf⟩ := hf_bdd
  have hKf_sh (y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : ‖f (hermPart y + t • B)‖ ≤ Kf := by
    simpa only [hermPart_eq_self ((isHermitian_hermPart y).add
      (hB.smul (k := t) (by simp [IsSelfAdjoint])))] using hKf (hermPart y + t • B)
  have hg_int : Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ (p.1 : ℂ) * g p)
      ((P.map X).prod (P.map Y)) := by
    have hX_ae : ∀ᵐ p ∂((P.map X).prod (P.map Y)), |p.1| ≤ R :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        ((ae_map_iff hXm.aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr (.of_forall hXR))
    refine (integrable_const (R * Kf)).mono'
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_f_shift_rce hB hf_cont c)).aestronglyMeasurable ?_
    filter_upwards [hX_ae] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hp (hKf_sh p.2 (c * p.1)) (norm_nonneg _) (le_trans (abs_nonneg _) hp)
  have hderiv_eq (ℓ : ℕ) (hℓ : ℓ ≤ L) (y : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
      iteratedDeriv ℓ (fun s : ℝ ↦ g (s, y)) x =
        (c ^ ℓ : ℝ) • iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + (c * x) • B + t • B)) 0 :=
    iteratedDeriv_comp_smul_shift_rce ((hf_cd y).of_le (by exact_mod_cast hℓ))
  have hderiv_int : ∀ ℓ ∈ Finset.Ico 1 L, Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun s : ℝ ↦ g (s, p.2)) p.1) ((P.map X).prod (P.map Y)) := fun ℓ hℓ ↦
    integrable_iteratedDeriv_shift_prod_rce hB c
      (fun y ↦ (hf_cd y).of_le (by exact_mod_cast (Finset.mem_Ico.mp hℓ).2.le))
      (hderiv_cont ℓ hℓ) (hderiv_bdd ℓ hℓ)
  have hM_int : Integrable M_rem (P.map Y) := by
    obtain ⟨KM, hKM⟩ := hM_bdd
    exact (integrable_const KM).mono' hM_meas.aestronglyMeasurable
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hKM y)
  have hmain := norm_integral_indep_mul_sub_cumulant_sum_le hXm hYm hXY hX0 (.of_forall hXR)
    hg_cd hg_int hderiv_int hM_int hM
  have hsplit : Finset.Ico 1 L = insert 1 (Finset.Ico 2 L) := by
    ext ℓ; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [mul_assoc (|α|)]; refine norm_le_of_eq_ofReal_mul ?_ hmain
  rw [hsplit, Finset.sum_insert (by simp), mul_sub, mul_add, ← sub_sub]
  have hA1 : (α : ℂ) * ∫ ω, (X ω : ℂ) * g (X ω, Y ω) ∂P =
      ∫ ω, ((α * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [g, hermPart_eq_self (hY_herm ω), Complex.ofReal_mul, mul_assoc]
  have hA2 : (α : ℂ) * (((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (1 + 1) /
          ((1 : ℕ).factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 1 (fun s : ℝ ↦ g (s, Y ω)) (X ω) ∂P) =
      ((α * c * ∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) *
        ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P := by
    rw [show (1 : ℕ) + 1 = 2 from rfl, momentCumulant_two, Nat.factorial_one, Nat.cast_one,
      div_one, show (fun ω ↦ iteratedDeriv 1 (fun s : ℝ ↦ g (s, Y ω)) (X ω)) =
        fun ω ↦ (c : ℂ) * deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 from
      funext fun ω ↦ by rw [hderiv_eq 1 (by omega) (Y ω) (X ω), hermPart_eq_self (hY_herm ω),
        pow_one, iteratedDeriv_one, Complex.real_smul], integral_const_mul]; push_cast; ring
  have hA3 : (α : ℂ) * ∑ ℓ ∈ Finset.Ico 2 L,
        ((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun s : ℝ ↦ g (s, Y ω)) (X ω) ∂P =
      ∑ ℓ ∈ Finset.Ico 2 L, (((α * c ^ ℓ * momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) /
          (ℓ.factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [show (fun ω ↦ iteratedDeriv ℓ (fun s : ℝ ↦ g (s, Y ω)) (X ω)) =
        fun ω ↦ ((c ^ ℓ : ℝ) : ℂ) *
          iteratedDeriv ℓ (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 from
      funext fun ω ↦ by rw [hderiv_eq ℓ (Finset.mem_Ico.mp hℓ).2.le (Y ω) (X ω),
        hermPart_eq_self (hY_herm ω), Complex.real_smul], integral_const_mul]; push_cast; ring
  rw [hA1, hA2, hA3]

private lemma integral_coord_gaussian_eq_rce {X : Ω → ℝ} {Y : Ω → Matrix (Fin N) (Fin N) ℂ}
    {B : Matrix (Fin N) (Fin N) ℂ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {β c : ℝ} {v : ℝ≥0}
    (hB : B.IsHermitian) (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hY_herm : ∀ ω, (Y ω).IsHermitian) (hXlaw : P.map X = gaussianReal 0 v)
    (hf_cd : ∀ y, ContDiff ℝ (1 : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • B))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hdf_cont : Continuous fun y ↦ iteratedDeriv 1 (fun t : ℝ ↦ f (hermPart y + t • B)) 0)
    (hdf_bdd : ∃ K, ∀ y (t : ℝ), ‖iteratedDeriv 1 (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K) :
    ∫ ω, ((β * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P =
      ((β * c * (v : ℝ) : ℝ) : ℂ) *
        ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P := by
  let g : ℝ × Matrix (Fin N) (Fin N) ℂ → ℂ := fun p ↦ f (hermPart p.2 + (c * p.1) • B)
  have hg_diff (y : Matrix (Fin N) (Fin N) ℂ) : Differentiable ℝ (fun s : ℝ ↦ g (s, y)) :=
    ((hf_cd y).comp ((contDiff_const (c := c)).mul contDiff_id)).differentiable one_ne_zero
  obtain ⟨Kf, hKf⟩ := hf_bdd
  have hKf_sh (y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : ‖f (hermPart y + t • B)‖ ≤ Kf := by
    simpa only [hermPart_eq_self ((isHermitian_hermPart y).add
      (hB.smul (k := t) (by simp [IsSelfAdjoint])))] using hKf (hermPart y + t • B)
  have h1g : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) := by
    simpa only [id_eq, Real.norm_eq_abs] using
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp))).norm
  have hg_int : Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ (p.1 : ℂ) * g p)
      ((gaussianReal 0 v).prod (P.map Y)) := by
    refine ((h1g.comp_fst (P.map Y)).const_mul Kf).mono'
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_f_shift_rce hB hf_cont c)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Kf]
    exact mul_le_mul_of_nonneg_left (hKf_sh p.2 (c * p.1)) (abs_nonneg p.1)
  have hderiv_eq (y : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
      deriv (fun s : ℝ ↦ g (s, y)) x =
        (c : ℂ) * deriv (fun t : ℝ ↦ f (hermPart y + (c * x) • B + t • B)) 0 := by
    simpa only [iteratedDeriv_one, pow_one, Complex.real_smul] using
      iteratedDeriv_comp_smul_shift_rce (ℓ := 1) (c := c) (x := x) (hf_cd y)
  have hdg_int : Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      deriv (fun s : ℝ ↦ g (s, p.2)) p.1) ((gaussianReal 0 v).prod (P.map Y)) := by
    simpa only [iteratedDeriv_one] using
      integrable_iteratedDeriv_shift_prod_rce hB c hf_cd hdf_cont hdf_bdd
  have hstein := integral_indep_mul_eq_var_mul_integral_deriv_gaussian v hXm hYm hXY hXlaw
    hg_diff hg_int hdg_int
  have hL : ∫ ω, ((β * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P =
      (β : ℂ) * ∫ ω, (X ω : ℂ) * g (X ω, Y ω) ∂P := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [g, hermPart_eq_self (hY_herm ω), Complex.ofReal_mul, mul_assoc]
  have hR : ∫ ω, deriv (fun s : ℝ ↦ g (s, Y ω)) (X ω) ∂P =
      (c : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [hderiv_eq (Y ω) (X ω), hermPart_eq_self (hY_herm ω)]
  rw [hL, hstein, hR]; push_cast; ring

private lemma norm_integral_real_lincomb_entry_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (α β : ℝ) (a k : Fin N) {v : ℝ≥0} {c1 : ℝ}
    (hGlaw : P.map (fun ω ↦ (G ω a k).re) = gaussianReal 0 v)
    (hc1 : α * Real.cos θ * (∫ ω, (A ω a k).re ^ 2 ∂P) + β * Real.sin θ * (v : ℝ) = c1)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a k)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → ‖iteratedDeriv L (fun s : ℝ ↦
      f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t‖ ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω; let S := Matrix.symmElementary a k
    ‖∫ ω, (α • A ω + β • G ω) a k * f (M ω) ∂P -
        (c1 : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L, (((α * Real.cos θ ^ ℓ *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      |α| * ((∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P)) := by
  intro M S
  have hS_herm : S.IsHermitian := Matrix.isHermitian_symmElementary a k
  have hM_herm (ω : Ω) : (M ω).IsHermitian := hdata.isHermitian_interp ω
  have hM_meas : Measurable M := hdata.measurable_interp
  have hAre_meas : Measurable (fun ω ↦ (A ω a k).re) :=
    Complex.continuous_re.measurable.comp (hdata.hA_meas a k)
  have hGre_meas : Measurable (fun ω ↦ (G ω a k).re) :=
    Complex.continuous_re.measurable.comp (hdata.hG_meas a k)
  have hY_meas (X : Ω → ℝ) (hX : Measurable X) (c : ℝ) :
      Measurable (fun ω ↦ M ω - (c * X ω) • S) :=
    hM_meas.sub ((measurable_const.mul hX).smul measurable_const)
  have hY_herm (X : Ω → ℝ) (c : ℝ) (ω : Ω) : (M ω - (c * X ω) • S).IsHermitian :=
    (hM_herm ω).sub (hS_herm.smul (by simp [IsSelfAdjoint]))
  have h1mem : 1 ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hA1 := norm_integral_coord_cumulant_le_rce (α := α) (c := Real.cos θ) hL hS_herm hAre_meas
    (hY_meas _ hAre_meas (Real.cos θ)) (hdata.hA_re_indep a k)
    (hY_herm _ (Real.cos θ)) (hdata.hA_re_mean a k) (fun ω ↦ hdata.hA_re_bound ω a k)
    hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS
  have hG1 := integral_coord_gaussian_eq_rce (β := β) (c := Real.sin θ) hS_herm hGre_meas
    (hY_meas _ hGre_meas (Real.sin θ)) (hdata.hG_re_indep a k) (hY_herm _ (Real.sin θ)) hGlaw
    (fun y ↦ (hf_cd y).of_le (by exact_mod_cast (by omega : 1 ≤ L)))
    hf_cont hf_bdd (hderiv_cont 1 h1mem) (hderiv_bdd 1 h1mem)
  simp only [S, sub_add_cancel] at hA1 hG1
  have hM_split (ω : Ω) : (α • A ω + β • G ω) a k * f (M ω) =
      ((α * (A ω a k).re : ℝ) : ℂ) * f (M ω) + ((β * (G ω a k).re : ℝ) : ℂ) * f (M ω) := by
    rw [hdata.lincomb_apply_eq_ofReal α β ω a k, Complex.ofReal_add, add_mul]
  obtain ⟨Kf, hKf⟩ := hf_bdd
  have hfM_meas : Measurable (fun ω ↦ f (M ω)) := by
    rw [show (fun ω ↦ f (M ω)) = fun ω ↦ f (hermPart (M ω)) from
      funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]]
    exact hf_cont.measurable.comp hM_meas
  have hfM_bdd (ω : Ω) : ‖f (M ω)‖ ≤ Kf := by
    simpa only [hermPart_eq_self (hM_herm ω)] using hKf (M ω)
  have hint1 := integrable_bounded_mul_of_bdd (P := P) hdata.hR_nonneg hAre_meas
    (fun ω ↦ hdata.hA_re_bound ω a k) hfM_meas hfM_bdd α
  have hint2 := integrable_gaussian_mul_of_bdd hGre_meas hGlaw hfM_meas hfM_bdd β
  have hint_eq : ∫ ω, (α • A ω + β • G ω) a k * f (M ω) ∂P =
      ∫ ω, ((α * (A ω a k).re : ℝ) : ℂ) * f (M ω) ∂P +
        ((β * Real.sin θ * (v : ℝ) : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P := by
    change ∫ ω, ((β * (G ω a k).re : ℝ) : ℂ) * f (M ω) ∂P =
        ((β * Real.sin θ * (v : ℝ) : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P at hG1
    simp_rw [hM_split]; rw [integral_add hint1 hint2, hG1]
  exact norm_sub_sub_of_add_eq hint_eq hc1 (by simpa only [S, mul_assoc] using hA1)

/-- **General off-diagonal Stein--Cumulant expansion (`β = 1`)** for `(α • A + β • G) a k * f (M)`
(`a ≠ k`) along `S = Matrix.symmElementary a k` with `c1 = (α * cos θ + β * sin θ) * N⁻¹`. -/
theorem norm_integral_real_lincomb_mul_offDiag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (α β : ℝ) {a k : Fin N} (hak : a ≠ k)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a k)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → ‖iteratedDeriv L (fun s : ℝ ↦
      f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t‖ ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω; let S := Matrix.symmElementary a k
    let c1 : ℝ := (α * Real.cos θ + β * Real.sin θ) * (N : ℝ)⁻¹
    ‖∫ ω, (α • A ω + β • G ω) a k * f (M ω) ∂P -
        (c1 : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L, (((α * Real.cos θ ^ ℓ *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      |α| * ((∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P)) :=
  norm_integral_real_lincomb_entry_sub_expansion_le hdata α β a k (hdata.hG_re_law_off a k hak)
    (by
      change α * Real.cos θ * (∫ ω, (A ω a k).re ^ 2 ∂P) + β * Real.sin θ * (N : ℝ)⁻¹ =
        (α * Real.cos θ + β * Real.sin θ) * (N : ℝ)⁻¹
      rw [hdata.hA_re_var_off a k hak]; ring)
    hL hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS

/-- **Master off-diagonal Stein--Cumulant expansion (`β = 1`)** for
`M(θ) = cos θ • A + sin θ • G` at `a ≠ k` with variance term `N⁻¹ ∂_{S_{ak}}`. -/
theorem norm_integral_real_mul_offDiag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) {a k : Fin N} (hak : a ≠ k)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a k)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → ‖iteratedDeriv L (fun s : ℝ ↦
      f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t‖ ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω; let S := Matrix.symmElementary a k
    ‖∫ ω, M ω a k * f (M ω) ∂P -
        ((N : ℝ)⁻¹ : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L, (((Real.cos θ ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) := by
  intro M S
  have hgen := norm_integral_real_lincomb_entry_sub_expansion_le hdata (Real.cos θ) (Real.sin θ)
    a k (hdata.hG_re_law_off a k hak) (c1 := (N : ℝ)⁻¹)
    (by
      change Real.cos θ * Real.cos θ * (∫ ω, (A ω a k).re ^ 2 ∂P) +
          Real.sin θ * Real.sin θ * (N : ℝ)⁻¹ = (N : ℝ)⁻¹
      rw [hdata.hA_re_var_off a k hak, ← add_mul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_mul])
    hL hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS
  have hpow (ℓ : ℕ) : Real.cos θ * Real.cos θ ^ ℓ = Real.cos θ ^ (ℓ + 1) := (pow_succ' _ _).symm
  dsimp only at hgen; simp only [hpow, Complex.ofReal_inv, Complex.ofReal_natCast] at hgen ⊢
  exact hgen.trans (mul_rem_le_of_abs_le_one (Real.abs_cos_le_one θ) fun y ↦
    (norm_nonneg _).trans (hMS y 0 (by simpa using hdata.hR_nonneg)))

/-- **Off-diagonal Stein--Cumulant expansion for `∂_θ M(θ) = -sin θ • A + cos θ • G` (`β = 1`)**
at `a ≠ k`: the `ℓ = 1` variance terms cancel identically. -/
theorem norm_integral_real_deriv_offDiag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) {a k : Fin N} (hak : a ≠ k)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a k)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a k)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → ‖iteratedDeriv L (fun s : ℝ ↦
      f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t‖ ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω; let S := Matrix.symmElementary a k
    ‖∫ ω, ((-Real.sin θ) • A ω + Real.cos θ • G ω) a k * f (M ω) ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L, (((-Real.sin θ * Real.cos θ ^ ℓ *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) := by
  intro M S
  have hgen := norm_integral_deriv_coord_le (P := P)
    (X_A := fun ω ↦ (A ω a k).re) (X_G := fun ω ↦ (G ω a k).re) (M := M) (B := S)
    (f := f) (M_rem := M_S) (θ := θ) (R := R) (v := ⟨(N : ℝ)⁻¹, by positivity⟩)
    hL hdata.hR_nonneg (Matrix.isHermitian_symmElementary a k)
    hdata.isHermitian_interp hdata.measurable_interp
    (Complex.continuous_re.measurable.comp (hdata.hA_meas a k))
    (Complex.continuous_re.measurable.comp (hdata.hG_meas a k))
    (hdata.hA_re_indep a k) (hdata.hG_re_indep a k)
    (hdata.hA_re_mean a k) (hdata.hA_re_var_off a k hak)
    (fun ω ↦ hdata.hA_re_bound ω a k) (hdata.hG_re_law_off a k hak)
    hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS
  rwa [show (fun ω ↦ ((-Real.sin θ) • A ω + Real.cos θ • G ω) a k * f (M ω)) =
      fun ω ↦ (((-Real.sin θ * (A ω a k).re + Real.cos θ * (G ω a k).re : ℝ) : ℂ) * f (M ω)) from
    funext fun ω ↦ by rw [hdata.lincomb_apply_eq_ofReal (-Real.sin θ) (Real.cos θ) ω a k]]

/-- **General diagonal Stein--Cumulant expansion (`β = 1`)** for
`(α • A + β • G) a a * f (M(θ))` with GOE diagonal variance `2 * N⁻¹`. -/
theorem norm_integral_real_lincomb_mul_diag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (α β : ℝ) (a : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a a)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → ‖iteratedDeriv L (fun s : ℝ ↦
      f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a a)) t‖ ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω; let S := Matrix.symmElementary a a
    let c1 : ℝ := α * Real.cos θ * (∫ ω, ((A ω a a).re) ^ 2 ∂P) + β * Real.sin θ * (2 * (N : ℝ)⁻¹)
    ‖∫ ω, (α • A ω + β • G ω) a a * f (M ω) ∂P -
        (c1 : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L, (((α * Real.cos θ ^ ℓ *
            momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      |α| * ((∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P)) :=
  norm_integral_real_lincomb_entry_sub_expansion_le hdata α β a a (hdata.hG_re_law_diag a) rfl hL
    hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS

/-- **`L = 2` diagonal Stein--Cumulant expansion (`β = 1`)** for `M(θ)` at `(a, a)`. -/
theorem norm_integral_real_mul_diag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (a : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hf_cd : ∀ y, ContDiff ℝ (2 : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 2, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 2, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a a)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → ‖iteratedDeriv 2 (fun s : ℝ ↦
      f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a a)) t‖ ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω; let S := Matrix.symmElementary a a
    let c1 : ℝ :=
      Real.cos θ ^ 2 * (∫ ω, ((A ω a a).re) ^ 2 ∂P) + Real.sin θ ^ 2 * (2 * (N : ℝ)⁻¹)
    ‖∫ ω, M ω a a * f (M ω) ∂P -
        (c1 : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P‖ ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff 2 (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) := by
  intro M S c1
  have hgen := norm_integral_real_lincomb_entry_sub_expansion_le hdata (Real.cos θ) (Real.sin θ)
    a a (hdata.hG_re_law_diag a) (c1 := c1)
    (by
      change Real.cos θ * Real.cos θ * (∫ ω, (A ω a a).re ^ 2 ∂P) +
        Real.sin θ * Real.sin θ * (2 * (N : ℝ)⁻¹) = c1
      dsimp only [c1]; ring)
    (L := 2) le_rfl hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS
  dsimp only at hgen; simp only [Finset.Ico_self, Finset.sum_empty, sub_zero] at hgen
  exact hgen.trans (mul_rem_le_of_abs_le_one (Real.abs_cos_le_one θ) fun y ↦
    (norm_nonneg _).trans (hMS y 0 (by simpa using hdata.hR_nonneg)))

/-- **`L = 2` diagonal Stein--Cumulant expansion for `∂_θ M(θ)` (`β = 1`)** at `(a, a)`. -/
theorem norm_integral_real_deriv_diag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (a : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hf_cd : ∀ y, ContDiff ℝ (2 : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a))
    (hf_cont : Continuous fun y ↦ f (hermPart y)) (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 2, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 2, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a a)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → ‖iteratedDeriv 2 (fun s : ℝ ↦
      f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a a)) t‖ ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω; let S := Matrix.symmElementary a a
    let c1 : ℝ := -Real.sin θ * Real.cos θ * (∫ ω, ((A ω a a).re) ^ 2 ∂P) +
      Real.cos θ * Real.sin θ * (2 * (N : ℝ)⁻¹)
    ‖∫ ω, ((-Real.sin θ) • A ω + Real.cos θ • G ω) a a * f (M ω) ∂P -
        (c1 : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P‖ ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff 2 (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) := by
  intro M S c1
  have hgen := norm_integral_real_lincomb_entry_sub_expansion_le hdata (-Real.sin θ) (Real.cos θ)
    a a (hdata.hG_re_law_diag a) (c1 := c1) rfl (L := 2) le_rfl
    hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS
  dsimp only at hgen; simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, abs_neg] at hgen
  exact hgen.trans (mul_rem_le_of_abs_le_one (Real.abs_sin_le_one θ) fun y ↦
    (norm_nonneg _).trans (hMS y 0 (by simpa using hdata.hR_nonneg)))

end RealMasterExpansion

/-! ### Section 3: Real-Valued Coordinate Derivative Wrappers for `GoeEdgeCoordCumulants` -/
section RealValuedWrappers

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}

private lemma iteratedDeriv_ofReal_comp {h : ℝ → ℝ} {m : ℕ} {t : ℝ}
    (hh : ContDiff ℝ (m : ℕ∞) h) :
    iteratedDeriv m (fun s : ℝ ↦ ((h s : ℝ) : ℂ)) t = ((iteratedDeriv m h t : ℝ) : ℂ) := by
  simpa [Function.comp_def] using
    Complex.ofRealCLM.iteratedDeriv_comp_left (hh.contDiffAt (x := t)) (i := m) le_rfl

private lemma ofReal_comp_hermPart_setup {L : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {g M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hf : f = fun y ↦ (g y : ℂ))
    (hg_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ g (hermPart y + t • S))
    (hg_cont : Continuous fun y ↦ g (hermPart y)) (hg_bdd : ∃ K, ∀ y, |g (hermPart y)| ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous fun y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ g (hermPart y + t • S)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ), |iteratedDeriv ℓ (fun u : ℝ ↦ g (hermPart y + u • S)) t| ≤ K)
    (hMS : ∀ y t, |t| ≤ R →
      |iteratedDeriv L (fun s : ℝ ↦ g (hermPart y + (Real.cos θ * s) • S)) t| ≤ M_S y) :
    (∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ f (hermPart y + t • S)) ∧
    (Continuous fun y ↦ f (hermPart y)) ∧ (∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K) ∧
    (∀ y ℓ, ℓ ≤ L → ∀ t, iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • S)) t =
      ((iteratedDeriv ℓ (fun u : ℝ ↦ g (hermPart y + u • S)) t : ℝ) : ℂ)) ∧
    (∀ ℓ ∈ Finset.Ico 1 L, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • S)) 0) ∧
    (∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • S)) t‖ ≤ K) ∧
    (∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦ f (hermPart y + (Real.cos θ * s) • S)) t‖ ≤ M_S y) := by
  subst hf
  have hiter (y : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ) (hℓ : ℓ ≤ L) (t : ℝ) :
      iteratedDeriv ℓ (fun u : ℝ ↦ ((g (hermPart y + u • S) : ℝ) : ℂ)) t =
        ((iteratedDeriv ℓ (fun u : ℝ ↦ g (hermPart y + u • S)) t : ℝ) : ℂ) :=
    iteratedDeriv_ofReal_comp ((hg_cd y).of_le (by exact_mod_cast hℓ))
  refine ⟨fun y ↦ (Complex.ofRealCLM.contDiff.of_le le_top).comp (hg_cd y),
    Complex.continuous_ofReal.comp hg_cont, ?_, hiter, ?_, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := hg_bdd
    exact ⟨K, fun y ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hK y⟩
  · intro ℓ hℓ
    rw [show (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ ((g (hermPart y + t • S) : ℝ) : ℂ)) 0) =
        fun y ↦ ((iteratedDeriv ℓ (fun t : ℝ ↦ g (hermPart y + t • S)) 0 : ℝ) : ℂ) from
      funext fun y ↦ hiter y ℓ (Finset.mem_Ico.mp hℓ).2.le 0]
    exact Complex.continuous_ofReal.comp (hderiv_cont ℓ hℓ)
  · intro ℓ hℓ; obtain ⟨K, hK⟩ := hderiv_bdd ℓ hℓ
    exact ⟨K, fun y t ↦ by
      rw [hiter y ℓ (Finset.mem_Ico.mp hℓ).2.le t, Complex.norm_real, Real.norm_eq_abs]
      exact hK y t⟩
  · intro y t ht
    have hcd_s : ContDiff ℝ (L : ℕ∞) (fun s : ℝ ↦ g (hermPart y + (Real.cos θ * s) • S)) :=
      (hg_cd y).comp ((contDiff_const (c := Real.cos θ)).mul contDiff_id)
    rw [iteratedDeriv_ofReal_comp hcd_s, Complex.norm_real, Real.norm_eq_abs]
    exact hMS y t ht

omit [IsProbabilityMeasure P] in
private lemma integral_deriv_entry_mul_ofReal {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ)
    {g : Matrix (Fin N) (Fin N) ℂ → ℝ} (a k : Fin N) :
    ∫ ω, ((-Real.sin θ) • A ω + Real.cos θ • G ω) a k * (g (M ω) : ℂ) ∂P =
      ((∫ ω, (((-Real.sin θ) • A ω + Real.cos θ • G ω) a k).re * g (M ω) ∂P : ℝ) : ℂ) := by
  rw [show (fun ω ↦ ((-Real.sin θ) • A ω + Real.cos θ • G ω) a k * (g (M ω) : ℂ)) =
      fun ω ↦ (((((-Real.sin θ) • A ω + Real.cos θ • G ω) a k).re * g (M ω) : ℝ) : ℂ) from
    funext fun ω ↦ by
      have him := (isRealSymmetricEnsemble_def _).mp
        (hdata.isRealSymmetric_lincomb (-Real.sin θ) (Real.cos θ)) ω a k
      have hre : ((-Real.sin θ) • A ω + Real.cos θ • G ω) a k =
          (((((-Real.sin θ) • A ω + Real.cos θ • G ω) a k).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simpa using him)
      conv_lhs => rw [hre]
      rw [Complex.ofReal_mul]]
  exact integral_ofReal

private lemma abs_sub_le_of_ofReal_eq {x y B : ℝ} {zx zy : ℂ}
    (hx : zx = (x : ℂ)) (hy : zy = (y : ℂ)) (h : ‖zx - zy‖ ≤ B) : |x - y| ≤ B := by
  rwa [hx, hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h

/-- **Real-valued off-diagonal coordinate derivative Stein--Cumulant expansion (`β = 1`)**:
for `a ≠ k`, `2 ≤ L`, and `g : Matrix (Fin N) (Fin N) ℂ → ℝ`, the `ℓ = 1` variance terms cancel
identically and the higher cumulant sum and remainder stay purely real. -/
theorem abs_integral_real_deriv_offDiag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) {a k : Fin N} (hak : a ≠ k)
    {g M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hg_cd : ∀ y, ContDiff ℝ (L : ℕ∞) fun t : ℝ ↦ g (hermPart y + t • Matrix.symmElementary a k))
    (hg_cont : Continuous fun y ↦ g (hermPart y)) (hg_bdd : ∃ K, ∀ y, |g (hermPart y)| ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ g (hermPart y + t • Matrix.symmElementary a k)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      |iteratedDeriv ℓ (fun u : ℝ ↦ g (hermPart y + u • Matrix.symmElementary a k)) t| ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → |iteratedDeriv L (fun s : ℝ ↦
      g (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t| ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let S := Matrix.symmElementary a k
    |∫ ω, (((-Real.sin θ) • A ω + Real.cos θ • G ω) a k).re * g (M ω) ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L, (-Real.sin θ * Real.cos θ ^ ℓ *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ)) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ g (M ω + t • S)) 0 ∂P| ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) := by
  intro M S
  let f : Matrix (Fin N) (Fin N) ℂ → ℂ := fun y ↦ (g y : ℂ)
  obtain ⟨hf_cd, hf_cont, hf_bdd, hiter_eq, hf_dcont, hf_dbdd, hf_MS⟩ :=
    ofReal_comp_hermPart_setup (θ := θ) (R := R) (f := f) rfl hg_cd hg_cont hg_bdd
      hderiv_cont hderiv_bdd hMS
  have hmain := norm_integral_real_deriv_offDiag_sub_expansion_le (f := f) hdata hak hL
    hf_cd hf_cont hf_bdd hf_dcont hf_dbdd hMS_meas hMS_bdd hf_MS
  refine abs_sub_le_of_ofReal_eq (integral_deriv_entry_mul_ofReal (M := M) hdata a k) ?_ hmain
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hd_pt : (fun ω ↦ iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0) =
      fun ω ↦ ((iteratedDeriv ℓ (fun t : ℝ ↦ g (M ω + t • S)) 0 : ℝ) : ℂ) :=
    funext fun ω ↦ by
      have h1 := hiter_eq (M ω) ℓ (Finset.mem_Ico.mp hℓ).2.le 0
      rwa [hermPart_eq_self (hdata.isHermitian_interp ω)] at h1
  rw [hd_pt, show (∫ ω, ((iteratedDeriv ℓ (fun t : ℝ ↦ g (M ω + t • S)) 0 : ℝ) : ℂ) ∂P) =
    ((∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ g (M ω + t • S)) 0 ∂P : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_mul]

/-- **Real-valued `L = 2` diagonal coordinate derivative Stein--Cumulant expansion (`β = 1`)**:
for `a : Fin N` and `g : Matrix (Fin N) (Fin N) ℂ → ℝ`, expands
`E[((-sin θ • A + cos θ • G) a a).re * g(M)]` into the GOE/Wigner variance mismatch term plus the
`L = 2` cumulant remainder. -/
theorem abs_integral_real_deriv_diag_sub_expansion_le
    (hdata : IsInterpolatedRealWigner P A G θ c₂ R μ) (a : Fin N)
    {g M_S : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hg_cd : ∀ y, ContDiff ℝ (2 : ℕ∞) fun t : ℝ ↦ g (hermPart y + t • Matrix.symmElementary a a))
    (hg_cont : Continuous fun y ↦ g (hermPart y)) (hg_bdd : ∃ K, ∀ y, |g (hermPart y)| ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 2, Continuous fun y ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ g (hermPart y + t • Matrix.symmElementary a a)) 0)
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 2, ∃ K, ∀ y (t : ℝ),
      |iteratedDeriv ℓ (fun u : ℝ ↦ g (hermPart y + u • Matrix.symmElementary a a)) t| ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R → |iteratedDeriv 2 (fun s : ℝ ↦
      g (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a a)) t| ≤ M_S y) :
    let M := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let S := Matrix.symmElementary a a
    let c1 : ℝ := -Real.sin θ * Real.cos θ * (∫ ω, ((A ω a a).re) ^ 2 ∂P) +
      Real.cos θ * Real.sin θ * (2 * (N : ℝ)⁻¹)
    |∫ ω, (((-Real.sin θ) • A ω + Real.cos θ • G ω) a a).re * g (M ω) ∂P -
        c1 * ∫ ω, deriv (fun t : ℝ ↦ g (M ω + t • S)) 0 ∂P| ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff 2 (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) := by
  intro M S c1
  let f : Matrix (Fin N) (Fin N) ℂ → ℂ := fun y ↦ (g y : ℂ)
  obtain ⟨hf_cd, hf_cont, hf_bdd, hiter_eq, hf_dcont, hf_dbdd, hf_MS⟩ :=
    ofReal_comp_hermPart_setup (θ := θ) (R := R) (L := 2) (f := f) rfl hg_cd hg_cont hg_bdd
      hderiv_cont hderiv_bdd hMS
  have hmain := norm_integral_real_deriv_diag_sub_expansion_le (f := f) hdata a
    hf_cd hf_cont hf_bdd hf_dcont hf_dbdd hMS_meas hMS_bdd hf_MS
  refine abs_sub_le_of_ofReal_eq (integral_deriv_entry_mul_ofReal (M := M) hdata a a) ?_ hmain
  have hd_pt : (fun ω ↦ deriv (fun t : ℝ ↦ f (M ω + t • S)) 0) =
      fun ω ↦ ((deriv (fun t : ℝ ↦ g (M ω + t • S)) 0 : ℝ) : ℂ) :=
    funext fun ω ↦ by
      have h1 := hiter_eq (M ω) 1 (by omega) 0
      rwa [iteratedDeriv_one, iteratedDeriv_one, hermPart_eq_self (hdata.isHermitian_interp ω)]
        at h1
  rw [hd_pt, show (∫ ω, ((deriv (fun t : ℝ ↦ g (M ω + t • S)) 0 : ℝ) : ℂ) ∂P) =
    ((∫ ω, deriv (fun t : ℝ ↦ g (M ω + t • S)) 0 ∂P : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_mul]

end RealValuedWrappers

end ProbabilityTheory
