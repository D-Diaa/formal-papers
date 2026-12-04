module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Analysis.Spectral.CompactPerturbation
public import PaperLib.Analysis.Spectral.JacobiOperator.NonSelfAdjoint
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv

import PaperLib.Analysis.Fredholm.EssentialSpectrum
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Contour.Argument.Cycle
import TauCeti.Analysis.Contour.Cycle.Circle

/-!
# Perturbation Determinants, Multiplicity Formula, and Killip–Simon Trace-Class Criterion

General perturbation determinants $\det(I + (J - J_0)(J_0 - \lambda I)^{-1})$ for trace-class
perturbations of bounded operators on complex Hilbert spaces and specializations to half-line
complex Jacobi operators $J_{a,b,c}$ on $\ell^2(\mathbb{N}; \mathbb{C})$, including the
Killip–Simon trace-class criterion, Zhukovsky disc parametrization with removable singularity at
$z = 0$, multiplicity identification via Dunford–Riesz contour traces, free-resolvent kernel,
and finite-range recurrence determinant evaluation.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### Section 1: Diagonal Trace-Class Gauge -/

namespace lp

/-- Exact nuclear gauge of a bounded diagonal multiplier on $\ell^2(\iota; \mathbb{C})$:
`‖diag(d)‖₁ = ∑' i, ENNReal.ofReal ‖d i‖`, finite iff `‖d i‖` is summable. -/
theorem nuclearENorm_diagonalCLM {ι : Type*} (d : ℓ^∞(ι, ℂ)) :
    (lp.diagonalCLM (p := 2) d).nuclearENorm = ∑' i : ι, ENNReal.ofReal ‖d i‖ ∧
      ((lp.diagonalCLM (p := 2) d).nuclearENorm < ∞ ↔ Summable fun i : ι ↦ ‖d i‖) := by
  classical
  let b : HilbertBasis ι ℂ (lp (fun _ : ι ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  have hb (i : ι) : b i = lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ) := (b.repr_symm_single i).symm
  have hT_diag (i : ι) : T (b i) = d i • b i := by
    rw [hb]; dsimp only [T]
    rw [lp.diagonalCLM_single, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hinner (i : ι) : ‖⟪b i, T (b i)⟫_ℂ‖ = ‖d i‖ := by
    rw [hT_diag, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hmem_iff : T.nuclearENorm < ∞ ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have h_iff : T.nuclearENorm < ∞ ↔ Summable fun i : ι ↦ ‖d i‖ :=
    ⟨fun hlt ↦ (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
        (hmem_iff.mp hlt) b).congr hinner,
      fun hd ↦ (ContinuousLinearMap.fredholmDet_eq_tprod_of_hilbertBasis_diagonal b hd hT_diag).1⟩
  refine ⟨?_, h_iff⟩; by_cases hd : Summable fun i : ι ↦ ‖d i‖
  · have hT_lt := h_iff.mpr hd
    have hsm : Summable fun i : ι ↦ d i • InnerProductSpace.rankOne ℂ (b i) (b i) :=
      .of_norm_bounded (g := fun i ↦ ‖d i‖) hd fun i ↦ by
        rw [norm_smul]; refine mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_)
        rw [InnerProductSpace.rankOne_apply, norm_smul, one_mul]
        calc ‖⟪b i, x⟫_ℂ‖ * ‖b i‖ ≤ (‖b i‖ * ‖x‖) * ‖b i‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖x‖ := by rw [b.orthonormal.1 i, one_mul, mul_one]
    let S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
      ∑' i, d i • InnerProductSpace.rankOne ℂ (b i) (b i)
    have hhas : HasSum (fun i : ι ↦ d i • InnerProductSpace.rankOne ℂ (b i) (b i)) T := by
      suffices heq : S = T from heq ▸ hsm.hasSum
      refine ContinuousLinearMap.ext fun _ ↦ ?_
      have h_on_b (j : ι) : S (b j) = T (b j) := by
        rw [hT_diag j]
        have happ := (hsm.hasSum.mapL (ContinuousLinearMap.apply ℂ _ (b j))).tsum_eq.symm
        change S (b j) = ∑' i, (d i • InnerProductSpace.rankOne ℂ (b i) (b i)) (b j) at happ
        rw [happ, tsum_eq_single j (fun i hij ↦ by simp [b.orthonormal.2 hij])]
        simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
      let D := S - T
      have hker : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker D.toLinearMap := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; simp [D, LinearMap.mem_ker, h_on_b j]
      exact sub_eq_zero.1 ((b.dense_span.ge.trans
        (closure_minimal hker (isClosed_singleton.preimage D.continuous))) trivial)
    have hupper : T.nuclearENorm ≤ ∑' i : ι, ENNReal.ofReal ‖d i‖ :=
      (ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum hhas).trans_eq <| tsum_congr fun i ↦ by
        rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne,
          ← ofReal_norm, ← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one, mul_one, mul_one]
    have hlower : ∑' i : ι, ENNReal.ofReal ‖d i‖ ≤ T.nuclearENorm := by
      have hle := ContinuousLinearMap.tsum_norm_inner_apply_le_nuclearENorm (hmem_iff.mp hT_lt) b
      simp_rw [hinner] at hle; have hof := ENNReal.ofReal_le_ofReal hle
      rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hd,
        ENNReal.ofReal_toReal hT_lt.ne] at hof
    exact le_antisymm hupper hlower
  · have hrhs_top : (∑' i : ι, ENNReal.ofReal ‖d i‖) = ∞ := by
      by_contra hne
      have heq : (∑' i : ι, ENNReal.ofReal ‖d i‖) = ∑' i : ι, (‖d i‖₊ : ℝ≥0∞) :=
        tsum_congr fun i ↦ by rw [ofReal_norm]; rfl
      exact hd (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (heq ▸ hne)))
    rw [top_unique (not_lt.mp (h_iff.not.mpr hd)), hrhs_top]

end lp

/-! ### Section 2: General Perturbation Determinant on Hilbert Spaces -/

namespace ContinuousLinearMap

section PerturbationDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma resolvent_sub_factor_det (J₀ J : H →L[ℂ] H) {lam : ℂ}
    (hlam : lam ∈ _root_.resolventSet ℂ J₀) :
    algebraMap ℂ (H →L[ℂ] H) lam - J =
      (1 + (-((J - J₀) ∘L _root_.resolvent J₀ lam))) * (algebraMap ℂ (H →L[ℂ] H) lam - J₀) := by
  have hmul : _root_.resolvent J₀ lam * (algebraMap ℂ (H →L[ℂ] H) lam - J₀) = 1 :=
    Ring.inverse_mul_cancel _ hlam
  rw [add_mul, one_mul, neg_mul, show ((J - J₀) ∘L _root_.resolvent J₀ lam) *
      (algebraMap ℂ (H →L[ℂ] H) lam - J₀) =
      (J - J₀) * (_root_.resolvent J₀ lam * (algebraMap ℂ (H →L[ℂ] H) lam - J₀)) from
    mul_assoc _ _ _, hmul, mul_one]; abel

private lemma resolvent_sub_resolvent_eq (J₀ J : H →L[ℂ] H) {lam : ℂ}
    (hlam0 : lam ∈ _root_.resolventSet ℂ J₀) (hlam : lam ∈ _root_.resolventSet ℂ J) :
    _root_.resolvent J lam - _root_.resolvent J₀ lam =
      _root_.resolvent J lam ∘L (J - J₀) ∘L _root_.resolvent J₀ lam := by
  have h1 : _root_.resolvent J lam * (algebraMap ℂ (H →L[ℂ] H) lam - J) = 1 :=
    Ring.inverse_mul_cancel _ hlam
  have h0 : (algebraMap ℂ (H →L[ℂ] H) lam - J₀) * _root_.resolvent J₀ lam = 1 :=
    Ring.mul_inverse_cancel _ hlam0
  calc _root_.resolvent J lam - _root_.resolvent J₀ lam
      = _root_.resolvent J lam * ((algebraMap ℂ (H →L[ℂ] H) lam - J₀) * _root_.resolvent J₀ lam) -
          (_root_.resolvent J lam * (algebraMap ℂ (H →L[ℂ] H) lam - J)) *
            _root_.resolvent J₀ lam := by rw [h0, h1, mul_one, one_mul]
    _ = _root_.resolvent J lam ∘L (J - J₀) ∘L _root_.resolvent J₀ lam := by
        simp only [mul_assoc, ← mul_sub, ← sub_mul]; congr 2; abel_nf

private lemma norm_id_enorm_le_one (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ‖ContinuousLinearMap.id ℂ E‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one

private lemma nuclearENorm_comp_left_le' {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] (B : H₂ →L[ℂ] H₃) (A : H₁ →L[ℂ] H₂) :
    (B ∘L A).nuclearENorm ≤ ‖B‖ₑ * A.nuclearENorm :=
  (nuclearENorm_comp_comp_le B A (.id ℂ H₁)).trans
    (by simpa using mul_le_mul' le_rfl (norm_id_enorm_le_one H₁))

private lemma nuclearENorm_comp_right_le' {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] (A : H₂ →L[ℂ] H₃) (B : H₁ →L[ℂ] H₂) :
    (A ∘L B).nuclearENorm ≤ A.nuclearENorm * ‖B‖ₑ :=
  (nuclearENorm_comp_comp_le (.id ℂ H₃) A B).trans
    (by simpa using mul_le_mul' (mul_le_mul' (norm_id_enorm_le_one H₃) le_rfl) le_rfl)

private lemma nuclearENorm_comp_right_toReal_le {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (B : H →L[ℂ] H) : (A ∘L B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal * ‖B‖ := by
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hA.ne eNorm_ne_top)
    (nuclearENorm_comp_right_le' A B)
  rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle

private lemma nuclearENorm_neg_comp_lt {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (B : H →L[ℂ] H) : (-(A ∘L B)).nuclearENorm < ∞ :=
  (nuclearENorm_neg _).trans_lt ((nuclearENorm_comp_right_le' A B).trans_lt
    (ENNReal.mul_lt_top hA eNorm_lt_top))

variable [CompleteSpace H]

/-- The **perturbation determinant** $\det(I + (J - J_0)(J_0 - \lambda I)^{-1})
= \det(I - (J - J_0) R(\lambda, J_0))$ of `J` relative to `J₀` at `lam`. -/
def perturbationDet (J₀ J : H →L[ℂ] H) (lam : ℂ) : ℂ :=
  (-((J - J₀) ∘L _root_.resolvent J₀ lam)).fredholmDet

/-- Unfolding lemma for `ContinuousLinearMap.perturbationDet`. -/
theorem perturbationDet_def (J₀ J : H →L[ℂ] H) (lam : ℂ) :
    perturbationDet J₀ J lam = (-((J - J₀) ∘L _root_.resolvent J₀ lam)).fredholmDet := rfl

/-- The perturbation determinant of an operator relative to itself is identically `1`. -/
@[simp] theorem perturbationDet_self (J₀ : H →L[ℂ] H) (lam : ℂ) :
    perturbationDet J₀ J₀ lam = 1 := by simp [perturbationDet]

/-- **Fredholm-determinant characterization of the resolvent set.** For a trace-class
perturbation `J - J₀` and `lam ∈ resolventSet ℂ J₀`, `perturbationDet J₀ J lam ≠ 0` if and only
if `lam ∈ resolventSet ℂ J`. -/
theorem perturbationDet_ne_zero_iff {J₀ J : H →L[ℂ] H}
    (hT : (J - J₀).nuclearENorm < ∞) {lam : ℂ} (hlam : lam ∈ _root_.resolventSet ℂ J₀) :
    perturbationDet J₀ J lam ≠ 0 ↔ lam ∈ _root_.resolventSet ℂ J := by
  rw [perturbationDet_def, ← isUnit_one_add_iff_fredholmDet_ne_zero
      (nuclearENorm_neg_comp_lt hT (_root_.resolvent J₀ lam)),
    _root_.spectrum.mem_resolventSet_iff, resolvent_sub_factor_det J₀ J hlam]
  obtain ⟨u, hu⟩ := hlam; refine ⟨fun h ↦ h.mul (hu ▸ u.isUnit), fun h ↦ ?_⟩
  rw [← hu] at h; have h' := h.mul u⁻¹.isUnit; rwa [mul_assoc, Units.mul_inv, mul_one] at h'

/-- **Holomorphy of the perturbation determinant.** For any trace-class perturbation `J - J₀`,
`perturbationDet J₀ J` is complex-analytic on `_root_.resolventSet ℂ J₀`. -/
theorem analyticOnNhd_perturbationDet {J₀ J : H →L[ℂ] H}
    (hT : (J - J₀).nuclearENorm < ∞) :
    AnalyticOnNhd ℂ (perturbationDet J₀ J) (_root_.resolventSet ℂ J₀) := by
  classical
  have hU_open : IsOpen (_root_.resolventSet ℂ J₀) := _root_.spectrum.isOpen_resolventSet J₀
  refine DifferentiableOn.analyticOnNhd ?_ hU_open
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hT
  let g : ℕ → ℂ → ℂ := fun n z ↦ (-(F n ∘L _root_.resolvent J₀ z)).fredholmDet
  have hF_fin (n : ℕ) : (F n).nuclearENorm < ∞ := lt_top_iff_ne_top.mpr
    ((F n).nuclearENorm_ne_top_of_rank_le
      (k := Module.finrank ℂ (LinearMap.range (F n).toLinearMap))
      (by change Module.rank ℂ _ ≤ _; rw [Module.finrank_eq_rank]))
  have hR₀_diff : DifferentiableOn ℂ (_root_.resolvent J₀) (_root_.resolventSet ℂ J₀) :=
    fun z hz ↦ (_root_.spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt
      |>.differentiableWithinAt
  have hg_diff (n : ℕ) : DifferentiableOn ℂ (g n) (_root_.resolventSet ℂ J₀) := by
    let W := LinearMap.range (F n).toLinearMap; have : FiniteDimensional ℂ W := hF_fd n
    have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    let b := stdOrthonormalBasis ℂ W; let m := Module.finrank ℂ W
    have heq (z : ℂ) : g n z = ((1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.of fun i j : Fin m ↦
        ⟪(b i : H), F n (_root_.resolvent J₀ z (b j : H))⟫_ℂ).det := by
      have hrange : LinearMap.range (-(F n ∘L _root_.resolvent J₀ z)).toLinearMap ≤ W := by
        rintro _ ⟨x, rfl⟩; exact ⟨-(_root_.resolvent J₀ z x), by simp [coe_coe]⟩
      change (-(F n ∘L _root_.resolvent J₀ z)).fredholmDet = _
      rw [fredholmDet_eq_det_restrict hrange, ← LinearMap.det_toMatrix b.toBasis]; congr 1; ext i j
      rw [LinearMap.toMatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      let wij : W := ⟨F n (_root_.resolvent J₀ z (b j : H)), ⟨_, rfl⟩⟩
      have hval : (1 + (-(F n ∘L _root_.resolvent J₀ z))).toLinearMap.restrict (p := W)
          (fun x hx ↦ by simpa using W.add_mem hx (hrange ⟨x, rfl⟩)) (b j) = b j - wij := by
        ext1; simp [wij, sub_eq_add_neg]
      rw [hval, inner_sub_right]; by_cases hij : i = j
      · subst hij; rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, Submodule.coe_inner]
        simp [wij]
      · rw [b.orthonormal.2 hij, Submodule.coe_inner]; simp [hij, wij]
    rw [show g n = fun z ↦ ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m,
        ((if σ i = i then (1 : ℂ) else 0) -
          ⟪(b (σ i) : H), F n (_root_.resolvent J₀ z (b i : H))⟫_ℂ) by
      ext z; rw [heq z, Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; rfl]
    refine DifferentiableOn.fun_sum fun σ _ ↦ DifferentiableOn.const_mul
      (DifferentiableOn.fun_finsetProd fun i _ ↦ (differentiableOn_const _).sub ?_) _
    exact ((innerSL ℂ (b (σ i) : H)).comp ((F n).comp
      (ContinuousLinearMap.apply ℂ H (b i : H)))).differentiable.comp_differentiableOn hR₀_diff
  have hlu : TendstoLocallyUniformlyOn g (perturbationDet J₀ J) atTop
      (_root_.resolventSet ℂ J₀) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]; intro K hKU hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hR₀_diff.continuousOn.mono hKU)
    set M := max C 0
    have hsub_lt (n : ℕ) : (F n - (J - J₀)).nuclearENorm < ∞ := by
      rw [sub_eq_add_neg]; exact (nuclearENorm_add_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨hF_fin n, by rwa [nuclearENorm_neg]⟩)
    have hbdd : ∀ᶠ n in atTop, (F n).nuclearENorm.toReal ≤ (J - J₀).nuclearENorm.toReal + 1 := by
      filter_upwards [hF_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hsub_lt n).ne, hT.ne⟩)
        (nuclearENorm_add_le (F n - (J - J₀)) (J - J₀))
      rw [sub_add_cancel, ENNReal.toReal_add (hsub_lt n).ne hT.ne] at hto; linarith
    set B := ((J - J₀).nuclearENorm.toReal + 1) * M
    have hlim_unif : Tendsto (fun n ↦
        ((F n - (J - J₀)).nuclearENorm.toReal * M) * Real.exp (B + 1)) atTop (𝓝 0) := by
      simpa using (hF_lim.mul_const M).mul_const (Real.exp (B + 1))
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hbdd, hlim_unif.eventually (gt_mem_nhds hε)] with n hn_bd hn_eps z hzK
    rw [dist_eq_norm, norm_sub_rev]
    have hRz : ‖_root_.resolvent J₀ z‖ ≤ M := (hC z hzK).trans (le_max_left _ _)
    have hdiff_le : ((-(F n ∘L _root_.resolvent J₀ z)) -
        (-((J - J₀) ∘L _root_.resolvent J₀ z))).nuclearENorm.toReal ≤
        (F n - (J - J₀)).nuclearENorm.toReal * M := by
      rw [show -(F n ∘L _root_.resolvent J₀ z) - -((J - J₀) ∘L _root_.resolvent J₀ z) =
          -((F n - (J - J₀)) ∘L _root_.resolvent J₀ z) by ext x; simp; abel, nuclearENorm_neg]
      exact (nuclearENorm_comp_right_toReal_le (hsub_lt n) _).trans
        (mul_le_mul_of_nonneg_left hRz ENNReal.toReal_nonneg)
    have hAn_le : (-(F n ∘L _root_.resolvent J₀ z)).nuclearENorm.toReal ≤ B := by
      rw [nuclearENorm_neg]; exact (nuclearENorm_comp_right_toReal_le (hF_fin n) _).trans
        (mul_le_mul hn_bd hRz (norm_nonneg _) (by positivity))
    have hA_le : (-((J - J₀) ∘L _root_.resolvent J₀ z)).nuclearENorm.toReal ≤ B := by
      rw [nuclearENorm_neg]; exact (nuclearENorm_comp_right_toReal_le hT _).trans
        (mul_le_mul (by linarith) hRz (norm_nonneg _) (by positivity))
    refine (norm_fredholmDet_sub_le (nuclearENorm_neg_comp_lt (hF_fin n) (_root_.resolvent J₀ z))
      (nuclearENorm_neg_comp_lt hT (_root_.resolvent J₀ z))).trans_lt ?_
    exact (mul_le_mul hdiff_le (Real.exp_le_exp.2 (by linarith [max_le hAn_le hA_le]))
      (Real.exp_nonneg _) (by positivity)).trans_lt hn_eps
  exact hlu.differentiableOn (Eventually.of_forall hg_diff) hU_open

/-- **Jacobi derivative formula for the perturbation determinant.** For trace-class `J - J₀`
and `lam ∈ resolventSet ℂ J₀ ∩ resolventSet ℂ J`, the derivative of `perturbationDet J₀ J` at
`lam` is `perturbationDet J₀ J lam * (resolvent J lam - resolvent J₀ lam).operatorTrace`. -/
theorem hasDerivAt_perturbationDet {J₀ J : H →L[ℂ] H}
    (hT : (J - J₀).nuclearENorm < ∞) {lam : ℂ}
    (hlam0 : lam ∈ _root_.resolventSet ℂ J₀) (hlam : lam ∈ _root_.resolventSet ℂ J) :
    HasDerivAt (perturbationDet J₀ J)
      (perturbationDet J₀ J lam *
        (_root_.resolvent J lam - _root_.resolvent J₀ lam).operatorTrace) lam := by
  let A : ℂ → H →L[ℂ] H := fun z ↦ -((J - J₀) ∘L _root_.resolvent J₀ z)
  let A' : H →L[ℂ] H := (J - J₀) ∘L _root_.resolvent J₀ lam ∘L _root_.resolvent J₀ lam
  have hAz := nuclearENorm_neg_comp_lt hT (_root_.resolvent J₀ lam)
  have hA' : A'.nuclearENorm < ∞ :=
    (nuclearENorm_comp_right_le' _ _).trans_lt (ENNReal.mul_lt_top hT eNorm_lt_top)
  have hA_near : ∀ᶠ w in 𝓝 (0 : ℂ), (A (lam + w)).nuclearENorm < ∞ :=
    Eventually.of_forall fun _ ↦ nuclearENorm_neg_comp_lt hT _
  have hR₀_slope :
      Tendsto (fun w : ℂ ↦ ‖w⁻¹ • (_root_.resolvent J₀ (lam + w) - _root_.resolvent J₀ lam) +
        _root_.resolvent J₀ lam ^ 2‖) (𝓝[≠] 0) (𝓝 0) := by
    have h0 := ((hasDerivAt_iff_tendsto_slope.1
      (_root_.spectrum.hasDerivAt_resolvent_const_left hlam0)).sub
      (tendsto_const_nhds (x := -_root_.resolvent J₀ lam ^ 2))).norm
    rw [sub_self, norm_zero] at h0
    have hmap1 : Tendsto (fun w : ℂ ↦ lam + w) (𝓝[≠] 0) (𝓝 lam) := by
      simpa using ((continuous_const_add lam).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hmap : Tendsto (fun w : ℂ ↦ lam + w) (𝓝[≠] 0) (𝓝[≠] lam) :=
      tendsto_nhdsWithin_iff.2
        ⟨hmap1, eventually_nhdsWithin_of_forall fun _ hw ↦ add_ne_left.mpr hw⟩
    exact (h0.comp hmap).congr fun w ↦ by simp [slope, vsub_eq_sub, sub_neg_eq_add]
  have hdiff : Tendsto (fun w : ℂ ↦ (w⁻¹ • (A (lam + w) - A lam) - A').nuclearENorm.toReal)
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun w ↦ ?_)
      (by simpa using hR₀_slope.const_mul (J - J₀).nuclearENorm.toReal)
    rw [show w⁻¹ • (A (lam + w) - A lam) - A' =
        -((J - J₀) ∘L (w⁻¹ • (_root_.resolvent J₀ (lam + w) - _root_.resolvent J₀ lam) +
          _root_.resolvent J₀ lam ^ 2)) by
      ext x; simp [A, A', sq, mul_apply_eq_comp, smul_sub]; abel, nuclearENorm_neg]
    exact nuclearENorm_comp_right_toReal_le hT _
  have ⟨u₀, hu₀⟩ := hlam0; have ⟨u₁, hu₁⟩ := hlam; let u : (H →L[ℂ] H)ˣ := u₁ * u₀⁻¹
  have hu : (u : H →L[ℂ] H) = 1 + A lam := by
    have hfac := resolvent_sub_factor_det J₀ J hlam0; rw [← hu₁, ← hu₀] at hfac
    calc (u : H →L[ℂ] H) = (u₁ : H →L[ℂ] H) * (u₀⁻¹ : (H →L[ℂ] H)ˣ) := rfl
      _ = (1 + A lam) * ((u₀ : H →L[ℂ] H) * (u₀⁻¹ : (H →L[ℂ] H)ˣ)) := by
          dsimp only [A]; rw [hfac, mul_assoc]
      _ = 1 + A lam := by rw [Units.mul_inv, mul_one]
  have htr : (u.inv ∘L A').operatorTrace =
      (_root_.resolvent J lam - _root_.resolvent J₀ lam).operatorTrace := by
    have hu_inv : u.inv = (u₀ : H →L[ℂ] H) ∘L _root_.resolvent J lam := by
      change ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = _
      rw [show (u⁻¹ : (H →L[ℂ] H)ˣ) = u₀ * u₁⁻¹ from by simp [u, mul_inv_rev],
        Units.val_mul, _root_.resolvent, ← hu₁, Ring.inverse_unit]; rfl
    have hres_diff := resolvent_sub_resolvent_eq J₀ J hlam0 hlam
    have hdiff_tc : (_root_.resolvent J lam - _root_.resolvent J₀ lam).nuclearENorm < ∞ := by
      rw [hres_diff]; exact (nuclearENorm_comp_comp_le _ _ _).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
    have hprod_tc : ((_root_.resolvent J lam - _root_.resolvent J₀ lam) ∘L
        _root_.resolvent J₀ lam).nuclearENorm < ∞ :=
      (nuclearENorm_comp_right_le' _ _).trans_lt (ENNReal.mul_lt_top hdiff_tc eNorm_lt_top)
    have hid_mul : _root_.resolvent J₀ lam ∘L (u₀ : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := by
      change _root_.resolvent J₀ lam * (u₀ : H →L[ℂ] H) = 1
      rw [hu₀]; exact Ring.inverse_mul_cancel _ hlam0
    rw [hu_inv, show ((u₀ : H →L[ℂ] H) ∘L _root_.resolvent J lam) ∘L A' =
        (u₀ : H →L[ℂ] H) ∘L ((_root_.resolvent J lam - _root_.resolvent J₀ lam) ∘L
          _root_.resolvent J₀ lam) by rw [hres_diff]; rfl,
      operatorTrace_comp_comm hprod_tc (u₀ : H →L[ℂ] H), comp_assoc, hid_mul, comp_id]
  rw [show perturbationDet J₀ J = fun z ↦ (A z).fredholmDet from rfl, ← htr]
  exact hasDerivAt_fredholmDet_of_tendsto_nuclearENorm hAz hA' hA_near hdiff hu

/-- **Logarithmic derivative of the perturbation determinant.** For trace-class `J - J₀` and
`lam ∈ resolventSet ℂ J₀ ∩ resolventSet ℂ J`,
`logDeriv (perturbationDet J₀ J) lam = (resolvent J lam - resolvent J₀ lam).operatorTrace`. -/
theorem logDeriv_perturbationDet {J₀ J : H →L[ℂ] H}
    (hT : (J - J₀).nuclearENorm < ∞) {lam : ℂ}
    (hlam0 : lam ∈ _root_.resolventSet ℂ J₀) (hlam : lam ∈ _root_.resolventSet ℂ J) :
    logDeriv (perturbationDet J₀ J) lam =
      (_root_.resolvent J lam - _root_.resolvent J₀ lam).operatorTrace := by
  have hd := hasDerivAt_perturbationDet hT hlam0 hlam
  have hne : perturbationDet J₀ J lam ≠ 0 := (perturbationDet_ne_zero_iff hT hlam0).mpr hlam
  rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hne]

private def compTraceClassBil (T : H →L[ℂ] H) (hT : T.nuclearENorm < ∞) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) →L[ℂ]
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
  LinearMap.mkContinuous₂
    { toFun A :=
        { toFun B := ⟨A ∘L T ∘L B, by
            rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
              TauCeti.OperatorIdealFamily.operatorGauge_apply,
              TauCeti.OperatorIdealFamily.gauge_traceClass]
            exact (nuclearENorm_comp_comp_le A T B).trans_lt
              (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)⟩
          map_add' _ _ := by ext1; simp [ContinuousLinearMap.comp_add]
          map_smul' _ _ := by ext1; simp }
      map_add' _ _ := by ext1 _; ext1; simp [ContinuousLinearMap.add_comp]
      map_smul' _ _ := by ext1 _; ext1; simp [ContinuousLinearMap.smul_comp] }
    T.nuclearENorm.toReal fun A B ↦ by
      rw [TauCeti.OperatorGauge.Carrier.norm_def]
      change ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H (A ∘L T ∘L B)).toReal ≤
        T.nuclearENorm.toReal * ‖A‖ * ‖B‖
      rw [TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      have hle := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT.ne) eNorm_ne_top)
        (nuclearENorm_comp_comp_le A T B)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ofReal_norm, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _)] at hle
      exact hle.trans_eq (by ring)

/-- **Multiplicity theorem for the perturbation determinant.** If `J - J₀` is trace-class,
`μ ∈ resolventSet ℂ J₀`, and `μ` is isolated from `spectrum ℂ J \ {μ}`, then `J` has finite
Riesz ascent `α` at `μ` and `analyticOrderNatAt (perturbationDet J₀ J) μ` equals
`algebraicMultiplicity J μ α`. -/
theorem analyticOrderNatAt_perturbationDet_eq_algebraicMultiplicity
    {J₀ J : H →L[ℂ] H} (hT : (J - J₀).nuclearENorm < ∞)
    {μ : ℂ} (hμ0 : μ ∈ _root_.resolventSet ℂ J₀)
    (hiso : ∃ r > 0, Metric.ball μ r ∩ spectrum ℂ J ⊆ {μ}) :
    ∃ α : ℕ, HasAscent J μ α ∧
      (∀ k, α ≤ k → iteratedKernel J μ k = iteratedKernel J μ α) ∧
      analyticOrderNatAt (perturbationDet J₀ J) μ = algebraicMultiplicity J μ α := by
  by_cases hμ_spec : μ ∈ spectrum ℂ J
  · obtain ⟨r, hr, hiso_sub⟩ := hiso
    obtain ⟨r₀, hr₀, hball_r₀⟩ :=
      Metric.isOpen_iff.mp (_root_.spectrum.isOpen_resolventSet J₀) μ hμ0
    set R := min r r₀; have hR : 0 < R := lt_min hr hr₀
    set ρ := R / 2; have hρ0 : 0 < ρ := half_pos hR; have hρR : ρ < R := half_lt_self hR
    let U := Metric.ball μ R
    have hU_res0 : U ⊆ _root_.resolventSet ℂ J₀ :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball_r₀
    have hU_spec : U ∩ spectrum ℂ J = {μ} := Subset.antisymm
      ((inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))).trans hiso_sub)
      fun z hz ↦ by rw [mem_singleton_iff.mp hz]; exact ⟨Metric.mem_ball_self hR, hμ_spec⟩
    have hcl_U : Metric.closedBall μ ρ ⊆ U := Metric.closedBall_subset_ball hρR
    have hsph_resJ : Metric.sphere μ ρ ⊆ _root_.resolventSet ℂ J := fun z hz ↦ by
      rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff]; intro hmem
      have hdist : dist z μ = ρ := Metric.mem_sphere.mp hz
      have hzμ : z = μ := by simpa [hU_spec] using show z ∈ U ∩ spectrum ℂ J from
        ⟨hcl_U (Metric.sphere_subset_closedBall hz), hmem⟩
      rw [hzμ, dist_self] at hdist; linarith
    have hsph_res0 : Metric.sphere μ ρ ⊆ _root_.resolventSet ℂ J₀ := fun z hz ↦
      hU_res0 (hcl_U (Metric.sphere_subset_closedBall hz))
    have harg := TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd
      (f := perturbationDet J₀ J) (S := {μ}) (U := U) Metric.isOpen_ball
      ((analyticOnNhd_perturbationDet hT).mono hU_res0) (fun z hzU hz0 ↦ by
        rw [Finset.mem_singleton, ← mem_singleton_iff, ← hU_spec]
        exact ⟨hzU, not_not.mp fun hns ↦ (perturbationDet_ne_zero_iff hT (hU_res0 hzU)).mpr
          (_root_.spectrum.notMem_iff.mp hns) hz0⟩)
      (γ := circleMap μ ρ) (a := 0) (b := 2 * Real.pi)
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap μ ρ).contDiffOn)
      (fun t _ ↦ hcl_U (Metric.sphere_subset_closedBall (circleMap_mem_sphere μ hρ0.le t)))
      (by simpa using (periodic_circleMap μ ρ 0).symm)
      (fun t _ ↦ (perturbationDet_ne_zero_iff hT
          (hsph_res0 (circleMap_mem_sphere μ hρ0.le t))).mpr
        (hsph_resJ (circleMap_mem_sphere μ hρ0.le t)))
      (TauCeti.Contour.isNullHomologous_iff.mpr fun w hwU ↦
        TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hρ0.le
          (hρR.trans_le (not_lt.mp (by simpa [U, Metric.mem_ball] using hwU))))
    rw [Finset.sum_singleton, TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt
      (by simpa using hρ0), one_mul] at harg
    change ∮ z in C(μ, ρ), logDeriv (perturbationDet J₀ J) z = _ at harg
    have hord_cint : (analyticOrderNatAt (perturbationDet J₀ J) μ : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C(μ, ρ), (_root_.resolvent J z - _root_.resolvent J₀ z).operatorTrace := by
      rw [← circleIntegral.integral_congr hρ0.le (fun z hz ↦
          logDeriv_perturbationDet hT (hsph_res0 hz) (hsph_resJ hz)),
        harg, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
    let G := (TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H
    let C := TauCeti.Contour.circleCycle μ ρ; let A := J.toLinearMap.toPMap ⊤
    have hC_spec : A.IsSpectralCycle {μ} C := LinearPMap.isSpectralCycle_circleCycle
      (by rwa [ContinuousLinearMap.spectrum_toPMap_top]) hρ0 hρR
    let P : H →L[ℂ] H := A.rieszProjection C
    let τ : ℂ → G.Carrier := fun z ↦
      compTraceClassBil (J - J₀) hT (_root_.resolvent J z) (_root_.resolvent J₀ z)
    have hτ_sph {z : ℂ} (hz : z ∈ Metric.sphere μ ρ) :
        (τ z).toContinuousLinearMap = _root_.resolvent J z - _root_.resolvent J₀ z :=
      (resolvent_sub_resolvent_eq J₀ J (hsph_res0 hz) (hsph_resJ hz)).symm
    have hres_cont {K : H →L[ℂ] H} (hK : Metric.sphere μ ρ ⊆ _root_.resolventSet ℂ K) :
        ContinuousOn (_root_.resolvent K) (Metric.sphere μ ρ) := fun z hz ↦
      (_root_.spectrum.hasDerivAt_resolvent_const_left (hK hz)).continuousAt.continuousWithinAt
    have hτ_cont : ContinuousOn τ (TauCeti.Contour.Cycle.trace C) := by
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hρ0]
      exact (compTraceClassBil (J - J₀) hT).continuous₂.comp_continuousOn
        ((hres_cont hsph_resJ).prodMk (hres_cont hsph_res0))
    have hint_τ (γ : TauCeti.Contour.PiecewiseC1ClosedCurve)
        (hγ : γ ∈ FreeAbelianGroup.support C) :=
      TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hτ_cont hγ
    let P_tc : G.Carrier := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • TauCeti.Contour.Cycle.integral τ C
    have hP_tc_tr : TauCeti.traceClassTraceCLM ℂ H P_tc =
        (analyticOrderNatAt (perturbationDet J₀ J) μ : ℂ) := by
      rw [map_smul, smul_eq_mul, ← TauCeti.Contour.Cycle.integral_comp_comm hint_τ
        (TauCeti.traceClassTraceCLM ℂ H), TauCeti.Contour.Cycle.integral_circleCycle, hord_cint]
      congr 1; exact circleIntegral.integral_congr hρ0.le fun z hz ↦ by
        rw [TauCeti.traceClassTraceCLM_apply, hτ_sph hz]
    have hP_tc_op : P_tc.toContinuousLinearMap = P := by
      rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply P_tc, map_smul,
        ← TauCeti.Contour.Cycle.integral_comp_comm hint_τ
          (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL G),
        TauCeti.Contour.Cycle.integral_circleCycle]
      have hsub_cint :
          ∮ z in C(μ, ρ), (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL G) (τ z) =
            (∮ z in C(μ, ρ), _root_.resolvent J z) - ∮ z in C(μ, ρ), _root_.resolvent J₀ z := by
        rw [← circleIntegral.integral_sub ((hres_cont hsph_resJ).circleIntegrable hρ0.le)
          ((hres_cont hsph_res0).circleIntegrable hρ0.le)]
        exact circleIntegral.integral_congr hρ0.le fun z hz ↦ by
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, hτ_sph hz]
      have hR0_diff : DifferentiableOn ℂ (_root_.resolvent J₀) (Metric.ball μ R) := fun z hz ↦
        (_root_.spectrum.hasDerivAt_resolvent_const_left
          (hU_res0 hz)).differentiableAt.differentiableWithinAt
      rw [hsub_cint, (DifferentiableOn.diffContOnCl_ball hR0_diff hcl_U).circleIntegral_eq_zero
        hρ0.le, sub_zero]; dsimp only [P]
      rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def,
        TauCeti.Contour.Cycle.integral_circleCycle]
      congr 1; exact circleIntegral.integral_congr hρ0.le fun z hz ↦ by
        simpa only [one_smul] using (ContinuousLinearMap.resolvent_toPMap_top J (hsph_resJ hz)).symm
    have hP_tc : P.nuclearENorm < ∞ := by
      have hg := P_tc.gauge_lt_top
      rwa [hP_tc_op, TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass] at hg
    have hP_tr : P.operatorTrace = (analyticOrderNatAt (perturbationDet J₀ J) μ : ℂ) := by
      rw [← hP_tc_tr, TauCeti.traceClassTraceCLM_apply, hP_tc_op]
    let M : Submodule ℂ H := LinearMap.range P.toLinearMap
    have : CompleteSpace M := (LinearPMap.isClosed_range_rieszProjection hC_spec).completeSpace_coe
    let q : H →L[ℂ] M := P.codRestrict M fun x ↦ ⟨x, rfl⟩; let i : M →L[ℂ] H := M.subtypeL
    have hiq : i ∘L q = P := by ext x; rfl
    have hqi : q ∘L i = ContinuousLinearMap.id ℂ M := ContinuousLinearMap.ext fun x ↦
      Subtype.ext <| by
        obtain ⟨y, hy⟩ := x.2; change P x.1 = x.1
        exact hy ▸ LinearPMap.rieszProjection_apply_idem hC_spec y
    have hq_tc : q.nuclearENorm < ∞ := by
      rw [show q = q ∘L P from ContinuousLinearMap.ext fun x ↦
        Subtype.ext (LinearPMap.rieszProjection_apply_idem hC_spec x).symm]
      exact (nuclearENorm_comp_left_le' q P).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hP_tc)
    have hid_tc : (ContinuousLinearMap.id ℂ M).nuclearENorm < ∞ := by
      rw [← hqi]
      exact (nuclearENorm_comp_right_le' q i).trans_lt (ENNReal.mul_lt_top hq_tc eNorm_lt_top)
    have hM_fd : FiniteDimensional ℂ M :=
      by_contra fun hnf ↦ hid_tc.ne (nuclearENorm_id_eq_top hnf)
    let bM := (stdOrthonormalBasis ℂ M).toHilbertBasis
    have hid_tr : (ContinuousLinearMap.id ℂ M).operatorTrace = (Module.finrank ℂ M : ℂ) := by
      have hid_mem : (ContinuousLinearMap.id ℂ M) ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge M M).finiteSubmodule := by
        rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
          TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.gauge_traceClass]
      rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hid_mem bM, tsum_fintype]
      simp [inner_self_eq_norm_sq_to_K, bM.orthonormal.1]
    have hfinrank_eq : analyticOrderNatAt (perturbationDet J₀ J) μ = Module.finrank ℂ M :=
      Nat.cast_injective (R := ℂ)
        (by rw [← hP_tr, ← hiq, operatorTrace_comp_comm hq_tc i, hqi, hid_tr])
    set d := Module.finrank ℂ M; let A_M := LinearPMap.spectralPartOnRange hC_spec
    have hAM_pow : (μ • (1 : M →L[ℂ] M) - A_M) ^ d = 0 := by
      let T : Module.End ℂ M := A_M.toLinearMap
      have hroots : ∀ ν ∈ T.charpoly.roots, ν = μ := fun ν hν ↦ by
        obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly T ν).mpr
          (Polynomial.mem_roots'.mp hν).2 |>.exists_hasEigenvector
        have hv0 : (algebraMap ℂ (M →L[ℂ] M) ν - A_M) v = 0 := by
          change ν • v - A_M v = 0; rw [show A_M v = T v from rfl, hv.apply_eq_smul, sub_self]
        have hspec : ν ∈ _root_.spectrum ℂ A_M := by
          rw [_root_.spectrum.mem_iff]; intro hu
          exact hv.2 ((isUnit_iff_bijective.mp hu).injective (hv0.trans (map_zero _).symm))
        rwa [LinearPMap.spectrum_spectralPartOnRange hC_spec, mem_singleton_iff] at hspec
      have hsplits : T.charpoly.Splits := IsAlgClosed.splits T.charpoly
      have hcp : T.charpoly = (Polynomial.X - Polynomial.C μ) ^ d := by
        rw [hsplits.eq_prod_roots_of_monic (LinearMap.charpoly_monic T),
          Multiset.eq_replicate.2 ⟨by rw [← hsplits.natDegree_eq_card_roots,
            LinearMap.charpoly_natDegree], hroots⟩, Multiset.map_replicate, Multiset.prod_replicate]
      have hCH := LinearMap.aeval_self_charpoly T
      rw [hcp, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hCH
      let toEnd : (M →L[ℂ] M) →+* Module.End ℂ M :=
        { toFun := ContinuousLinearMap.toLinearMap, map_one' := rfl,
          map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hL : toEnd (μ • (1 : M →L[ℂ] M) - A_M) = -(T - algebraMap ℂ (Module.End ℂ M) μ) :=
        LinearMap.ext fun w ↦ by
          have heq1 : (toEnd (μ • (1 : M →L[ℂ] M) - A_M)) w = μ • w - A_M w := rfl
          have heq2 : (-(T - algebraMap ℂ (Module.End ℂ M) μ)) w = -(T w - μ • w) := by
            simp only [LinearMap.neg_apply, LinearMap.sub_apply, Module.algebraMap_end_apply]
          rw [heq1, heq2, show T w = A_M w from rfl, neg_sub]
      refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
      change (toEnd ((μ • (1 : M →L[ℂ] M) - A_M) ^ d) y : H) = 0
      rw [map_pow, hL, ← neg_one_smul ℂ (T - algebraMap ℂ (Module.End ℂ M) μ), smul_pow, hCH,
        smul_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    have hM_le_d : M ≤ iteratedKernel J μ d := fun y hy ↦ by
      rw [mem_iteratedKernel_iff]
      have hind (k : ℕ) (w : M) : (((μ • (1 : M →L[ℂ] M) - A_M) ^ k) w : H) =
          (shiftedCLM J μ ^ k) (w : H) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
          change μ • (((μ • (1 : M →L[ℂ] M) - A_M) ^ k) w : H) -
              (A_M (((μ • (1 : M →L[ℂ] M) - A_M) ^ k) w) : H) =
            μ • (((μ • (1 : M →L[ℂ] M) - A_M) ^ k) w : H) -
              J (((μ • (1 : M →L[ℂ] M) - A_M) ^ k) w : H)
          rw [LinearPMap.coe_spectralPartOnRange_apply]; rfl
      have h0 := congrArg (fun w : M ↦ (w : H))
        (congrArg (fun f : M →L[ℂ] M ↦ f ⟨y, hy⟩) hAM_pow)
      rw [zero_apply, ZeroMemClass.coe_zero] at h0; exact (hind d ⟨y, hy⟩).symm.trans h0
    let A_N := LinearPMap.spectralPartOnKer hC_spec.isIn_resolventSet
    have hμ_resN : μ ∈ A_N.resolventSet := by
      by_contra hnot
      have hspec := (LinearPMap.mem_spectrum_iff A_N μ).mpr hnot
      rw [LinearPMap.spectrum_spectralPartOnKer hC_spec,
        ContinuousLinearMap.spectrum_toPMap_top] at hspec; exact hspec.2 rfl
    have hN_inj : ∀ w ∈ LinearMap.ker P.toLinearMap, shiftedCLM J μ w = 0 → w = 0 :=
      fun w hw hsw ↦ by
        have hwdom : (⟨w, hw⟩ : LinearMap.ker P.toLinearMap) ∈ A_N.domain :=
          (LinearPMap.mem_spectralPartOnKer_domain hC_spec.isIn_resolventSet).mpr trivial
        have hres := LinearPMap.resolvent_smul_sub_apply hμ_resN ⟨⟨w, hw⟩, hwdom⟩
        have heq : μ • (⟨w, hw⟩ : LinearMap.ker P.toLinearMap) - A_N ⟨⟨w, hw⟩, hwdom⟩ = 0 :=
          Subtype.ext <| by
            change μ • w - ((A_N ⟨⟨w, hw⟩, hwdom⟩ : LinearMap.ker P.toLinearMap) : H) = 0
            rw [LinearPMap.coe_spectralPartOnKer_apply]; exact hsw
        rw [heq, map_zero] at hres; exact congrArg Subtype.val hres.symm
    have hP_comm_shift : Commute P (shiftedCLM J μ) := by
      ext x; simp only [mul_apply_eq_comp, shiftedCLM_apply, P.map_sub, P.map_smul]
      change μ • P x - P (A ⟨x, trivial⟩) = μ • P x - J (P x)
      rw [LinearPMap.rieszProjection_apply_comm hC_spec.isIn_resolventSet ⟨x, trivial⟩]; rfl
    have hN_pow_inj (k : ℕ) : ∀ w ∈ LinearMap.ker P.toLinearMap,
        (shiftedCLM J μ ^ k) w = 0 → w = 0 := fun w hw ↦ by
      induction k generalizing w with
      | zero => simp
      | succ k ih =>
        intro hk; rw [pow_succ, mul_apply_eq_comp] at hk
        have hsw_ker : shiftedCLM J μ w ∈ LinearMap.ker P.toLinearMap := by
          change (P * shiftedCLM J μ) w = 0; rw [hP_comm_shift.eq]
          change shiftedCLM J μ (P w) = 0; rw [show P w = 0 from hw, map_zero]
        exact hN_inj w hw (ih (shiftedCLM J μ w) hsw_ker hk)
    have hle_M (k : ℕ) : iteratedKernel J μ k ≤ M := fun x hx ↦ by
      rw [mem_iteratedKernel_iff] at hx
      have hxN : x - P x ∈ LinearMap.ker P.toLinearMap := by
        change P (x - P x) = 0
        rw [P.map_sub, LinearPMap.rieszProjection_apply_idem hC_spec, sub_self]
      have hpow_sub : (shiftedCLM J μ ^ k) (x - P x) = 0 := by
        rw [map_sub, hx, zero_sub, neg_eq_zero]
        change (shiftedCLM J μ ^ k * P) x = 0; rw [← (hP_comm_shift.pow_right k).eq]
        change P ((shiftedCLM J μ ^ k) x) = 0; rw [hx, map_zero]
      rw [sub_eq_zero.mp (hN_pow_inj k (x - P x) hxN hpow_sub)]; exact ⟨x, rfl⟩
    have hstab_d : iteratedKernel J μ (d + 1) = iteratedKernel J μ d :=
      le_antisymm ((hle_M (d + 1)).trans hM_le_d) (iteratedKernel_mono J μ (Nat.le_succ d))
    have hex : ∃ n, iteratedKernel J μ (n + 1) = iteratedKernel J μ n := ⟨d, hstab_d⟩
    set α := Nat.find hex
    have hα_asc : HasAscent J μ α := ⟨Nat.find_spec hex, fun k hk ↦
      lt_of_le_of_ne (iteratedKernel_mono J μ (Nat.le_succ k)) (Ne.symm (Nat.find_min hex hk))⟩
    have hker_α : iteratedKernel J μ α = M :=
      (hα_asc.iteratedKernel_eq_of_le (Nat.find_le hstab_d)).symm.trans
        (le_antisymm (hle_M d) hM_le_d)
    exact ⟨α, hα_asc, fun _ hk ↦ hα_asc.iteratedKernel_eq_of_le hk, by
      rw [algebraicMultiplicity_def, hker_α, hfinrank_eq]⟩
  · have hμ_res : μ ∈ _root_.resolventSet ℂ J := _root_.spectrum.notMem_iff.mp hμ_spec
    have hstab0 : iteratedKernel J μ 1 = iteratedKernel J μ 0 := by
      rw [iteratedKernel_one, iteratedKernel_zero]
      exact LinearMap.ker_eq_bot_of_injective
        ((isUnit_iff_bijective.mp hμ_res).injective : Function.Injective (shiftedCLM J μ))
    have hα0 : HasAscent J μ 0 := ⟨hstab0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    exact ⟨0, hα0, fun _ hk ↦ hα0.iteratedKernel_eq_of_le hk, by
      rw [show analyticOrderNatAt (perturbationDet J₀ J) μ = 0 by simp [analyticOrderNatAt,
          analyticOrderAt_eq_zero.mpr (Or.inr ((perturbationDet_ne_zero_iff hT hμ0).mpr hμ_res))],
        algebraicMultiplicity_def, iteratedKernel_zero, finrank_bot]⟩

end PerturbationDet

end ContinuousLinearMap

/-! ### Section 3: Jacobi Trace-Class Criterion, Perturbation Determinant, and Finite-Range -/

namespace JacobiOperator

open ContinuousLinearMap

/-- The canonical Hilbert basis of $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def halfLineBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- Coordinate-vector formula `halfLineBasis n = lp.single 2 n 1`. -/
theorem halfLineBasis_apply (n : ℕ) :
    halfLineBasis n = lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) :=
  (halfLineBasis.repr_symm_single n).symm

private lemma enorm_rightShiftCLM_le : ‖lp.rightShift.toContinuousLinearMap‖ₑ ≤ 1 := by
  rw [← ofReal_norm]; refine (ENNReal.ofReal_le_ofReal (opNorm_le_bound _ zero_le_one fun x ↦ ?_))
    |>.trans_eq ENNReal.ofReal_one
  rw [one_mul, LinearIsometry.coe_toContinuousLinearMap, lp.rightShift.norm_map]

/-- **Killip–Simon upper bound.** The trace norm of `halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1`
is at most `∑' n, (ENNReal.ofReal ‖1 - a n‖ + ENNReal.ofReal ‖b n‖ + ENNReal.ofReal ‖1 - c n‖)`. -/
theorem nuclearENorm_halfLineJacobiℂ_sub_le (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm ≤
      ∑' n : ℕ, (ENNReal.ofReal ‖1 - a n‖ + ENNReal.ofReal ‖b n‖ + ENNReal.ofReal ‖1 - c n‖) := by
  rw [halfLineJacobiℂ_sub, sub_zero, halfLineJacobiℂ_def]
  let S := lp.rightShift.toContinuousLinearMap
  have hS_en : ‖S‖ₑ ≤ 1 := enorm_rightShiftCLM_le
  have hSa_en : ‖S.adjoint‖ₑ ≤ 1 := by rw [LinearIsometryEquiv.eNorm_map]; exact hS_en
  have hdiag (d : lp (fun _ : ℕ ↦ ℂ) ⊤) :
      (lp.diagonalCLM (p := 2) (d - 1)).nuclearENorm = ∑' n : ℕ, ENNReal.ofReal ‖1 - d n‖ := by
    rw [(lp.nuclearENorm_diagonalCLM (d - 1)).1]; exact tsum_congr fun n ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply, norm_sub_rev]
  have h1 : (lp.diagonalCLM (p := 2) (c - 1) ∘L S.adjoint).nuclearENorm ≤
      ∑' n : ℕ, ENNReal.ofReal ‖1 - c n‖ :=
    ((nuclearENorm_comp_right_le' _ S.adjoint).trans
      (mul_le_of_le_one_right' hSa_en)).trans_eq (hdiag c)
  have h3 : (S ∘L lp.diagonalCLM (p := 2) (a - 1)).nuclearENorm ≤
      ∑' n : ℕ, ENNReal.ofReal ‖1 - a n‖ :=
    ((nuclearENorm_comp_left_le' S _).trans (mul_le_of_le_one_left' hS_en)).trans_eq (hdiag a)
  refine ((nuclearENorm_add_le _ _).trans (add_le_add (nuclearENorm_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add h1 (lp.nuclearENorm_diagonalCLM b).1.le) h3).trans_eq ?_
  rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  exact tsum_congr fun n ↦ by ac_rfl

/-- **Killip–Simon lower bound.** Whenever `halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1` is
trace-class, the `ℓ¹` perturbation norm is summable and bounded by `3 * ‖J - J₀‖₁`. -/
theorem le_nuclearENorm_halfLineJacobiℂ_sub {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞) :
    Summable (fun n : ℕ ↦ ‖1 - a n‖ + ‖b n‖ + ‖1 - c n‖) ∧
      (∑' n : ℕ, (‖1 - a n‖ + ‖b n‖ + ‖1 - c n‖)) ≤
        3 * (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm.toReal := by
  let T := halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1
  let S := lp.rightShift.toContinuousLinearMap
  have hT_eq : T = halfLineJacobiℂ (a - 1) b (c - 1) := by
    dsimp [T]; rw [halfLineJacobiℂ_sub, sub_zero]
  have hS_en : ‖S‖ₑ ≤ 1 := enorm_rightShiftCLM_le
  have hSa_en : ‖S.adjoint‖ₑ ≤ 1 := by rw [LinearIsometryEquiv.eNorm_map]; exact hS_en
  have hSaT_le : (S.adjoint ∘L T).nuclearENorm ≤ T.nuclearENorm :=
    (nuclearENorm_comp_left_le' S.adjoint T).trans (mul_le_of_le_one_left' hSa_en)
  have hTS_le : (T ∘L S).nuclearENorm ≤ T.nuclearENorm :=
    (nuclearENorm_comp_right_le' T S).trans (mul_le_of_le_one_right' hS_en)
  have hSe (n : ℕ) : S (halfLineBasis n) = halfLineBasis (n + 1) := by
    rw [halfLineBasis_apply, halfLineBasis_apply]; ext (_ | k)
    · simp [S, lp.single_apply]
    · by_cases hkn : k = n <;> simp [S, lp.single_apply, hkn]
  have hinner_single (n : ℕ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) : ⟪halfLineBasis n, ψ⟫_ℂ = ψ n := by
    rw [halfLineBasis_apply, lp.inner_single_left]; simp
  have ha_eq (n : ℕ) : ‖⟪halfLineBasis n, (S.adjoint ∘L T) (halfLineBasis n)⟫_ℂ‖ = ‖1 - a n‖ := by
    rw [comp_apply, adjoint_inner_right, hSe, hinner_single, hT_eq, halfLineJacobiℂ_apply_succ,
      halfLineBasis_apply, norm_sub_rev 1 (a n)]
    simp only [lp.single_apply, Pi.single_eq_of_ne (by omega : n + 2 ≠ n),
      Pi.single_eq_of_ne (by omega : n + 1 ≠ n), Pi.single_eq_same, mul_zero, zero_add, mul_one,
      lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply]
  have hb_eq (n : ℕ) : ‖⟪halfLineBasis n, T (halfLineBasis n)⟫_ℂ‖ = ‖b n‖ := by
    rw [hinner_single, hT_eq, halfLineBasis_apply]; rcases n with _ | k
    · rw [halfLineJacobiℂ_apply_zero]
      simp only [lp.single_apply, Pi.single_eq_of_ne one_ne_zero, Pi.single_eq_same,
        mul_zero, zero_add, mul_one]
    · rw [halfLineJacobiℂ_apply_succ]
      simp only [lp.single_apply, Pi.single_eq_of_ne (by omega : k + 2 ≠ k + 1),
        Pi.single_eq_of_ne (by omega : k ≠ k + 1), Pi.single_eq_same,
        mul_zero, zero_add, add_zero, mul_one]
  have hc_eq (n : ℕ) : ‖⟪halfLineBasis n, (T ∘L S) (halfLineBasis n)⟫_ℂ‖ = ‖1 - c n‖ := by
    rw [comp_apply, hSe, hinner_single, hT_eq, halfLineBasis_apply]; rcases n with _ | k
    · rw [halfLineJacobiℂ_apply_zero, norm_sub_rev 1 (c 0)]
      simp only [lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Nat.zero_ne_add_one 0),
        mul_one, mul_zero, add_zero, lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply]
    · rw [halfLineJacobiℂ_apply_succ, norm_sub_rev 1 (c (k + 1))]
      simp only [lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by omega : k + 1 ≠ k + 2),
        Pi.single_eq_of_ne (by omega : k ≠ k + 2), mul_one, mul_zero, add_zero,
        lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply]
  have hpart (A : _ →L[ℂ] _) (hA_le : A.nuclearENorm ≤ T.nuclearENorm) (f : ℕ → ℝ)
      (hf : ∀ n, ‖⟪halfLineBasis n, A (halfLineBasis n)⟫_ℂ‖ = f n) :
      Summable f ∧ (∑' n, f n) ≤ T.nuclearENorm.toReal := by
    have hA_mem :
        A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact hA_le.trans_lt hT
    refine ⟨(summable_norm_inner_apply_of_mem_traceClass hA_mem halfLineBasis).congr hf, ?_⟩
    have h1 := tsum_norm_inner_apply_le_nuclearENorm hA_mem halfLineBasis
    change (∑' n, ‖⟪halfLineBasis n, A (halfLineBasis n)⟫_ℂ‖) ≤ _ at h1
    simp_rw [hf] at h1; exact h1.trans (ENNReal.toReal_mono hT.ne hA_le)
  obtain ⟨ha_s, ha_l⟩ := hpart _ hSaT_le _ ha_eq
  obtain ⟨hb_s, hb_l⟩ := hpart _ le_rfl _ hb_eq
  obtain ⟨hc_s, hc_l⟩ := hpart _ hTS_le _ hc_eq
  refine ⟨(ha_s.add hb_s).add hc_s, ?_⟩
  rw [(ha_s.add hb_s).tsum_add hc_s, ha_s.tsum_add hb_s]; linarith

/-- **Killip–Simon trace-class criterion.** `halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1` is
trace-class if and only if `∑' n, (‖1 - a n‖ + ‖b n‖ + ‖1 - c n‖) < ∞`. -/
theorem nuclearENorm_halfLineJacobiℂ_sub_iff (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞ ↔
      Summable (fun n : ℕ ↦ ‖1 - a n‖ + ‖b n‖ + ‖1 - c n‖) := by
  refine ⟨fun hT ↦ (le_nuclearENorm_halfLineJacobiℂ_sub hT).1, fun hsum ↦ ?_⟩
  refine (nuclearENorm_halfLineJacobiℂ_sub_le a b c).trans_lt ?_
  have hof : (∑' n : ℕ, (ENNReal.ofReal ‖1 - a n‖ + ENNReal.ofReal ‖b n‖ +
        ENNReal.ofReal ‖1 - c n‖)) =
      ENNReal.ofReal (∑' n : ℕ, (‖1 - a n‖ + ‖b n‖ + ‖1 - c n‖)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact tsum_congr fun n ↦ by
      rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  rw [hof]; exact ENNReal.ofReal_lt_top

/-- Exact trace norm of a discrete Schrödinger perturbation
`halfLineJacobiℂ 1 b 1 - halfLineJacobiℂ 1 0 1`. -/
theorem nuclearENorm_discreteSchrodingerℂ_sub (b : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    (halfLineJacobiℂ 1 b 1 - halfLineJacobiℂ 1 0 1).nuclearENorm =
      ∑' n : ℕ, ENNReal.ofReal ‖b n‖ := by
  rw [show halfLineJacobiℂ 1 b 1 - halfLineJacobiℂ 1 0 1 = lp.diagonalCLM (p := 2) b from by
    ext ψ (_ | k) <;> simp [lp.infty_coeFn_one]]
  exact (lp.nuclearENorm_diagonalCLM b).1

/-- Perturbation determinant of `halfLineJacobiℂ a b c` relative to `halfLineJacobiℂ 1 0 1`. -/
def perturbationDet (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) (lam : ℂ) : ℂ :=
  ContinuousLinearMap.perturbationDet (halfLineJacobiℂ 1 0 1) (halfLineJacobiℂ a b c) lam

/-- Unfolding lemma for `JacobiOperator.perturbationDet`. -/
theorem perturbationDet_def (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) (lam : ℂ) :
    perturbationDet a b c lam =
      ContinuousLinearMap.perturbationDet (halfLineJacobiℂ 1 0 1) (halfLineJacobiℂ a b c) lam := rfl

/-- Perturbation determinant pulled back to the unit disc under the Zhukovsky spectral map. -/
def perturbationDetDisk (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) (z : ℂ) : ℂ :=
  perturbationDet a b c (Complex.zhukovsky z)

/-- Unfolding lemma for `JacobiOperator.perturbationDetDisk`. -/
theorem perturbationDetDisk_def (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) (z : ℂ) :
    perturbationDetDisk a b c z = perturbationDet a b c (Complex.zhukovsky z) := rfl

/-- Removable-singularity extension of `JacobiOperator.perturbationDetDisk` to the entire open
unit disc, taking value `1` at `z = 0`. -/
def perturbationDetDiskExt (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) (z : ℂ) : ℂ :=
  if z = 0 then 1 else perturbationDetDisk a b c z

/-- Unfolding lemma for `JacobiOperator.perturbationDetDiskExt`. -/
theorem perturbationDetDiskExt_def (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) (z : ℂ) :
    perturbationDetDiskExt a b c z = if z = 0 then 1 else perturbationDetDisk a b c z := rfl

/-- Value of `JacobiOperator.perturbationDetDiskExt` at `0`. -/
@[simp] theorem perturbationDetDiskExt_zero (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    perturbationDetDiskExt a b c 0 = 1 := by simp [perturbationDetDiskExt]

/-- Value of `JacobiOperator.perturbationDetDiskExt` away from `0`. -/
@[simp] theorem perturbationDetDiskExt_of_ne_zero (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) {z : ℂ}
    (hz : z ≠ 0) : perturbationDetDiskExt a b c z = perturbationDetDisk a b c z := by
  simp [perturbationDetDiskExt, hz]

/-- Analyticity of `perturbationDetDisk a b c` on the punctured open unit disc. -/
theorem analyticOnNhd_perturbationDetDisk {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞) :
    AnalyticOnNhd ℂ (perturbationDetDisk a b c) (Metric.ball (0 : ℂ) 1 \ {0}) := fun z hz ↦
  (analyticOnNhd_perturbationDet hT (Complex.zhukovsky z)
    (zhukovsky_mem_resolventSet_free hz)).comp (Complex.analyticOnNhd_zhukovsky z hz.2)

/-- As `z → 0` in `𝓝[≠] 0`, `perturbationDetDisk a b c z → 1`. -/
theorem tendsto_perturbationDetDisk_zero {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞) :
    Tendsto (perturbationDetDisk a b c) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  let J₀ := halfLineJacobiℂ 1 0 1; let T := halfLineJacobiℂ a b c - J₀
  have hzh_cob : Tendsto Complex.zhukovsky (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]; intro b
    have hinv_top : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (𝓝[≠] (0 : ℂ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz ↦ norm_pos_iff.mpr hz⟩)
    filter_upwards [hinv_top.eventually (Filter.eventually_ge_atTop (b + 1)),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hzb hz1
    have hnorm1 : ‖z‖ < 1 := by simpa using hz1
    have htr : ‖z⁻¹‖ - ‖z‖ ≤ ‖z⁻¹ + z‖ := by simpa using norm_sub_norm_le z⁻¹ (-z)
    rw [Complex.zhukovsky_apply, add_comm z z⁻¹]; rw [norm_inv] at htr; linarith
  have hR_lim := (_root_.spectrum.resolvent_tendsto_cobounded J₀).comp hzh_cob
  have hA_lim : Tendsto (fun z : ℂ ↦
      (-(T ∘L _root_.resolvent J₀ (Complex.zhukovsky z)) - 0).nuclearENorm.toReal)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun z ↦ ?_)
      (by simpa using hR_lim.norm.const_mul T.nuclearENorm.toReal)
    rw [sub_zero, nuclearENorm_neg]; exact nuclearENorm_comp_right_toReal_le hT _
  rw [show perturbationDetDisk a b c = fun z ↦
      (-(T ∘L _root_.resolvent J₀ (Complex.zhukovsky z))).fredholmDet from rfl]
  simpa only [fredholmDet_zero] using
    tendsto_fredholmDet_of_tendsto_nuclearENorm (A := (0 : _ →L[ℂ] _)) (by simp)
      (Eventually.of_forall fun z ↦ nuclearENorm_neg_comp_lt hT _) hA_lim

/-- **Removable-singularity extension across `0`.** `perturbationDetDiskExt a b c` is analytic on
the entire open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_perturbationDetDiskExt {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞) :
    AnalyticOnNhd ℂ (perturbationDetDiskExt a b c) (Metric.ball (0 : ℂ) 1) := by
  have heq {w : ℂ} (hw : w ≠ 0) : perturbationDetDiskExt a b c =ᶠ[𝓝 w] perturbationDetDisk a b c :=
    Eventually.mono (isOpen_ne.mem_nhds hw) fun _ hu ↦ perturbationDetDiskExt_of_ne_zero a b c hu
  intro z hz; by_cases hz0 : z = 0
  · subst hz0; refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
        eventually_nhdsWithin_iff.mpr (mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
          fun w hw hne ↦ ⟨hw, hne⟩)
      filter_upwards [hev] with w hw
      exact ((analyticOnNhd_perturbationDetDisk hT w hw).congr (heq hw.2).symm).differentiableAt
    · exact continuousWithinAt_compl_self.mp <| by
        rw [ContinuousWithinAt, perturbationDetDiskExt_zero]
        exact (tendsto_perturbationDetDisk_zero hT).congr' (eventually_nhdsWithin_iff.mpr
          (Eventually.of_forall fun w hw ↦ (perturbationDetDiskExt_of_ne_zero a b c hw).symm))
  · exact (analyticOnNhd_perturbationDetDisk hT z ⟨hz, hz0⟩).congr (heq hz0).symm

/-- Jacobi derivative formula for `perturbationDetDisk a b c` on `Metric.ball 0 1 \ {0}`. -/
theorem hasDerivAt_perturbationDetDisk {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hz_res : Complex.zhukovsky z ∈ _root_.resolventSet ℂ (halfLineJacobiℂ a b c)) :
    HasDerivAt (perturbationDetDisk a b c)
      (perturbationDetDisk a b c z *
        ((_root_.resolvent (halfLineJacobiℂ a b c) (Complex.zhukovsky z) -
          _root_.resolvent (halfLineJacobiℂ 1 0 1) (Complex.zhukovsky z)).operatorTrace *
        (1 - (z ^ 2)⁻¹))) z := by
  have houter := hasDerivAt_perturbationDet hT (zhukovsky_mem_resolventSet_free hz) hz_res
  have hinner : HasDerivAt Complex.zhukovsky (1 - (z ^ 2)⁻¹) z := by
    rw [← Complex.deriv_zhukovsky hz.2]
    exact (Complex.analyticOnNhd_zhukovsky z hz.2).differentiableAt.hasDerivAt
  exact (HasDerivAt.comp z houter hinner).congr_deriv (by
    dsimp [ContinuousLinearMap.perturbationDet, perturbationDetDisk, perturbationDet]; ring)

private lemma tendsto_coeffs_of_nuclearENorm {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞) :
    Tendsto (fun n ↦ a n) atTop (𝓝 1) ∧ Tendsto (fun n ↦ b n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ c n) atTop (𝓝 1) := by
  have hlim := (le_nuclearENorm_halfLineJacobiℂ_sub hT).1.tendsto_atTop_zero
  have h0 (f : ℕ → ℂ) (hle : ∀ n, ‖f n‖ ≤ ‖1 - a n‖ + ‖b n‖ + ‖1 - c n‖) : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim)
  have hsub1 (f : ℕ → ℂ) (hf : Tendsto (fun n ↦ 1 - f n) atTop (𝓝 0)) : Tendsto f atTop (𝓝 1) :=
    (sub_zero (1 : ℂ) ▸ (tendsto_const_nhds (x := (1 : ℂ))).sub hf).congr fun _ ↦ by ring
  refine ⟨hsub1 _ (h0 _ fun n ↦ ?_), h0 _ fun n ↦ ?_, hsub1 _ (h0 _ fun n ↦ ?_)⟩ <;>
    linarith [norm_nonneg (1 - a n), norm_nonneg (b n), norm_nonneg (1 - c n)]

/-- **Zero-set characterization of the discrete spectrum.** Outside `[-2, 2]`, `lam` belongs to
`discreteSpectrum ℂ (halfLineJacobiℂ a b c)` if and only if `perturbationDet a b c lam = 0`. -/
theorem mem_discreteSpectrum_iff_perturbationDet_eq_zero {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞)
    {lam : ℂ} (hlam : lam ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2) :
    lam ∈ ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c) ↔
      perturbationDet a b c lam = 0 := by
  obtain ⟨ha, hb, hc⟩ := tendsto_coeffs_of_nuclearENorm hT
  have hres0 : lam ∈ _root_.resolventSet ℂ (halfLineJacobiℂ 1 0 1) := by
    rw [_root_.resolventSet, Set.mem_ofPred_eq, ← _root_.spectrum.notMem_iff,
      spectrum_halfLineJacobiℂ_one_zero_one]; exact hlam
  rw [ContinuousLinearMap.mem_discreteSpectrum_iff, essentialSpectrum_halfLineJacobiℂ ha hb hc,
    and_iff_left hlam, _root_.spectrum.mem_iff, ← _root_.spectrum.mem_resolventSet_iff,
    ← perturbationDet_ne_zero_iff hT hres0, not_ne_iff, perturbationDet_def]

/-- **Disc-parametrized characterization of the discrete spectrum.** For `z ∈ B(0, 1) \ {0}`,
`Complex.zhukovsky z ∈ discreteSpectrum ℂ (halfLineJacobiℂ a b c)` iff
`perturbationDetDisk a b c z = 0`. -/
theorem mem_discreteSpectrum_iff_perturbationDetDisk_eq_zero {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    Complex.zhukovsky z ∈ ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c) ↔
      perturbationDetDisk a b c z = 0 :=
  mem_discreteSpectrum_iff_perturbationDet_eq_zero hT
    (Complex.zhukovsky_mem_compl_Icc_of_mem_ball hz)

/-- **Multiplicity equality for `JacobiOperator.perturbationDet`.** Outside `[-2, 2]`, the zero
order of `perturbationDet a b c` at `μ` equals the algebraic multiplicity of `μ` for
`halfLineJacobiℂ a b c`. -/
theorem analyticOrderNatAt_perturbationDet_eq_algebraicMultiplicity
    {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞)
    {μ : ℂ} (hμ : μ ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2) :
    ∃ α : ℕ, HasAscent (halfLineJacobiℂ a b c) μ α ∧
      (∀ k, α ≤ k →
        iteratedKernel (halfLineJacobiℂ a b c) μ k = iteratedKernel (halfLineJacobiℂ a b c) μ α) ∧
      analyticOrderNatAt (perturbationDet a b c) μ =
        algebraicMultiplicity (halfLineJacobiℂ a b c) μ α := by
  obtain ⟨ha, hb, hc⟩ := tendsto_coeffs_of_nuclearENorm hT
  have hμ0 : μ ∈ _root_.resolventSet ℂ (halfLineJacobiℂ 1 0 1) := by
    rw [_root_.resolventSet, Set.mem_ofPred_eq, ← _root_.spectrum.notMem_iff,
      spectrum_halfLineJacobiℂ_one_zero_one]; exact hμ
  refine ContinuousLinearMap.analyticOrderNatAt_perturbationDet_eq_algebraicMultiplicity hT hμ0 ?_
  by_cases hspec : μ ∈ _root_.spectrum ℂ (halfLineJacobiℂ a b c)
  · obtain ⟨r, hr, hr_eq⟩ := isIsolated_mem_discreteSpectrum_halfLineJacobiℂ ha hb hc
      (by rw [ContinuousLinearMap.mem_discreteSpectrum_iff,
        essentialSpectrum_halfLineJacobiℂ ha hb hc]; exact ⟨hspec, hμ⟩)
    exact ⟨r, hr, hr_eq.subset⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (_root_.spectrum.isClosed (halfLineJacobiℂ a b c)).isOpen_compl μ hspec
    exact ⟨r, hr, fun z ⟨hzb, hzs⟩ ↦ absurd hzs (hball hzb)⟩

/-- **Multiplicity equality on the punctured disc.** For `z ∈ B(0, 1) \ {0}`, the zero order of
`perturbationDetDisk a b c` at `z` equals the algebraic multiplicity of `Complex.zhukovsky z`. -/
theorem analyticOrderNatAt_perturbationDetDisk_eq_algebraicMultiplicity
    {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    ∃ α : ℕ, HasAscent (halfLineJacobiℂ a b c) (Complex.zhukovsky z) α ∧
      (∀ k, α ≤ k →
        iteratedKernel (halfLineJacobiℂ a b c) (Complex.zhukovsky z) k =
          iteratedKernel (halfLineJacobiℂ a b c) (Complex.zhukovsky z) α) ∧
      analyticOrderNatAt (perturbationDetDisk a b c) z =
        algebraicMultiplicity (halfLineJacobiℂ a b c) (Complex.zhukovsky z) α := by
  obtain ⟨α, hα, hstab, hord⟩ := analyticOrderNatAt_perturbationDet_eq_algebraicMultiplicity hT
    (Complex.zhukovsky_mem_compl_Icc_of_mem_ball hz)
  have hderiv : deriv Complex.zhukovsky z ≠ 0 := by
    rw [Complex.deriv_zhukovsky hz.2, sub_ne_zero]; intro heq
    have hnorm : (1 : ℝ) = (‖z‖ ^ 2)⁻¹ := by simpa using congrArg norm heq
    have hz1 : ‖z‖ < 1 := by simpa using hz.1
    have hsq1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hsq0 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz.2)
    nlinarith [mul_inv_cancel₀ hsq0.ne']
  refine ⟨α, hα, hstab, ?_⟩
  rw [← hord, analyticOrderNatAt, analyticOrderNatAt]
  change (analyticOrderAt (perturbationDet a b c ∘ Complex.zhukovsky) z).toNat = _
  rw [analyticOrderAt_comp_of_deriv_ne_zero (f := perturbationDet a b c)
    (Complex.analyticOnNhd_zhukovsky z hz.2) hderiv]

/-- Explicit matrix kernel of `(halfLineJacobiℂ 1 0 1 - Complex.zhukovsky z • I)⁻¹` on the
standard basis: `-z ^ (|j - n| + 1) * ∑_{m=0}^{min j n} z ^ (2m)`. -/
def freeResolventMatrix (z : ℂ) (j n : ℕ) : ℂ :=
  -z ^ (Int.natAbs ((j : ℤ) - n) + 1) * ∑ m ∈ Finset.range (min j n + 1), z ^ (2 * m)

/-- Unfolding lemma for `JacobiOperator.freeResolventMatrix`. -/
theorem freeResolventMatrix_def (z : ℂ) (j n : ℕ) :
    freeResolventMatrix z j n =
      -z ^ (Int.natAbs ((j : ℤ) - n) + 1) * ∑ m ∈ Finset.range (min j n + 1), z ^ (2 * m) := rfl

private lemma one_sub_sq_mul_freeResolventMatrix (z : ℂ) (j n : ℕ) :
    (1 - z ^ 2) * freeResolventMatrix z j n =
      z ^ (j + n + 3) - z ^ (Int.natAbs ((j : ℤ) - n) + 1) := by
  have hgeom : (∑ m ∈ Finset.range (min j n + 1), z ^ (2 * m)) * (1 - z ^ 2) =
      1 - z ^ (2 * (min j n + 1)) := by
    simpa only [pow_mul] using (geom_sum_mul_neg (z ^ 2) (min j n + 1))
  rw [freeResolventMatrix_def, show (1 - z ^ 2) * (-z ^ (Int.natAbs ((j : ℤ) - n) + 1) *
      ∑ m ∈ Finset.range (min j n + 1), z ^ (2 * m)) = -z ^ (Int.natAbs ((j : ℤ) - n) + 1) *
      ((∑ m ∈ Finset.range (min j n + 1), z ^ (2 * m)) * (1 - z ^ 2)) by ring, hgeom, mul_sub,
    mul_one, neg_mul, ← pow_add,
    show Int.natAbs ((j : ℤ) - n) + 1 + 2 * (min j n + 1) = j + n + 3 by omega]
  ring

private lemma memℓp_freeResolventMatrix {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) (n : ℕ) :
    Memℓp (fun j ↦ freeResolventMatrix z j n) 2 := by
  refine memℓp_gen ?_; rw [← summable_nat_add_iff n]
  have hsum_geom : Summable (fun k : ℕ ↦ ‖z‖ ^ (2 * k)) := by
    have : ‖z‖ < 1 := by simpa using hz.1
    simpa [pow_mul] using
      summable_geometric_of_lt_one (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z])
  let C : ℝ := (∑ m ∈ Finset.range (n + 1), ‖z‖ ^ (2 * m)) ^ 2 * ‖z‖ ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsum_geom.mul_left C)
  have hbd : ‖z‖ ^ (k + 1) * ‖∑ m ∈ Finset.range (n + 1), z ^ (2 * m)‖ ≤
      (∑ m ∈ Finset.range (n + 1), ‖z‖ ^ (2 * m)) * ‖z‖ * ‖z‖ ^ k :=
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
      (by simp_rw [norm_pow, pow_succ']; ring)
  rw [freeResolventMatrix_def, min_eq_right (Nat.le_add_left n k),
    show Int.natAbs (((k + n : ℕ) : ℤ) - n) = k by omega, neg_mul, norm_neg, norm_mul, norm_pow]
  simpa [Real.rpow_two, C, pow_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm] using
    pow_le_pow_left₀ (by positivity) hbd 2

private lemma neg_resolvent_free_single_apply {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (n j : ℕ) :
    (-_root_.resolvent (halfLineJacobiℂ 1 0 1) (Complex.zhukovsky z)
      (halfLineBasis n)) j = freeResolventMatrix z j n := by
  let φ : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun k ↦ freeResolventMatrix z k n, memℓp_freeResolventMatrix hz n⟩
  have hφ (k : ℕ) : φ k = freeResolventMatrix z k n := rfl
  have h1z : 1 - z ^ 2 ≠ 0 := fun h0 ↦ by
    have : ‖z‖ < 1 := by simpa using hz.1
    have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, (sub_eq_zero.mp h0).symm, norm_one]
    nlinarith [norm_nonneg z]
  have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz.2
  have hzinv : -(1 + z ^ 2) + (z + z⁻¹) * z = 0 := by rw [add_mul, hzz]; ring
  have hsol : (halfLineJacobiℂ 1 0 1 -
      algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (Complex.zhukovsky z)) φ =
      halfLineBasis n := by
    have hz_sub (u v : ℕ) (h : v ≤ u) : z ^ u = z ^ (u - v) * z ^ v := by
      rw [← pow_add, Nat.sub_add_cancel h]
    ext j; refine mul_left_cancel₀ h1z ?_; rcases j with _ | k
    · rw [sub_apply, ContinuousLinearMap.algebraMap_apply, lp.coeFn_sub, Pi.sub_apply,
        halfLineJacobiℂ_apply_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hφ 1, hφ 0,
        halfLineBasis_apply, lp.single_apply, Pi.single_apply]
      simp only [lp.infty_coeFn_one, Pi.one_apply, lp.coeFn_zero, Pi.zero_apply,
        one_mul, zero_mul, add_zero]
      rw [mul_sub, show (1 - z ^ 2) * (Complex.zhukovsky z * freeResolventMatrix z 0 n) =
          Complex.zhukovsky z * ((1 - z ^ 2) * freeResolventMatrix z 0 n) by ring,
        one_sub_sq_mul_freeResolventMatrix z 1 n, one_sub_sq_mul_freeResolventMatrix z 0 n,
        Complex.zhukovsky_apply]
      rcases n with _ | n
      · simp only [↓reduceIte, mul_one]
        rw [show Int.natAbs (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) + 1 = 2 by decide,
          show Int.natAbs (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) + 1 = 1 by decide, pow_one]
        linear_combination -(z ^ 2 - 1) * hzz
      · simp only [Nat.zero_ne_add_one, ↓reduceIte, mul_zero]
        rw [show Int.natAbs (((1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) + 1 = n + 1 by omega,
          show Int.natAbs (((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) + 1 = n + 2 by omega,
          show 1 + (n + 1) + 3 = (n + 1) + 4 by omega, show 0 + (n + 1) + 3 = (n + 1) + 3 by omega,
          pow_add z (n + 1) 4, pow_add z (n + 1) 3, pow_succ z (n + 1)]
        linear_combination -(z ^ (n + 1) * (z ^ 2 - 1)) * hzz
    · rw [sub_apply, ContinuousLinearMap.algebraMap_apply, lp.coeFn_sub, Pi.sub_apply,
        halfLineJacobiℂ_apply_succ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hφ (k + 2),
        hφ k, hφ (k + 1), halfLineBasis_apply, lp.single_apply, Pi.single_apply]
      simp only [lp.infty_coeFn_one, Pi.one_apply, lp.coeFn_zero, Pi.zero_apply,
        one_mul, zero_mul, add_zero]
      rw [mul_sub, mul_add,
        show (1 - z ^ 2) * (Complex.zhukovsky z * freeResolventMatrix z (k + 1) n) =
          Complex.zhukovsky z * ((1 - z ^ 2) * freeResolventMatrix z (k + 1) n) by ring,
        one_sub_sq_mul_freeResolventMatrix z (k + 2) n, one_sub_sq_mul_freeResolventMatrix z k n,
        one_sub_sq_mul_freeResolventMatrix z (k + 1) n, Complex.zhukovsky_apply]
      have hhom : z ^ (k + 2 + n + 3) + z ^ (k + n + 3) -
          (z + z⁻¹) * z ^ (k + 1 + n + 3) = 0 := by
        rw [show k + 2 + n + 3 = (k + n + 3) + 2 by omega,
          show k + 1 + n + 3 = (k + n + 3) + 1 by omega, pow_add z _ 2, pow_succ z _]
        linear_combination -z ^ (k + n + 3) * hzinv
      by_cases hkn : k + 1 = n
      · subst hkn; simp only [↓reduceIte, mul_one]
        rw [show Int.natAbs (((k + 2 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) + 1 = 2 by omega,
          show Int.natAbs ((k : ℤ) - ((k + 1 : ℕ) : ℤ)) + 1 = 2 by omega,
          show Int.natAbs (((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) + 1 = 1 by omega]
        linear_combination hhom + hzinv
      · simp only [hkn, ↓reduceIte, mul_zero]; rcases lt_or_gt_of_ne hkn with hlt | hgt
        · rw [show Int.natAbs (((k + 2 : ℕ) : ℤ) - (n : ℤ)) + 1 = n - k - 1 by omega,
            show Int.natAbs ((k : ℤ) - (n : ℤ)) + 1 = n - k + 1 by omega,
            show Int.natAbs (((k + 1 : ℕ) : ℤ) - (n : ℤ)) + 1 = n - k by omega,
            hz_sub (n - k + 1) (n - k - 1) (by omega), hz_sub (n - k) (n - k - 1) (by omega),
            show n - k + 1 - (n - k - 1) = 2 by omega, show n - k - (n - k - 1) = 1 by omega,
            pow_one]; linear_combination hhom + z ^ (n - k - 1) * hzinv
        · rw [show Int.natAbs (((k + 2 : ℕ) : ℤ) - (n : ℤ)) + 1 = k + 3 - n by omega,
            show Int.natAbs ((k : ℤ) - (n : ℤ)) + 1 = k + 1 - n by omega,
            show Int.natAbs (((k + 1 : ℕ) : ℤ) - (n : ℤ)) + 1 = k + 2 - n by omega,
            hz_sub (k + 3 - n) (k + 1 - n) (by omega), hz_sub (k + 2 - n) (k + 1 - n) (by omega),
            show k + 3 - n - (k + 1 - n) = 2 by omega, show k + 2 - n - (k + 1 - n) = 1 by omega,
            pow_one]; linear_combination hhom + z ^ (k + 1 - n) * hzinv
  have hleft : (-_root_.resolvent (halfLineJacobiℂ 1 0 1) (Complex.zhukovsky z)) *
      (halfLineJacobiℂ 1 0 1 - algebraMap ℂ _ (Complex.zhukovsky z)) = 1 := by
    have hinv := Ring.inverse_mul_cancel _ (zhukovsky_mem_resolventSet_free hz)
    change _root_.resolvent _ _ * (algebraMap ℂ _ _ - halfLineJacobiℂ 1 0 1) = 1 at hinv
    rwa [← neg_mul_neg, neg_sub] at hinv
  have hφ' := congrArg (-_root_.resolvent (halfLineJacobiℂ 1 0 1) (Complex.zhukovsky z)) hsol
  rw [← mul_apply_eq_comp, hleft, one_apply_eq_self] at hφ'
  exact (congrArg (fun ψ : lp (fun _ : ℕ ↦ ℂ) 2 ↦ ψ j) hφ'.symm).trans rfl

/-- Explicit inner-product matrix entry of the free resolvent in the standard basis:
`⟪e_j, -R₀(J(z)) e_n⟫ = freeResolventMatrix z j n`. -/
theorem inner_resolvent_free_single {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) (j n : ℕ) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ),
      -_root_.resolvent (halfLineJacobiℂ 1 0 1) (Complex.zhukovsky z)
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))⟫_ℂ = freeResolventMatrix z j n := by
  rw [lp.inner_single_left, ← halfLineBasis_apply n]
  simpa using neg_resolvent_free_single_apply hz n j

/-- **Truncated perturbation determinant and finite-minor limit.** For trace-class
`J_{a,b,c} - J_{1,0,1}` and `z ∈ B(0, 1) \ {0}`, `perturbationDetDisk a b c z` is both the
limit of finite-range truncated determinants and the `Finset ℕ` minor limit. -/
theorem perturbationDet_halfLineJacobiℂ_eq_finset_limit {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hT : (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1).nuclearENorm < ∞)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    let trunc (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (val : ℂ) (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
      (val • (1 : lp (fun _ : ℕ ↦ ℂ) ⊤)) +
        ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) ⊤ n (d n - val)
    Tendsto (fun N : ℕ ↦ perturbationDetDisk (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) z)
        atTop (𝓝 (perturbationDetDisk a b c z)) ∧
      Tendsto (fun S : Finset ℕ ↦
        ((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦
          if i.1 = 0 then
            (c 0 - 1) * freeResolventMatrix z 1 j.1 + b 0 * freeResolventMatrix z 0 j.1
          else
            (c i.1 - 1) * freeResolventMatrix z (i.1 + 1) j.1 +
              b i.1 * freeResolventMatrix z i.1 j.1 +
              (a (i.1 - 1) - 1) * freeResolventMatrix z (i.1 - 1) j.1).det)
        atTop (𝓝 (perturbationDetDisk a b c z)) := by
  intro trunc
  let J₀ := halfLineJacobiℂ 1 0 1; let R₀ := _root_.resolvent J₀ (Complex.zhukovsky z)
  let V := halfLineJacobiℂ a b c - J₀
  have hA_tc : (-(V ∘L R₀)).nuclearENorm < ∞ := nuclearENorm_neg_comp_lt hT R₀
  refine ⟨?_, ?_⟩
  · have htrunc_apply (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (val : ℂ) (N m : ℕ) :
        trunc d val N m = if m < N then d m else val := by
      dsimp only [trunc]; rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        lp.infty_coeFn_one, Pi.one_apply, smul_eq_mul, mul_one, lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range]; split_ifs <;> ring
    have hsum_err := (le_nuclearENorm_halfLineJacobiℂ_sub hT).1
    have htail_lim : Tendsto (fun N : ℕ ↦
        ∑' k : ℕ, (‖1 - a (k + N)‖ + ‖b (k + N)‖ + ‖1 - c (k + N)‖)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun m ↦ ‖1 - a m‖ + ‖b m‖ + ‖1 - c m‖)
    have hN_tc (N : ℕ) :
        (-((halfLineJacobiℂ (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) - J₀) ∘L R₀)).nuclearENorm <
          ∞ := by
      refine nuclearENorm_neg_comp_lt ?_ R₀; rw [nuclearENorm_halfLineJacobiℂ_sub_iff]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
        (summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_)
      rw [Finset.mem_range, not_lt] at hm; simp [htrunc_apply, not_lt.mpr hm]
    have hdiff_lim : Tendsto (fun N : ℕ ↦
        (-((halfLineJacobiℂ (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) - J₀) ∘L R₀) -
          (-(V ∘L R₀))).nuclearENorm.toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun N ↦ ?_)
        (by simpa using htail_lim.mul_const ‖R₀‖)
      have hrew : -((halfLineJacobiℂ (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) - J₀) ∘L R₀) -
          (-(V ∘L R₀)) = -((halfLineJacobiℂ (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) -
            halfLineJacobiℂ a b c) ∘L R₀) := by ext x; simp [V]
      have hsub_le : (halfLineJacobiℂ (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) -
          halfLineJacobiℂ a b c).nuclearENorm ≤
          ENNReal.ofReal (∑' k : ℕ, (‖1 - a (k + N)‖ + ‖b (k + N)‖ + ‖1 - c (k + N)‖)) := by
        let g : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ‖trunc a 1 N m - a m‖ +
          ENNReal.ofReal ‖trunc b 0 N m - b m‖ + ENNReal.ofReal ‖trunc c 1 N m - c m‖
        have hstep : (halfLineJacobiℂ (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) -
            halfLineJacobiℂ a b c).nuclearENorm ≤ ∑' m : ℕ, g m := by
          rw [show halfLineJacobiℂ (trunc a 1 N) (trunc b 0 N) (trunc c 1 N) -
              halfLineJacobiℂ a b c = halfLineJacobiℂ (1 + (trunc a 1 N - a))
              (trunc b 0 N - b) (1 + (trunc c 1 N - c)) - halfLineJacobiℂ 1 0 1 by
            rw [halfLineJacobiℂ_sub, halfLineJacobiℂ_sub, sub_zero,
              add_sub_cancel_left, add_sub_cancel_left]]
          refine (nuclearENorm_halfLineJacobiℂ_sub_le _ _ _).trans_eq (tsum_congr fun m ↦ ?_)
          simp only [g, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
            lp.infty_coeFn_one, Pi.one_apply, sub_add_cancel_left, norm_neg]
        rw [← Summable.sum_add_tsum_nat_add' (f := g) (k := N) CompleteLattice.summable,
          Finset.sum_eq_zero (fun m hm ↦ by simp [g, htrunc_apply, Finset.mem_range.mp hm]),
          zero_add] at hstep
        refine hstep.trans_eq ?_; rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_nat_add_iff N).2 hsum_err)]
        refine tsum_congr fun k ↦ ?_
        simp only [g, htrunc_apply, show ¬k + N < N by omega, ↓reduceIte, zero_sub, norm_neg]
        rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      have hsub_lt := hsub_le.trans_lt ENNReal.ofReal_lt_top
      rw [hrew, nuclearENorm_neg]
      exact (nuclearENorm_comp_right_toReal_le hsub_lt R₀).trans
        (mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_le).trans_eq
          (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity))) (norm_nonneg _))
    exact tendsto_fredholmDet_of_tendsto_nuclearENorm hA_tc (Eventually.of_forall hN_tc) hdiff_lim
  · refine (tendsto_det_one_add_matrix_hilbertBasis halfLineBasis hA_tc).congr fun S ↦ ?_
    congr 1; ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]; congr 1
    rw [neg_apply, comp_apply, ← map_neg V, halfLineBasis_apply i.1, lp.inner_single_left]
    simp only [RCLike.inner_apply, map_one, mul_one]; change (V (-R₀ (halfLineBasis j.1))) i.1 = _
    rw [show V = halfLineJacobiℂ (a - 1) b (c - 1) from by
      dsimp [V]; rw [halfLineJacobiℂ_sub, sub_zero]]
    rcases hi : i.1 with _ | k
    · rw [halfLineJacobiℂ_apply_zero, lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply,
        neg_resolvent_free_single_apply hz j.1 1, neg_resolvent_free_single_apply hz j.1 0]; rfl
    · dsimp only [R₀, J₀]; rw [halfLineJacobiℂ_apply_succ]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply,
        neg_resolvent_free_single_apply hz j.1 (k + 2),
        neg_resolvent_free_single_apply hz j.1 (k + 1),
        neg_resolvent_free_single_apply hz j.1 k, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

private lemma tridiag_cofactor_det (a b c : ℕ → ℂ) {z : ℂ} (hz0 : z ≠ 0) (N : ℕ)
    (hcN : c N = 1) (hbN : b N = 0) {u : ℕ → ℂ} (huN : u N = z ^ N) (huN1 : u (N + 1) = z ^ (N + 1))
    (hu_lt : ∀ k, k < N → u k = (Complex.zhukovsky z - b k) * u (k + 1) - a k * c k * u (k + 2)) :
    let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun i j ↦
      if j = i then
        (if i.1 = N then Complex.zhukovsky z - b N - c N * z else Complex.zhukovsky z - b i.1)
      else if j.1 = i.1 + 1 then -c i.1 else if i.1 = j.1 + 1 then -a j.1 else 0
    M.det = z ^ (-(N + 1 : ℤ)) * u 0 := by
  intro M
  let E (p q : ℕ) : ℂ := if q = p then (if p = N then z⁻¹ else Complex.zhukovsky z - b p)
    else if q = p + 1 then -c p else if p = q + 1 then -a q else 0
  have hME : M = Matrix.of fun i j : Fin (N + 1) ↦ E i.1 j.1 := by
    ext i j; dsimp [M, E]; by_cases hji : j = i
    · subst hji; by_cases hjN : j.1 = N <;> simp [hjN, hbN, hcN, Complex.zhukovsky_apply]
    · simp [hji, Fin.ext_iff.not.mp hji]
  have h1 : z ^ (-(N + 1 : ℤ)) * z ^ (N + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hz0]; push_cast; simp
  have h2 : z ^ (-(N + 1 : ℤ)) * z ^ N = z⁻¹ := by
    rw [← zpow_natCast, ← zpow_add₀ hz0, show -(N + 1 : ℤ) + (N : ℤ) = -1 by ring, zpow_neg_one]
  suffices hsub : ∀ m k : ℕ, k + m = N →
      (Matrix.of fun i j : Fin (m + 1) ↦ E (k + i.1) (k + j.1)).det = z ^ (-(N + 1 : ℤ)) * u k by
    rw [hME]; simpa [zero_add] using hsub N 0 (zero_add N)
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hkm
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦ E (k + i.1) (k + j.1)
    change D.det = z ^ (-(N + 1 : ℤ)) * u k; rcases m with _ | _ | m'
    · have hk : k = N := by omega
      subst hk; rw [Matrix.det_fin_one, show D 0 0 = z⁻¹ by simp [D, E], huN, h2]
    · have hk : k + 1 = N := by omega
      rw [Matrix.det_fin_two, show D 0 0 = Complex.zhukovsky z - b k by simp [D, E, show k ≠ N by
        omega], show D 0 1 = -c k by simp [D, E], show D 1 0 = -a k by simp [D, E, show k ≠ k + 2
        by omega], show D 1 1 = z⁻¹ by simp [D, E, hk], hu_lt k (by omega), show u (k + 1) = z ^ N
        by rw [hk, huN], show u (k + 2) = z ^ (N + 1) by rw [show k + 2 = N + 1 by omega, huN1],
        mul_sub, mul_left_comm _ (Complex.zhukovsky z - b k) (z ^ N), h2,
        mul_left_comm _ (a k * c k) (z ^ (N + 1)), h1, mul_one]; ring
    · have hih1 := ih (m' + 1) (by omega) (k + 1) (by omega)
      have hih2 := ih m' (by omega) (k + 2) (by omega)
      rw [Matrix.det_succ_row_zero D, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∑ x : Fin (m' + 1), (-1 : ℂ) ^ ((x.succ.succ : Fin (m' + 3)) : ℕ) *
          D 0 x.succ.succ * (D.submatrix Fin.succ x.succ.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have h0x : D 0 x.succ.succ = 0 := by
          simp only [D, Matrix.of_apply, Fin.val_zero, add_zero, Fin.val_succ, E]
          split_ifs <;> first | rfl | omega
        simp [h0x]
      have hterm0 : (-1 : ℂ) ^ ((0 : Fin (m' + 3)) : ℕ) * D 0 0 *
          (D.submatrix Fin.succ (0 : Fin (m' + 3)).succAbove).det =
          (Complex.zhukovsky z - b k) * (z ^ (-(N + 1 : ℤ)) * u (k + 1)) := by
        rw [Fin.val_zero, pow_zero, one_mul,
          show D 0 0 = Complex.zhukovsky z - b k by simp [D, E, show k ≠ N by omega],
          show D.submatrix Fin.succ (0 : Fin (m' + 3)).succAbove =
            Matrix.of fun i j : Fin (m' + 2) ↦ E (k + 1 + i.1) (k + 1 + j.1) by
          ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_zero, D, Matrix.of_apply,
            Fin.val_succ]; congr 1 <;> omega]; exact congrArg _ hih1
      have hterm1 : (-1 : ℂ) ^ (((0 : Fin (m' + 2)).succ : Fin (m' + 3)) : ℕ) *
          D 0 (0 : Fin (m' + 2)).succ *
          (D.submatrix Fin.succ (0 : Fin (m' + 2)).succ.succAbove).det =
          -(a k * c k) * (z ^ (-(N + 1 : ℤ)) * u (k + 2)) := by
        let S : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℂ :=
          D.submatrix Fin.succ (0 : Fin (m' + 2)).succ.succAbove
        have hS_det : S.det = (-a k) * (z ^ (-(N + 1 : ℤ)) * u (k + 2)) := by
          rw [Matrix.det_succ_column_zero S, Fin.sum_univ_succ]
          have hS_rest : ∑ x : Fin (m' + 1), (-1 : ℂ) ^ ((x.succ : Fin (m' + 2)) : ℕ) *
              S x.succ 0 * (S.submatrix x.succ.succAbove Fin.succ).det = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            have hx0 : S x.succ 0 = 0 := by
              simp only [S, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
                Fin.val_succ, Fin.val_zero, zero_add, Nat.zero_lt_one, ↓reduceIte, D,
                Matrix.of_apply, add_zero, E]
              split_ifs <;> first | rfl | omega
            simp [hx0]
          have hS_sub : S.submatrix (0 : Fin (m' + 2)).succAbove Fin.succ =
              Matrix.of fun i j : Fin (m' + 1) ↦ E (k + 2 + i.1) (k + 2 + j.1) := by
            ext i j
            simp only [S, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove, Fin.lt_def,
              Fin.val_castSucc, Fin.val_succ, Fin.val_zero, zero_add,
              show ¬(j.1 + 1 < 1) by omega, ↓reduceIte, D, Matrix.of_apply]
            congr 1 <;> omega
          have hS00 : S 0 0 = -a k := by simp [S, Fin.succAbove, D, E, show k ≠ k + 2 by omega]
          rw [hS_rest, add_zero, Fin.val_zero, pow_zero, one_mul, hS00, hS_sub]
          exact congrArg _ hih2
        rw [Fin.val_succ, Fin.val_zero, zero_add, pow_one,
          show D 0 (0 : Fin (m' + 2)).succ = -c k by simp [D, E], hS_det]; ring
      rw [hrest, add_zero, hterm0, hterm1, hu_lt k (by omega)]; ring

/-- **Finite-range perturbation determinant via three-term recurrence.** If `a m = 1`, `b m = 0`,
`c m = 1` for all `m ≥ N`, and `u` solves the backward three-term recurrence with tail `u k = z ^ k`
for `k ≥ N`, then `perturbationDetDisk a b c z = u 0` for every `z ∈ B(0, 1) \ {0}`. -/
theorem perturbationDet_halfLineJacobiℂ_finiteRange_eq_det
    {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤} {N : ℕ}
    (hfin : ∀ m, N ≤ m → a m = 1 ∧ b m = 0 ∧ c m = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    {u : ℕ → ℂ} (hu_ge : ∀ k, N ≤ k → u k = z ^ k)
    (hu_lt : ∀ k, k < N → u k = (Complex.zhukovsky z - b k) * u (k + 1) - a k * c k * u (k + 2)) :
    perturbationDetDisk a b c z = u 0 := by
  let J₀ := halfLineJacobiℂ 1 0 1; let R₀ := -_root_.resolvent J₀ (Complex.zhukovsky z)
  let V := halfLineJacobiℂ a b c - J₀
  let W := Submodule.span ℂ ((halfLineBasis : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) '' (Finset.range (N + 1)))
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Finset.range (N + 1)).finite_toSet.image halfLineBasis)
  have hV_eq : V = halfLineJacobiℂ (a - 1) b (c - 1) := by
    dsimp [V]; rw [halfLineJacobiℂ_sub, sub_zero]
  have hV_supp (ψ : lp (fun _ : ℕ ↦ ℂ) 2) {m : ℕ} (hm : N < m) : V ψ m = 0 := by
    rw [hV_eq]; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm)
    rw [hk, show N.succ + k = (N + k) + 1 by omega, halfLineJacobiℂ_apply_succ, lp.coeFn_sub,
      Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply]
    have h1 := hfin (N + k + 1) (by omega); have h2 := hfin (N + k) (by omega)
    simp [h1.2.1, h1.2.2, h2.1]
  have hrange : LinearMap.range (V ∘L R₀).toLinearMap ≤ W := by
    rintro _ ⟨ψ, rfl⟩; let φ := (V ∘L R₀) ψ
    have heq : φ = ∑ m ∈ Finset.range (N + 1), φ m • halfLineBasis m := by
      ext k; rw [lp.coeFn_sum, Finset.sum_apply]
      simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, halfLineBasis_apply, lp.coeFn_single]
      by_cases hk : k < N + 1
      · rw [Finset.sum_eq_single k (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_range.2 hk) h), Pi.single_eq_same, mul_one]
      · rw [show φ k = 0 from hV_supp (R₀ ψ) (by omega), Finset.sum_eq_zero fun x hx ↦ by
          have : x ≠ k := fun h ↦ hk (h ▸ Finset.mem_range.mp hx); simp [this]]
    rw [coe_coe, show (V ∘L R₀) ψ = φ from rfl, heq]
    exact Submodule.sum_mem W fun m hm ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨m, hm, rfl⟩)
  have hdet_eq : perturbationDetDisk a b c z =
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + Matrix.of fun i j : Fin (N + 1) ↦
        (V (R₀ (halfLineBasis j.1))) i.1).det := by
    rw [perturbationDetDisk_def, perturbationDet_def, ContinuousLinearMap.perturbationDet_def,
      show -((halfLineJacobiℂ a b c - J₀) ∘L _root_.resolvent J₀ (Complex.zhukovsky z)) =
        V ∘L R₀ by ext x; simp [V, R₀], fredholmDet_eq_det_restrict hrange]
    let v : Fin (N + 1) → W := fun i ↦
      ⟨halfLineBasis i.1, Submodule.subset_span ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩⟩
    have hv_orth : Orthonormal ℂ v :=
      ⟨fun i ↦ by simpa [v] using halfLineBasis.orthonormal.1 i.1,
        fun i j hij ↦ by simpa [v] using halfLineBasis.orthonormal.2 (Fin.val_ne_of_ne hij)⟩
    have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := fun ⟨x, hx⟩ _ ↦
      Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : W) ∈ Submodule.span ℂ (Set.range v))
        (by rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx
    let bW : OrthonormalBasis (Fin (N + 1)) ℂ W := OrthonormalBasis.mk hv_orth hv_span
    rw [← LinearMap.det_toMatrix bW.toBasis]; congr 1; ext i j
    rw [LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply, bW.repr_apply_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    have hbi : (bW i : lp (fun _ : ℕ ↦ ℂ) 2) = halfLineBasis i.1 := by simp [bW, v]
    have hbj : (bW j : lp (fun _ : ℕ ↦ ℂ) 2) = halfLineBasis j.1 := by simp [bW, v]
    change ⟪bW i, ⟨(bW j : lp (fun _ : ℕ ↦ ℂ) 2) + V (R₀ (bW j : lp (fun _ : ℕ ↦ ℂ) 2)), _⟩⟫_ℂ = _
    rw [Submodule.coe_inner, inner_add_right, hbi, hbj, halfLineBasis_apply i.1,
      lp.inner_single_left, lp.inner_single_left]; simp only [RCLike.inner_apply, map_one, mul_one]
    congr 1; by_cases hij : i = j
    · subst hij; simp [halfLineBasis_apply, lp.single_apply]
    · simp [hij, Fin.val_ne_of_ne hij, halfLineBasis_apply, lp.single_apply]
  let Tmat (α β γ : lp (fun _ : ℕ ↦ ℂ) ⊤) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.of fun i j ↦ if j = i then
      (if i.1 = N then Complex.zhukovsky z - β N - γ N * z else Complex.zhukovsky z - β i.1)
    else if j.1 = i.1 + 1 then -γ i.1 else if i.1 = j.1 + 1 then -α j.1 else 0
  let Rmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.of fun i j ↦ freeResolventMatrix z i.1 j.1
  have hR_tail (j : Fin (N + 1)) :
      freeResolventMatrix z (N + 1) j.1 = z * freeResolventMatrix z N j.1 := by
    have hjN : j.1 ≤ N := Nat.lt_succ_iff.mp j.2
    rw [freeResolventMatrix_def, freeResolventMatrix_def, min_eq_right (Nat.le_succ_of_le hjN),
      min_eq_right hjN, show Int.natAbs (((N + 1 : ℕ) : ℤ) - (j.1 : ℤ)) + 1 = (N - j.1 + 1) + 1 by
        omega, show Int.natAbs ((N : ℕ) - (j.1 : ℤ)) + 1 = N - j.1 + 1 by omega, pow_succ']; ring
  have hJ_at (α β γ : lp (fun _ : ℕ ↦ ℂ) ⊤) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (p : ℕ) :
      halfLineJacobiℂ α β γ ψ p = if p = 0 then γ 0 * ψ 1 + β 0 * ψ 0
        else γ p * ψ (p + 1) + β p * ψ p + α (p - 1) * ψ (p - 1) := by
    rcases p with _ | q <;> simp [halfLineJacobiℂ_apply_zero, halfLineJacobiℂ_apply_succ]
  have hmul_T (α β γ : lp (fun _ : ℕ ↦ ℂ) ⊤) (i j : Fin (N + 1)) :
      (Tmat α β γ * Rmat) i j = -((halfLineJacobiℂ α β γ - Complex.zhukovsky z •
        (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) (R₀ (halfLineBasis j.1))) i.1 := by
    let r : ℕ → ℂ := fun m ↦ R₀ (halfLineBasis j.1) m
    have hR_entry (m : Fin (N + 1)) : Rmat m j = r m.1 :=
      (neg_resolvent_free_single_apply hz j.1 m.1).symm
    have huniq (k : Fin (N + 1)) : Tmat α β γ i k * Rmat k j =
        (if k = i then (if i.1 = N then Complex.zhukovsky z - β N - γ N * z
          else Complex.zhukovsky z - β i.1) * r i.1 else 0) +
        (if k.1 = i.1 + 1 then -γ i.1 * r (i.1 + 1) else 0) +
        (if i.1 = k.1 + 1 then -α (i.1 - 1) * r (i.1 - 1) else 0) := by
      dsimp only [Tmat, Matrix.of_apply]; by_cases hki : k = i
      · subst hki; have hne : k.1 ≠ k.1 + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
        simp only [↓reduceIte, hne, hR_entry]; ring
      · by_cases hk1 : k.1 = i.1 + 1
        · have h2 : i.1 ≠ k.1 + 1 := by omega
          simp only [hki, h2, ↓reduceIte]; simp only [hk1, ↓reduceIte, hR_entry]; ring
        · by_cases hi1 : i.1 = k.1 + 1
          · rw [show i.1 - 1 = k.1 by omega]
            simp only [hki, hk1, ↓reduceIte]; simp only [hi1, ↓reduceIte, hR_entry]; ring
          · simp only [hki, hk1, hi1, ↓reduceIte]; ring
    have hsum2 : (∑ k : Fin (N + 1), if k.1 = i.1 + 1 then -γ i.1 * r (i.1 + 1) else 0) =
        if i.1 < N then -γ i.1 * r (i.1 + 1) else 0 := by
      split_ifs with hiN
      · rw [Finset.sum_eq_single ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩
          (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne)
          (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := k.2; omega
    have hsum3 : (∑ k : Fin (N + 1), if i.1 = k.1 + 1 then -α (i.1 - 1) * r (i.1 - 1) else 0) =
        if i.1 = 0 then 0 else -α (i.1 - 1) * r (i.1 - 1) := by
      split_ifs with hi0
      · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      · rw [Finset.sum_eq_single ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩
          (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hne)
          (fun h ↦ absurd (Finset.mem_univ _) h),
          ite_eq_left_iff.mpr fun h ↦ absurd (show i.1 = i.1 - 1 + 1 by omega) h]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ ↦ huniq k, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i),
      hsum2, hsum3]
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, neg_sub]
    have hJ_r := hJ_at α β γ (R₀ (halfLineBasis j.1)) i.1
    change halfLineJacobiℂ α β γ (R₀ (halfLineBasis j.1)) i.1 = if i.1 = 0 then γ 0 * r 1 +
      β 0 * r 0 else γ i.1 * r (i.1 + 1) + β i.1 * r i.1 + α (i.1 - 1) * r (i.1 - 1) at hJ_r
    have htail_r : r (N + 1) = z * r N := by
      dsimp only [r, R₀, J₀]; simp only [neg_apply]
      rw [neg_resolvent_free_single_apply hz j.1 (N + 1), neg_resolvent_free_single_apply hz j.1 N]
      exact hR_tail j
    rw [hJ_r]; change _ = Complex.zhukovsky z * r i.1 - _
    by_cases hi0 : i.1 = 0 <;> by_cases hiN : i.1 < N
    · have h0N : (0 : ℕ) ≠ N := by omega
      have h0lt : (0 : ℕ) < N := by omega
      simp only [hi0, h0N, h0lt, ↓reduceIte]; ring
    · have hN0 : N = 0 := by have := i.2; omega
      have hr1 : r 1 = z * r 0 := by simpa [hN0] using htail_r
      simp only [hi0, hN0, lt_irrefl 0, ↓reduceIte, hr1]; ring
    · simp only [hiN.ne, hiN, hi0, ↓reduceIte]; ring
    · have hi_eq_N : i.1 = N := by have := i.2; omega
      have hN0 : N ≠ 0 := hi_eq_N ▸ hi0
      simp only [hi_eq_N, lt_irrefl N, hN0, ↓reduceIte, htail_r]; ring
  have hT0_R : Tmat 1 0 1 * (-Rmat) = 1 := by
    ext i j; rw [Matrix.mul_neg, Matrix.neg_apply, hmul_T 1 0 1 i j, neg_neg, Matrix.one_apply]
    have hmul : (halfLineJacobiℂ 1 0 1 - Complex.zhukovsky z • (1 : _ →L[ℂ] _)) ∘L R₀ = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx := congrArg (fun T : _ →L[ℂ] _ ↦ T x)
        (Ring.mul_inverse_cancel _ (zhukovsky_mem_resolventSet_free hz))
      dsimp only [R₀]; simp only [mul_apply_eq_comp, comp_apply, sub_apply,
        ContinuousLinearMap.algebraMap_apply, smul_apply, one_apply_eq_self, neg_apply, map_neg]
        at hx ⊢; rwa [neg_sub]
    have hval := congrArg (fun T : _ →L[ℂ] _ ↦ T (halfLineBasis j.1)) hmul
    rw [comp_apply, one_apply_eq_self] at hval
    rw [hval, halfLineBasis_apply, lp.coeFn_single, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  have hT1_R : Tmat a b c * (-Rmat) =
      1 + Matrix.of fun i j : Fin (N + 1) ↦ (V (R₀ (halfLineBasis j.1))) i.1 := by
    ext i j; rw [Matrix.mul_neg, Matrix.neg_apply, hmul_T a b c i j, neg_neg,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    have h0 := congrArg (fun M : Matrix _ _ ℂ ↦ M i j) hT0_R
    rw [Matrix.mul_neg, Matrix.neg_apply, hmul_T 1 0 1 i j, neg_neg, Matrix.one_apply] at h0
    rw [show halfLineJacobiℂ a b c - Complex.zhukovsky z • (1 : _ →L[ℂ] _) =
        V + (halfLineJacobiℂ 1 0 1 - Complex.zhukovsky z • (1 : _ →L[ℂ] _)) from by
      dsimp [V]; abel, add_apply, lp.coeFn_add, Pi.add_apply, h0, add_comm]
  have hdet_mul : (Tmat a b c).det =
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + Matrix.of fun i j : Fin (N + 1) ↦
        (V (R₀ (halfLineBasis j.1))) i.1).det * (Tmat 1 0 1).det := by
    rw [← hT1_R, ← Matrix.det_mul, Matrix.mul_assoc, _root_.mul_eq_one_comm.mp hT0_R,
      Matrix.mul_one]
  have hT1_det : (Tmat a b c).det = z ^ (-(N + 1 : ℤ)) * u 0 :=
    tridiag_cofactor_det a b c hz.2 N (hfin N le_rfl).2.2 (hfin N le_rfl).2.1
      (hu_ge N le_rfl) (hu_ge (N + 1) (Nat.le_succ N)) hu_lt
  have hT0_det : (Tmat 1 0 1).det = z ^ (-(N + 1 : ℤ)) := by
    let u₀ : ℕ → ℂ := fun k ↦ z ^ k
    simpa [Tmat, u₀, lp.coeFn_zero, lp.infty_coeFn_one] using
      tridiag_cofactor_det (u := u₀) ((1 : lp (fun _ : ℕ ↦ ℂ) ⊤) : ℕ → ℂ)
        ((0 : lp (fun _ : ℕ ↦ ℂ) ⊤) : ℕ → ℂ) ((1 : lp (fun _ : ℕ ↦ ℂ) ⊤) : ℕ → ℂ)
        hz.2 N (by simp [lp.infty_coeFn_one]) (by simp) rfl rfl fun k _ ↦ by
      dsimp only [u₀]; rw [Complex.zhukovsky_apply, lp.coeFn_zero, lp.infty_coeFn_one,
        Pi.zero_apply, Pi.one_apply, sub_zero, one_mul, one_mul, pow_succ z (k + 1), pow_succ z k]
      linear_combination -z ^ k * (by rw [mul_inv_cancel₀ hz.2]; ring : z * z⁻¹ - 1 = 0)
  rw [← hdet_eq, hT1_det, hT0_det, mul_comm (z ^ (-(N + 1 : ℤ))) (u 0)] at hdet_mul
  exact mul_right_cancel₀ (zpow_ne_zero (-(N + 1 : ℤ)) hz.2) hdet_mul.symm

end JacobiOperator

end
