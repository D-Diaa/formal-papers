module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannResolvent

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Parabolic Homogeneous Neumann Evolution and Backward Dual Solver

Constructs exact strong parabolic homogeneous Neumann `L^p` solutions on `Ω × (0, T)` from the
shifted maximal-regularity resolvent (`exists_shifted_neumann_resolvent`) by exponential
unshifting, positive time rescaling by `κ > 0`, and constant-in-time initial-datum lifting,
together with the time-reversed backward strong `L^q` solver used for duality identification.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open PaperLib.PDE
open scoped ENNReal ContDiff

namespace TauCeti.PDE

section BochnerW1pOps

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private def smulRightOneL (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →L[ℝ] (ℝ →L[ℝ] X) :=
  ContinuousLinearMap.smulRightL ℝ ℝ X (ContinuousLinearMap.id ℝ ℝ)

private lemma norm_smulRightOneL_le (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ‖smulRightOneL X‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun r => ?_
  change ‖r • x‖ ≤ ‖x‖ * ‖r‖
  rw [norm_smul, mul_comm]

private lemma apply_one_smulRightOneL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) : (ContinuousLinearMap.apply ℝ X (1 : ℝ)) (smulRightOneL X x) = x := by
  change (1 : ℝ) • x = x
  rw [one_smul]

private lemma lineDeriv_one_eq_deriv {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    lineDeriv ℝ f t 1 = deriv f t :=
  hf.lineDeriv_eq_fderiv.trans fderiv_apply_one_eq_deriv

private lemma hasWeakFDerivOn_of_hasWeakLineDerivOn_one {T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {u d : ℝ → X}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ u d 1) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ u
      (fun t => smulRightOneL X (d t)) := by
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v => ?_
  have hdv : LocallyIntegrableOn (fun t => smulRightOneL X (d t) v) (Ioo (0 : ℝ) T) volume :=
    h.locallyIntegrableOn_deriv.smul v
  refine (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn hdv).2 fun φ hφ hφc hφs => ?_
  have h1 := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv).1 h φ hφ hφc hφs
  have hline : ∀ t, lineDeriv ℝ φ t v • u t = v • (lineDeriv ℝ φ t 1 • u t) :=
    fun t => by
      have hd := hφ.differentiable (by simp) t
      rw [hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
      have hv : fderiv ℝ φ t v = v * fderiv ℝ φ t 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul (fderiv ℝ φ t) v (1 : ℝ)
      rw [hv, mul_smul]
  have hrhs : ∀ t, φ t • smulRightOneL X (d t) v = v • (φ t • d t) := fun t => by
    change φ t • (v • d t) = v • (φ t • d t)
    rw [smul_comm]
  simp_rw [hline, hrhs, integral_smul, h1, smul_neg]

private def bochnerW1pOfLineDeriv {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u d : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ u d 1) :
    BochnerW1p T p X :=
  bochnerW1pMk u ((smulRightOneL X).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) d) (by
    have hf := hasWeakFDerivOn_of_hasWeakLineDerivOn_one h
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v =>
      (TauCeti.hasWeakFDerivOn_iff.1 hf v).congr_ae_deriv ?_
    filter_upwards [(smulRightOneL X).coeFn_compLpL d] with t ht
    rw [ht])

private lemma bochnerW1pValue_ofLineDeriv {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u d : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ u d 1) :
    bochnerW1pValue (bochnerW1pOfLineDeriv u d h) = u :=
  bochnerW1pValue_mk u _ _

private lemma bochnerW1pDeriv_ofLineDeriv {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u d : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ u d 1) :
    bochnerW1pDeriv (bochnerW1pOfLineDeriv u d h) = d := by
  rw [bochnerW1pOfLineDeriv, bochnerW1pDeriv_mk]
  refine Lp.ext ?_
  filter_upwards [(ContinuousLinearMap.apply ℝ X (1 : ℝ)).coeFn_compLpL
      ((smulRightOneL X).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) d),
    (smulRightOneL X).coeFn_compLpL d] with t h1 h2
  rw [h1, h2, apply_one_smulRightOneL]

private lemma norm_bochnerW1pOfLineDeriv_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u d : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ u d 1) :
    ‖bochnerW1pOfLineDeriv u d h‖ ≤ ‖u‖ + ‖d‖ := by
  dsimp only [bochnerW1pOfLineDeriv]
  have h2 :
      ‖(smulRightOneL X).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) d‖ ≤ ‖d‖ := by
    have hn : ‖(smulRightOneL X).compLpL p (volume.restrict (Ioo (0 : ℝ) T))‖ ≤
        ‖smulRightOneL X‖ :=
      ContinuousLinearMap.norm_compLpL_le _
    have hle := ((smulRightOneL X).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).le_opNorm d
    exact hle.trans ((mul_le_mul_of_nonneg_right (hn.trans (norm_smulRightOneL_le X))
      (norm_nonneg d)).trans_eq (one_mul _))
  exact (norm_bochnerW1pMk_le _ _ _).trans (add_le_add le_rfl h2)

/-- Lebesgue measure restricted to `(0, T)` is finite. -/
lemma isFiniteMeasure_Ioo_zero (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Constant-in-time Bochner `W^{1,p}(0, T; X)` trajectory `t ↦ x₀`. -/
def bochnerW1pConst (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x₀ : X) :
    BochnerW1p T p X :=
  have := isFiniteMeasure_Ioo_zero T
  bochnerW1pOfLineDeriv (Lp.const p (volume.restrict (Ioo (0 : ℝ) T)) x₀) 0 (by
    exact ((TauCeti.hasWeakLineDerivOn_const x₀).congr_ae
      (Lp.coeFn_const p (volume.restrict (Ioo (0 : ℝ) T)) x₀).symm).congr_ae_deriv
      (Lp.coeFn_zero X p (volume.restrict (Ioo (0 : ℝ) T))).symm)

@[simp]
theorem bochnerW1pValue_const (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T))] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x₀ : X) :
    bochnerW1pValue (bochnerW1pConst T p x₀) =
      Lp.const p (volume.restrict (Ioo (0 : ℝ) T)) x₀ := by
  dsimp only [bochnerW1pConst]
  exact bochnerW1pValue_ofLineDeriv _ _ _

@[simp]
theorem bochnerW1pDeriv_const (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x₀ : X) :
    bochnerW1pDeriv (bochnerW1pConst T p x₀) = 0 := by
  dsimp only [bochnerW1pConst]
  exact bochnerW1pDeriv_ofLineDeriv _ _ _

theorem bochnerW1pHasTraceZero_const {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x₀ : X) :
    bochnerW1pHasTraceZero (bochnerW1pConst T p x₀) x₀ := by
  have := isFiniteMeasure_Ioo_zero T
  refine bochnerW1pHasTraceZero_iff.2 ⟨hT, fun _ => x₀, continuousOn_const, ?_, rfl⟩
  rw [bochnerW1pValue_const]
  exact Lp.coeFn_const p (volume.restrict (Ioo (0 : ℝ) T)) x₀

private lemma norm_lp_const_Ioo_le {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    [IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T))] {X : Type*}
    [NormedAddCommGroup X] (x₀ : X) :
    ‖Lp.const p (volume.restrict (Ioo (0 : ℝ) T)) x₀‖ ≤
      T ^ (1 / p.toReal) * ‖x₀‖ := by
  have hreal : (volume.restrict (Ioo (0 : ℝ) T)).real Set.univ = T := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le]
  simpa only [hreal, mul_comm] using
    Lp.norm_const_le p (volume.restrict (Ioo (0 : ℝ) T)) x₀

theorem norm_bochnerW1pConst_le {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x₀ : X) :
    ‖bochnerW1pConst T p x₀‖ ≤ T ^ (1 / p.toReal) * ‖x₀‖ := by
  have := isFiniteMeasure_Ioo_zero T
  dsimp only [bochnerW1pConst]
  refine (norm_bochnerW1pOfLineDeriv_le _ _ _).trans ?_
  rw [norm_zero, add_zero]
  exact norm_lp_const_Ioo_le hT x₀

private lemma eLpNorm_smul_exp_Ioo_le {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℝ → X} (hu : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) T))) :
    eLpNorm (fun t => Real.exp (lam * t) • u t) p (volume.restrict (Ioo (0 : ℝ) T)) ≤
      ENNReal.ofReal (Real.exp (|lam| * max T 0)) *
        eLpNorm u p (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hmeas : AEStronglyMeasurable (fun t => Real.exp (lam * t) • u t)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (by fun_prop : Continuous fun t => Real.exp (lam * t)).aestronglyMeasurable.smul hu
  have hbd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖Real.exp (lam * t) • u t‖ ≤ Real.exp (|lam| * max T 0) * ‖u t‖ := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self lam) ht.1.le).trans
      (mul_le_mul_of_nonneg_left (ht.2.le.trans (le_max_left T 0)) (abs_nonneg lam))
  refine (eLpNorm_mono_ae_real hmeas hbd).trans_eq ?_
  change eLpNorm (Real.exp (|lam| * max T 0) • fun t => ‖u t‖) p _ = _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.exp_pos _).le, eLpNorm_norm]
  exact hu

private lemma memLp_smul_exp_Ioo {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℝ → X} (hu : MemLp u p (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp (fun t => Real.exp (lam * t) • u t) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  (eLpNorm_smul_exp_Ioo_le lam hu.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)

private lemma norm_toLp_smul_exp_Ioo_le {T : ℝ} (lam : ℝ) {p : ℝ≥0∞}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : Lp X p (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖(memLp_smul_exp_Ioo lam (Lp.memLp u)).toLp (fun t => Real.exp (lam * t) • u t)‖ ≤
      Real.exp (|lam| * max T 0) * ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hle := eLpNorm_smul_exp_Ioo_le (p := p) lam (Lp.aestronglyMeasurable u)
  have hne : eLpNorm (u : ℝ → X) p (volume.restrict (Ioo (0 : ℝ) T)) ≠ ⊤ :=
    (Lp.memLp u).eLpNorm_ne_top
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma hasWeakLineDerivOn_smul_exp {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => Real.exp (lam * t) • bochnerW1pValue U t)
      (fun t => Real.exp (lam * t) • (lam • bochnerW1pValue U t + bochnerW1pDeriv U t)) 1 := by
  have := isFiniteMeasure_Ioo_zero T
  have hu_int : IntegrableOn (fun t => Real.exp (lam * t) • bochnerW1pValue U t)
      (Ioo 0 T) volume :=
    (memLp_smul_exp_Ioo lam (Lp.memLp (bochnerW1pValue U))).integrable Fact.out
  have hd_int : IntegrableOn
      (fun t => Real.exp (lam * t) • (lam • bochnerW1pValue U t + bochnerW1pDeriv U t))
      (Ioo 0 T) volume := by
    have hsum : MemLp (fun t => lam • bochnerW1pValue U t + bochnerW1pDeriv U t) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      ((Lp.memLp (bochnerW1pValue U)).const_smul lam).add (Lp.memLp (bochnerW1pDeriv U))
    exact (memLp_smul_exp_Ioo lam hsum).integrable Fact.out
  refine (TauCeti.hasWeakLineDerivOn_iff hu_int.locallyIntegrableOn
    hd_int.locallyIntegrableOn).2 fun φ hφ hφc hφs => ?_
  let ψ : ℝ → ℝ := fun t => Real.exp (lam * t) * φ t
  have hψ_sm : ContDiff ℝ ∞ ψ := ((contDiff_const.mul contDiff_id).exp).mul hφ
  have hψ_cpt : HasCompactSupport ψ := hφc.mul_left
  have hψ_supp : tsupport ψ ⊆ Ioo (0 : ℝ) T :=
    (tsupport_mul_subset_right (f := fun t => Real.exp (lam * t)) (g := φ)).trans hφs
  have hU := (TauCeti.hasWeakLineDerivOn_iff
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn_deriv).1
    (hasWeakLineDerivOn_bochnerW1p U) ψ hψ_sm hψ_cpt hψ_supp
  have hderiv_ψ : ∀ t, lineDeriv ℝ ψ t 1 =
      Real.exp (lam * t) * lineDeriv ℝ φ t 1 + lam * Real.exp (lam * t) * φ t := fun t => by
    have hd1 : HasDerivAt (fun s => Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa only [id_eq, mul_comm, mul_one] using ((hasDerivAt_id t).const_mul lam).exp
    have hd2 : HasDerivAt φ (deriv φ t) t := (hφ.differentiable (by simp) t).hasDerivAt
    have hdψ : HasDerivAt ψ
        (lam * Real.exp (lam * t) * φ t + Real.exp (lam * t) * deriv φ t) t :=
      hd1.mul hd2
    rw [lineDeriv_one_eq_deriv (hψ_sm.differentiable (by simp) t),
      lineDeriv_one_eq_deriv (hφ.differentiable (by simp) t), hdψ.deriv]
    ring
  have hterm1_int : Integrable
      (fun t => (Real.exp (lam * t) * lineDeriv ℝ φ t 1) • bochnerW1pValue U t) volume := by
    have hsupp : Function.support
        (fun t => (Real.exp (lam * t) * lineDeriv ℝ φ t 1) • bochnerW1pValue U t) ⊆
        tsupport φ := fun t ht => by
      by_contra hnot
      have h0 : lineDeriv ℝ φ t 1 = 0 := by
        rw [lineDeriv_one_eq_deriv (hφ.differentiable (by simp) t)]
        exact Function.notMem_support.1 fun hs => hnot (support_deriv_subset hs)
      exact ht (by simp [h0])
    have hloc : LocallyIntegrableOn
        (fun t => (Real.exp (lam * t) * lineDeriv ℝ φ t 1) • bochnerW1pValue U t)
        (Ioo 0 T) volume := by
      refine (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn.continuousOn_smul
        isOpen_Ioo.isLocallyClosed ?_
      have hcont : Continuous (fun t => Real.exp (lam * t) * deriv φ t) := by
        have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
        exact (by fun_prop : Continuous fun t => Real.exp (lam * t)).mul
          (hφ1.continuous_deriv le_rfl)
      exact (hcont.congr fun t => by
        rw [lineDeriv_one_eq_deriv (hφ.differentiable (by simp) t)]).continuousOn
    exact (integrableOn_iff_integrable_of_support_subset hsupp).1
      (hloc.integrableOn_compact_subset hφs hφc)
  have hterm2_int : Integrable
      (fun t => (lam * Real.exp (lam * t) * φ t) • bochnerW1pValue U t) volume := by
    have hsupp : Function.support
        (fun t => (lam * Real.exp (lam * t) * φ t) • bochnerW1pValue U t) ⊆ tsupport φ :=
      fun t ht => by
        by_contra hnot
        exact ht (by simp [image_eq_zero_of_notMem_tsupport hnot])
    have hloc : LocallyIntegrableOn
        (fun t => (lam * Real.exp (lam * t) * φ t) • bochnerW1pValue U t) (Ioo 0 T) volume :=
      (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn.continuousOn_smul
        isOpen_Ioo.isLocallyClosed
        ((continuous_const.mul (by fun_prop : Continuous fun t => Real.exp (lam * t))).mul
          hφ.continuous).continuousOn
    exact (integrableOn_iff_integrable_of_support_subset hsupp).1
      (hloc.integrableOn_compact_subset hφs hφc)
  have hterm3_int : Integrable
      (fun t => (Real.exp (lam * t) * φ t) • bochnerW1pDeriv U t) volume := by
    have hsupp : Function.support
        (fun t => (Real.exp (lam * t) * φ t) • bochnerW1pDeriv U t) ⊆ tsupport φ :=
      fun t ht => by
        by_contra hnot
        exact ht (by simp [image_eq_zero_of_notMem_tsupport hnot])
    have hloc : LocallyIntegrableOn
        (fun t => (Real.exp (lam * t) * φ t) • bochnerW1pDeriv U t) (Ioo 0 T) volume :=
      (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn_deriv.continuousOn_smul
        isOpen_Ioo.isLocallyClosed
        ((by fun_prop : Continuous fun t => Real.exp (lam * t)).mul hφ.continuous).continuousOn
    exact (integrableOn_iff_integrable_of_support_subset hsupp).1
      (hloc.integrableOn_compact_subset hφs hφc)
  have hsplit : ∫ t, lineDeriv ℝ ψ t 1 • bochnerW1pValue U t =
      (∫ t, (Real.exp (lam * t) * lineDeriv ℝ φ t 1) • bochnerW1pValue U t) +
        ∫ t, (lam * Real.exp (lam * t) * φ t) • bochnerW1pValue U t := by
    rw [← integral_add hterm1_int hterm2_int]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [hderiv_ψ, add_smul]
  have hrhs_eq : ∫ t, φ t • (Real.exp (lam * t) •
        (lam • bochnerW1pValue U t + bochnerW1pDeriv U t)) =
      (∫ t, (lam * Real.exp (lam * t) * φ t) • bochnerW1pValue U t) +
        ∫ t, (Real.exp (lam * t) * φ t) • bochnerW1pDeriv U t := by
    rw [← integral_add hterm2_int hterm3_int]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hlhs_eq : ∫ t, lineDeriv ℝ φ t 1 • (Real.exp (lam * t) • bochnerW1pValue U t) =
      ∫ t, (Real.exp (lam * t) * lineDeriv ℝ φ t 1) • bochnerW1pValue U t :=
    integral_congr_ae (.of_forall fun t => by dsimp only; rw [smul_smul, mul_comm])
  rw [hlhs_eq, hrhs_eq]
  have hU' : (∫ t, (Real.exp (lam * t) * lineDeriv ℝ φ t 1) • bochnerW1pValue U t) +
      (∫ t, (lam * Real.exp (lam * t) * φ t) • bochnerW1pValue U t) =
      -∫ t, (Real.exp (lam * t) * φ t) • bochnerW1pDeriv U t := hsplit.symm.trans hU
  rw [eq_sub_of_add_eq hU', neg_add, sub_eq_add_neg, add_comm]

/-- Exponentially weighted Bochner trajectory `t ↦ exp (lam * t) • U t` in
`W^{1,p}(0, T; X)`. -/
def bochnerW1pSmulExp {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    BochnerW1p T p X :=
  let u := (memLp_smul_exp_Ioo lam (Lp.memLp (bochnerW1pValue U))).toLp
    (fun t => Real.exp (lam * t) • bochnerW1pValue U t)
  let hsum : MemLp (fun t => lam • bochnerW1pValue U t + bochnerW1pDeriv U t) p
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((Lp.memLp (bochnerW1pValue U)).const_smul lam).add (Lp.memLp (bochnerW1pDeriv U))
  let d := (memLp_smul_exp_Ioo lam hsum).toLp
    (fun t => Real.exp (lam * t) • (lam • bochnerW1pValue U t + bochnerW1pDeriv U t))
  bochnerW1pOfLineDeriv u d (by
    exact ((hasWeakLineDerivOn_smul_exp lam U).congr_ae
      (memLp_smul_exp_Ioo lam (Lp.memLp (bochnerW1pValue U))).coeFn_toLp.symm).congr_ae_deriv
      (memLp_smul_exp_Ioo lam hsum).coeFn_toLp.symm)

theorem bochnerW1pValue_smulExp_ae {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) :
    (bochnerW1pValue (bochnerW1pSmulExp lam U) : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => Real.exp (lam * t) • bochnerW1pValue U t := by
  dsimp only [bochnerW1pSmulExp]
  rw [bochnerW1pValue_ofLineDeriv]
  exact (memLp_smul_exp_Ioo lam (Lp.memLp (bochnerW1pValue U))).coeFn_toLp

theorem bochnerW1pDeriv_smulExp_ae {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) :
    (bochnerW1pDeriv (bochnerW1pSmulExp lam U) : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => Real.exp (lam * t) • (lam • bochnerW1pValue U t + bochnerW1pDeriv U t) := by
  dsimp only [bochnerW1pSmulExp]
  rw [bochnerW1pDeriv_ofLineDeriv]
  exact (memLp_smul_exp_Ioo lam (((Lp.memLp (bochnerW1pValue U)).const_smul lam).add
    (Lp.memLp (bochnerW1pDeriv U)))).coeFn_toLp

theorem bochnerW1pHasTraceZero_smulExp {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : BochnerW1p T p X} {x₀ : X} (htr : bochnerW1pHasTraceZero U x₀) :
    bochnerW1pHasTraceZero (bochnerW1pSmulExp lam U) x₀ := by
  rcases bochnerW1pHasTraceZero_iff.1 htr with ⟨hT, v, hvc, hvae, hv0⟩
  refine bochnerW1pHasTraceZero_iff.2 ⟨hT, fun t => Real.exp (lam * t) • v t,
    (by fun_prop : Continuous fun t => Real.exp (lam * t)).continuousOn.smul hvc, ?_, ?_⟩
  · filter_upwards [bochnerW1pValue_smulExp_ae lam U, hvae] with t h1 h2
    rw [h1, h2]
  · simp [hv0]

theorem norm_bochnerW1pSmulExp_le {T : ℝ} (lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) :
    ‖bochnerW1pSmulExp lam U‖ ≤ Real.exp (|lam| * max T 0) * (|lam| + 2) * ‖U‖ := by
  let hsum : MemLp (fun t => lam • bochnerW1pValue U t + bochnerW1pDeriv U t) p
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((Lp.memLp (bochnerW1pValue U)).const_smul lam).add (Lp.memLp (bochnerW1pDeriv U))
  have hu : ‖(memLp_smul_exp_Ioo lam (Lp.memLp (bochnerW1pValue U))).toLp
      (fun t => Real.exp (lam * t) • bochnerW1pValue U t)‖ ≤
      Real.exp (|lam| * max T 0) * ‖U‖ :=
    (norm_toLp_smul_exp_Ioo_le lam (bochnerW1pValue U)).trans
      (mul_le_mul_of_nonneg_left (norm_bochnerW1pValue_le U) (Real.exp_pos _).le)
  have hd : ‖(memLp_smul_exp_Ioo lam hsum).toLp
      (fun t => Real.exp (lam * t) • (lam • bochnerW1pValue U t + bochnerW1pDeriv U t))‖ ≤
      Real.exp (|lam| * max T 0) * ((|lam| + 1) * ‖U‖) := by
    let S := lam • bochnerW1pValue U + bochnerW1pDeriv U
    have heq : (memLp_smul_exp_Ioo lam hsum).toLp
          (fun t => Real.exp (lam * t) • (lam • bochnerW1pValue U t + bochnerW1pDeriv U t)) =
        (memLp_smul_exp_Ioo lam (Lp.memLp S)).toLp
          (fun t => Real.exp (lam * t) • S t) := by
      refine Lp.ext ?_
      filter_upwards [(memLp_smul_exp_Ioo lam hsum).coeFn_toLp,
        (memLp_smul_exp_Ioo lam (Lp.memLp S)).coeFn_toLp,
        Lp.coeFn_add (lam • bochnerW1pValue U) (bochnerW1pDeriv U),
        Lp.coeFn_smul lam (bochnerW1pValue U)] with t h1t h2t ha hs
      rw [h1t, h2t, ha, Pi.add_apply, hs, Pi.smul_apply]
    have hnorm_sum : ‖S‖ ≤ (|lam| + 1) * ‖U‖ := by
      calc ‖S‖
          ≤ ‖lam • bochnerW1pValue U‖ + ‖bochnerW1pDeriv U‖ := norm_add_le _ _
        _ = |lam| * ‖bochnerW1pValue U‖ + ‖bochnerW1pDeriv U‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |lam| * ‖U‖ + ‖U‖ := add_le_add
              (mul_le_mul_of_nonneg_left (norm_bochnerW1pValue_le U) (abs_nonneg _))
              (norm_bochnerW1pDeriv_le U)
        _ = (|lam| + 1) * ‖U‖ := by ring
    exact (le_of_eq (congrArg norm heq)).trans
      ((norm_toLp_smul_exp_Ioo_le lam S).trans
        (mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_pos _).le))
  dsimp only [bochnerW1pSmulExp]
  refine (norm_bochnerW1pOfLineDeriv_le _ _ _).trans ?_
  exact (add_le_add hu hd).trans_eq (by ring)

private lemma measure_map_mul_Ioo {T κ : ℝ} (hκ : 0 < κ) :
    Measure.map (fun t : ℝ => κ⁻¹ * t) (volume.restrict (Ioo (0 : ℝ) T)) =
      ENNReal.ofReal κ • volume.restrict (Ioo (0 : ℝ) (T / κ)) := by
  have hpre : (fun t : ℝ => κ⁻¹ * t) ⁻¹' Ioo (0 : ℝ) (T / κ) = Ioo (0 : ℝ) T := by
    ext t
    simp only [mem_preimage, mem_Ioo, lt_div_iff₀ hκ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith [inv_pos.2 hκ], ?_⟩
      have : κ⁻¹ * t * κ = t := by field_simp [hκ.ne']
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨mul_pos (inv_pos.2 hκ) h1, ?_⟩
      have : κ⁻¹ * t * κ = t := by field_simp [hκ.ne']
      linarith
  have hmap_vol : Measure.map (fun t : ℝ => κ⁻¹ * t) (volume : Measure ℝ) =
      ENNReal.ofReal κ • (volume : Measure ℝ) := by
    rw [Real.map_volume_mul_left (inv_ne_zero hκ.ne'), inv_inv, abs_of_pos hκ]
  have hemb : MeasurableEmbedding (fun t : ℝ => κ⁻¹ * t) :=
    (Homeomorph.mulLeft₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding
  rw [← hpre, ← Measure.restrict_map hemb.measurable measurableSet_Ioo, hmap_vol,
    Measure.restrict_smul]

private lemma memLp_comp_inv_mul_Ioo {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} {X : Type*}
    [NormedAddCommGroup X] {u : ℝ → X}
    (hu : MemLp u p (volume.restrict (Ioo (0 : ℝ) (T / κ)))) :
    MemLp (fun t => u (κ⁻¹ * t)) p (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hemb : MeasurableEmbedding (fun t : ℝ => κ⁻¹ * t) :=
    (Homeomorph.mulLeft₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding
  have hsm : MemLp u p (ENNReal.ofReal κ • volume.restrict (Ioo (0 : ℝ) (T / κ))) :=
    hu.smul_measure ENNReal.ofReal_ne_top
  rw [← measure_map_mul_Ioo hκ] at hsm
  exact (memLp_map_measure_iff hsm.aestronglyMeasurable hemb.measurable.aemeasurable).1 hsm

private lemma eLpNorm_comp_inv_mul_Ioo {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞}
    {X : Type*} [NormedAddCommGroup X] {u : ℝ → X}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) (T / κ)))) :
    eLpNorm (fun t => u (κ⁻¹ * t)) p (volume.restrict (Ioo (0 : ℝ) T)) =
      ENNReal.ofReal (κ ^ (1 / p.toReal)) *
        eLpNorm u p (volume.restrict (Ioo (0 : ℝ) (T / κ))) := by
  have hemb : MeasurableEmbedding (fun t : ℝ => κ⁻¹ * t) :=
    (Homeomorph.mulLeft₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding
  have h1 : AEStronglyMeasurable u
      (Measure.map (fun t : ℝ => κ⁻¹ * t) (volume.restrict (Ioo (0 : ℝ) T))) := by
    rw [measure_map_mul_Ioo hκ]
    exact hu.smul_measure _
  change eLpNorm (u ∘ fun t : ℝ => κ⁻¹ * t) p (volume.restrict (Ioo (0 : ℝ) T)) = _
  rw [← eLpNorm_map_measure h1 hemb.measurable.aemeasurable, measure_map_mul_Ioo hκ,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 hκ).ne', smul_eq_mul,
    one_div, ENNReal.toReal_inv, ← one_div, ENNReal.ofReal_rpow_of_pos hκ]

private lemma ae_comp_inv_mul_Ioo {T κ : ℝ} (hκ : 0 < κ) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (T / κ)), P s) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), P (κ⁻¹ * t) := by
  have hsm : ∀ᵐ s ∂(ENNReal.ofReal κ • volume.restrict (Ioo (0 : ℝ) (T / κ))), P s :=
    Measure.ae_smul_measure hP _
  rw [← measure_map_mul_Ioo hκ] at hsm
  exact ae_of_ae_map (measurable_const_mul κ⁻¹).aemeasurable hsm

private lemma hasWeakLineDerivOn_rescale {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p (T / κ) p X) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => bochnerW1pValue U (κ⁻¹ * t))
      (fun t => κ⁻¹ • bochnerW1pDeriv U (κ⁻¹ * t)) 1 := by
  have := isFiniteMeasure_Ioo_zero T
  have hu_int : IntegrableOn (fun t => bochnerW1pValue U (κ⁻¹ * t)) (Ioo 0 T) volume :=
    (memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pValue U))).integrable Fact.out
  have hd_int : IntegrableOn (fun t => κ⁻¹ • bochnerW1pDeriv U (κ⁻¹ * t))
      (Ioo 0 T) volume :=
    ((memLp_comp_inv_mul_Ioo hκ
      (Lp.memLp (bochnerW1pDeriv U))).const_smul κ⁻¹).integrable Fact.out
  refine (TauCeti.hasWeakLineDerivOn_iff hu_int.locallyIntegrableOn
    hd_int.locallyIntegrableOn).2 fun φ hφ hφc hφs => ?_
  let ψ : ℝ → ℝ := fun s => φ (κ * s)
  have hψ_sm : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.mul contDiff_id)
  have hψ_cpt : HasCompactSupport ψ :=
    hφc.comp_homeomorph (Homeomorph.mulLeft₀ κ hκ.ne')
  have hψ_supp : tsupport ψ ⊆ Ioo (0 : ℝ) (T / κ) := by
    intro s hs
    have hmem : κ * s ∈ tsupport φ := by
      have hhe := tsupport_comp_eq_preimage φ (Homeomorph.mulLeft₀ κ hκ.ne')
      exact (Set.ext_iff.mp hhe s).mp hs
    have hI := hφs hmem
    exact ⟨pos_of_mul_pos_right hI.1 hκ.le, (lt_div_iff₀ hκ).2 (by rw [mul_comm]; exact hI.2)⟩
  have hU := (TauCeti.hasWeakLineDerivOn_iff
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn_deriv).1
    (hasWeakLineDerivOn_bochnerW1p U) ψ hψ_sm hψ_cpt hψ_supp
  have hderiv_ψ : ∀ s, lineDeriv ℝ ψ s 1 = κ * lineDeriv ℝ φ (κ * s) 1 := fun s => by
    rw [lineDeriv_one_eq_deriv (hψ_sm.differentiable (by simp) s),
      lineDeriv_one_eq_deriv (hφ.differentiable (by simp) (κ * s))]
    have hd_mul : HasDerivAt (fun y : ℝ => κ * y) κ s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul κ
    have hd : HasDerivAt ψ (deriv φ (κ * s) * κ) s :=
      ((hφ.differentiable (by simp) (κ * s)).hasDerivAt).comp s hd_mul
    rw [hd.deriv, mul_comm]
  have hL : ∫ s, lineDeriv ℝ ψ s 1 • bochnerW1pValue U s =
      ∫ t, lineDeriv ℝ φ t 1 • bochnerW1pValue U (κ⁻¹ * t) := by
    have h1 : (fun s => lineDeriv ℝ ψ s 1 • bochnerW1pValue U s) =
        fun s => κ • (lineDeriv ℝ φ (κ * s) 1 •
          bochnerW1pValue U (κ⁻¹ * (κ * s))) := by
      ext s; rw [hderiv_ψ, mul_smul, inv_mul_cancel_left₀ hκ.ne']
    rw [h1, integral_smul, Measure.integral_comp_mul_left
      (fun t => lineDeriv ℝ φ t 1 • bochnerW1pValue U (κ⁻¹ * t)) κ,
      abs_of_pos (inv_pos.2 hκ), smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  have hR : ∫ s, ψ s • bochnerW1pDeriv U s =
      ∫ t, φ t • (κ⁻¹ • bochnerW1pDeriv U (κ⁻¹ * t)) := by
    have h1 : (fun s => ψ s • bochnerW1pDeriv U s) =
        fun s => φ (κ * s) • bochnerW1pDeriv U (κ⁻¹ * (κ * s)) := by
      ext s; rw [inv_mul_cancel_left₀ hκ.ne']
    rw [h1, Measure.integral_comp_mul_left
      (fun t => φ t • bochnerW1pDeriv U (κ⁻¹ * t)) κ, abs_of_pos (inv_pos.2 hκ), ← integral_smul]
    exact integral_congr_ae (.of_forall fun t => by dsimp only; rw [smul_comm])
  rw [← hL, ← hR]; exact hU

/-- Positively time-rescaled trajectory `t ↦ U (κ⁻¹ * t)` in `W^{1,p}(0, T; X)` from
`U ∈ W^{1,p}(0, T / κ; X)`. -/
def bochnerW1pRescale {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p (T / κ) p X) : BochnerW1p T p X :=
  let u := (memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pValue U))).toLp
    (fun t => bochnerW1pValue U (κ⁻¹ * t))
  let hd := (memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pDeriv U))).const_smul κ⁻¹
  let d := hd.toLp (fun t => κ⁻¹ • bochnerW1pDeriv U (κ⁻¹ * t))
  bochnerW1pOfLineDeriv u d (by
    exact ((hasWeakLineDerivOn_rescale hκ U).congr_ae
      (memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pValue U))).coeFn_toLp.symm).congr_ae_deriv
      hd.coeFn_toLp.symm)

theorem bochnerW1pValue_rescale_ae {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p (T / κ) p X) :
    (bochnerW1pValue (bochnerW1pRescale hκ U) : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => bochnerW1pValue U (κ⁻¹ * t) := by
  dsimp only [bochnerW1pRescale]
  rw [bochnerW1pValue_ofLineDeriv]
  exact (memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pValue U))).coeFn_toLp

theorem bochnerW1pDeriv_rescale_ae {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p (T / κ) p X) :
    (bochnerW1pDeriv (bochnerW1pRescale hκ U) : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => κ⁻¹ • bochnerW1pDeriv U (κ⁻¹ * t) := by
  dsimp only [bochnerW1pRescale]
  rw [bochnerW1pDeriv_ofLineDeriv]
  exact ((memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pDeriv U))).const_smul κ⁻¹).coeFn_toLp

theorem bochnerW1pHasTraceZero_rescale {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : BochnerW1p (T / κ) p X} {x₀ : X} (htr : bochnerW1pHasTraceZero U x₀) :
    bochnerW1pHasTraceZero (bochnerW1pRescale hκ U) x₀ := by
  rcases bochnerW1pHasTraceZero_iff.1 htr with ⟨_, v, hvc, hvae, hv0⟩
  have hmaps : MapsTo (fun t : ℝ => κ⁻¹ * t) (Icc 0 T) (Icc 0 (T / κ)) := fun t ht =>
    ⟨mul_nonneg (inv_nonneg.2 hκ.le) ht.1, by
      rw [le_div_iff₀ hκ, mul_comm, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
      exact ht.2⟩
  refine bochnerW1pHasTraceZero_iff.2 ⟨hT, fun t => v (κ⁻¹ * t),
    hvc.comp (continuous_const.mul continuous_id).continuousOn hmaps, ?_, ?_⟩
  · filter_upwards [bochnerW1pValue_rescale_ae hκ U, ae_comp_inv_mul_Ioo hκ hvae] with t h1 h2
    rw [h1, h2]
  · simp [hv0]

theorem norm_bochnerW1pRescale_le {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p (T / κ) p X) :
    ‖bochnerW1pRescale hκ U‖ ≤ κ ^ (1 / p.toReal) * (1 + κ⁻¹) * ‖U‖ := by
  have hu : ‖(memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pValue U))).toLp
      (fun t => bochnerW1pValue U (κ⁻¹ * t))‖ ≤ κ ^ (1 / p.toReal) * ‖U‖ := by
    rw [Lp.norm_toLp, eLpNorm_comp_inv_mul_Ioo hκ (Lp.aestronglyMeasurable _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hκ.le _), ← Lp.norm_def]
    exact mul_le_mul_of_nonneg_left (norm_bochnerW1pValue_le U) (Real.rpow_nonneg hκ.le _)
  have hd :
      ‖((memLp_comp_inv_mul_Ioo hκ (Lp.memLp (bochnerW1pDeriv U))).const_smul κ⁻¹).toLp
        (fun t => κ⁻¹ • bochnerW1pDeriv U (κ⁻¹ * t))‖ ≤
        κ ^ (1 / p.toReal) * κ⁻¹ * ‖U‖ := by
    rw [Lp.norm_toLp]
    change (eLpNorm (κ⁻¹ • fun t => bochnerW1pDeriv U (κ⁻¹ * t)) p _).toReal ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hκ.le),
      eLpNorm_comp_inv_mul_Ioo hκ (Lp.aestronglyMeasurable _),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hκ.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hκ.le _), ← Lp.norm_def]
    calc κ⁻¹ * (κ ^ (1 / p.toReal) * ‖bochnerW1pDeriv U‖)
        = κ ^ (1 / p.toReal) * κ⁻¹ * ‖bochnerW1pDeriv U‖ := by ring
      _ ≤ κ ^ (1 / p.toReal) * κ⁻¹ * ‖U‖ :=
          mul_le_mul_of_nonneg_left (norm_bochnerW1pDeriv_le U) (by positivity)
  dsimp only [bochnerW1pRescale]
  refine (norm_bochnerW1pOfLineDeriv_le _ _ _).trans ?_
  exact (add_le_add hu hd).trans_eq (by ring)

private lemma measurePreserving_sub_left_Ioo (T : ℝ) :
    MeasurePreserving (fun t : ℝ => T - t)
      (volume.restrict (Ioo (0 : ℝ) T)) (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hpre : (fun t : ℝ => T - t) ⁻¹' Ioo (0 : ℝ) T = Ioo (0 : ℝ) T := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  simpa only [hpre] using
    (Measure.measurePreserving_sub_left volume T).restrict_preimage_emb
      (Homeomorph.subLeft T).measurableEmbedding (Ioo (0 : ℝ) T)

private lemma hasWeakLineDerivOn_reverse {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => bochnerW1pValue U (T - t)) (fun t => -bochnerW1pDeriv U (T - t)) 1 := by
  have := isFiniteMeasure_Ioo_zero T
  have hmp := measurePreserving_sub_left_Ioo T
  have hu_int : IntegrableOn (fun t => bochnerW1pValue U (T - t)) (Ioo 0 T) volume :=
    ((Lp.memLp (bochnerW1pValue U)).comp_measurePreserving hmp).integrable Fact.out
  have hd_int : IntegrableOn (fun t => -bochnerW1pDeriv U (T - t)) (Ioo 0 T) volume :=
    ((Lp.memLp (bochnerW1pDeriv U)).comp_measurePreserving hmp).neg.integrable Fact.out
  refine (TauCeti.hasWeakLineDerivOn_iff hu_int.locallyIntegrableOn
    hd_int.locallyIntegrableOn).2 fun φ hφ hφc hφs => ?_
  let ψ : ℝ → ℝ := fun s => φ (T - s)
  have hψ_sm : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψ_cpt : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subLeft T)
  have hψ_supp : tsupport ψ ⊆ Ioo (0 : ℝ) T := by
    intro s hs
    have hmem : T - s ∈ tsupport φ := by
      have hhe := tsupport_comp_eq_preimage φ (Homeomorph.subLeft T)
      exact (Set.ext_iff.mp hhe s).mp hs
    have hI := hφs hmem
    exact ⟨by linarith [hI.2], by linarith [hI.1]⟩
  have hU := (TauCeti.hasWeakLineDerivOn_iff
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn_deriv).1
    (hasWeakLineDerivOn_bochnerW1p U) ψ hψ_sm hψ_cpt hψ_supp
  have hderiv_ψ : ∀ s, lineDeriv ℝ ψ s 1 = -lineDeriv ℝ φ (T - s) 1 := fun s => by
    rw [lineDeriv_one_eq_deriv (hψ_sm.differentiable (by simp) s),
      lineDeriv_one_eq_deriv (hφ.differentiable (by simp) (T - s))]
    have hd_sub : HasDerivAt (fun x : ℝ => T - x) (-1) s := (hasDerivAt_id s).const_sub T
    have hd : HasDerivAt ψ (deriv φ (T - s) * (-1)) s :=
      ((hφ.differentiable (by simp) (T - s)).hasDerivAt).comp s hd_sub
    rw [hd.deriv, mul_neg_one]
  have hL : ∫ s, lineDeriv ℝ ψ s 1 • bochnerW1pValue U s =
      -∫ t, lineDeriv ℝ φ t 1 • bochnerW1pValue U (T - t) := by
    have h1 : (fun s => lineDeriv ℝ ψ s 1 • bochnerW1pValue U s) =
        fun s => -(lineDeriv ℝ φ (T - s) 1 • bochnerW1pValue U (T - (T - s))) := by
      ext s; rw [hderiv_ψ, neg_smul, sub_sub_cancel]
    rw [h1, integral_neg, integral_sub_left_eq_self
      (fun t => lineDeriv ℝ φ t 1 • bochnerW1pValue U (T - t)) volume T]
  have hR : ∫ s, ψ s • bochnerW1pDeriv U s =
      -∫ t, φ t • (-bochnerW1pDeriv U (T - t)) := by
    have h1 : (fun s => ψ s • bochnerW1pDeriv U s) =
        fun s => φ (T - s) • bochnerW1pDeriv U (T - (T - s)) := by
      ext s; rw [sub_sub_cancel]
    rw [h1, integral_sub_left_eq_self
      (fun t => φ t • bochnerW1pDeriv U (T - t)) volume T]
    simp_rw [smul_neg, integral_neg, neg_neg]
  rw [hL, hR] at hU
  exact neg_inj.1 hU

/-- Time-reversed Bochner trajectory `t ↦ U (T - t)` in `W^{1,p}(0, T; X)`. -/
def bochnerW1pReverse {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    BochnerW1p T p X :=
  let hmp := measurePreserving_sub_left_Ioo T
  let u := Lp.compMeasurePreserving (fun t : ℝ => T - t) hmp (bochnerW1pValue U)
  let d := -(Lp.compMeasurePreserving (fun t : ℝ => T - t) hmp (bochnerW1pDeriv U))
  bochnerW1pOfLineDeriv u d (by
    have hu : (u : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t => bochnerW1pValue U (T - t) :=
      Lp.coeFn_compMeasurePreserving (bochnerW1pValue U) hmp
    have hd : (d : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t => -bochnerW1pDeriv U (T - t) :=
      (Lp.coeFn_neg _).trans ((Lp.coeFn_compMeasurePreserving (bochnerW1pDeriv U) hmp).mono
        fun t ht => by simp only [Pi.neg_apply, Function.comp_apply] at ht ⊢; rw [ht])
    exact ((hasWeakLineDerivOn_reverse U).congr_ae hu.symm).congr_ae_deriv hd.symm)

theorem bochnerW1pValue_reverse_ae {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    (bochnerW1pValue (bochnerW1pReverse U) : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => bochnerW1pValue U (T - t) := by
  dsimp only [bochnerW1pReverse]
  rw [bochnerW1pValue_ofLineDeriv]
  exact Lp.coeFn_compMeasurePreserving (bochnerW1pValue U) (measurePreserving_sub_left_Ioo T)

theorem bochnerW1pDeriv_reverse_ae {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    (bochnerW1pDeriv (bochnerW1pReverse U) : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t => -bochnerW1pDeriv U (T - t) := by
  dsimp only [bochnerW1pReverse]
  rw [bochnerW1pDeriv_ofLineDeriv]
  exact (Lp.coeFn_neg _).trans
    ((Lp.coeFn_compMeasurePreserving (bochnerW1pDeriv U) (measurePreserving_sub_left_Ioo T)).mono
      fun t ht => by simp only [Pi.neg_apply, Function.comp_apply] at ht ⊢; rw [ht])

theorem bochnerW1pHasTraceZero_add {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U V : BochnerW1p T p X} {x₀ y₀ : X}
    (hU : bochnerW1pHasTraceZero U x₀) (hV : bochnerW1pHasTraceZero V y₀) :
    bochnerW1pHasTraceZero (U + V) (x₀ + y₀) := by
  rcases bochnerW1pHasTraceZero_iff.1 hU with ⟨hT, u, huc, huae, hu0⟩
  rcases bochnerW1pHasTraceZero_iff.1 hV with ⟨_, v, hvc, hvae, hv0⟩
  refine bochnerW1pHasTraceZero_iff.2
    ⟨hT, fun t => u t + v t, huc.add hvc, ?_, by dsimp only; rw [hu0, hv0]⟩
  rw [bochnerW1pValue_add]
  filter_upwards [Lp.coeFn_add (bochnerW1pValue U) (bochnerW1pValue V), huae, hvae] with t ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]

end BochnerW1pOps

section StrongEvolution

private lemma memLp_comp_mul_Ioo {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} {X : Type*}
    [NormedAddCommGroup X] {u : ℝ → X}
    (hu : MemLp u p (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp (fun s => u (κ * s)) p (volume.restrict (Ioo (0 : ℝ) (T / κ))) := by
  have h1 := memLp_comp_inv_mul_Ioo (T := T / κ) (κ := κ⁻¹) (inv_pos.2 hκ)
    (by simpa only [div_inv_eq_mul, div_mul_cancel₀ T hκ.ne'] using hu)
  simpa only [inv_inv] using h1

private lemma eLpNorm_comp_mul_Ioo {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞}
    {X : Type*} [NormedAddCommGroup X] {u : ℝ → X}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) T))) :
    eLpNorm (fun s => u (κ * s)) p (volume.restrict (Ioo (0 : ℝ) (T / κ))) =
      ENNReal.ofReal (κ⁻¹ ^ (1 / p.toReal)) *
        eLpNorm u p (volume.restrict (Ioo (0 : ℝ) T)) := by
  have h1 := eLpNorm_comp_inv_mul_Ioo (T := T / κ) (κ := κ⁻¹) (p := p) (inv_pos.2 hκ)
    (by simpa only [div_inv_eq_mul, div_mul_cancel₀ T hκ.ne'] using hu)
  simpa only [inv_inv, div_inv_eq_mul, div_mul_cancel₀ T hκ.ne'] using h1

private lemma norm_toLp_smul_neg_exp_le {T : ℝ} {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℝ → X} (hu : MemLp u p (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖(memLp_smul_exp_Ioo (-lam) hu).toLp (fun s => Real.exp (-lam * s) • u s)‖ ≤
      (eLpNorm u p (volume.restrict (Ioo (0 : ℝ) T))).toReal := by
  rw [Lp.norm_toLp]
  have hbd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖Real.exp (-lam * s) • u s‖ ≤ ‖u s‖ := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq (one_mul _)
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_mono_ae (memLp_smul_exp_Ioo (-lam) hu).aestronglyMeasurable hbd)

private lemma bochnerW1pDeriv_add {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U V : BochnerW1p T p X) :
    bochnerW1pDeriv (U + V) = bochnerW1pDeriv U + bochnerW1pDeriv V := by
  rw [← bochnerW1pDerivL_apply, ← bochnerW1pDerivL_apply, ← bochnerW1pDerivL_apply, map_add]

private lemma ae_add_const_lp {T : ℝ} {p : ℝ≥0∞}
    [IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T))] {E : Type*}
    [NormedAddCommGroup E]
    (u : Lp E p (volume.restrict (Ioo (0 : ℝ) T))) (c : E) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (u + Lp.const p (volume.restrict (Ioo (0 : ℝ) T)) c) t = u t + c := by
  filter_upwards [Lp.coeFn_add u (Lp.const p (volume.restrict (Ioo (0 : ℝ) T)) c),
    Lp.coeFn_const p (volume.restrict (Ioo (0 : ℝ) T)) c] with t ha hc
  rw [ha, Pi.add_apply, hc, Function.const_apply]

private lemma bochnerW1pValue_add_const_ae {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) (x₀ : X) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      bochnerW1pValue (U + bochnerW1pConst T p x₀) t = bochnerW1pValue U t + x₀ := by
  have := isFiniteMeasure_Ioo_zero T
  rw [bochnerW1pValue_add, bochnerW1pValue_const]
  exact ae_add_const_lp (bochnerW1pValue U) x₀

private lemma bochnerW1pDeriv_add_const_ae {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) (x₀ : X) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      bochnerW1pDeriv (U + bochnerW1pConst T p x₀) t = bochnerW1pDeriv U t := by
  rw [bochnerW1pDeriv_add, bochnerW1pDeriv_const, add_zero]
  exact .of_forall fun _ => rfl

private lemma norm_bochnerW1pDeriv_add_const {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) (x₀ : X) :
    ‖bochnerW1pDeriv (U + bochnerW1pConst T p x₀)‖ = ‖bochnerW1pDeriv U‖ := by
  rw [bochnerW1pDeriv_add, bochnerW1pDeriv_const, add_zero]

private lemma bochnerW1pHasTraceZero_of_eq {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : BochnerW1p T p X} {x y : X} (hxy : x = y) (h : bochnerW1pHasTraceZero U x) :
    bochnerW1pHasTraceZero U y :=
  hxy ▸ h

private lemma ae_compMeasurePreserving_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E]
    {f : α → α} (hmp : MeasurePreserving f μ μ) (u : Lp E p μ) :
    ∀ᵐ t ∂μ, (Lp.compMeasurePreserving f hmp u : α → E) t = u (f t) :=
  Lp.coeFn_compMeasurePreserving u hmp

private lemma ae_eq_of_lp_eq_ev {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E]
    {a b : Lp E p μ} (h : a = b) : (a : α → E) =ᵐ[μ] (b : α → E) :=
  h ▸ Filter.EventuallyEq.rfl

private lemma lp_ext_of_ae_trans {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E] {f : α → E}
    {a b : Lp E p μ} (ha : (a : α → E) =ᵐ[μ] f) (hb : (b : α → E) =ᵐ[μ] f) : a = b :=
  Lp.ext (ha.trans hb.symm)

private lemma pde_unscale_algebra {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {κ lam₀ t : ℝ} (hκ : κ ≠ 0)
    {u_d v_val v_der w_lap v_lap u0_lap g_val f_val f1_val : X}
    (hder : u_d = κ⁻¹ • (Real.exp (lam₀ * (κ⁻¹ * t)) • (lam₀ • v_val + v_der)))
    (hlap : w_lap = Real.exp (lam₀ * (κ⁻¹ * t)) • v_lap + u0_lap)
    (hpde : v_der + lam₀ • v_val - v_lap = g_val)
    (hg : g_val = Real.exp (-lam₀ * (κ⁻¹ * t)) • f1_val)
    (hf1 : f1_val = f_val + u0_lap) :
    κ • u_d - w_lap = f_val := by
  have hkappa_d : κ • u_d = Real.exp (lam₀ * (κ⁻¹ * t)) • (lam₀ • v_val + v_der) := by
    rw [hder, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  have hsub1 : Real.exp (lam₀ * (κ⁻¹ * t)) • (lam₀ • v_val + v_der) -
      Real.exp (lam₀ * (κ⁻¹ * t)) • v_lap = Real.exp (lam₀ * (κ⁻¹ * t)) • g_val := by
    rw [← smul_sub, ← hpde, add_comm (lam₀ • v_val)]
  rw [hkappa_d, hlap, sub_add_eq_sub_sub, hsub1, hg, neg_mul, smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul, hf1, add_sub_cancel_right]

private lemma neg_smul_neg_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (κ : ℝ) {a b c d : X} (hab : a = -b) (hcd : c = d) :
    (-κ) • a - c = κ • b - d := by
  rw [hab, hcd, neg_smul, smul_neg, neg_neg]

private lemma norm_toLp_comp_inv_mul_le {E : Type*} [NormedAddCommGroup E]
    {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞}
    (W : Lp E p (volume.restrict (Ioo (0 : ℝ) (T / κ)))) :
    ‖(memLp_comp_inv_mul_Ioo hκ (Lp.memLp W)).toLp (fun t => W (κ⁻¹ * t))‖ =
      κ ^ (1 / p.toReal) * ‖W‖ := by
  rw [Lp.norm_toLp, eLpNorm_comp_inv_mul_Ioo hκ (Lp.aestronglyMeasurable W),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hκ.le _), ← Lp.norm_def]

private lemma norm_toLp_comp_inv_mul_smul_exp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} (lam₀ : ℝ)
    (V : Lp E p (volume.restrict (Ioo (0 : ℝ) (T / κ)))) :
    ‖(memLp_comp_inv_mul_Ioo hκ
      (Lp.memLp ((memLp_smul_exp_Ioo lam₀ (Lp.memLp V)).toLp
        (fun s => Real.exp (lam₀ * s) • V s)))).toLp _‖ ≤
      κ ^ (1 / p.toReal) * Real.exp (|lam₀| * max (T / κ) 0) * ‖V‖ := by
  rw [norm_toLp_comp_inv_mul_le hκ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_toLp_smul_exp_Ioo_le lam₀ V) (Real.rpow_nonneg hκ.le _)

private lemma norm_toLp_smul_neg_exp_comp_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T κ lam₀ : ℝ} (hκ : 0 < κ) (hlam₀ : 0 < lam₀)
    {p : ℝ≥0∞} (f₁ : Lp E p (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖(memLp_smul_exp_Ioo (-lam₀) (memLp_comp_mul_Ioo hκ (Lp.memLp f₁))).toLp
      (fun s => Real.exp (-lam₀ * s) • f₁ (κ * s))‖ ≤
      κ⁻¹ ^ (1 / p.toReal) * ‖f₁‖ := by
  refine (norm_toLp_smul_neg_exp_le hlam₀ (memLp_comp_mul_Ioo hκ (Lp.memLp f₁))).trans_eq ?_
  rw [eLpNorm_comp_mul_Ioo hκ (Lp.aestronglyMeasurable f₁),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.2 hκ.le) _),
    ← Lp.norm_def]

private lemma norm_bochnerW1pRescale_smulExp_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (lam₀ : ℝ) (V : BochnerW1p (T / κ) p X) :
    ‖bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V)‖ ≤
      κ ^ (1 / p.toReal) * (1 + κ⁻¹) * (Real.exp (|lam₀| * max (T / κ) 0) * (|lam₀| + 2)) *
        ‖V‖ := by
  have h1 := norm_bochnerW1pRescale_le hκ (bochnerW1pSmulExp lam₀ V)
  have h2 := norm_bochnerW1pSmulExp_le lam₀ V
  have hnn : 0 ≤ κ ^ (1 / p.toReal) * (1 + κ⁻¹) := by positivity
  calc ‖bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V)‖
      ≤ κ ^ (1 / p.toReal) * (1 + κ⁻¹) * ‖bochnerW1pSmulExp lam₀ V‖ := h1
    _ ≤ κ ^ (1 / p.toReal) * (1 + κ⁻¹) *
          (Real.exp (|lam₀| * max (T / κ) 0) * (|lam₀| + 2) * ‖V‖) :=
        mul_le_mul_of_nonneg_left h2 hnn
    _ = _ := by ring

private lemma strong_evolution_norm_algebra
    {E_exp K_sc K_sc_inv K_T K_lap K_val M_tm C₀ : ℝ}
    {u0_n f_n f1_n g_n U0sp_n U0tm_n Vsp_n Vtm_n vdt_n Usp_n Utm_n vdt_out_n : ℝ}
    (hE : 0 ≤ E_exp) (hKs : 0 ≤ K_sc) (hKsi : 0 ≤ K_sc_inv) (hKT : 0 ≤ K_T)
    (hKv : 0 ≤ K_val) (hMt : 0 ≤ M_tm) (hC₀ : 0 ≤ C₀)
    (hu0 : 0 ≤ u0_n) (hf : 0 ≤ f_n) (hVsp0 : 0 ≤ Vsp_n) (hVtm0 : 0 ≤ Vtm_n) (hvdt0 : 0 ≤ vdt_n)
    (hf1 : f1_n ≤ K_T * K_lap * u0_n + f_n)
    (hg : g_n ≤ K_sc_inv * f1_n)
    (hV : Vsp_n + Vtm_n + vdt_n ≤ C₀ * g_n)
    (hU0sp : U0sp_n ≤ K_sc * E_exp * Vsp_n)
    (hU0tm : U0tm_n ≤ M_tm * Vtm_n)
    (hUsp : Usp_n ≤ U0sp_n + K_T * u0_n)
    (hUtm : Utm_n ≤ U0tm_n + K_T * K_val * u0_n)
    (hvdt_out : vdt_out_n ≤ U0tm_n) :
    Usp_n + Utm_n + vdt_out_n ≤
      ((K_sc * E_exp + 2 * M_tm) * C₀ * K_sc_inv * max (K_T * K_lap) 1 +
        K_T * (1 + K_val) + 1) * (u0_n + f_n) := by
  have hVsp : Vsp_n ≤ C₀ * g_n := by linarith
  have hVtm : Vtm_n ≤ C₀ * g_n := by linarith
  have hUsp' : Usp_n ≤ K_sc * E_exp * (C₀ * g_n) + K_T * u0_n := by
    have := mul_le_mul_of_nonneg_left hVsp (mul_nonneg hKs hE)
    linarith
  have hUtm' : Utm_n ≤ M_tm * (C₀ * g_n) + K_T * K_val * u0_n := by
    have := mul_le_mul_of_nonneg_left hVtm hMt
    linarith
  have hvdt' : vdt_out_n ≤ M_tm * (C₀ * g_n) := by
    have := mul_le_mul_of_nonneg_left hVtm hMt
    linarith
  have hf1' : f1_n ≤ max (K_T * K_lap) 1 * (u0_n + f_n) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (K_T * K_lap) 1) hu0
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (K_T * K_lap) 1) hf
    linarith
  have hbase : (K_sc * E_exp + 2 * M_tm) * (C₀ * g_n) ≤
      (K_sc * E_exp + 2 * M_tm) * C₀ * K_sc_inv * max (K_T * K_lap) 1 * (u0_n + f_n) := by
    have hcoeff : 0 ≤ (K_sc * E_exp + 2 * M_tm) * C₀ := by positivity
    have hg' : g_n ≤ K_sc_inv * (max (K_T * K_lap) 1 * (u0_n + f_n)) :=
      hg.trans (mul_le_mul_of_nonneg_left hf1' hKsi)
    calc (K_sc * E_exp + 2 * M_tm) * (C₀ * g_n)
        = (K_sc * E_exp + 2 * M_tm) * C₀ * g_n := by ring
      _ ≤ (K_sc * E_exp + 2 * M_tm) * C₀ *
            (K_sc_inv * (max (K_T * K_lap) 1 * (u0_n + f_n))) :=
          mul_le_mul_of_nonneg_left hg' hcoeff
      _ = _ := by ring
  have hconst : K_T * u0_n + K_T * K_val * u0_n ≤ K_T * (1 + K_val) * (u0_n + f_n) := by
    have hnn : 0 ≤ K_T * (1 + K_val) := by positivity
    nlinarith
  nlinarith

private lemma ae_unscale_add_const_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} (lam₀ : ℝ)
    [IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T))]
    (V : Lp E p (volume.restrict (Ioo (0 : ℝ) (T / κ)))) (u₀ : E) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((memLp_comp_inv_mul_Ioo hκ
        (Lp.memLp ((memLp_smul_exp_Ioo lam₀ (Lp.memLp V)).toLp
          (fun s => Real.exp (lam₀ * s) • V s)))).toLp _ +
        Lp.const p (volume.restrict (Ioo (0 : ℝ) T)) u₀) t =
        Real.exp (lam₀ * (κ⁻¹ * t)) • V (κ⁻¹ * t) + u₀ := by
  let W_mem := memLp_smul_exp_Ioo lam₀ (Lp.memLp V)
  let W := W_mem.toLp (fun s => Real.exp (lam₀ * s) • V s)
  let U0_mem := memLp_comp_inv_mul_Ioo hκ (Lp.memLp W)
  let U0 := U0_mem.toLp (fun t => W (κ⁻¹ * t))
  filter_upwards [ae_add_const_lp U0 u₀, U0_mem.coeFn_toLp,
    ae_comp_inv_mul_Ioo hκ W_mem.coeFn_toLp] with t ha h1 h2
  exact ha.trans (congrArg (· + u₀) (h1.trans h2))

private lemma bochnerW1pValue_unscale_add_const_ae {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (lam₀ : ℝ) (V : BochnerW1p (T / κ) p X) (x₀ : X) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      bochnerW1pValue (bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V) +
        bochnerW1pConst T p x₀) t =
        Real.exp (lam₀ * (κ⁻¹ * t)) • bochnerW1pValue V (κ⁻¹ * t) + x₀ := by
  filter_upwards [bochnerW1pValue_add_const_ae (bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V)) x₀,
    bochnerW1pValue_rescale_ae hκ (bochnerW1pSmulExp lam₀ V),
    ae_comp_inv_mul_Ioo hκ (bochnerW1pValue_smulExp_ae lam₀ V)] with t ha h1 h2
  rw [ha, h1, h2]

private lemma bochnerW1pDeriv_unscale_add_const_ae {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (lam₀ : ℝ) (V : BochnerW1p (T / κ) p X) (x₀ : X) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      bochnerW1pDeriv (bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V) +
        bochnerW1pConst T p x₀) t =
        κ⁻¹ • (Real.exp (lam₀ * (κ⁻¹ * t)) •
          (lam₀ • bochnerW1pValue V (κ⁻¹ * t) + bochnerW1pDeriv V (κ⁻¹ * t))) := by
  filter_upwards [bochnerW1pDeriv_add_const_ae (bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V)) x₀,
    bochnerW1pDeriv_rescale_ae hκ (bochnerW1pSmulExp lam₀ V),
    ae_comp_inv_mul_Ioo hκ (bochnerW1pDeriv_smulExp_ae lam₀ V)] with t h0 h1 h2
  rw [h0, h1, h2]

private lemma bochnerW1pHasTraceZero_unscale_add_const {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (lam₀ : ℝ) {V : BochnerW1p (T / κ) p X}
    (hV : bochnerW1pHasTraceZero V 0) (x₀ : X) :
    bochnerW1pHasTraceZero
      (bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V) + bochnerW1pConst T p x₀) x₀ :=
  bochnerW1pHasTraceZero_of_eq (zero_add x₀)
    (bochnerW1pHasTraceZero_add
      (bochnerW1pHasTraceZero_rescale hT hκ (bochnerW1pHasTraceZero_smulExp lam₀ hV))
      (bochnerW1pHasTraceZero_const hT p x₀))

private lemma unscaled_isStrongNeumannLpSolution {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T κ lam₀ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p < ⊤)
    (u₀ : TauCeti.Wkp volume Ω p 2) (hu₀_compat : IsNeumannCompatibleW2p Ω p u₀)
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (f₁_cur : Lp (Lp ℝ p (volume.restrict (Ω : Set (Euc N)))) p (volume.restrict (Ioo (0 : ℝ) T)))
    (hf₁_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      f₁_cur t = curryCylOpenL Ω T p f t + wkpWeakLaplacian u₀)
    (g_cur : Lp (Lp ℝ p (volume.restrict (Ω : Set (Euc N)))) p
      (volume.restrict (Ioo (0 : ℝ) (T / κ))))
    (hg_cur_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (T / κ)),
      g_cur s = Real.exp (-lam₀ * s) • f₁_cur (κ * s))
    (V_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) (T / κ))))
    (V_tm : BochnerW1p (T / κ) p (Lp ℝ p (volume.restrict (Ω : Set (Euc N)))))
    (v_cyl : Lp ℝ p (parabolicCylinderMeasure Ω.1 (T / κ)))
    (hV_sp_val : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (T / κ)),
      (TauCeti.Wkp.value 2 (V_sp s) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x => (v_cyl : _ → ℝ) (x, s))
    (hV_tm_val : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (T / κ)),
      (bochnerW1pValue V_tm s : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x => (v_cyl : _ → ℝ) (x, s))
    (hV_nc : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (T / κ)), IsNeumannCompatibleW2p Ω p (V_sp s))
    (hV_pde : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (T / κ)),
      ((bochnerW1pDeriv V_tm s + lam₀ • bochnerW1pValue V_tm s - wkpWeakLaplacian (V_sp s) :
          Lp ℝ p (volume.restrict ↑Ω)) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
        fun x => (uncurryCylOpenL Ω (T / κ) p hpt.ne g_cur : _ → ℝ) (x, s))
    (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
    (U_tm : BochnerW1p T p (Lp ℝ p (volume.restrict (Ω : Set (Euc N)))))
    (hU_sp_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      U_sp t = Real.exp (lam₀ * (κ⁻¹ * t)) • V_sp (κ⁻¹ * t) + u₀)
    (hU_tm_val_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      bochnerW1pValue U_tm t =
        Real.exp (lam₀ * (κ⁻¹ * t)) • bochnerW1pValue V_tm (κ⁻¹ * t) + TauCeti.Wkp.value 2 u₀)
    (hU_tm_der_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      bochnerW1pDeriv U_tm t =
        κ⁻¹ • (Real.exp (lam₀ * (κ⁻¹ * t)) •
          (lam₀ • bochnerW1pValue V_tm (κ⁻¹ * t) + bochnerW1pDeriv V_tm (κ⁻¹ * t))))
    (hU_tm_tr0 : bochnerW1pHasTraceZero U_tm (TauCeti.Wkp.value 2 u₀)) :
    IsStrongNeumannLpSolution Ω T κ p u₀ f
      ⟨U_sp, U_tm, uncurryCylOpenL Ω T p hpt.ne (bochnerW1pValue U_tm),
        uncurryCylOpenL Ω T p hpt.ne (bochnerW1pDeriv U_tm)⟩ := by
  refine ⟨?_,
    coeFn_uncurryCylOpenL_slice hpt.ne (bochnerW1pValue U_tm),
    coeFn_uncurryCylOpenL_slice hpt.ne (bochnerW1pDeriv U_tm), hU_tm_tr0, ?_, ?_⟩
  · filter_upwards [hU_sp_ae, hU_tm_val_ae,
      coeFn_uncurryCylOpenL_slice hpt.ne (bochnerW1pValue U_tm),
      ae_comp_inv_mul_Ioo hκ hV_sp_val, ae_comp_inv_mul_Ioo hκ hV_tm_val] with
      t hsp htm hucyl hvs hvt
    have hval_eq : TauCeti.Wkp.value 2 (U_sp t) =
        Real.exp (lam₀ * (κ⁻¹ * t)) • TauCeti.Wkp.value 2 (V_sp (κ⁻¹ * t)) +
          TauCeti.Wkp.value 2 u₀ := by
      rw [hsp, ← TauCeti.Wkp.valueL_apply, map_add, map_smul, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply]
    have hsp_eq_tm : TauCeti.Wkp.value 2 (U_sp t) = bochnerW1pValue U_tm t := by
      rw [hval_eq, htm, lp_ext_of_ae_trans hvs hvt]
    exact (ae_eq_of_lp_eq_ev hsp_eq_tm).trans hucyl
  · filter_upwards [hU_sp_ae, ae_comp_inv_mul_Ioo hκ hV_nc] with t hsp hnc
    rw [hsp]
    exact isNeumannCompatibleW2p_add
      (isNeumannCompatibleW2p_smul (Real.exp (lam₀ * (κ⁻¹ * t))) hnc) hu₀_compat
  · filter_upwards [hU_sp_ae, hU_tm_der_ae, ae_comp_inv_mul_Ioo hκ hV_pde,
      ae_comp_inv_mul_Ioo hκ (coeFn_uncurryCylOpenL_slice hpt.ne g_cur),
      ae_comp_inv_mul_Ioo hκ hg_cur_ae, hf₁_ae, coeFn_curryCylOpenL hpt.ne f] with
      t hsp hder hpde hgs hgcur hf1a hcf
    have hlap_eq : wkpWeakLaplacian (U_sp t) =
        Real.exp (lam₀ * (κ⁻¹ * t)) • wkpWeakLaplacian (V_sp (κ⁻¹ * t)) +
          wkpWeakLaplacian u₀ := by
      rw [hsp, wkpWeakLaplacian_add, wkpWeakLaplacian_smul]
    have hgcur_eq : g_cur (κ⁻¹ * t) = Real.exp (-lam₀ * (κ⁻¹ * t)) • f₁_cur t := by
      rw [hgcur, mul_inv_cancel_left₀ hκ.ne']
    have hcomb := pde_unscale_algebra hκ.ne' hder hlap_eq (lp_ext_of_ae_trans hpde hgs)
      hgcur_eq hf1a
    exact (ae_eq_of_lp_eq_ev hcomb).trans hcf

/-- Existence of exact strong parabolic homogeneous Neumann `L^p` solutions on `Ω × (0, T)`
with uniform maximal `L^p` bound `‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C * (‖u₀‖ + ‖f‖)` for
Neumann-compatible `u₀ ∈ W^{2,p}(Ω)` and `f ∈ L^p(Q_T)`. -/
theorem exists_strongNeumannLpSolution_of_data {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : TauCeti.Wkp volume Ω p 2)
        (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
        IsNeumannCompatibleW2p Ω p u₀ →
        ∃ (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
          (U_tm : BochnerW1p T p
            (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
          (u_cyl v_dt : Lp ℝ p
            (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
          IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩ ∧
          ‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C * (‖u₀‖ + ‖f‖) := by
  have := isFiniteMeasure_Ioo_zero T
  have hTκ : 0 < T / κ := div_pos hT hκ
  refine (exists_shifted_neumann_resolvent hN hΩ hTκ hp1 hpt).elim fun lam₀ hlam =>
    hlam.elim fun C₀ hC => ?_
  have hlam₀ := hC.1
  have hC₀ := hC.2.1
  have hres := hC.2.2
  let E_exp : ℝ := Real.exp (|lam₀| * max (T / κ) 0)
  let K_sc : ℝ := κ ^ (1 / p.toReal)
  let K_sc_inv : ℝ := κ⁻¹ ^ (1 / p.toReal)
  let K_T : ℝ := T ^ (1 / p.toReal)
  let K_lap : ℝ := ‖wkpWeakLaplacianL Ω p‖
  let K_val : ℝ := ‖TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := p) 2‖
  let M_tm : ℝ := K_sc * (1 + κ⁻¹) * (E_exp * (|lam₀| + 2))
  let C : ℝ := (K_sc * E_exp + 2 * M_tm) * C₀ * K_sc_inv * max (K_T * K_lap) 1 +
    K_T * (1 + K_val) + 1
  have hK_T0 : 0 ≤ K_T := Real.rpow_nonneg hT.le _
  have hC0 : 0 < C := by
    have : 0 ≤ E_exp := (Real.exp_pos _).le
    have : 0 ≤ K_sc := Real.rpow_nonneg hκ.le _
    have : 0 ≤ K_sc_inv := Real.rpow_nonneg (inv_nonneg.2 hκ.le) _
    have : 0 ≤ M_tm := by positivity
    positivity
  refine ⟨C, hC0, fun u₀ f hu₀_compat => ?_⟩
  let νT := volume.restrict (Ioo (0 : ℝ) T)
  let f₁_cur := curryCylOpenL Ω T p f + Lp.const p νT (wkpWeakLaplacian u₀)
  have hf₁_norm : ‖f₁_cur‖ ≤ K_T * K_lap * ‖u₀‖ + ‖f‖ := by
    have h1 : ‖curryCylOpenL Ω T p f‖ = ‖f‖ := norm_curryCylOpenL hpt.ne f
    have h2 := norm_lp_const_Ioo_le (p := p) hT (wkpWeakLaplacian u₀)
    have h3 : ‖wkpWeakLaplacian u₀‖ ≤ K_lap * ‖u₀‖ := by
      rw [← wkpWeakLaplacianL_apply]; exact (wkpWeakLaplacianL Ω p).le_opNorm u₀
    have hadd : ‖f₁_cur‖ ≤ ‖curryCylOpenL Ω T p f‖ + ‖Lp.const p νT (wkpWeakLaplacian u₀)‖ :=
      norm_add_le _ _
    have hmul := mul_le_mul_of_nonneg_left h3 hK_T0
    linarith
  let g_mem := memLp_smul_exp_Ioo (-lam₀) (memLp_comp_mul_Ioo hκ (Lp.memLp f₁_cur))
  let g_cur := g_mem.toLp (fun s => Real.exp (-lam₀ * s) • f₁_cur (κ * s))
  let g := uncurryCylOpenL Ω (T / κ) p hpt.ne g_cur
  have hg_norm : ‖g‖ ≤ K_sc_inv * ‖f₁_cur‖ :=
    (norm_uncurryCylOpenL hpt.ne g_cur).trans_le
      (norm_toLp_smul_neg_exp_comp_mul_le hκ hlam₀ f₁_cur)
  refine (hres g).elim fun V_sp hV1 => hV1.elim fun V_tm hV2 =>
    hV2.elim fun v_cyl hV3 => hV3.elim fun v_dt hV4 => ?_
  let W_sp := (memLp_smul_exp_Ioo lam₀ (Lp.memLp V_sp)).toLp
    (fun s => Real.exp (lam₀ * s) • V_sp s)
  let U0_sp := (memLp_comp_inv_mul_Ioo hκ (Lp.memLp W_sp)).toLp (fun t => W_sp (κ⁻¹ * t))
  let U0_tm := bochnerW1pRescale hκ (bochnerW1pSmulExp lam₀ V_tm)
  let U_sp := U0_sp + Lp.const p νT u₀
  let U_tm := U0_tm + bochnerW1pConst T p (TauCeti.Wkp.value 2 u₀)
  let u_cyl := uncurryCylOpenL Ω T p hpt.ne (bochnerW1pValue U_tm)
  let v_dt_out := uncurryCylOpenL Ω T p hpt.ne (bochnerW1pDeriv U_tm)
  have hstrong : IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt_out⟩ :=
    unscaled_isStrongNeumannLpSolution hκ hpt u₀ hu₀_compat f f₁_cur
      (ae_add_const_lp (curryCylOpenL Ω T p f) (wkpWeakLaplacian u₀))
      g_cur g_mem.coeFn_toLp V_sp V_tm v_cyl
      hV4.1 hV4.2.1 hV4.2.2.2.2.1 hV4.2.2.2.2.2.1 U_sp U_tm
      (ae_unscale_add_const_lp hκ lam₀ V_sp u₀)
      (bochnerW1pValue_unscale_add_const_ae hκ lam₀ V_tm (TauCeti.Wkp.value 2 u₀))
      (bochnerW1pDeriv_unscale_add_const_ae hκ lam₀ V_tm (TauCeti.Wkp.value 2 u₀))
      (bochnerW1pHasTraceZero_unscale_add_const hT hκ lam₀ hV4.2.2.2.1 (TauCeti.Wkp.value 2 u₀))
  refine ⟨U_sp, U_tm, u_cyl, v_dt_out, hstrong, ?_⟩
  have hU_sp_add : ‖U_sp‖ ≤ ‖U0_sp‖ + K_T * ‖u₀‖ :=
    (norm_add_le U0_sp _).trans (add_le_add le_rfl (norm_lp_const_Ioo_le (p := p) hT u₀))
  have hU_tm_add : ‖U_tm‖ ≤ ‖U0_tm‖ + K_T * K_val * ‖u₀‖ := by
    have h1 := norm_add_le U0_tm (bochnerW1pConst T p (TauCeti.Wkp.value 2 u₀))
    have h2 := norm_bochnerW1pConst_le (p := p) hT (TauCeti.Wkp.value 2 u₀)
    have h3 : ‖TauCeti.Wkp.value 2 u₀‖ ≤ K_val * ‖u₀‖ := by
      rw [← TauCeti.Wkp.valueL_apply]
      exact (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := p) 2).le_opNorm u₀
    have h4 := mul_le_mul_of_nonneg_left h3 hK_T0
    linarith
  have hv_dt_le : ‖v_dt_out‖ ≤ ‖U0_tm‖ :=
    ((norm_uncurryCylOpenL hpt.ne (bochnerW1pDeriv U_tm)).trans
      (norm_bochnerW1pDeriv_add_const U0_tm (TauCeti.Wkp.value 2 u₀))).trans_le
      (norm_bochnerW1pDeriv_le U0_tm)
  exact strong_evolution_norm_algebra (Real.exp_pos _).le (Real.rpow_nonneg hκ.le _)
    (Real.rpow_nonneg (inv_nonneg.2 hκ.le) _) hK_T0 (norm_nonneg _)
    (by have : 0 ≤ E_exp := (Real.exp_pos _).le
        have : 0 ≤ K_sc := Real.rpow_nonneg hκ.le _
        positivity)
    hC₀.le (norm_nonneg u₀) (norm_nonneg f) (norm_nonneg V_sp) (norm_nonneg V_tm)
    (norm_nonneg v_dt) hf₁_norm hg_norm hV4.2.2.2.2.2.2
    (norm_toLp_comp_inv_mul_smul_exp_le hκ lam₀ V_sp)
    (norm_bochnerW1pRescale_smulExp_le hκ lam₀ V_tm)
    hU_sp_add hU_tm_add hv_dt_le

/-- Backward strong parabolic homogeneous Neumann `L^q` solver: for every `g ∈ L^q(Q_T)`
(`1 < q < ∞`), there exists a strong solution `(W_sp, W_tm)` with continuous representative
`w_cont` on `[0, T]` vanishing at `s = T`, solving `-κ ∂_s w - Δ_w w = g` with homogeneous
Neumann compatibility a.e. on `(0, T)`. -/
theorem exists_backward_strongNeumannLpSolution {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hqt : q < ⊤)
    (g : Lp ℝ q (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∃ (W_sp : Lp (TauCeti.Wkp volume Ω q 2) q (volume.restrict (Ioo (0 : ℝ) T)))
      (W_tm : BochnerW1p T q (Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (w_cont : ℝ → Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      ContinuousOn w_cont (Icc 0 T) ∧
      w_cont T = 0 ∧
      ((bochnerW1pValue W_tm : ℝ → _) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] w_cont) ∧
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
        TauCeti.Wkp.value 2 (W_sp s) = bochnerW1pValue W_tm s) ∧
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), IsNeumannCompatibleW2p Ω q (W_sp s)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
        ((((-κ) • bochnerW1pDeriv W_tm s - wkpWeakLaplacian (W_sp s)) :
            Lp ℝ q (volume.restrict ↑Ω)) : _ → ℝ)
          =ᵐ[volume.restrict ↑Ω] fun x => (g : _ → ℝ) (x, s)) := by
  refine (exists_strongNeumannLpSolution_of_data hN hΩ hT hκ hq1 hqt).elim fun _ hC => ?_
  have hsolve := hC.2
  have hmp := measurePreserving_sub_left_Ioo T
  let g_rev_cur := Lp.compMeasurePreserving (fun t : ℝ => T - t) hmp (curryCylOpenL Ω T q g)
  let g_rev := uncurryCylOpenL Ω T q hqt.ne g_rev_cur
  refine (hsolve 0 g_rev (isNeumannCompatibleW2p_zero Ω q)).elim fun V_sp hV1 =>
    hV1.elim fun V_tm hV2 => hV2.elim fun v_cyl hV3 => hV3.elim fun _ hV4 => ?_
  have hs := hV4.1
  have hs1 := And.left hs
  have hs2 := And.left (And.right hs)
  have hs4 := And.left (And.right (And.right (And.right hs)))
  have hs5 := And.left (And.right (And.right (And.right (And.right hs))))
  have hs6 := And.right (And.right (And.right (And.right (And.right hs))))
  let W_sp := Lp.compMeasurePreserving (fun t : ℝ => T - t) hmp V_sp
  let W_tm := bochnerW1pReverse V_tm
  have htr0 : bochnerW1pHasTraceZero V_tm 0 := by
    have hz : TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω q 2) = 0 := by
      rw [← TauCeti.Wkp.valueL_apply, map_zero]
    exact bochnerW1pHasTraceZero_of_eq hz hs4
  refine (bochnerW1pHasTraceZero_iff.1 htr0).2.elim fun v_cont hv => ?_
  have hvc := hv.1
  have hvae := hv.2.1
  have hv0 := hv.2.2
  let w_cont : ℝ → Lp ℝ q (volume.restrict (Ω : Set (Euc N))) := fun s => v_cont (T - s)
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨W_sp, W_tm, w_cont,
    hvc.comp (continuous_const.sub continuous_id).continuousOn hmaps,
    by simp only [w_cont, sub_self, hv0], ?_, ?_, ?_, ?_⟩
  · filter_upwards [bochnerW1pValue_reverse_ae V_tm,
      hmp.quasiMeasurePreserving.ae hvae] with s h1 h2
    rw [h1]; exact h2
  · filter_upwards [ae_compMeasurePreserving_lp hmp V_sp, bochnerW1pValue_reverse_ae V_tm,
      hmp.quasiMeasurePreserving.ae hs1, hmp.quasiMeasurePreserving.ae hs2] with
      s h1 h2 h3 h4
    rw [h1, h2]
    exact lp_ext_of_ae_trans h3 h4
  · filter_upwards [ae_compMeasurePreserving_lp hmp V_sp,
      hmp.quasiMeasurePreserving.ae hs5] with s h1 hnc
    rw [h1]; exact hnc
  · filter_upwards [ae_compMeasurePreserving_lp hmp V_sp, bochnerW1pDeriv_reverse_ae V_tm,
      hmp.quasiMeasurePreserving.ae hs6,
      hmp.quasiMeasurePreserving.ae (coeFn_uncurryCylOpenL_slice hqt.ne g_rev_cur),
      hmp.quasiMeasurePreserving.ae (ae_compMeasurePreserving_lp hmp (curryCylOpenL Ω T q g)),
      coeFn_curryCylOpenL hqt.ne g] with s hsp hder hpde hgr hgc hcg
    have heq := neg_smul_neg_sub κ hder (congrArg wkpWeakLaplacian hsp)
    have hgrev_eq : g_rev_cur (T - s) = curryCylOpenL Ω T q g s := by
      rw [hgc, sub_sub_cancel]
    exact (ae_eq_of_lp_eq_ev heq).trans
      (hpde.trans (hgr.symm.trans ((ae_eq_of_lp_eq_ev hgrev_eq).trans hcg)))

end StrongEvolution

end TauCeti.PDE
end
end

