module

public import PaperLib.Analysis.Semigroups.WeightedHistory.ShiftSemigroup
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Volterra Resolvent, Sobolev Generator Domain, and Witnesses for Weighted History Semigroups

Explicit Volterra resolvent formula, exact Sobolev and zero-trace characterizations of the
infinitesimal generator domain of `weightedHistoryShiftSemigroup`, constant-history resolvent and
coupling evaluation, and concrete non-vacuity and boundary-sharpness witnesses for
$g(s) = e^{-s}$ on $L^2_g(\mathbb{R}_+; \mathbb{R})$.

## Main declarations

* `resolvent_weightedHistoryShiftSemigroup_ae_eq`: explicit Volterra resolvent formula for every
  `μ > -(lam / 2)`.
* `exists_mem_domain_and_generator_eq_neg_of_primitive`,
  `mem_weightedHistoryShiftSemigroup_domain_iff`,
  `weightedHistoryShiftSemigroup_generator_eq_neg_of_primitive`: exact primitive characterization of
  the generator domain and `-∂_s` action.
* `mem_weightedHistoryShiftSemigroup_domain_iff_hasWeakLineDerivOn`,
  `weightedHistoryShiftSemigroup_generator_eq_neg_of_hasWeakLineDerivOn`: exact weak-derivative and
  zero-trace characterization of `S.domain`.
* `resolvent_weightedHistoryShiftSemigroup_const_ae_eq`,
  `weightedHistoryCouple_resolvent_const`, `integral_mul_one_sub_exp_div_nonneg`: constant-history
  resolvent and coupling evaluation.
* `expNegWeight`, `expNegWeight_apply`, `expNegShiftSemigroup`, `expNegOneSubExp`,
  `expNegWitness`, `expNegOneSubExp_mem_domain`, `expNegShiftSemigroup_generator_oneSubExp`,
  `coeFn_expNegShiftSemigroup_generator_oneSubExp`, `hasWeakLineDerivOn_expNeg`,
  `expNegWitness_notMem_domain`: concrete witnesses for `g(s) = Real.exp (-s)`.

## References

* C. M. Dafermos, "Asymptotic stability in viscoelasticity", *Arch. Ration. Mech. Anal.* 37(4)
  (1970), 297–308, `doi:10.1007/bf00251609`.
* V. V. Chepyzhov and V. Pata, "Some remarks on stability of semigroups arising from linear
  viscoelasticity", *Asymptot. Anal.* (2006), `doi:10.3233/asy-2006-731`.
* R. H. Fabiano and K. Ito, "Semigroup Theory and Numerical Approximation for Equations in Linear
  Viscoelasticity", *SIAM J. Math. Anal.* (1990), `doi:10.1137/0521021`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, `doi:10.1007/b97696`.
* W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, Springer, 2011, `doi:10.1007/978-3-0348-0087-7`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TauCeti TauCeti.Semigroups
open scoped ENNReal NNReal Topology

namespace PaperLib.Semigroups.WeightedHistory

/-! ### 1. Local Lebesgue integrability and Volterra resolvent formula -/

section ResolventAndDomain

variable {g : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]

private lemma restrict_Ioc_le_Ioi {R : ℝ} :
    volume.restrict (Set.Ioc 0 R) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
  Measure.restrict_mono (fun _ (hs : _ ∈ Set.Ioc 0 R) ↦ hs.1) le_rfl

private lemma ae_Ioi_of_forall_Ioc {F : Type*} {f h : ℝ → F}
    (hf : ∀ n : ℕ, f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) ((n : ℝ) + 1))] h) :
    f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] h := by
  have hIoi : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n : ℝ) + 1) := by
    ext s; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_gt s; ⟨n, hs, hn.le.trans (by linarith)⟩,
      fun ⟨_, hs, _⟩ ↦ hs⟩
  rw [EventuallyEq, hIoi, ae_restrict_iUnion_iff]
  exact hf

private lemma measurePreserving_sub_Ioi_gen (t : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s - t)
      (volume.restrict (Set.Ioi t)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hpre : (fun s : ℝ ↦ s - t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi t := by ext s; simp
  rw [← hpre]
  exact (measurePreserving_sub_right volume t).restrict_preimage_emb
    (MeasurableEquiv.subRight t).measurableEmbedding (Set.Ioi (0 : ℝ))

private lemma exists_pos_min_on_Icc (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {R : ℝ} (hR : 0 ≤ R) :
    ∃ c > 0, ∀ s ∈ Set.Icc 0 R, c ≤ g s := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hR)
    (hg_cont.mono Set.Icc_subset_Ici_self)
  exact ⟨g t₀, hg_pos t₀ ht₀.1, fun s hs ↦ hmin hs⟩

private lemma memLp_Ioc_weightedHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {R : ℝ} (hR : 0 ≤ R) (σ : WeightedHistorySpace g E) :
    MemLp (σ : ℝ → E) 2 (volume.restrict (Set.Ioc 0 R)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_min_on_Icc hg_cont hg_pos hR
  have haesm : AEStronglyMeasurable (σ : ℝ → E) (volume.restrict (Set.Ioc 0 R)) :=
    (Lp.aestronglyMeasurable σ).mono_ac
      (restrict_Ioc_le_Ioi.absolutelyContinuous.trans
        (ae_Ioi_of_weightedHistoryMeasure_ac hg_meas fun s hs ↦ hg_pos s hs.le))
  have hsq : IntegrableOn (fun s ↦ ‖σ s‖ ^ 2) (Set.Ioc 0 R) volume := by
    have hmul := (integrableOn_mul_norm_sq_weightedHistorySpace hg_meas
      (fun s hs ↦ hg_nn s hs.le) σ).mono_set (fun _ (hs : _ ∈ Set.Ioc 0 R) ↦ hs.1)
    refine (hmul.const_mul c⁻¹).mono' (haesm.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ hc_pos]
    exact mul_le_mul_of_nonneg_right (hc s (Set.Ioc_subset_Icc_self hs)) (sq_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm haesm).mpr hsq

private lemma integrableOn_Ioc_weightedHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {R : ℝ} (hR : 0 ≤ R) (σ : WeightedHistorySpace g E) :
    IntegrableOn (σ : ℝ → E) (Set.Ioc 0 R) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) R)) := ⟨by simp⟩
  exact (memLp_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR σ).integrable one_le_two

private lemma intervalIntegrable_weightedHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (σ : WeightedHistorySpace g E) :
    IntervalIntegrable (σ : ℝ → E) volume a b := by
  have hint := integrableOn_Ioc_weightedHistorySpace (R := max a b) hg_meas hg_nn hg_cont hg_pos
    (le_max_of_le_left ha) σ
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_of_le_left ha)).mpr hint).mono_set
    (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨ha, le_max_left a b⟩)
      (Set.Icc_subset_uIcc ⟨hb, le_max_right a b⟩))

private lemma locallyIntegrableOn_weightedHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) (σ : WeightedHistorySpace g E) :
    LocallyIntegrableOn (σ : ℝ → E) (Set.Ioi (0 : ℝ)) volume := fun x hx ↦
  ⟨Set.Ioc 0 (x + 1), Filter.mem_of_superset
    (nhdsWithin_le_nhds (Ioo_mem_nhds (Set.mem_Ioi.mp hx) (lt_add_one x))) Set.Ioo_subset_Ioc_self,
    integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos
      (by linarith [Set.mem_Ioi.mp hx]) σ⟩

section NormedSpaceResolvent

variable [NormedSpace ℝ E]

private lemma norm_setIntegral_Ioc_le_weightedHistory
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {R : ℝ} (hR : 0 ≤ R) {A : Set ℝ}
    (hAR : A ⊆ Set.Ioc 0 R) (σ : WeightedHistorySpace g E) :
    ‖∫ s in A, σ s‖ ≤
      Real.sqrt (R / (exists_pos_min_on_Icc hg_cont hg_pos hR).choose) * ‖σ‖ := by
  set c := (exists_pos_min_on_Icc hg_cont hg_pos hR).choose
  have hc_pos : 0 < c := (exists_pos_min_on_Icc hg_cont hg_pos hR).choose_spec.1
  have hc := (exists_pos_min_on_Icc hg_cont hg_pos hR).choose_spec.2
  have hmem := memLp_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR σ
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) R)) := ⟨by simp⟩
  have h1 : ‖∫ s in A, σ s‖ ≤ ∫ s in Set.Ioc 0 R, ‖σ s‖ :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set (hmem.integrable one_le_two).norm
        (.of_forall fun _ ↦ norm_nonneg _) hAR.eventuallySubset)
  have hLp_eq : ∫ s in Set.Ioc 0 R, ‖σ s‖ ≤ Real.sqrt R * ‖hmem.toLp (σ : ℝ → E)‖ := by
    calc ∫ s in Set.Ioc 0 R, ‖σ s‖
        = ∫ s in Set.Ioc 0 R, ‖(hmem.toLp (σ : ℝ → E) : ℝ → E) s‖ :=
          integral_congr_ae (hmem.coeFn_toLp.symm.mono fun _ h ↦ congrArg norm h)
      _ ≤ (volume.restrict (Set.Ioc (0 : ℝ) R) Set.univ ^
            (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal * ‖hmem.toLp (σ : ℝ → E)‖ :=
          Lp.integral_norm_le_mul_norm _
      _ = Real.sqrt R * ‖hmem.toLp (σ : ℝ → E)‖ := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofNat,
            show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
            ENNReal.ofReal_rpow_of_nonneg hR (by norm_num),
            ENNReal.toReal_ofReal (Real.rpow_nonneg hR _), Real.sqrt_eq_rpow]
  have hbd : ‖hmem.toLp (σ : ℝ → E)‖ ≤ Real.sqrt c⁻¹ * ‖σ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [MemLp.norm_toLp_sq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)]
    have hmul_int := integrableOn_mul_norm_sq_weightedHistorySpace hg_meas
      (fun s hs ↦ hg_nn s hs.le) σ
    calc ∫ s in Set.Ioc 0 R, ‖σ s‖ ^ 2
        ≤ ∫ s in Set.Ioc 0 R, c⁻¹ * (g s * ‖σ s‖ ^ 2) := by
          refine setIntegral_mono_on (hmem.integrable_norm_pow two_ne_zero)
            ((hmul_int.mono_set (fun _ (hs : _ ∈ Set.Ioc 0 R) ↦ hs.1)).const_mul c⁻¹)
            measurableSet_Ioc fun s hs ↦ ?_
          rw [le_inv_mul_iff₀ hc_pos]
          exact mul_le_mul_of_nonneg_right (hc s (Set.Ioc_subset_Icc_self hs)) (sq_nonneg _)
      _ = c⁻¹ * ∫ s in Set.Ioc 0 R, g s * ‖σ s‖ ^ 2 := integral_const_mul _ _
      _ ≤ c⁻¹ * ‖σ‖ ^ 2 := by
          gcongr
          rw [norm_sq_weightedHistorySpace_eq hg_meas (fun s hs ↦ hg_nn s hs.le)]
          exact setIntegral_mono_set hmul_int
            ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
              mul_nonneg (hg_nn s (Set.mem_Ioi.mp hs).le) (sq_nonneg _))
            (Eventually.of_forall fun _ (hs : _ ∈ Set.Ioc 0 R) ↦ hs.1)
  exact h1.trans (hLp_eq.trans ((mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _)).trans_eq (by
    rw [← mul_assoc, ← Real.sqrt_mul hR, div_eq_mul_inv])))

private def resIntCLM
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {R : ℝ} (hR : 0 ≤ R) {A : Set ℝ}
    (hAR : A ⊆ Set.Ioc 0 R) :
    WeightedHistorySpace g E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦ ∫ s in A, σ s
      map_add' := fun σ₁ σ₂ ↦ by
        have hae : (σ₁ + σ₂ : WeightedHistorySpace g E) =ᵐ[volume.restrict A]
            fun s ↦ σ₁ s + σ₂ s :=
          ae_mono (Measure.restrict_mono (hAR.trans fun _ hs ↦ hs.1) le_rfl)
            (ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le)
              (Lp.coeFn_add σ₁ σ₂))
        rw [integral_congr_ae hae]
        exact integral_add
          ((integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR σ₁).mono_set hAR)
          ((integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR σ₂).mono_set hAR)
      map_smul' := fun r σ ↦ by
        have hae : (r • σ : WeightedHistorySpace g E) =ᵐ[volume.restrict A] fun s ↦ r • σ s :=
          ae_mono (Measure.restrict_mono (hAR.trans fun _ hs ↦ hs.1) le_rfl)
            (ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le)
              (Lp.coeFn_smul r σ))
        rw [RingHom.id_apply, integral_congr_ae hae, integral_smul] }
    (Real.sqrt (R / (exists_pos_min_on_Icc hg_cont hg_pos hR).choose))
    (norm_setIntegral_Ioc_le_weightedHistory hg_meas hg_nn hg_cont hg_pos hR hAR)

private lemma resIntCLM_apply
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {R : ℝ} (hR : 0 ≤ R) {A : Set ℝ}
    (hAR : A ⊆ Set.Ioc 0 R) (σ : WeightedHistorySpace g E) :
    resIntCLM hg_meas hg_nn hg_cont hg_pos hR hAR σ = ∫ s in A, σ s := by
  rw [resIntCLM]; rfl

private lemma integral_Ioc_ite_lt_eq_min {φ : ℝ → ℝ} {h hm : ℝ → E}
    (hhm : h =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] hm) {T s : ℝ} (hT : 0 ≤ T) (hs : 0 < s) :
    ∫ t in Set.Ioc 0 T, (if t < s then φ t • hm (s - t) else 0) =
      ∫ t in (0 : ℝ)..min T s, φ t • h (s - t) := by
  have hind : (fun t ↦ if t < s then φ t • hm (s - t) else 0) =
      (Set.Iio s).indicator (fun t ↦ φ t • hm (s - t)) := by
    ext t; by_cases hlt : t < s <;> simp [hlt]
  have heq : (Set.Iio s ∩ Set.Ioc 0 T : Set ℝ) =ᵐ[volume] Set.Ioc 0 (min T s) := by
    filter_upwards [volume.ae_ne s] with t (ht : t ≠ s)
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, le_min_iff]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨b, c, a.le⟩, fun ⟨a, b, c⟩ ↦ ⟨lt_of_le_of_ne c ht, a, b⟩⟩
  have hpre : (fun t : ℝ ↦ s - t) ⁻¹' Set.Ioo (s - min T s) s = Set.Ioo 0 (min T s) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;>
      constructor <;> linarith
  have hmp : MeasurePreserving (fun t : ℝ ↦ s - t)
      (volume.restrict (Set.Ioo 0 (min T s))) (volume.restrict (Set.Ioo (s - min T s) s)) := by
    rw [← hpre]
    exact (volume.measurePreserving_sub_left s).restrict_preimage_emb
      (MeasurableEquiv.subLeft s).measurableEmbedding (Set.Ioo (s - min T s) s)
  have hae := hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_mono (Measure.restrict_mono (fun _ (ht : _ ∈ Set.Ioo (s - min T s) s) ↦
      (sub_nonneg.mpr (min_le_right T s)).trans_lt ht.1) le_rfl) hhm.symm)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
  rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_congr_set heq, intervalIntegral.integral_of_le (le_min hT hs.le)]
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  dsimp only [Function.comp_apply] at ht; rw [ht]

private lemma integral_realOperator_Ioc_ae_eq [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : WeightedHistorySpace g E) :
    ((∫ t in Set.Ioc 0 T, φ t •
        (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).realOperator t h :
        WeightedHistorySpace g E) : ℝ → E) =ᵐ[volume.restrict (Set.Ioc 0 R)]
      fun s ↦ ∫ t in (0 : ℝ)..min T s, φ t • h (s - t) := by
  let S := weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay
  have hIoi_meas : AEStronglyMeasurable (h : ℝ → E) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Lp.aestronglyMeasurable h).mono_ac
      (ae_Ioi_of_weightedHistoryMeasure_ac hg_meas fun s hs ↦ hg_pos s hs.le)
  let hm : ℝ → E := hIoi_meas.mk h
  have hhm_ae : (h : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] hm := hIoi_meas.ae_eq_mk
  let F : ℝ → ℝ → E := fun t s ↦ if t < s then φ t • hm (s - t) else 0
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    StronglyMeasurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hφ.comp continuous_fst).stronglyMeasurable.smul
        (hIoi_meas.stronglyMeasurable_mk.comp_measurable (measurable_snd.sub measurable_fst)))
      stronglyMeasurable_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0 ⟨le_rfl, hT⟩)
  have hm_int_R : IntegrableOn hm (Set.Ioc 0 R) volume :=
    (integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR h).congr_fun_ae
      (ae_mono restrict_Ioc_le_Ioi hhm_ae)
  have hmp_sub_Ioc : ∀ t : ℝ, MeasurePreserving (fun s : ℝ ↦ s - t)
      (volume.restrict (Set.Ioc t R)) (volume.restrict (Set.Ioc 0 (R - t))) := fun t ↦ by
    have hpre : (fun s : ℝ ↦ s - t) ⁻¹' Set.Ioc 0 (R - t) = Set.Ioc t R := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;>
        constructor <;> linarith
    rw [← hpre]
    exact (measurePreserving_sub_right volume t).restrict_preimage_emb
      (MeasurableEquiv.subRight t).measurableEmbedding (Set.Ioc 0 (R - t))
  have hF_slice_int : ∀ t ∈ Set.Ioc 0 T, Integrable (F t) (volume.restrict (Set.Ioc 0 R)) := by
    intro t ht
    have hsub_int := (((hmp_sub_Ioc t).integrable_comp_emb
      (MeasurableEquiv.subRight t).measurableEmbedding).mpr
      (hm_int_R.mono_set (Set.Ioc_subset_Ioc le_rfl (sub_le_self R ht.1.le)))).smul (φ t)
    have hind : Integrable ((Set.Ioc t R).indicator (fun s ↦ φ t • hm (s - t)))
        (volume.restrict (Set.Ioc 0 R)) := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      unfold IntegrableOn
      rw [Measure.restrict_restrict measurableSet_Ioc]
      exact hsub_int.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    refine hind.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hlt : t < s
    · simp [F, hlt, Set.indicator_of_mem (show s ∈ Set.Ioc t R from ⟨hlt, hs.2⟩)]
    · simp [F, hlt, show s ∉ Set.Ioc t R from fun h' ↦ hlt h'.1]
  have hF_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 R))) := by
    rw [integrable_prod_iff hF_sm.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hF_slice_int t ht, ?_⟩
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp⟩
    refine (integrable_const (C * ∫ τ in Set.Ioc 0 R, ‖hm τ‖)).mono'
      hF_sm.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ s in Set.Ioc 0 R, ‖F t s‖
        ≤ ∫ s in Set.Ioc 0 R, (Set.Ioc t R).indicator (fun s ↦ C * ‖hm (s - t)‖) s := by
          refine setIntegral_mono_on (hF_slice_int t ht).norm ?_ measurableSet_Ioc fun s hs ↦ ?_
          · unfold IntegrableOn
            rw [integrable_indicator_iff measurableSet_Ioc]
            unfold IntegrableOn
            rw [Measure.restrict_restrict measurableSet_Ioc]
            exact ((((hmp_sub_Ioc t).integrable_comp_emb
              (MeasurableEquiv.subRight t).measurableEmbedding).mpr
              (hm_int_R.mono_set (Set.Ioc_subset_Ioc le_rfl
                (sub_le_self R ht.1.le))).norm).const_mul C).mono_measure
              (Measure.restrict_mono Set.inter_subset_left le_rfl)
          · by_cases hlt : t < s
            · simp only [F, hlt, ↓reduceIte, norm_smul, Real.norm_eq_abs,
                Set.indicator_of_mem (show s ∈ Set.Ioc t R from ⟨hlt, hs.2⟩)]
              exact mul_le_mul_of_nonneg_right (hC t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)
            · simp [F, hlt, show s ∉ Set.Ioc t R from fun h' ↦ hlt h'.1]
      _ ≤ C * ∫ τ in Set.Ioc 0 R, ‖hm τ‖ := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc ht.1.le le_rfl),
            integral_const_mul,
            (hmp_sub_Ioc t).integral_comp (MeasurableEquiv.subRight t).measurableEmbedding
              (fun τ ↦ ‖hm τ‖)]
          have hmono : ∫ τ in Set.Ioc 0 (R - t), ‖hm τ‖ ≤ ∫ τ in Set.Ioc 0 R, ‖hm τ‖ :=
            setIntegral_mono_set hm_int_R.norm (.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ (hs : _ ∈ Set.Ioc 0 (R - t)) ↦
                ⟨hs.1, hs.2.trans (sub_le_self R ht.1.le)⟩)
          exact mul_le_mul_of_nonneg_left hmono hC_nn
  have hG_int : Integrable (fun s ↦ ∫ t in (0 : ℝ)..min T s, φ t • h (s - t))
      (volume.restrict (Set.Ioc 0 R)) :=
    hF_prod.integral_prod_right.congr ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      integral_Ioc_ite_lt_eq_min hhm_ae hT hs.1)
  have hLHS_int := integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR
    (∫ t in Set.Ioc 0 T, φ t • S.realOperator t h)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hLHS_int hG_int fun B hB _ ↦ ?_
  let A : Set ℝ := B ∩ Set.Ioc 0 R
  have hA_meas : MeasurableSet A := hB.inter measurableSet_Ioc
  have hAR : A ⊆ Set.Ioc 0 R := Set.inter_subset_right
  have hB_eq : ∀ ψ : ℝ → E, ∫ s in B, ψ s ∂volume.restrict (Set.Ioc 0 R) = ∫ s in A, ψ s :=
    fun ψ ↦ by rw [Measure.restrict_restrict hB]
  rw [hB_eq, hB_eq]
  let Φ : WeightedHistorySpace g E →L[ℝ] E := resIntCLM hg_meas hg_nn hg_cont hg_pos hR hAR
  have hS_int : IntegrableOn (fun t ↦ φ t • S.realOperator t h) (Set.Ioc 0 T) volume :=
    ((hφ.continuousOn.smul (S.continuous_realOperator_apply h).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← resIntCLM_apply hg_meas hg_nn hg_cont hg_pos hR hAR, ← Φ.integral_comp_comm hS_int]
  have hleft : ∫ t in Set.Ioc 0 T, Φ (φ t • S.realOperator t h) =
      ∫ t in Set.Ioc 0 T, ∫ s in A, F t s := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [map_smul]
    dsimp only [Φ]
    rw [resIntCLM_apply, ← integral_smul]
    refine integral_congr_ae ?_
    have hcomp_hm := (measurePreserving_sub_Ioi_gen t).quasiMeasurePreserving.ae_eq_comp hhm_ae
    filter_upwards [ae_mono (Measure.restrict_mono (hAR.trans fun _ hs ↦ hs.1) le_rfl)
        (ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le)
          (coeFn_weightedHistoryShiftSemigroup_realOperator hg_meas hg_nn hg_int hlam hg_decay
            ht.1.le h)),
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp hcomp_hm),
      ae_restrict_mem hA_meas] with s hs_op hs_hm _
    rw [hs_op]; dsimp only [F]; split_ifs with hlt
    · have h_s := hs_hm hlt; dsimp only [Function.comp_apply] at h_s; rw [h_s]
    · simp
  rw [hleft, integral_integral_swap (hF_prod.mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_mono hAR le_rfl)))]
  exact setIntegral_congr_fun hA_meas fun s hs ↦ integral_Ioc_ite_lt_eq_min hhm_ae hT (hAR hs).1

/-- **Explicit Volterra resolvent formula** for `weightedHistoryShiftSemigroup`: for every
`μ > -(lam / 2)`, `LinearPMap.resolvent S.generator μ f` acts a.e. on `(0, ∞)` by
`s ↦ Real.exp (-μ * s) • ∫ τ in 0..s, Real.exp (μ * τ) • f τ`. -/
theorem resolvent_weightedHistoryShiftSemigroup_ae_eq [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {μ : ℝ} (hμ : -(lam / 2) < μ) (f : WeightedHistorySpace g E) :
    (LinearPMap.resolvent
        (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).generator μ f :
      ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun s ↦ Real.exp (-μ * s) • ∫ τ in (0 : ℝ)..s, Real.exp (μ * τ) • f τ := by
  let S := weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay
  have hb := hasGrowthBound_weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
    hg_decay
  rw [S.generator_resolvent_eq hb hμ, S.resolvent_apply hb μ hμ f]
  refine ae_Ioi_of_forall_Ioc fun n ↦ ?_
  set R : ℝ := (n : ℝ) + 1
  have hR : 0 ≤ R := by positivity
  have hres_int := S.integrableOn_resolvent_integrand hb μ hμ f
  have hloc_int : IntegrableOn (fun t ↦ Real.exp (-(μ * t)) • S.realOperator t f)
      (Set.Ioc 0 R) volume :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul
      (S.continuous_realOperator_apply f).continuousOn).integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hEq1 : ((∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(μ * t)) • S.realOperator t f : WeightedHistorySpace g E) : ℝ → E) =ᵐ[
      volume.restrict (Set.Ioc 0 R)]
      ((∫ t in Set.Ioc 0 R,
        Real.exp (-(μ * t)) • S.realOperator t f : WeightedHistorySpace g E) : ℝ → E) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR _)
      (integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR _) fun B hB _ ↦ ?_
    let A : Set ℝ := B ∩ Set.Ioc 0 R
    have hAR : A ⊆ Set.Ioc 0 R := Set.inter_subset_right
    have hB_eq : ∀ ψ : ℝ → E, ∫ s in B, ψ s ∂volume.restrict (Set.Ioc 0 R) = ∫ s in A, ψ s :=
      fun ψ ↦ by rw [Measure.restrict_restrict hB]
    rw [hB_eq, hB_eq]
    let Φ : WeightedHistorySpace g E →L[ℝ] E := resIntCLM hg_meas hg_nn hg_cont hg_pos hR hAR
    rw [← resIntCLM_apply hg_meas hg_nn hg_cont hg_pos hR hAR,
      ← resIntCLM_apply hg_meas hg_nn hg_cont hg_pos hR hAR]
    change Φ _ = Φ _
    rw [← Φ.integral_comp_comm hres_int, ← Φ.integral_comp_comm hloc_int]
    have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ht ↦ (le_or_gt t R).imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hR.trans_lt h2)⟩
    have hΦ_int : IntegrableOn (fun t ↦ Φ (Real.exp (-(μ * t)) • S.realOperator t f))
        (Set.Ioi 0) volume := Φ.integrable_comp hres_int
    rw [hIoi_split, setIntegral_union
        (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 R) (h2 : _ ∈ Set.Ioi R) ↦
          not_lt_of_ge h1.2 h2)
      measurableSet_Ioi (hΦ_int.mono_set (fun _ (h : _ ∈ Set.Ioc 0 R) ↦ h.1))
      (hΦ_int.mono_set (fun _ (h : _ ∈ Set.Ioi R) ↦ hR.trans_lt h))]
    have hzero : ∫ t in Set.Ioi R, Φ (Real.exp (-(μ * t)) • S.realOperator t f) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [map_smul]
      have hA_zero : (S.realOperator t f : ℝ → E) =ᵐ[volume.restrict A] 0 := by
        filter_upwards [ae_mono (Measure.restrict_mono (hAR.trans fun _ hs ↦ hs.1) le_rfl)
            (ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le)
              (coeFn_weightedHistoryShiftSemigroup_realOperator hg_meas hg_nn hg_int hlam hg_decay
                (hR.trans (Set.mem_Ioi.mp ht).le) f)),
          ae_restrict_mem (hB.inter measurableSet_Ioc)] with s hs hmem
        have hnot : ¬ t < s := not_lt.mpr ((hAR hmem).2.trans (Set.mem_Ioi.mp ht).le)
        rw [hs, ite_eq_right_iff.mpr fun hlt ↦ (hnot hlt).elim]; rfl
      dsimp only [Φ]
      rw [resIntCLM_apply, integral_congr_ae hA_zero]; simp
    rw [hzero, add_zero]
  have hEq2 := integral_realOperator_Ioc_ae_eq hg_meas hg_nn hg_int hlam hg_decay hg_cont hg_pos
    hR hR (φ := fun t ↦ Real.exp (-(μ * t))) (by fun_prop) f
  filter_upwards [hEq1, hEq2, ae_restrict_mem measurableSet_Ioc] with s h1 h2 hs
  have hrew : ∫ t in (0 : ℝ)..s, Real.exp (-(μ * t)) • (f : ℝ → E) (s - t) =
      ∫ t in (0 : ℝ)..s, Real.exp (-μ * s) • (Real.exp (μ * (s - t)) • (f : ℝ → E) (s - t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [smul_smul, ← Real.exp_add]; congr 2; ring
  rw [h1, h2, min_eq_right hs.2, hrew, intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_sub_left (fun τ ↦ Real.exp (μ * τ) • (f : ℝ → E) τ) s,
    sub_self, sub_zero]

/-! ### 2. Exact Sobolev & zero-trace generator domain and constant-history coupling -/

/-- A Volterra primitive `σ(s) = ∫ τ in 0..s, w τ` with `σ, w ∈ WeightedHistorySpace g E`
belongs to `S.domain` and satisfies `S.generator ⟨σ, _⟩ = -w`. -/
theorem exists_mem_domain_and_generator_eq_neg_of_primitive [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {σ w : WeightedHistorySpace g E}
    (hσ : (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ ∫ τ in (0 : ℝ)..s, w τ) :
    ∃ hdom : σ ∈ (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
        hg_decay).domain,
      (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay).generator
        ⟨σ, (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
          hg_decay).generator_domain.symm ▸ hdom⟩ = -w := by
  let S := weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay
  have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t σ - σ)) (𝓝[>] 0) (𝓝 (-w)) := by
    refine (S.tendsto_average_orbit_zero w).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← smul_neg]
    congr 1
    apply Lp.ext
    refine ae_weightedHistoryMeasure_of_ae_Ioi (ae_Ioi_of_forall_Ioc fun n ↦ ?_)
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 ≤ R := by positivity
    have hcomp_σ := (measurePreserving_sub_Ioi_gen t).quasiMeasurePreserving.ae_eq_comp hσ
    have h_lhs := (Lp.coeFn_sub (S.realOperator t σ) σ).trans
      ((coeFn_weightedHistoryShiftSemigroup_realOperator hg_meas hg_nn hg_int hlam hg_decay
        ht.le σ).sub EventuallyEq.rfl)
    have h_lhs_Ioc : ((S.realOperator t σ - σ : WeightedHistorySpace g E) : ℝ → E) =ᵐ[
        volume.restrict (Set.Ioc 0 R)] fun s ↦ (if t < s then σ (s - t) else 0) - σ s :=
      ae_mono restrict_Ioc_le_Ioi
        (ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le) h_lhs)
    have h_rhs_Ioc : ((- ∫ u in Set.Ioc 0 t, S.realOperator u w : WeightedHistorySpace g E) :
        ℝ → E) =ᵐ[volume.restrict (Set.Ioc 0 R)]
        fun s ↦ - ∫ u in (0 : ℝ)..min t s, (1 : ℝ) • w (s - u) := by
      have hneg := ae_mono (restrict_Ioc_le_Ioi (R := R))
        (ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le)
          (Lp.coeFn_neg (∫ u in Set.Ioc 0 t, S.realOperator u w)))
      have hint := integral_realOperator_Ioc_ae_eq hg_meas hg_nn hg_int hlam hg_decay hg_cont
        hg_pos hR ht.le (φ := fun _ : ℝ ↦ (1 : ℝ)) continuous_const w
      have h1_smul : ∫ u in Set.Ioc 0 t, (1 : ℝ) • S.realOperator u w =
          ∫ u in Set.Ioc 0 t, S.realOperator u w := by simp_rw [one_smul]
      rw [h1_smul] at hint
      filter_upwards [hneg, hint] with s h1 h2
      simp only [Pi.neg_apply] at h1 ⊢; rw [h1, h2]
    filter_upwards [h_lhs_Ioc, h_rhs_Ioc, ae_mono restrict_Ioc_le_Ioi hσ,
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp hcomp_σ),
      ae_restrict_mem measurableSet_Ioc] with s h1 h2 hσs hσsub hs
    rw [h1, h2, hσs]
    simp only [one_smul]
    rw [intervalIntegral.integral_comp_sub_left (w : ℝ → E) s]
    by_cases hlt : t < s
    · have hsub_s := hσsub hlt
      dsimp only [Function.comp_apply] at hsub_s
      simp only [hlt, ↓reduceIte, hsub_s, min_eq_left hlt.le, sub_zero]
      rw [← intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos le_rfl hs.1.le w)
        (intervalIntegrable_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos le_rfl
          (sub_pos.mpr hlt).le w), neg_sub]
    · simp only [hlt, ↓reduceIte, zero_sub, min_eq_right (not_lt.mp hlt), sub_self, sub_zero]
  have hdom : σ ∈ S.domain := (S.mem_domain_iff_tendsto σ).mpr ⟨-w, htend⟩
  exact ⟨hdom, S.generator_eq_of_tendsto hdom htend⟩

private lemma primitive_eq_of_hasWeakLineDerivOn
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ s ≥ 0, 0 < g s) {σ : WeightedHistorySpace g E} {v : ℝ → E}
    {w : WeightedHistorySpace g E} (hv_cont : ContinuousOn v (Set.Ici 0)) (hv0 : v 0 = 0)
    (hσ_v : (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] v)
    (hweak : HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ v w 1) :
    (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ ∫ τ in (0 : ℝ)..s, w τ := by
  filter_upwards [hσ_v, ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
  rw [hs]
  have hR : 0 < max s 1 + 1 := by positivity
  have hw_Ioo : IntegrableOn (w : ℝ → E) (Set.Ioo 0 (max s 1 + 1)) volume :=
    (integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR.le w).mono_set
      Set.Ioo_subset_Ioc_self
  have hftc := (hweak.mono (Ω' := ⟨Set.Ioo 0 (max s 1 + 1), isOpen_Ioo⟩)
    (fun _ hx ↦ hx.1)).integral_eq_sub hw_Ioo (hv_cont.mono Set.Icc_subset_Ici_self)
    EventuallyEq.rfl (Set.left_mem_Icc.mpr hR.le)
    (show s ∈ Set.Icc 0 (max s 1 + 1) from ⟨hs_pos.le, by linarith [le_max_left s 1]⟩)
  rw [hv0, sub_zero] at hftc
  exact hftc.symm

private lemma hasWeakLineDerivOn_resolvent_one_aux [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {σ : WeightedHistorySpace g E}
    (hσ : σ ∈ (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).domain) :
    let S := weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay
    let w : WeightedHistorySpace g E := -S.generator ⟨σ, S.generator_domain.symm ▸ hσ⟩
    let v : ℝ → E := fun s ↦ Real.exp (-s) • ∫ τ in (0 : ℝ)..s, Real.exp τ • (σ τ + w τ)
    ContinuousOn v (Set.Ici 0) ∧ v 0 = 0 ∧
      (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] v ∧
      HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ v w 1 := by
  let S := weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay
  let w : WeightedHistorySpace g E := -S.generator ⟨σ, S.generator_domain.symm ▸ hσ⟩
  let G : ℝ → E := fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp τ • (σ τ + w τ)
  let v : ℝ → E := fun s ↦ Real.exp (-s) • G s
  have h1_res : -(lam / 2) < (1 : ℝ) := by linarith
  have hμ1 := mem_resolventSet_generator_weightedHistoryShiftSemigroup (E := E)
    hg_meas hg_nn hg_int hlam hg_decay h1_res
  have hσ_eq : σ = LinearPMap.resolvent S.generator 1 (σ + w) := by
    have hinv := LinearPMap.resolvent_smul_sub_apply hμ1 ⟨σ, S.generator_domain.symm ▸ hσ⟩
    rw [one_smul, show S.generator ⟨σ, _⟩ = -w from (neg_neg _).symm, sub_neg_eq_add] at hinv
    exact hinv.symm
  have hf_ae : ((σ + w : WeightedHistorySpace g E) : ℝ → E) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun τ ↦ σ τ + w τ :=
    ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le) (Lp.coeFn_add σ w)
  have hσ_v : (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] v := by
    have hres := resolvent_weightedHistoryShiftSemigroup_ae_eq (E := E) hg_meas hg_nn hg_int
      hlam hg_decay hg_cont hg_pos h1_res (σ + w)
    rw [← hσ_eq] at hres
    filter_upwards [hres, ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
    rw [hs]; dsimp only [v, G]; simp only [one_mul, neg_mul]; congr 1
    rw [intervalIntegral.integral_of_le hs_pos.le, intervalIntegral.integral_of_le hs_pos.le]
    exact integral_congr_ae ((hf_ae.filter_mono (ae_mono (Measure.restrict_mono
      (fun _ (hτ : _ ∈ Set.Ioc 0 s) ↦ hτ.1) le_rfl))).mono fun _ hτ ↦ by
      dsimp only at hτ ⊢; rw [hτ])
  have hint_exp : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun τ ↦ Real.exp τ • (σ τ + w τ))
      (Set.Ioo 0 R) volume := fun R hR ↦ by
    have hadd_Icc : IntegrableOn (fun τ ↦ σ τ + w τ) (Set.Icc 0 R) volume := by
      unfold IntegrableOn
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR σ).add
        (integrableOn_Ioc_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos hR w)
    exact (hadd_Icc.continuousOn_smul Real.continuous_exp.continuousOn isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hv_cont : ContinuousOn v (Set.Ici 0) := by
    intro x hx
    have hR : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
    have hv_Icc : ContinuousOn v (Set.Icc 0 (x + 1)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.smul
        (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
          (hint_exp (x + 1) hR.le) (Set.left_mem_Icc.mpr hR.le))
    have hnhds : Set.Icc 0 (x + 1) ∈ 𝓝[Set.Ici 0] x :=
      inter_mem_nhdsWithin (Set.Ici 0) (Iic_mem_nhds (lt_add_one x))
    exact (hv_Icc.continuousWithinAt ⟨Set.mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hweak : HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ v w 1 := by
    refine (hasWeakLineDerivOn_iff
      ((hv_cont.mono Set.Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi)
      (locallyIntegrableOn_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos w)).mpr
      fun φ hφ hφc hφs ↦ ?_
    obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Set.Ioo 0 R := by
      rcases (tsupport φ).eq_empty_or_nonempty with h_emp | ⟨x₀, hx₀⟩
      · exact ⟨1, zero_lt_one, by simp [h_emp]⟩
      · have hx₀_pos : 0 < x₀ := hφs hx₀
        have hle := le_csSup hφc.isCompact.bddAbove hx₀
        exact ⟨sSup (tsupport φ) + 1, by linarith, fun x hx ↦
          ⟨hφs hx, (le_csSup hφc.isCompact.bddAbove hx).trans_lt (lt_add_one _)⟩⟩
    let ψ : ℝ → ℝ := fun s ↦ φ s * Real.exp (-s)
    have hψ : ContDiff ℝ 1 ψ := (hφ.of_le (by simp)).mul (by fun_prop)
    have hφ_out : ∀ s ∉ Set.Ioo 0 R, φ s = 0 :=
      fun s hs ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hs (hR_sub h)
    have hφ'_out : ∀ s ∉ Set.Ioo 0 R, deriv φ s = 0 := fun s hs ↦
      Function.notMem_support.mp fun h ↦ hs (hR_sub (support_deriv_subset h))
    have hG_ii : IntervalIntegrable (fun τ ↦ Real.exp τ • (σ τ + w τ)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR_pos.le).mpr (hint_exp R hR_pos.le)
    have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hR_pos.le
      hψ hG_ii
    have hψR : ψ R = 0 := by simp [ψ, hφ_out R (by simp)]
    have hψ_deriv : ∀ s : ℝ, deriv ψ s = deriv φ s * Real.exp (-s) - φ s * Real.exp (-s) :=
      fun s ↦ by
        have h1 := ((hφ.differentiable (by simp)) s).hasDerivAt
        have h2 := (hasDerivAt_neg s).exp
        have hmul : HasDerivAt (fun u ↦ φ u * Real.exp (-u))
            (deriv φ s * Real.exp (-s) + φ s * (Real.exp (-s) * -1)) s := h1.mul h2
        simpa [ψ, sub_eq_add_neg, mul_comm, mul_assoc] using hmul.deriv
    have hLHS_eq : ∫ s, lineDeriv ℝ φ s 1 • v s =
        ∫ s in (0 : ℝ)..R, (deriv φ s * Real.exp (-s)) • G s := by
      have hsupp_l : ∫ s in (0 : ℝ)..R, deriv φ s • v s = ∫ s, deriv φ s • v s := by
        rw [intervalIntegral.integral_of_le hR_pos.le]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          simp [hφ'_out s (fun h ↦ hs (Set.Ioo_subset_Ioc_self h))]
      have hld : ∀ s : ℝ, lineDeriv ℝ φ s 1 = deriv φ s := fun s ↦ by
        rw [((hφ.differentiable (by simp)) s).lineDeriv_eq_fderiv, fderiv_eq_smul_deriv, one_smul]
      simp_rw [hld, ← hsupp_l]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [v]; rw [smul_smul]
    have hsub_eq : ∫ s in (0 : ℝ)..R, (deriv φ s * Real.exp (-s)) • G s =
        (∫ s in (0 : ℝ)..R, deriv ψ s • G s) + ∫ s in (0 : ℝ)..R, φ s • v s := by
      have hG_cont : ContinuousOn G (Set.uIcc 0 R) := by
        rw [Set.uIcc_of_le hR_pos.le]
        exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
          (hint_exp R hR_pos.le) (Set.left_mem_Icc.mpr hR_pos.le)
      have hadd : ∫ s in (0 : ℝ)..R, (deriv ψ s • G s + φ s • v s) =
          (∫ s in (0 : ℝ)..R, deriv ψ s • G s) + ∫ s in (0 : ℝ)..R, φ s • v s :=
        intervalIntegral.integral_add (μ := volume)
          ((hψ.continuous_deriv le_rfl).continuousOn.smul hG_cont).intervalIntegrable
          (hφ.continuous.continuousOn.smul
            (hv_cont.mono (Set.uIcc_of_le hR_pos.le ▸ Set.Icc_subset_Ici_self))).intervalIntegrable
      rw [← hadd]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hψ_deriv s, sub_smul]; dsimp only [v]; rw [← smul_smul]; module
    have hRHS_eq : ∫ s in (0 : ℝ)..R, ψ s • (Real.exp s • (σ s + w s)) =
        (∫ s in (0 : ℝ)..R, φ s • v s) + ∫ s, φ s • w s := by
      have hsupp_w : ∫ s in (0 : ℝ)..R, φ s • w s = ∫ s, φ s • w s := by
        rw [intervalIntegral.integral_of_le hR_pos.le]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          simp [hφ_out s (fun h ↦ hs (Set.Ioo_subset_Ioc_self h))]
      have hσ_v_eq : ∫ s in (0 : ℝ)..R, φ s • σ s = ∫ s in (0 : ℝ)..R, φ s • v s := by
        rw [intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hR_pos.le]
        exact integral_congr_ae ((hσ_v.filter_mono (ae_mono restrict_Ioc_le_Ioi)).mono
          fun _ h ↦ by dsimp only at h ⊢; rw [h])
      dsimp only [v] at hσ_v_eq ⊢
      rw [← hsupp_w, ← hσ_v_eq, ← intervalIntegral.integral_add
        ((intervalIntegrable_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos le_rfl
          hR_pos.le σ).continuousOn_smul hφ.continuous.continuousOn)
        ((intervalIntegrable_weightedHistorySpace hg_meas hg_nn hg_cont hg_pos le_rfl
          hR_pos.le w).continuousOn_smul hφ.continuous.continuousOn)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [ψ]
      rw [smul_smul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, smul_add]
    rw [hLHS_eq, hsub_eq, hibp, hψR, zero_smul, zero_sub, hRHS_eq]
    abel
  exact ⟨hv_cont, by simp, hσ_v, hweak⟩

/-- **Exact Sobolev & zero-trace generator domain characterization**:
`σ ∈ S.domain` iff there exists `w : WeightedHistorySpace g E` such that
`σ =ᵐ[volume.restrict (Set.Ioi 0)] fun s ↦ ∫ τ in 0..s, w τ`. -/
theorem mem_weightedHistoryShiftSemigroup_domain_iff [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    (σ : WeightedHistorySpace g E) :
    σ ∈ (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).domain ↔
      ∃ w : WeightedHistorySpace g E,
        (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ ∫ τ in (0 : ℝ)..s, w τ := by
  constructor
  · intro hσ
    obtain ⟨hv_cont, hv0, hσ_v, hweak⟩ :=
      hasWeakLineDerivOn_resolvent_one_aux hg_meas hg_nn hg_int hlam hg_decay hg_cont hg_pos hσ
    exact ⟨_, primitive_eq_of_hasWeakLineDerivOn hg_meas hg_nn hg_cont hg_pos hv_cont hv0 hσ_v
      hweak⟩
  · rintro ⟨w, hw⟩
    exact (exists_mem_domain_and_generator_eq_neg_of_primitive hg_meas hg_nn hg_int hlam hg_decay
      hg_cont hg_pos hw).1

/-- Exact formula for the generator on a Volterra primitive `σ(s) = ∫ τ in 0..s, w τ`:
`S.generator ⟨σ, _⟩ = -w`. -/
theorem weightedHistoryShiftSemigroup_generator_eq_neg_of_primitive [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {σ w : WeightedHistorySpace g E}
    (hσ : (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ ∫ τ in (0 : ℝ)..s, w τ)
    (hdom : σ ∈ (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
      hg_decay).generator.domain) :
    (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).generator ⟨σ, hdom⟩ = -w :=
  (exists_mem_domain_and_generator_eq_neg_of_primitive hg_meas hg_nn hg_int hlam hg_decay hg_cont
    hg_pos hσ).2

/-- **Weak-derivative & zero-trace characterization of `S.domain`**: `σ ∈ S.domain` iff `σ` admits
a continuous representative `v` on `[0, ∞)` with `v 0 = 0` and weak line derivative
`HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ v w 1` for some `w ∈ WeightedHistorySpace g E`.
-/
theorem mem_weightedHistoryShiftSemigroup_domain_iff_hasWeakLineDerivOn [CompleteSpace E]
    {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    (σ : WeightedHistorySpace g E) :
    σ ∈ (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).domain ↔
      ∃ (v : ℝ → E) (w : WeightedHistorySpace g E),
        ContinuousOn v (Set.Ici 0) ∧ v 0 = 0 ∧
        (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] v ∧
        HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ v w 1 := by
  constructor
  · intro hσ
    obtain ⟨hv_cont, hv0, hσ_v, hweak⟩ :=
      hasWeakLineDerivOn_resolvent_one_aux hg_meas hg_nn hg_int hlam hg_decay hg_cont hg_pos hσ
    exact ⟨_, _, hv_cont, hv0, hσ_v, hweak⟩
  · rintro ⟨v, w, hv_cont, hv0, hσ_v, hweak⟩
    exact (mem_weightedHistoryShiftSemigroup_domain_iff hg_meas hg_nn hg_int hlam hg_decay hg_cont
      hg_pos σ).mpr ⟨w, primitive_eq_of_hasWeakLineDerivOn hg_meas hg_nn hg_cont hg_pos hv_cont hv0
      hσ_v hweak⟩

/-- Action of `S.generator` from a continuous representative `v` with `v 0 = 0` and weak line
derivative `w ∈ WeightedHistorySpace g E`: `σ ∈ S.domain` and `S.generator ⟨σ, _⟩ = -w`. -/
theorem weightedHistoryShiftSemigroup_generator_eq_neg_of_hasWeakLineDerivOn [CompleteSpace E]
    {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {σ : WeightedHistorySpace g E} {v : ℝ → E} {w : WeightedHistorySpace g E}
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hv0 : v 0 = 0)
    (hσ_v : (σ : ℝ → E) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] v)
    (hweak : HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ v w 1) :
    ∃ hdom : σ ∈ (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
        hg_decay).domain,
      (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay).generator
        ⟨σ, (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
          hg_decay).generator_domain.symm ▸ hdom⟩ = -w :=
  exists_mem_domain_and_generator_eq_neg_of_primitive hg_meas hg_nn hg_int hlam hg_decay hg_cont
    hg_pos (primitive_eq_of_hasWeakLineDerivOn hg_meas hg_nn hg_cont hg_pos hv_cont hv0 hσ_v hweak)

/-- Constant-history resolvent formula: for `μ > 0` and `v : E`,
`R(μ, A) (weightedHistoryConst v) =ᵐ[Ioi 0] fun s ↦ ((1 - Real.exp (-μ * s)) / μ) • v`. -/
theorem resolvent_weightedHistoryShiftSemigroup_const_ae_eq [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {μ : ℝ} (hμ : 0 < μ) (v : E) :
    (LinearPMap.resolvent
        (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).generator μ
        (weightedHistoryConst (fun s hs ↦ hg_nn s hs.le) hg_int v) : ℝ → E) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun s ↦ ((1 - Real.exp (-μ * s)) / μ) • v := by
  have hμ_gt : -(lam / 2) < μ := (neg_nonpos.mpr (div_nonneg hlam zero_le_two)).trans_lt hμ
  have hres := resolvent_weightedHistoryShiftSemigroup_ae_eq (E := E) hg_meas hg_nn hg_int hlam
    hg_decay hg_cont hg_pos hμ_gt (weightedHistoryConst (fun s hs ↦ hg_nn s hs.le) hg_int v)
  have hconst_ae : (weightedHistoryConst (fun s hs ↦ hg_nn s hs.le) hg_int v : ℝ → E) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun _ ↦ v :=
    ae_Ioi_of_ae_weightedHistoryMeasure hg_meas (fun s hs ↦ hg_pos s hs.le)
      (coeFn_weightedHistoryConst (fun s hs ↦ hg_nn s hs.le) hg_int v)
  filter_upwards [hres, ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
  rw [hs]
  have hint_eq : ∫ τ in (0 : ℝ)..s,
      Real.exp (μ * τ) • (weightedHistoryConst (fun s hs ↦ hg_nn s hs.le) hg_int v) τ =
      ∫ τ in (0 : ℝ)..s, Real.exp (μ * τ) • v := by
    rw [intervalIntegral.integral_of_le hs_pos.le, intervalIntegral.integral_of_le hs_pos.le]
    exact integral_congr_ae ((hconst_ae.filter_mono (ae_mono (Measure.restrict_mono
      (fun _ (hτ : _ ∈ Set.Ioc 0 s) ↦ hτ.1) le_rfl))).mono fun _ h ↦ by
      dsimp only at h ⊢; rw [h])
  have hexp_int : ∫ τ in (0 : ℝ)..s, Real.exp (μ * τ) = (Real.exp (μ * s) - 1) / μ := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun τ ↦ Real.exp (μ * τ) / μ) (Real.exp (μ * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (μ * τ)) (Real.exp (μ * x) * (0 * x + μ * 1)) x :=
        ((hasDerivAt_const x μ).mul (hasDerivAt_id x)).exp
      simpa [mul_div_cancel_right₀ _ hμ.ne'] using h1.div_const μ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [sub_div]
  rw [hint_eq, intervalIntegral.integral_smul_const, smul_smul, hexp_int]
  congr 1
  have hexp_mul : Real.exp (-μ * s) * Real.exp (μ * s) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  field_simp [hμ.ne']
  rw [← neg_mul]; linear_combination hexp_mul

/-- Nonnegativity of the Laplace-resolvent scalar coupling integral
`∫ s in Ioi 0, g s * ((1 - Real.exp (-μ * s)) / μ)` for `μ > 0`. -/
theorem integral_mul_one_sub_exp_div_nonneg (hg_nn : ∀ s > 0, 0 ≤ g s) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ ∫ s in Set.Ioi (0 : ℝ), g s * ((1 - Real.exp (-μ * s)) / μ) := by
  refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
  have hexp : Real.exp (-μ * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_nonpos]; exact mul_nonneg hμ.le hs.le)
  exact mul_nonneg (hg_nn s hs) (div_nonneg (sub_nonneg.mpr hexp) hμ.le)

/-- Constant-history coupling evaluation:
`weightedHistoryCouple (R(μ, A) (weightedHistoryConst v)) = (∫ g(s) (1 - e^{-μ s}) / μ) • v`. -/
theorem weightedHistoryCouple_resolvent_const [CompleteSpace E] {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ s ≥ 0, 0 < g s)
    {μ : ℝ} (hμ : 0 < μ) (v : E) :
    weightedHistoryCouple (fun s hs ↦ hg_nn s hs.le) hg_int
      (LinearPMap.resolvent
        (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).generator μ
        (weightedHistoryConst (fun s hs ↦ hg_nn s hs.le) hg_int v)) =
      (∫ s in Set.Ioi (0 : ℝ), g s * ((1 - Real.exp (-μ * s)) / μ)) • v := by
  rw [weightedHistoryCouple_apply]
  have hres := resolvent_weightedHistoryShiftSemigroup_const_ae_eq hg_meas hg_nn hg_int hlam
    hg_decay hg_cont hg_pos hμ v
  have hcongr : (fun s ↦ g s • (LinearPMap.resolvent
      (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).generator μ
      (weightedHistoryConst (fun s hs ↦ hg_nn s hs.le) hg_int v)) s) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun s ↦ (g s * ((1 - Real.exp (-μ * s)) / μ)) • v := by
    filter_upwards [hres] with s hs
    rw [hs, smul_smul]
  rw [integral_congr_ae hcongr, integral_smul_const]

end NormedSpaceResolvent

end ResolventAndDomain

/-! ### 3. Concrete non-vacuity and boundary-sharpness witnesses (`g(s) = e^{-s}`, `E = ℝ`) -/

section Witnesses

/-- Standard exponential memory kernel `s ↦ Real.exp (-s)`. -/
def expNegWeight (s : ℝ) : ℝ := Real.exp (-s)

/-- Pointwise evaluation of `expNegWeight`. -/
@[simp]
theorem expNegWeight_apply (s : ℝ) : expNegWeight s = Real.exp (-s) := by rw [expNegWeight]

private lemma expNegWeight_eq_fun : expNegWeight = fun s ↦ Real.exp (-s) :=
  funext expNegWeight_apply

private lemma expNegWeight_meas :
    AEStronglyMeasurable expNegWeight (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [expNegWeight_eq_fun]; fun_prop

private lemma expNegWeight_nn : ∀ s ≥ 0, 0 ≤ expNegWeight s :=
  fun s _ ↦ (Real.exp_pos (-s)).le

private lemma expNegWeight_int : IntegrableOn expNegWeight (Set.Ioi (0 : ℝ)) volume := by
  rw [expNegWeight_eq_fun]
  simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0

private lemma expNegWeight_decay :
    ∀ s ≥ 0, ∀ t ≥ 0, expNegWeight (s + t) ≤ Real.exp (-(1 : ℝ) * t) * expNegWeight s := by
  intro s _ t _; simp only [expNegWeight_apply]; rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

private lemma expNegWeight_cont : ContinuousOn expNegWeight (Set.Ici 0) := by
  rw [expNegWeight_eq_fun]; fun_prop

private lemma expNegWeight_pos : ∀ s ≥ 0, 0 < expNegWeight s :=
  fun s _ ↦ by rw [expNegWeight_apply]; exact Real.exp_pos (-s)

/-- Weighted right-shift $C_0$-semigroup on `WeightedHistorySpace expNegWeight ℝ` (`lam = 1`). -/
def expNegShiftSemigroup : StronglyContinuousSemigroup (WeightedHistorySpace expNegWeight ℝ) :=
  weightedHistoryShiftSemigroup expNegWeight_meas expNegWeight_nn expNegWeight_int zero_le_one
    expNegWeight_decay

private lemma memLp_one_sub_exp_neg :
    MemLp (fun s : ℝ ↦ 1 - Real.exp (-s)) 2 (weightedHistoryMeasure expNegWeight) := by
  have : IsFiniteMeasure (weightedHistoryMeasure expNegWeight) :=
    isFiniteMeasure_weightedHistoryMeasure expNegWeight_int
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_weightedHistoryMeasure_of_ae_Ioi (g := expNegWeight)
    (ae_restrict_mem measurableSet_Ioi)] with s hs
  have h1 : 0 < Real.exp (-s) := Real.exp_pos _
  have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp hs).le)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h2)]; linarith

private lemma memLp_exp_neg :
    MemLp (fun s : ℝ ↦ Real.exp (-s)) 2 (weightedHistoryMeasure expNegWeight) := by
  have : IsFiniteMeasure (weightedHistoryMeasure expNegWeight) :=
    isFiniteMeasure_weightedHistoryMeasure expNegWeight_int
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_weightedHistoryMeasure_of_ae_Ioi (g := expNegWeight)
    (ae_restrict_mem measurableSet_Ioi)] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp hs).le)

/-- Positive domain witness `s ↦ 1 - Real.exp (-s)` in `WeightedHistorySpace expNegWeight ℝ`. -/
def expNegOneSubExp : WeightedHistorySpace expNegWeight ℝ :=
  memLp_one_sub_exp_neg.toLp (fun s ↦ 1 - Real.exp (-s))

/-- Boundary-sharpness witness `s ↦ Real.exp (-s)` in `WeightedHistorySpace expNegWeight ℝ`. -/
def expNegWitness : WeightedHistorySpace expNegWeight ℝ :=
  memLp_exp_neg.toLp (fun s ↦ Real.exp (-s))

/-- Pointwise a.e. equality for `expNegOneSubExp` on `(0, ∞)`. -/
theorem coeFn_expNegOneSubExp :
    (expNegOneSubExp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ 1 - Real.exp (-s) :=
  ae_Ioi_of_ae_weightedHistoryMeasure expNegWeight_meas (fun s hs ↦ expNegWeight_pos s hs.le)
    (by rw [expNegOneSubExp]; exact MemLp.coeFn_toLp memLp_one_sub_exp_neg)

/-- Pointwise a.e. equality for `expNegWitness` on `(0, ∞)`. -/
theorem coeFn_expNegWitness :
    (expNegWitness : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ Real.exp (-s) :=
  ae_Ioi_of_ae_weightedHistoryMeasure expNegWeight_meas (fun s hs ↦ expNegWeight_pos s hs.le)
    (by rw [expNegWitness]; exact MemLp.coeFn_toLp memLp_exp_neg)

private lemma expNegOneSubExp_eq_primitive :
    (expNegOneSubExp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun s ↦ ∫ τ in (0 : ℝ)..s, (expNegWitness : ℝ → ℝ) τ := by
  filter_upwards [coeFn_expNegOneSubExp, ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
  rw [hs, intervalIntegral.integral_of_le hs_pos.le]
  have hint_eq : ∫ τ in Set.Ioc 0 s, (expNegWitness : ℝ → ℝ) τ =
      ∫ τ in Set.Ioc 0 s, Real.exp (-τ) :=
    integral_congr_ae ((coeFn_expNegWitness.filter_mono (ae_mono (Measure.restrict_mono
      (fun _ (hτ : _ ∈ Set.Ioc 0 s) ↦ hτ.1) le_rfl))).mono fun _ h ↦ by rw [h])
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun τ : ℝ ↦ -Real.exp (-τ)) (Real.exp (-x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -Real.exp (-τ)) (-(Real.exp (-x) * -1)) x :=
      ((hasDerivAt_id x).neg.exp).neg
    simpa using h1
  rw [hint_eq, ← intervalIntegral.integral_of_le hs_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  simp; ring

/-- Positive domain witness: `expNegOneSubExp` (`s ↦ 1 - e^{-s}`) belongs to `D(A)`. -/
theorem expNegOneSubExp_mem_domain : expNegOneSubExp ∈ expNegShiftSemigroup.domain :=
  (mem_weightedHistoryShiftSemigroup_domain_iff expNegWeight_meas expNegWeight_nn expNegWeight_int
    zero_le_one expNegWeight_decay expNegWeight_cont expNegWeight_pos expNegOneSubExp).mpr
    ⟨expNegWitness, expNegOneSubExp_eq_primitive⟩

/-- Generator action on `expNegOneSubExp`: `A (1 - e^{-s}) = -e^{-s}` in
`WeightedHistorySpace expNegWeight ℝ`. -/
theorem expNegShiftSemigroup_generator_oneSubExp :
    expNegShiftSemigroup.generator
      ⟨expNegOneSubExp, expNegShiftSemigroup.generator_domain.symm ▸ expNegOneSubExp_mem_domain⟩ =
      -expNegWitness :=
  weightedHistoryShiftSemigroup_generator_eq_neg_of_primitive expNegWeight_meas expNegWeight_nn
    expNegWeight_int zero_le_one expNegWeight_decay expNegWeight_cont expNegWeight_pos
    expNegOneSubExp_eq_primitive _

/-- Pointwise a.e. generator action on `expNegOneSubExp`: `A (1 - e^{-s}) = -e^{-s}` a.e. on
`(0, ∞)`. -/
theorem coeFn_expNegShiftSemigroup_generator_oneSubExp :
    ((expNegShiftSemigroup.generator
        ⟨expNegOneSubExp, expNegShiftSemigroup.generator_domain.symm ▸
          expNegOneSubExp_mem_domain⟩ : WeightedHistorySpace expNegWeight ℝ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ -Real.exp (-s) := by
  rw [expNegShiftSemigroup_generator_oneSubExp]
  filter_upwards [ae_Ioi_of_ae_weightedHistoryMeasure expNegWeight_meas
      (fun s hs ↦ expNegWeight_pos s hs.le) (Lp.coeFn_neg expNegWitness),
    coeFn_expNegWitness] with s h1 h2
  rw [h1, Pi.neg_apply, h2]

/-- Weak differentiability of `s ↦ Real.exp (-s)` on `(0, ∞)` with weak derivative
`s ↦ -Real.exp (-s)`. -/
theorem hasWeakLineDerivOn_expNeg :
    HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩
      (fun s : ℝ ↦ Real.exp (-s)) (fun s : ℝ ↦ -Real.exp (-s)) 1 :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    ((Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    ((Real.continuous_exp.comp continuous_neg).neg.continuousOn.locallyIntegrableOn
      measurableSet_Ioi)
    fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-s) * -1) s :=
        (hasDerivAt_id s).neg.exp
      simpa using h1.hasFDerivAt.hasLineDerivAt 1

/-- Boundary-sharpness counterexample: `expNegWitness` (`s ↦ e^{-s}`) lies in
`WeightedHistorySpace expNegWeight ℝ` and has weak derivative `-e^{-s} ∈ WeightedHistorySpace`,
yet `expNegWitness ∉ D(A)` because its boundary trace at `0` is `1 ≠ 0`. -/
theorem expNegWitness_notMem_domain : expNegWitness ∉ expNegShiftSemigroup.domain := by
  intro hmem
  obtain ⟨v, _, hv_cont, hv0, h_ae, _⟩ :=
    (mem_weightedHistoryShiftSemigroup_domain_iff_hasWeakLineDerivOn expNegWeight_meas
      expNegWeight_nn expNegWeight_int zero_le_one expNegWeight_decay expNegWeight_cont
      expNegWeight_pos expNegWitness).mp hmem
  have hae_Ioc : (fun s : ℝ ↦ Real.exp (-s)) =ᵐ[volume.restrict (Set.Ioc 0 1)] v :=
    (coeFn_expNegWitness.symm.trans h_ae).filter_mono
      (ae_mono (Measure.restrict_mono (fun _ (hs : _ ∈ Set.Ioc 0 1) ↦ hs.1) le_rfl))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae_Ioc
  have heq := volume.eqOn_Icc_of_ae_eq zero_ne_one hae_Ioc
    (Real.continuous_exp.comp continuous_neg).continuousOn (hv_cont.mono Set.Icc_subset_Ici_self)
  have h0 := heq (Set.left_mem_Icc.mpr zero_le_one)
  simp [hv0] at h0

end Witnesses

end PaperLib.Semigroups.WeightedHistory

end
