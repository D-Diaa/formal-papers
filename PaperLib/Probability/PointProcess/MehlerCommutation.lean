module

public import PaperLib.Probability.PointProcess.MehlerSemigroup

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Add-One Difference Commutation and Conditional Jensen Bounds for the Poisson Mehler Semigroup

Proves `addOneDiff` integrability and commutation with `poissonMehler` and `poissonMehlerParam`,
together with conditional Jensen and Cauchy--Schwarz bounds along `mehlerShift` under standard
Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

section MehlerProperties

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

private lemma lintegral_addOneDiff_restrict_le {Λ : Measure X} [SigmaFinite Λ]
    {A : Set X} (hA : MeasurableSet A) {g : Measure X → ℝ} (hg : Measurable g) :
    eLpNorm (fun p : X × Measure X ↦ addOneDiff g p.1 p.2) 1 ((Λ.restrict A).prod Λ.poissonLaw) ≤
      ((Λ A + Λ A ^ 2) ^ (1 / 2 : ℝ) + Λ A) * eLpNorm g 2 Λ.poissonLaw := by
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  let oneA : X → ℝ≥0∞ := A.indicator fun _ ↦ 1
  have honeA : Measurable oneA := measurable_const.indicator hA
  let u : X × Measure X → ℝ≥0∞ := fun q ↦ oneA q.1 * ‖g q.2‖ₑ
  have hu_m : Measurable u := (honeA.comp measurable_fst).mul (hg.eNorm.comp measurable_snd)
  have hm := hp.lintegral_mecke hu_m; simp only [id_eq] at hm
  have hshift_m : Measurable fun p : X × Measure X ↦ ‖g (p.2 + Measure.dirac p.1)‖ₑ :=
    hg.eNorm.comp Measure.measurable_add_dirac
  have hshift_int : ∫⁻ p, ‖g (p.2 + Measure.dirac p.1)‖ₑ ∂((Λ.restrict A).prod Λ.poissonLaw) =
      ∫⁻ μ, μ A * ‖g μ‖ₑ ∂Λ.poissonLaw := by
    rw [lintegral_prod _ hshift_m.aemeasurable, ← lintegral_indicator hA,
      show (fun x ↦ A.indicator (fun x ↦ ∫⁻ μ, ‖g (μ + Measure.dirac x)‖ₑ ∂Λ.poissonLaw) x) =
        fun x ↦ ∫⁻ μ, u (x, μ + Measure.dirac x) ∂Λ.poissonLaw by
          ext x; by_cases hx : x ∈ A <;> simp [u, oneA, hx], ← hm]
    refine lintegral_congr fun μ ↦ ?_
    simp only [u]; rw [lintegral_mul_const _ honeA]; simp [oneA, lintegral_indicator hA]
  have hsq : ∫⁻ μ, μ A ^ 2 ∂Λ.poissonLaw = Λ A + Λ A ^ 2 := by
    have hind_sq : (fun x : X ↦ oneA x ^ 2) = oneA := by
      ext x; by_cases hx : x ∈ A <;> simp [oneA, hx]
    rw [show (fun μ : Measure X ↦ μ A ^ 2) = fun μ ↦ (∫⁻ x, oneA x ∂μ) ^ 2 by
      ext μ; simp [oneA, lintegral_indicator hA]]
    simpa only [id_eq, hind_sq, oneA, lintegral_indicator hA, setLIntegral_one] using
      hp.lintegral_sq_lintegral honeA
  have h1 : ∫⁻ p, ‖g (p.2 + Measure.dirac p.1)‖ₑ ∂((Λ.restrict A).prod Λ.poissonLaw) ≤
      (Λ A + Λ A ^ 2) ^ (1 / 2 : ℝ) * eLpNorm g 2 Λ.poissonLaw := by
    rw [hshift_int, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq Λ.poissonLaw Real.HolderConjugate.two_two
      (Measure.measurable_coe hA).aemeasurable hg.eNorm.aemeasurable).trans_eq ?_
    simp [ENNReal.rpow_ofNat, hsq]
  have h2 : ∫⁻ p : X × Measure X, ‖g p.2‖ₑ ∂((Λ.restrict A).prod Λ.poissonLaw) ≤
      Λ A * eLpNorm g 2 Λ.poissonLaw := by
    have hsnd_m : Measurable fun p : X × Measure X ↦ ‖g p.2‖ₑ := hg.eNorm.comp measurable_snd
    rw [lintegral_prod _ hsnd_m.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [mul_comm, ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    exact mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le one_le_two) (Λ A)
  rw [eLpNorm_one_eq_lintegral_eNorm (Measurable.addOneDiff hg).aestronglyMeasurable]
  exact (lintegral_mono fun p ↦ by simpa only [addOneDiff_apply] using eNorm_sub_le).trans
    ((lintegral_add_left hshift_m _).trans_le ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm))

/-- For any measurable `G ∈ L²(Λ.poissonLaw)`, the slice `addOneDiff G z` is `Λ.poissonLaw`-
integrable for `Λ`-almost every `z`. -/
theorem ae_integrable_addOneDiff_of_memLp_two {Λ : Measure X} [SigmaFinite Λ]
    {G : Measure X → ℝ} (hG : Measurable G) (hG2 : MemLp G 2 Λ.poissonLaw) :
    ∀ᵐ z ∂Λ, Integrable (addOneDiff G z) Λ.poissonLaw := by
  suffices hall : ∀ m : ℕ, ∀ᵐ z ∂(Λ.restrict (spanningSets Λ m)),
      Integrable (addOneDiff G z) Λ.poissonLaw by
    have hae := (ae_restrict_iUnion_iff (spanningSets Λ)
      (fun z ↦ Integrable (addOneDiff G z) Λ.poissonLaw)).mpr hall
    rwa [iUnion_spanningSets, Measure.restrict_univ] at hae
  intro m
  have hA := measurableSet_spanningSets Λ m
  have hA_fin := measure_spanningSets_lt_top Λ m
  have hlt : eLpNorm (fun p : X × Measure X ↦ addOneDiff G p.1 p.2) 1
      ((Λ.restrict (spanningSets Λ m)).prod Λ.poissonLaw) < ⊤ :=
    (lintegral_addOneDiff_restrict_le hA hG).trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.add_ne_top.mpr ⟨hA_fin.ne, ENNReal.pow_ne_top hA_fin.ne⟩), hA_fin⟩)
      hG2.eLpNorm_lt_top)
  rw [eLpNorm_one_eq_lintegral_eNorm (Measurable.addOneDiff hG).aestronglyMeasurable,
    lintegral_prod _ (Measurable.addOneDiff hG).eNorm.aemeasurable] at hlt
  filter_upwards [ae_lt_top' (Measurable.addOneDiff hG).eNorm.lintegral_prod_right'.aemeasurable
    hlt.ne] with z hz
  exact ⟨((Measurable.addOneDiff hG).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hz⟩

private lemma measurable_finsetSum_realWickFun (Λ : Measure X) {k : ℕ} (c : Fin k → ℝ)
    (P : Fin k → RealPoissonPart X Λ) (u : ℝ) :
    Measurable fun μ : Measure X ↦
      ∑ i : Fin k, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_realWickFun Λ (P i).measurable _)

private lemma memLp_finsetSum_realWickFun {Λ : Measure X} [SigmaFinite Λ] {k : ℕ} (c : Fin k → ℝ)
    (P : Fin k → RealPoissonPart X Λ) (u : ℝ) :
    MemLp (fun μ : Measure X ↦
        ∑ i : Fin k, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ)
      2 Λ.poissonLaw :=
  memLp_finsetSum Finset.univ fun i _ ↦ (memLp_realWickFun ((P i).scale u)).const_mul (c i)

private lemma addOneDiff_poissonMehler_ae_eq_finsetSum {Λ : Measure X} [SigmaFinite Λ]
    {n : ℕ} (c : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    let H : Measure X → ℝ := fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ
    (fun p : X × Measure X ↦ addOneDiff (poissonMehler Λ u H) p.1 p.2)
      =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ u * poissonMehlerParam Λ Λ (addOneDiff H) u p.1 p.2 := by
  intro H
  let H_u : Measure X → ℝ := fun μ ↦
    ∑ i : Fin n, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ
  have hH_m : Measurable H := by simpa only [one_mul] using measurable_finsetSum_realWickFun Λ c P 1
  have hHu_m : Measurable H_u := measurable_finsetSum_realWickFun Λ c P u
  have hH_mem : MemLp H 2 Λ.poissonLaw := by
    simpa only [one_mul] using memLp_finsetSum_realWickFun c P 1
  have hD_lhs : (fun p : X × Measure X ↦ addOneDiff (poissonMehler Λ u H) p.1 p.2)
      =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ addOneDiff H_u p.1 p.2 :=
    addOneDiff_ae_eq_of_ae_eq (measurable_poissonMehler Λ u H) hHu_m
      (poissonMehler_finsetSum_ae_eq c P hu)
  let w : X → Measure X → ℝ := fun x μ ↦
    ∑ i : Fin n, (c i * ∑ j : Fin (P i).card, ((P i).sets j).indicator (fun _ ↦ (P i).coeff j) x) *
      realWickFun Λ (P i).sets (P i).coeff μ
  let w_u : X → Measure X → ℝ := fun x μ ↦
    ∑ i : Fin n, (c i * ∑ j : Fin (P i).card, ((P i).sets j).indicator (fun _ ↦ (P i).coeff j) x) *
      realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ
  have hw_m : Measurable (Function.uncurry w) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.indicator ((P i).measurable j)).comp measurable_fst)).mul
        ((measurable_realWickFun Λ (P i).measurable _).comp measurable_snd)
  have hwu_m : Measurable (Function.uncurry w_u) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.indicator ((P i).measurable j)).comp measurable_fst)).mul
        ((measurable_realWickFun Λ (P i).measurable _).comp measurable_snd)
  have hw_ae : (fun p : X × Measure X ↦ addOneDiff H p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ w p.1 p.2 := by
    have hterm (i : Fin n) : (fun p : X × Measure X ↦
        addOneDiff (fun μ ↦ c i * realWickFun Λ (P i).sets (P i).coeff μ) p.1 p.2)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦
          (c i * ∑ j : Fin (P i).card, ((P i).sets j).indicator (fun _ ↦ (P i).coeff j) p.1) *
            realWickFun Λ (P i).sets (P i).coeff p.2 := by
      filter_upwards [addOneDiff_realWickFun_ae_eq (P i)] with p hp
      rw [addOneDiff_const_mul, hp]; ring
    filter_upwards [ae_all_iff.mpr hterm] with p hp
    simp only [H, addOneDiff_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa only [addOneDiff_apply] using hp i
  have hwu_ae : (fun p : X × Measure X ↦ addOneDiff H_u p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ u * w_u p.1 p.2 := by
    have hterm (i : Fin n) : (fun p : X × Measure X ↦
        addOneDiff (fun μ ↦ c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ) p.1 p.2)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦
          u * ((c i * ∑ j : Fin (P i).card,
              ((P i).sets j).indicator (fun _ ↦ (P i).coeff j) p.1) *
            realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) p.2) := by
      have hp_raw : (fun p : X × Measure X ↦
          addOneDiff (realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j)) p.1 p.2)
          =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦
            (∑ j : Fin (P i).card, ((P i).sets j).indicator (fun _ ↦ u * (P i).coeff j) p.1) *
              realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) p.2 :=
        addOneDiff_realWickFun_ae_eq ((P i).scale u)
      filter_upwards [hp_raw] with p hp
      rw [addOneDiff_const_mul, hp]
      have hind_u : (∑ j : Fin (P i).card,
          ((P i).sets j).indicator (fun _ ↦ u * (P i).coeff j) p.1) =
          u * ∑ j : Fin (P i).card, ((P i).sets j).indicator (fun _ ↦ (P i).coeff j) p.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hx : p.1 ∈ (P i).sets j <;> simp [hx]
      rw [hind_u]; ring
    filter_upwards [ae_all_iff.mpr hterm] with p hp
    simp only [H_u, addOneDiff_apply, ← Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin n, (c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j)
          (p.2 + Measure.dirac p.1) -
          c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) p.2) =
        ∑ i : Fin n, u * ((c i * ∑ j : Fin (P i).card,
          ((P i).sets j).indicator (fun _ ↦ (P i).coeff j) p.1) *
          realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) p.2) :=
      Finset.sum_congr rfl fun i _ ↦ by simpa only [addOneDiff_apply] using hp i
    rw [hsum, ← Finset.mul_sum]
  have hDH_int := ae_integrable_addOneDiff_of_memLp_two hH_m hH_mem
  have hPM_DH := poissonMehlerParam_ae_eq_poissonMehler (Measurable.addOneDiff hH_m) hDH_int
  have hPM_w : (fun p : X × Measure X ↦ poissonMehlerParam Λ Λ (addOneDiff H) u p.1 p.2)
      =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ w_u p.1 p.2 := by
    have hS : MeasurableSet {p : X × Measure X |
        poissonMehlerParam Λ Λ (addOneDiff H) u p.1 p.2 = w_u p.1 p.2} :=
      measurableSet_eq_fun ((measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff H)).comp
        (measurable_const.prodMk measurable_id)) hwu_m
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae hS]
    filter_upwards [hDH_int, hPM_DH, Measure.ae_ae_of_ae_prod hw_ae] with x hx_int hx_pm hx_w
    have hx_w_int : Integrable (w x) Λ.poissonLaw := hx_int.congr hx_w
    have hPM_eq_w : poissonMehler Λ u (addOneDiff H x) =ᵐ[Λ.poissonLaw] poissonMehler Λ u (w x)
      := by
      have hmp_s := measurePreserving_mehlerShift Λ hu
      exact ae_eq_of_ae_eq_comp_mehlerBase (measurable_poissonMehler Λ u _)
        (measurable_poissonMehler Λ u _)
        ((poissonMehler_ae_eq_condExp
          ((Measurable.addOneDiff hH_m).comp (measurable_const.prodMk measurable_id))
          hx_int hu).trans
          ((condExp_congr_ae (hmp_s.quasiMeasurePreserving.ae_eq_comp hx_w)).trans
            (poissonMehler_ae_eq_condExp
              (hw_m.comp (measurable_const.prodMk measurable_id)) hx_w_int hu).symm))
    have hPM_wu : poissonMehler Λ u (w x) =ᵐ[Λ.poissonLaw] w_u x :=
      poissonMehler_finsetSum_ae_eq (fun i ↦
        c i * ∑ j : Fin (P i).card, ((P i).sets j).indicator (fun _ ↦ (P i).coeff j) x) P hu
    exact (hx_pm u hu).trans (hPM_eq_w.trans hPM_wu)
  filter_upwards [hD_lhs, hwu_ae, hPM_w] with p h1 h2 h3
  rw [h1, h2, h3]

/-- **Add-one difference commutation** for the Poisson Mehler semigroup:
`D_z (P_u G)(μ) = u · (P_u (D_z G))(μ)` `(Λ.prod Λ.poissonLaw)`-almost everywhere for any
measurable `G ∈ L²(Λ.poissonLaw)` and `u ∈ [0, 1]`. -/
theorem addOneDiff_poissonMehler_ae_eq {Λ : Measure X} [SigmaFinite Λ]
    {G : Measure X → ℝ} (hG : Measurable G) (hG2 : MemLp G 2 Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (fun p : X × Measure X ↦ addOneDiff (poissonMehler Λ u G) p.1 p.2)
      =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ u * poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2 := by
  suffices hall : ∀ m : ℕ, (fun p : X × Measure X ↦ addOneDiff (poissonMehler Λ u G) p.1 p.2)
      =ᵐ[(Λ.prod Λ.poissonLaw).restrict (spanningSets Λ m ×ˢ univ)]
      fun p ↦ u * poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2 by
    have hae := (ae_restrict_iUnion_iff (fun m ↦ spanningSets Λ m ×ˢ univ)
      (fun p : X × Measure X ↦ addOneDiff (poissonMehler Λ u G) p.1 p.2 =
        u * poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2)).mpr hall
    rwa [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ, Measure.restrict_univ] at hae
  intro m
  let A := spanningSets Λ m
  have hA := measurableSet_spanningSets Λ m
  have hA_fin := measure_spanningSets_lt_top Λ m
  let νm := (Λ.restrict A).prod Λ.poissonLaw
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  change (fun p : X × Measure X ↦ addOneDiff (poissonMehler Λ u G) p.1 p.2) =ᵐ[νm]
    fun p ↦ u * poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2
  let C : ℝ≥0∞ := (Λ A + Λ A ^ 2) ^ (1 / 2 : ℝ) + Λ A
  have hC_ne : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.add_ne_top.mpr ⟨hA_fin.ne, ENNReal.pow_ne_top hA_fin.ne⟩), hA_fin.ne⟩
  let lhs : X × Measure X → ℝ := fun p ↦ addOneDiff (poissonMehler Λ u G) p.1 p.2
  let rhs : X × Measure X → ℝ := fun p ↦ u * poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2
  have hrhs_m : Measurable rhs := measurable_const.mul
    ((measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff G)).comp
      (measurable_const.prodMk measurable_id))
  have hDG_int := ae_integrable_addOneDiff_of_memLp_two hG hG2
  have hPM_DG := poissonMehlerParam_ae_eq_poissonMehler (Measurable.addOneDiff hG) hDG_int
  have hbound (ε : ℝ) (hε : 0 < ε) : eLpNorm (lhs - rhs) 1 νm ≤ 2 * C * ENNReal.ofReal ε := by
    obtain ⟨n, c, P, herr⟩ := exists_finsetSum_realWickFun_Lp_lt Λ hG2 hε
    let H : Measure X → ℝ := fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ
    have hH_m : Measurable H := by
      simpa only [one_mul] using measurable_finsetSum_realWickFun Λ c P 1
    have hH_mem : MemLp H 2 Λ.poissonLaw := by
      simpa only [one_mul] using memLp_finsetSum_realWickFun c P 1
    let lhsH : X × Measure X → ℝ := fun p ↦ addOneDiff (poissonMehler Λ u H) p.1 p.2
    let rhsH : X × Measure X → ℝ := fun p ↦ u * poissonMehlerParam Λ Λ (addOneDiff H) u p.1 p.2
    have hH_eq : lhsH =ᵐ[νm] rhsH := (addOneDiff_poissonMehler_ae_eq_finsetSum c P hu).filter_mono
      (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))
    have h1 : eLpNorm (lhs - lhsH) 1 νm ≤ C * ENNReal.ofReal ε := by
      have hae_sub : lhs - lhsH =ᵐ[Λ.prod Λ.poissonLaw]
          fun p ↦ addOneDiff (poissonMehler Λ u (G - H)) p.1 p.2 :=
        (addOneDiff_ae_eq_of_ae_eq
          ((measurable_poissonMehler Λ u G).sub (measurable_poissonMehler Λ u H))
          (measurable_poissonMehler Λ u (G - H)) (poissonMehler_sub_ae_eq hG hH_m
            (hG2.integrable one_le_two) (hH_mem.integrable one_le_two) hu)).mono fun p hp ↦ by
          simp only [lhs, lhsH, Pi.sub_apply] at hp ⊢; rw [← hp, ← addOneDiff_sub]; rfl
      rw [eLpNorm_congr_ae (hae_sub.filter_mono
        (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)))]
      refine (lintegral_addOneDiff_restrict_le hA (measurable_poissonMehler Λ u (G - H))).trans ?_
      have hle := (eLpNorm_poissonMehler_le (hG.sub hH_m)
        ((hG2.sub hH_mem).integrable one_le_two) one_le_two hu).trans herr.le
      gcongr
    have h2 : eLpNorm (rhsH - rhs) 1 νm ≤ C * ENNReal.ofReal ε := by
      have hDH_int := ae_integrable_addOneDiff_of_memLp_two hH_m hH_mem
      have hPM_DH := poissonMehlerParam_ae_eq_poissonMehler (Measurable.addOneDiff hH_m) hDH_int
      have h_slice : ∀ᵐ x ∂Λ, (fun μ ↦ rhsH (x, μ) - rhs (x, μ)) =ᵐ[Λ.poissonLaw]
          fun μ ↦ -u * poissonMehler Λ u (addOneDiff (G - H) x) μ := by
        filter_upwards [hDG_int, hDH_int, hPM_DG, hPM_DH] with x hxG hxH hxPG hxPH
        have hxG_m : Measurable (addOneDiff G x) :=
          (Measurable.addOneDiff hG).comp (measurable_const.prodMk measurable_id)
        have hxH_m : Measurable (addOneDiff H x) :=
          (Measurable.addOneDiff hH_m).comp (measurable_const.prodMk measurable_id)
        filter_upwards [hxPG u hu, hxPH u hu,
          poissonMehler_sub_ae_eq hxG_m hxH_m hxG hxH hu] with μ h1 h2 h3
        dsimp only [rhsH, rhs, Pi.sub_apply] at h3 ⊢
        rw [show addOneDiff G x - addOneDiff H x = addOneDiff (G - H) x by
          ext ν; simp only [Pi.sub_apply, addOneDiff_apply]; ring] at h3
        rw [h1, h2]
        calc u * poissonMehler Λ u (addOneDiff H x) μ - u * poissonMehler Λ u (addOneDiff G x) μ
            = -u * (poissonMehler Λ u (addOneDiff G x) μ -
              poissonMehler Λ u (addOneDiff H x) μ) := by ring
          _ = -u * poissonMehler Λ u (addOneDiff (G - H) x) μ := by rw [h3]
      have h_int_eq : eLpNorm (rhsH - rhs) 1 νm =
          ∫⁻ x in A, ∫⁻ μ, ‖-u * poissonMehler Λ u (addOneDiff (G - H) x) μ‖ₑ
            ∂Λ.poissonLaw ∂Λ := by
        have hrhsH_m : Measurable rhsH := measurable_const.mul
          ((measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff H)).comp
            (measurable_const.prodMk measurable_id))
        rw [eLpNorm_one_eq_lintegral_eNorm (hrhsH_m.sub hrhs_m).aestronglyMeasurable,
          lintegral_prod _ (hrhsH_m.sub hrhs_m).eNorm.aemeasurable]
        exact lintegral_congr_ae (ae_restrict_of_ae (h_slice.mono fun _ hx ↦
          lintegral_congr_ae (hx.mono fun _ hμ ↦ congrArg eNorm hμ)))
      have h_le_x : ∀ᵐ x ∂Λ, ∫⁻ μ, ‖-u * poissonMehler Λ u (addOneDiff (G - H) x) μ‖ₑ
          ∂Λ.poissonLaw ≤ ∫⁻ μ, ‖addOneDiff (G - H) x μ‖ₑ ∂Λ.poissonLaw := by
        filter_upwards [hDG_int, hDH_int] with x hxG hxH
        have hx_m : Measurable (addOneDiff (G - H) x) :=
          (Measurable.addOneDiff (hG.sub hH_m)).comp (measurable_const.prodMk measurable_id)
        have hx_int : Integrable (addOneDiff (G - H) x) Λ.poissonLaw := by
          rw [show addOneDiff (G - H) x = fun μ ↦ addOneDiff G x μ - addOneDiff H x μ from
            funext fun μ ↦ addOneDiff_sub G H x μ]
          exact hxG.sub hxH
        have hu_abs : ‖-u‖ₑ ≤ 1 := by
          rw [eNorm_neg, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hu.1]
          simpa using ENNReal.ofReal_le_ofReal hu.2
        calc ∫⁻ μ, ‖-u * poissonMehler Λ u (addOneDiff (G - H) x) μ‖ₑ ∂Λ.poissonLaw
            = ‖-u‖ₑ * ∫⁻ μ, ‖poissonMehler Λ u (addOneDiff (G - H) x) μ‖ₑ ∂Λ.poissonLaw := by
              simp_rw [eNorm_mul]
              exact lintegral_const_mul _ (measurable_poissonMehler Λ u _).eNorm
          _ ≤ 1 * eLpNorm (poissonMehler Λ u (addOneDiff (G - H) x)) 1 Λ.poissonLaw := by
              rw [eLpNorm_one_eq_lintegral_eNorm
                (measurable_poissonMehler Λ u _).aestronglyMeasurable]
              gcongr
          _ ≤ eLpNorm (addOneDiff (G - H) x) 1 Λ.poissonLaw := by
              rw [one_mul]; exact eLpNorm_poissonMehler_le hx_m hx_int le_rfl hu
          _ = ∫⁻ μ, ‖addOneDiff (G - H) x μ‖ₑ ∂Λ.poissonLaw :=
              eLpNorm_one_eq_lintegral_eNorm hx_m.aestronglyMeasurable
      rw [h_int_eq]
      calc ∫⁻ x in A, ∫⁻ μ, ‖-u * poissonMehler Λ u (addOneDiff (G - H) x) μ‖ₑ ∂Λ.poissonLaw ∂Λ
          ≤ ∫⁻ x in A, ∫⁻ μ, ‖addOneDiff (G - H) x μ‖ₑ ∂Λ.poissonLaw ∂Λ :=
            lintegral_mono_ae (ae_restrict_of_ae h_le_x)
        _ = eLpNorm (fun p : X × Measure X ↦ addOneDiff (G - H) p.1 p.2) 1 νm := by
            rw [eLpNorm_one_eq_lintegral_eNorm
                (Measurable.addOneDiff (hG.sub hH_m)).aestronglyMeasurable,
              lintegral_prod _ (Measurable.addOneDiff (hG.sub hH_m)).eNorm.aemeasurable]
        _ ≤ C * eLpNorm (G - H) 2 Λ.poissonLaw := lintegral_addOneDiff_restrict_le hA (hG.sub hH_m)
        _ ≤ C * ENNReal.ofReal ε := by gcongr; exact herr.le
    have hsplit : lhs - rhs =ᵐ[νm] (lhs - lhsH) + (rhsH - rhs) :=
      hH_eq.mono fun p hp ↦ by simp only [Pi.sub_apply, Pi.add_apply]; rw [hp]; ring
    calc eLpNorm (lhs - rhs) 1 νm
        = eLpNorm ((lhs - lhsH) + (rhsH - rhs)) 1 νm := eLpNorm_congr_ae hsplit
      _ ≤ eLpNorm (lhs - lhsH) 1 νm + eLpNorm (rhsH - rhs) 1 νm := eLpNorm_add_le le_rfl
      _ ≤ C * ENNReal.ofReal ε + C * ENNReal.ofReal ε := add_le_add h1 h2
      _ = 2 * C * ENNReal.ofReal ε := by ring
  have htend : Tendsto (fun k : ℕ ↦ 2 * C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,
        ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht0
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC_ne))
  have heLp0 : eLpNorm (lhs - rhs) 1 νm = 0 :=
    le_antisymm (ge_of_tendsto' htend fun k ↦ hbound ((2 : ℝ)⁻¹ ^ k) (by positivity)) zero_le
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp heLp0).mono fun p hp ↦ sub_eq_zero.mp hp

/-- **Add-one difference commutation** for the parameterized Poisson Mehler semigroup `G x`:
`D_y (P_u (G x))(ν) = u · P_u^param ((r, ν) ↦ D_{r.2} (G r.1)(ν)) (x, y) ν`
`(Λ.prod (Λ.prod Λ.poissonLaw))`-almost everywhere. -/
theorem addOneDiff_poissonMehlerParam_ae_eq {Λ : Measure X} [SigmaFinite Λ]
    {G : X → Measure X → ℝ} (hGm : Measurable (Function.uncurry G))
    (hG2 : ∀ᵐ x ∂Λ, MemLp (G x) 2 Λ.poissonLaw) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (fun q : X × X × Measure X ↦
        addOneDiff (fun ν ↦ poissonMehlerParam Λ Λ G u q.1 ν) q.2.1 q.2.2)
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
      fun q ↦ u * poissonMehlerParam Λ (Λ.prod Λ)
        (fun r ν ↦ addOneDiff (G r.1) r.2 ν) u (q.1, q.2.1) q.2.2 := by
  let D₂ : (X × X) → Measure X → ℝ := fun r ν ↦ addOneDiff (G r.1) r.2 ν
  have hD₂_m : Measurable (Function.uncurry D₂) := by
    rw [show Function.uncurry D₂ =
        fun q : (X × X) × Measure X ↦ G q.1.1 (q.2 + Measure.dirac q.1.2) - G q.1.1 q.2 by
      ext q; simp only [Function.uncurry_def, D₂, addOneDiff_apply]]
    exact (hGm.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.add
        (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst))))).sub
      (hGm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hD₂_int : ∀ᵐ r ∂(Λ.prod Λ), Integrable (D₂ r) Λ.poissonLaw := by
    have hS : MeasurableSet {r : X × X | Integrable (D₂ r) Λ.poissonLaw} := by
      rw [show {r : X × X | Integrable (D₂ r) Λ.poissonLaw} =
          {r : X × X | ∫⁻ ν, ‖D₂ r ν‖ₑ ∂Λ.poissonLaw < ⊤} by
        ext r; exact ⟨fun h ↦ h.2, fun h ↦
          ⟨(hD₂_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, h⟩⟩]
      exact measurableSet_lt hD₂_m.eNorm.lintegral_prod_right' measurable_const
    rw [Measure.ae_prod_iff_ae_ae hS]
    filter_upwards [hG2] with x hx
    exact ae_integrable_addOneDiff_of_memLp_two
      (hGm.comp (measurable_const.prodMk measurable_id)) hx
  have hlhs_m : Measurable fun q : X × X × Measure X ↦
      addOneDiff (fun ν ↦ poissonMehlerParam Λ Λ G u q.1 ν) q.2.1 q.2.2 := by
    simp_rw [addOneDiff_apply]
    have hp_m := measurable_poissonMehlerParam_uncurry Λ Λ G
    exact (hp_m.comp (measurable_const.prodMk (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).add
        (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd)))))).sub
      (hp_m.comp (measurable_const.prodMk (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd))))
  have hrhs_m : Measurable fun q : X × X × Measure X ↦
      u * poissonMehlerParam Λ (Λ.prod Λ) D₂ u (q.1, q.2.1) q.2.2 :=
    measurable_const.mul ((measurable_poissonMehlerParam_uncurry Λ (Λ.prod Λ) D₂).comp
      (measurable_const.prodMk ((measurable_fst.prodMk
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))))
  have hPM_G := poissonMehlerParam_ae_eq_poissonMehler hGm
    (hG2.mono fun _ h ↦ h.integrable one_le_two)
  have hPM_D₂ := Measure.ae_ae_of_ae_prod (poissonMehlerParam_ae_eq_poissonMehler hD₂_m hD₂_int)
  rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hlhs_m hrhs_m)]
  filter_upwards [hG2, hPM_G, hPM_D₂] with x hx2 hxG hxD₂
  have hx_m : Measurable (G x) := hGm.comp (measurable_const.prodMk measurable_id)
  have hD_step1 := addOneDiff_ae_eq_of_ae_eq (measurable_poissonMehlerParam Λ Λ G u x)
    (measurable_poissonMehler Λ u (G x)) (hxG u hu)
  have hD_step2 := addOneDiff_poissonMehler_ae_eq hx_m hx2 hu
  have hD_step3 : (fun p : X × Measure X ↦
      poissonMehlerParam Λ Λ (addOneDiff (G x)) u p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ poissonMehlerParam Λ (Λ.prod Λ) D₂ u (x, p.1) p.2 := by
    have hPM_x := poissonMehlerParam_ae_eq_poissonMehler (Measurable.addOneDiff hx_m)
      (ae_integrable_addOneDiff_of_memLp_two hx_m hx2)
    have hS : MeasurableSet {p : X × Measure X |
        poissonMehlerParam Λ Λ (addOneDiff (G x)) u p.1 p.2 =
          poissonMehlerParam Λ (Λ.prod Λ) D₂ u (x, p.1) p.2} :=
      measurableSet_eq_fun
        ((measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff (G x))).comp
          (measurable_const.prodMk measurable_id))
        ((measurable_poissonMehlerParam_uncurry Λ (Λ.prod Λ) D₂).comp
          (measurable_const.prodMk
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae hS]
    filter_upwards [hPM_x, hxD₂] with y hy1 hy2
    exact (hy1 u hu).trans (hy2 u hu).symm
  filter_upwards [hD_step1, hD_step2, hD_step3] with p hp1 hp2 hp3
  rw [hp1, hp2, hp3]

private lemma lintegral_mul_pair_sq_eq {Λ : Measure X} [SigmaFinite Λ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {F : X → Measure X → ℝ}
    (hFm : Measurable (Function.uncurry F)) {g : Ω →
      Measure X} (hmp : MeasurePreserving g P Λ.poissonLaw)
    (p : X × X) :
    ∫⁻ ω, (‖F p.1 (g ω)‖ₑ * ‖F p.2 (g ω)‖ₑ) ^ (2 : ℝ) ∂P =
      ∫⁻ μ, ENNReal.ofReal (F p.1 μ ^ 2 * F p.2 μ ^ 2) ∂Λ.poissonLaw := by
  have hμ_m : Measurable fun μ : Measure X ↦ ENNReal.ofReal (F p.1 μ ^ 2 * F p.2 μ ^ 2) :=
    (((hFm.comp (measurable_const.prodMk measurable_id)).pow_const 2).mul
      ((hFm.comp (measurable_const.prodMk measurable_id)).pow_const 2)).ennreal_ofReal
  rw [← hmp.map_eq, lintegral_map hμ_m hmp.measurable]
  exact lintegral_congr fun μ ↦ by
    rw [ENNReal.rpow_two, mul_pow, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]

private lemma lintegral_sq_AB_le {Λ : Measure X} [SigmaFinite Λ]
    {A B : X → Measure X → ℝ} (hAm : Measurable (Function.uncurry A))
    (hBm : Measurable (Function.uncurry B)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫⁻ ω, (∫⁻ x, ‖A x (mehlerBase ω) * B x (mehlerShift Λ u ω)‖ₑ ∂Λ) ^ 2
        ∂(mehlerCouplingLaw Λ) ≤
      ∫⁻ p : X × X,
        (∫⁻ μ, ENNReal.ofReal (A p.1 μ ^ 2 * A p.2 μ ^ 2) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (B p.1 μ ^ 2 * B p.2 μ ^ 2) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ)
        ∂(Λ.prod Λ) := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hsq_eq (ω) : (∫⁻ x, ‖A x (mehlerBase ω) * B x (mehlerShift Λ u ω)‖ₑ ∂Λ) ^ 2 =
      ∫⁻ p : X × X, (‖A p.1 (mehlerBase ω)‖ₑ * ‖A p.2 (mehlerBase ω)‖ₑ) *
        (‖B p.1 (mehlerShift Λ u ω)‖ₑ * ‖B p.2 (mehlerShift Λ u ω)‖ₑ) ∂(Λ.prod Λ) := by
    have hm1 : AEMeasurable (fun x ↦ ‖A x (mehlerBase ω) * B x (mehlerShift Λ u ω)‖ₑ) Λ :=
      ((hAm.comp (measurable_id.prodMk measurable_const)).eNorm.mul
        (hBm.comp (measurable_id.prodMk measurable_const)).eNorm).aemeasurable.congr
        (Eventually.of_forall fun _ ↦ (eNorm_mul _ _).symm)
    rw [sq, ← lintegral_prod_mul hm1 hm1]
    exact lintegral_congr fun p ↦ by simp only [eNorm_mul]; ring
  simp_rw [hsq_eq]
  have hprod_m : Measurable fun q : _ × (X × X) ↦
      (‖A q.2.1 (mehlerBase q.1)‖ₑ * ‖A q.2.2 (mehlerBase q.1)‖ₑ) *
      (‖B q.2.1 (mehlerShift Λ u q.1)‖ₑ * ‖B q.2.2 (mehlerShift Λ u q.1)‖ₑ) :=
    (((hAm.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_mehlerBase.comp measurable_fst))).eNorm).mul
      ((hAm.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_mehlerBase.comp measurable_fst))).eNorm)).mul
    (((hBm.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_mehlerShift Λ u).comp measurable_fst))).eNorm).mul
      ((hBm.comp ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_mehlerShift Λ u).comp measurable_fst))).eNorm))
  rw [← lintegral_prod _ hprod_m.aemeasurable, lintegral_prod_symm _ hprod_m.aemeasurable]
  refine lintegral_mono fun p ↦ ?_
  have hA_m : Measurable fun ω ↦ ‖A p.1 (mehlerBase ω)‖ₑ * ‖A p.2 (mehlerBase ω)‖ₑ :=
    ((hAm.comp (measurable_const.prodMk measurable_mehlerBase)).eNorm).mul
      ((hAm.comp (measurable_const.prodMk measurable_mehlerBase)).eNorm)
  have hB_m : Measurable fun ω ↦ ‖B p.1 (mehlerShift Λ u ω)‖ₑ * ‖B p.2 (mehlerShift Λ u ω)‖ₑ :=
    ((hBm.comp (measurable_const.prodMk (measurable_mehlerShift Λ u))).eNorm).mul
      ((hBm.comp (measurable_const.prodMk (measurable_mehlerShift Λ u))).eNorm)
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq (mehlerCouplingLaw Λ) Real.HolderConjugate.two_two
    hA_m.aemeasurable hB_m.aemeasurable).trans_eq
    (by rw [lintegral_mul_pair_sq_eq hAm (measurePreserving_mehlerBase Λ) p,
      lintegral_mul_pair_sq_eq hBm (measurePreserving_mehlerShift Λ hu) p])

private lemma setIntegral_integral_swap {Λ : Measure X} [SigmaFinite Λ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : X → Ω → ℝ}
    (hF : Integrable (fun p : X × Ω ↦ F p.1 p.2) (Λ.prod P)) {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω in s, ∫ x, F x ω ∂Λ ∂P = ∫ x, ∫ ω in s, F x ω ∂P ∂Λ := by
  have h1 : Integrable (fun p : X × Ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) p.2 * F p.1 p.2)
      (Λ.prod P) :=
    hF.bdd_mul (c := 1) ((measurable_one.indicator hs).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; by_cases hp : p.2 ∈ s <;> simp [hp])
  rw [← integral_indicator hs,
    show (fun ω ↦ s.indicator (fun ω' ↦ ∫ x, F x ω' ∂Λ) ω) =
      fun ω ↦ ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) ω * F x ω ∂Λ by
        ext ω; by_cases hω : ω ∈ s <;> simp [hω],
    ← integral_prod_symm _ h1, integral_prod _ h1]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])

private lemma condExp_integral_AH_eq {Λ : Measure X} [SigmaFinite Λ]
    {A B H : X → Measure X → ℝ} (hAm : Measurable (Function.uncurry A))
    (hHm : Measurable (Function.uncurry H))
    {u : ℝ} (hAB_int : Integrable (fun p : X × _ ↦
      A p.1 (mehlerBase p.2) * B p.1 (mehlerShift Λ u p.2)) (Λ.prod (mehlerCouplingLaw Λ)))
    (hAH_int : Integrable (fun p : X × _ ↦
      A p.1 (mehlerBase p.2) * H p.1 (mehlerBase p.2)) (Λ.prod (mehlerCouplingLaw Λ)))
    (hAH_ce : ∀ᵐ x ∂Λ, (fun ω ↦ A x (mehlerBase ω) * H x (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
      (mehlerCouplingLaw Λ)[fun ω ↦ A x (mehlerBase ω) * B x (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance]) :
    (fun ω ↦ ∫ x, A x (mehlerBase ω) * H x (mehlerBase ω) ∂Λ) =ᵐ[mehlerCouplingLaw Λ]
      (mehlerCouplingLaw Λ)[fun ω ↦ ∫ x, A x (mehlerBase ω) * B x (mehlerShift Λ u ω) ∂Λ |
        MeasurableSpace.comap mehlerBase inferInstance] := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hm := measurable_mehlerBase (X := X).comap_le
  have hg₀_m : Measurable fun μ ↦ ∫ x, A x μ * H x μ ∂Λ :=
    (hAm.mul hHm).stronglyMeasurable.integral_prod_left'.measurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hAB_int.integral_prod_right
    (fun _ _ _ ↦ hAH_int.integral_prod_right.integrableOn) (fun s hs _ ↦ ?_)
    (hg₀_m.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.aestronglyMeasurable
  rw [setIntegral_integral_swap hAH_int (hm s hs), setIntegral_integral_swap hAB_int (hm s hs)]
  refine integral_congr_ae ?_
  filter_upwards [hAH_ce, hAB_int.prod_right_ae] with x hx_ce hx_int
  rw [setIntegral_congr_ae (hm s hs) (hx_ce.mono fun _ hω _ ↦ hω),
    setIntegral_condExp hm hx_int hs]

/-- **Conditional Jensen and Cauchy–Schwarz bound** for spatial integrals paired against
conditional expectations along `mehlerShift Λ u`. -/
theorem lintegral_sq_integral_mul_condExp_mehlerShift_le {Λ : Measure X} [SigmaFinite Λ]
    {A B H : X → Measure X → ℝ} (hAm : Measurable (Function.uncurry A))
    (hBm : Measurable (Function.uncurry B)) (hHm : Measurable (Function.uncurry H))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ᵐ x ∂Λ, Integrable (B x) Λ.poissonLaw)
    (hH : ∀ᵐ x ∂Λ, (fun ω ↦ H x (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
      (mehlerCouplingLaw Λ)[fun ω ↦ B x (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance]) :
    let R := ∫⁻ p : X × X,
      (∫⁻ μ, ENNReal.ofReal (A p.1 μ ^ 2 * A p.2 μ ^ 2) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (B p.1 μ ^ 2 * B p.2 μ ^ 2) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ)
      ∂(Λ.prod Λ)
    (R < ⊤ → ∀ᵐ μ ∂Λ.poissonLaw, Integrable (fun x ↦ A x μ * H x μ) Λ) ∧
      ∫⁻ μ, ENNReal.ofReal ((∫ x, A x μ * H x μ ∂Λ) ^ 2) ∂Λ.poissonLaw ≤ R := by
  intro R
  rcases eq_or_ne R ⊤ with hR_top | hR_ne
  · constructor
    · intro hlt; rw [hR_top] at hlt; exact absurd hlt (lt_irrefl ⊤)
    · rw [hR_top]; exact le_top
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hmp_b := measurePreserving_mehlerBase Λ
  have hmp_s := measurePreserving_mehlerShift Λ hu
  let M : _ → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ‖A x (mehlerBase ω) * B x (mehlerShift Λ u ω)‖ₑ ∂Λ
  have hAB_m : Measurable fun p : X × _ ↦ A p.1 (mehlerBase p.2) * B p.1 (mehlerShift Λ u p.2) :=
    (hAm.comp (measurable_fst.prodMk (measurable_mehlerBase.comp measurable_snd))).mul
      (hBm.comp (measurable_fst.prodMk ((measurable_mehlerShift Λ u).comp measurable_snd)))
  have hM_m : Measurable M := hAB_m.eNorm.lintegral_prod_left'
  have hM_sq_le : ∫⁻ ω, M ω ^ 2 ∂(mehlerCouplingLaw Λ) ≤ R := lintegral_sq_AB_le hAm hBm hu
  have hM_one_lt : ∫⁻ ω, M ω ∂(mehlerCouplingLaw Λ) < ⊤ := by
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (mehlerCouplingLaw Λ)
      Real.HolderConjugate.two_two hM_m.aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ ↦ (1 : ℝ≥0∞)) _)
    have hcs' : ∫⁻ ω, M ω ∂(mehlerCouplingLaw Λ) ≤ R ^ (1 / 2 : ℝ) := by
      refine (lintegral_congr fun ω ↦ (mul_one _).symm).trans_le (hcs.trans ?_)
      simp only [lintegral_const, measure_univ, mul_one, ENNReal.rpow_two, one_pow,
        ENNReal.one_rpow]
      exact ENNReal.rpow_le_rpow hM_sq_le (by norm_num)
    exact hcs'.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hR_ne)
  have hAB_int : Integrable (fun p : X × _ ↦
      A p.1 (mehlerBase p.2) * B p.1 (mehlerShift Λ u p.2)) (Λ.prod (mehlerCouplingLaw Λ)) :=
    ⟨hAB_m.aestronglyMeasurable,
      by rw [HasFiniteIntegral, lintegral_prod_symm _ hAB_m.eNorm.aemeasurable]; exact hM_one_lt⟩
  have hAH_m : Measurable fun p : X × _ ↦ A p.1 (mehlerBase p.2) * H p.1 (mehlerBase p.2) :=
    (hAm.comp (measurable_fst.prodMk (measurable_mehlerBase.comp measurable_snd))).mul
      (hHm.comp (measurable_fst.prodMk (measurable_mehlerBase.comp measurable_snd)))
  have hAH_ce : ∀ᵐ x ∂Λ, (fun ω ↦ A x (mehlerBase ω) * H x (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
      (mehlerCouplingLaw Λ)[fun ω ↦ A x (mehlerBase ω) * B x (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance] := by
    filter_upwards [hB, hH, hAB_int.prod_right_ae] with x hxB hxH hxAB
    have hAx_sm : StronglyMeasurable[MeasurableSpace.comap mehlerBase inferInstance]
        (fun ω ↦ A x (mehlerBase ω)) :=
      ((hAm.comp (measurable_const.prodMk measurable_id)).comp
        (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hxB_s : Integrable (fun ω ↦ B x (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
      (hmp_s.integrable_comp
        (hBm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hxB
    have hpo : (mehlerCouplingLaw Λ)[fun ω ↦ A x (mehlerBase ω) * B x (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance] =ᵐ[mehlerCouplingLaw Λ]
        fun ω ↦ A x (mehlerBase ω) *
          (mehlerCouplingLaw Λ)[fun y ↦ B x (mehlerShift Λ u y) |
            MeasurableSpace.comap mehlerBase inferInstance] ω :=
      condExp_mul_of_stronglyMeasurable_left hAx_sm hxAB hxB_s
    filter_upwards [hxH, hpo] with ω h1 h2; rw [h1, ← h2]
  have hAH_int : Integrable (fun p : X × _ ↦
      A p.1 (mehlerBase p.2) * H p.1 (mehlerBase p.2)) (Λ.prod (mehlerCouplingLaw Λ)) := by
    refine ⟨hAH_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hAH_m.eNorm.aemeasurable]
    have hle_x : ∀ᵐ x ∂Λ, ∫⁻ ω, ‖A x (mehlerBase ω) * H x (mehlerBase ω)‖ₑ ∂(mehlerCouplingLaw Λ) ≤
        ∫⁻ ω, ‖A x (mehlerBase ω) * B x (mehlerShift Λ u ω)‖ₑ ∂(mehlerCouplingLaw Λ) := by
      filter_upwards [hAH_ce] with x hx
      have hm1 : AEStronglyMeasurable (fun ω ↦ A x (mehlerBase ω) * H x (mehlerBase ω))
          (mehlerCouplingLaw Λ) :=
        (hAH_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun ω ↦ A x (mehlerBase ω) * B x (mehlerShift Λ u ω))
          (mehlerCouplingLaw Λ) :=
        (hAB_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [← eLpNorm_one_eq_lintegral_eNorm hm1, ← eLpNorm_one_eq_lintegral_eNorm hm2,
        eLpNorm_congr_ae hx]
      exact eLpNorm_condExp_le_eLpNorm _ le_rfl
    calc ∫⁻ x, ∫⁻ ω, ‖A x (mehlerBase ω) * H x (mehlerBase ω)‖ₑ ∂(mehlerCouplingLaw Λ) ∂Λ
        ≤ ∫⁻ x, ∫⁻ ω, ‖A x (mehlerBase ω) * B x (mehlerShift Λ u ω)‖ₑ
            ∂(mehlerCouplingLaw Λ) ∂Λ := lintegral_mono_ae hle_x
      _ = ∫⁻ ω, M ω ∂(mehlerCouplingLaw Λ) := by
          rw [← lintegral_prod _ hAB_m.eNorm.aemeasurable,
            lintegral_prod_symm _ hAB_m.eNorm.aemeasurable]
      _ < ⊤ := hM_one_lt
  have hae_int_μ : ∀ᵐ μ ∂Λ.poissonLaw, Integrable (fun x ↦ A x μ * H x μ) Λ := by
    have hS : MeasurableSet {μ : Measure X | Integrable (fun x ↦ A x μ * H x μ) Λ} := by
      rw [show {μ : Measure X | Integrable (fun x ↦ A x μ * H x μ) Λ} =
          {μ : Measure X | ∫⁻ x, ‖A x μ * H x μ‖ₑ ∂Λ < ⊤} by
        ext μ; exact ⟨fun h ↦ h.2, fun h ↦
          ⟨((hAm.mul hHm).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, h⟩⟩]
      exact measurableSet_lt (hAm.mul hHm).eNorm.lintegral_prod_left' measurable_const
    rw [ae_iff,
      show {a | ¬Integrable (fun x ↦ A x a * H x a) Λ} =
        {μ : Measure X | Integrable (fun x ↦ A x μ * H x μ) Λ}ᶜ from rfl,
      ← hmp_b.measure_preimage hS.compl.nullMeasurableSet]
    exact ae_iff.mp hAH_int.prod_left_ae
  refine ⟨fun _ ↦ hae_int_μ, ?_⟩
  let g₀ : Measure X → ℝ := fun μ ↦ ∫ x, A x μ * H x μ ∂Λ
  have hg₀_m : Measurable g₀ := (hAm.mul hHm).stronglyMeasurable.integral_prod_left'.measurable
  let F : _ → ℝ := fun ω ↦ ∫ x, A x (mehlerBase ω) * B x (mehlerShift Λ u ω) ∂Λ
  have hF_m : Measurable F := hAB_m.stronglyMeasurable.integral_prod_left'.measurable
  have heLp2_le : eLpNorm g₀ 2 Λ.poissonLaw ≤ eLpNorm F 2 (mehlerCouplingLaw Λ) := by
    rw [← eLpNorm_comp_measurePreserving hg₀_m.aestronglyMeasurable hmp_b]
    change eLpNorm (fun ω ↦ g₀ (mehlerBase ω)) 2 (mehlerCouplingLaw Λ) ≤ _
    rw [eLpNorm_congr_ae (condExp_integral_AH_eq hAm hHm hAB_int hAH_int hAH_ce)]
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  have hF_le_M : eLpNorm F 2 (mehlerCouplingLaw Λ) ≤ R ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF_m.aestronglyMeasurable, ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ ω, ‖F ω‖ₑ ^ (2 : ℝ) ∂(mehlerCouplingLaw Λ)
        ≤ ∫⁻ ω, M ω ^ (2 : ℝ) ∂(mehlerCouplingLaw Λ) :=
          lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _)
            (by positivity)
      _ ≤ R := by simpa only [ENNReal.rpow_two] using hM_sq_le
  have hg₀_sq : ∫⁻ μ, ENNReal.ofReal (g₀ μ ^ 2) ∂Λ.poissonLaw =
      (eLpNorm g₀ 2 Λ.poissonLaw) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg₀_m.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun μ ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  change ∫⁻ μ, ENNReal.ofReal (g₀ μ ^ 2) ∂Λ.poissonLaw ≤ R
  rw [hg₀_sq]
  calc (eLpNorm g₀ 2 Λ.poissonLaw) ^ (2 : ℝ)
      ≤ (R ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (heLp2_le.trans hF_le_M) (by positivity)
    _ = R := by rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

/-- **Conditional Jensen and Cauchy–Schwarz bound for `poissonMehlerParam`**: specialization of
`lintegral_sq_integral_mul_condExp_mehlerShift_le` to `H x = poissonMehlerParam Λ να B₀ u (φ x)`. -/
theorem lintegral_sq_integral_mul_poissonMehlerParam_le {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {A : X → Measure X → ℝ}
    {B₀ : α → Measure X → ℝ} {φ : X → α}
    (hAm : Measurable (Function.uncurry A)) (hB₀m : Measurable (Function.uncurry B₀))
    (hφ : Measurable φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ᵐ x ∂Λ, Integrable (B₀ (φ x)) Λ.poissonLaw)
    (hH : ∀ᵐ x ∂Λ,
      poissonMehlerParam Λ να B₀ u (φ x) =ᵐ[Λ.poissonLaw] poissonMehler Λ u (B₀ (φ x))) :
    let R := ∫⁻ p : X × X,
      (∫⁻ μ, ENNReal.ofReal (A p.1 μ ^ 2 * A p.2 μ ^ 2) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (B₀ (φ p.1) μ ^ 2 * B₀ (φ p.2) μ ^ 2) ∂Λ.poissonLaw) ^
        (1 / 2 : ℝ) ∂(Λ.prod Λ)
    (R < ⊤ → ∀ᵐ μ ∂Λ.poissonLaw,
      Integrable (fun x ↦ A x μ * poissonMehlerParam Λ να B₀ u (φ x) μ) Λ) ∧
    ∫⁻ μ, ENNReal.ofReal
        ((∫ x, A x μ * poissonMehlerParam Λ να B₀ u (φ x) μ ∂Λ) ^ 2) ∂Λ.poissonLaw ≤ R := by
  have hmp_b := measurePreserving_mehlerBase Λ
  have hBm : Measurable (Function.uncurry fun x μ ↦ B₀ (φ x) μ) :=
    hB₀m.comp ((hφ.comp measurable_fst).prodMk measurable_snd)
  have hHm : Measurable (Function.uncurry fun x μ ↦ poissonMehlerParam Λ να B₀ u (φ x) μ) :=
    (measurable_poissonMehlerParam_uncurry Λ να B₀).comp
      (measurable_const.prodMk ((hφ.comp measurable_fst).prodMk measurable_snd))
  have hH_ce : ∀ᵐ x ∂Λ,
      (fun ω ↦ poissonMehlerParam Λ να B₀ u (φ x) (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
        (mehlerCouplingLaw Λ)[fun ω ↦ B₀ (φ x) (mehlerShift Λ u ω) |
          MeasurableSpace.comap mehlerBase inferInstance] := by
    filter_upwards [hB, hH] with x hxB hxH
    have hx_m : Measurable (B₀ (φ x)) := hBm.comp (measurable_const.prodMk measurable_id)
    exact (hmp_b.quasiMeasurePreserving.ae_eq_comp hxH).trans
      (poissonMehler_ae_eq_condExp hx_m hxB hu)
  exact lintegral_sq_integral_mul_condExp_mehlerShift_le (A := A) (B := fun x μ ↦ B₀ (φ x) μ)
    (H := fun x μ ↦ poissonMehlerParam Λ να B₀ u (φ x) μ) hAm hBm hHm hu hB hH_ce

end MehlerProperties

end PaperLib.ProbabilityTheory
