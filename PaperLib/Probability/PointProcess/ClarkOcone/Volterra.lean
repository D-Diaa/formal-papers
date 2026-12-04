module

public import PaperLib.Probability.PointProcess.ClarkOcone.ItoIsometry
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import PaperLib.Probability.PointProcess.CountingIntensity.Survival
import PaperLib.Probability.PointProcess.SpecificEntropy
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.Quantile

/-!
# Backward Volterra Gronwall Lemma for Conditional Poisson Malliavin Derivatives

Establishes the finite-measure rectangle backward Volterra Gronwall conditional expectation
reduction (`condExp_restrict_eq_of_supported`) used in the proof of the atomless-time `L¹`
Poisson Clark–Ocone theorem, together with filtration and independence helpers.

## Main declarations

* `TauCeti.Probability.ClarkOcone.productLeftHistory_eq_comap_restrict_Iio`:
  identification of `productLeftHistory Y u` with the comap of `μ ↦ μ.restrict (Iio u ×ˢ univ)`.
* `TauCeti.Probability.ClarkOcone.measurable_restrict_leftHistory`:
  measurability of `μ ↦ μ.restrict E` on `productLeftHistory Y u`.
* `TauCeti.Probability.ClarkOcone.condExp_productLeftHistory_eq_integral`:
  disintegration formula for `Λ.poissonLaw[f | productLeftHistory Y u]`.
* `TauCeti.Probability.ClarkOcone.ae_restrict_Ioc_distinct_times_and_sum`:
  almost-sure simplicity, integer-valuedness, and finiteness of time projections on `Ioc 0 S ×ˢ A`.
* `TauCeti.Probability.ClarkOcone.condExp_restrict_eq_of_supported`:
  backward Volterra Gronwall reduction `Π_Λ[G | ℋ_r] =ᵐ[Π_Λ] fun μ ↦ G (μ.restrict (Ioc 0 r ×ˢ A))`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace TauCeti.Probability.ClarkOcone

/-! ### Filtration, Time-Projection, and Volterra Gronwall Helpers -/

section Helpers

lemma productLeftHistory_eq_comap_restrict_Iio {Y : Type*} [MeasurableSpace Y]
    (u : ℝ) :
    productLeftHistory Y u =
      MeasurableSpace.comap (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio u ×ˢ univ))
        inferInstance := by
  rw [productLeftHistory_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le (α := MeasurableSpace (Measure (ℝ × Y))) fun r (hr : r < u) ↦ ?_
    rw [productHistoryFiltration_apply]
    have hIic : Iic r ∩ Iio u = Iic r := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Iio, and_iff_left_iff_imp]
      exact fun hxr ↦ hxr.trans_lt hr
    have hcomp : (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iic r ×ˢ univ)) =
        (fun ν : Measure (ℝ × Y) ↦ ν.restrict (Iic r ×ˢ univ)) ∘
          fun μ ↦ μ.restrict (Iio u ×ˢ univ) := by
      ext μ; simp only [comp_apply]
      rw [Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ), prod_inter_prod,
        inter_univ, hIic]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measure.measurable_restrict (measurableSet_Iic.prod MeasurableSet.univ)).comap_le
  · refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
    change Measurable[⨆ r < u, productHistoryFiltration Y r]
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio u ×ˢ univ))
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let r (n : ℕ) : ℝ := u - 1 / ((n : ℝ) + 1)
    have hr_lt (n : ℕ) : r n < u := sub_lt_self u (by positivity)
    have hr_mono : Monotone r := by
      intro a b hab
      refine sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) u
    have hIio : Iio u = ⋃ n : ℕ, Iic (r n) := by
      ext x; simp only [mem_Iio, mem_iUnion, mem_Iic]; constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (u - x))
        refine ⟨n, ?_⟩
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : 1 / ((n : ℝ) + 1) < u - x := by
          rw [div_lt_iff₀ hpos]
          have h2 : 1 < (n : ℝ) * (u - x) := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
          nlinarith
        linarith [show r n = u - 1 / ((n : ℝ) + 1) from rfl]
      · rintro ⟨n, hxn⟩; exact hxn.trans_lt (hr_lt n)
    have heq : (fun μ : Measure (ℝ × Y) ↦ (μ.restrict (Iio u ×ˢ univ)) s) =
        fun μ ↦ ⨆ n : ℕ, (μ.restrict (Iic (r n) ×ˢ univ)) s := by
      ext μ
      have hU : s ∩ (Iio u ×ˢ univ) = ⋃ n : ℕ, s ∩ (Iic (r n) ×ˢ univ) := by
        rw [hIio, iUnion_prod_const, inter_iUnion]
      have hmono_set : Monotone fun n : ℕ ↦ s ∩ (Iic (r n) ×ˢ univ) := fun a b hab ↦
        inter_subset_inter_right _ (prod_mono (Iic_subset_Iic.mpr (hr_mono hab)) Subset.rfl)
      rw [Measure.restrict_apply hs, hU, hmono_set.measure_iUnion]
      refine iSup_congr fun n ↦ (Measure.restrict_apply hs).symm
    rw [heq]
    refine Measurable.iSup fun n ↦ ?_
    have hm_r : Measurable[productHistoryFiltration Y (r n)]
        (fun μ : Measure (ℝ × Y) ↦ (μ.restrict (Iic (r n) ×ˢ univ)) s) := by
      rw [productHistoryFiltration_apply]
      exact (Measure.measurable_coe hs).comp (comap_measurable _)
    rw [← productLeftHistory_def]
    exact hm_r.mono (productHistoryFiltration_le_productLeftHistory (hr_lt n)) le_rfl

lemma measurable_restrict_leftHistory {Y : Type*} [MeasurableSpace Y]
    {E : Set (ℝ × Y)} (hE : MeasurableSet E) (u : ℝ) :
    Measurable[productLeftHistory Y u, productLeftHistory Y u]
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict E) := by
  rw [productLeftHistory_eq_comap_restrict_Iio u]
  refine measurable_comap_iff.mpr ?_
  have hcomp : ((fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio u ×ˢ univ)) ∘
      fun μ : Measure (ℝ × Y) ↦ μ.restrict E) =
      (fun ν : Measure (ℝ × Y) ↦ ν.restrict E) ∘
        fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio u ×ˢ univ) := by
    ext μ; simp only [comp_apply]
    rw [Measure.restrict_restrict (measurableSet_Iio.prod MeasurableSet.univ),
      Measure.restrict_restrict hE, inter_comm]
  rw [hcomp]
  exact (Measure.measurable_restrict hE).comp (comap_measurable _)

lemma indepFun_restrict_two {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    IndepFun (fun μ : Measure X ↦ μ.restrict A) (fun μ : Measure X ↦ μ.restrict B)
      Λ.poissonLaw :=
  (isPoissonRandomMeasure_poissonLaw Λ).indepFun_restrict hA hB hAB

lemma measurePreserving_restrict_add_compl {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) :
    MeasurePreserving (fun q : Measure X × Measure X ↦ q.1.restrict B + q.2.restrict Bᶜ)
      (Λ.poissonLaw.prod Λ.poissonLaw)
      (Λ.poissonLaw.map fun μ ↦ μ.restrict B + μ.restrict Bᶜ) := by
  have hmB : Measurable fun μ : Measure X ↦ μ.restrict B := Measure.measurable_restrict hB
  have hmBc : Measurable fun μ : Measure X ↦ μ.restrict Bᶜ := Measure.measurable_restrict hB.compl
  have hind := indepFun_restrict_two (Λ := Λ) hB hB.compl disjoint_compl_right
  have hprod : Λ.poissonLaw.map (fun μ : Measure X ↦ (μ.restrict B, μ.restrict Bᶜ)) =
      (Λ.poissonLaw.map fun μ ↦ μ.restrict B).prod
        (Λ.poissonLaw.map fun μ ↦ μ.restrict Bᶜ) :=
    hind.map_prod_eq_prod_map_map hmB.aemeasurable hmBc.aemeasurable
  have hm_sum : Measurable fun p : Measure X × Measure X ↦ p.1 + p.2 :=
    measurable_fst.add measurable_snd
  have hm_pair : Measurable fun q : Measure X × Measure X ↦ (q.1.restrict B, q.2.restrict Bᶜ) :=
    (hmB.comp measurable_fst).prodMk (hmBc.comp measurable_snd)
  refine ⟨hm_sum.comp hm_pair, ?_⟩
  have hcomp : (fun q : Measure X × Measure X ↦ q.1.restrict B + q.2.restrict Bᶜ) =
      (fun p : Measure X × Measure X ↦ p.1 + p.2) ∘
        fun q : Measure X × Measure X ↦ (q.1.restrict B, q.2.restrict Bᶜ) := rfl
  have hm1 : (Λ.poissonLaw.prod Λ.poissonLaw).map
      (fun q : Measure X × Measure X ↦ (q.1.restrict B, q.2.restrict Bᶜ)) =
      (Λ.poissonLaw.map fun μ ↦ μ.restrict B).prod (Λ.poissonLaw.map fun μ ↦ μ.restrict Bᶜ) := by
    change (Λ.poissonLaw.prod Λ.poissonLaw).map
      (Prod.map (fun μ ↦ μ.restrict B) (fun μ ↦ μ.restrict Bᶜ)) = _
    exact (Measure.map_prod_map Λ.poissonLaw Λ.poissonLaw hmB hmBc).symm
  rw [hcomp, ← Measure.map_map hm_sum hm_pair, hm1, ← hprod,
    Measure.map_map hm_sum (hmB.prodMk hmBc)]
  rfl

lemma measurePreserving_restrict_split {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) :
    MeasurePreserving (fun q : Measure X × Measure X ↦ q.1.restrict B + q.2.restrict Bᶜ)
      (Λ.poissonLaw.prod Λ.poissonLaw) Λ.poissonLaw := by
  have h := measurePreserving_restrict_add_compl (Λ := Λ) hB
  have hid : (fun μ : Measure X ↦ μ.restrict B + μ.restrict Bᶜ) = id :=
    funext fun μ ↦ Measure.restrict_add_restrict_compl hB
  rwa [hid, Measure.map_id] at h

lemma condExp_productLeftHistory_eq_integral {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] (u : ℝ) {f : Measure (ℝ × Y) → ℝ}
    (hf_m : Measurable f) (hf_int : Integrable f Λ.poissonLaw) :
    Λ.poissonLaw[f | productLeftHistory Y u] =ᵐ[Λ.poissonLaw] fun μ ↦
      ∫ ν, f (μ.restrict (Iio u ×ˢ univ) + ν.restrict (Ici u ×ˢ univ)) ∂Λ.poissonLaw := by
  have hIio : MeasurableSet (Iio u ×ˢ (univ : Set Y)) := measurableSet_Iio.prod MeasurableSet.univ
  have hIci : MeasurableSet (Ici u ×ˢ (univ : Set Y)) := measurableSet_Ici.prod MeasurableSet.univ
  have hcompl : (Iio u ×ˢ (univ : Set Y))ᶜ = Ici u ×ˢ (univ : Set Y) := by
    ext ⟨t, y⟩; simp [not_lt]
  have hind : Indep (MeasurableSpace.comap (fun μ : Measure (ℝ × Y) ↦
      μ.restrict (Ici u ×ˢ univ)) inferInstance) (productLeftHistory Y u) Λ.poissonLaw := by
    rw [productLeftHistory_eq_comap_restrict_Iio u]
    exact (IndepFun_iff_Indep _ _ _).mp (indepFun_restrict_two (Λ := Λ) hIci hIio (by
      rw [← hcompl]; exact disjoint_compl_left))
  have hX : Measurable[productLeftHistory Y u]
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio u ×ˢ univ)) := by
    rw [productLeftHistory_eq_comap_restrict_Iio u]
    exact comap_measurable _
  have hsum : (fun μ : Measure (ℝ × Y) ↦
      f (μ.restrict (Iio u ×ˢ univ) + μ.restrict (Ici u ×ˢ univ))) = f :=
    funext fun μ ↦ congrArg f (by rw [← hcompl]; exact Measure.restrict_add_restrict_compl hIio)
  have hc := condExp_comp_prodMk_ae_eq_integral_of_indep (productLeftHistory_le u) hX
    (Measure.measurable_restrict hIci) hind
    (f := fun p : Measure (ℝ × Y) × Measure (ℝ × Y) ↦ f (p.1 + p.2))
    (hf_m.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
    (hsum.symm ▸ hf_int)
  dsimp only at hc
  rw [hsum] at hc
  refine hc.mono fun μ hμ ↦ ?_
  rw [hμ]
  exact integral_map (Measure.measurable_restrict hIci).aemeasurable
    (hf_m.comp (measurable_const.add measurable_id)).aestronglyMeasurable

lemma integrable_restrict_past_of_supported {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    {S r : ℝ} (hr : r ∈ Icc 0 S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞)
    {G : Measure (ℝ × Y) → ℝ} (hGm : Measurable G)
    (hG_supp : ∀ μ, G (μ.restrict (Ioc 0 S ×ˢ A)) = G μ)
    (hG_int : Integrable G ((μ_t.prod μ_y).poissonLaw)) :
    Integrable (fun μ ↦ G (μ.restrict (Ioc 0 r ×ˢ A))) ((μ_t.prod μ_y).poissonLaw) := by
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have h1 : MeasurableSet (Ioc 0 r ×ˢ A) := measurableSet_Ioc.prod hA
  have h2 : MeasurableSet (Ioc r S ×ˢ A) := measurableSet_Ioc.prod hA
  have hdisj : Disjoint (Ioc 0 r ×ˢ A) (Ioc r S ×ˢ A) :=
    Set.disjoint_left.mpr fun p h1p h2p ↦ h2p.1.1.not_ge h1p.1.2
  have hunion : Ioc 0 S ×ˢ A = Ioc 0 r ×ˢ A ∪ Ioc r S ×ˢ A := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc hr.1 hr.2]
  have hG_eq_on (μ : Measure (ℝ × Y)) (h0 : μ (Ioc r S ×ˢ A) = 0) :
      G (μ.restrict (Ioc 0 r ×ˢ A)) = G μ := by
    have hres0 : μ.restrict (Ioc r S ×ˢ A) = 0 := Measure.restrict_eq_zero.mpr h0
    have hsplit : μ.restrict (Ioc 0 S ×ˢ A) =
        μ.restrict (Ioc 0 r ×ˢ A) + μ.restrict (Ioc r S ×ˢ A) := by
      rw [hunion, Measure.restrict_union hdisj h2]
    rw [← hG_supp μ, hsplit, hres0, add_zero]
  have hind : IndepFun (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Ioc 0 r ×ˢ A))
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Ioc r S ×ˢ A)) P₀ :=
    indepFun_restrict_two h1 h2 hdisj
  have hvoid_m : MeasurableSet {μ : Measure (ℝ × Y) | μ (Ioc r S ×ˢ A) = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe h2) measurable_const
  let f1 : Measure (ℝ × Y) → ℝ≥0∞ := fun μ ↦ ‖G (μ.restrict (Ioc 0 r ×ˢ A))‖ₑ
  let f2 : Measure (ℝ × Y) → ℝ≥0∞ :=
    {μ : Measure (ℝ × Y) | μ (Ioc r S ×ˢ A) = 0}.indicator 1
  have hf1_m : Measurable f1 := (hGm.comp (Measure.measurable_restrict h1)).eNorm
  have hf2_m : Measurable f2 := measurable_one.indicator hvoid_m
  have hind_f : IndepFun f1 f2 P₀ := by
    have hf1_eq : f1 = (fun ν : Measure (ℝ × Y) ↦ ‖G ν‖ₑ) ∘ fun μ ↦ μ.restrict (Ioc 0 r ×ˢ A) :=
      rfl
    have hf2_eq : f2 = ({ν : Measure (ℝ × Y) | ν univ = 0}.indicator 1) ∘
        fun μ ↦ μ.restrict (Ioc r S ×ˢ A) := by
      ext μ
      by_cases h0 : μ (Ioc r S ×ˢ A) = 0
      · simp [f2, h0]
      · simp [f2, h0]
    rw [hf1_eq, hf2_eq]
    exact hind.comp hGm.eNorm
      (measurable_one.indicator (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ)
        measurable_const))
  have hprod_eq : (∫⁻ μ, f1 μ ∂P₀) * (∫⁻ μ, f2 μ ∂P₀) = ∫⁻ μ, f1 μ * f2 μ ∂P₀ :=
    (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf1_m hf2_m hind_f).symm
  have hf2_pos : 0 < ∫⁻ μ, f2 μ ∂P₀ := by
    rw [lintegral_indicator_one hvoid_m]
    have hvoid_eq : P₀ {μ | μ (Ioc r S ×ˢ A) = 0} = Measure.voidProb P₀ id (Ioc r S ×ˢ A) :=
      (Measure.voidProb_def P₀ id (Ioc r S ×ˢ A)).symm
    rw [hvoid_eq, hp.voidProb_eq h2, ENNReal.coe_pos]
    have hΛ_lt : Λ (Ioc r S ×ˢ A) < ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top
        ((measure_mono (Ioc_subset_Ioc_left hr.1)).trans_lt hμ_t) hμ_yA
    exact pos_iff_ne_zero.mpr (mt ENNReal.expNeg_eq_zero_iff.mp hΛ_lt.ne)
  have hmul_lt : (∫⁻ μ, f1 μ ∂P₀) * (∫⁻ μ, f2 μ ∂P₀) < ∞ := by
    rw [hprod_eq]
    refine lt_of_le_of_lt (lintegral_mono fun μ ↦ ?_) hG_int.2
    by_cases h0 : μ (Ioc r S ×ˢ A) = 0
    · simp [f1, f2, h0, hG_eq_on μ h0]
    · simp [f2, h0]
  have hf1_lt : ∫⁻ μ, f1 μ ∂P₀ < ∞ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_mul hf2_pos.ne'] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  exact ⟨(hGm.comp (Measure.measurable_restrict h1)).aestronglyMeasurable, hf1_lt⟩

private lemma real_integral_Ioc_cdf_pow {ν : Measure ℝ} [IsFiniteMeasure ν]
    [NullSingletonClass ν] {u S : ℝ} (_ : u ≤ S) (k : ℕ) :
    ∫ t in Ioc u S, (ν.real (Ioc t S)) ^ k ∂ν =
      (ν.real (Ioc u S)) ^ (k + 1) / ((k : ℝ) + 1) := by
  let ν₀ : Measure ℝ := ν.restrict (Ioc u S)
  have : IsFiniteMeasure ν₀ := inferInstance
  by_cases h0 : ν₀ univ = 0
  · have hμ0 : ν (Ioc u S) = 0 := by simpa [ν₀, Measure.restrict_apply_univ] using h0
    change ∫ t, (ν.real (Ioc t S)) ^ k ∂ν₀ = _
    have hint0 : ∫ t, (ν.real (Ioc t S)) ^ k ∂ν₀ = 0 := by
      rw [Measure.measure_univ_eq_zero.mp h0, integral_zero_measure]
    rw [hint0, show ν.real (Ioc u S) = 0 by simp [Measure.real, hμ0]]
    simp [zero_pow (Nat.succ_ne_zero k)]
  · let : NeZero ν₀ := ⟨fun h ↦ h0 (by simp [h])⟩
    let Pν : Measure ℝ := (ν₀ univ)⁻¹ • ν₀
    have : IsProbabilityMeasure Pν := ⟨by
      rw [smul_apply, smul_eq_mul,
        ENNReal.inv_mul_cancel (NeZero.ne (ν₀ univ)) (measure_ne_top ν₀ univ)]⟩
    have : NullSingletonClass Pν := ⟨fun x ↦ by simp [Pν]⟩
    have hν0_pos : 0 < ν.real (Ioc u S) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      refine ⟨?_, measure_lt_top ν _⟩
      rw [← Measure.restrict_apply_univ]
      exact pos_iff_ne_zero.mpr h0
    have hIoc_eq (t : ℝ) (ht : t ∈ Ioc u S) :
        ν.real (Ioc t S) = ν.real (Ioc u S) * (1 - ProbabilityTheory.cdf Pν t) := by
      have hdisj : Disjoint (Ioc u t) (Ioc t S) := Ioc_disjoint_Ioc_of_le le_rfl
      have htot : Ioc u S = Ioc u t ∪ Ioc t S := (Ioc_union_Ioc_eq_Ioc ht.1.le ht.2).symm
      have hsum : ν.real (Ioc u S) = ν.real (Ioc u t) + ν.real (Ioc t S) := by
        rw [htot, measureReal_union hdisj measurableSet_Ioc]
      have hcdf : ProbabilityTheory.cdf Pν t = ν.real (Ioc u t) / ν.real (Ioc u S) := by
        rw [ProbabilityTheory.cdf_eq_real, Measure.real, smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv]
        have hinter : Iic t ∩ Ioc u S = Ioc u t := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨hx1, hx2, _⟩ ↦ ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1, hx2.trans ht.2⟩⟩
        rw [Measure.restrict_apply measurableSet_Iic, hinter,
          Measure.restrict_apply_univ, ← Measure.real, ← Measure.real, inv_mul_eq_div]
      rw [hcdf, one_sub_div hν0_pos.ne']
      have hsub_add : ν.real (Ioc u S) - ν.real (Ioc u t) = ν.real (Ioc t S) := by linarith
      rw [hsub_add, mul_div_cancel₀ _ hν0_pos.ne']
    have hcongr : ∫ t in Ioc u S, (ν.real (Ioc t S)) ^ k ∂ν =
        ∫ t in Ioc u S, (ν.real (Ioc u S)) ^ k * (1 - ProbabilityTheory.cdf Pν t) ^ k ∂ν := by
      refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun t ht ↦ ?_)
      rw [hIoc_eq t ht, mul_pow]
    rw [hcongr, integral_const_mul]
    have hPν_int : ∫ t in Ioc u S, (1 - ProbabilityTheory.cdf Pν t) ^ k ∂ν =
        ν.real (Ioc u S) * ∫ t, (1 - ProbabilityTheory.cdf Pν t) ^ k ∂Pν := by
      change ∫ t, (1 - ProbabilityTheory.cdf Pν t) ^ k ∂ν₀ = _
      have heq : ν₀ = (ENNReal.ofReal (ν.real (Ioc u S))) • Pν := by
        dsimp only [Pν]
        rw [smul_smul, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _),
          Measure.restrict_apply_univ,
          ENNReal.mul_inv_cancel (by simpa [ν₀, Measure.restrict_apply_univ] using h0)
            (measure_ne_top _ _), one_smul]
      rw [heq, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (measureReal_nonneg)]
    rw [hPν_int]
    have hmap : ∫ t, (1 - ProbabilityTheory.cdf Pν t) ^ k ∂Pν =
        ∫ x in Icc (0 : ℝ) 1, (1 - x) ^ k ∂volume := by
      have hm_cdf : Measurable (ProbabilityTheory.cdf Pν) :=
        (ProbabilityTheory.monotone_cdf Pν).measurable
      have hcont : Continuous fun x : ℝ ↦ (1 - x) ^ k := (continuous_const.sub continuous_id).pow k
      rw [← Measure.cdf_map_eq_volume_restrict Pν,
        integral_map hm_cdf.aemeasurable hcont.aestronglyMeasurable]
    have hcalc : ∫ x in Icc (0 : ℝ) 1, (1 - x) ^ k ∂volume = 1 / ((k : ℝ) + 1) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun y ↦ y ^ k) 1]
      simp only [sub_zero, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero k), one_pow]
    rw [hmap, hcalc]
    ring

private lemma volterra_eq_zero_of_bound {μ_t : Measure ℝ} [NullSingletonClass μ_t]
    {r S c M : ℝ} (hc0 : 0 ≤ c) (hM0 : 0 ≤ M) (hμ_t : μ_t (Ioc r S) < ∞)
    {H : ℝ → ℝ} (hH_bdd : ∀ u ∈ Icc r S, |H u| ≤ M)
    (hH_int : ∀ u ∈ Icc r S, IntegrableOn H (Ioc u S) μ_t)
    (hH_eq : ∀ u ∈ Icc r S, H u = c * ∫ t in Ioc u S, H t ∂μ_t) :
    ∀ u ∈ Icc r S, H u = 0 := by
  let ν : Measure ℝ := μ_t.restrict (Ioc r S)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hμ_t.ne
  have : NullSingletonClass ν := inferInstance
  have hpow (k : ℕ) : ∀ u ∈ Icc r S,
      |H u| ≤ M * (c * ν.real (Ioc u S)) ^ k / (Nat.factorial k : ℝ) := by
    induction k with
    | zero => intro u hu; simpa using hH_bdd u hu
    | succ k ih =>
      intro u hu
      have hle : |H u| ≤ c * ∫ t in Ioc u S, |H t| ∂μ_t := by
        rw [hH_eq u hu, abs_mul, abs_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc0
      have hanti : Antitone fun t : ℝ ↦ ν.real (Ioc t S) := fun a b hab ↦
        measureReal_mono (Ioc_subset_Ioc_left hab) (measure_ne_top ν _)
      have hm_ν : Measurable fun t : ℝ ↦ ν.real (Ioc t S) := hanti.measurable
      have hint_rhs : IntegrableOn
          (fun t ↦ M * (c * ν.real (Ioc t S)) ^ k / (Nat.factorial k : ℝ)) (Ioc u S) μ_t := by
        have : IsFiniteMeasure (μ_t.restrict (Ioc u S)) :=
          isFiniteMeasure_restrict.mpr ((measure_mono (Ioc_subset_Ioc_left hu.1)).trans_lt hμ_t).ne
        have hm_f : Measurable fun t : ℝ ↦ M * (c * ν.real (Ioc t S)) ^ k / (Nat.factorial k : ℝ) :=
          ((measurable_const.mul ((measurable_const.mul hm_ν).pow_const k)).div measurable_const)
        refine Integrable.of_bound hm_f.aestronglyMeasurable
          (M * (c * ν.real (Ioc r S)) ^ k / (Nat.factorial k : ℝ)) (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hle_ν : ν.real (Ioc t S) ≤ ν.real (Ioc r S) := by
          rw [Measure.real, Measure.real]
          exact ENNReal.toReal_mono (measure_ne_top ν _) (by
            dsimp only [ν]
            rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
              inter_self]
            exact measure_mono inter_subset_right)
        gcongr
      have hint_mono : ∫ t in Ioc u S, |H t| ∂μ_t ≤
          ∫ t in Ioc u S, M * (c * ν.real (Ioc t S)) ^ k / (Nat.factorial k : ℝ) ∂μ_t := by
        refine setIntegral_mono_on (hH_int u hu).norm hint_rhs measurableSet_Ioc fun t ht ↦ ?_
        exact ih t ⟨hu.1.trans ht.1.le, ht.2⟩
      have hν_eq : ∫ t in Ioc u S, M * (c * ν.real (Ioc t S)) ^ k / (Nat.factorial k : ℝ) ∂μ_t =
          ∫ t in Ioc u S, M * (c * ν.real (Ioc t S)) ^ k / (Nat.factorial k : ℝ) ∂ν := by
        dsimp only [ν]
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc_left hu.1)]
      have hcalc : ∫ t in Ioc u S, M * (c * ν.real (Ioc t S)) ^ k / (Nat.factorial k : ℝ) ∂ν =
          (M * c ^ k / (Nat.factorial k : ℝ)) *
            ((ν.real (Ioc u S)) ^ (k + 1) / ((k : ℝ) + 1)) := by
        simp_rw [mul_pow, show ∀ t, M * (c ^ k * ν.real (Ioc t S) ^ k) / (Nat.factorial k : ℝ) =
            (M * c ^ k / (Nat.factorial k : ℝ)) * ν.real (Ioc t S) ^ k from fun _ ↦ by ring]
        rw [integral_const_mul, real_integral_Ioc_cdf_pow hu.2 k]
      calc |H u|
          ≤ c * ∫ t in Ioc u S, |H t| ∂μ_t := hle
        _ ≤ c * ∫ t in Ioc u S, M * (c * ν.real (Ioc t S)) ^ k / (Nat.factorial k : ℝ) ∂μ_t :=
            mul_le_mul_of_nonneg_left hint_mono hc0
        _ = c * ((M * c ^ k / (Nat.factorial k : ℝ)) *
              ((ν.real (Ioc u S)) ^ (k + 1) / ((k : ℝ) + 1))) := by
            rw [hν_eq, hcalc]
        _ = M * (c * ν.real (Ioc u S)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hne : ((Nat.factorial k : ℝ) * ((k : ℝ) + 1)) ≠ 0 := by positivity
            field_simp [hne]; ring
  intro u hu
  have hlim : Tendsto (fun k : ℕ ↦ M * ((c * ν.real (Ioc u S)) ^ k / (Nat.factorial k : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (c * ν.real (Ioc u S))).tendsto_atTop_zero.const_mul M
  have h0 : |H u| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by
    simpa only [mul_div_assoc] using hpow k u hu)
  exact abs_nonpos_iff.mp h0

end Helpers

/-! ### Step 1: Backward Volterra Gronwall Lemma on a Finite-Measure Rectangle -/

section StepOne

lemma ae_restrict_Ioc_distinct_times_and_sum {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S : ℝ} (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) :
    ∀ᵐ μ ∂(μ_t.prod μ_y).poissonLaw,
      (∀ t : ℝ, ((μ.restrict (Ioc 0 S ×ˢ A)).map Prod.fst) {t} ≤ 1) ∧
      ((μ.restrict (Ioc 0 S ×ˢ A)).map Prod.fst).IsIntegerValued ∧
      μ (Ioc 0 S ×ˢ A) < ∞ := by
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let B : Set (ℝ × Y) := Ioc 0 S ×ˢ A
  have hB : MeasurableSet B := measurableSet_Ioc.prod hA
  have hΛB : Λ B < ∞ := by
    dsimp only [Λ, B]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hμ_t hμ_yA
  let ν : Measure ℝ := (μ_y A) • (μ_t.restrict (Ioc 0 S))
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩; dsimp only [ν]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top hμ_yA hμ_t
  have hν_null : NullSingletonClass ν := ⟨fun x ↦ by simp [ν]⟩
  have hT_prm : IsPoissonRandomMeasure P₀
      (fun μ : Measure (ℝ × Y) ↦ (μ.restrict B).map Prod.fst) ν := by
    have hmap : ν = (Λ.restrict B).map Prod.fst := by
      ext s hs
      rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
      have hinter : Prod.fst ⁻¹' s ∩ B = (s ∩ Ioc 0 S) ×ˢ A := by
        ext ⟨x, y⟩; simp [B, and_assoc]
      rw [hinter, Measure.prod_prod, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
        mul_comm]
    rw [hmap]
    exact ((isPoissonRandomMeasure_poissonLaw Λ).restrict hB).map measurable_fst
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hT_int : ∀ᵐ μ ∂P₀, ((μ.restrict B).map Prod.fst).IsIntegerValued :=
    hT_prm.ae_isIntegerValued
  have hT_simp : ∀ᵐ μ ∂P₀, ∀ t : ℝ, ((μ.restrict B).map Prod.fst) {t} ≤ 1 := by
    let g : ℝ × Measure ℝ → ℝ≥0∞ := fun q ↦
      {p : ℝ × Measure ℝ | p.2 univ < ∞}.indicator
        (fun p ↦ p.2 {p.1} - 1) q
    have hg : Measurable g := by
      have hdiag : MeasurableSet {r : ℝ × ℝ | r.1 = r.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hm2 : Measurable fun p : ℝ × Measure ℝ ↦
          {q : ℝ × Measure ℝ | q.2 univ < ∞}.indicator
            (fun q ↦ ∫⁻ y in univ, {r : ℝ × ℝ | r.1 = r.2}.indicator 1 (q.1, y) ∂q.2) p :=
        Measure.measurable_indicator_lt_top_setLIntegral_param MeasurableSet.univ
          ((measurable_one.indicator hdiag).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have heq : g = fun p : ℝ × Measure ℝ ↦
          {q : ℝ × Measure ℝ | q.2 univ < ∞}.indicator
            (fun q ↦ ∫⁻ y in univ, {r : ℝ × ℝ | r.1 = r.2}.indicator 1 (q.1, y) ∂q.2) p - 1 := by
        ext ⟨t, η⟩
        by_cases hη : η univ < ∞
        · have hpt (y : ℝ) :
              {r : ℝ × ℝ | r.1 = r.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y) =
                ({t} : Set ℝ).indicator 1 y := by
            by_cases h : t = y <;> simp [h, eq_comm]
          simp only [g, mem_ofPred_eq, hη, indicator_of_mem]
          simp_rw [hpt, setLIntegral_univ, lintegral_indicator_one (measurableSet_singleton t)]
        · simp [g, hη]
      rw [heq]
      exact hm2.sub measurable_const
    have hmecke := hT_prm.lintegral_mecke hg
    have hrhs : ∫⁻ t, ∫⁻ μ, g (t, (μ.restrict B).map Prod.fst + Measure.dirac t) ∂P₀ ∂ν = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t ↦ ?_)
      have ht0 : ∀ᵐ μ ∂P₀, ((μ.restrict B).map Prod.fst) {t} = 0 := by
        have hv := hT_prm.voidProb_eq (measurableSet_singleton t)
        rw [Measure.voidProb_def, measure_singleton, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff (measurableSet_eq_fun
          ((Measure.measurable_coe (measurableSet_singleton t)).comp hT_prm.measurable)
          measurable_const)).mpr hv
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ht0, hp.ae_lt_top hB hΛB] with μ hμt hμB
      have hfin : ((μ.restrict B).map Prod.fst + Measure.dirac t) univ < ∞ := by
        rw [add_apply, Measure.map_apply measurable_fst MeasurableSet.univ,
          preimage_univ, Measure.restrict_apply_univ, Measure.dirac_apply' t MeasurableSet.univ]
        simp only [mem_univ, indicator_of_mem, Pi.one_apply]
        exact ENNReal.add_lt_top.mpr ⟨hμB, ENNReal.one_lt_top⟩
      dsimp only [g]
      rw [indicator_of_mem (by simpa using hfin), add_apply, hμt, zero_add,
        Measure.dirac_apply' t (measurableSet_singleton t)]
      simp
    rw [hrhs] at hmecke
    have hΨ_ae := (lintegral_eq_zero_iff (Measure.measurable_indicator_lt_top_setLIntegral
      MeasurableSet.univ hg |>.comp hT_prm.measurable)).mp (le_antisymm (by
        rw [← hmecke]
        refine lintegral_mono_ae ((hp.ae_lt_top hB hΛB).mono fun μ hμB ↦ ?_)
        have hfin : ((μ.restrict B).map Prod.fst) univ < ∞ := by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ]
          exact hμB
        change {μ | μ univ < ∞}.indicator (fun μ ↦ ∫⁻ x in univ, g (x, μ) ∂μ)
            ((μ.restrict B).map Prod.fst) ≤
          ∫⁻ x, g (x, (μ.restrict B).map Prod.fst) ∂((μ.restrict B).map Prod.fst)
        rw [indicator_of_mem hfin, setLIntegral_univ]) bot_le)
    filter_upwards [hp.ae_lt_top hB hΛB, hT_int, hΨ_ae] with μ hμB hμint hΨ0
    intro t
    by_contra ht
    have ht2 : 2 ≤ ((μ.restrict B).map Prod.fst) {t} := by
      have hlt : 1 < ((μ.restrict B).map Prod.fst) {t} := not_le.mp ht
      have hfin_t : ((μ.restrict B).map Prod.fst) {t} < ∞ := by
        refine (measure_mono (subset_univ _)).trans_lt ?_
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ]
        exact hμB
      obtain ⟨n, hn⟩ := hμint.exists_eq_natCast (measurableSet_singleton t) hfin_t
      rw [hn] at hlt ⊢
      have hn1 : 1 < n := by exact_mod_cast hlt
      exact_mod_cast (show 2 ≤ n by omega)
    have hfin : ((μ.restrict B).map Prod.fst) univ < ∞ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
      exact hμB
    have hgt : 1 ≤ g (t, (μ.restrict B).map Prod.fst) := by
      dsimp only [g]; rw [indicator_of_mem (by simpa using hfin)]
      exact ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top (by rwa [one_add_one_eq_two])
    have hpos : 0 < {η : Measure ℝ | η univ < ∞}.indicator
        (fun η ↦ ∫⁻ x in univ, g (x, η) ∂η) ((μ.restrict B).map Prod.fst) := by
      rw [indicator_of_mem (by simpa using hfin), setLIntegral_univ]
      calc (0 : ℝ≥0∞) < ((μ.restrict B).map Prod.fst) {t} := zero_lt_two.trans_le ht2
        _ = ∫⁻ y, ({t} : Set ℝ).indicator 1 y ∂((μ.restrict B).map Prod.fst) :=
            (lintegral_indicator_one (measurableSet_singleton t)).symm
        _ ≤ ∫⁻ y, g (y, (μ.restrict B).map Prod.fst) ∂((μ.restrict B).map Prod.fst) :=
            lintegral_mono fun y ↦ by
              by_cases hy : y = t
              · subst hy; simpa using hgt
              · simp [hy]
    exact hpos.ne' hΨ0
  filter_upwards [hT_simp, hT_int, hp.ae_lt_top hB hΛB] with μ hsimp hint hfin
  exact ⟨hsimp, hint, hfin⟩

private lemma earliest_indicator_integral_eq_one {η : Measure ℝ}
    (hsimp : ∀ t : ℝ, η {t} ≤ 1) (hint : η.IsIntegerValued)
    {r u S : ℝ} (hr0 : 0 ≤ r) (hru : r ≤ u) (huS : u ≤ S)
    (hη_fin : ∀ T ≥ 0, η (Ioc 0 T) < ∞)
    (hru0 : η (Ioc r u) = 0) (huS_pos : 0 < η (Ioc u S)) :
    (∫ t in Ioc u S, (if η (Ioo r t) = 0 then (1 : ℝ) else 0) ∂η) = 1 := by
  have hη_res_int : (η.restrict (Ioi 0)).IsIntegerValued := hint.restrict
  have hdirac := restrict_Ioi_eq_sum_dirac_countingJumpTime hη_res_int hη_fin
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc (hη_fin S (hr0.trans (hru.trans huS)))
  obtain ⟨k₀, hk₀⟩ := hint.exists_eq_natCast measurableSet_Ioc (hη_fin u (hr0.trans hru))
  have hk₀_lt : k₀ < m := by
    have hdisj : Disjoint (Ioc 0 u) (Ioc u S) := Ioc_disjoint_Ioc_of_le le_rfl
    have hun : Ioc 0 S = Ioc 0 u ∪ Ioc u S :=
      (Ioc_union_Ioc_eq_Ioc (hr0.trans hru) huS).symm
    have hsum : η (Ioc 0 S) = η (Ioc 0 u) + η (Ioc u S) := by
      rw [hun, measure_union hdisj measurableSet_Ioc]
    rw [hm, hk₀] at hsum
    have hlt : (k₀ : ℝ≥0∞) < m := by
      rw [hsum]
      exact ENNReal.lt_add_right (ENNReal.natCast_ne_top k₀) huS_pos.ne'
    exact_mod_cast hlt
  let t : Fin m → ℝ := fun j ↦ (countingJumpTime η j).toReal
  have ht_lt_top (j : Fin m) : countingJumpTime η j ≠ ∞ := by
    have hle : countingJumpTime η j ≤ ENNReal.ofReal S := by
      rw [countingJumpTime_le_ofReal_iff hη_fin j (hr0.trans (hru.trans huS)), hm]
      exact_mod_cast j.isLt
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have ht_strict : StrictMono t := fun a b hab ↦ by
    have hlt := countingJumpTime_strictMono_of_lt_top hη_res_int (fun x _ ↦ hsimp x) hη_fin hab
      (ht_lt_top a)
    exact (ENNReal.toReal_lt_toReal (ht_lt_top a) (ht_lt_top b)).mpr hlt
  have ht_Ioc (j : Fin m) : t j ∈ Ioc 0 S := by
    have hpos : 0 < t j := ENNReal.toReal_pos (countingJumpTime_pos hη_fin j).ne' (ht_lt_top j)
    have hle : t j ≤ S := by
      have h1 : countingJumpTime η j ≤ ENNReal.ofReal S := by
        rw [countingJumpTime_le_ofReal_iff hη_fin j (hr0.trans (hru.trans huS)), hm]
        exact_mod_cast j.isLt
      simpa [ENNReal.toReal_ofReal (hr0.trans (hru.trans huS))] using
        (ENNReal.toReal_le_toReal (ht_lt_top j) ENNReal.ofReal_ne_top).mpr h1
    exact ⟨hpos, hle⟩
  have hsum_dirac : η.restrict (Ioc 0 S) = ∑ j : Fin m, Measure.dirac (t j) := by
    have h1 : η.restrict (Ioc 0 S) = (η.restrict (Ioi 0)).restrict (Ioc 0 S) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self]
    rw [h1, hdirac]
    ext s hs
    rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter measurableSet_Ioc),
      FunLike.coe_sum, Finset.sum_apply]
    have hiff (k : ℕ) : (countingJumpTime η k ≠ ∞ ∧
        (countingJumpTime η k).toReal ∈ s ∩ Ioc 0 S) ↔
        ∃ j : Fin m, (j : ℕ) = k ∧ t j ∈ s := by
      constructor
      · rintro ⟨hk, hks, _, hkS⟩
        have hle : countingJumpTime η k ≤ ENNReal.ofReal S := by
          rw [← ENNReal.ofReal_toReal hk]; exact ENNReal.ofReal_le_ofReal hkS
        rw [countingJumpTime_le_ofReal_iff hη_fin k (hr0.trans (hru.trans huS)), hm] at hle
        exact ⟨⟨k, by exact_mod_cast hle⟩, rfl, hks⟩
      · rintro ⟨j, rfl, hjs⟩
        exact ⟨ht_lt_top j, hjs, ht_Ioc j⟩
    rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
      split_ifs with hfin_k
      · rw [Measure.dirac_apply' _ (hs.inter measurableSet_Ioc), indicator_of_notMem]
        intro hmem
        obtain ⟨j, rfl, _⟩ := (hiff k).mp ⟨hfin_k, hmem⟩
        exact hk (Finset.mem_range.mpr j.isLt)
      · simp]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (if countingJumpTime η k ≠ ∞ then
      Measure.dirac (countingJumpTime η k).toReal else 0) (s ∩ Ioc 0 S))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : countingJumpTime η ↑j ≠ ∞ := ht_lt_top j
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte,
      Measure.dirac_apply' _ (hs.inter measurableSet_Ioc), Measure.dirac_apply' _ hs]
    by_cases hmem : t j ∈ s
    · have h1 : t j ∈ s ∩ Ioc 0 S := ⟨hmem, ht_Ioc j⟩
      rw [indicator_of_mem h1, indicator_of_mem hmem]
    · have h1 : t j ∉ s ∩ Ioc 0 S := fun h ↦ hmem h.1
      rw [indicator_of_notMem h1, indicator_of_notMem hmem]
  have hj_le_u (j : Fin m) : t j ≤ u ↔ (j : ℕ) < k₀ := by
    have hle : t j ≤ u ↔ countingJumpTime η j ≤ ENNReal.ofReal u := by
      constructor
      · intro htu
        rw [← ENNReal.ofReal_toReal (ht_lt_top j)]
        exact ENNReal.ofReal_le_ofReal htu
      · intro hcu
        simpa [t, ENNReal.toReal_ofReal (hr0.trans hru)] using
          (ENNReal.toReal_le_toReal (ht_lt_top j) ENNReal.ofReal_ne_top).mpr hcu
    rw [hle, countingJumpTime_le_ofReal_iff hη_fin j (hr0.trans hru), hk₀]
    norm_cast
  have hj_Ioc_uS (j : Fin m) : t j ∈ Ioc u S ↔ k₀ ≤ (j : ℕ) := by
    simp only [mem_Ioc, (ht_Ioc j).2, and_true, not_le.symm, hj_le_u j]; omega
  let j₀ : Fin m := ⟨k₀, hk₀_lt⟩
  have hIoo_zero_iff (j : Fin m) (hj : k₀ ≤ (j : ℕ)) :
      η (Ioo r (t j)) = 0 ↔ j = j₀ := by
    have hsub_eq : Ioo r (t j) = Ioo r (t j) ∩ Ioc 0 S := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioc, iff_self_and]
      intro hx; exact ⟨hr0.trans_lt hx.1, hx.2.le.trans (ht_Ioc j).2⟩
    have h_pos_of_lt (i : Fin m) (hki : k₀ ≤ (i : ℕ)) (hij : i < j) :
        0 < η (Ioo r (t j)) := by
      have hmem : t i ∈ Ioo r (t j) :=
        ⟨hru.trans_lt ((hj_Ioc_uS i).mpr hki).1, ht_strict hij⟩
      have h1 : 1 ≤ η (Ioo r (t j)) := by
        rw [hsub_eq, ← Measure.restrict_apply measurableSet_Ioo, hsum_dirac,
          FunLike.coe_sum, Finset.sum_apply]
        have hd : Measure.dirac (t i) (Ioo r (t j)) = 1 := by
          rw [Measure.dirac_apply' _ measurableSet_Ioo, indicator_of_mem hmem]; rfl
        rw [← hd]
        exact Finset.single_le_sum (f := fun c : Fin m ↦ Measure.dirac (t c) (Ioo r (t j)))
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      exact zero_lt_one.trans_le h1
    constructor
    · intro h0
      by_contra hne
      have hlt : j₀ < j := lt_of_le_of_ne (Fin.mk_le_mk.mpr hj) (Ne.symm hne)
      exact (h_pos_of_lt j₀ le_rfl hlt).ne' h0
    · rintro rfl
      rw [hsub_eq, ← Measure.restrict_apply measurableSet_Ioo, hsum_dirac,
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Measure.dirac_apply' _ measurableSet_Ioo, indicator_of_notMem]
      rintro ⟨hri, hij₀⟩
      have hnot_le_u : ¬ t i ≤ u := by
        intro hiu
        have h1 : 1 ≤ η (Ioc r u) := by
          have hsub_ru : Ioc r u = Ioc r u ∩ Ioc 0 S := by
            ext x; simp only [mem_inter_iff, mem_Ioc, iff_self_and]
            intro hx; exact ⟨hr0.trans_lt hx.1, hx.2.trans huS⟩
          rw [hsub_ru, ← Measure.restrict_apply measurableSet_Ioc, hsum_dirac,
            FunLike.coe_sum, Finset.sum_apply]
          have hd : Measure.dirac (t i) (Ioc r u) = 1 := by
            rw [Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_mem (mem_Ioc.mpr ⟨hri, hiu⟩)]
            rfl
          rw [← hd]
          exact Finset.single_le_sum (f := fun c : Fin m ↦ Measure.dirac (t c) (Ioc r u))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        rw [hru0] at h1
        exact one_ne_zero (le_zero_iff.mp h1)
      have hki : k₀ ≤ (i : ℕ) := not_lt.mp ((hj_le_u i).not.mp hnot_le_u)
      have hij : (i : ℕ) < k₀ := ht_strict.lt_iff_lt.mp hij₀
      exact (not_lt.mpr hki) hij
  have hres_uS : η.restrict (Ioc u S) =
      ∑ j : Fin m, if k₀ ≤ (j : ℕ) then Measure.dirac (t j) else 0 := by
    have h1 : η.restrict (Ioc u S) = (η.restrict (Ioc 0 S)).restrict (Ioc u S) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_left (hr0.trans hru))]
    rw [h1, hsum_dirac]
    ext s hs
    rw [Measure.restrict_apply hs, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : k₀ ≤ (j : ℕ)
    · have hmem := (hj_Ioc_uS j).mpr hj
      simp only [hj, ↓reduceIte, Measure.dirac_apply' _ (hs.inter measurableSet_Ioc),
        Measure.dirac_apply' _ hs]
      by_cases hjs : t j ∈ s
      · have h2 : t j ∈ s ∩ Ioc u S := ⟨hjs, hmem⟩
        rw [indicator_of_mem h2, indicator_of_mem hjs]
      · have h2 : t j ∉ s ∩ Ioc u S := fun h ↦ hjs h.1
        rw [indicator_of_notMem h2, indicator_of_notMem hjs]
    · have hnot : t j ∉ Ioc u S := by simpa [hj_Ioc_uS j] using hj
      simp [hj, Measure.dirac_apply' _ (hs.inter measurableSet_Ioc), hnot]
  have hf_m : Measurable fun x : ℝ ↦ if η (Ioo r x) = 0 then (1 : ℝ) else 0 := by
    have hm_cnt : Measurable fun x : ℝ ↦ η (Ioo r x) :=
      Monotone.measurable fun a b hab ↦ measure_mono (Ioo_subset_Ioo_right hab)
    exact Measurable.ite (measurableSet_eq_fun hm_cnt measurable_const)
      measurable_const measurable_const
  change ∫ x, (if η (Ioo r x) = 0 then (1 : ℝ) else 0) ∂(η.restrict (Ioc u S)) = 1
  rw [hres_uS, integral_finsetSum_measure (fun j _ ↦ by
    split_ifs
    · exact integrable_dirac' hf_m.stronglyMeasurable eNorm_lt_top
    · exact integrable_zero_measure)]
  rw [Finset.sum_eq_single j₀]
  · simp only [j₀, le_refl, ↓reduceIte, integral_dirac' _ _ hf_m.stronglyMeasurable,
      (hIoo_zero_iff j₀ le_rfl).mpr rfl]
  · intro j _ hne
    by_cases hj : k₀ ≤ (j : ℕ)
    · simp only [hj, ↓reduceIte, integral_dirac' _ _ hf_m.stronglyMeasurable,
        (hIoo_zero_iff j hj).not.mpr hne, ↓reduceIte]
    · simp [hj]
  · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim

lemma measurableSet_Ioo_measure_le {Y : Type*} [MeasurableSpace Y]
    {r : ℝ} {A : Set Y} (hA : MeasurableSet A) (M : ℝ≥0∞) :
    MeasurableSet {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo r q.1.1 ×ˢ A) ≤ M} := by
  have heq : {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo r q.1.1 ×ˢ A) ≤ M} =
      ⋂ s : ℚ, {q | (s : ℝ) < q.1.1 → q.2 (Ioc r s ×ˢ A) ≤ M} := by
    ext ⟨p, μ⟩
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hle s hs
      exact (measure_mono (prod_mono (Ioc_subset_Ioo_right hs) Subset.rfl)).trans hle
    · intro hs
      have hunion : Ioo r p.1 ×ˢ A = ⋃ (s : ℚ) (_ : (s : ℝ) < p.1), (Ioc r s ×ˢ A) := by
        ext ⟨t, y⟩
        simp only [mem_prod, mem_Ioo, mem_iUnion, mem_Ioc, exists_prop]
        constructor
        · rintro ⟨⟨hrt, htp⟩, hy⟩
          obtain ⟨s, hts, hsp⟩ := exists_rat_btwn htp
          exact ⟨s, hsp, ⟨hrt, hts.le⟩, hy⟩
        · rintro ⟨s, hsp, ⟨hrt, hts⟩, hy⟩
          exact ⟨⟨hrt, hts.trans_lt hsp⟩, hy⟩
      have hsup : μ (Ioo r p.1 ×ˢ A) =
          ⨆ (s : ℚ), if (s : ℝ) < p.1 then μ (Ioc r s ×ˢ A) else 0 := by
        rw [hunion]
        have hsub : (⋃ (s : ℚ) (_ : (s : ℝ) < p.1), Ioc r s ×ˢ A) =
            ⋃ s : ℚ, if (s : ℝ) < p.1 then Ioc r s ×ˢ A else ∅ := by
          ext x; simp only [mem_iUnion, mem_prod, mem_Ioc]
          constructor
          · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by simp [hi, h1, h2]⟩
          · rintro ⟨i, hi⟩
            by_cases hlt : (i : ℝ) < p.1
            · simp only [hlt, ↓reduceIte] at hi; exact ⟨i, hlt, hi.1, hi.2⟩
            · simp only [hlt, ↓reduceIte] at hi; exact False.elim hi
        have hmeas (s : ℚ) : MeasurableSet (if (s : ℝ) < p.1 then Ioc r s ×ˢ A else ∅) := by
          split_ifs <;> [exact measurableSet_Ioc.prod hA; exact MeasurableSet.empty]
        have hdir : Directed (· ⊆ ·) fun s : ℚ ↦ if (s : ℝ) < p.1 then Ioc r s ×ˢ A else ∅ := by
          intro a b
          by_cases ha : (a : ℝ) < p.1 <;> by_cases hb : (b : ℝ) < p.1
          · refine ⟨max a b, ?_, ?_⟩
            · simp only [Rat.cast_max, max_lt_iff, ha, hb, and_self, ↓reduceIte]
              exact Set.prod_mono
                (Ioc_subset_Ioc_right (by exact_mod_cast le_max_left a b)) Subset.rfl
            · simp only [Rat.cast_max, max_lt_iff, ha, hb, and_self, ↓reduceIte]
              exact Set.prod_mono
                (Ioc_subset_Ioc_right (by exact_mod_cast le_max_right a b)) Subset.rfl
          · refine ⟨a, ?_, ?_⟩ <;> simp [ha, hb]
          · refine ⟨b, ?_, ?_⟩ <;> simp [ha, hb]
          · refine ⟨a, ?_, ?_⟩ <;> simp [ha, hb]
        rw [hsub, hdir.measure_iUnion]
        refine iSup_congr fun s ↦ ?_
        split_ifs <;> simp
      rw [hsup, iSup_le_iff]
      intro s
      split_ifs with hsp
      · exact hs s hsp
      · exact bot_le
  rw [heq]
  refine MeasurableSet.iInter fun s ↦ ?_
  have h1 : MeasurableSet {q : (ℝ × Y) × Measure (ℝ × Y) | ¬ (s : ℝ) < q.1.1} :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).compl
  have h2 : MeasurableSet {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioc r s ×ˢ A) ≤ M} :=
    measurableSet_le ((Measure.measurable_coe (measurableSet_Ioc.prod hA)).comp measurable_snd)
      measurable_const
  simpa [imp_iff_not_or, ofPred_or] using h1.union h2

lemma condExp_restrict_eq_of_supported {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S r : ℝ} (hr : r ∈ Icc 0 S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞)
    {G : Measure (ℝ × Y) → ℝ} (hGm : Measurable G)
    (hG_supp : ∀ μ, G (μ.restrict (Ioc 0 S ×ˢ A)) = G μ)
    (hG_int : Integrable G ((μ_t.prod μ_y).poissonLaw))
    (hDG : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc r S ×ˢ A)),
      Integrable (addOneDiff G p) ((μ_t.prod μ_y).poissonLaw) ∧
      ((μ_t.prod μ_y).poissonLaw)[addOneDiff G p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) :
    ((μ_t.prod μ_y).poissonLaw)[G | productHistoryFiltration Y r] =ᵐ[(μ_t.prod μ_y).poissonLaw]
      fun μ ↦ G (μ.restrict (Ioc 0 r ×ˢ A)) := by
  classical
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let B : Set (ℝ × Y) := Ioc 0 S ×ˢ A
  have hB : MeasurableSet B := measurableSet_Ioc.prod hA
  have hBr : MeasurableSet (Ioc 0 r ×ˢ A) := measurableSet_Ioc.prod hA
  have hBrS : MeasurableSet (Ioc r S ×ˢ A) := measurableSet_Ioc.prod hA
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hG_past_int : Integrable (fun μ ↦ G (μ.restrict (Ioc 0 r ×ˢ A))) P₀ :=
    integrable_restrict_past_of_supported hr hμ_t hA hμ_yA hGm hG_supp hG_int
  let G' : Measure (ℝ × Y) → ℝ := fun μ ↦ G μ - G (μ.restrict (Ioc 0 r ×ˢ A))
  have hG'm : Measurable G' :=
    hGm.sub (hGm.comp (Measure.measurable_restrict hBr))
  have hG'_int : Integrable G' P₀ := hG_int.sub hG_past_int
  have hG_past_hr : Measurable[productHistoryFiltration Y r]
      (fun μ : Measure (ℝ × Y) ↦ G (μ.restrict (Ioc 0 r ×ˢ A))) := by
    rw [productHistoryFiltration_apply]
    have hcomp : (fun μ : Measure (ℝ × Y) ↦ G (μ.restrict (Ioc 0 r ×ˢ A))) =
        (fun ν : Measure (ℝ × Y) ↦ G (ν.restrict (Ioc 0 r ×ˢ A))) ∘
          fun μ ↦ μ.restrict (Iic r ×ˢ univ) := by
      ext μ; simp only [comp_apply]
      rw [Measure.restrict_restrict hBr, prod_inter_prod, inter_univ,
        inter_eq_left.mpr Ioc_subset_Iic_self]
    rw [hcomp]
    exact (hGm.comp (Measure.measurable_restrict hBr)).comp (comap_measurable _)
  have hG'_null (μ : Measure (ℝ × Y)) (h0 : μ (Ioc r S ×ˢ A) = 0) : G' μ = 0 := by
    have hdisj : Disjoint (Ioc 0 r ×ˢ A) (Ioc r S ×ˢ A) :=
      Set.disjoint_left.mpr fun p h1 h2 ↦ h2.1.1.not_ge h1.1.2
    have hunion : B = Ioc 0 r ×ˢ A ∪ Ioc r S ×ˢ A := by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc hr.1 hr.2]
    have hsplit : μ.restrict B = μ.restrict (Ioc 0 r ×ˢ A) + μ.restrict (Ioc r S ×ˢ A) := by
      rw [hunion, Measure.restrict_union hdisj hBrS]
    have hres0 : μ.restrict (Ioc r S ×ˢ A) = 0 := Measure.restrict_eq_zero.mpr h0
    dsimp only [G']
    rw [← hG_supp μ, hsplit, hres0, add_zero, sub_self]
  have hDG' (p : ℝ × Y) (hp_mem : p ∈ Ioc r S ×ˢ A) (μ : Measure (ℝ × Y)) :
      addOneDiff G' p μ = addOneDiff G p μ := by
    have hnot : p ∉ Ioc 0 r ×ˢ A := fun hmem ↦ hp_mem.1.1.not_ge hmem.1.2
    have hdir : (Measure.dirac p).restrict (Ioc 0 r ×ˢ A) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply' _ hBr]; simp [hnot])
    simp only [addOneDiff_apply, G', Measure.restrict_add, hdir, add_zero]
    ring
  have hcond_eq_zero : P₀[G' | productHistoryFiltration Y r] =ᵐ[P₀] 0 := by
    by_cases hc0 : μ_y A = 0
    · have hΛ0 : Λ (Ioc r S ×ˢ A) = 0 := by
        dsimp only [Λ]; rw [Measure.prod_prod, hc0, mul_zero]
      have hvoid := hp.voidProb_eq hBrS
      rw [Measure.voidProb_def, hΛ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hvoid
      have hae0 : ∀ᵐ μ ∂P₀, μ (Ioc r S ×ˢ A) = 0 := by
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff (measurableSet_eq_fun (Measure.measurable_coe hBrS)
          measurable_const)).mpr hvoid
      have hG'0 : G' =ᵐ[P₀] 0 := hae0.mono fun μ h0 ↦ hG'_null μ h0
      exact (condExp_congr_ae hG'0).trans (ae_of_all _ fun _ ↦ by rw [condExp_zero])
    · have hc_pos : 0 < μ_y.real A := ENNReal.toReal_pos hc0 hμ_yA.ne
      refine (ae_eq_condExp_of_forall_setIntegral_eq ((productHistoryFiltration Y).le r)
        hG'_int (fun _ _ _ ↦ integrableOn_zero) (fun E hE _ ↦ ?_)
        measurable_const.aestronglyMeasurable).symm
      rw [integral_zero, eq_comm]
      let H : ℝ → ℝ := fun u ↦ ∫ μ in E, (if μ (Ioc r u ×ˢ A) = 0 then G' μ else 0) ∂P₀
      let M : ℝ := ∫ μ, |G' μ| ∂P₀
      have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
      have hE_amb : MeasurableSet E := (productHistoryFiltration Y).le r E hE
      have hH_bdd (u : ℝ) (_ : u ∈ Icc r S) : |H u| ≤ M := by
        have h_int_u : IntegrableOn (fun μ : Measure (ℝ × Y) ↦
            if μ (Ioc r u ×ˢ A) = 0 then G' μ else 0) E P₀ := by
          let S_u : Set (Measure (ℝ × Y)) := {μ | μ (Ioc r u ×ˢ A) = 0}
          have hSu : MeasurableSet S_u := measurableSet_eq_fun
            (Measure.measurable_coe (measurableSet_Ioc.prod hA)) measurable_const
          refine (hG'_int.indicator hSu).integrableOn.congr (ae_of_all _ fun μ ↦ ?_)
          by_cases h : μ ∈ S_u
          · rw [indicator_of_mem h]; simp only [S_u, mem_ofPred_eq] at h; simp [h]
          · rw [indicator_of_notMem h]; simp only [S_u, mem_ofPred_eq] at h; simp [h]
        calc |H u| ≤ ∫ μ in E, |if μ (Ioc r u ×ˢ A) = 0 then G' μ else 0| ∂P₀ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ μ in E, |G' μ| ∂P₀ := by
              refine setIntegral_mono_ae h_int_u.norm hG'_int.norm.integrableOn
                (ae_of_all _ fun μ ↦ ?_)
              by_cases h : μ (Ioc r u ×ˢ A) = 0 <;> simp [h, abs_nonneg]
          _ ≤ M := setIntegral_le_integral hG'_int.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
      have h_rel_int : ∀ u ∈ Icc r S,
          IntegrableOn H (Ioc u S) μ_t ∧ H u = (μ_y.real A) * ∫ t in Ioc u S, H t ∂μ_t := by
        intro u hu
        have h_ae_geom : ∀ᵐ μ ∂P₀,
            ((if μ (Ioc r u ×ˢ A) = 0 then G' μ else 0) =
              ∫ p in Ioc u S ×ˢ A, (if μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) ∂μ) ∧
            (0 < μ (Ioc u S ×ˢ A) ∧ μ (Ioc r u ×ˢ A) = 0 →
              ∫ t in Ioc u S,
                (if ((μ.restrict B).map Prod.fst) (Ioo r t) = 0 then (1 : ℝ) else 0)
                ∂((μ.restrict B).map Prod.fst) = 1) := by
          filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA] with
            μ ⟨hsimp, hint, hfin⟩
          let η : Measure ℝ := (μ.restrict B).map Prod.fst
          have hη_eval (s : Set ℝ) (hs : s ⊆ Ioc 0 S) (hms : MeasurableSet s) :
              η s = μ (s ×ˢ A) := by
            rw [Measure.map_apply measurable_fst hms, Measure.restrict_apply (measurable_fst hms)]
            congr 1; ext ⟨x, y⟩
            simp only [B, mem_inter_iff, mem_preimage, mem_prod]
            exact ⟨fun ⟨hx, _, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hs hx, hy⟩⟩
          have hη_fin (T : ℝ) (_ : 0 ≤ T) : η (Ioc 0 T) < ∞ := by
            rw [Measure.map_apply measurable_fst measurableSet_Ioc,
              Measure.restrict_apply (measurable_fst measurableSet_Ioc)]
            exact (measure_mono inter_subset_right).trans_lt hfin
          have h_pos_one (hμ_pos : 0 < μ (Ioc u S ×ˢ A) ∧ μ (Ioc r u ×ˢ A) = 0) :
              ∫ t in Ioc u S, (if η (Ioo r t) = 0 then (1 : ℝ) else 0) ∂η = 1 := by
            have huS_pos : 0 < η (Ioc u S) := by
              rw [hη_eval (Ioc u S) (Ioc_subset_Ioc_left (hr.1.trans hu.1)) measurableSet_Ioc]
              exact hμ_pos.1
            have hη_ru0 : η (Ioc r u) = 0 := by
              rw [hη_eval (Ioc r u) (Ioc_subset_Ioc hr.1 hu.2) measurableSet_Ioc]
              exact hμ_pos.2
            exact earliest_indicator_integral_eq_one hsimp hint hr.1 hu.1 hu.2
              hη_fin hη_ru0 huS_pos
          refine ⟨?_, h_pos_one⟩
          by_cases hru0 : μ (Ioc r u ×ˢ A) = 0
          · simp only [hru0, ↓reduceIte]
            by_cases huS0 : μ (Ioc u S ×ˢ A) = 0
            · have hrS0 : μ (Ioc r S ×ˢ A) = 0 := by
                have hdisj : Disjoint (Ioc r u ×ˢ A) (Ioc u S ×ˢ A) :=
                  Set.disjoint_left.mpr fun p h1 h2 ↦ h2.1.1.not_ge h1.1.2
                rw [← Ioc_union_Ioc_eq_Ioc hu.1 hu.2, union_prod,
                  measure_union hdisj (measurableSet_Ioc.prod hA), hru0, huS0, add_zero]
              have hres0 : μ.restrict (Ioc u S ×ˢ A) = 0 := Measure.restrict_eq_zero.mpr huS0
              rw [hG'_null μ hrS0, hres0, integral_zero_measure]
            · have h1 := h_pos_one ⟨pos_iff_ne_zero.mpr huS0, hru0⟩
              have h_map_uS : (μ.restrict (Ioc u S ×ˢ A)).map Prod.fst = η.restrict (Ioc u S) := by
                ext s hs
                rw [Measure.map_apply measurable_fst hs,
                  Measure.restrict_apply (measurable_fst hs), Measure.restrict_apply hs,
                  Measure.map_apply measurable_fst (hs.inter measurableSet_Ioc),
                  Measure.restrict_apply (measurable_fst (hs.inter measurableSet_Ioc))]
                congr 1; ext ⟨x, y⟩
                simp only [B, mem_inter_iff, mem_preimage, mem_prod]
                refine ⟨fun ⟨hx, hxu, hy⟩ ↦
                    ⟨⟨hx, hxu⟩, ⟨(hr.1.trans hu.1).trans_lt hxu.1, hxu.2⟩, hy⟩,
                  fun ⟨⟨hx, hxu⟩, _, hy⟩ ↦ ⟨hx, hxu, hy⟩⟩
              have hm_ind : Measurable fun t : ℝ ↦ if η (Ioo r t) = 0 then (1 : ℝ) else 0 := by
                have hm_cnt : Measurable fun t : ℝ ↦ η (Ioo r t) :=
                  Monotone.measurable fun a b hab ↦ measure_mono (Ioo_subset_Ioo_right hab)
                exact Measurable.ite (measurableSet_eq_fun hm_cnt measurable_const)
                  measurable_const measurable_const
              have h_lhs_congr : (∫ p in Ioc u S ×ˢ A,
                    (if μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) ∂μ) =
                  ∫ p in Ioc u S ×ˢ A,
                    G' μ * (if η (Ioo r p.1) = 0 then (1 : ℝ) else 0) ∂μ := by
                refine setIntegral_congr_ae (measurableSet_Ioc.prod hA)
                  (ae_of_all _ fun p hp ↦ ?_)
                have hev : η (Ioo r p.1) = μ (Ioo r p.1 ×ˢ A) :=
                  hη_eval (Ioo r p.1)
                    (fun x hx ↦ ⟨hr.1.trans_lt hx.1, hx.2.le.trans hp.1.2⟩)
                    measurableSet_Ioo
                rw [hev]; split_ifs <;> ring
              rw [h_lhs_congr, integral_const_mul]
              change G' μ = G' μ *
                  ∫ p, (fun t ↦ if η (Ioo r t) = 0 then (1 : ℝ) else 0) p.1
                    ∂(μ.restrict (Ioc u S ×ˢ A))
              rw [← integral_map measurable_fst.aemeasurable hm_ind.aestronglyMeasurable,
                h_map_uS, h1, mul_one]
          · simp only [hru0, ↓reduceIte]
            have h_zero_on : ∀ p ∈ Ioc u S ×ˢ A, μ (Ioo r p.1 ×ˢ A) ≠ 0 := by
              intro p hp h0
              have hsub : Ioc r u ×ˢ A ⊆ Ioo r p.1 ×ˢ A :=
                Set.prod_mono (Ioc_subset_Ioo_right hp.1.1) Subset.rfl
              exact hru0 (le_zero_iff.mp ((measure_mono hsub).trans h0.le))
            have h_congr : (∫ p in Ioc u S ×ˢ A,
                  (if μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) ∂μ) =
                ∫ _ in Ioc u S ×ˢ A, (0 : ℝ) ∂μ :=
              setIntegral_congr_ae (measurableSet_Ioc.prod hA)
                (ae_of_all _ fun p hp ↦ by simp [h_zero_on p hp])
            rw [h_congr, integral_zero]
        have h_earliest : ∀ᵐ μ ∂P₀,
            (if μ (Ioc r u ×ˢ A) = 0 then G' μ else 0) =
              ∫ p in Ioc u S ×ˢ A,
                (if μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) ∂μ :=
          h_ae_geom.mono fun _ h ↦ h.1
        let u_fn : (ℝ × Y) × Measure (ℝ × Y) → ℝ := fun q ↦
          (Ioc u S ×ˢ A).indicator (fun _ ↦ 1) q.1 *
            (if q.2 ∈ E ∧ q.2 (Ioo r q.1.1 ×ˢ A) = 0 then G' q.2 else 0)
        have hm_Ioo : MeasurableSet
            {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo r q.1.1 ×ˢ A) = 0} := by
          have heq : {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo r q.1.1 ×ˢ A) = 0} =
              {q | q.2 (Ioo r q.1.1 ×ˢ A) ≤ 0} := by
            ext q; simp
          rw [heq]; exact measurableSet_Ioo_measure_le hA 0
        have hm_u : Measurable u_fn := by
          have hm1 : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
              (Ioc u S ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) q.1 :=
            (measurable_const.indicator (measurableSet_Ioc.prod hA)).comp measurable_fst
          have hm2 : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
              if q.2 ∈ E ∧ q.2 (Ioo r q.1.1 ×ˢ A) = 0 then G' q.2 else 0 :=
            Measurable.ite ((hE_amb.preimage measurable_snd).inter hm_Ioo)
              (hG'm.comp measurable_snd) measurable_const
          exact hm1.mul hm2
        have h_abs_int_lhs :
            ∫⁻ μ, ∫⁻ p, ENNReal.ofReal |u_fn (p, μ)| ∂μ ∂P₀ ≤ ENNReal.ofReal M := by
          have h_ae_eq :
              ∀ᵐ μ ∂P₀, ∫⁻ p, ENNReal.ofReal |u_fn (p, μ)| ∂μ ≤ ENNReal.ofReal |G' μ| := by
            filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA, h_ae_geom] with
              μ ⟨_, _, hfin⟩ ⟨_, h_pos_one⟩
            let η : Measure ℝ := (μ.restrict B).map Prod.fst
            have hη_eval (s : Set ℝ) (hs : s ⊆ Ioc 0 S) (hms : MeasurableSet s) :
                η s = μ (s ×ˢ A) := by
              rw [Measure.map_apply measurable_fst hms, Measure.restrict_apply (measurable_fst hms)]
              congr 1; ext ⟨x, y⟩
              simp only [B, mem_inter_iff, mem_preimage, mem_prod]
              exact ⟨fun ⟨hx, _, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hs hx, hy⟩⟩
            have hη_fin (T : ℝ) (_ : 0 ≤ T) : η (Ioc 0 T) < ∞ := by
              rw [Measure.map_apply measurable_fst measurableSet_Ioc,
                Measure.restrict_apply (measurable_fst measurableSet_Ioc)]
              exact (measure_mono inter_subset_right).trans_lt hfin
            by_cases hμ_pos : 0 < μ (Ioc u S ×ˢ A) ∧ μ (Ioc r u ×ˢ A) = 0
            · have h1 := h_pos_one hμ_pos
              have h_bound (p : ℝ × Y) : ENNReal.ofReal |u_fn (p, μ)| ≤
                  (Ioc u S ×ˢ A).indicator
                    (fun q ↦ ENNReal.ofReal (if η (Ioo r q.1) = 0 then |G' μ| else 0)) p := by
                by_cases hp_mem : p ∈ Ioc u S ×ˢ A
                · rw [indicator_of_mem hp_mem]
                  have hev : η (Ioo r p.1) = μ (Ioo r p.1 ×ˢ A) :=
                    hη_eval (Ioo r p.1)
                      (fun x hx ↦ ⟨hr.1.trans_lt hx.1, hx.2.le.trans hp_mem.1.2⟩)
                      measurableSet_Ioo
                  dsimp only [u_fn]
                  rw [indicator_of_mem hp_mem, one_mul, hev]
                  split_ifs with h1c h2c
                  · exact le_rfl
                  · exact (h2c h1c.2).elim
                  · simp
                  · simp
                · simp [u_fn, indicator_of_notMem hp_mem]
              have hm_ind : Measurable fun t : ℝ ↦ if η (Ioo r t) = 0 then (1 : ℝ) else 0 := by
                have hm_cnt : Measurable fun t : ℝ ↦ η (Ioo r t) :=
                  Monotone.measurable fun a b hab ↦ measure_mono (Ioo_subset_Ioo_right hab)
                exact Measurable.ite (measurableSet_eq_fun hm_cnt measurable_const)
                  measurable_const measurable_const
              have h_map_uS : (μ.restrict (Ioc u S ×ˢ A)).map Prod.fst = η.restrict (Ioc u S) := by
                ext s hs
                rw [Measure.map_apply measurable_fst hs,
                  Measure.restrict_apply (measurable_fst hs), Measure.restrict_apply hs,
                  Measure.map_apply measurable_fst (hs.inter measurableSet_Ioc),
                  Measure.restrict_apply (measurable_fst (hs.inter measurableSet_Ioc))]
                congr 1; ext ⟨x, y⟩
                simp only [B, mem_inter_iff, mem_preimage, mem_prod]
                refine ⟨fun ⟨hx, hxu, hy⟩ ↦
                    ⟨⟨hx, hxu⟩, ⟨(hr.1.trans hu.1).trans_lt hxu.1, hxu.2⟩, hy⟩,
                  fun ⟨⟨hx, hxu⟩, _, hy⟩ ↦ ⟨hx, hxu, hy⟩⟩
              calc ∫⁻ p, ENNReal.ofReal |u_fn (p, μ)| ∂μ
                  ≤ ∫⁻ p in Ioc u S ×ˢ A,
                      ENNReal.ofReal (|G' μ| * (if η (Ioo r p.1) = 0 then 1 else 0)) ∂μ := by
                    rw [← lintegral_indicator (measurableSet_Ioc.prod hA)]
                    refine lintegral_mono fun p ↦ ?_
                    refine (h_bound p).trans_eq ?_
                    by_cases hp_mem : p ∈ Ioc u S ×ˢ A <;> simp [hp_mem, mul_ite]
                _ = ENNReal.ofReal |G' μ| * ∫⁻ t in Ioc u S,
                      ENNReal.ofReal (if η (Ioo r t) = 0 then (1 : ℝ) else 0) ∂η := by
                    simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
                    rw [lintegral_const_mul (f := fun p : ℝ × Y ↦
                        ENNReal.ofReal (if η (Ioo r p.1) = 0 then (1 : ℝ) else 0))
                      _ (hm_ind.ennreal_ofReal.comp measurable_fst)]
                    congr 1
                    change ∫⁻ p,
                        (fun t ↦ ENNReal.ofReal (if η (Ioo r t) = 0 then (1 : ℝ) else 0)) p.1
                      ∂(μ.restrict (Ioc u S ×ˢ A)) = _
                    rw [← lintegral_map hm_ind.ennreal_ofReal measurable_fst, h_map_uS]
                _ = ENNReal.ofReal |G' μ| * ENNReal.ofReal 1 := by
                    congr 1
                    have h_eq : (∫⁻ t in Ioc u S,
                          ENNReal.ofReal (if η (Ioo r t) = 0 then (1 : ℝ) else 0) ∂η) =
                        ENNReal.ofReal (∫ t in Ioc u S,
                          (if η (Ioo r t) = 0 then (1 : ℝ) else 0) ∂η) := by
                      refine (ofReal_integral_eq_lintegral_ofReal ?_
                        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).symm
                      have : IsFiniteMeasure (η.restrict (Ioc u S)) := isFiniteMeasure_restrict.mpr
                        (lt_of_le_of_lt (measure_mono (Ioc_subset_Ioc_left (hr.1.trans hu.1)))
                          (hη_fin S (hr.1.trans hr.2))).ne
                      exact Integrable.of_bound hm_ind.aestronglyMeasurable 1
                        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
                    rw [h_eq, h1]
                _ = ENNReal.ofReal |G' μ| := by simp
            · have h_zero_int : ∫⁻ p, ENNReal.ofReal |u_fn (p, μ)| ∂μ = 0 := by
                rw [not_and_or] at hμ_pos
                rcases hμ_pos with huS0 | hru_pos
                · have huS_eq0 : μ (Ioc u S ×ˢ A) = 0 := le_zero_iff.mp (not_lt.mp huS0)
                  have hres0 : μ.restrict (Ioc u S ×ˢ A) = 0 := Measure.restrict_eq_zero.mpr huS_eq0
                  calc ∫⁻ p, ENNReal.ofReal |u_fn (p, μ)| ∂μ
                      = ∫⁻ p in Ioc u S ×ˢ A, ENNReal.ofReal |u_fn (p, μ)| ∂μ := by
                        rw [← lintegral_indicator (measurableSet_Ioc.prod hA)]
                        refine lintegral_congr fun p ↦ ?_
                        by_cases hp_mem : p ∈ Ioc u S ×ˢ A <;> simp [u_fn, hp_mem]
                    _ = 0 := by rw [hres0, lintegral_zero_measure]
                · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun p ↦ ?_)
                  by_cases hp_mem : p ∈ Ioc u S ×ˢ A
                  · have hne0 : μ (Ioo r p.1 ×ˢ A) ≠ 0 := by
                      intro h0
                      have hsub : Ioc r u ×ˢ A ⊆ Ioo r p.1 ×ˢ A :=
                        Set.prod_mono (Ioc_subset_Ioo_right hp_mem.1.1) Subset.rfl
                      exact hru_pos (le_zero_iff.mp ((measure_mono hsub).trans h0.le))
                    simp [u_fn, hne0]
                  · simp [u_fn, indicator_of_notMem hp_mem]
              rw [h_zero_int]
              exact bot_le
          calc ∫⁻ μ, ∫⁻ p, ENNReal.ofReal |u_fn (p, μ)| ∂μ ∂P₀
              ≤ ∫⁻ μ, ENNReal.ofReal |G' μ| ∂P₀ := lintegral_mono_ae h_ae_eq
            _ = ENNReal.ofReal M := by
                simpa [Real.norm_eq_abs] using (ofReal_integral_eq_lintegral_ofReal
                  hG'_int.norm (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
        have h_mecke_abs := hp.lintegral_mecke (hm_u.norm.ennreal_ofReal)
        have h_shift_int : Integrable (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
            u_fn (q.1, q.2 + Measure.dirac q.1)) (Λ.prod P₀) := by
          refine ⟨((hm_u.comp (measurable_fst.prodMk (measurable_snd.add
            (Measure.measurable_dirac.comp measurable_fst))))).aestronglyMeasurable, ?_⟩
          simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs]
          have h_fub : ∫⁻ q : (ℝ × Y) × Measure (ℝ × Y),
              ENNReal.ofReal |u_fn (q.1, q.2 + Measure.dirac q.1)| ∂(Λ.prod P₀) =
              ∫⁻ x : ℝ × Y, ∫⁻ ω : Measure (ℝ × Y),
                ENNReal.ofReal ‖u_fn (x, id ω + Measure.dirac x)‖ ∂P₀ ∂Λ := by
            simp_rw [Real.norm_eq_abs, id_eq]
            exact lintegral_prod (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
                ENNReal.ofReal |u_fn (q.1, q.2 + Measure.dirac q.1)|)
              ((hm_u.norm.ennreal_ofReal).comp (measurable_fst.prodMk
                (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)))).aemeasurable
          rw [h_fub, ← h_mecke_abs]
          exact h_abs_int_lhs.trans_lt ENNReal.ofReal_lt_top
        obtain ⟨_, _, h_mecke_signed⟩ := hp.integral_mecke hm_u h_shift_int
        have h_u_shift (p : ℝ × Y) (hp_mem : p ∈ Ioc u S ×ˢ A) (μ : Measure (ℝ × Y)) :
            u_fn (p, μ + Measure.dirac p) =
              if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' (μ + Measure.dirac p) else 0 := by
          have hr_lt : r < p.1 := hu.1.trans_lt hp_mem.1.1
          have hE_shift : (μ + Measure.dirac p ∈ E) ↔ (μ ∈ E) := by
            have hE_ind : Measurable[productHistoryFiltration Y r]
                (E.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hE
            have hinv := eq_of_measurable_productLeftHistory_add_dirac (Y := Y)
              (u := p.1) le_rfl p.2
              (hE_ind.mono (productHistoryFiltration_le_productLeftHistory hr_lt) le_rfl) μ
            by_cases h1 : μ + Measure.dirac p ∈ E <;> by_cases h2 : μ ∈ E <;>
              simp_all [indicator_of_mem, indicator_of_notMem]
          have hIoo_shift : (μ + Measure.dirac p) (Ioo r p.1 ×ˢ A) = μ (Ioo r p.1 ×ˢ A) := by
            have hnot : p ∉ Ioo r p.1 ×ˢ A := fun h ↦ lt_irrefl p.1 h.1.2
            rw [add_apply, Measure.dirac_apply' _ (measurableSet_Ioo.prod hA),
              indicator_of_notMem hnot, add_zero]
          dsimp only [u_fn]
          rw [indicator_of_mem hp_mem, one_mul, hE_shift, hIoo_shift]
        have h_rhs_eq : H u = ∫ p in Ioc u S ×ˢ A, ∫ μ,
            (if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' (μ + Measure.dirac p) else 0) ∂P₀ ∂Λ := by
          have h_lhs_eq : H u = ∫ μ, ∫ p, u_fn (p, μ) ∂μ ∂P₀ := by
            dsimp only [H]
            rw [← integral_indicator hE_amb]
            refine integral_congr_ae (h_earliest.mono fun μ hμ ↦ ?_)
            have h_ind_eq : E.indicator (fun μ ↦ if μ (Ioc r u ×ˢ A) = 0 then G' μ else 0) μ =
                ∫ p in Ioc u S ×ˢ A, (if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) ∂μ := by
              by_cases hμE : μ ∈ E
              · rw [indicator_of_mem hμE, hμ]
                refine setIntegral_congr_ae (measurableSet_Ioc.prod hA) (ae_of_all _ fun p _ ↦ ?_)
                simp [hμE]
              · rw [indicator_of_notMem hμE]
                symm
                refine setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun p _ ↦ ?_)
                simp [hμE]
            rw [h_ind_eq, ← integral_indicator (measurableSet_Ioc.prod hA)]
            congr 1; ext p
            by_cases hp_mem : p ∈ Ioc u S ×ˢ A <;> simp [u_fn, hp_mem]
          simp only [id_eq] at h_mecke_signed
          rw [h_lhs_eq, h_mecke_signed, ← integral_indicator (measurableSet_Ioc.prod hA)]
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          by_cases hp_mem : p ∈ Ioc u S ×ˢ A
          · rw [indicator_of_mem hp_mem]
            exact integral_congr_ae (ae_of_all _ fun μ ↦ h_u_shift p hp_mem μ)
          · rw [indicator_of_notMem hp_mem]
            simp [u_fn, indicator_of_notMem hp_mem]
        have h_int_p : IntegrableOn (fun p : ℝ × Y ↦
            ∫ μ, (if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' (μ + Measure.dirac p) else 0) ∂P₀)
            (Ioc u S ×ˢ A) Λ := by
          have h_p_int : Integrable (fun p : ℝ × Y ↦ ∫ μ, u_fn (p, μ + Measure.dirac p) ∂P₀) Λ :=
            h_shift_int.integral_prod_left
          refine (h_p_int.integrableOn (s := Ioc u S ×ˢ A)).congr_fun (fun p hp_mem ↦ ?_)
            (measurableSet_Ioc.prod hA)
          exact integral_congr_ae (ae_of_all _ fun μ ↦ h_u_shift p hp_mem μ)
        have hDG_uS : ∀ᵐ p ∂(Λ.restrict (Ioc u S ×ˢ A)),
            Integrable (addOneDiff G p) P₀ ∧
            P₀[addOneDiff G p | productLeftHistory Y p.1] =ᵐ[P₀] 0 := by
          have hsub : Ioc u S ×ˢ A ⊆ Ioc r S ×ˢ A :=
            Set.prod_mono (Ioc_subset_Ioc_left hu.1) Subset.rfl
          exact ae_restrict_of_ae_restrict_of_subset hsub hDG
        have h_ae_H : ∀ᵐ p ∂(Λ.restrict (Ioc u S ×ˢ A)),
            (∫ μ, (if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' (μ + Measure.dirac p) else 0) ∂P₀) =
              H p.1 := by
          have h_ae_mem : ∀ᵐ p ∂(Λ.restrict (Ioc u S ×ˢ A)), p ∈ Ioc u S ×ˢ A :=
            ae_restrict_mem (measurableSet_Ioc.prod hA)
          have h_ae_shift_int : ∀ᵐ p ∂(Λ.restrict (Ioc u S ×ˢ A)),
              Integrable (fun μ ↦ if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then
                G' (μ + Measure.dirac p) else 0) P₀ := by
            have h1 : ∀ᵐ p ∂Λ, Integrable (fun μ ↦ u_fn (p, μ + Measure.dirac p)) P₀ :=
              h_shift_int.prod_right_ae
            filter_upwards [h_ae_mem, ae_restrict_of_ae h1] with p hp_mem hp_int
            exact hp_int.congr (ae_of_all _ fun μ ↦ h_u_shift p hp_mem μ)
          filter_upwards [h_ae_mem, hDG_uS, h_ae_shift_int] with p hp_mem ⟨hDG_int, hDG_ce⟩ _
          have h_set_meas : MeasurableSet[productLeftHistory Y p.1]
              (E ∩ {μ : Measure (ℝ × Y) | μ (Ioo r p.1 ×ˢ A) = 0}) := by
            refine MeasurableSet.inter ?_ ?_
            · exact productHistoryFiltration_le_productLeftHistory (hu.1.trans_lt hp_mem.1.1) E hE
            · have heq : {μ : Measure (ℝ × Y) | μ (Ioo r p.1 ×ˢ A) = 0} =
                  ⋂ s : ℚ, {μ | (s : ℝ) < p.1 → μ (Ioc r s ×ˢ A) = 0} := by
                ext μ; simp only [mem_iInter, mem_ofPred_eq]
                constructor
                · intro h0 s hs
                  exact le_zero_iff.mp ((measure_mono
                    (Set.prod_mono (Ioc_subset_Ioo_right hs) Subset.rfl)).trans h0.le)
                · intro hs
                  have hunion : Ioo r p.1 ×ˢ A = ⋃ (s : ℚ) (_ : (s : ℝ) < p.1), (Ioc r s ×ˢ A) := by
                    ext ⟨t, y⟩; simp only [mem_prod, mem_Ioo, mem_iUnion, mem_Ioc, exists_prop]
                    constructor
                    · rintro ⟨⟨hrt, htp⟩, hy⟩
                      obtain ⟨s, hts, hsp⟩ := exists_rat_btwn htp
                      exact ⟨s, hsp, ⟨hrt, hts.le⟩, hy⟩
                    · rintro ⟨s, hsp, ⟨hrt, hts⟩, hy⟩
                      exact ⟨⟨hrt, hts.trans_lt hsp⟩, hy⟩
                  rw [hunion]
                  refine measure_iUnion_null fun s ↦ ?_
                  by_cases hsp : (s : ℝ) < p.1
                  · simp [hsp, hs s hsp]
                  · simp [hsp]
              rw [heq]
              refine MeasurableSet.iInter fun s ↦ ?_
              by_cases hsp : (s : ℝ) < p.1
              · simp only [hsp, true_implies]
                have hm_s : Measurable[productLeftHistory Y p.1]
                    (fun μ : Measure (ℝ × Y) ↦ μ (Ioc r s ×ˢ A)) := by
                  rw [productLeftHistory_eq_comap_restrict_Iio p.1]
                  have hsub_s : Ioc r (s : ℝ) ⊆ Iio p.1 := fun _ hx ↦ hx.2.trans_lt hsp
                  have hev : (fun μ : Measure (ℝ × Y) ↦ μ (Ioc r s ×ˢ A)) =
                      (fun ν : Measure (ℝ × Y) ↦ ν (Ioc r s ×ˢ A)) ∘
                        fun μ ↦ μ.restrict (Iio p.1 ×ˢ univ) := by
                    ext μ; simp only [comp_apply]
                    rw [Measure.restrict_apply (measurableSet_Ioc.prod hA),
                      inter_eq_left.mpr (Set.prod_mono hsub_s (subset_univ A))]
                  rw [hev]
                  exact (Measure.measurable_coe (measurableSet_Ioc.prod hA)).comp
                    (comap_measurable _)
                exact measurableSet_eq_fun hm_s measurable_const
              · simp [hsp]
          have hDG_int0 : ∫ μ in E ∩ {μ | μ (Ioo r p.1 ×ˢ A) = 0}, addOneDiff G p μ ∂P₀ = 0 := by
            rw [← setIntegral_condExp (productLeftHistory_le p.1) hDG_int h_set_meas]
            exact integral_eq_zero_of_ae (ae_restrict_of_ae hDG_ce)
          have h_diff_eq :
              (fun μ ↦ if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' (μ + Measure.dirac p) else 0) =
              fun μ ↦ (if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) +
                (E ∩ {μ | μ (Ioo r p.1 ×ˢ A) = 0}).indicator (addOneDiff G p) μ := by
            ext μ
            by_cases hμ : μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0
            · have hDG_p := hDG' p ⟨⟨hu.1.trans_lt hp_mem.1.1, hp_mem.1.2⟩, hp_mem.2⟩ μ
              have hmem_inter : μ ∈ E ∩ {μ | μ (Ioo r p.1 ×ˢ A) = 0} := hμ
              simp only [hμ, and_self, ↓reduceIte, indicator_of_mem hmem_inter]
              rw [← hDG_p, addOneDiff_apply]
              ring
            · simp [hμ]
          have h_int_G'_ind :
              Integrable (fun μ ↦ if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) P₀ := by
            let S_p : Set (Measure (ℝ × Y)) := E ∩ {μ : Measure (ℝ × Y) | μ (Ioo r p.1 ×ˢ A) = 0}
            have hSp : MeasurableSet S_p := hE_amb.inter (measurableSet_eq_fun
              (Measure.measurable_coe (measurableSet_Ioo.prod hA)) measurable_const)
            refine (hG'_int.indicator hSp).congr (ae_of_all _ fun μ ↦ ?_)
            by_cases h : μ ∈ S_p
            · rw [indicator_of_mem h]
              have h' : μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 := h
              simp [h']
            · rw [indicator_of_notMem h]
              have h' : ¬ (μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0) := h
              simp [h']
          have h_int_DG_ind :
              Integrable ((E ∩ {μ | μ (Ioo r p.1 ×ˢ A) = 0}).indicator (addOneDiff G p)) P₀ :=
            hDG_int.indicator ((productLeftHistory_le p.1) _ h_set_meas)
          have h_eq_G' :
              (∫ μ, (if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' (μ + Measure.dirac p) else 0) ∂P₀) =
              ∫ μ, (if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) ∂P₀ := by
            rw [h_diff_eq, integral_add h_int_G'_ind h_int_DG_ind,
              integral_indicator ((productLeftHistory_le p.1) _ h_set_meas), hDG_int0, add_zero]
          rw [h_eq_G']
          have h_null_pt : ∀ᵐ μ ∂P₀, μ ({p.1} ×ˢ A) = 0 := by
            have hm_pt : MeasurableSet ({p.1} ×ˢ A) := (measurableSet_singleton p.1).prod hA
            have hv := hp.voidProb_eq hm_pt
            have hΛ0 : Λ ({p.1} ×ˢ A) = 0 := by
              rw [Measure.prod_prod, measure_singleton, zero_mul]
            rw [Measure.voidProb_def, hΛ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
            rw [ae_iff]
            exact (prob_compl_eq_zero_iff (measurableSet_eq_fun (Measure.measurable_coe hm_pt)
              measurable_const)).mpr hv
          have h_congr_ioc : (fun μ : Measure (ℝ × Y) ↦
                if μ ∈ E ∧ μ (Ioo r p.1 ×ˢ A) = 0 then G' μ else 0) =ᵐ[P₀]
              fun μ ↦ if μ ∈ E ∧ μ (Ioc r p.1 ×ˢ A) = 0 then G' μ else 0 := by
            filter_upwards [h_null_pt] with μ hμ_pt
            have hun : Ioc r p.1 ×ˢ A = Ioo r p.1 ×ˢ A ∪ {p.1} ×ˢ A := by
              rw [← union_prod, Ioo_union_right (hu.1.trans_lt hp_mem.1.1)]
            have hdisj_pt : Disjoint (Ioo r p.1 ×ˢ A) ({p.1} ×ˢ A) :=
              Set.disjoint_left.mpr fun q h1 h2 ↦ h1.1.2.ne h2.1
            have heq_m : μ (Ioc r p.1 ×ˢ A) = μ (Ioo r p.1 ×ˢ A) := by
              rw [hun, measure_union hdisj_pt ((measurableSet_singleton p.1).prod hA),
                hμ_pt, add_zero]
            simp [heq_m]
          rw [integral_congr_ae h_congr_ioc]
          dsimp only [H]
          rw [← integral_indicator hE_amb]
          refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
          by_cases hμE : μ ∈ E <;> simp [hμE]
        have h_int_H : IntegrableOn (fun p : ℝ × Y ↦ H p.1) (Ioc u S ×ˢ A) Λ :=
          h_int_p.congr h_ae_H
        have h_eq_H : H u = ∫ p in Ioc u S ×ˢ A, H p.1 ∂Λ := by
          rw [h_rhs_eq]
          exact integral_congr_ae h_ae_H
        have h_prod_split : (μ_t.prod μ_y).restrict (Ioc u S ×ˢ A) =
            (μ_t.restrict (Ioc u S)).prod (μ_y.restrict A) :=
          (Measure.prod_restrict (Ioc u S) A).symm
        have h_prod_int : Integrable (fun p : ℝ × Y ↦ H p.1)
            ((μ_t.restrict (Ioc u S)).prod (μ_y.restrict A)) := by
          rwa [← h_prod_split]
        have : IsFiniteMeasure (μ_y.restrict A) := isFiniteMeasure_restrict.mpr hμ_yA.ne
        have h_int_mul : Integrable (fun t : ℝ ↦ ∫ _ : Y, H t ∂(μ_y.restrict A))
            (μ_t.restrict (Ioc u S)) := h_prod_int.integral_prod_left
        have h_int_t : IntegrableOn H (Ioc u S) μ_t := by
          have h_eq_fn : (fun t : ℝ ↦ ∫ _ : Y, H t ∂(μ_y.restrict A)) =
              fun t ↦ (μ_y.real A) * H t := by
            ext t
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
            rfl
          rw [h_eq_fn] at h_int_mul
          exact (h_int_mul.const_mul (μ_y.real A)⁻¹).congr (ae_of_all _ fun t ↦ by
            simp [inv_mul_cancel_left₀ hc_pos.ne'])
        refine ⟨h_int_t, ?_⟩
        rw [h_eq_H, show Λ = μ_t.prod μ_y from rfl, h_prod_split, integral_prod _ h_prod_int]
        simp_rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
        rw [integral_const_mul]
      have hH_zero : ∀ u ∈ Icc r S, H u = 0 :=
        volterra_eq_zero_of_bound measureReal_nonneg hM0
          ((measure_mono (Ioc_subset_Ioc_left hr.1)).trans_lt hμ_t) hH_bdd
          (fun u hu ↦ (h_rel_int u hu).1) (fun u hu ↦ (h_rel_int u hu).2)
      have hHr : H r = 0 := hH_zero r ⟨le_rfl, hr.2⟩
      simpa [H, Ioc_self] using hHr
  have h_sum : G = (fun μ ↦ G (μ.restrict (Ioc 0 r ×ˢ A))) + G' := by
    ext μ; dsimp only [G', Pi.add_apply]; ring
  have h1 := condExp_add hG_past_int hG'_int (productHistoryFiltration Y r)
  rw [← h_sum] at h1
  filter_upwards [h1, hcond_eq_zero] with μ hμ1 hμ2
  rw [hμ1, Pi.add_apply, condExp_of_stronglyMeasurable ((productHistoryFiltration Y).le r)
    hG_past_hr.stronglyMeasurable hG_past_int, hμ2, Pi.zero_apply, add_zero]

end StepOne

end TauCeti.Probability.ClarkOcone
