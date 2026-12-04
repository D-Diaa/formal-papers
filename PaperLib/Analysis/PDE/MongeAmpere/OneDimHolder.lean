module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Global Hölder Regularity for Linearized Monge–Ampère

In dimension `n = 1`, the driftless linearized Monge–Ampère operator reduces to `v'' = f` on a
bounded open interval `(a, b)`. Since `q ≥ 1` implies `L^q(a, b) ⊆ L^1(a, b)`, the mean value
theorem and the fundamental theorem of calculus yield an explicit global Lipschitz (hence `C^{0,β}`
for every `β ∈ (0, 1)`) and supremum bound controlled solely by `Mψ + ‖f‖_{L^q(Ω)}`.

## Main declarations

* `TauCeti.PDE.leNguyen_linearizedMongeAmpere_global_holder_oneDim`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass)
namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section OneDim

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
private def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := EuclideanSpace.single (0 : Fin 1) t
  left_inv x := by
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  right_inv t := by
    simp [EuclideanSpace.single]
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

/-- Any nonempty bounded open convex set in `ℝ` equals `Ioo (sInf S) (sSup S)` with
`sInf S < sSup S`. -/
private lemma eq_Ioo_of_isOpen_isBounded_convex {S : Set ℝ}
    (hopen : IsOpen S) (hbdd : Bornology.IsBounded S) (hne : S.Nonempty)
    (hconv : Convex ℝ S) :
    sInf S < sSup S ∧ S = Ioo (sInf S) (sSup S) := by
  have hbddBelow : BddBelow S := hbdd.bddBelow
  have hbddAbove : BddAbove S := hbdd.bddAbove
  have hsub : S ⊆ Ioo (sInf S) (sSup S) := fun x hx ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hlt : x - ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring,
        abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    have hgt : x + ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hbddBelow hlt) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hbddAbove hgt)⟩
  have ⟨x₀, hx₀⟩ := hne
  have hab : sInf S < sSup S := (hsub hx₀).1.trans (hsub hx₀).2
  refine ⟨hab, Subset.antisymm hsub fun x hx ↦ ?_⟩
  obtain ⟨y, hyS, hyx⟩ := exists_lt_of_csInf_lt hne hx.1
  obtain ⟨z, hzS, hxz⟩ := exists_lt_of_lt_csSup hne hx.2
  exact hconv.ordConnected.out hyS hzS ⟨hyx.le, hxz.le⟩

/-- Second derivative of `t ↦ v (single 0 t)` equals the 1D linearized Monge–Ampère operator. -/
private lemma deriv_deriv_comp_finOne {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    {t : ℝ} (ht : euclideanFinOneEquiv.symm t ∈ Ω) :
    deriv (deriv (fun s ↦ v (euclideanFinOneEquiv.symm s))) t =
      linearizedMongeAmpereDriftOp u 0 v (euclideanFinOneEquiv.symm t) := by
  set e := euclideanFinOneEquiv.symm.toContinuousLinearMap
  have he1 : e 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl
  have he_eq : (fun s ↦ v (euclideanFinOneEquiv.symm s)) = v ∘ e := rfl
  rw [he_eq]
  have h1 : ∀ s ∈ euclideanFinOneEquiv '' Ω,
      deriv (v ∘ e) s = fderiv ℝ v (e s) (e 1) := fun s hs ↦ by
    obtain ⟨x, hx, rfl⟩ := hs
    have hx' : e (euclideanFinOneEquiv x) ∈ Ω := by simpa [e] using hx
    have hdiff : DifferentiableAt ℝ v (e (euclideanFinOneEquiv x)) :=
      (hv.contDiffAt (hΩ.mem_nhds hx')).differentiableAt (by norm_num)
    have hcomp := (hdiff.hasFDerivAt.comp (euclideanFinOneEquiv x) e.hasFDerivAt).hasDerivAt
    simpa [ContinuousLinearMap.comp_apply] using hcomp.deriv
  have hopen_img : IsOpen (euclideanFinOneEquiv '' Ω) :=
    euclideanFinOneEquiv.toHomeomorph.isOpenMap Ω hΩ
  have ht_img : t ∈ euclideanFinOneEquiv '' Ω :=
    ⟨euclideanFinOneEquiv.symm t, ht, euclideanFinOneEquiv.apply_symm_apply t⟩
  have h_eq : deriv (v ∘ e) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ v (e s) (e 1) :=
    Filter.eventually_of_mem (hopen_img.mem_nhds ht_img) h1
  rw [h_eq.deriv_eq]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ v) (e t) := by
    have hcd : ContDiffAt ℝ 2 v (e t) := hv.contDiffAt (hΩ.mem_nhds ht)
    exact (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp2 : HasDerivAt (fun s ↦ fderiv ℝ v (e s) (e 1))
      (fderiv ℝ (fderiv ℝ v) (e t) (e 1) (e 1)) t := by
    have hclm := (hfderiv_diff.hasFDerivAt.comp t e.hasFDerivAt).hasDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ (e 1)).hasFDerivAt.comp_hasDerivAt t hclm
  rw [hcomp2.deriv]
  change _ = linearizedMongeAmpereDriftOp u 0 v (e t)
  rw [(linearizedMongeAmpereDriftOp_oneDim u 0 v (e t)).2]
  simp [he1]

/-- One-dimensional ODE bound: if `V ∈ C([a, b]) ∩ C²(a, b)` satisfies `V'' = F ∈ L¹(a, b)`, then
`V` is Lipschitz on `[a, b]` with constant `(|V b| + |V a|) / (b - a) + ∫_{Ioo a b} |F|`. -/
private lemma oneDim_lipschitz_of_second_deriv {a b : ℝ} (hab : a < b) {V F : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Icc a b)) (hV_cd : ContDiffOn ℝ 2 V (Ioo a b))
    (hF_int : IntegrableOn F (Ioo a b) volume)
    (hode : ∀ t ∈ Ioo a b, deriv (deriv V) t = F t) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |V x - V y| ≤ ((|V b| + |V a|) / (b - a) + ∫ t in Ioo a b, |F t|) * |x - y| := by
  have hV_diff : DifferentiableOn ℝ V (Ioo a b) := hV_cd.differentiableOn (by norm_num)
  obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope V hab hV_cont hV_diff
  have hderiv_cd : ContDiffOn ℝ 1 (deriv V) (Ioo a b) :=
    hV_cd.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  set L : ℝ := (|V b| + |V a|) / (b - a) + ∫ t in Ioo a b, |F t|
  have hderiv_bd : ∀ t ∈ Ioo a b, |deriv V t| ≤ L := fun t ht ↦ by
    have huIcc_sub : uIcc c t ⊆ Ioo a b :=
      Icc_subset_Ioo (lt_min hc.1 ht.1) (max_lt hc.2 ht.2)
    have hhas : ∀ s ∈ uIcc c t, HasDerivAt (deriv V) (F s) s := fun s hs ↦ by
      have hs' : s ∈ Ioo a b := huIcc_sub hs
      have hd : DifferentiableAt ℝ (deriv V) s :=
        (hderiv_cd.contDiffAt (isOpen_Ioo.mem_nhds hs')).differentiableAt (by norm_num)
      rw [← hode s hs']
      exact hd.hasDerivAt
    have hint_ct : IntervalIntegrable F volume c t :=
      (hF_int.mono_set huIcc_sub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint_ct
    have hsub : |deriv V t - deriv V c| ≤ ∫ s in Ioo a b, |F s| := by
      rw [← hftc]
      have h1 : |∫ s in c..t, F s| ≤ ∫ s in uIoc c t, |F s| := by
        simpa [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := F))
      refine h1.trans ?_
      have hsub_ioc : uIoc c t ⊆ Ioo a b := Ioc_subset_Icc_self.trans huIcc_sub
      have habs_int : IntegrableOn (fun s ↦ |F s|) (Ioo a b) volume := by
        change Integrable (fun s ↦ |F s|) (volume.restrict (Ioo a b))
        simpa [Real.norm_eq_abs] using hF_int.norm
      exact setIntegral_mono_set habs_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub_ioc.eventuallySubset
    have hc_bd : |deriv V c| ≤ (|V b| + |V a|) / (b - a) := by
      rw [hMVT, abs_div, abs_of_pos (sub_pos.mpr hab)]
      exact div_le_div_of_nonneg_right (abs_sub (V b) (V a)) (sub_pos.mpr hab).le
    have htri : |deriv V t| ≤ |deriv V c| + |deriv V t - deriv V c| := by
      simpa [add_sub_cancel] using abs_add_le (deriv V c) (deriv V t - deriv V c)
    linarith
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |V y - V x| ≤ L * (y - x) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsub_Icc : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
      have hsub_Ioo : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope V hlt
        (hV_cont.mono hsub_Icc) (hV_diff.mono hsub_Ioo)
      have hVeq : V y - V x = deriv V ξ * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [hVeq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hderiv_bd ξ (hsub_Ioo hξ)) (sub_pos.mpr hlt).le
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hlip x hx y hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hlip y hy x hx hyx

/-- **One-dimensional global Hölder regularity for driftless linearized Monge–Ampère equations**.
Proves `leNguyen_linearizedMongeAmpere_global_holder` in the case `n = 1`. -/
theorem leNguyen_linearizedMongeAmpere_global_holder_oneDim
    {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    ∃ (β : ℝ≥0) (C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ {u v ψ f : EuclideanSpace ℝ (Fin 1) → ℝ} {Mψ Kψ : ℝ},
        0 ≤ Mψ → 0 ≤ Kψ →
        (∀ z ∈ frontier Ω, |ψ z| ≤ Mψ) →
        MemLp f q (volume.restrict Ω) →
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        Set.EqOn v ψ (frontier Ω) →
        (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        let N := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
        (∀ x ∈ closure Ω, |v x| ≤ C * N) ∧ HolderOnWith (C * N).toNNReal β v (closure Ω) := by
  set e := euclideanFinOneEquiv
  set S : Set ℝ := e '' Ω
  have hS_open : IsOpen S := e.toHomeomorph.isOpenMap Ω hΩ.isOpen
  have hS_bdd : Bornology.IsBounded S := e.isometry.lipschitzWith.isBounded_image hΩ.isBounded
  have hS_ne : S.Nonempty := hΩ.nonempty.image e
  have hS_conv : Convex ℝ S := hΩ.convex.linear_image e.toLinearMap
  obtain ⟨hab, hS_eq⟩ := eq_Ioo_of_isOpen_isBounded_convex hS_open hS_bdd hS_ne hS_conv
  set a : ℝ := sInf S
  set b : ℝ := sSup S
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hcl_img : e '' closure Ω = Icc a b := by
    change e.toHomeomorph '' closure Ω = Icc a b
    rw [e.toHomeomorph.image_closure, show e.toHomeomorph '' Ω = Ioo a b from hS_eq,
      closure_Ioo hab.ne]
  have hfr_img : e '' frontier Ω = {a, b} := by
    have hfr : frontier S = {a, b} := by rw [hS_eq, frontier_Ioo hab]
    rw [← hfr]
    exact e.toHomeomorph.image_frontier Ω
  have ha_fr : e.symm a ∈ frontier Ω := by
    have : a ∈ e '' frontier Ω := by rw [hfr_img]; exact Or.inl rfl
    obtain ⟨z, hz, hze⟩ := this
    simpa [← hze] using hz
  have hb_fr : e.symm b ∈ frontier Ω := by
    have : b ∈ e '' frontier Ω := by rw [hfr_img]; exact Or.inr rfl
    obtain ⟨z, hz, hze⟩ := this
    simpa [← hze] using hz
  set C_vol : ℝ := ((volume Ω).toReal) ^ (1 / 1 - 1 / q.toReal)
  set L₀ : ℝ := max (2 / (b - a)) C_vol
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set β : ℝ≥0 := (1 / 2 : ℝ≥0)
  have hβ_coe : (β : ℝ) = 1 / 2 := by norm_num [β]
  set C : ℝ := max (1 + L₀ * (b - a)) (L₀ * (b - a) ^ ((1 : ℝ) - (β : ℝ)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨β, C, by norm_num [β], by norm_num [β], hC_pos, ?_⟩
  intro u v ψ f Mψ Kψ hMψ hKψ hψ_bd hf_mem hv_cont hv_cd hv_fr hpde
  set N : ℝ := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
  have hN_nn : 0 ≤ N := add_nonneg (add_nonneg hMψ hKψ) ENNReal.toReal_nonneg
  set V : ℝ → ℝ := fun t ↦ v (e.symm t)
  set F : ℝ → ℝ := fun t ↦ f (e.symm t)
  have hsymm_Icc : MapsTo e.symm (Icc a b) (closure Ω) := fun t ht ↦ by
    rw [← hcl_img] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    simpa using hx
  have hsymm_Ioo : MapsTo e.symm (Ioo a b) Ω := fun t ht ↦ by
    rw [← hS_eq] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    simpa using hx
  have hV_cont : ContinuousOn V (Icc a b) :=
    hv_cont.comp e.symm.continuous.continuousOn hsymm_Icc
  have hV_cd : ContDiffOn ℝ 2 V (Ioo a b) :=
    hv_cd.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hsymm_Ioo
  have hmp : MeasurePreserving e.symm (volume.restrict (Ioo a b)) (volume.restrict Ω) := by
    have hmp0 : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
    have hpre : e.symm ⁻¹' Ω = Ioo a b := by
      ext t
      simp only [mem_preimage]
      constructor
      · intro ht
        have : t ∈ S := ⟨e.symm t, ht, e.apply_symm_apply t⟩
        rwa [hS_eq] at this
      · exact fun ht ↦ hsymm_Ioo ht
    rw [← hpre]
    exact hmp0.restrict_preimage hΩ.isOpen.measurableSet
  have hΩ_fin : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  have _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ_fin]⟩
  have hf_l1 : MemLp f 1 (volume.restrict Ω) := hf_mem.mono_exponent hq1
  have hF_l1 : MemLp F 1 (volume.restrict (Ioo a b)) := hf_l1.comp_measurePreserving hmp
  have hF_int : IntegrableOn F (Ioo a b) volume := memLp_one_iff_integrable.mp hF_l1
  have hF_norm_le : ∫ t in Ioo a b, |F t| ≤ C_vol * (eLpNorm f q (volume.restrict Ω)).toReal := by
    have h_eq1 : ∫ t in Ioo a b, |F t| = (eLpNorm F 1 (volume.restrict (Ioo a b))).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hF_int.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hF_int.aestronglyMeasurable]
      simp [Real.norm_eq_abs]
    have h_eq2 : eLpNorm F 1 (volume.restrict (Ioo a b)) = eLpNorm f 1 (volume.restrict Ω) :=
      eLpNorm_comp_measurePreserving hf_l1.aestronglyMeasurable hmp
    have h_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω) hq1
      hf_mem.aestronglyMeasurable
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one] at h_le
    rw [h_eq1, h_eq2]
    have hexp_nn : 0 ≤ (1 : ℝ) / 1 - 1 / q.toReal := by
      have : 1 / q.toReal ≤ 1 := by
        by_cases hqt : q = ⊤
        · simp [hqt]
        · have hq1' : (1 : ℝ) ≤ q.toReal := by
            simpa using ENNReal.toReal_mono hqt hq1
          rw [one_div]
          exact inv_le_one_of_one_le₀ hq1'
      linarith [show (1 : ℝ) / 1 = 1 by norm_num]
    have h_toReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf_mem.eLpNorm_lt_top.ne
        (ENNReal.rpow_lt_top_of_nonneg hexp_nn hΩ_fin.ne).ne) h_le
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] at h_toReal
    exact h_toReal
  have hode : ∀ t ∈ Ioo a b, deriv (deriv V) t = F t := fun t ht ↦ by
    rw [deriv_deriv_comp_finOne hΩ.isOpen hv_cd (hsymm_Ioo ht) (u := u), hpde _ (hsymm_Ioo ht)]
  have hlip := oneDim_lipschitz_of_second_deriv hab hV_cont hV_cd hF_int hode
  have hVa : |V a| ≤ Mψ := by
    change |v (e.symm a)| ≤ Mψ; rw [hv_fr ha_fr]; exact hψ_bd _ ha_fr
  have hVb : |V b| ≤ Mψ := by
    change |v (e.symm b)| ≤ Mψ; rw [hv_fr hb_fr]; exact hψ_bd _ hb_fr
  have hslope_le : (|V b| + |V a|) / (b - a) + ∫ t in Ioo a b, |F t| ≤ L₀ * N := by
    have h1 : (|V b| + |V a|) / (b - a) ≤ (2 / (b - a)) * Mψ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hlen.le
    have h2 : (2 / (b - a)) * Mψ ≤ L₀ * Mψ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hMψ
    have h3 : C_vol * (eLpNorm f q (volume.restrict Ω)).toReal ≤
        L₀ * (eLpNorm f q (volume.restrict Ω)).toReal :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg
    have h4 : 0 ≤ L₀ * Kψ := mul_nonneg hL₀_pos.le hKψ
    linarith [show L₀ * N = L₀ * Mψ + L₀ * Kψ + L₀ * (eLpNorm f q (volume.restrict Ω)).toReal by
      simp [N]; ring]
  have hV_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ L₀ * N * ‖x - y‖ := by
    intro x hx y hy
    have hex : e x ∈ Icc a b := by rw [← hcl_img]; exact mem_image_of_mem e hx
    have hey : e y ∈ Icc a b := by rw [← hcl_img]; exact mem_image_of_mem e hy
    have hxy := hlip (e x) hex (e y) hey
    have hVx : V (e x) = v x := by simp [V]
    have hVy : V (e y) = v y := by simp [V]
    have hnorm : |e x - e y| = ‖x - y‖ := by
      rw [← Real.norm_eq_abs, ← map_sub, e.norm_map]
    rw [hVx, hVy, hnorm] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_right hslope_le (norm_nonneg _))
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxa : ‖x - e.symm a‖ ≤ b - a := by
      have hex : e x ∈ Icc a b := by rw [← hcl_img]; exact mem_image_of_mem e hx
      have h1 : ‖x - e.symm a‖ = |e x - a| := by
        rw [← e.norm_map, map_sub, e.apply_symm_apply, Real.norm_eq_abs]
      rw [h1, abs_of_nonneg (sub_nonneg.mpr hex.1)]
      linarith [hex.2]
    have hv_a : |v (e.symm a)| ≤ Mψ := hVa
    have hdiff := hV_lip x hx (e.symm a) (frontier_subset_closure ha_fr)
    have htri : |v x| ≤ |v (e.symm a)| + |v x - v (e.symm a)| := by
      simpa [add_sub_cancel] using abs_add_le (v (e.symm a)) (v x - v (e.symm a))
    have hMψ_le : Mψ ≤ N := by
      linarith [show 0 ≤ Kψ + (eLpNorm f q (volume.restrict Ω)).toReal from
        add_nonneg hKψ ENNReal.toReal_nonneg]
    have hbound : |v x| ≤ (1 + L₀ * (b - a)) * N := by
      have hmul : L₀ * N * ‖x - e.symm a‖ ≤ L₀ * N * (b - a) :=
        mul_le_mul_of_nonneg_left hxa (mul_nonneg hL₀_pos.le hN_nn)
      linarith
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN_nn)
  · intro x hx y hy
    have hCN_nn : 0 ≤ C * N := mul_nonneg hC_pos.le hN_nn
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal (C * N) hCN_nn,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
      ← ENNReal.ofReal_mul hCN_nn]
    apply ENNReal.ofReal_le_ofReal
    have hd_le : ‖x - y‖ ≤ b - a := by
      have hex : e x ∈ Icc a b := by rw [← hcl_img]; exact mem_image_of_mem e hx
      have hey : e y ∈ Icc a b := by rw [← hcl_img]; exact mem_image_of_mem e hy
      have h1 : ‖x - y‖ = |e x - e y| := by
        rw [← e.norm_map, map_sub, Real.norm_eq_abs]
      rw [h1, abs_le]
      exact ⟨by linarith [hex.1, hey.2], by linarith [hex.2, hey.1]⟩
    have hpow : ‖x - y‖ ≤ (b - a) ^ ((1 : ℝ) - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
      rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by rw [hβ_coe]; norm_num), mul_zero]
      · calc ‖x - y‖ = ‖x - y‖ ^ ((1 : ℝ) - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          _ ≤ (b - a) ^ ((1 : ℝ) - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hpos.le hd_le (by rw [hβ_coe]; norm_num)) (by positivity)
    calc |v x - v y| ≤ L₀ * N * ‖x - y‖ := hV_lip x hx y hy
      _ ≤ L₀ * N * ((b - a) ^ ((1 : ℝ) - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hL₀_pos.le hN_nn)
      _ = L₀ * (b - a) ^ ((1 : ℝ) - (β : ℝ)) * N * ‖x - y‖ ^ (β : ℝ) := by ring
      _ ≤ C * N * ‖x - y‖ ^ (β : ℝ) := by
          gcongr
          exact le_max_right _ _

end OneDim

end TauCeti.PDE
