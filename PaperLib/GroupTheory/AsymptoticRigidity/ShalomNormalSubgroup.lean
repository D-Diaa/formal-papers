module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryDescent
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeFactorTheorem
public import PaperLib.GroupTheory.AsymptoticRigidity.ShalomProductVanish
public import PaperLib.GroupTheory.AsymptoticRigidity.ShalomAmenableCocycle

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.CompactOpen
import Mathlib.GroupTheory.Index

/-!
# Shalom's Normal Subgroup Theorem for Burger--Mozes Lattices

This module combines:
1. The Burger--Mozes / Bader--Shalom factor theorem
   (`PaperLib.GroupTheory.AsymptoticRigidity.amenable_quotient_of_embed_normal_ne_bot`),
2. The Mok--Shalom / Erschler--Ozawa nonvanishing reduced 1-cocycle theorem for infinite finitely
   generated amenable groups (`exists_nonvanishing_reducedCocycle_of_infinite_fg_amenable`), and
3. Shalom's product reduced-cohomology vanishing theorem (`reducedCohomology_vanishing_prod`)

via Hilbert-space induction on the compact open fundamental domain `(bmFundDom f₀ Λ, bmQuotMeasure)`
to prove the Normal Subgroup Theorem for every finite-index subgroup `Λ ≤ burgerMozesAmbient f₀`.

## Main results

* `Group.BurgerMozes.normalSubgroupTheorem`: every nontrivial normal subgroup `N ⊴ Λ` of a
  finite-index subgroup `Λ ≤ burgerMozesAmbient f₀` has finite index in `Λ`.
-/

@[expose] public section

open MeasureTheory Topology Filter Set
open scoped RealInnerProductSpace BigOperators ENNReal Pointwise

namespace Group.BurgerMozes

section NormalSubgroupHelpers

private lemma linearIsometryEquiv_mul_apply {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (U V : ℋ ≃ₗᵢ[ℝ] ℋ) (x : ℋ) : (U * V) x = U (V x) := rfl

private lemma eq_zero_of_forall_inner_ae_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    {f : Lp ℋ 2 μ} (hf : ∀ v : ℋ, ∀ᵐ x ∂μ, ⟪f x, v⟫ = 0) : f = 0 := by
  have horth : ∀ g : Lp ℋ 2 μ, ⟪f, g⟫ = 0 := fun g ↦ by
    refine (Lp.simpleFunc.denseRange (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on g
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun h ↦ ?_
    induction h using Lp.simpleFunc.induction (p := 2) (by norm_num) (by norm_num) with
    | @indicatorConst c s hs hμs =>
      rw [Lp.simpleFunc.coe_indicatorConst, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf c, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)]
        with x hfx hgx
      rw [hgx]
      by_cases hx : x ∈ s <;> simp [Set.indicator, hx, hfx]
    | add _ _ _ ih1 ih2 =>
      change ⟪f, (_ : Lp ℋ 2 μ) + _⟫ = 0
      rw [inner_add_right, ih1, ih2, add_zero]
  exact inner_self_eq_zero.mp (horth f)

private lemma altTreeGroup_nonabelian {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) :
    ∃ a b : AltTreeGroup X, a * b ≠ b * a := by
  have hcard : 4 ≤ Fintype.card (X × Bool) := by
    have := AltTreeGroup.card_prod_bool_ge hX; omega
  let e := Fintype.equivFin (X × Bool)
  let x₀ := e.symm ⟨0, by omega⟩
  let x₁ := e.symm ⟨1, by omega⟩
  let x₂ := e.symm ⟨2, by omega⟩
  let x₃ := e.symm ⟨3, by omega⟩
  have h01 : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congrArg e h
  have h02 : x₀ ≠ x₂ := fun h ↦ by simpa [x₀, x₂] using congrArg e h
  have h03 : x₀ ≠ x₃ := fun h ↦ by simpa [x₀, x₃] using congrArg e h
  have h12 : x₁ ≠ x₂ := fun h ↦ by simpa [x₁, x₂] using congrArg e h
  have h13 : x₁ ≠ x₃ := fun h ↦ by simpa [x₁, x₃] using congrArg e h
  have h23 : x₂ ≠ x₃ := fun h ↦ by simpa [x₂, x₃] using congrArg e h
  let σ₁ : Equiv.Perm (X × Bool) := Equiv.swap x₀ x₁ * Equiv.swap x₁ x₂
  let σ₂ : Equiv.Perm (X × Bool) := Equiv.swap x₀ x₁ * Equiv.swap x₁ x₃
  have hσ₁_alt : σ₁ ∈ alternatingGroup (X × Bool) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]
    decide
  have hσ₂_alt : σ₂ ∈ alternatingGroup (X × Bool) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h13]
    decide
  let a := AltTreeGroup.rootShift σ₁ hσ₁_alt
  let b := AltTreeGroup.rootShift σ₂ hσ₂_alt
  refine ⟨a, b, fun hab ↦ ?_⟩
  have hloc := congrArg (fun g : AltTreeGroup X ↦ AltTreeGroup.locPerm g 1) hab
  have ha1 : a 1 = 1 := AltTreeGroup.rootShift_one σ₁ hσ₁_alt
  have hb1 : b 1 = 1 := AltTreeGroup.rootShift_one σ₂ hσ₂_alt
  have hloc_ab : AltTreeGroup.locPerm (a * b) 1 = σ₁ * σ₂ := by
    rw [AltTreeGroup.locPerm_mul, hb1, AltTreeGroup.locPerm_rootShift,
      AltTreeGroup.locPerm_rootShift]
  have hloc_ba : AltTreeGroup.locPerm (b * a) 1 = σ₂ * σ₁ := by
    rw [AltTreeGroup.locPerm_mul, ha1, AltTreeGroup.locPerm_rootShift,
      AltTreeGroup.locPerm_rootShift]
  rw [hloc_ab, hloc_ba] at hloc
  have hev := congrArg (fun p : Equiv.Perm (X × Bool) ↦ p x₂) hloc
  have hL : (σ₁ * σ₂) x₂ = x₀ := by
    simp [σ₁, σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h23, h12.symm, h02.symm]
  have hR : (σ₂ * σ₁) x₂ = x₁ := by
    simp [σ₁, σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h01, h03]
  rw [hL, hR] at hev
  exact h01 hev

private lemma continuous_hom_altTreeGroup_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (φ : AltTreeGroup X →* Multiplicative ℝ) (hφ : Continuous φ) :
    ∀ g : AltTreeGroup X, φ g = 1 := by
  have hclosed : IsClosed (φ.ker : Set (AltTreeGroup X)) := by
    change IsClosed (φ ⁻¹' {(1 : Multiplicative ℝ)})
    exact isClosed_singleton.preimage hφ
  rcases AltTreeGroup.isTopologicallySimple hX hclosed φ.normal_ker with hbot | htop
  · exfalso
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
    obtain ⟨a, b, hab⟩ := altTreeGroup_nonabelian hX
    apply hab
    apply hinj
    rw [map_mul, map_mul, mul_comm]
  · intro g
    have hg : g ∈ φ.ker := htop.symm ▸ Subgroup.mem_top g
    exact hg

private lemma ae_eq_const_of_forall_ae_mul_right {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableMul₂ G] {μ : Measure G} [SigmaFinite μ] [NeZero μ]
    [μ.IsMulLeftInvariant] {w : G → ℝ} (hw_meas : Measurable w)
    (hw_inv : ∀ h : G, ∀ᵐ g ∂μ, w (g * h) = w g) :
    ∃ c : ℝ, ∀ᵐ g ∂μ, w g = c := by
  let S : Set (G × G) := {p | w (p.1 * p.2) ≠ w p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_eq_fun (hw_meas.comp measurable_mul) (hw_meas.comp measurable_fst)).compl
  have hS_zero : (μ.prod μ) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mpr
      (ae_of_all _ fun h ↦ ?_)
    exact (ae_iff.mp (hw_inv h))
  have hleft_zero : ∫⁻ g : G, μ (Prod.mk g ⁻¹' S) ∂μ = 0 := by
    rw [← Measure.prod_apply hS_meas, hS_zero]
  have hae_g : ∀ᵐ g ∂μ, μ (Prod.mk g ⁻¹' S) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).mp hleft_zero
  have hex : ∃ g₀ : G, μ (Prod.mk g₀ ⁻¹' S) = 0 := by
    by_contra hall
    push Not at hall
    have h0 : μ Set.univ = 0 := by
      have := ae_iff.mp hae_g
      refine measure_mono_null (fun x _ ↦ hall x) this
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp h0)
  obtain ⟨g₀, hg₀⟩ := hex
  refine ⟨w g₀, ?_⟩
  rw [ae_iff]
  have hpre : (fun h : G ↦ g₀ * h) ⁻¹' {z : G | ¬ w z = w g₀} = Prod.mk g₀ ⁻¹' S := rfl
  have hmp := measurePreserving_mul_left μ g₀
  have hmeas_z : MeasurableSet {z : G | ¬ w z = w g₀} :=
    (measurableSet_eq_fun hw_meas measurable_const).compl
  rw [← hmp.measure_preimage hmeas_z.nullMeasurableSet, hpre, hg₀]

private lemma forall_ae_mul_right_of_dense {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] [μ.InnerRegular] [IsLocallyFiniteMeasure μ]
    (K₀ : Subgroup G) (hK₀_open : IsOpen (K₀ : Set G)) (hK₀_compact : IsCompact (K₀ : Set G))
    (N : Subgroup G) (hN_dense : N.topologicalClosure = ⊤)
    {w : G → ℝ} (hw_meas : Measurable w) {M : ℝ} (hw_bdd : ∀ g : G, |w g| ≤ M)
    (hw_N : ∀ n ∈ N, ∀ᵐ g ∂μ, w (g * n) = w g) :
    ∀ h : G, ∀ᵐ g ∂μ, w (g * h) = w g := by
  intro h
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense G
  have hcov : (⋃ d ∈ D, (d * ·) '' (K₀ : Set G)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hopen : IsOpen ((x * ·) '' (K₀ : Set G)) :=
      (Homeomorph.mulLeft x).isOpenMap _ hK₀_open
    have hne : ((x * ·) '' (K₀ : Set G)).Nonempty := ⟨x * 1, 1, K₀.one_mem, rfl⟩
    obtain ⟨d, ⟨k, hk, hdk⟩, hdD⟩ := hD_dense.inter_open_nonempty _ hopen hne
    refine ⟨d, hdD, k⁻¹, K₀.inv_mem hk, ?_⟩
    rw [← hdk, mul_inv_cancel_right]
  have hpiece : ∀ d : G, ∀ᵐ g ∂μ, g ∈ (d * ·) '' (K₀ : Set G) → w (g * h) = w g := fun d ↦ by
    let A : Set G := (d * ·) '' (K₀ : Set G)
    let U : Set G := (h * ·) '' (K₀ : Set G)
    let B : Set G := (fun p : G × G ↦ p.1 * p.2) '' (A ×ˢ U)
    have hA_comp : IsCompact A := hK₀_compact.image (continuous_const.mul continuous_id)
    have hA_meas : MeasurableSet A := hA_comp.isClosed.measurableSet
    have hU_open : IsOpen U := (Homeomorph.mulLeft h).isOpenMap _ hK₀_open
    have hU_comp : IsCompact U := hK₀_compact.image (continuous_const.mul continuous_id)
    have hhU : h ∈ U := ⟨1, K₀.one_mem, mul_one h⟩
    have hB_comp : IsCompact B := (hA_comp.prod hU_comp).image continuous_mul
    have hB_meas : MeasurableSet B := hB_comp.isClosed.measurableSet
    have hB_fin : μ B < ∞ := hB_comp.measure_lt_top
    have hA_fin : μ A < ∞ := hA_comp.measure_lt_top
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have hBw_mem : MemLp (B.indicator w) 1 μ := by
      refine (memLp_indicator_const 1 hB_meas.nullMeasurableSet (max M 0)
        (Or.inr hB_fin.ne)).mono' (hw_meas.indicator hB_meas).aestronglyMeasurable
        (ae_of_all _ fun g ↦ ?_)
      by_cases hg : g ∈ B
      · simp only [Set.indicator_of_mem hg, Real.norm_eq_abs]
        exact (hw_bdd g).trans (le_max_left M 0)
      · simp [Set.indicator_of_notMem hg]
    let f : Lp ℝ 1 μ := hBw_mem.toLp (B.indicator w)
    have hAw_mem : MemLp (A.indicator w) 1 μ := by
      refine (memLp_indicator_const 1 hA_meas.nullMeasurableSet (max M 0)
        (Or.inr hA_fin.ne)).mono' (hw_meas.indicator hA_meas).aestronglyMeasurable
        (ae_of_all _ fun g ↦ ?_)
      by_cases hg : g ∈ A
      · simp only [Set.indicator_of_mem hg, Real.norm_eq_abs]
        exact (hw_bdd g).trans (le_max_left M 0)
      · simp [Set.indicator_of_notMem hg]
    let rmul : G → C(G, G) := fun y ↦ ⟨fun g ↦ g * y, continuous_id.mul continuous_const⟩
    have hrmul_cont : Continuous rmul :=
      ContinuousMap.continuous_of_continuous_uncurry rmul
        (continuous_snd.mul continuous_fst)
    let φ : G → Lp ℝ 1 μ := fun y ↦
      Lp.compMeasurePreserving (rmul y) (measurePreserving_mul_right μ y) f
    have hφ_cont : Continuous φ :=
      continuous_const.compMeasurePreservingLp hrmul_cont
        (fun y ↦ measurePreserving_mul_right μ y) (by norm_num)
    let E : G → ℝ := fun y ↦ ∫ g in A, ‖(φ y) g - w g‖ ∂μ
    have hE_cont : Continuous E := by
      refine continuous_iff_continuousAt.mpr fun y₀ ↦
        Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.continuousAt_iff'.mp hφ_cont.continuousAt ε hε] with y hy
      have hdist_lt : ‖φ y - φ y₀‖ < ε := by
        simpa [dist_eq_norm] using hy
      have hint_w : IntegrableOn w A μ :=
        (memLp_one_iff_integrable.mp hAw_mem).integrableOn.congr_fun
          (fun g hgA ↦ Set.indicator_of_mem hgA w) hA_meas
      have hint_y : IntegrableOn (fun g ↦ ‖(φ y) g - w g‖) A μ :=
        ((L1.integrable_coeFn (φ y)).integrableOn.sub hint_w).norm
      have hint_y0 : IntegrableOn (fun g ↦ ‖(φ y₀) g - w g‖) A μ :=
        ((L1.integrable_coeFn (φ y₀)).integrableOn.sub hint_w).norm
      have hsub_le : |E y - E y₀| ≤ ‖φ y - φ y₀‖ := by
        change |∫ g in A, ‖(φ y) g - w g‖ ∂μ - ∫ g in A, ‖(φ y₀) g - w g‖ ∂μ| ≤ _
        rw [← integral_sub hint_y hint_y0]
        calc |∫ g in A, (‖(φ y) g - w g‖ - ‖(φ y₀) g - w g‖) ∂μ|
            ≤ ∫ g in A, |‖(φ y) g - w g‖ - ‖(φ y₀) g - w g‖| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ g in A, ‖(φ y) g - (φ y₀) g‖ ∂μ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                ((L1.integrable_coeFn (φ y)).sub (L1.integrable_coeFn (φ y₀))).norm.integrableOn
                (ae_of_all _ fun g ↦ ?_)
              have := abs_norm_sub_norm_le ((φ y) g - w g) ((φ y₀) g - w g)
              simpa [sub_sub_sub_cancel_right] using this
          _ ≤ ∫ g, ‖(φ y) g - (φ y₀) g‖ ∂μ :=
              setIntegral_le_integral
                ((L1.integrable_coeFn (φ y)).sub (L1.integrable_coeFn (φ y₀))).norm
                (ae_of_all _ fun _ ↦ norm_nonneg _)
          _ = ‖φ y - φ y₀‖ := by
              rw [L1.norm_eq_integral_norm]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (φ y) (φ y₀)] with g hg
              rw [hg, Pi.sub_apply]
      simpa [Real.dist_eq] using hsub_le.trans_lt hdist_lt
    have hφ_ae : ∀ y ∈ U, ∀ᵐ g ∂(μ.restrict A), (φ y) g = w (g * y) := fun y hyU ↦ by
      have h1 := Lp.coeFn_compMeasurePreserving f (f := rmul y) (measurePreserving_mul_right μ y)
      have h2 := (measurePreserving_mul_right μ y).quasiMeasurePreserving.ae (hBw_mem.coeFn_toLp)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem hA_meas]
        with g hg1 hg2 hgA
      change (Lp.compMeasurePreserving (rmul y) (measurePreserving_mul_right μ y) f) g = w (g * y)
      rw [hg1, Function.comp_apply]
      change f (g * y) = w (g * y)
      have hmem : g * y ∈ B := ⟨(g, y), ⟨hgA, hyU⟩, rfl⟩
      rw [hg2, Set.indicator_of_mem hmem]
    have hE_N : ∀ n : G, n ∈ (N : Set G) ∩ U → E n = 0 := fun n ⟨hnN, hnU⟩ ↦ by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hφ_ae n hnU, ae_restrict_of_ae (hw_N n hnN)] with g hg1 hg2
      rw [hg1, hg2, sub_self, norm_zero]; rfl
    have hh_cl : h ∈ closure ((N : Set G) ∩ U) := by
      rw [mem_closure_iff]
      intro V hV hhV
      have hdense : Dense (N : Set G) := by
        rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hN_dense, Subgroup.coe_top]
      obtain ⟨n, hnV, hnN⟩ := hdense.inter_open_nonempty (V ∩ U) (hV.inter hU_open) ⟨h, hhV, hhU⟩
      exact ⟨n, hnV.1, hnN, hnV.2⟩
    have hEh : E h = 0 := by
      have hcl_sub : closure ((N : Set G) ∩ U) ⊆ E ⁻¹' {0} :=
        closure_minimal hE_N (isClosed_singleton.preimage hE_cont)
      exact hcl_sub hh_cl
    have hint_h : IntegrableOn (fun g ↦ ‖(φ h) g - w g‖) A μ := by
      have h1 : IntegrableOn (fun g ↦ (φ h) g) A μ :=
        (L1.integrable_coeFn (φ h)).integrableOn
      have h2 : IntegrableOn w A μ := by
        refine (L1.integrable_coeFn (hAw_mem.toLp (A.indicator w))).integrableOn.congr ?_
        filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hAw_mem.coeFn_toLp] with g hgA hg
        exact hg.trans (Set.indicator_of_mem hgA w)
      exact (h1.sub h2).norm
    have hae0 : ∀ᵐ g ∂(μ.restrict A), ‖(φ h) g - w g‖ = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint_h).mp hEh
    rw [ae_restrict_iff' hA_meas] at hae0
    have hae1 := (ae_restrict_iff' hA_meas).mp (hφ_ae h hhU)
    filter_upwards [hae0, hae1] with g hg0 hg1 hgA
    have hsub0 : (φ h) g - w g = 0 := norm_eq_zero.mp (hg0 hgA)
    rw [← hg1 hgA]; linarith [sub_eq_zero.mp hsub0]
  have hall : ∀ᵐ g ∂μ, ∀ d ∈ D, g ∈ (d * ·) '' (K₀ : Set G) → w (g * h) = w g :=
    (ae_ball_iff hD_count).mpr fun d _ ↦ hpiece d
  filter_upwards [hall] with g hg
  have hgU : g ∈ ⋃ d ∈ D, (d * ·) '' (K₀ : Set G) := by rw [hcov]; trivial
  simp only [mem_iUnion] at hgU
  obtain ⟨d, hdD, hgd⟩ := hgU
  exact hg d hdD hgd

end NormalSubgroupHelpers

section InducedCocycle

variable {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀))

/-- The reversed lattice cocycle `c(g, x) = bmCocycle Λ g (g⁻¹ • x)` satisfying
`c(g₁ * g₂, x) = c(g₁, x) * c(g₂, g₁⁻¹ • x)`. -/
private noncomputable def bmC (g : BMGroup f₀) (x : bmFundDom f₀ Λ) : Λ :=
  bmCocycle Λ g (g⁻¹ • x)

private lemma bmC_one (x : bmFundDom f₀ Λ) : bmC Λ 1 x = 1 := by
  simp [bmC, bmCocycle_one]

private lemma bmC_mul (g₁ g₂ : BMGroup f₀) (x : bmFundDom f₀ Λ) :
    bmC Λ (g₁ * g₂) x = bmC Λ g₁ x * bmC Λ g₂ (g₁⁻¹ • x) := by
  dsimp [bmC]
  rw [mul_inv_rev, mul_smul, bmCocycle_mul, ← smul_bmFundDom_def, smul_inv_smul]

private lemma bmC_inv_smul (g : BMGroup f₀) (x : bmFundDom f₀ Λ) :
    bmC Λ g⁻¹ (g⁻¹ • x) = (bmC Λ g x)⁻¹ := by
  have h := bmC_mul Λ g⁻¹ g (g⁻¹ • x)
  rw [inv_mul_cancel, bmC_one, inv_inv, smul_inv_smul] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private lemma isLocallyConstant_bmC :
    IsLocallyConstant (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ bmC Λ p.1 p.2) :=
  (isLocallyConstant_bmCocycle Λ).comp_continuous
    (continuous_fst.prodMk (continuous_smul.comp ((continuous_inv.comp continuous_fst).prodMk
      continuous_snd)))

variable [Λ.FiniteIndex]

private lemma exists_nhds_one_bmC_eq_one :
    ∃ U : Set (BMGroup f₀), IsOpen U ∧ (1 : BMGroup f₀) ∈ U ∧
      ∀ g ∈ U, ∀ x : bmFundDom f₀ Λ, bmC Λ g x = 1 := by
  have hloc := isLocallyConstant_bmC Λ
  have hpt : ∀ x : bmFundDom f₀ Λ,
      ∃ (U : Set (BMGroup f₀)) (V : Set (bmFundDom f₀ Λ)),
        IsOpen U ∧ (1 : BMGroup f₀) ∈ U ∧ IsOpen V ∧ x ∈ V ∧
        ∀ g ∈ U, ∀ y ∈ V, bmC Λ g y = 1 := fun x ↦ by
    have hmem : (1, x) ∈ (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ bmC Λ p.1 p.2) ⁻¹' {1} := by
      simp [bmC_one]
    have hopen : IsOpen ((fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ bmC Λ p.1 p.2) ⁻¹' {1}) :=
      hloc.isOpen_fiber 1
    obtain ⟨U, V, hUo, hVo, h1U, hxV, hsub⟩ := isOpen_prod_iff.mp hopen 1 x hmem
    exact ⟨U, V, hUo, h1U, hVo, hxV, fun g hg y hy ↦ hsub (mk_mem_prod hg hy)⟩
  choose U V hUo h1U hVo hxV hUV using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo (fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨⋂ x ∈ t, U x, isOpen_biInter_finset fun x _ ↦ hUo x,
    mem_iInter₂.mpr fun x _ ↦ h1U x, fun g hg y ↦ ?_⟩
  have hy : y ∈ ⋃ x ∈ t, V x := ht (mem_univ y)
  simp only [mem_iUnion] at hy
  obtain ⟨x, hxt, hyV⟩ := hy
  exact hUV x g (mem_iInter₂.mp hg x hxt) y hyV

private lemma exists_finset_range_bmC (g : BMGroup f₀) :
    ∃ F : Finset Λ, ∀ x : bmFundDom f₀ Λ, bmC Λ g x ∈ F := by
  have hloc : IsLocallyConstant (fun x : bmFundDom f₀ Λ ↦ bmC Λ g x) :=
    (isLocallyConstant_bmC Λ).comp_continuous (continuous_const.prodMk continuous_id)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun lam : Λ ↦ {x : bmFundDom f₀ Λ | bmC Λ g x = lam})
    (fun lam ↦ hloc.isOpen_fiber lam)
    (fun x _ ↦ mem_iUnion.mpr ⟨bmC Λ g x, rfl⟩)
  exact ⟨F, fun x ↦ by
    have hx := hF (mem_univ x)
    simp only [mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨lam, hlam, hEq⟩ := hx
    rwa [hEq]⟩

omit [Λ.FiniteIndex] in
private lemma isOpen_bmC_fiber (g : BMGroup f₀) (lam : Λ) :
    IsOpen {x : bmFundDom f₀ Λ | bmC Λ g x = lam} :=
  ((isLocallyConstant_bmC Λ).comp_continuous
    (continuous_const.prodMk continuous_id)).isOpen_fiber lam

private lemma memLp_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {Q : Type} [Group Q] {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
  [CompleteSpace ℋ]

private noncomputable def bmIndFun (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (g : BMGroup f₀) (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ)) : bmFundDom f₀ Λ → ℋ :=
  fun x ↦ σ (q (bmC Λ g x)) (f (g⁻¹ • x))

omit [CompleteSpace ℋ] in
private lemma memLp_bmIndFun (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (g : BMGroup f₀) (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ)) :
    MemLp (bmIndFun Λ q σ g f) 2 (bmQuotMeasure f₀ Λ) := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_range_bmC Λ g
  have hsum : bmIndFun Λ q σ g f =
      fun x ↦ ∑ lam ∈ F, ({y : bmFundDom f₀ Λ | bmC Λ g y = lam}).indicator
        (fun y ↦ σ (q lam) (f (g⁻¹ • y))) x := by
    ext x
    rw [Finset.sum_eq_single (bmC Λ g x)]
    · simp [bmIndFun]
    · intro lam _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot; exact absurd (hF x) hnot
  rw [hsum]
  refine memLp_finset_sum_aux F fun lam _ ↦ ?_
  have hmeas : MeasurableSet {y : bmFundDom f₀ Λ | bmC Λ g y = lam} :=
    (isOpen_bmC_fiber Λ g lam).measurableSet
  have hcomp : MemLp (fun y : bmFundDom f₀ Λ ↦ f (g⁻¹ • y)) 2 (bmQuotMeasure f₀ Λ) :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ))
  have hlin : MemLp (fun y : bmFundDom f₀ Λ ↦ σ (q lam) (f (g⁻¹ • y))) 2 (bmQuotMeasure f₀ Λ) :=
    (σ (q lam)).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hcomp
  exact hlin.indicator hmeas.nullMeasurableSet

private noncomputable def bmIndAct (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (g : BMGroup f₀) (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ)) : Lp ℋ 2 (bmQuotMeasure f₀ Λ) :=
  (memLp_bmIndFun Λ q σ g f).toLp (bmIndFun Λ q σ g f)

omit [CompleteSpace ℋ] in
private lemma bmIndAct_coeFn (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (g : BMGroup f₀) (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ)) :
    ∀ᵐ x ∂(bmQuotMeasure f₀ Λ), bmIndAct Λ q σ g f x = σ (q (bmC Λ g x)) (f (g⁻¹ • x)) :=
  (memLp_bmIndFun Λ q σ g f).coeFn_toLp

private noncomputable def bmIndEquiv (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (g : BMGroup f₀) :
    Lp ℋ 2 (bmQuotMeasure f₀ Λ) ≃ₗᵢ[ℝ] Lp ℋ 2 (bmQuotMeasure f₀ Λ) where
  toFun := bmIndAct Λ q σ g
  invFun := bmIndAct Λ q σ g⁻¹
  left_inv f := Lp.ext (by
    have h1 := bmIndAct_coeFn Λ q σ g⁻¹ (bmIndAct Λ q σ g f)
    have h2 := (measurePreserving_smul (g⁻¹)⁻¹ (bmQuotMeasure f₀ Λ)).quasiMeasurePreserving.ae
      (bmIndAct_coeFn Λ q σ g f)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, inv_inv, inv_smul_smul]
    have hc : bmC Λ g⁻¹ x * bmC Λ g (g • x) = 1 := by
      have := bmC_mul Λ g⁻¹ g x
      rw [inv_mul_cancel, bmC_one, inv_inv] at this; exact this.symm
    rw [← linearIsometryEquiv_mul_apply, ← map_mul, ← map_mul, hc, map_one, map_one]; rfl)
  right_inv f := Lp.ext (by
    have h1 := bmIndAct_coeFn Λ q σ g (bmIndAct Λ q σ g⁻¹ f)
    have h2 := (measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ)).quasiMeasurePreserving.ae
      (bmIndAct_coeFn Λ q σ g⁻¹ f)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, inv_inv, smul_inv_smul]
    have hc : bmC Λ g x * bmC Λ g⁻¹ (g⁻¹ • x) = 1 := by rw [bmC_inv_smul, mul_inv_cancel]
    rw [← linearIsometryEquiv_mul_apply, ← map_mul, ← map_mul, hc, map_one, map_one]; rfl)
  map_add' f₁ f₂ := Lp.ext (by
    have hmp := (measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ)).quasiMeasurePreserving
    filter_upwards [bmIndAct_coeFn Λ q σ g (f₁ + f₂), Lp.coeFn_add (bmIndAct Λ q σ g f₁)
      (bmIndAct Λ q σ g f₂), bmIndAct_coeFn Λ q σ g f₁, bmIndAct_coeFn Λ q σ g f₂,
      hmp.ae (Lp.coeFn_add f₁ f₂)] with x h0 hadd h1 h2 hfadd
    rw [h0, hadd, Pi.add_apply, h1, h2, hfadd, Pi.add_apply, map_add])
  map_smul' r f := Lp.ext (by
    have hmp := (measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ)).quasiMeasurePreserving
    filter_upwards [bmIndAct_coeFn Λ q σ g (r • f), Lp.coeFn_smul r (bmIndAct Λ q σ g f),
      bmIndAct_coeFn Λ q σ g f, hmp.ae (Lp.coeFn_smul r f)] with x h0 hsm h1 hfsm
    change bmIndAct Λ q σ g (r • f) x = (r • bmIndAct Λ q σ g f) x
    rw [h0, hsm, Pi.smul_apply, h1, hfsm, Pi.smul_apply, map_smul])
  norm_map' f := by
    change ‖bmIndAct Λ q σ g f‖ = ‖f‖
    have hsq : ‖bmIndAct Λ q σ g f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        L2.inner_def, L2.inner_def]
      have hcongr : ∫ x, ⟪bmIndAct Λ q σ g f x, bmIndAct Λ q σ g f x⟫ ∂(bmQuotMeasure f₀ Λ) =
          ∫ x, ⟪f (g⁻¹ • x), f (g⁻¹ • x)⟫ ∂(bmQuotMeasure f₀ Λ) := by
        refine integral_congr_ae ?_
        filter_upwards [bmIndAct_coeFn Λ q σ g f] with x hx
        rw [hx, (σ (q (bmC Λ g x))).inner_map_map]
      rw [hcongr]
      exact (measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ)).integral_comp'
        (f := MeasurableEquiv.smul g⁻¹) (g := fun x ↦ ⟪f x, f x⟫)
    nlinarith [norm_nonneg (bmIndAct Λ q σ g f), norm_nonneg f]

private noncomputable def bmIndRep (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)) :
    BMGroup f₀ →* (Lp ℋ 2 (bmQuotMeasure f₀ Λ) ≃ₗᵢ[ℝ] Lp ℋ 2 (bmQuotMeasure f₀ Λ)) where
  toFun := bmIndEquiv Λ q σ
  map_one' := LinearIsometryEquiv.ext fun f ↦ Lp.ext (by
    filter_upwards [bmIndAct_coeFn Λ q σ 1 f] with x hx
    change bmIndAct Λ q σ 1 f x = f x
    rw [hx, bmC_one, map_one, map_one, inv_one, one_smul]; rfl)
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun f ↦ Lp.ext (by
    have hmp := (measurePreserving_smul g₁⁻¹ (bmQuotMeasure f₀ Λ)).quasiMeasurePreserving
    filter_upwards [bmIndAct_coeFn Λ q σ (g₁ * g₂) f,
      bmIndAct_coeFn Λ q σ g₁ (bmIndAct Λ q σ g₂ f),
      hmp.ae (bmIndAct_coeFn Λ q σ g₂ f)] with x h12 h1 h2
    change bmIndAct Λ q σ (g₁ * g₂) f x = bmIndAct Λ q σ g₁ (bmIndAct Λ q σ g₂ f) x
    rw [h12, h1, h2, bmC_mul, map_mul, map_mul, linearIsometryEquiv_mul_apply, mul_inv_rev,
      mul_smul])

omit [CompleteSpace ℋ] in
private lemma continuous_bmIndRep (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ)) :
    Continuous (fun g : BMGroup f₀ ↦ bmIndRep Λ q σ g f) := by
  obtain ⟨U, hUo, h1U, hU1⟩ := exists_nhds_one_bmC_eq_one Λ
  let actC : BMGroup f₀ → C(bmFundDom f₀ Λ, bmFundDom f₀ Λ) :=
    fun g ↦ ⟨fun x ↦ g⁻¹ • x, continuous_const_smul g⁻¹⟩
  have hactC_cont : Continuous actC :=
    ContinuousMap.continuous_of_continuous_uncurry actC
      (continuous_smul.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))
  have hcomp_cont : Continuous (fun g : BMGroup f₀ ↦
      Lp.compMeasurePreserving (actC g)
        (measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ)) f) :=
    continuous_const.compMeasurePreservingLp hactC_cont
      (fun g ↦ measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ)) (by norm_num)
  have hat1 : ContinuousAt (fun g : BMGroup f₀ ↦ bmIndRep Λ q σ g f) 1 := by
    refine hcomp_cont.continuousAt.congr ?_
    filter_upwards [hUo.mem_nhds h1U] with g hgU
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f (f := actC g)
      (measurePreserving_smul g⁻¹ (bmQuotMeasure f₀ Λ)), bmIndAct_coeFn Λ q σ g f] with x hx1 hx2
    change (Lp.compMeasurePreserving (actC g) _ f) x = bmIndAct Λ q σ g f x
    rw [hx1, hx2, hU1 g hgU x, map_one, map_one]; rfl
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  have heq : (fun g : BMGroup f₀ ↦ bmIndRep Λ q σ g f) =
      fun g ↦ bmIndRep Λ q σ g₀ (bmIndRep Λ q σ (g₀⁻¹ * g) f) := by
    ext g
    rw [← linearIsometryEquiv_mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [heq]
  have hmul : ContinuousAt (fun g : BMGroup f₀ ↦ g₀⁻¹ * g) g₀ :=
    (continuous_const.mul continuous_id).continuousAt
  have h1 : g₀⁻¹ * g₀ = 1 := inv_mul_cancel g₀
  exact (bmIndRep Λ q σ g₀).continuous.continuousAt.comp ((h1 ▸ hat1).comp hmul)

private noncomputable def bmIndCocFun (q : Λ →* Q) (b : Q → ℋ) (g : BMGroup f₀) :
    bmFundDom f₀ Λ → ℋ :=
  fun x ↦ b (q (bmC Λ g x))

omit [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] in
private lemma memLp_bmIndCocFun (q : Λ →* Q) (b : Q → ℋ) (g : BMGroup f₀) :
    MemLp (bmIndCocFun Λ q b g) 2 (bmQuotMeasure f₀ Λ) := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_range_bmC Λ g
  have hsum : bmIndCocFun Λ q b g =
      fun x ↦ ∑ lam ∈ F, ({y : bmFundDom f₀ Λ | bmC Λ g y = lam}).indicator
        (fun _ ↦ b (q lam)) x := by
    ext x
    rw [Finset.sum_eq_single (bmC Λ g x)]
    · simp [bmIndCocFun]
    · intro lam _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot; exact absurd (hF x) hnot
  rw [hsum]
  refine memLp_finset_sum_aux F fun lam _ ↦ ?_
  have hmeas : MeasurableSet {y : bmFundDom f₀ Λ | bmC Λ g y = lam} :=
    (isOpen_bmC_fiber Λ g lam).measurableSet
  exact memLp_indicator_const 2 hmeas.nullMeasurableSet (b (q lam)) (Or.inr (measure_ne_top _ _))

private noncomputable def bmIndCoc (q : Λ →* Q) (b : Q → ℋ) (g : BMGroup f₀) :
    Lp ℋ 2 (bmQuotMeasure f₀ Λ) :=
  (memLp_bmIndCocFun Λ q b g).toLp (bmIndCocFun Λ q b g)

omit [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] in
private lemma bmIndCoc_coeFn (q : Λ →* Q) (b : Q → ℋ) (g : BMGroup f₀) :
    ∀ᵐ x ∂(bmQuotMeasure f₀ Λ), bmIndCoc Λ q b g x = b (q (bmC Λ g x)) :=
  (memLp_bmIndCocFun Λ q b g).coeFn_toLp

omit [CompleteSpace ℋ] in
private lemma bmIndCoc_cocycle (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : Q → ℋ)
    (hb : ∀ r₁ r₂ : Q, b (r₁ * r₂) = b r₁ + σ r₁ (b r₂)) (g₁ g₂ : BMGroup f₀) :
    bmIndCoc Λ q b (g₁ * g₂) = bmIndCoc Λ q b g₁ + bmIndRep Λ q σ g₁ (bmIndCoc Λ q b g₂) := by
  refine Lp.ext ?_
  have hmp := (measurePreserving_smul g₁⁻¹ (bmQuotMeasure f₀ Λ)).quasiMeasurePreserving
  filter_upwards [bmIndCoc_coeFn Λ q b (g₁ * g₂),
    Lp.coeFn_add (bmIndCoc Λ q b g₁) (bmIndRep Λ q σ g₁ (bmIndCoc Λ q b g₂)),
    bmIndCoc_coeFn Λ q b g₁, bmIndAct_coeFn Λ q σ g₁ (bmIndCoc Λ q b g₂),
    hmp.ae (bmIndCoc_coeFn Λ q b g₂)] with x h12 hadd h1 hact h2
  rw [h12, hadd, Pi.add_apply, h1]
  change b (q (bmC Λ (g₁ * g₂) x)) =
    b (q (bmC Λ g₁ x)) + bmIndAct Λ q σ g₁ (bmIndCoc Λ q b g₂) x
  rw [hact, h2, bmC_mul, map_mul, hb]

omit [CompleteSpace ℋ] in
private lemma continuous_bmIndCoc (q : Λ →* Q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : Q → ℋ)
    (hb : ∀ r₁ r₂ : Q, b (r₁ * r₂) = b r₁ + σ r₁ (b r₂)) :
    Continuous (bmIndCoc Λ q b) := by
  have hb1 : b 1 = 0 := by
    have h := hb 1 1
    rw [mul_one, map_one] at h
    exact (add_eq_left.mp h.symm)
  obtain ⟨U, hUo, h1U, hU1⟩ := exists_nhds_one_bmC_eq_one Λ
  have hzero : ∀ g ∈ U, bmIndCoc Λ q b g = 0 := fun g hgU ↦ by
    refine Lp.ext ?_
    filter_upwards [bmIndCoc_coeFn Λ q b g, Lp.coeFn_zero ℋ 2 (bmQuotMeasure f₀ Λ)] with x hx hz
    rw [hx, hz, Pi.zero_apply, hU1 g hgU x, map_one, hb1]
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  refine (continuousAt_const (y := bmIndCoc Λ q b g₀)).congr ?_
  have hopen : IsOpen ((g₀ * ·) '' U) := (Homeomorph.mulLeft g₀).isOpenMap _ hUo
  have hmem : g₀ ∈ (g₀ * ·) '' U := ⟨1, h1U, mul_one g₀⟩
  filter_upwards [hopen.mem_nhds hmem] with g ⟨u, huU, hgu⟩
  rw [← hgu, bmIndCoc_cocycle Λ q σ b hb g₀ u, hzero u huU, map_zero, add_zero]

end InducedCocycle

private lemma bmHaar_eq_prod (f₀ : ℕ) :
    bmHaar f₀ = (AltTreeGroup.altHaar (X := BMA)).prod (AltTreeGroup.altHaar (X := BMB f₀)) := by
  let μ₁ := AltTreeGroup.altHaar (X := BMA)
  let μ₂ := AltTreeGroup.altHaar (X := BMB f₀)
  have hsmul := Measure.isMulLeftInvariant_eq_smul (bmHaar f₀) (μ₁.prod μ₂)
  have h1 := congrArg (fun m : Measure (BMGroup f₀) ↦ m (BMK f₀ : Set (BMGroup f₀))) hsmul
  have hBMK_eq : (BMK f₀ : Set (BMGroup f₀)) =
      (AltTreeGroup.ballStab BMA 0 : Set _) ×ˢ (AltTreeGroup.ballStab (BMB f₀) 0 : Set _) := by
    ext p; simp [mem_BMK_iff, AltTreeGroup.mem_ballStab_zero_iff]
  rw [bmHaar_BMK, smul_apply, hBMK_eq, Measure.prod_prod,
    AltTreeGroup.altHaar_ballStab_zero, AltTreeGroup.altHaar_ballStab_zero, mul_one,
    ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  rw [hsmul, show Measure.haarScalarFactor (bmHaar f₀) (μ₁.prod μ₂) = 1 from
    ENNReal.coe_inj.mp h1.symm, one_smul]

section InvariantVectors

variable {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀)) [Λ.FiniteIndex]
variable (N : Subgroup Λ) [N.Normal]
variable {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]

omit [Λ.FiniteIndex] in
private lemma bmFundDom_ae_of_haar_ae {P : BMGroup f₀ → Prop}
    (h : ∀ᵐ g ∂(bmHaar f₀), P g) :
    ∀ᵐ x ∂(bmQuotMeasure f₀ Λ), P x.1 := by
  obtain ⟨T, hsubT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [ae_iff]
  refine measure_mono_null (s := {x : bmFundDom f₀ Λ | ¬ P x.1}) (t := Subtype.val ⁻¹' T)
    (fun x hx ↦ hsubT hx) ?_
  rw [bmQuotMeasure_apply Λ (hTm.preimage continuous_subtype_val.measurable),
    measure_mono_null (image_preimage_subset Subtype.val T) hT0, mul_zero]

private lemma haar_ae_of_piece_ae {P : BMGroup f₀ → Prop}
    (h : ∀ lam : Λ, ∀ᵐ x ∂(bmQuotMeasure f₀ Λ), P (x.1 * bmEmbed f₀ lam.1)) :
    ∀ᵐ g ∂(bmHaar f₀), P g := by
  have _ : Countable (burgerMozesAmbient f₀) := countable_burgerMozesAmbient f₀
  have _ : Countable Λ := inferInstance
  rw [ae_iff]
  have hsub : {g : BMGroup f₀ | ¬ P g} ⊆
      ⋃ lam : Λ, (· * bmEmbed f₀ lam.1) '' (Subtype.val '' {x : bmFundDom f₀ Λ |
        ¬ P (x.1 * bmEmbed f₀ lam.1)}) := by
    intro g hg
    obtain ⟨⟨x, lam⟩, hgx, -⟩ := bmFundDom_unique_decomp Λ g
    exact mem_iUnion.mpr ⟨lam, x.1, ⟨x, show ¬ P (x.1 * bmEmbed f₀ lam.1) by rwa [← hgx], rfl⟩,
      hgx.symm⟩
  refine measure_mono_null hsub (measure_iUnion_null fun lam ↦ ?_)
  obtain ⟨A, hsubA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.mp (h lam))
  rw [bmQuotMeasure_apply Λ hAm, mul_eq_zero] at hA0
  have h0_haar : bmHaar f₀ (Subtype.val '' A) = 0 :=
    hA0.resolve_left (ENNReal.inv_ne_zero.mpr (bmHaar_bmFundDom_ne_top Λ))
  have himg_sub : (· * bmEmbed f₀ lam.1) '' (Subtype.val '' {x : bmFundDom f₀ Λ |
      ¬ P (x.1 * bmEmbed f₀ lam.1)}) ⊆
      (· * (bmEmbed f₀ lam.1)⁻¹) ⁻¹' (Subtype.val '' A) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simp only [mem_preimage, mul_inv_cancel_right]
    exact ⟨x, hsubA hx, rfl⟩
  have hmp_inv := measurePreserving_mul_right (bmHaar f₀) (bmEmbed f₀ lam.1)⁻¹
  exact measure_mono_null himg_sub (hmp_inv.quasiMeasurePreserving.preimage_null h0_haar)

private lemma bmIndRep_inv_const_of_haar_ae_const (σ : Λ ⧸ N →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ))
    (f_rep : bmFundDom f₀ Λ → ℋ) (hf_eq : f =ᵐ[bmQuotMeasure f₀ Λ] f_rep)
    (F : BMGroup f₀ → ℋ)
    (hF_eq : ∀ (x : bmFundDom f₀ Λ) (lam : Λ),
      F (x.1 * bmEmbed f₀ lam.1) = σ (QuotientGroup.mk' N lam)⁻¹ (f_rep x))
    (hF_const : ∀ v : ℋ, ∃ c : ℝ, ∀ᵐ g ∂(bmHaar f₀), ⟪F g, v⟫ = c) :
    ∃ v₀ : ℋ, (∀ r : Λ ⧸ N, σ r v₀ = v₀) ∧ f = Lp.const 2 (bmQuotMeasure f₀ Λ) v₀ := by
  let m := bmQuotMeasure f₀ Λ
  let v₀ : ℋ := ∫ x, f x ∂m
  have hf_int : Integrable f m := (Lp.memLp f).integrable one_le_two
  have hconst_val : ∀ v : ℋ, ∀ᵐ g ∂(bmHaar f₀), ⟪F g, v⟫ = ⟪v₀, v⟫ := fun v ↦ by
    obtain ⟨c, hc⟩ := hF_const v
    have hX : ∀ᵐ x ∂m, ⟪f x, v⟫ = c := by
      filter_upwards [bmFundDom_ae_of_haar_ae Λ hc, hf_eq] with x hx hfx
      have h1 := hF_eq x 1
      simp only [OneMemClass.coe_one, map_one, mul_one, inv_one] at h1
      change F x.1 = f_rep x at h1; change ⟪F x.1, v⟫ = c at hx
      rw [hfx, ← h1]; exact hx
    have hc_eq : c = ⟪v₀, v⟫ := by
      have hint_eq : ∫ x, ⟪f x, v⟫ ∂m = c := by
        rw [integral_congr_ae hX, integral_const, probReal_univ, one_smul]
      have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hf_int
      simp only [innerSL_apply_apply] at hcomm
      rw [← hint_eq, real_inner_comm v v₀, ← hcomm]
      exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm v (f x))
    simpa [hc_eq] using hc
  have hf_const : f = Lp.const 2 m v₀ := by
    apply sub_eq_zero.mp
    refine eq_zero_of_forall_inner_ae_zero fun v ↦ ?_
    filter_upwards [Lp.coeFn_sub f (Lp.const 2 m v₀), Lp.coeFn_const 2 m v₀,
      bmFundDom_ae_of_haar_ae Λ (hconst_val v), hf_eq] with x hsub hco hF hfx
    rw [hsub, Pi.sub_apply, hco, Function.const_apply, inner_sub_left]
    have h1 := hF_eq x 1
    simp only [OneMemClass.coe_one, map_one, mul_one, inv_one] at h1
    change F x.1 = f_rep x at h1; change ⟪F x.1, v⟫ = ⟪v₀, v⟫ at hF
    rw [hfx, ← h1, hF, sub_self]
  refine ⟨v₀, fun r ↦ ?_, hf_const⟩
  obtain ⟨lam, rfl⟩ := QuotientGroup.mk_surjective r
  have hlam : ∀ v : ℋ, ⟪σ (QuotientGroup.mk' N lam)⁻¹ v₀, v⟫ = ⟪v₀, v⟫ := fun v ↦ by
    have hae_m : ∀ᵐ x ∂m, ⟪F (x.1 * bmEmbed f₀ lam.1), v⟫ = ⟪v₀, v⟫ :=
      bmFundDom_ae_of_haar_ae Λ
        ((measurePreserving_mul_right (bmHaar f₀) (bmEmbed f₀ lam.1)).quasiMeasurePreserving.ae
          (hconst_val v))
    have hae_x : ∀ᵐ x ∂m, ⟪σ (QuotientGroup.mk' N lam)⁻¹ v₀, v⟫ = ⟪v₀, v⟫ := by
      filter_upwards [hae_m, hf_eq, Lp.coeFn_const 2 m v₀] with x h1 hfx hco
      rw [hF_eq x lam] at h1; rw [hf_const] at hfx
      rwa [hfx.symm.trans hco] at h1
    by_contra hne
    have h0 : m Set.univ = 0 := measure_mono_null (fun _ _ ↦ hne) (ae_iff.mp hae_x)
    exact (IsProbabilityMeasure.measure_univ (μ := m)).symm.trans_ne (by simp [h0]) rfl
  have hinv_eq : σ (QuotientGroup.mk' N lam)⁻¹ v₀ = v₀ := ext_inner_right ℝ hlam
  have := congrArg (σ (QuotientGroup.mk' N lam)) hinv_eq
  rw [← linearIsometryEquiv_mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
  exact this.symm

omit [Λ.FiniteIndex] [CompleteSpace ℋ] in
private lemma bmIndRep_lift (σ : Λ ⧸ N →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ)) :
    let q := QuotientGroup.mk' N
    let f_rep : bmFundDom f₀ Λ → ℋ := (Lp.aestronglyMeasurable f).mk f
    ∃ F : BMGroup f₀ → ℋ,
      (∀ (x : bmFundDom f₀ Λ) (lam : Λ), F (x.1 * bmEmbed f₀ lam.1) = σ (q lam)⁻¹ (f_rep x)) ∧
      (∀ v : ℋ, Measurable (fun g : BMGroup f₀ ↦ ⟪F g, v⟫)) ∧
      (∀ (n : Λ), n ∈ N → ∀ g : BMGroup f₀, F (g * bmEmbed f₀ n.1) = F g) := by
  let q := QuotientGroup.mk' N
  let f_rep : bmFundDom f₀ Λ → ℋ := (Lp.aestronglyMeasurable f).mk f
  let F : BMGroup f₀ → ℋ := fun g ↦
    let p := (bmFundDom_unique_decomp Λ g).choose
    σ (q p.2)⁻¹ (f_rep p.1)
  have hF_eq : ∀ (x : bmFundDom f₀ Λ) (lam : Λ), F (x.1 * bmEmbed f₀ lam.1) =
      σ (q lam)⁻¹ (f_rep x) := fun x lam ↦ by
    have huniq := (bmFundDom_unique_decomp Λ (x.1 * bmEmbed f₀ lam.1)).choose_spec.2 (x, lam) rfl
    dsimp [F]; rw [← huniq]
  refine ⟨F, hF_eq, ?_, ?_⟩
  · intro v s hs
    have _ : Countable (burgerMozesAmbient f₀) := countable_burgerMozesAmbient f₀
    have _ : Countable Λ := inferInstance
    let P : Λ → Set (BMGroup f₀) := fun lam ↦ (· * bmEmbed f₀ lam.1) '' bmFundDom f₀ Λ
    have hP_open : ∀ lam : Λ, IsOpen (P lam) := fun lam ↦
      (Homeomorph.mulRight (bmEmbed f₀ lam.1)).isOpenMap _ (isOpen_bmFundDom Λ)
    have hpre : (fun g : BMGroup f₀ ↦ ⟪F g, v⟫) ⁻¹' s =
        ⋃ lam : Λ, Subtype.val '' ((fun g : P lam ↦ ⟪F g.1, v⟫) ⁻¹' s) := by
      ext g; simp only [mem_preimage, mem_iUnion, mem_image]
      refine ⟨fun hg ↦ ?_, ?_⟩
      · obtain ⟨p, hgx, -⟩ := bmFundDom_unique_decomp Λ g
        exact ⟨p.2, ⟨g, ⟨p.1.1, p.1.2, hgx.symm⟩⟩, hg, rfl⟩
      · rintro ⟨_, ⟨_, _⟩, hx, rfl⟩; exact hx
    rw [hpre]
    refine MeasurableSet.iUnion fun lam ↦
      (MeasurableEmbedding.subtype_coe (hP_open lam).measurableSet).measurableSet_image.mpr ?_
    let back : P lam → bmFundDom f₀ Λ := fun g ↦ ⟨g.1 * (bmEmbed f₀ lam.1)⁻¹, by
      obtain ⟨y, hy, hgy⟩ := g.2; rw [← hgy, mul_inv_cancel_right]; exact hy⟩
    have hmap_cont : Continuous back :=
      Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    have hpiece : (fun g : P lam ↦ ⟪F g.1, v⟫) = fun g ↦ ⟪σ (q lam)⁻¹ (f_rep (back g)), v⟫ := by
      ext ⟨g, y, hy, rfl⟩
      simpa [back] using congrArg (fun z ↦ ⟪z, v⟫) (hF_eq ⟨y, hy⟩ lam)
    rw [hpiece]
    have hsm : StronglyMeasurable (fun x : bmFundDom f₀ Λ ↦ ⟪σ (q lam)⁻¹ (f_rep x), v⟫) :=
      ((σ (q lam)⁻¹).continuous.inner continuous_const).comp_stronglyMeasurable
        (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    exact (hsm.measurable.comp hmap_cont.measurable) hs
  · intro n hn g
    obtain ⟨p, hgx, -⟩ := bmFundDom_unique_decomp Λ g
    rw [hgx, mul_assoc, ← map_mul, ← Subgroup.coe_mul, hF_eq p.1 (p.2 * n), hF_eq p.1 p.2, map_mul]
    rw [show q n = 1 from (QuotientGroup.eq_one_iff n).mpr hn, mul_one]

private lemma bmIndRep_inv₁_const (hN : N ≠ ⊥) (σ : Λ ⧸ N →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ))
    (hinv : ∀ g₁ : AltTreeGroup BMA, bmIndRep Λ (QuotientGroup.mk' N) σ (g₁, 1) f = f) :
    ∃ v₀ : ℋ, (∀ r : Λ ⧸ N, σ r v₀ = v₀) ∧ f = Lp.const 2 (bmQuotMeasure f₀ Λ) v₀ := by
  let m := bmQuotMeasure f₀ Λ
  let q := QuotientGroup.mk' N
  let f_rep : bmFundDom f₀ Λ → ℋ := (Lp.aestronglyMeasurable f).mk f
  have hf_eq : f =ᵐ[m] f_rep := (Lp.aestronglyMeasurable f).ae_eq_mk
  obtain ⟨F, hF_eq, hF_meas, hF_rightN⟩ := bmIndRep_lift Λ N σ f
  have hF_left₁ : ∀ g₁ : AltTreeGroup BMA, ∀ᵐ g ∂(bmHaar f₀), F ((g₁, 1) * g) = F g := fun g₁ ↦ by
    refine haar_ae_of_piece_ae Λ fun lam ↦ ?_
    have h1 := hinv g₁⁻¹
    have hact := bmIndAct_coeFn Λ q σ (g₁⁻¹, 1) f
    rw [show bmIndAct Λ q σ (g₁⁻¹, 1) f = f from h1] at hact
    have hmp := (measurePreserving_smul ((g₁⁻¹, 1) : BMGroup f₀)⁻¹ m).quasiMeasurePreserving
    filter_upwards [hact, hf_eq, hmp.ae hf_eq] with x hx hfx hfx'
    have hinv_eq : ((g₁⁻¹, 1) : BMGroup f₀)⁻¹ = (g₁, 1) := by ext <;> simp
    rw [hinv_eq] at hx hfx'
    have hcoc_eq : bmC Λ (g₁⁻¹, 1) x = (bmCocycle Λ (g₁, 1) x)⁻¹ := by
      rw [show bmC Λ (g₁⁻¹, 1) x = bmCocycle Λ (g₁⁻¹, 1) (((g₁, 1) : BMGroup f₀) • x) by
        simp [bmC, hinv_eq]]
      have h := bmCocycle_mul Λ (g₁⁻¹, 1) (g₁, 1) x
      have hm1 : ((g₁⁻¹, 1) : BMGroup f₀) * (g₁, 1) = 1 := by ext <;> simp
      rw [hm1, bmCocycle_one, ← smul_bmFundDom_def] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    have hdecomp : (g₁, 1) * (x.1 * bmEmbed f₀ lam.1) =
        (((g₁, 1) : BMGroup f₀) • x).1 * bmEmbed f₀ (bmCocycle Λ (g₁, 1) x * lam).1 := by
      rw [← mul_assoc, bmFundAction_mul_bmCocycle Λ (g₁, 1) x, mul_assoc, ← map_mul]; rfl
    rw [hdecomp, hF_eq _ _, hF_eq x lam, map_mul, mul_inv_rev, map_mul,
      linearIsometryEquiv_mul_apply]
    congr 1
    change σ (q (bmCocycle Λ (g₁, 1) x))⁻¹ (f_rep (((g₁, 1) : BMGroup f₀) • x)) = f_rep x
    rw [← hfx', ← hfx]
    have hx' : f x = σ (q (bmCocycle Λ (g₁, 1) x))⁻¹ (f (((g₁, 1) : BMGroup f₀) • x)) := by
      simpa [hcoc_eq, map_inv] using hx
    exact hx'.symm
  refine bmIndRep_inv_const_of_haar_ae_const Λ N σ f f_rep hf_eq F hF_eq fun v ↦ ?_
  let u : BMGroup f₀ → ℝ := fun g ↦ Real.arctan ⟪F g, v⟫
  have hu_meas : Measurable u := Real.continuous_arctan.measurable.comp (hF_meas v)
  have hu_bdd : ∀ g : BMGroup f₀, |u g| ≤ Real.pi / 2 := fun g ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hu_left₁ : ∀ h₁ : AltTreeGroup BMA,
      ∀ᵐ p ∂(bmHaar f₀), u (h₁ * p.1, p.2) = u p := fun h₁ ↦ by
    filter_upwards [hF_left₁ h₁] with p hp
    have hmul : (h₁ * p.1, p.2) = (h₁, 1) * p := by ext <;> simp
    simp only [u, hmul, hp]
  let μ₁ := AltTreeGroup.altHaar (X := BMA)
  let μ₂ := AltTreeGroup.altHaar (X := BMB f₀)
  have hbm : bmHaar f₀ = μ₁.prod μ₂ := bmHaar_eq_prod f₀
  have _ : μ₁.IsMulRightInvariant := AltTreeGroup.isMulRightInvariant_altHaar card_BMA_ge
  have _ : μ₂.IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar (by have := card_BMB_ge f₀; omega)
  have _ : μ₂.InnerRegular := inferInstance
  let S₁ : Set (AltTreeGroup BMA × BMGroup f₀) := {q | u (q.1 * q.2.1, q.2.2) ≠ u q.2}
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_eq_fun
      (hu_meas.comp ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
      (hu_meas.comp measurable_snd)).compl
  have hS₁_zero : (μ₁.prod (bmHaar f₀)) S₁ = 0 := by
    rw [Measure.prod_apply hS₁_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS₁_meas)).mpr
      (ae_of_all _ fun h₁ ↦ ae_iff.mp (hu_left₁ h₁))
  have hS₁_symm : ∫⁻ p : BMGroup f₀, μ₁ {h₁ | u (h₁ * p.1, p.2) ≠ u p} ∂(bmHaar f₀) = 0 :=
    (Measure.prod_apply_symm hS₁_meas).symm.trans hS₁_zero
  have hae_p : ∀ᵐ p ∂(bmHaar f₀), μ₁ {h₁ | u (h₁ * p.1, p.2) ≠ u p} = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS₁_meas)).mp hS₁_symm
  have hprod_ae : ∀ᵐ g₁ ∂μ₁, ∀ᵐ g₂ ∂μ₂, μ₁ {h₁ | u (h₁ * g₁, g₂) ≠ u (g₁, g₂)} = 0 :=
    Measure.ae_ae_of_ae_prod (hbm ▸ hae_p)
  have hex_g₁ : ∃ g₁₀ : AltTreeGroup BMA,
      ∀ᵐ g₂ ∂μ₂, μ₁ {h₁ | u (h₁ * g₁₀, g₂) ≠ u (g₁₀, g₂)} = 0 := by
    by_contra hall
    have h0 : μ₁ Set.univ = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hprod_ae); exact fun x _ h ↦ hall ⟨x, h⟩
    exact NeZero.ne μ₁ (Measure.measure_univ_eq_zero.mp h0)
  obtain ⟨g₁₀, hg₁₀⟩ := hex_g₁
  let w : AltTreeGroup (BMB f₀) → ℝ := fun g₂ ↦ u (g₁₀, g₂)
  have hw_meas : Measurable w := hu_meas.comp (measurable_const.prodMk measurable_id)
  have hu_eq_w : ∀ᵐ p ∂(bmHaar f₀), u p = w p.2 := by
    have hset : MeasurableSet {p : BMGroup f₀ | u p ≠ w p.2} :=
      (measurableSet_eq_fun hu_meas (hw_meas.comp measurable_snd)).compl
    rw [ae_iff, hbm, Measure.prod_apply_symm hset]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hset)).mpr ?_
    filter_upwards [hg₁₀] with g₂ hg₂
    have hmp := measurePreserving_mul_right μ₁ g₁₀
    have hmeas_g₁ : MeasurableSet {g₁ : AltTreeGroup BMA | u (g₁, g₂) ≠ w g₂} :=
      (measurableSet_eq_fun (hu_meas.comp (measurable_id.prodMk measurable_const))
        measurable_const).compl
    change μ₁ {g₁ : AltTreeGroup BMA | u (g₁, g₂) ≠ w g₂} = 0
    rw [← hmp.measure_preimage hmeas_g₁.nullMeasurableSet]
    exact hg₂
  have hw_N : ∀ n ∈ N.map ((bmProj₂ f₀).comp Λ.subtype), ∀ᵐ g₂ ∂μ₂, w (g₂ * n) = w g₂ := by
    rintro _ ⟨a, haN, rfl⟩
    have hmp := measurePreserving_mul_right (bmHaar f₀) (bmEmbed f₀ a.1)
    have h1 : ∀ᵐ p ∂(bmHaar f₀), w (p.2 * bmProj₂ f₀ a.1) = w p.2 := by
      filter_upwards [hu_eq_w, hmp.quasiMeasurePreserving.ae hu_eq_w] with p hp1 hp2
      have hru : u (p * bmEmbed f₀ a.1) = u p := by
        simp only [u, hF_rightN a haN p]
      change u (p * bmEmbed f₀ a.1) = w (p * bmEmbed f₀ a.1).2 at hp2
      simp only [Prod.snd_mul, bmEmbed_snd] at hp2
      rw [← hp2, hru, hp1]
    have h2 : ∀ᵐ g₁ ∂μ₁, ∀ᵐ g₂ ∂μ₂, w (g₂ * bmProj₂ f₀ a.1) = w g₂ :=
      Measure.ae_ae_of_ae_prod (hbm ▸ h1)
    by_contra hnot
    have h0 : μ₁ Set.univ = 0 :=
      measure_mono_null (fun _ _ ↦ hnot) (ae_iff.mp h2)
    exact NeZero.ne μ₁ (Measure.measure_univ_eq_zero.mp h0)
  have hw_inv : ∀ h₂ : AltTreeGroup (BMB f₀), ∀ᵐ g₂ ∂μ₂, w (g₂ * h₂) = w g₂ :=
    forall_ae_mul_right_of_dense (AltTreeGroup.ballStab (BMB f₀) 0)
      (AltTreeGroup.isOpen_ballStab 0) AltTreeGroup.isCompact_ballStab_zero
      (N.map ((bmProj₂ f₀).comp Λ.subtype)) (bmProj₂_dense_of_normal_finiteIndex f₀ Λ N hN)
      hw_meas (fun g₂ ↦ hu_bdd (g₁₀, g₂)) hw_N
  obtain ⟨c₀, hc₀⟩ := ae_eq_const_of_forall_ae_mul_right hw_meas hw_inv
  have hu_c₀ : ∀ᵐ p ∂(bmHaar f₀), Real.arctan ⟪F p, v⟫ = c₀ := by
    have hc₀_prod : ∀ᵐ p ∂(bmHaar f₀), w p.2 = c₀ := by
      have hset : MeasurableSet {p : BMGroup f₀ | ¬ w p.2 = c₀} :=
        (measurableSet_eq_fun (hw_meas.comp measurable_snd) measurable_const).compl
      rw [ae_iff, hbm, Measure.prod_apply_symm hset]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hset)).mpr ?_
      filter_upwards [hc₀] with g₂ hg₂
      change μ₁ ((fun x ↦ (x, g₂)) ⁻¹' {p : BMGroup f₀ | ¬ w p.2 = c₀}) = 0
      simp [hg₂]
    filter_upwards [hu_eq_w, hc₀_prod] with p hp1 hp2
    exact hp1.trans hp2
  refine ⟨Real.tan c₀, ?_⟩
  filter_upwards [hu_c₀] with p hp
  rw [← hp, Real.tan_arctan]

private lemma bmIndRep_inv₂_const (hN : N ≠ ⊥) (σ : Λ ⧸ N →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (f : Lp ℋ 2 (bmQuotMeasure f₀ Λ))
    (hinv : ∀ g₂ : AltTreeGroup (BMB f₀), bmIndRep Λ (QuotientGroup.mk' N) σ (1, g₂) f = f) :
    ∃ v₀ : ℋ, (∀ r : Λ ⧸ N, σ r v₀ = v₀) ∧ f = Lp.const 2 (bmQuotMeasure f₀ Λ) v₀ := by
  let m := bmQuotMeasure f₀ Λ
  let q := QuotientGroup.mk' N
  let f_rep : bmFundDom f₀ Λ → ℋ := (Lp.aestronglyMeasurable f).mk f
  have hf_eq : f =ᵐ[m] f_rep := (Lp.aestronglyMeasurable f).ae_eq_mk
  obtain ⟨F, hF_eq, hF_meas, hF_rightN⟩ := bmIndRep_lift Λ N σ f
  have hF_left₂ : ∀ g₂ : AltTreeGroup (BMB f₀), ∀ᵐ g ∂(bmHaar f₀), F ((1, g₂) * g) = F g :=
    fun g₂ ↦ by
      refine haar_ae_of_piece_ae Λ fun lam ↦ ?_
      have h1 := hinv g₂⁻¹
      have hact := bmIndAct_coeFn Λ q σ (1, g₂⁻¹) f
      rw [show bmIndAct Λ q σ (1, g₂⁻¹) f = f from h1] at hact
      have hmp := (measurePreserving_smul ((1, g₂⁻¹) : BMGroup f₀)⁻¹ m).quasiMeasurePreserving
      filter_upwards [hact, hf_eq, hmp.ae hf_eq] with x hx hfx hfx'
      have hinv_eq : ((1, g₂⁻¹) : BMGroup f₀)⁻¹ = (1, g₂) := by ext <;> simp
      rw [hinv_eq] at hx hfx'
      have hcoc_eq : bmC Λ (1, g₂⁻¹) x = (bmCocycle Λ (1, g₂) x)⁻¹ := by
        rw [show bmC Λ (1, g₂⁻¹) x = bmCocycle Λ (1, g₂⁻¹) (((1, g₂) : BMGroup f₀) • x) by
          simp [bmC, hinv_eq]]
        have h := bmCocycle_mul Λ (1, g₂⁻¹) (1, g₂) x
        have hm1 : ((1, g₂⁻¹) : BMGroup f₀) * (1, g₂) = 1 := by ext <;> simp
        rw [hm1, bmCocycle_one, ← smul_bmFundDom_def] at h
        exact eq_inv_of_mul_eq_one_left h.symm
      have hdecomp : (1, g₂) * (x.1 * bmEmbed f₀ lam.1) =
          (((1, g₂) : BMGroup f₀) • x).1 * bmEmbed f₀ (bmCocycle Λ (1, g₂) x * lam).1 := by
        rw [← mul_assoc, bmFundAction_mul_bmCocycle Λ (1, g₂) x, mul_assoc, ← map_mul]; rfl
      rw [hdecomp, hF_eq _ _, hF_eq x lam, map_mul, mul_inv_rev, map_mul,
        linearIsometryEquiv_mul_apply]
      congr 1
      change σ (q (bmCocycle Λ (1, g₂) x))⁻¹ (f_rep (((1, g₂) : BMGroup f₀) • x)) = f_rep x
      rw [← hfx', ← hfx]
      have hx' : f x = σ (q (bmCocycle Λ (1, g₂) x))⁻¹ (f (((1, g₂) : BMGroup f₀) • x)) := by
        simpa [hcoc_eq, map_inv] using hx
      exact hx'.symm
  refine bmIndRep_inv_const_of_haar_ae_const Λ N σ f f_rep hf_eq F hF_eq fun v ↦ ?_
  let u : BMGroup f₀ → ℝ := fun g ↦ Real.arctan ⟪F g, v⟫
  have hu_meas : Measurable u := Real.continuous_arctan.measurable.comp (hF_meas v)
  have hu_bdd : ∀ g : BMGroup f₀, |u g| ≤ Real.pi / 2 := fun g ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hu_left₂ : ∀ h₂ : AltTreeGroup (BMB f₀),
      ∀ᵐ p ∂(bmHaar f₀), u (p.1, h₂ * p.2) = u p := fun h₂ ↦ by
    filter_upwards [hF_left₂ h₂] with p hp
    have hmul : (p.1, h₂ * p.2) = (1, h₂) * p := by ext <;> simp
    simp only [u, hmul, hp]
  let μ₁ := AltTreeGroup.altHaar (X := BMA)
  let μ₂ := AltTreeGroup.altHaar (X := BMB f₀)
  have hbm : bmHaar f₀ = μ₁.prod μ₂ := bmHaar_eq_prod f₀
  have _ : μ₁.IsMulRightInvariant := AltTreeGroup.isMulRightInvariant_altHaar card_BMA_ge
  have _ : μ₂.IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar (by have := card_BMB_ge f₀; omega)
  have _ : μ₁.InnerRegular := inferInstance
  let S₂ : Set (AltTreeGroup (BMB f₀) × BMGroup f₀) := {q | u (q.2.1, q.1 * q.2.2) ≠ u q.2}
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_eq_fun
      (hu_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.mul (measurable_snd.comp measurable_snd))))
      (hu_meas.comp measurable_snd)).compl
  have hS₂_zero : (μ₂.prod (bmHaar f₀)) S₂ = 0 := by
    rw [Measure.prod_apply hS₂_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS₂_meas)).mpr
      (ae_of_all _ fun h₂ ↦ ae_iff.mp (hu_left₂ h₂))
  have hS₂_symm : ∫⁻ p : BMGroup f₀, μ₂ {h₂ | u (p.1, h₂ * p.2) ≠ u p} ∂(bmHaar f₀) = 0 :=
    (Measure.prod_apply_symm hS₂_meas).symm.trans hS₂_zero
  have hae_p : ∀ᵐ p ∂(bmHaar f₀), μ₂ {h₂ | u (p.1, h₂ * p.2) ≠ u p} = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS₂_meas)).mp hS₂_symm
  have hprod_ae : ∀ᵐ g₂ ∂μ₂, ∀ᵐ g₁ ∂μ₁, μ₂ {h₂ | u (g₁, h₂ * g₂) ≠ u (g₁, g₂)} = 0 := by
    have hswap := Measure.ae_ae_of_ae_prod (μ := μ₂) (ν := μ₁)
      ((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁)).quasiMeasurePreserving.ae
        (hbm ▸ hae_p))
    exact hswap
  have hex_g₂ : ∃ g₂₀ : AltTreeGroup (BMB f₀),
      ∀ᵐ g₁ ∂μ₁, μ₂ {h₂ | u (g₁, h₂ * g₂₀) ≠ u (g₁, g₂₀)} = 0 := by
    by_contra hall
    have h0 : μ₂ Set.univ = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hprod_ae); exact fun x _ h ↦ hall ⟨x, h⟩
    exact NeZero.ne μ₂ (Measure.measure_univ_eq_zero.mp h0)
  obtain ⟨g₂₀, hg₂₀⟩ := hex_g₂
  let w : AltTreeGroup BMA → ℝ := fun g₁ ↦ u (g₁, g₂₀)
  have hw_meas : Measurable w := hu_meas.comp (measurable_id.prodMk measurable_const)
  have hu_eq_w : ∀ᵐ p ∂(bmHaar f₀), u p = w p.1 := by
    have hset : MeasurableSet {p : BMGroup f₀ | u p ≠ w p.1} :=
      (measurableSet_eq_fun hu_meas (hw_meas.comp measurable_fst)).compl
    rw [ae_iff, hbm, Measure.prod_apply hset]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hset)).mpr ?_
    filter_upwards [hg₂₀] with g₁ hg₁
    have hmp := measurePreserving_mul_right μ₂ g₂₀
    have hmeas_g₂ : MeasurableSet {g₂ : AltTreeGroup (BMB f₀) | u (g₁, g₂) ≠ w g₁} :=
      (measurableSet_eq_fun (hu_meas.comp (measurable_const.prodMk measurable_id))
        measurable_const).compl
    change μ₂ {g₂ : AltTreeGroup (BMB f₀) | u (g₁, g₂) ≠ w g₁} = 0
    rw [← hmp.measure_preimage hmeas_g₂.nullMeasurableSet]
    exact hg₁
  have hw_N : ∀ n ∈ N.map ((bmProj₁ f₀).comp Λ.subtype), ∀ᵐ g₁ ∂μ₁, w (g₁ * n) = w g₁ := by
    rintro _ ⟨a, haN, rfl⟩
    have hmp := measurePreserving_mul_right (bmHaar f₀) (bmEmbed f₀ a.1)
    have h1 : ∀ᵐ p ∂(bmHaar f₀), w (p.1 * bmProj₁ f₀ a.1) = w p.1 := by
      filter_upwards [hu_eq_w, hmp.quasiMeasurePreserving.ae hu_eq_w] with p hp1 hp2
      have hru : u (p * bmEmbed f₀ a.1) = u p := by simp only [u, hF_rightN a haN p]
      change u (p * bmEmbed f₀ a.1) = w (p * bmEmbed f₀ a.1).1 at hp2
      simp only [Prod.fst_mul, bmEmbed_fst] at hp2
      rw [← hp2, hru, hp1]
    have h2 : ∀ᵐ g₂ ∂μ₂, ∀ᵐ g₁ ∂μ₁, w (g₁ * bmProj₁ f₀ a.1) = w g₁ :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁)).quasiMeasurePreserving.ae
          (hbm ▸ h1))
    by_contra hnot
    have h0 : μ₂ Set.univ = 0 :=
      measure_mono_null (fun _ _ ↦ hnot) (ae_iff.mp h2)
    exact NeZero.ne μ₂ (Measure.measure_univ_eq_zero.mp h0)
  have hw_inv : ∀ h₁ : AltTreeGroup BMA, ∀ᵐ g₁ ∂μ₁, w (g₁ * h₁) = w g₁ :=
    forall_ae_mul_right_of_dense (AltTreeGroup.ballStab BMA 0)
      (AltTreeGroup.isOpen_ballStab 0) AltTreeGroup.isCompact_ballStab_zero
      (N.map ((bmProj₁ f₀).comp Λ.subtype)) (bmProj₁_dense_of_normal_finiteIndex f₀ Λ N hN)
      hw_meas (fun g₁ ↦ hu_bdd (g₁, g₂₀)) hw_N
  obtain ⟨c₀, hc₀⟩ := ae_eq_const_of_forall_ae_mul_right hw_meas hw_inv
  have hu_c₀ : ∀ᵐ p ∂(bmHaar f₀), Real.arctan ⟪F p, v⟫ = c₀ := by
    have hc₀_prod : ∀ᵐ p ∂(bmHaar f₀), w p.1 = c₀ := by
      have hset : MeasurableSet {p : BMGroup f₀ | ¬ w p.1 = c₀} :=
        (measurableSet_eq_fun (hw_meas.comp measurable_fst) measurable_const).compl
      rw [ae_iff, hbm, Measure.prod_apply hset]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hset)).mpr ?_
      filter_upwards [hc₀] with g₁ hg₁
      change μ₂ ((fun y ↦ (g₁, y)) ⁻¹' {p : BMGroup f₀ | ¬ w p.1 = c₀}) = 0
      simp [hg₁]
    filter_upwards [hu_eq_w, hc₀_prod] with p hp1 hp2
    exact hp1.trans hp2
  refine ⟨Real.tan c₀, ?_⟩
  filter_upwards [hu_c₀] with p hp
  rw [← hp, Real.tan_arctan]

end InvariantVectors

section NormalSubgroupTheorem

private lemma lintegral_ofReal_norm_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (f : Lp ℋ 2 μ) (s : Set α) {r : ℝ} (hr : ‖f‖ ≤ r) :
    ∫⁻ x in s, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ ENNReal.ofReal (r ^ 2) := by
  calc ∫⁻ x in s, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := setLIntegral_le_lintegral s _
    _ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp f).integrable_norm_pow (by norm_num)) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    _ = ENNReal.ofReal (‖f‖ ^ 2) := by
        congr 1; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun x ↦ (real_inner_self_eq_norm_sq _).symm)
    _ ≤ ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg f])

private lemma shapiro_contradiction {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀)) [Λ.FiniteIndex]
    {Q ℋ : Type} [Group Q] [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (q : Λ →* Q) (hq : Function.Surjective q) (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : Q → ℋ)
    (S : Finset Q) (hS_ne : S.Nonempty) (hb_coc : ∀ g h : Q, b (g * h) = b g + σ g (b h))
    (hb_lb : ∀ w : ℋ, 1 ≤ ∑ s ∈ S, ‖b s - (σ s w - w)‖ ^ 2)
    (hvan : ∀ (C : Set (BMGroup f₀)), IsCompact C → ∀ δ > 0,
      ∃ w : Lp ℋ 2 (bmQuotMeasure f₀ Λ),
        ∀ g ∈ C, ‖bmIndCoc Λ q b g - (bmIndRep Λ q σ g w - w)‖ < δ) : False := by
  let m := bmQuotMeasure f₀ Λ
  let ρ := bmIndRep Λ q σ
  let B := bmIndCoc Λ q b
  let q₀ : burgerMozesAmbient f₀ ⧸ Λ := QuotientGroup.mk 1
  let t₀ : burgerMozesAmbient f₀ := Quotient.out q₀
  let x_of : BMK f₀ → bmFundDom f₀ Λ := fun k ↦
    ⟨k.1 * bmEmbed f₀ t₀, (mem_bmFundDom_iff Λ).mpr ⟨q₀, k, rfl⟩⟩
  let P₀ : Set (bmFundDom f₀ Λ) :=
    Subtype.val ⁻¹' ((· * bmEmbed f₀ t₀) '' (BMK f₀ : Set (BMGroup f₀)))
  have hP₀_open : IsOpen P₀ :=
    ((Homeomorph.mulRight (bmEmbed f₀ t₀)).isOpenMap _ (isOpen_BMK f₀)).preimage
      continuous_subtype_val
  have hP₀_meas : MeasurableSet P₀ := hP₀_open.measurableSet
  choose γ_of hγ_of using hq
  let g_of : Q → BMGroup f₀ := fun s ↦ bmEmbed f₀ (t₀ * (γ_of s).1 * t₀⁻¹)
  let U_sub : Subgroup (BMGroup f₀) :=
    BMK f₀ ⊓ ⨅ s ∈ S, (BMK f₀).comap (MulAut.conj (g_of s)⁻¹).toMonoidHom
  have hU_open : IsOpen (U_sub : Set (BMGroup f₀)) := by
    have h1 : (U_sub : Set (BMGroup f₀)) = (BMK f₀ : Set (BMGroup f₀)) ∩
        ⋂ s ∈ S, (fun k : BMGroup f₀ ↦ (g_of s)⁻¹ * k * g_of s) ⁻¹'
          (BMK f₀ : Set (BMGroup f₀)) := by ext k; simp [U_sub]
    rw [h1]
    refine (isOpen_BMK f₀).inter (isOpen_biInter_finset fun s _ ↦ ?_)
    exact (isOpen_BMK f₀).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  let UP₀ : Set (bmFundDom f₀ Λ) :=
    Subtype.val ⁻¹' ((· * bmEmbed f₀ t₀) '' (U_sub : Set (BMGroup f₀)))
  have hUP₀_sub : UP₀ ⊆ P₀ := fun _ ⟨k, hk, hxk⟩ ↦ ⟨k, hk.1, hxk⟩
  have hUP₀_open : IsOpen UP₀ :=
    ((Homeomorph.mulRight (bmEmbed f₀ t₀)).isOpenMap _ hU_open).preimage continuous_subtype_val
  have hUP₀_meas : MeasurableSet UP₀ := hUP₀_open.measurableSet
  have hUP₀_pos : 0 < (m UP₀).toReal := by
    have hne_zero : m UP₀ ≠ 0 := by
      rw [bmQuotMeasure_apply Λ hUP₀_meas]
      refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (bmHaar_bmFundDom_ne_top Λ)) ?_
      have himg : Subtype.val '' UP₀ = (· * bmEmbed f₀ t₀) '' (U_sub : Set (BMGroup f₀)) := by
        ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun ⟨k, hk, h⟩ ↦ ⟨x_of ⟨k, hk.1⟩, ⟨k, hk, rfl⟩, h⟩⟩
      rw [himg]
      have hopen' : IsOpen ((· * bmEmbed f₀ t₀) '' (U_sub : Set (BMGroup f₀))) :=
        (Homeomorph.mulRight (bmEmbed f₀ t₀)).isOpenMap _ hU_open
      exact (hopen'.measure_pos (bmHaar f₀) ⟨1 * bmEmbed f₀ t₀, 1, U_sub.one_mem, rfl⟩).ne'
    exact ENNReal.toReal_pos hne_zero (measure_ne_top m UP₀)
  let C : Set (BMGroup f₀) := (BMK f₀ : Set (BMGroup f₀)) ∪ g_of '' (S : Set Q)
  have hC_comp : IsCompact C := (isCompact_BMK f₀).union (S.finite_toSet.image g_of).isCompact
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have h18S : (0 : ℝ) < 18 * (S.card : ℝ) := mul_pos (by norm_num) hS_pos
  let ε : ℝ := Real.sqrt ((m UP₀).toReal / (18 * (S.card : ℝ)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hUP₀_pos h18S)
  have hε_sq : 9 * (S.card : ℝ) * ε ^ 2 < (m UP₀).toReal := by
    rw [Real.sq_sqrt (div_pos hUP₀_pos h18S).le]
    have h9S : (9 * (S.card : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hS_pos.ne'
    have h2 : 9 * (S.card : ℝ) * ((m UP₀).toReal / (18 * (S.card : ℝ))) = (m UP₀).toReal / 2 := by
      rw [mul_div_assoc', show (18 : ℝ) * (S.card : ℝ) = (9 * (S.card : ℝ)) * 2 by ring,
        mul_div_mul_left _ _ h9S]
    linarith
  obtain ⟨w, hwC⟩ := hvan C hC_comp (ε / 2) (half_pos hε_pos)
  let w_rep : bmFundDom f₀ Λ → ℋ := (Lp.aestronglyMeasurable w).mk w
  have hw_sm : StronglyMeasurable w_rep := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk
  have hw_eq : w =ᵐ[m] w_rep := (Lp.aestronglyMeasurable w).ae_eq_mk
  have hBMK_act : ∀ (k₁ : BMGroup f₀), k₁ ∈ BMK f₀ → ∀ x ∈ P₀,
      k₁ • x ∈ P₀ ∧ bmC Λ k₁⁻¹ x = 1 := fun k₁ hk₁ x ⟨k, hk, hxk⟩ ↦ by
    have h1 : k₁ * x.1 = (x_of ⟨k₁ * k, (BMK f₀).mul_mem hk₁ hk⟩).1 * bmEmbed f₀ (1 : Λ).1 := by
      simp [x_of, ← hxk, mul_assoc]
    have h2 := eq_bmFundAction_and_bmCocycle Λ h1
    refine ⟨⟨k₁ * k, (BMK f₀).mul_mem hk₁ hk, congrArg Subtype.val h2.1⟩, ?_⟩
    dsimp [bmC]; rw [inv_inv]
    have h3 : k₁⁻¹ * (k₁ • x).1 = x.1 * bmEmbed f₀ (1 : Λ).1 := by
      have : (k₁ • x).1 = k₁ * x.1 := by
        rw [smul_bmFundDom_def, ← h2.1]; simp [x_of, ← hxk, mul_assoc]
      rw [this, inv_mul_cancel_left]; simp
    exact (eq_bmFundAction_and_bmCocycle Λ h3).2.symm
  have hBMK_bound : ∀ k₁ ∈ BMK f₀,
      ∫⁻ x in P₀, ENNReal.ofReal (‖w_rep (k₁ • x) - w_rep x‖ ^ 2) ∂m ≤
        ENNReal.ofReal ((ε / 2) ^ 2) := fun k₁ hk₁ ↦ by
    have hB0 : ∀ x ∈ P₀, b (q (bmC Λ k₁⁻¹ x)) = 0 := fun x hx ↦ by
      rw [(hBMK_act k₁ hk₁ x hx).2, map_one]
      have h := hb_coc 1 1; rw [mul_one, map_one] at h; exact add_eq_left.mp h.symm
    have hae : ∀ᵐ x ∂(m.restrict P₀),
        ENNReal.ofReal (‖w_rep (k₁ • x) - w_rep x‖ ^ 2) =
        ENNReal.ofReal (‖(B k₁⁻¹ - (ρ k₁⁻¹ w - w)) x‖ ^ 2) := by
      have hmp := (measurePreserving_smul k₁ m).quasiMeasurePreserving
      filter_upwards [ae_restrict_mem hP₀_meas,
        ae_restrict_of_ae (Lp.coeFn_sub (B k₁⁻¹) (ρ k₁⁻¹ w - w)),
        ae_restrict_of_ae (Lp.coeFn_sub (ρ k₁⁻¹ w) w),
        ae_restrict_of_ae (bmIndCoc_coeFn Λ q b k₁⁻¹),
        ae_restrict_of_ae (bmIndAct_coeFn Λ q σ k₁⁻¹ w),
        ae_restrict_of_ae hw_eq, ae_restrict_of_ae (hmp.ae hw_eq)]
        with x hxP hsub1 hsub2 hBc hact hw1 hw2
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
      change ENNReal.ofReal (‖w_rep (k₁ • x) - w_rep x‖ ^ 2) =
        ENNReal.ofReal (‖bmIndCoc Λ q b k₁⁻¹ x - (bmIndAct Λ q σ k₁⁻¹ w x - w x)‖ ^ 2)
      rw [hBc, hB0 x hxP, hact, (hBMK_act k₁ hk₁ x hxP).2, map_one, map_one, inv_inv, zero_sub,
        norm_neg, hw1, hw2]; rfl
    exact (lintegral_congr_ae hae).trans_le
      (lintegral_ofReal_norm_sq_le _ P₀ (hwC k₁⁻¹ (Or.inl ((BMK f₀).inv_mem hk₁))).le)
  let μK := (bmHaar f₀).restrict (BMK f₀ : Set (BMGroup f₀))
  have hμK_univ : μK Set.univ = 1 := by rw [Measure.restrict_apply_univ, bmHaar_BMK]
  have hmeas_F : Measurable (Function.uncurry fun (k₁ : BMGroup f₀) (x : bmFundDom f₀ Λ) ↦
      ENNReal.ofReal (‖w_rep (k₁ • x) - w_rep x‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((hw_sm.comp_measurable continuous_smul.measurable).sub
        (hw_sm.comp_measurable measurable_snd)).norm.measurable.pow_const 2)
  have hdouble : ∫⁻ k₁, ∫⁻ x in P₀, ENNReal.ofReal (‖w_rep (k₁ • x) - w_rep x‖ ^ 2) ∂m ∂μK ≤
      ENNReal.ofReal ((ε / 2) ^ 2) :=
    (lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem (isOpen_BMK f₀).measurableSet] with k₁ hk₁
      exact hBMK_bound k₁ hk₁)).trans_eq (by rw [lintegral_const, hμK_univ, mul_one])
  classical
  let x_of_full : BMGroup f₀ → bmFundDom f₀ Λ := fun k ↦
    if hk : k ∈ BMK f₀ then x_of ⟨k, hk⟩ else x_of 1
  have hx_full_meas : Measurable x_of_full := by
    have hx_cont : Continuous x_of :=
      Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    exact Measurable.dite (s := (BMK f₀ : Set (BMGroup f₀)))
      (f := fun k ↦ x_of k) (g := fun _ ↦ x_of 1) hx_cont.measurable measurable_const
      (isOpen_BMK f₀).measurableSet
  have hswap : ∫⁻ k', ∫⁻ x in P₀, ENNReal.ofReal (‖w_rep (x_of_full k') - w_rep x‖ ^ 2) ∂m ∂μK ≤
      ENNReal.ofReal ((ε / 2) ^ 2) := by
    have h1 := lintegral_lintegral_swap (μ := μK) (ν := m.restrict P₀) hmeas_F.aemeasurable
    have h2 : ∫⁻ x in P₀, ∫⁻ k₁, ENNReal.ofReal (‖w_rep (k₁ • x) - w_rep x‖ ^ 2) ∂μK ∂m =
        ∫⁻ x in P₀, ∫⁻ k', ENNReal.ofReal (‖w_rep (x_of_full k') - w_rep x‖ ^ 2) ∂μK ∂m := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hP₀_meas] with x ⟨k, hk, hxk⟩
      have hmul_eq : ∀ k₁ : BMGroup f₀, k₁ ∈ BMK f₀ → k₁ • x = x_of_full (k₁ * k) := fun k₁ hk₁ ↦ by
        have hk1k : k₁ * k ∈ BMK f₀ := (BMK f₀).mul_mem hk₁ hk
        have h1' : k₁ * x.1 = (x_of ⟨k₁ * k, hk1k⟩).1 * bmEmbed f₀ (1 : Λ).1 := by
          simp [x_of, ← hxk, mul_assoc]
        have h2' := (eq_bmFundAction_and_bmCocycle Λ h1').1.symm
        change bmFundAction Λ k₁ x = _
        rw [h2']; simp [x_of_full, hk1k]
      rw [MeasureTheory.lintegral_congr_ae
        (by filter_upwards [ae_restrict_mem (isOpen_BMK f₀).measurableSet] with k₁ hk₁
            rw [hmul_eq k₁ hk₁])]
      have hmp := measurePreserving_mul_right (bmHaar f₀) k
      have hset_eq : (· * k) ⁻¹' (BMK f₀ : Set (BMGroup f₀)) = (BMK f₀ : Set (BMGroup f₀)) := by
        ext y; exact ⟨fun h ↦ by simpa using (BMK f₀).mul_mem h ((BMK f₀).inv_mem hk),
          fun h ↦ (BMK f₀).mul_mem h hk⟩
      have hmp_K : MeasurePreserving (· * k) μK μK := by
        refine ⟨(continuous_mul_const k).measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply (continuous_mul_const k).measurable hs,
          Measure.restrict_apply ((continuous_mul_const k).measurable hs),
          Measure.restrict_apply hs]
        conv_lhs => rw [← hset_eq, ← Set.preimage_inter]
        exact hmp.measure_preimage (hs.inter (isOpen_BMK f₀).measurableSet).nullMeasurableSet
      exact hmp_K.lintegral_comp
        (ENNReal.continuous_ofReal.measurable.comp
          (((hw_sm.comp_measurable hx_full_meas).sub
            stronglyMeasurable_const).norm.measurable.pow_const 2))
    have hmeas_G : Measurable (Function.uncurry fun (k' : BMGroup f₀) (x : bmFundDom f₀ Λ) ↦
        ENNReal.ofReal (‖w_rep (x_of_full k') - w_rep x‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (((hw_sm.comp_measurable (hx_full_meas.comp measurable_fst)).sub
          (hw_sm.comp_measurable measurable_snd)).norm.measurable.pow_const 2)
    have h3 := lintegral_lintegral_swap (μ := μK) (ν := m.restrict P₀) hmeas_G.aemeasurable
    rw [h3, ← h2, ← h1]
    exact hdouble
  have hex_k' : ∃ k' : BMGroup f₀, k' ∈ BMK f₀ ∧
      ∫⁻ x in P₀, ENNReal.ofReal (‖w_rep (x_of_full k') - w_rep x‖ ^ 2) ∂m ≤
        ENNReal.ofReal (ε ^ 2) := by
    by_contra hall
    push Not at hall
    have hge : ENNReal.ofReal (ε ^ 2) ≤
        ∫⁻ k', ∫⁻ x in P₀, ENNReal.ofReal (‖w_rep (x_of_full k') - w_rep x‖ ^ 2) ∂m ∂μK :=
      (by rw [lintegral_const, hμK_univ, mul_one] : ENNReal.ofReal (ε ^ 2) = _).trans_le
        (lintegral_mono_ae (by
          filter_upwards [ae_restrict_mem (isOpen_BMK f₀).measurableSet] with k' hk'
          exact (hall k' hk').le))
    have hlt : ENNReal.ofReal ((ε / 2) ^ 2) < ENNReal.ofReal (ε ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε_pos)).mpr (by nlinarith)
    exact not_lt_of_ge (hge.trans hswap) hlt
  obtain ⟨k', -, hk'_bound⟩ := hex_k'
  let w₀ : ℋ := w_rep (x_of_full k')
  have hw₀_P₀ : ∫⁻ x in P₀, ENNReal.ofReal (‖w_rep x - w₀‖ ^ 2) ∂m ≤ ENNReal.ofReal (ε ^ 2) :=
    (lintegral_congr fun x ↦ by rw [norm_sub_rev]).trans_le hk'_bound
  have hs_bound : ∀ s ∈ S,
      m UP₀ * ENNReal.ofReal (‖b s - (σ s w₀ - w₀)‖ ^ 2) ≤ 9 * ENNReal.ofReal (ε ^ 2) := by
    intro s hsS
    have hact_s : ∀ y ∈ UP₀, (g_of s)⁻¹ • y ∈ P₀ ∧ bmC Λ (g_of s) y = γ_of s := by
      rintro y ⟨k, hkU, hyk⟩
      have hk_conj : (g_of s)⁻¹ * k * g_of s ∈ BMK f₀ :=
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hkU.2 s) hsS
      have hdecomp : (g_of s)⁻¹ * y.1 =
          (x_of ⟨(g_of s)⁻¹ * k * g_of s, hk_conj⟩).1 * bmEmbed f₀ (γ_of s)⁻¹.1 := by
        simp only [x_of, ← hyk, g_of, Subgroup.coe_inv, map_mul, map_inv]; group
      have huniq := eq_bmFundAction_and_bmCocycle Λ hdecomp
      refine ⟨⟨(g_of s)⁻¹ * k * g_of s, hk_conj, congrArg Subtype.val huniq.1⟩, ?_⟩
      have hcoc := bmCocycle_mul Λ (g_of s) (g_of s)⁻¹ y
      rw [mul_inv_cancel, bmCocycle_one, ← smul_bmFundDom_def, ← huniq.2] at hcoc
      dsimp [bmC]
      exact (eq_inv_of_mul_eq_one_left hcoc.symm).trans (inv_inv (γ_of s))
    have hpt_le : ∀ᵐ y ∂(m.restrict UP₀),
        ENNReal.ofReal (‖b s - (σ s w₀ - w₀)‖ ^ 2) ≤
          3 * ENNReal.ofReal (‖(B (g_of s) - (ρ (g_of s) w - w)) y‖ ^ 2) +
          3 * ENNReal.ofReal (‖w_rep ((g_of s)⁻¹ • y) - w₀‖ ^ 2) +
          3 * ENNReal.ofReal (‖w_rep y - w₀‖ ^ 2) := by
      have hmp := (measurePreserving_smul (g_of s)⁻¹ m).quasiMeasurePreserving
      filter_upwards [ae_restrict_mem hUP₀_meas,
        ae_restrict_of_ae (Lp.coeFn_sub (B (g_of s)) (ρ (g_of s) w - w)),
        ae_restrict_of_ae (Lp.coeFn_sub (ρ (g_of s) w) w),
        ae_restrict_of_ae (bmIndCoc_coeFn Λ q b (g_of s)),
        ae_restrict_of_ae (bmIndAct_coeFn Λ q σ (g_of s) w),
        ae_restrict_of_ae hw_eq, ae_restrict_of_ae (hmp.ae hw_eq)]
        with y hyU hsub1 hsub2 hBc hact hw1 hw2
      have hc := (hact_s y hyU).2
      have hid : b s - (σ s w₀ - w₀) =
          (B (g_of s) - (ρ (g_of s) w - w)) y +
            σ s (w_rep ((g_of s)⁻¹ • y) - w₀) - (w_rep y - w₀) := by
        rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
        change b s - (σ s w₀ - w₀) =
          bmIndCoc Λ q b (g_of s) y - (bmIndAct Λ q σ (g_of s) w y - w y) +
            σ s (w_rep ((g_of s)⁻¹ • y) - w₀) - (w_rep y - w₀)
        rw [hBc, hact, hc, hγ_of s, hw1, hw2, map_sub]; abel
      have htri : ‖b s - (σ s w₀ - w₀)‖ ≤
          ‖(B (g_of s) - (ρ (g_of s) w - w)) y‖ +
            ‖w_rep ((g_of s)⁻¹ • y) - w₀‖ + ‖w_rep y - w₀‖ := by
        rw [hid]
        have h1 := norm_sub_le ((B (g_of s) - (ρ (g_of s) w - w)) y +
          σ s (w_rep ((g_of s)⁻¹ • y) - w₀)) (w_rep y - w₀)
        have h2 := norm_add_le ((B (g_of s) - (ρ (g_of s) w - w)) y)
          (σ s (w_rep ((g_of s)⁻¹ • y) - w₀))
        rw [(σ s).norm_map] at h2; linarith
      have hsq : ‖b s - (σ s w₀ - w₀)‖ ^ 2 ≤
          3 * ‖(B (g_of s) - (ρ (g_of s) w - w)) y‖ ^ 2 +
          3 * ‖w_rep ((g_of s)⁻¹ • y) - w₀‖ ^ 2 +
          3 * ‖w_rep y - w₀‖ ^ 2 := by
        set a₁ := ‖(B (g_of s) - (ρ (g_of s) w - w)) y‖
        set a₂ := ‖w_rep ((g_of s)⁻¹ • y) - w₀‖
        set a₃ := ‖w_rep y - w₀‖
        nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₃), sq_nonneg (a₃ - a₁),
          norm_nonneg (b s - (σ s w₀ - w₀)), norm_nonneg ((B (g_of s) - (ρ (g_of s) w - w)) y),
          norm_nonneg (w_rep ((g_of s)⁻¹ • y) - w₀), norm_nonneg (w_rep y - w₀)]
      have h3nn : ∀ t : ℝ, 0 ≤ 3 * t ^ 2 := fun t ↦ mul_nonneg (by norm_num) (sq_nonneg t)
      have hof := ENNReal.ofReal_le_ofReal hsq
      rw [ENNReal.ofReal_add (add_nonneg (h3nn _) (h3nn _)) (h3nn _),
        ENNReal.ofReal_add (h3nn _) (h3nn _), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)] at hof
      simpa using hof
    have hI1 : ∫⁻ y in UP₀, ENNReal.ofReal (‖(B (g_of s) - (ρ (g_of s) w - w)) y‖ ^ 2) ∂m ≤
        ENNReal.ofReal (ε ^ 2) :=
      lintegral_ofReal_norm_sq_le _ UP₀ (by have := hwC (g_of s) (Or.inr ⟨s, hsS, rfl⟩); linarith)
    have hI2 : ∫⁻ y in UP₀, ENNReal.ofReal (‖w_rep ((g_of s)⁻¹ • y) - w₀‖ ^ 2) ∂m ≤
        ENNReal.ofReal (ε ^ 2) := by
      refine (lintegral_mono_set (t := ((g_of s)⁻¹ • ·) ⁻¹' P₀)
        fun y hy ↦ (hact_s y hy).1).trans ?_
      rw [(measurePreserving_smul (g_of s)⁻¹ m).setLIntegral_comp_preimage_emb
        (Homeomorph.smul (g_of s)⁻¹).measurableEmbedding
        (fun z ↦ ENNReal.ofReal (‖w_rep z - w₀‖ ^ 2)) P₀]
      exact hw₀_P₀
    have hI3 : ∫⁻ y in UP₀, ENNReal.ofReal (‖w_rep y - w₀‖ ^ 2) ∂m ≤ ENNReal.ofReal (ε ^ 2) :=
      (lintegral_mono_set hUP₀_sub).trans hw₀_P₀
    have hlin := lintegral_mono_ae hpt_le
    rw [lintegral_const, Measure.restrict_apply_univ, mul_comm] at hlin
    have hadd : ∫⁻ y in UP₀,
        (3 * ENNReal.ofReal (‖(B (g_of s) - (ρ (g_of s) w - w)) y‖ ^ 2) +
          3 * ENNReal.ofReal (‖w_rep ((g_of s)⁻¹ • y) - w₀‖ ^ 2) +
          3 * ENNReal.ofReal (‖w_rep y - w₀‖ ^ 2)) ∂m ≤
        9 * ENNReal.ofReal (ε ^ 2) := by
      have hm1 : AEMeasurable (fun y : bmFundDom f₀ Λ ↦
          3 * ENNReal.ofReal (‖(B (g_of s) - (ρ (g_of s) w - w)) y‖ ^ 2)) (m.restrict UP₀) :=
        ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (((Lp.aestronglyMeasurable _).norm.aemeasurable).pow_const 2)).const_mul 3).restrict
      have hm2 : AEMeasurable (fun y : bmFundDom f₀ Λ ↦
          3 * ENNReal.ofReal (‖w_rep ((g_of s)⁻¹ • y) - w₀‖ ^ 2)) (m.restrict UP₀) :=
        ((ENNReal.continuous_ofReal.measurable.comp
          (((hw_sm.comp_measurable (continuous_const_smul (g_of s)⁻¹).measurable).sub
            stronglyMeasurable_const).norm.measurable.pow_const 2)).const_mul 3).aemeasurable
      have hm12 : AEMeasurable (fun y : bmFundDom f₀ Λ ↦
          3 * ENNReal.ofReal (‖(B (g_of s) - (ρ (g_of s) w - w)) y‖ ^ 2) +
            3 * ENNReal.ofReal (‖w_rep ((g_of s)⁻¹ • y) - w₀‖ ^ 2)) (m.restrict UP₀) :=
        hm1.add hm2
      rw [lintegral_add_left' hm12, lintegral_add_left' hm1,
        lintegral_const_mul' 3 _ (by norm_num), lintegral_const_mul' 3 _ (by norm_num),
        lintegral_const_mul' 3 _ (by norm_num)]
      exact (add_le_add (add_le_add (mul_le_mul' le_rfl hI1) (mul_le_mul' le_rfl hI2))
        (mul_le_mul' le_rfl hI3)).trans_eq (by ring)
    exact hlin.trans hadd
  have hsum_le : m UP₀ * ENNReal.ofReal (∑ s ∈ S, ‖b s - (σ s w₀ - w₀)‖ ^ 2) ≤
      (S.card : ℝ≥0∞) * (9 * ENNReal.ofReal (ε ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    exact (Finset.sum_le_sum hs_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have h1_le : m UP₀ ≤ m UP₀ * ENNReal.ofReal (∑ s ∈ S, ‖b s - (σ s w₀ - w₀)‖ ^ 2) := by
    simpa using mul_le_mul' (le_refl (m UP₀)) (ENNReal.ofReal_le_ofReal (hb_lb w₀))
  have h9S_nn : 0 ≤ 9 * (S.card : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hcontr_enn : m UP₀ ≤ ENNReal.ofReal (9 * (S.card : ℝ) * ε ^ 2) := by
    have hR : (S.card : ℝ≥0∞) * (9 * ENNReal.ofReal (ε ^ 2)) =
        ENNReal.ofReal (9 * (S.card : ℝ) * ε ^ 2) := by
      rw [ENNReal.ofReal_mul h9S_nn, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]; ring
    exact (h1_le.trans hsum_le).trans_eq hR
  have hcontr : (m UP₀).toReal ≤ 9 * (S.card : ℝ) * ε ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcontr_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg h9S_nn (sq_nonneg _))] at this
  linarith

/-- **Shalom's Normal Subgroup Theorem for Burger--Mozes Lattices**: every nontrivial normal
subgroup `N ⊴ Λ` of a finite-index subgroup `Λ ≤ burgerMozesAmbient f₀` has finite index in `Λ`. -/
theorem normalSubgroupTheorem {f₀ : ℕ}
    (Λ : Subgroup (burgerMozesAmbient f₀)) [Λ.FiniteIndex]
    (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥) : N.FiniteIndex := by
  by_contra hnotfi
  have hQ_inf : Infinite (Λ ⧸ N) := not_finite_iff_infinite.mp fun hfin ↦
    hnotfi (@Subgroup.finiteIndex_of_finite_quotient Λ _ N hfin)
  let Q := Λ ⧸ N
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  have _ : Group.FG (burgerMozesAmbient f₀) := burgerMozesAmbient_fg f₀
  have _ : Group.FG Λ := Subgroup.fg_of_index_ne_zero Λ
  have _ : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
  let ι : Λ →* BMGroup f₀ := (bmEmbed f₀).comp Λ.subtype
  have _ : DiscreteTopology ι.range := discreteTopology_iff_isOpen_singleton_one.mpr (by
    rw [show ({1} : Set ι.range) = Subtype.val ⁻¹' (BMK f₀ : Set (BMGroup f₀)) from by
      ext ⟨_, γ, rfl⟩; simp only [Set.mem_singleton_iff, Set.mem_preimage, SetLike.mem_coe]
      exact ⟨fun h ↦ by have h' : ι γ = 1 := Subtype.ext_iff.mp h; rw [h']; exact (BMK f₀).one_mem,
        fun hg ↦ Subtype.ext (by
          change bmEmbed f₀ γ.1 = 1; rw [bmEmbed_eq_one_of_mem_BMK (γ := γ.1) hg, map_one])⟩]
    exact (isOpen_BMK f₀).preimage continuous_subtype_val)
  have _ : TauCeti.Amenable Q :=
    PaperLib.GroupTheory.AsymptoticRigidity.amenable_quotient_of_embed_normal_ne_bot
      card_BMA_ge (by have := card_BMB_ge f₀; omega) ι
      ((bmEmbed_injective f₀).comp Subtype.coe_injective) (isCompact_bmFundDom Λ)
      (fun g ↦ by obtain ⟨⟨⟨c, hc⟩, γ⟩, hg, -⟩ := bmFundDom_unique_decomp Λ g; exact ⟨c, hc, γ, hg⟩)
      (by rw [show ι.range.map (MonoidHom.fst _ _) = Λ.map (bmProj₁ f₀) from by
            ext x; refine ⟨fun ⟨_, ⟨γ, hγ⟩, hp⟩ ↦ ⟨γ.1, γ.2, ?_⟩, fun ⟨g, hg, hx⟩ ↦
              ⟨bmEmbed f₀ g, ⟨⟨g, hg⟩, rfl⟩, by rw [← hx]; exact bmEmbed_fst f₀ g⟩⟩
            rw [← hp, ← hγ]; exact (bmEmbed_fst f₀ γ.1).symm]
          exact bmProj₁_dense_of_finiteIndex f₀ Λ)
      (by rw [show ι.range.map (MonoidHom.snd _ _) = Λ.map (bmProj₂ f₀) from by
            ext x; refine ⟨fun ⟨_, ⟨γ, hγ⟩, hp⟩ ↦ ⟨γ.1, γ.2, ?_⟩, fun ⟨g, hg, hx⟩ ↦
              ⟨bmEmbed f₀ g, ⟨⟨g, hg⟩, rfl⟩, by rw [← hx]; exact bmEmbed_snd f₀ g⟩⟩
            rw [← hp, ← hγ]; exact (bmEmbed_snd f₀ γ.1).symm]
          exact bmProj₂_dense_of_finiteIndex f₀ Λ) N hN
  obtain ⟨ℋ, _, _, _, σ, b, S, hS_ne, hb_coc, hb_lb⟩ :=
    exists_nonvanishing_reducedCocycle_of_infinite_fg_amenable (Q := Q)
  let m := bmQuotMeasure f₀ Λ
  let K := Lp ℋ 2 m
  let q := QuotientGroup.mk' N
  let ρ := bmIndRep Λ q σ
  let B := bmIndCoc Λ q b
  let W_const : Submodule ℝ K :=
    { carrier := {f : K | ∃ v : ℋ, (∀ r : Q, σ r v = v) ∧ f = Lp.const 2 m v}
      zero_mem' := ⟨0, fun r ↦ map_zero (σ r), rfl⟩
      add_mem' := by
        rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
        exact ⟨v₁ + v₂, fun r ↦ by rw [map_add, hv₁, hv₂], (map_add (Lp.const 2 m) v₁ v₂).symm⟩
      smul_mem' := by
        rintro r _ ⟨v, hv, rfl⟩
        exact ⟨r • v, fun s ↦ by rw [map_smul, hv], rfl⟩ }
  have hρ_const : ∀ (g : BMGroup f₀) {u : K}, u ∈ W_const → ρ g u = u := by
    rintro g _ ⟨v, hv, rfl⟩
    refine Lp.ext ?_
    have hmp := (measurePreserving_smul g⁻¹ m).quasiMeasurePreserving
    filter_upwards [bmIndAct_coeFn Λ q σ g (Lp.const 2 m v), Lp.coeFn_const 2 m v,
      hmp.ae (Lp.coeFn_const 2 m v)] with x hact hc1 hc2
    change bmIndAct Λ q σ g (Lp.const 2 m v) x = _
    rw [hact, hc1, hc2, Function.const_apply, Function.const_apply, hv]
  let W : Submodule ℝ K := W_constᗮ
  have _ : CompleteSpace W := W_const.isClosed_orthogonal.completeSpace_coe
  have hρ_W : ∀ (g : BMGroup f₀) {f : K}, f ∈ W → ρ g f ∈ W := fun g f hf u hu ↦ by
    change ⟪u, ρ g f⟫ = 0
    rw [real_inner_comm, orth_inner_symm ρ g f u, hρ_const g⁻¹ hu, real_inner_comm]
    exact hf u hu
  have hB_W : ∀ g : BMGroup f₀, B g ∈ W := fun g u hu ↦ by
    change ⟪u, B g⟫ = 0
    let φ : BMGroup f₀ →* Multiplicative ℝ :=
      { toFun := fun h ↦ Multiplicative.ofAdd ⟪u, B h⟫
        map_one' := by
          have hb1 : b 1 = 0 := by
            have h := hb_coc 1 1; rw [mul_one, map_one] at h; exact add_eq_left.mp h.symm
          have hB1 : B 1 = 0 := Lp.ext (by
            filter_upwards [bmIndCoc_coeFn Λ q b 1, Lp.coeFn_zero ℋ 2 m] with x hx hz
            rw [hx, hz, Pi.zero_apply, bmC_one, map_one, hb1])
          simp [hB1]
        map_mul' := fun g₁ g₂ ↦ by
          change Multiplicative.ofAdd ⟪u, B (g₁ * g₂)⟫ =
            Multiplicative.ofAdd (⟪u, B g₁⟫ + ⟪u, B g₂⟫)
          congr 1
          change ⟪u, bmIndCoc Λ q b (g₁ * g₂)⟫ = ⟪u, B g₁⟫ + ⟪u, B g₂⟫
          rw [bmIndCoc_cocycle Λ q σ b hb_coc, inner_add_right]
          congr 1
          rw [real_inner_comm, orth_inner_symm ρ g₁ (B g₂) u, hρ_const g₁⁻¹ hu, real_inner_comm] }
    have hφ_cont : Continuous φ := by
      change Continuous (fun h : BMGroup f₀ ↦ ⟪u, bmIndCoc Λ q b h⟫)
      exact continuous_const.inner (continuous_bmIndCoc Λ q σ b hb_coc)
    let φ₁ : AltTreeGroup BMA →* Multiplicative ℝ :=
      φ.comp (MonoidHom.inl (AltTreeGroup BMA) (AltTreeGroup (BMB f₀)))
    let φ₂ : AltTreeGroup (BMB f₀) →* Multiplicative ℝ :=
      φ.comp (MonoidHom.inr (AltTreeGroup BMA) (AltTreeGroup (BMB f₀)))
    have h1 : φ₁ g.1 = 1 := continuous_hom_altTreeGroup_eq_one card_BMA_ge φ₁
      (hφ_cont.comp (continuous_id.prodMk continuous_const)) g.1
    have h2 : φ₂ g.2 = 1 :=
      continuous_hom_altTreeGroup_eq_one (by have := card_BMB_ge f₀; omega) φ₂
        (hφ_cont.comp (continuous_const.prodMk continuous_id)) g.2
    have hprod : g = (g.1, 1) * (1, g.2) := by ext <;> simp
    have hφg : φ g = 1 := by
      rw [hprod, map_mul]; change φ₁ g.1 * φ₂ g.2 = 1; rw [h1, h2, mul_one]
    exact congrArg Multiplicative.toAdd hφg
  let ρW : BMGroup f₀ →* (W ≃ₗᵢ[ℝ] W) :=
    { toFun := fun g ↦
        { toFun := fun f ↦ ⟨ρ g f.1, hρ_W g f.2⟩
          invFun := fun f ↦ ⟨ρ g⁻¹ f.1, hρ_W g⁻¹ f.2⟩
          left_inv := fun f ↦ Subtype.ext (by
            change (ρ g⁻¹ * ρ g) f.1 = f.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun f ↦ Subtype.ext (by
            change (ρ g * ρ g⁻¹) f.1 = f.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
          map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add (ρ g) f₁.1 f₂.1)
          map_smul' := fun r f ↦ Subtype.ext (map_smul (ρ g) r f.1)
          norm_map' := fun f ↦ (ρ g).norm_map f.1 }
      map_one' := LinearIsometryEquiv.ext fun f ↦
        Subtype.ext (congrArg (fun T : K ≃ₗᵢ[ℝ] K ↦ T f.1) (map_one ρ))
      map_mul' := fun g₁ g₂ ↦ LinearIsometryEquiv.ext fun f ↦
        Subtype.ext (congrArg (fun T : K ≃ₗᵢ[ℝ] K ↦ T f.1) (map_mul ρ g₁ g₂)) }
  let BW : BMGroup f₀ → W := fun g ↦ ⟨B g, hB_W g⟩
  have hρW_cont : ∀ f : W, Continuous (fun g : BMGroup f₀ ↦ ρW g f) := fun f ↦
    Continuous.subtype_mk (continuous_bmIndRep Λ q σ f.1) _
  have hBW_cont : Continuous BW :=
    Continuous.subtype_mk (continuous_bmIndCoc Λ q σ b hb_coc) _
  have hBW_coc : ∀ g₁ g₂ : BMGroup f₀, BW (g₁ * g₂) = BW g₁ + ρW g₁ (BW g₂) := fun g₁ g₂ ↦
    Subtype.ext (bmIndCoc_cocycle Λ q σ b hb_coc g₁ g₂)
  have hinv₁ : ∀ f : W, (∀ g₁ : AltTreeGroup BMA, ρW (g₁, 1) f = f) → f = 0 := fun f hf ↦ by
    obtain ⟨v₀, hv₀, hfv₀⟩ :=
      bmIndRep_inv₁_const Λ N hN σ f.1 (fun g₁ ↦ congrArg Subtype.val (hf g₁))
    exact Subtype.ext (inner_self_eq_zero.mp (f.2 f.1 ⟨v₀, hv₀, hfv₀⟩))
  have hinv₂ : ∀ f : W, (∀ g₂ : AltTreeGroup (BMB f₀), ρW (1, g₂) f = f) → f = 0 := fun f hf ↦ by
    obtain ⟨v₀, hv₀, hfv₀⟩ :=
      bmIndRep_inv₂_const Λ N hN σ f.1 (fun g₂ ↦ congrArg Subtype.val (hf g₂))
    exact Subtype.ext (inner_self_eq_zero.mp (f.2 f.1 ⟨v₀, hv₀, hfv₀⟩))
  exact shapiro_contradiction Λ q (QuotientGroup.mk'_surjective N) σ b S hS_ne hb_coc hb_lb
    fun C hC _ hδ ↦ by
      obtain ⟨wW, hwW⟩ := reducedCohomology_vanishing_prod (AltTreeGroup.ballStab BMA 0)
        (AltTreeGroup.isOpen_ballStab 0) AltTreeGroup.isCompact_ballStab_zero
        ρW hρW_cont hinv₁ hinv₂ BW hBW_cont hBW_coc C hC hδ
      exact ⟨wW.1, fun g hg ↦ hwW g hg⟩

end NormalSubgroupTheorem

end Group.BurgerMozes
