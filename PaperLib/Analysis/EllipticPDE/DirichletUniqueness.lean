module

public import PaperLib.Analysis.EllipticPDE.DirichletBootstrap

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Mollification
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Calderón–Zygmund `W^{2,p}` Dirichlet Uniqueness via Dyadic-Annuli ABP Maximum Principle

This module proves uniqueness for the homogeneous Dirichlet problem
`strongNonDivergenceOp a b c u = 0` with `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` on a bounded `C^{1,1}`
domain `Ω ⊆ ℝⁿ` when `c ≤ 0` almost everywhere:

1. Bootstrap `u` from `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` to `W^{2,n+1}(Ω) ∩ W^{1,n+1}_0(Ω)` via
   `exists_wkp2_bootstrap`, then drop to `W^{2,n}(Ω)`.
2. Construct a globally continuous representative `ū` vanishing on `Ωᶜ` via the supercritical
   Morrey embedding (`W1p.morreyRepresentative`) of the zero-extension `W1p0.extendByZeroL`.
3. Apply a dyadic-annuli Aleksandrov–Bakelman–Pucci (ABP) estimate on the positivity set
   `Ω⁺ = {x ∈ Ω | 0 < ū x}` with `δ = s / 2^K`: for every `K : ℕ`,
   `K * c₀ ≤ ∫_{Γ⁺} |det D²u| / (‖∇u‖ⁿ + δⁿ) ≤ ((max β 0) / (n λ))ⁿ * |Ω| < ∞`,
   contradicting `K → ∞` if `Ω⁺` is nonempty.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace Matrix Module
open scoped ENNReal NNReal Real RealInnerProductSpace Gradient Distributions

namespace TauCeti.PDE.DirichletW2p

/-! ### Continuous representative vanishing outside `Ω` for supercritical `W^{1,q}_0(Ω)` -/

section MorreyZeroTrace

private lemma continuous_eq_zero_of_ae_zero_on_open {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : Continuous g) (hae : ∀ᵐ x ∂μ, x ∈ U → g x = 0) {x₀ : E}
    (hx₀ : x₀ ∈ U) : g x₀ = 0 := by
  by_contra hne
  have hopen : IsOpen (U ∩ {x | g x ≠ 0}) := hU.inter (isOpen_ne_fun hg continuous_const)
  have hpos : 0 < μ (U ∩ {x | g x ≠ 0}) := hopen.measure_pos μ ⟨x₀, hx₀, hne⟩
  have hzero : μ (U ∩ {x | g x ≠ 0}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx ⟨hxU, hxg⟩
    exact hxg (hx hxU)
  exact hpos.ne' hzero

private lemma clm_map_sub {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (v w : X) :
    T (v - w) = T v - T w :=
  map_sub T v w

private lemma nnnorm_tendsto_zero_of_sub_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {seq : ℕ → X} {w : X} (hlim : Tendsto seq atTop (nhds w))
    {f : ℕ → Y} {C : ℝ} (hle : ∀ k, ‖f k‖ ≤ C * ‖w - seq k‖) :
    Tendsto (fun k ↦ ‖f k‖₊) atTop (nhds 0) := by
  have hsub : Tendsto (fun k ↦ w - seq k) atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := w)).sub hlim
  have h0 : Tendsto (fun k ↦ ‖w - seq k‖) atTop (nhds 0) := by
    simpa only [norm_zero] using hsub.norm
  have hC0 : Tendsto (fun k ↦ C * ‖w - seq k‖) atTop (nhds 0) := by
    simpa only [mul_zero] using h0.const_mul C
  have hnorm : Tendsto (fun k ↦ ‖f k‖) atTop (nhds 0) :=
    squeeze_zero (fun k ↦ norm_nonneg _) hle hC0
  exact NNReal.tendsto_coe.1 (by simpa only [coe_nnNorm, NNReal.coe_zero] using hnorm)

private lemma morreyRepresentative_sub_apply {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : (Module.finrank ℝ E : ℝ≥0) < q) (u v : W1p mu ⊤ (q : ℝ≥0∞)) (z : E) :
    W1p.morreyRepresentative (u - v) hq z =
      W1p.morreyRepresentative u hq z - W1p.morreyRepresentative v hq z := by
  have h1 : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, W1p.morreyRepresentative_add hq u ((-1 : ℝ) • v),
    W1p.morreyRepresentative_smul hq (-1 : ℝ) v]
  simp [sub_eq_add_neg]

/-- Every `u ∈ W^{1,q}_0(Ω)` on a bounded open set `Ω ⊆ E` with `q > dim E` admits a globally
continuous representative `ū : E → ℝ` agreeing a.e. with `W1p.value u` on `Ω` and vanishing
identically on `Ωᶜ`. -/
private lemma exists_continuous_zero_compl_of_w1p0 {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : (Module.finrank ℝ E : ℝ≥0) < q) {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Omega : Opens E} (hΩb : Bornology.IsBounded (Omega : Set E))
    {u : W1p mu Omega (q : ℝ≥0∞)} (hu0 : u ∈ w1p0Submodule mu Omega (q : ℝ≥0∞)) :
    ∃ ū : E → ℝ,
      Continuous ū ∧
      (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] ū ∧
      ∀ z, z ∉ (Omega : Set E) → ū z = 0 := by
  let ext : W1p0 mu Omega (q : ℝ≥0∞) →L[ℝ] W1p mu ⊤ (q : ℝ≥0∞) :=
    (w1p0Submodule mu ⊤ (q : ℝ≥0∞)).toSubmodule.subtypeL.comp (W1p0.extendByZeroL le_top)
  let rep : W1p0 mu Omega (q : ℝ≥0∞) → E → ℝ :=
    fun v ↦ W1p.morreyRepresentative (ext v) hq
  obtain ⟨R, hR⟩ := hΩb.isCompact_closure.isBounded.subset_closedBall (0 : E)
  let x₀ : E := ((max R 0 + 1) / ‖v₀‖) • v₀
  have hx₀_out : x₀ ∈ (closure (Omega : Set E))ᶜ := by
    intro hmem
    have hle : ‖x₀‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
    have hnorm : ‖x₀‖ = max R 0 + 1 := by
      dsimp only [x₀]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv₀_pos.ne']
    linarith [le_max_left R 0]
  have hrep_x₀ : ∀ v : W1p0 mu Omega (q : ℝ≥0∞), rep v x₀ = 0 := fun v ↦ by
    refine continuous_eq_zero_of_ae_zero_on_open (μ := mu) isClosed_closure.isOpen_compl
      (W1p.continuous_morreyRepresentative (ext v) hq) ?_ hx₀_out
    filter_upwards [W1p.value_ae_eq_morreyRepresentative (ext v) hq,
      W1p0.value_extendByZeroL_ae_eq_zero_compl v] with x h1 h2 hx
    rw [← h1]
    exact h2 (fun hxΩ ↦ hx (subset_closure hxΩ))
  have hrep_sub : ∀ v w : W1p0 mu Omega (q : ℝ≥0∞), ∀ z,
      rep (v - w) z = rep v z - rep w z := fun v w z ↦ by
    dsimp only [rep]
    rw [clm_map_sub ext v w]
    exact morreyRepresentative_sub_apply hq (ext v) (ext w) z
  have hrep_zero_compl : ∀ z, z ∉ (Omega : Set E) → rep ⟨u, hu0⟩ z = 0 := fun z hz ↦ by
    let S : Set (W1p mu Omega (q : ℝ≥0∞)) :=
      {w | ∃ hw : w ∈ w1p0Submodule mu Omega (q : ℝ≥0∞), rep ⟨w, hw⟩ z = 0}
    suffices huS : u ∈ S by
      obtain ⟨_, hval⟩ := huS
      exact hval
    have htest : ∀ phi : 𝓓(Omega, ℝ), W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi ∈ S :=
      fun phi ↦ by
        refine ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule phi, ?_⟩
        let vφ : W1p0 mu Omega (q : ℝ≥0∞) :=
          ⟨W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi,
            W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
        have hae_phi : rep vφ =ᵐ[mu] (phi : E → ℝ) := by
          have hval_ext : (W1p.value (ext vφ) : E → ℝ) =ᵐ[mu]
              (Omega : Set E).indicator
                (W1p.value (W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi) : E → ℝ) := by
            change (W1p.value (W1p0.extendByZeroL le_top vφ : W1p mu ⊤ (q : ℝ≥0∞)) : E → ℝ)
              =ᵐ[mu] _
            rw [W1p0.value_extendByZeroL]
            simpa only [Opens.coe_top, Measure.restrict_univ] using
              coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
                (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤))
                (W1p.value (W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi))
          filter_upwards [(W1p.value_ae_eq_morreyRepresentative (ext vφ) hq).symm,
            hval_ext,
            (ae_restrict_iff' Omega.isOpen.measurableSet).1
              (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega)
                (p := (q : ℝ≥0∞)) phi)] with x h1 h2 h3
          dsimp only [rep]
          rw [h1, h2]
          by_cases hxΩ : x ∈ (Omega : Set E)
          · rw [indicator_of_mem hxΩ, h3 hxΩ]
          · rw [indicator_of_notMem hxΩ]
            exact (image_eq_zero_of_notMem_tsupport (fun hx ↦ hxΩ (phi.tsupport_subset hx))).symm
        have heq_phi : rep vφ = (phi : E → ℝ) :=
          (Continuous.ae_eq_iff_eq mu
            (W1p.continuous_morreyRepresentative (ext vφ) hq) phi.contDiff.continuous).1 hae_phi
        rw [show rep ⟨W1p.ofTestFunctionₗ mu Omega (q : ℝ≥0∞) phi, _⟩ z = rep vφ z from rfl,
          heq_phi]
        exact image_eq_zero_of_notMem_tsupport (fun hx ↦ hz (phi.tsupport_subset hx))
    have hcl : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro seq w hseq hlim
      have hw0 : w ∈ w1p0Submodule mu Omega (q : ℝ≥0∞) :=
        (w1p0Submodule mu Omega (q : ℝ≥0∞)).isClosed.mem_of_tendsto hlim
          (Filter.Eventually.of_forall fun k ↦ (hseq k).1)
      refine ⟨hw0, ?_⟩
      let w0 : W1p0 mu Omega (q : ℝ≥0∞) := ⟨w, hw0⟩
      let seq0 : ℕ → W1p0 mu Omega (q : ℝ≥0∞) := fun k ↦ ⟨seq k, (hseq k).1⟩
      have hsub_tend :
          Tendsto (fun k ↦ ‖W1p.gradient (ext (w0 - seq0 k))‖₊) atTop (nhds 0) :=
        nnnorm_tendsto_zero_of_sub_le hlim (C := ‖ext‖) fun k ↦
          (W1p.norm_gradient_le _).trans (ext.le_opNorm (w0 - seq0 k))
      let α : ℝ≥0 := 1 - (Module.finrank ℝ E : ℝ≥0) / q
      have hα_ne : edist z x₀ ^ (α : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (NNReal.coe_nonneg _) (edist_ne_top z x₀)
      let C_M : ℝ≥0 := Real.toNNReal (2 ^ (Module.finrank ℝ E + 1) /
          (Module.finrank ℝ E * mu.real (ball 0 1)) *
          (Module.finrank ℝ E * mu.real (ball 0 1) * (q - 1) /
            (q - Module.finrank ℝ E)) ^ (1 - 1 / (q : ℝ)) *
          2 ^ (1 - Module.finrank ℝ E / (q : ℝ)))
      have hholder_le : ∀ k, edist (rep w0 z) 0 ≤
          ((C_M : ℝ≥0∞) * (‖W1p.gradient (ext (w0 - seq0 k))‖₊ : ℝ≥0∞)) *
            edist z x₀ ^ (α : ℝ) := fun k ↦ by
        have hk0 : rep (seq0 k) z = 0 := (hseq k).2
        have hdiff_z : rep (w0 - seq0 k) z = rep w0 z := by rw [hrep_sub, hk0, sub_zero]
        have hdiff_x₀ : rep (w0 - seq0 k) x₀ = 0 := hrep_x₀ (w0 - seq0 k)
        have hh := W1p.holderWith_morreyRepresentative (ext (w0 - seq0 k)) hq z x₀
        rw [show W1p.morreyRepresentative (ext (w0 - seq0 k)) hq z = rep w0 z from hdiff_z,
          show W1p.morreyRepresentative (ext (w0 - seq0 k)) hq x₀ = 0 from hdiff_x₀] at hh
        simpa only [ENNReal.coe_mul] using hh
      have hrhs_tend : Tendsto (fun k ↦
          ((C_M : ℝ≥0∞) * (‖W1p.gradient (ext (w0 - seq0 k))‖₊ : ℝ≥0∞)) *
            edist z x₀ ^ (α : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k ↦ (‖W1p.gradient (ext (w0 - seq0 k))‖₊ : ℝ≥0∞))
            atTop (nhds 0) := ENNReal.tendsto_coe.2 hsub_tend
        have h2 := ENNReal.Tendsto.const_mul (a := (C_M : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
        have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hα_ne)
        simpa only [mul_zero, zero_mul] using h3
      have hed0 : edist (rep w0 z) 0 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tend
        fun k ↦ hholder_le k
      exact edist_eq_zero.1 (le_antisymm hed0 zero_le)
    exact w1p0Submodule_subset_of_isClosed hcl htest hu0
  refine ⟨rep ⟨u, hu0⟩, W1p.continuous_morreyRepresentative _ hq, ?_, hrep_zero_compl⟩
  have hres := coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) (W1p.value u)
  have hval : (W1p.value (ext ⟨u, hu0⟩) : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value u := by
    change (W1p.value (W1p0.extendByZeroL le_top ⟨u, hu0⟩ : W1p mu ⊤ (q : ℝ≥0∞)) : E → ℝ)
      =ᵐ[mu.restrict Omega] W1p.value u
    rw [W1p0.value_extendByZeroL]
    exact hres
  exact hval.symm.trans (ae_restrict_of_ae (W1p.value_ae_eq_morreyRepresentative _ hq))

end MorreyZeroTrace

/-! ### Dyadic-annuli Aleksandrov–Bakelman–Pucci estimate -/

section DyadicABP

/-- **`C²` dyadic-annuli ABP estimate.** Let `v` be `C²` on `E` (dimension `d ≥ 1`), `U ⊆ E`
bounded open with `v ≤ m'` on `frontier U`, `x ∈ U`, `0 < s ≤ (v x - m') / diam U`, and `K : ℕ`.
Setting `δ = s / 2 ^ K`, dissecting `ball 0 s` into `K` disjoint dyadic annuli yields
`K * c₀ ≤ ∫_{Γ⁺(v, U)} |det D²v(y)| / (‖∇v(y)‖^d + δ^d) ∂μ`,
where `c₀ = ((1 - 2⁻ᵈ) / 2) * μ (ball 0 1)` is independent of `K`, `s`, and `v`. -/
private lemma dyadic_annuli_abp_c2 {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hUb : Bornology.IsBounded U) (hUo : IsOpen U)
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) {m' s : ℝ} {x : E}
    (hm' : ∀ z ∈ frontier U, v z ≤ m') (hx : x ∈ U)
    (hs0 : 0 < s) (hs : s ≤ (v x - m') / diam U) (K : ℕ) :
    (K : ℝ≥0∞) *
        (ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ Module.finrank ℝ E) / 2) * μ (ball 0 1)) ≤
      ∫⁻ y in upperContactSet v U,
        ENNReal.ofReal (|(hessianOperator v y).det| /
          (‖∇ v y‖ ^ Module.finrank ℝ E +
            (s / (2 : ℝ) ^ K) ^ Module.finrank ℝ E)) ∂μ := by
  let d : ℕ := Module.finrank ℝ E
  let δ : ℝ := s / (2 : ℝ) ^ K
  have hδ0 : 0 < δ := div_pos hs0 (by positivity)
  let r : Fin K → ℝ := fun k ↦ s / (2 : ℝ) ^ (k : ℕ)
  let r' : Fin K → ℝ := fun k ↦ s / (2 : ℝ) ^ ((k : ℕ) + 1)
  have hr_pos : ∀ k : Fin K, 0 < r k := fun k ↦ div_pos hs0 (by positivity)
  have hr'_pos : ∀ k : Fin K, 0 < r' k := fun k ↦ div_pos hs0 (by positivity)
  have hr'_eq : ∀ k : Fin K, r' k = r k / 2 := fun k ↦ by
    dsimp only [r, r']; rw [pow_succ, div_mul_eq_div_div]
  let A : Fin K → Set E := fun k ↦ ball 0 (r k) \ ball 0 (r' k)
  let S : Fin K → Set E := fun k ↦ upperContactSet v U ∩ (∇ v) ⁻¹' A k
  have hΓ_meas : MeasurableSet (upperContactSet v U) :=
    measurableSet_upperContactSet hUo (hv.contDiffOn.of_le one_le_two)
  have hA_meas : ∀ k : Fin K, MeasurableSet (A k) := fun _ ↦
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hgrad_meas : Measurable (∇ v) :=
    ((hv.continuous_fderiv two_ne_zero).comp continuous_id |>
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp ·)).measurable
  have hS_meas : ∀ k : Fin K, MeasurableSet (S k) := fun k ↦
    hΓ_meas.inter (hgrad_meas (hA_meas k))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k j hkj
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    refine Disjoint.preimage (∇ v) ?_
    rw [Set.disjoint_left]
    intro p hpk hpj
    have hlt_or : (k : ℕ) < (j : ℕ) ∨ (j : ℕ) < (k : ℕ) :=
      lt_or_gt_of_ne (Fin.val_ne_of_ne hkj)
    rcases hlt_or with hlt | hlt
    · have hle : r j ≤ r' k := by
        dsimp only [r, r']
        exact div_le_div_of_nonneg_left hs0.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt))
      have h1 : r' k ≤ ‖p‖ := by simpa [mem_ball_zero_iff] using hpk.2
      have h2 : ‖p‖ < r j := by simpa [mem_ball_zero_iff] using hpj.1
      linarith
    · have hle : r k ≤ r' j := by
        dsimp only [r, r']
        exact div_le_div_of_nonneg_left hs0.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt))
      have h1 : r' j ≤ ‖p‖ := by simpa [mem_ball_zero_iff] using hpj.2
      have h2 : ‖p‖ < r k := by simpa [mem_ball_zero_iff] using hpk.1
      linarith
  have hball_sub : ball 0 s ⊆ ∇ v '' upperContactSet v U :=
    (ball_subset_ball hs).trans (ball_subset_image_gradient_upperContactSet hUb hUo
      hv.continuous.continuousOn (hv.differentiable two_ne_zero).differentiableOn hm' hx)
  have hstep : ∀ k : Fin K,
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ d) / 2) * μ (ball 0 1) ≤
        ∫⁻ y in S k, ENNReal.ofReal (|(hessianOperator v y).det| /
          (‖∇ v y‖ ^ d + δ ^ d)) ∂μ := fun k ↦ by
    have hA_sub : A k ⊆ ∇ v '' S k := by
      intro p hp
      have hp_s : p ∈ ball 0 s := by
        have hle : r k ≤ s := div_le_self hs0.le (one_le_pow₀ (by norm_num))
        exact ball_subset_ball hle hp.1
      obtain ⟨y, hyΓ, hy_eq⟩ := hball_sub hp_s
      exact ⟨y, ⟨hyΓ, by rwa [mem_preimage, hy_eq]⟩, hy_eq⟩
    have hmeas_Ak : μ (A k) =
        ENNReal.ofReal (r k ^ d * (1 - (2⁻¹ : ℝ) ^ d)) * μ (ball 0 1) := by
      have hsub : ball (0 : E) (r' k) ⊆ ball 0 (r k) :=
        ball_subset_ball (by rw [hr'_eq k]; linarith [hr_pos k])
      rw [measure_sdiff hsub isOpen_ball.nullMeasurableSet isBounded_ball.measure_lt_top.ne,
        Measure.addHaar_ball_of_pos μ 0 (hr_pos k), Measure.addHaar_ball_of_pos μ 0 (hr'_pos k),
        ← ENNReal.sub_mul (fun _ _ ↦ isBounded_ball.measure_lt_top.ne)]
      congr 1
      rw [← ENNReal.ofReal_sub _ (pow_nonneg (hr'_pos k).le d), hr'_eq k, div_eq_mul_inv, mul_pow]
      congr 1
      ring
    have harea : μ (A k) ≤ ∫⁻ y in S k, ENNReal.ofReal |(hessianOperator v y).det| ∂μ :=
      (measure_mono hA_sub).trans
        (addHaar_image_le_lintegral_abs_det_fderiv μ (hS_meas k) fun y hy ↦
          (hv.contDiffAt (x := y)).hasFDerivAt_gradient.hasFDerivWithinAt)
    have hmul := mul_le_mul_of_nonneg_left harea
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r k ^ d)⁻¹)
    rw [hmeas_Ak, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (by have := hr_pos k; positivity))] at hmul
    have hlhs : (2 * r k ^ d)⁻¹ * (r k ^ d * (1 - (2⁻¹ : ℝ) ^ d)) = (1 - (2⁻¹ : ℝ) ^ d) / 2 := by
      have hne : r k ^ d ≠ 0 := pow_ne_zero d (hr_pos k).ne'
      field_simp [hne]
    rw [hlhs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul
    refine hmul.trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem (hS_meas k)] with y hy
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by have := hr_pos k; positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgrad_lt : ‖∇ v y‖ < r k := by simpa [mem_ball_zero_iff] using hy.2.1
    have hδ_le : δ ≤ r k := by
      dsimp only [δ, r]
      exact div_le_div_of_nonneg_left hs0.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) k.isLt.le)
    have hden_pos : 0 < ‖∇ v y‖ ^ d + δ ^ d := by positivity
    have hden_le : ‖∇ v y‖ ^ d + δ ^ d ≤ 2 * r k ^ d := by
      have h1 : ‖∇ v y‖ ^ d ≤ r k ^ d := pow_le_pow_left₀ (norm_nonneg _) hgrad_lt.le d
      have h2 : δ ^ d ≤ r k ^ d := pow_le_pow_left₀ hδ0.le hδ_le d
      linarith
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
  calc (K : ℝ≥0∞) * (ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ d) / 2) * μ (ball 0 1))
      = ∑ _k : Fin K, ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ d) / 2) * μ (ball 0 1) := by
          simp
    _ ≤ ∑ k : Fin K, ∫⁻ y in S k, ENNReal.ofReal (|(hessianOperator v y).det| /
          (‖∇ v y‖ ^ d + δ ^ d)) ∂μ := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ∫⁻ y in ⋃ k : Fin K, S k, ENNReal.ofReal (|(hessianOperator v y).det| /
          (‖∇ v y‖ ^ d + δ ^ d)) ∂μ := by
          rw [lintegral_iUnion hS_meas hS_disj, tsum_fintype]
    _ ≤ ∫⁻ y in upperContactSet v U, ENNReal.ofReal (|(hessianOperator v y).det| /
          (‖∇ v y‖ ^ d + δ ^ d)) ∂μ :=
          lintegral_mono_set (iUnion_subset fun _ ↦ inter_subset_left)

/-- Pointwise limsup bound for the dyadic-annuli ABP integrand under simultaneous a.e.
convergence of gradients and Hessians. -/
private lemma limsup_dyadic_integrand_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} {y : E} {M δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ z ∈ Ω, |u z| ≤ M)
    {U : ℕ → Set E} (hUo : ∀ k, IsOpen (U k)) (hUΩ : ∀ k, U k ⊆ Ω)
    (hUball : ∀ z ∈ Ω, ∃ r > 0, ∀ᶠ k in atTop, closedBall z r ⊆ U k)
    {v : ℕ → E → ℝ} (hv : ∀ k, ContDiff ℝ 2 (v k))
    (hvu : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ U k, |v k z - u z| ≤ ε)
    {G : E → E} {H : E → E →L[ℝ] E}
    (hG : y ∈ Ω → Tendsto (fun k ↦ ∇ (v k) y) atTop (nhds (G y)))
    (hH : y ∈ Ω → Tendsto (fun k ↦ hessianOperator (v k) y) atTop (nhds (H y))) :
    limsup (fun k ↦ (upperContactSet (v k) (U k)).indicator
      (fun y ↦ ENNReal.ofReal (|(hessianOperator (v k) y).det| /
        (‖∇ (v k) y‖ ^ Module.finrank ℝ E + δ ^ Module.finrank ℝ E))) y) atTop ≤
    (upperContactSet u Ω ∩ {y | (-H y).IsPositive}).indicator
      (fun y ↦ ENNReal.ofReal (|(H y).det| /
        (‖G y‖ ^ Module.finrank ℝ E + δ ^ Module.finrank ℝ E))) y := by
  by_cases hfreq : ∃ᶠ k in atTop, y ∈ upperContactSet (v k) (U k)
  · obtain ⟨k₀, hk₀⟩ := hfreq.exists
    have hyΩ : y ∈ Ω := hUΩ k₀ (upperContactSet_subset hk₀)
    obtain ⟨r, hr, hball⟩ := hUball y hyΩ
    have hconv : ∀ z ∈ Ω, Tendsto (fun k ↦ v k z) atTop (nhds (u z)) := fun z hz ↦ by
      obtain ⟨s, hs, hsb⟩ := hUball z hz
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [hsb, hvu (ε / 2) (half_pos hε)] with k hk hk'
      rw [Real.dist_eq]
      exact (hk' z (hk (mem_closedBall_self hs.le))).trans_lt (half_lt_self hε)
    have hyΓ := mem_upperContactSet_of_frequently (M := M + 1) hr
      (hball.mono fun k hk ↦ ball_subset_closedBall.trans hk)
      (fun z hz ↦ (hUball z hz).elim fun s ⟨hs, hsb⟩ ↦
        hsb.mono fun k hk ↦ hk (mem_closedBall_self hs.le))
      ((hvu 1 one_pos).mono fun k hk z hz ↦ by
        have h1 := abs_le.1 (hk z hz)
        have h2 := abs_le.1 (hu z (hUΩ k hz))
        exact abs_le.2 ⟨by linarith, by linarith⟩)
      hconv hyΩ hfreq
    have hHy := hH (upperContactSet_subset hyΓ)
    have hGy := hG (upperContactSet_subset hyΓ)
    have hHN : H y ∈ {T : E →L[ℝ] E | (-T).IsPositive} :=
      ((ContinuousLinearMapWOT.isClosed_setOf_isPositive.preimage
        ContinuousLinearMapWOT.continuous_ofCLM).preimage
        continuous_neg).mem_of_frequently_of_tendsto
        (hfreq.mono fun k hk ↦ isPositive_neg_hessianOperator_of_mem_upperContactSet (hUo k)
          (hv k).contDiffOn hk) hHy
    rw [indicator_of_mem (mem_inter hyΓ hHN)]
    refine (limsup_le_limsup (Eventually.of_forall fun k ↦ indicator_le_self _ _ y)).trans
      (le_of_eq ?_)
    have hnum : Tendsto (fun k ↦ |(hessianOperator (v k) y).det|) atTop (nhds |(H y).det|) :=
      ((continuous_abs.comp ContinuousLinearMap.continuous_det).tendsto _).comp hHy
    have hden : Tendsto (fun k ↦ ‖∇ (v k) y‖ ^ Module.finrank ℝ E + δ ^ Module.finrank ℝ E)
        atTop (nhds (‖G y‖ ^ Module.finrank ℝ E + δ ^ Module.finrank ℝ E)) :=
      ((continuous_norm.pow _).tendsto _).comp hGy |>.add tendsto_const_nhds
    have hden_ne : ‖G y‖ ^ Module.finrank ℝ E + δ ^ Module.finrank ℝ E ≠ 0 := by positivity
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hnum.div hden hden_ne)).limsup_eq
  · rw [not_frequently] at hfreq
    refine (limsup_le_limsup (hfreq.mono fun k hk ↦ ?_)).trans (limsup_const_bot.trans_le bot_le)
    rw [indicator_of_notMem hk]
    exact le_rfl

/-- **Strong `W^{2,n}` dyadic-annuli ABP estimate.** Let `Ω ⊆ E` be bounded open (`dim E = d ≥ 1`),
`u ∈ W^{2,d}(Ω)` with continuous representative `ū` on `closure Ω` satisfying `ū ≤ m` on
`frontier Ω`, `x ∈ Ω` with `m < ū x`, and `K : ℕ`. Setting `s = (ū x - m) / (2 * diam Ω)` and
`δ = s / 2^K`, we have
`K * (((1 - 2⁻ᵈ) / 2) * μ (ball 0 1)) ≤ ∫_{Γ⁺(ū, Ω)} 1_{-D²u ≥ 0} |det D²u| / (‖∇u‖^d + δ^d)`. -/
private lemma dyadic_annuli_abp_w2n {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hΩb : Bornology.IsBounded (Ω : Set E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = Module.finrank ℝ E)
    (u : Wkp μ Ω p 2) {ū : E → ℝ} (hcont : ContinuousOn ū (closure (Ω : Set E)))
    (hū : (Wkp.value 2 u : E → ℝ) =ᵐ[μ.restrict Ω] ū)
    {m : ℝ} (hm : ∀ z ∈ frontier (Ω : Set E), ū z ≤ m)
    {x : E} (hx : x ∈ (Ω : Set E)) (hux : m < ū x) (K : ℕ) :
    let d := Module.finrank ℝ E
    let s := (ū x - m) / (2 * diam (Ω : Set E))
    let δ := s / (2 : ℝ) ^ K
    (K : ℝ≥0∞) * (ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ d) / 2) * μ (ball 0 1)) ≤
      ∫⁻ y in upperContactSet ū Ω,
        {y | (-(Wkp.iteratedGradient 1 u y : E →L[ℝ] E)).IsPositive}.indicator
          (fun y ↦ ENNReal.ofReal (|(Wkp.iteratedGradient 1 u y : E →L[ℝ] E).det| /
            (‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ ^ d + δ ^ d))) y ∂μ := by
  subst hp
  have hn1 : 1 ≤ Module.finrank ℝ E := by
    exact_mod_cast (Fact.out : 1 ≤ (Module.finrank ℝ E : ℝ≥0∞))
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < diam (Ω : Set E) :=
    diam_pos (infinite_of_mem_nhds x (Ω.isOpen.mem_nhds hx)).nontrivial hΩb
  let s : ℝ := (ū x - m) / (2 * diam (Ω : Set E))
  have hs0 : 0 < s := div_pos (sub_pos.2 hux) (by positivity)
  let δ : ℝ := s / (2 : ℝ) ^ K
  have hδ0 : 0 < δ := div_pos hs0 (by positivity)
  -- Interior exhaustion `U k = {η k < dist(·, Ωᶜ)}` and mollifiers `v k`.
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hη : ∀ k, 0 < η k := fun _ ↦ Nat.one_div_pos_of_nat
  have hη0 : Tendsto η atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U : ℕ → Set E := fun k ↦ {y | η k < infDist y (Ω : Set E)ᶜ}
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨η k / 4, η k / 2, by have := hη k; positivity, by have := hη k; linarith⟩
  have hφ0 : Tendsto (fun k ↦ (φ k).rOut) atTop (nhds 0) := by
    simpa [φ] using hη0.div_const 2
  let v : ℕ → E → ℝ := fun k ↦ Wkp.smoothField (φ k) (Wkp.value 2 u)
  have hv : ∀ k, ContDiff ℝ 2 (v k) := fun k ↦
    contDiff_infty.1 (Wkp.contDiff_smoothField (φ k) (Wkp.value 2 u)) 2
  have hball : ∀ k {y : E}, η k ≤ infDist y (Ω : Set E)ᶜ → closedBall y (φ k).rOut ⊆ Ω :=
    fun k y hy ↦
      (closedBall_subset_ball ((half_lt_self (hη k)).trans_le hy)).trans ball_infDist_compl_subset
  have hUo : ∀ k, IsOpen (U k) := fun _ ↦ isOpen_lt continuous_const (continuous_infDist_pt _)
  have hUΩ : ∀ k, U k ⊆ Ω := fun k y hy ↦
    ball_infDist_compl_subset (mem_ball_self ((hη k).trans hy))
  have hUball : ∀ z ∈ (Ω : Set E), ∃ r > 0, ∀ᶠ k in atTop, closedBall z r ⊆ U k := fun z hz ↦
    Ω.isOpen.exists_eventually_closedBall_subset_setOf_lt_infDist
      (nonempty_of_mem hΩb.compl) hη0 hz
  have hclose : ∀ ε > 0, ∀ᶠ k in atTop, ∀ y, closedBall y (φ k).rOut ⊆ Ω → |v k y - ū y| ≤ ε := by
    intro ε hε
    obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hΩb.isCompact_closure.uniformContinuousOn_of_continuous hcont) ε hε
    filter_upwards [hφ0.eventually (gt_mem_nhds hρ)] with k hk y hy
    have hyΩ : y ∈ (Ω : Set E) := hy (mem_closedBall_self (φ k).rOut_pos.le)
    rw [← Real.dist_eq]
    exact Wkp.dist_smoothField_le (φ k) hū (ball_subset_closedBall.trans hy) fun z hz ↦
      (h z (subset_closure (hy (ball_subset_closedBall hz))) y (subset_closure hyΩ)
        (hz.trans hk)).le
  have hvu : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ U k, |v k z - ū z| ≤ ε := fun ε hε ↦
    (hclose ε hε).mono fun k hk y hy ↦ hk y (hball k hy.le)
  have hvm : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ frontier (U k), v k z ≤ m + ε := by
    intro ε hε
    obtain ⟨r₀, hr₀, hdm⟩ := Ω.isOpen.exists_pos_forall_lt_add_of_infDist_lt hΩb
      (nonempty_of_mem hΩb.compl) hcont hm (half_pos hε)
    filter_upwards [hη0.eventually (gt_mem_nhds hr₀), hclose (ε / 2) (half_pos hε)] with k hk hk'
      z hz
    have hz' : η k = infDist z (Ω : Set E)ᶜ :=
      frontier_lt_subset_eq continuous_const (continuous_infDist_pt _) hz
    have := hdm z (hball k hz'.le (mem_closedBall_self (φ k).rOut_pos.le)) (hz' ▸ hk)
    linarith [(abs_le.1 (hk' z (hball k hz'.le))).2]
  -- `L^d` convergence of Hessians and gradients on `U k`.
  have hH_tend : Tendsto (fun k ↦ ∫⁻ y in U k,
      ‖hessianOperator (v k) y - Wkp.iteratedGradient 1 u y‖ₑ ^ d ∂μ) atTop (nhds 0) := by
    have h := (ENNReal.continuous_pow d).tendsto 0 |>.comp
      (Wkp.tendsto_eLpNorm_smoothField_sub (ENNReal.natCast_ne_top _) hφ0
        (Wkp.iteratedGradient 1 u))
    rw [zero_pow (Nat.one_le_iff_ne_zero.1 hn1)] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun k ↦ ?_
    rw [Function.comp_apply, ← lintegral_enorm_pow_eq_eLpNorm_pow (Nat.one_le_iff_ne_zero.1 hn1)
      ((Wkp.contDiff_smoothField _ _).continuous.aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable _))]
    refine (setLIntegral_congr_fun (hUo k).measurableSet fun y hy ↦ ?_).trans_le
      (lintegral_mono_set (hUΩ k))
    rw [← fderiv_gradient,
      Wkp.fderiv_gradient_smoothField_value u (φ k) (hball k hy.le),
      Pi.sub_apply]
  have hG_tend : Tendsto (fun k ↦ ∫⁻ y in U k,
      ‖∇ (v k) y - Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ₑ ^ d ∂μ) atTop (nhds 0) := by
    have h := (ENNReal.continuous_pow d).tendsto 0 |>.comp
      (Wkp.tendsto_eLpNorm_smoothField_sub (ENNReal.natCast_ne_top _) hφ0
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)))
    rw [zero_pow (Nat.one_le_iff_ne_zero.1 hn1)] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun k ↦ ?_
    rw [Function.comp_apply, ← lintegral_enorm_pow_eq_eLpNorm_pow (Nat.one_le_iff_ne_zero.1 hn1)
      ((Wkp.contDiff_smoothField _ _).continuous.aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable _))]
    refine (setLIntegral_congr_fun (hUo k).measurableSet fun y hy ↦ ?_).trans_le
      (lintegral_mono_set (hUΩ k))
    dsimp only [v]
    rw [Wkp.value_succ 1 u, Wkp.gradient_smoothField (Wkp.lowerOrder 1 u) (φ k) y (hball k hy.le),
      Pi.sub_apply]
  have hH_fin : ∫⁻ y in (Ω : Set E), ‖Wkp.iteratedGradient 1 u y‖ₑ ^ d ∂μ ≠ ⊤ := by
    rw [lintegral_enorm_pow_eq_eLpNorm_pow (Nat.one_le_iff_ne_zero.1 hn1)
      (Lp.aestronglyMeasurable _)]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_lt_top _).ne
  have hG_fin : ∫⁻ y in (Ω : Set E),
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ₑ ^ d ∂μ ≠ ⊤ := by
    rw [lintegral_enorm_pow_eq_eLpNorm_pow (Nat.one_le_iff_ne_zero.1 hn1)
      (Lp.aestronglyMeasurable _)]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_lt_top _).ne
  have hH_meas : ∀ k, Measurable (hessianOperator (v k)) := fun k ↦ by
    simpa only [funext (fderiv_gradient (v k))] using measurable_fderiv ℝ (∇ (v k))
  have hG_meas : ∀ k, Measurable (∇ (v k)) := fun k ↦
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hv k).continuous_fderiv two_ne_zero)).measurable
  -- First subsequence: a.e. Hessian convergence + integrable majorant `G_maj`.
  obtain ⟨ψ₁, hψ₁, ⟨G_maj, hG_maj_fin, hG_maj⟩, hH_ae⟩ :=
    exists_strictMono_enorm_pow_le_and_ae_tendsto_of_tendsto_lintegral
      (Nat.one_le_iff_ne_zero.1 hn1) Ω.isOpen.measurableSet (fun k ↦ (hUo k).measurableSet) hUΩ
      (fun z hz ↦ (hUball z hz).elim fun r ⟨hr, hrb⟩ ↦
        hrb.mono fun k hk ↦ hk (mem_closedBall_self hr.le))
      (fun k ↦ (hH_meas k).aestronglyMeasurable) (Lp.aestronglyMeasurable _) hH_fin hH_tend
  -- Second subsequence: a.e. gradient convergence along `ψ = ψ₁ ∘ ψ₂`.
  obtain ⟨ψ₂, hψ₂, -, hG_ae⟩ :=
    exists_strictMono_enorm_pow_le_and_ae_tendsto_of_tendsto_lintegral
      (Nat.one_le_iff_ne_zero.1 hn1) Ω.isOpen.measurableSet
      (fun j ↦ (hUo (ψ₁ j)).measurableSet) (fun j ↦ hUΩ (ψ₁ j))
      (fun z hz ↦ (hUball z hz).elim fun r ⟨hr, hrb⟩ ↦
        (hψ₁.tendsto_atTop.eventually hrb).mono fun j hj ↦ hj (mem_closedBall_self hr.le))
      (fun j ↦ (hG_meas (ψ₁ j)).aestronglyMeasurable) (Lp.aestronglyMeasurable _) hG_fin
      (hG_tend.comp hψ₁.tendsto_atTop)
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψt : Tendsto ψ atTop atTop := hψ₁.tendsto_atTop.comp hψ₂.tendsto_atTop
  -- Dominated integrands `g j` and reverse Fatou.
  let Γ : ℕ → Set E := fun j ↦ upperContactSet (v (ψ j)) (U (ψ j))
  let g : ℕ → E → ℝ≥0∞ := fun j ↦ (Γ j).indicator fun y ↦
    ENNReal.ofReal (|(hessianOperator (v (ψ j)) y).det| /
      (‖∇ (v (ψ j)) y‖ ^ d + δ ^ d))
  have hΓ : ∀ j, MeasurableSet (Γ j) := fun j ↦
    measurableSet_upperContactSet (hUo _) ((hv _).contDiffOn.of_le one_le_two)
  have hg : ∀ j, Measurable (g j) := fun j ↦
    (ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
        (hH_meas _))).div
        (((continuous_norm.pow d).measurable.comp (hG_meas _)).add measurable_const))).indicator
      (hΓ j)
  let M_maj : E → ℝ≥0∞ := fun y ↦ (ENNReal.ofReal (δ ^ d))⁻¹ * G_maj y
  have hM_fin : ∫⁻ y, M_maj y ∂μ ≠ ⊤ := by
    have hinv_ne : (ENNReal.ofReal (δ ^ d))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (pow_pos hδ0 d)).ne'
    dsimp only [M_maj]
    rw [lintegral_const_mul' _ _ hinv_ne]
    exact ENNReal.mul_ne_top hinv_ne hG_maj_fin
  have hg_le : ∀ j y, g j y ≤ M_maj y := fun j y ↦ by
    dsimp only [g, M_maj]
    by_cases hy : y ∈ Γ j
    · rw [indicator_of_mem hy]
      have h1 : |(hessianOperator (v (ψ j)) y).det| / (‖∇ (v (ψ j)) y‖ ^ d + δ ^ d) ≤
          (δ ^ d)⁻¹ * |(hessianOperator (v (ψ j)) y).det| := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ0 d)
          (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) d))
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hδ0.le d)),
        ENNReal.ofReal_inv_of_pos (pow_pos hδ0 d)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans ?_ (hG_maj (ψ₂ j) y (upperContactSet_subset hy))
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hessianOperator (v (ψ j)) y).abs_det_le_opNorm_pow
    · rw [indicator_of_notMem hy]
      exact zero_le
  obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hcont
  have hlim : ∀ᵐ y ∂μ, limsup (fun j ↦ g j y) atTop ≤
      (upperContactSet ū Ω ∩
        {y | (-(Wkp.iteratedGradient 1 u y : E →L[ℝ] E)).IsPositive}).indicator
        (fun y ↦ ENNReal.ofReal (|(Wkp.iteratedGradient 1 u y : E →L[ℝ] E).det| /
          (‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y‖ ^ d + δ ^ d))) y := by
    filter_upwards [hH_ae, hG_ae] with y hyH hyG
    exact limsup_dyadic_integrand_le hδ0
      (fun z hz ↦ Real.norm_eq_abs (ū z) ▸ hM z (subset_closure hz))
      (fun _ ↦ hUo _) (fun _ ↦ hUΩ _)
      (fun z hz ↦ (hUball z hz).imp fun r ⟨hr, h⟩ ↦ ⟨hr, hψt.eventually h⟩)
      (fun _ ↦ hv _) (fun ε hε ↦ hψt.eventually (hvu ε hε))
      hyG (fun hyΩ ↦ (hyH hyΩ).comp hψ₂.tendsto_atTop)
  -- For sufficiently large `j`, `s ≤ (v (ψ j) x - (m + ε)) / diam (U (ψ j))`.
  let ε : ℝ := (ū x - m) / 4
  have hε : 0 < ε := div_pos (sub_pos.2 hux) (by norm_num)
  obtain ⟨rx, hrx, hxball⟩ := hUball x hx
  have hev : ∀ᶠ j in atTop,
      (K : ℝ≥0∞) * (ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ d) / 2) * μ (ball 0 1)) ≤
        ∫⁻ y, g j y ∂μ := by
    filter_upwards [hψt.eventually hxball, hψt.eventually (hvu ε hε),
      hψt.eventually (hvm ε hε)] with j hj hju hjm
    have hxU : x ∈ U (ψ j) := hj (mem_closedBall_self hrx.le)
    have hdU : 0 < diam (U (ψ j)) :=
      diam_pos (infinite_of_mem_nhds x ((hUo _).mem_nhds hxU)).nontrivial (hΩb.subset (hUΩ _))
    have hs_le : s ≤ (v (ψ j) x - (m + ε)) / diam (U (ψ j)) := by
      have h1 : ū x - m - 2 * ε = (ū x - m) / 2 := by dsimp only [ε]; ring
      have h2 : ū x - m - 2 * ε ≤ v (ψ j) x - (m + ε) := by
        linarith [(abs_le.1 (hju x hxU)).1]
      calc s = (ū x - m - 2 * ε) / diam (Ω : Set E) := by
              dsimp only [s]; rw [h1, div_div, mul_comm]
        _ ≤ (ū x - m - 2 * ε) / diam (U (ψ j)) :=
              div_le_div_of_nonneg_left (by linarith [h1]) hdU (diam_mono (hUΩ _) hΩb)
        _ ≤ (v (ψ j) x - (m + ε)) / diam (U (ψ j)) :=
              div_le_div_of_nonneg_right h2 hdU.le
    rw [lintegral_indicator (hΓ j)]
    exact dyadic_annuli_abp_c2 μ (hΩb.subset (hUΩ _)) (hUo _) (hv _) hjm hxU hs0 hs_le K
  calc (K : ℝ≥0∞) * (ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ d) / 2) * μ (ball 0 1))
      ≤ limsup (fun j ↦ ∫⁻ y, g j y ∂μ) atTop := le_limsup_of_frequently_le hev.frequently
    _ ≤ ∫⁻ y, limsup (fun j ↦ g j y) atTop ∂μ :=
        limsup_lintegral_le M_maj hg (fun j ↦ ae_of_all _ (hg_le j)) hM_fin
    _ ≤ _ := (lintegral_mono_ae hlim).trans (by
        rw [← indicator_indicator]
        exact lintegral_indicator_le _ _)

end DyadicABP

/-! ### Global `W^{2,p}` Dirichlet uniqueness -/

section Uniqueness

/-- Symmetrization of `a x` preserves `UniformlyEllipticOn`. -/
private lemma symmetrize_uniformlyEllipticOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn Ω a lam Lam) :
    UniformlyEllipticOn Ω (fun x ↦ (2⁻¹ : ℝ) • (a x + (a x)ᵀ)) lam Lam := by
  rw [uniformlyEllipticOn_iff]
  refine ⟨ha.pos, ha.le, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hT :
        dotProduct ξ.ofLp ((a x)ᵀ.mulVec ξ.ofLp) = dotProduct ξ.ofLp ((a x).mulVec ξ.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hq : ((2⁻¹ : ℝ) • (a x + (a x)ᵀ)).toQuadraticForm' ξ = (a x).toQuadraticForm' ξ := by
      simp only [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_smul, dotProduct_add, hT, smul_eq_mul]
      ring
    rw [hq]
    exact ha.lower_bound hx ξ
  · have hT :
        dotProduct η.ofLp ((a x)ᵀ.mulVec ξ.ofLp) = dotProduct ξ.ofLp ((a x).mulVec η.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hval : dotProduct η.ofLp (((2⁻¹ : ℝ) • (a x + (a x)ᵀ)).mulVec ξ.ofLp) =
        2⁻¹ * (dotProduct η.ofLp ((a x).mulVec ξ.ofLp) +
          dotProduct ξ.ofLp ((a x).mulVec η.ofLp)) := by
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hT,
        smul_eq_mul]
    rw [hval, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have h1 := ha.upper_bound hx η ξ
    have h2 := ha.upper_bound hx ξ η
    have htri := abs_add_le (dotProduct η.ofLp ((a x).mulVec ξ.ofLp))
      (dotProduct ξ.ofLp ((a x).mulVec η.ofLp))
    linarith [mul_comm ‖η‖ ‖ξ‖]

private lemma inner_eq_of_neg_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : (-T).IsPositive)
    (u v : E) : ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
  have h1 : ⟪(-T) u, v⟫_ℝ = ⟪u, (-T) v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right (-T), hT.isSelfAdjoint.adjoint_eq]
  simp only [neg_apply, inner_neg_left, inner_neg_right, neg_inj] at h1
  exact h1

/-- One-sided nonpositivity: if `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `L u = 0` a.e. with `c ≤ 0`
a.e. on a bounded `C^{1,1}` domain `Ω`, then its continuous representative satisfies `ū ≤ 0` on
`Ω`. -/
private lemma continuous_rep_nonpos_of_pde_zero {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), c x ≤ 0)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] 0) :
    ∃ ū : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous ū ∧
      (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega] ū ∧
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ū x ≤ 0 := by
  let Qnn : ℝ≥0 := (n : ℝ≥0) + 1
  have hQ_gt1 : 1 < (Qnn : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    have : (0 : ℝ≥0) < (n : ℝ≥0) := Nat.cast_pos.2 hn
    exact lt_add_of_pos_left 1 this
  let _ : Fact (1 ≤ (Qnn : ℝ≥0∞)) := Fact.mk hQ_gt1.le
  obtain ⟨vQ, hvQ0, hvQ_val⟩ := exists_wkp2_bootstrap hn hp hp_top hQ_gt1 ENNReal.coe_ne_top
    hΩ ha_cont ha_ell hb hbβ hc hcγ (MemLp.zero (p := (Qnn : ℝ≥0∞))) u hu0 hPDE
  have hQ_gt_n : (n : ℝ≥0) < Qnn := lt_add_of_pos_right (n : ℝ≥0) zero_lt_one
  have hv₀_ne : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ≠ 0 := by simp
  obtain ⟨ū, hū_cont, hū_valQ, hū_compl⟩ := exists_continuous_zero_compl_of_w1p0
    (by simpa only [finrank_euclideanSpace_fin] using hQ_gt_n) hv₀_ne hΩ.isBounded hvQ0
  have hū_val : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega] ū :=
    hvQ_val.symm.trans ((Wkp.value_firstOrder 1 vQ).symm ▸ hū_valQ)
  refine ⟨ū, hū_cont, hū_val, fun x hx ↦ ?_⟩
  by_contra hpos
  push Not at hpos
  -- Drop `vQ` to `W^{2,n}(Ω)` and restrict to `Ω⁺ = {z ∈ Ω | 0 < ū z}`.
  have hn_le_Q : (n : ℝ≥0∞) ≤ (Qnn : ℝ≥0∞) := by
    exact_mod_cast hQ_gt_n.le
  have h1_le_n : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  let _ : Fact (1 ≤ (n : ℝ≥0∞)) := Fact.mk h1_le_n
  obtain ⟨vn, hvn_val, -⟩ := exists_wkp2_of_le_of_isBounded hΩ.isBounded hn_le_Q vQ
  have hvn_u : (Wkp.value 2 vn : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
      Wkp.value 2 u := hvn_val.trans hvQ_val
  have hvn_PDE : strongNonDivergenceOp a b c vn =ᵐ[volume.restrict (Omega : Set _)] 0 := by
    obtain ⟨hgr, hhe⟩ := wkp2_ae_eq_of_value_ae_eq hvn_u
    filter_upwards [hvn_u, hgr, hhe, hPDE] with z h1 h2 h3 h4
    rw [strongNonDivergenceOp_apply, ← h4, strongNonDivergenceOp_apply, h1, h2, h3]
  let Ωpos : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Omega : Set _) ∩ {z | 0 < ū z}, Omega.isOpen.inter (isOpen_lt continuous_const hū_cont)⟩
  have hΩpos_le : Ωpos ≤ Omega := fun _ hz ↦ hz.1
  have hΩpos_b : Bornology.IsBounded (Ωpos : Set (EuclideanSpace ℝ (Fin n))) :=
    hΩ.isBounded.subset hΩpos_le
  have hfr : ∀ z ∈ frontier (Ωpos : Set (EuclideanSpace ℝ (Fin n))), ū z ≤ 0 := fun z hz ↦ by
    have hz_not : z ∉ (Ωpos : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← Ωpos.isOpen.interior_eq]
      exact hz.2
    by_cases hzΩ : z ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · by_contra hgt
      push Not at hgt
      exact hz_not ⟨hzΩ, hgt⟩
    · rw [hū_compl z hzΩ]
  let u_pos : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ωpos (n : ℝ≥0∞) 2 :=
    Wkp.restrictL hΩpos_le 2 vn
  have hu_pos_val : (Wkp.value 2 u_pos : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ωpos] ū :=
    (Wkp.value_restrictL_ae hΩpos_le 2 vn).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩpos_le)
        (hvn_u.trans hū_val))
  have ha_sym_ell := symmetrize_uniformlyEllipticOn ha_ell
  let a_sym : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun z ↦ (2⁻¹ : ℝ) • (a z + (a z)ᵀ)
  have ha_symm : ∀ z, (a_sym z).IsSymm := fun z ↦ by
    dsimp only [a_sym]
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  have hpos_bound : ∀ K : ℕ,
      (K : ℝ≥0∞) * (ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ n) / 2) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
      ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) *
        volume (Omega : Set (EuclideanSpace ℝ (Fin n))) := fun K ↦ by
    have habp := dyadic_annuli_abp_w2n hΩpos_b (by rw [finrank_euclideanSpace_fin]) u_pos
      hū_cont.continuousOn hu_pos_val hfr ⟨hx, hpos⟩ hpos K
    rw [finrank_euclideanSpace_fin] at habp
    refine habp.trans ?_
    let s : ℝ := (ū x - 0) / (2 * diam (Ωpos : Set (EuclideanSpace ℝ (Fin n))))
    let δ : ℝ := s / (2 : ℝ) ^ K
    have hd_pos : 0 < diam (Ωpos : Set (EuclideanSpace ℝ (Fin n))) := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ωpos.isOpen x ⟨hx, hpos⟩
      let y : EuclideanSpace ℝ (Fin n) := x + (r / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
      have hdist : dist y x = r / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity)]
      have hy : y ∈ (Ωpos : Set (EuclideanSpace ℝ (Fin n))) := hball (by simp [mem_ball, hdist, hr])
      have hyx : y ≠ x := fun h ↦ by linarith [h ▸ hdist, dist_self x]
      exact diam_pos ⟨y, hy, x, ⟨hx, hpos⟩, hyx⟩ hΩpos_b
    have hδ0 : 0 < δ := div_pos (div_pos (by linarith) (by positivity)) (by positivity)
    have hsub_Ω : upperContactSet ū (Ωpos : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (Ωpos : Set (EuclideanSpace ℝ (Fin n))) := fun _ hy ↦ upperContactSet_subset hy
    have hlo : Wkp.lowerOrder 1 u_pos = Wkp.restrictL hΩpos_le 1 (Wkp.lowerOrder 1 vn) :=
      Wkp.lowerOrder_restrictL hΩpos_le 1 vn
    have hle_const : ∀ᵐ y ∂volume.restrict (upperContactSet ū Ωpos),
        {y | (-(Wkp.iteratedGradient 1 u_pos y :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).IsPositive}.indicator
          (fun y ↦ ENNReal.ofReal (|(Wkp.iteratedGradient 1 u_pos y :
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| /
            (‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖ ^ n + δ ^ n))) y ≤
        ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) := by
      have hae_pos : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
          (∀ᵐ y ∂volume.restrict (Ωpos : Set (EuclideanSpace ℝ (Fin n))), P y) →
            ∀ᵐ y ∂volume.restrict (upperContactSet ū (Ωpos : Set _)), P y :=
        fun hP ↦ ae_restrict_of_ae_restrict_of_subset hsub_Ω hP
      have hae_Ω : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
          (∀ᵐ y ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), P y) →
            ∀ᵐ y ∂volume.restrict (upperContactSet ū (Ωpos : Set _)), P y :=
        fun hP ↦ ae_restrict_of_ae_restrict_of_subset (hsub_Ω.trans hΩpos_le) hP
      filter_upwards [hae_Ω hvn_PDE, hae_Ω hbβ, hae_Ω hc_nonpos,
        hae_pos (Wkp.value_restrictL_ae hΩpos_le 2 vn),
        hae_pos (Wkp.iteratedGradient_restrictL_ae hΩpos_le 0 (Wkp.lowerOrder 1 vn)),
        hae_pos (Wkp.iteratedGradient_restrictL_ae hΩpos_le 1 vn),
        hae_pos hu_pos_val,
        hae_pos (ae_restrict_mem Ωpos.isOpen.measurableSet)] with
        y hpy hby hcy hv_eq hg_eq hh_eq hū_eq hy_pos
      let T := Wkp.iteratedGradient 1 u_pos y
      by_cases hT : (-T).IsPositive
      · rw [indicator_of_mem hT]
        refine ENNReal.ofReal_le_ofReal ?_
        have hTsymm : ∀ i j : Fin n, T (EuclideanSpace.single j 1) i =
            ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := fun i j ↦ by
          have h1 := inner_eq_of_neg_isPositive hT
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          rw [EuclideanSpace.inner_single_left] at h1
          simpa using h1.symm
        have hsum_sym : ∑ i : Fin n, ∑ j : Fin n, a_sym y i j * T (EuclideanSpace.single j 1) i =
            ∑ i : Fin n, ∑ j : Fin n,
              a y i j * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
          have hswap : ∑ i : Fin n, ∑ j : Fin n,
              a y j i * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
              ∑ i : Fin n, ∑ j : Fin n,
                a y i j * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hcomm : ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ =
                ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
              rw [inner_eq_of_neg_isPositive hT, real_inner_comm]
            rw [hcomm]
          dsimp only [a_sym]
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
            hTsymm, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hswap]
          ring
        have hpde_y : ∑ i : Fin n, ∑ j : Fin n,
            a_sym y i j * T (EuclideanSpace.single j 1) i +
            ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y⟫_ℝ + c y * ū y = 0 := by
          rw [hsum_sym]
          have h0 : strongNonDivergenceOp a b c vn y = 0 := hpy
          rw [strongNonDivergenceOp_apply] at h0
          rw [← hv_eq, hū_eq] at h0
          rw [hlo, hg_eq, show T = Wkp.iteratedGradient 1 vn y from hh_eq]
          exact h0
        have hcu : c y * ū y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcy hy_pos.2.le
        have hgrad_in : -(max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖) ≤
            ∑ i : Fin n, ∑ j : Fin n, a_sym y i j * T (EuclideanSpace.single j 1) i := by
          have hcs := abs_real_inner_le_norm (b y)
            (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y)
          have hbb : ‖b y‖ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖ ≤
              max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖ :=
            mul_le_mul_of_nonneg_right (hby.trans (le_max_left _ _)) (norm_nonneg _)
          linarith [(abs_le.1 hcs).2]
        have hT_lm : (-(T.toLinearMap)).IsPositive := by
          rw [← ContinuousLinearMap.toLinearMap_neg]
          exact hT.toLinearMap
        have hdet_le := abs_det_le_negPart_div_card_pow_div_det hT_lm
          (ha_sym_ell.posDef hy_pos.1 (ha_symm y)) hgrad_in
        have hneg_eq : (-(max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖))⁻ =
            max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖ := by
          rw [negPart_neg, posPart_eq_self.2 (by positivity)]
        rw [hneg_eq, Fintype.card_fin] at hdet_le
        have hdet_pos : lam ^ n ≤ (a_sym y).det := by
          simpa only [Fintype.card_fin] using ha_sym_ell.pow_card_le_det hy_pos.1 (ha_symm y)
        have hlam_pow : 0 < lam ^ n := pow_pos ha_ell.pos n
        have hdet_T : |(T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ≤
            (max β 0 / ((n : ℝ) * lam)) ^ n *
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖ ^ n := by
          have h1 : ((max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖) /
              (n : ℝ)) ^ n / (a_sym y).det ≤
              ((max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖) /
                (n : ℝ)) ^ n / lam ^ n :=
            div_le_div_of_nonneg_left (by positivity) hlam_pow hdet_pos
          have h2 : ((max β 0 * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖) /
              (n : ℝ)) ^ n / lam ^ n =
              (max β 0 / ((n : ℝ) * lam)) ^ n *
                ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖ ^ n := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
            have hlam0 : lam ≠ 0 := ha_ell.pos.ne'
            rw [← div_pow, ← mul_pow]
            congr 1
            field_simp [hn0, hlam0]
          exact hdet_le.trans (h1.trans_eq h2)
        have hden_pos : 0 < ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_pos) y‖ ^ n + δ ^ n := by
          positivity
        rw [div_le_iff₀ hden_pos]
        exact hdet_T.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (pow_nonneg hδ0.le n))
          (pow_nonneg (div_nonneg (le_max_right _ _)
            (mul_nonneg (Nat.cast_nonneg n) ha_ell.pos.le)) n))
      · rw [indicator_of_notMem hT]
        exact zero_le
    calc ∫⁻ y in upperContactSet ū Ωpos, _ ∂volume
        ≤ ∫⁻ _y in upperContactSet ū Ωpos,
            ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) ∂volume := lintegral_mono_ae hle_const
      _ = ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) *
            volume (upperContactSet ū Ωpos) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) *
            volume (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
          mul_le_mul_of_nonneg_left (measure_mono (hsub_Ω.trans hΩpos_le)) zero_le
  -- Let `K → ∞` to obtain a contradiction.
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ n) / 2) *
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hc₀_pos : 0 < c₀ := by
    have hpow : (2⁻¹ : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
    have h1 : 0 < ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ n) / 2) :=
      ENNReal.ofReal_pos.2 (by linarith)
    have h2 : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
    exact ENNReal.mul_pos h1.ne' h2.ne'
  have hc₀_ne_top : c₀ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top isBounded_ball.measure_lt_top.ne
  let B : ℝ≥0∞ := ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) *
    volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
  have hB_ne_top : B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ.isBounded.measure_lt_top.ne
  obtain ⟨K, hK⟩ := exists_nat_gt (B.toReal / c₀.toReal)
  have hKc : B < (K : ℝ≥0∞) * c₀ := by
    have hc₀_r : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_pos.ne' hc₀_ne_top
    have hmul : B.toReal < (K : ℝ) * c₀.toReal := (div_lt_iff₀ hc₀_r).1 hK
    have hKc_r : ((K : ℝ≥0∞) * c₀).toReal = (K : ℝ) * c₀.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [← ENNReal.toReal_lt_toReal hB_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hc₀_ne_top), hKc_r]
    exact hmul
  exact not_lt_of_ge (hpos_bound K) hKc

/-- **Global `W^{2,p}` Dirichlet uniqueness on bounded `C^{1,1}` domains.**
For `1 < p < ∞`, uniformly elliptic `a` continuous on `closure Ω`, `b, c ∈ L^∞(Ω)` with `c ≤ 0`
almost everywhere, any `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfying
`strongNonDivergenceOp a b c u = 0` a.e. on `Ω` is identically zero. -/
theorem calderonZygmund_dirichlet_w2p_uniqueness
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), c x ≤ 0)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] 0) :
    u = 0 := by
  obtain ⟨ū, -, hū_val, hū_le⟩ := continuous_rep_nonpos_of_pde_zero hn hp hp_top hΩ ha_cont ha_ell
    hb hbβ hc hcγ hc_nonpos u hu0 hPDE
  have hneg_hu0 : Wkp.firstOrder 1 (-u) ∈ w1p0Submodule volume Omega p := by
    have h1 : Wkp.firstOrder 1 (-u) = -(Wkp.firstOrder 1 u) := by
      refine W1p.ext_value (Lp.ext ?_)
      rw [Wkp.value_firstOrder, show W1p.value (-(Wkp.firstOrder 1 u)) =
        -(W1p.value (Wkp.firstOrder 1 u)) by rw [← W1p.valueL_apply, map_neg, W1p.valueL_apply],
        Wkp.value_firstOrder, ← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
    rw [h1]
    exact Submodule.neg_mem _ hu0
  have hneg_PDE : strongNonDivergenceOp a b c (-u) =ᵐ[volume.restrict (Omega : Set _)] 0 := by
    have hv : Wkp.value 2 (-u) = -(Wkp.value 2 u) := by
      rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
    have hg : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (-u)) =
        -(Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) := by
      rw [← Wkp.lowerOrderL_apply, map_neg, Wkp.lowerOrderL_apply,
        ← Wkp.iteratedGradientL_apply, map_neg, Wkp.iteratedGradientL_apply]
    have hh : Wkp.iteratedGradient 1 (-u) = -(Wkp.iteratedGradient 1 u) := by
      rw [← Wkp.iteratedGradientL_apply, map_neg, Wkp.iteratedGradientL_apply]
    filter_upwards [hPDE, Lp.coeFn_neg (Wkp.value 2 u),
      Lp.coeFn_neg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)),
      Lp.coeFn_neg (Wkp.iteratedGradient 1 u)] with x hpx h1 h2 h3
    rw [strongNonDivergenceOp_apply, hv, hg, hh, h1, h2, h3]
    simp only [Pi.neg_apply, neg_apply, Pi.zero_apply, inner_neg_left, inner_neg_right,
      mul_neg, Finset.sum_neg_distrib]
    have h0 : strongNonDivergenceOp a b c u x = 0 := hpx
    rw [strongNonDivergenceOp_apply] at h0
    linarith
  obtain ⟨ū_neg, -, hū_neg_val, hū_neg_le⟩ := continuous_rep_nonpos_of_pde_zero hn hp hp_top hΩ
    ha_cont ha_ell hb hbβ hc hcγ hc_nonpos (-u) hneg_hu0 hneg_PDE
  have hu_val_zero : Wkp.value 2 u = 0 := by
    refine Lp.ext ?_
    have hv : Wkp.value 2 (-u) = -(Wkp.value 2 u) := by
      rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
    rw [hv] at hū_neg_val
    filter_upwards [hū_val, hū_neg_val, Lp.coeFn_neg (Wkp.value 2 u),
      Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
      ae_restrict_mem Omega.isOpen.measurableSet] with x h1 h2 h3 h4 hxΩ
    have hle1 : Wkp.value 2 u x ≤ 0 := h1 ▸ hū_le x hxΩ
    have hle2 : -(Wkp.value 2 u x) ≤ 0 := by
      have : (-(Wkp.value 2 u) : Lp ℝ p (volume.restrict (Omega : Set _))) x =
          -(Wkp.value 2 u x) := h3
      linarith [h2 ▸ hū_neg_le x hxΩ]
    rw [h4, Pi.zero_apply]
    linarith
  have h0_val : Wkp.value 2 (0 : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) = 0 :=
    by rw [← Wkp.valueL_apply, map_zero]
  exact Wkp.ext 2 (hu_val_zero.trans h0_val.symm)

end Uniqueness

end TauCeti.PDE.DirichletW2p
