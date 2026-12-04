module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VerticalFlowErgodicity

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UrysohnsLemma

/-!
# Masur–Veech Unique Ergodicity of Recurrent Vertical Flows

Pure-proof under standard Lean axioms of Masur's unique ergodicity theorem for vertical flows of
Teichmüller-geodesically
recurrent translation structures on a compact connected surface `(S₀, p₀, κ)`:

1. **Continuous-time `L¹` mean ergodic theorem (`Dynamics.exists_verticalAvg_L1_limit`)**:
   via von Neumann's mean ergodic theorem on `Lp ℝ 2 σ` for the time-`1` Koopman isometry of
   `verticalFlowTotal α`, establishes `L¹(σ)` convergence of continuous-time vertical Birkhoff
   averages `verticalAvg α L g` to a flow-invariant integrable function with the same integral.
2. **Unique ergodicity (`Dynamics.eq_normAreaMeasure_of_localVerticalFlowInvariant`)**:
   if `α₁` is forward Teichmüller-geodesically recurrent to a continuous family `β` at `t₀`, then
   `normAreaMeasure α₁` is the unique locally vertical-flow-invariant probability measure giving
   zero mass to `Set.range p₀`.
3. **Uniform vertical Birkhoff convergence (`Dynamics.tendsto_uniform_verticalBirkhoff_zero`)**:
   for any continuous function `ψ : S₀ → ℝ` vanishing on `Set.range p₀` with
   `∫ ψ ∂(areaMeasure α₁) = 0`, all sufficiently long vertical trajectories of `α₁` have
   arbitrarily small Birkhoff average of `ψ`.
-/

@[expose] public section

noncomputable section

open scoped Manifold Topology ENNReal
open Filter MeasureTheory Topology

namespace Dynamics

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### 1. Continuous-time `L¹` mean ergodic limit for `verticalFlowTotal` -/

omit [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
private lemma coeFn_finset_sum_Lp [MeasurableSpace S₀] {σ : Measure S₀} {ι : Type*}
    (s : Finset ι) (F : ι → Lp ℝ 2 σ) :
    (↑(∑ k ∈ s, F k) : S₀ → ℝ) =ᵐ[σ] fun x ↦ ∑ k ∈ s, (F k : S₀ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 σ] with x hx
    simpa using hx
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (F a) (∑ k ∈ t, F k), ih] with x hx1 hx2
    simp only [Pi.add_apply] at hx1
    rw [hx1, hx2, Finset.sum_insert hat]

private lemma verticalFlowTotal_iterate_one (α : TranslationStructure S₀ p₀ κ) (k : ℕ) (x : S₀) :
    (verticalFlowTotal α 1)^[k] x = verticalFlowTotal α (k : ℝ) x := by
  induction k with
  | zero => simp [verticalFlowTotal_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← verticalFlowTotal_add, Nat.cast_succ, add_comm]

private lemma sum_verticalAvg_one_eq [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {g : S₀ → ℝ} (hg : Continuous g) (N : ℕ) (x : S₀) :
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, verticalAvg α 1 g (verticalFlowTotal α (k : ℝ) x) =
      verticalAvg α (N : ℝ) g x := by
  have hterm : ∀ k : ℕ, verticalAvg α 1 g (verticalFlowTotal α (k : ℝ) x) =
      ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (verticalFlowTotal α u x) := fun k ↦ by
    rw [verticalAvg_def, one_div_one, one_mul]
    have heq : (fun s : ℝ ↦ g (verticalFlowTotal α s (verticalFlowTotal α (k : ℝ) x))) =
        fun s : ℝ ↦ g (verticalFlowTotal α (s + (k : ℝ)) x) := by
      ext s; rw [verticalFlowTotal_add]
    rw [heq, intervalIntegral.integral_comp_add_right (fun u ↦ g (verticalFlowTotal α u x)) (k : ℝ),
      zero_add, Nat.cast_succ, add_comm]
  simp_rw [hterm]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
    (fun k _ ↦ intervalIntegrable_verticalFlowTotal α hg x (k : ℝ) ((k + 1 : ℕ) : ℝ))]
  simp only [Nat.cast_zero, verticalAvg_def, one_div]

/-- **Continuous-time `L¹` mean ergodic theorem** for `verticalFlowTotal α`: for any probability
measure `σ` preserved by `verticalFlowTotal α` and any continuous observable `g : S₀ → ℝ`, the
continuous-time averages `verticalAvg α L g` converge in `L¹(σ)` as `L → ∞` to a measurable
flow-invariant integrable function `h` with `∫ h ∂σ = ∫ g ∂σ`. -/
theorem exists_verticalAvg_L1_limit [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {σ : Measure S₀} [IsProbabilityMeasure σ]
    (hmp : ∀ s : ℝ, MeasurePreserving (verticalFlowTotal α s) σ σ)
    {g : S₀ → ℝ} (hg : Continuous g) :
    ∃ h : S₀ → ℝ, Measurable h ∧ Integrable h σ ∧
      (∫ x, h x ∂σ = ∫ x, g x ∂σ) ∧
      (∀ s : ℝ, h ∘ verticalFlowTotal α s =ᵐ[σ] h) ∧
      Tendsto (fun L : ℝ ↦ ∫ x, |verticalAvg α L g x - h x| ∂σ) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max M₀ 0
  have hM : ∀ x, |g x| ≤ M := fun x ↦ (hM₀ x (Set.mem_univ _)).trans (le_max_left _ _)
  let g₁ : S₀ → ℝ := verticalAvg α 1 g
  have hg₁_meas : Measurable g₁ := measurable_verticalAvg α 1 hg
  have hg₁_memLp : MemLp g₁ 2 σ :=
    MemLp.of_bound hg₁_meas.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_verticalAvg_le α zero_lt_one hM x)
  let T : S₀ → S₀ := verticalFlowTotal α 1
  have hT : MeasurePreserving T σ σ := hmp 1
  let U : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ :=
    (Lp.compMeasurePreservingₗᵢ (p := 2) ℝ T hT).toContinuousLinearMap
  have hU_norm : ‖U‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [U]
  let x₀ : Lp ℝ 2 σ := hg₁_memLp.toLp g₁
  let y₀ : Lp ℝ 2 σ := (U.eqLocus (1 : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ)).orthogonalProjectionOnto x₀
  have hL2_lim : Tendsto (birkhoffAverage ℝ U _root_.id · x₀) atTop (𝓝 y₀) :=
    U.tendsto_birkhoffAverage_orthogonalProjection hU_norm x₀
  let h : S₀ → ℝ := (Lp.memLp y₀).aestronglyMeasurable.mk y₀
  have hh_meas : Measurable h := (Lp.memLp y₀).aestronglyMeasurable.measurable_mk
  have hh_ae : (y₀ : S₀ → ℝ) =ᵐ[σ] h := (Lp.memLp y₀).aestronglyMeasurable.ae_eq_mk
  have hh_int : Integrable h σ := ((Lp.memLp y₀).integrable one_le_two).congr hh_ae
  have hU_iter_ae : ∀ k : ℕ, ((U^[k] x₀ : Lp ℝ 2 σ) : S₀ → ℝ) =ᵐ[σ]
      fun x ↦ g₁ (verticalFlowTotal α (k : ℝ) x) := by
    intro k
    have hiter_eq : U^[k] x₀ =
        Lp.compMeasurePreserving (E := ℝ) (p := 2) (T^[k]) (hT.iterate k) x₀ := by
      have hfn : (U : Lp ℝ 2 σ → Lp ℝ 2 σ) =
          Lp.compMeasurePreserving (E := ℝ) (p := 2) T hT := rfl
      rw [hfn, Lp.compMeasurePreserving_iterate]
    rw [hiter_eq]
    have h1 := Lp.coeFn_compMeasurePreserving x₀ (hT.iterate k)
    have h2 : (x₀ : S₀ → ℝ) ∘ T^[k] =ᵐ[σ] g₁ ∘ T^[k] :=
      (hT.iterate k).quasiMeasurePreserving.ae_eq_comp hg₁_memLp.coeFn_toLp
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, Function.comp_apply, verticalFlowTotal_iterate_one]
  have havg_ae : ∀ N : ℕ,
      ((birkhoffAverage ℝ U _root_.id N x₀ : Lp ℝ 2 σ) : S₀ → ℝ) =ᵐ[σ]
        verticalAvg α (N : ℝ) g := by
    intro N
    have hsmul := Lp.coeFn_smul ((N : ℝ)⁻¹) (birkhoffSum U _root_.id N x₀)
    have hsum := coeFn_finset_sum_Lp (Finset.range N) (fun k ↦ U^[k] x₀)
    have hterms : ∀ᵐ x ∂σ, ∀ k ∈ Finset.range N,
        ((U^[k] x₀ : Lp ℝ 2 σ) : S₀ → ℝ) x = g₁ (verticalFlowTotal α (k : ℝ) x) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hU_iter_ae k
    filter_upwards [hsmul, hsum, hterms] with x hx_smul hx_sum hx_terms
    change ((N : ℝ)⁻¹ • birkhoffSum U _root_.id N x₀ : Lp ℝ 2 σ) x = verticalAvg α (N : ℝ) g x
    rw [hx_smul, Pi.smul_apply, smul_eq_mul]
    change (N : ℝ)⁻¹ * ((∑ k ∈ Finset.range N, U^[k] x₀ : Lp ℝ 2 σ) : S₀ → ℝ) x = _
    rw [hx_sum, Finset.sum_congr rfl fun k hk ↦ hx_terms k hk]
    exact sum_verticalAvg_one_eq α hg N x
  have hL1_nat : Tendsto (fun N : ℕ ↦ ∫ x, |verticalAvg α (N : ℝ) g x - h x| ∂σ) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun N : ℕ ↦ ‖birkhoffAverage ℝ U _root_.id N x₀ - y₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hL2_lim
    refine squeeze_zero_norm' ?_ hnorm_lim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    let d_N : Lp ℝ 2 σ := birkhoffAverage ℝ U _root_.id N x₀ - y₀
    have hd_ae : (fun x ↦ |verticalAvg α (N : ℝ) g x - h x|) =ᵐ[σ] fun x ↦ ‖(d_N : S₀ → ℝ) x‖ := by
      filter_upwards [havg_ae N, hh_ae, Lp.coeFn_sub (birkhoffAverage ℝ U _root_.id N x₀) y₀]
        with x hx1 hx2 hx3
      simp only [d_N]
      rw [hx3, Pi.sub_apply, Real.norm_eq_abs, hx1, hx2]
    rw [integral_congr_ae hd_ae, integral_norm_eq_lintegral_eNorm
      (Lp.aestronglyMeasurable d_N), ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable d_N)]
    calc (eLpNorm (d_N : S₀ → ℝ) 1 σ).toReal
        ≤ (eLpNorm (d_N : S₀ → ℝ) 2 σ).toReal :=
          ENNReal.toReal_mono (Lp.eLpNorm_ne_top d_N)
            (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      _ = ‖d_N‖ := (Lp.norm_def d_N).symm
  have hL1_real : Tendsto (fun L : ℝ ↦ ∫ x, |verticalAvg α L g x - h x| ∂σ) atTop (𝓝 0) := by
    have hfloor_top : Tendsto (fun L : ℝ ↦ Nat.floor L) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ), fun L hL ↦ Nat.le_floor hL⟩
    have hbound_lim : Tendsto (fun L : ℝ ↦
        (2 / L) * M + ∫ x, |verticalAvg α (Nat.floor L : ℝ) g x - h x| ∂σ) atTop (𝓝 (0 + 0)) := by
      refine Tendsto.add ?_ (hL1_nat.comp hfloor_top)
      have hdiv : Tendsto (fun L : ℝ ↦ (2 : ℝ) / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using hdiv.mul_const M
    rw [add_zero] at hbound_lim
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL1
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hN : (0 : ℝ) < (Nat.floor L : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by simpa using hL1)))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hint_diff : ∀ {K : ℝ}, 0 < K → Integrable (fun x ↦ |verticalAvg α K g x - h x|) σ := by
      intro K hK
      refine ((integrable_const M).add hh_int.norm).mono'
        ((measurable_verticalAvg α K hg).sub hh_meas).norm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_verticalAvg_le α hK hM x) le_rfl)
    have hpt : ∀ x : S₀, |verticalAvg α L g x - h x| ≤
        (2 / L) * M + |verticalAvg α (Nat.floor L : ℝ) g x - h x| := fun x ↦ by
      calc |verticalAvg α L g x - h x|
          ≤ |verticalAvg α L g x - verticalAvg α (Nat.floor L : ℝ) g x| +
              |verticalAvg α (Nat.floor L : ℝ) g x - h x| := abs_sub_le _ _ _
        _ ≤ (2 / L) * M + |verticalAvg α (Nat.floor L : ℝ) g x - h x| :=
            add_le_add (abs_verticalAvg_sub_floor_le α hL1 hg hM x) le_rfl
    calc (∫ x, |verticalAvg α L g x - h x| ∂σ)
        ≤ ∫ x, ((2 / L) * M + |verticalAvg α (Nat.floor L : ℝ) g x - h x|) ∂σ :=
          integral_mono (hint_diff hL) ((integrable_const _).add (hint_diff hN)) hpt
      _ = (2 / L) * M + ∫ x, |verticalAvg α (Nat.floor L : ℝ) g x - h x| ∂σ := by
          rw [integral_add (integrable_const _) (hint_diff hN), integral_const, probReal_univ,
            one_smul]
  have hh_eq : ∫ x, h x ∂σ = ∫ x, g x ∂σ := by
    have hdiff_zero : Tendsto (fun _ : ℝ ↦ |∫ x, g x ∂σ - ∫ x, h x ∂σ|) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hL1_real
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL1
      have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
      rw [Real.norm_eq_abs, abs_abs]
      have havg_int : Integrable (verticalAvg α L g) σ :=
        (integrable_const M).mono' (measurable_verticalAvg α L hg).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simpa only [Real.norm_eq_abs] using abs_verticalAvg_le α hL hM x)
      rw [← integral_verticalAvg_eq α hmp hL hg, ← integral_sub havg_int hh_int]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ verticalAvg α L g x - h x)
    exact (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff_zero))).symm
  have hh_inv : ∀ s : ℝ, h ∘ verticalFlowTotal α s =ᵐ[σ] h := by
    intro s
    have hcomp_int : Integrable (fun x ↦ h (verticalFlowTotal α s x)) σ :=
      ((hmp s).integrable_comp_emb (verticalFlowTotalEquiv α s).measurableEmbedding).mpr hh_int
    have hdiff_int : Integrable (fun x ↦ |h (verticalFlowTotal α s x) - h x|) σ :=
      (hcomp_int.sub hh_int).norm
    have hint_zero : ∫ x, |h (verticalFlowTotal α s x) - h x| ∂σ = 0 := by
      have hlim_rhs : Tendsto (fun L : ℝ ↦
          2 * (∫ x, |verticalAvg α L g x - h x| ∂σ) + (2 * |s| / L) * M) atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℝ ↦ 2 * ∫ x, |verticalAvg α L g x - h x| ∂σ) atTop (𝓝 0) := by
          simpa using hL1_real.const_mul (2 : ℝ)
        have h2 : Tendsto (fun L : ℝ ↦ (2 * |s| / L) * M) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const M
        simpa using h1.add h2
      have hconst_lim : Tendsto (fun _ : ℝ ↦ ∫ x, |h (verticalFlowTotal α s x) - h x| ∂σ)
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hlim_rhs
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL1
        have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        have hint_a : Integrable (fun x ↦ |verticalAvg α L g x - h x|) σ := by
          refine ((integrable_const M).add hh_int.norm).mono'
            ((measurable_verticalAvg α L hg).sub hh_meas).norm.aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          simp only [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (add_le_add (abs_verticalAvg_le α hL hM x) le_rfl)
        have hint_b : Integrable
            (fun x ↦ |verticalAvg α L g (verticalFlowTotal α s x) -
              h (verticalFlowTotal α s x)|) σ :=
          ((hmp s).integrable_comp_emb (verticalFlowTotalEquiv α s).measurableEmbedding).mpr hint_a
        have hpt : ∀ x : S₀, |h (verticalFlowTotal α s x) - h x| ≤
            |verticalAvg α L g (verticalFlowTotal α s x) - h (verticalFlowTotal α s x)| +
            |verticalAvg α L g x - h x| + (2 * |s| / L) * M := fun x ↦ by
          have htri1 := abs_sub_le (h (verticalFlowTotal α s x))
            (verticalAvg α L g (verticalFlowTotal α s x)) (h x)
          have htri2 := abs_sub_le (verticalAvg α L g (verticalFlowTotal α s x))
            (verticalAvg α L g x) (h x)
          have hsh := abs_verticalAvg_shift_sub_le α hL hg hM s x
          rw [abs_sub_comm (h (verticalFlowTotal α s x))
            (verticalAvg α L g (verticalFlowTotal α s x))] at htri1
          linarith
        have hmp_eq : (∫ x, |verticalAvg α L g (verticalFlowTotal α s x) -
            h (verticalFlowTotal α s x)| ∂σ) = ∫ x, |verticalAvg α L g x - h x| ∂σ :=
          (hmp s).integral_comp' (f := verticalFlowTotalEquiv α s)
            (g := fun y ↦ |verticalAvg α L g y - h y|)
        have hint_ba : Integrable (fun x ↦
            |verticalAvg α L g (verticalFlowTotal α s x) - h (verticalFlowTotal α s x)| +
            |verticalAvg α L g x - h x|) σ := hint_b.add hint_a
        calc (∫ x, |h (verticalFlowTotal α s x) - h x| ∂σ)
            ≤ ∫ x, ((|verticalAvg α L g (verticalFlowTotal α s x) -
                h (verticalFlowTotal α s x)| +
                |verticalAvg α L g x - h x|) + (2 * |s| / L) * M) ∂σ :=
              integral_mono hdiff_int (hint_ba.add (integrable_const _)) hpt
          _ = 2 * (∫ x, |verticalAvg α L g x - h x| ∂σ) + (2 * |s| / L) * M := by
              rw [integral_add hint_ba (integrable_const _),
                integral_add hint_b hint_a, hmp_eq, integral_const, probReal_univ, one_smul]
              ring
      exact tendsto_nhds_unique tendsto_const_nhds hconst_lim
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ abs_nonneg _) hdiff_int).mp hint_zero
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  exact ⟨h, hh_meas, hh_int, hh_eq, hh_inv, hL1_real⟩

/-! ### 2. Unique ergodicity of recurrent vertical flows -/

private lemma ae_eq_integral_of_ergodic_verticalFlow [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {α₁ : TranslationStructure S₀ p₀ κ} {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {t₀ : T}
    (hrec : IsGeodesicRecurrentTo α₁ β t₀)
    {h : S₀ → ℝ} (hh_meas : Measurable h) (hh_int : Integrable h (normAreaMeasure α₁))
    (hh_inv : ∀ s : ℝ, h ∘ verticalFlowTotal α₁ s =ᵐ[normAreaMeasure α₁] h) :
    h =ᵐ[normAreaMeasure α₁] fun _ ↦ ∫ x, h x ∂(normAreaMeasure α₁) := by
  let μ₁ : Measure S₀ := normAreaMeasure α₁
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_normAreaMeasure α₁
  let c₀ : ℝ := ∫ x, h x ∂μ₁
  have hq_01 : ∀ q : ℚ, μ₁ {x | (q : ℝ) ≤ h x} = 0 ∨ μ₁ {x | (q : ℝ) ≤ h x}ᶜ = 0 := by
    intro q
    refine ergodic_normAreaMeasure_verticalFlowTotal hp₀ hβ hrec
      (hh_meas measurableSet_Ici) fun s ↦ ?_
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hh_inv s] with x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply] at hx ⊢
    rw [hx]
  have hlt_zero : μ₁ {x | h x < c₀} = 0 := by
    have hsub : {x | h x < c₀} ⊆ ⋃ (q : ℚ) (_ : (q : ℝ) < c₀), {x | h x < (q : ℝ)} := by
      intro x hx
      change h x < c₀ at hx
      obtain ⟨q, hxq, hqc⟩ := exists_rat_btwn hx
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqc, hxq⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q ↦ measure_iUnion_null fun hqc ↦ ?_)
    have hcompl : {x | h x < (q : ℝ)} = {x | (q : ℝ) ≤ h x}ᶜ := by ext x; simp
    rw [hcompl]
    rcases hq_01 q with hge0 | hlt0
    · exfalso
      have hae : ∀ᵐ x ∂μ₁, h x ≤ (q : ℝ) := by
        have hlt_ae : ∀ᵐ x ∂μ₁, h x < (q : ℝ) := ae_iff.mpr (by simpa [not_lt] using hge0)
        exact hlt_ae.mono fun _ hx ↦ hx.le
      have hle : c₀ ≤ (q : ℝ) := by
        calc c₀ = ∫ x, h x ∂μ₁ := rfl
          _ ≤ ∫ _x, (q : ℝ) ∂μ₁ := integral_mono_ae hh_int (integrable_const _) hae
          _ = (q : ℝ) := by rw [integral_const, probReal_univ, one_smul]
      linarith
    · exact hlt0
  have hgt_zero : μ₁ {x | c₀ < h x} = 0 := by
    have hsub : {x | c₀ < h x} ⊆ ⋃ (q : ℚ) (_ : c₀ < (q : ℝ)), {x | (q : ℝ) ≤ h x} := by
      intro x hx
      change c₀ < h x at hx
      obtain ⟨q, hcq, hqx⟩ := exists_rat_btwn hx
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hcq, hqx.le⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q ↦ measure_iUnion_null fun hcq ↦ ?_)
    rcases hq_01 q with hge0 | hlt0
    · exact hge0
    · exfalso
      have hae : ∀ᵐ x ∂μ₁, (q : ℝ) ≤ h x := ae_iff.mpr (by simpa [Set.compl_def] using hlt0)
      have hge : (q : ℝ) ≤ c₀ := by
        calc (q : ℝ) = ∫ _x, (q : ℝ) ∂μ₁ := by rw [integral_const, probReal_univ, one_smul]
          _ ≤ ∫ x, h x ∂μ₁ := integral_mono_ae (integrable_const _) hh_int hae
          _ = c₀ := rfl
      linarith
  have hae_ge : ∀ᵐ x ∂μ₁, c₀ ≤ h x := ae_iff.mpr (by simpa [not_le] using hlt_zero)
  have hae_le : ∀ᵐ x ∂μ₁, h x ≤ c₀ := ae_iff.mpr (by simpa [not_le] using hgt_zero)
  filter_upwards [hae_ge, hae_le] with x hx1 hx2
  exact le_antisymm hx2 hx1

/-- **Masur's Unique Ergodicity Theorem**: if `α₁` is forward Teichmüller-geodesically recurrent
to a continuous family `β` at `t₀`, then `normAreaMeasure α₁` is the unique locally
vertical-flow-invariant Borel probability measure on `S₀` giving zero mass to `Set.range p₀`. -/
theorem eq_normAreaMeasure_of_localVerticalFlowInvariant [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {α₁ : TranslationStructure S₀ p₀ κ} {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {t₀ : T}
    (hrec : IsGeodesicRecurrentTo α₁ β t₀)
    {σ : Measure S₀} [IsProbabilityMeasure σ]
    (hσ_inv : IsLocalVerticalFlowInvariant α₁ σ) (hσ_sing : σ (Set.range p₀) = 0) :
    σ = normAreaMeasure α₁ := by
  have : TopologicalSpace.PseudoMetrizableSpace S₀ := pseudoMetrizable_surface (S₀ := S₀)
  let μ₁ : Measure S₀ := normAreaMeasure α₁
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_normAreaMeasure α₁
  by_contra hne
  have hfin_ne : (⟨σ, inferInstance⟩ : FiniteMeasure S₀) ≠ ⟨μ₁, inferInstance⟩ := fun heq ↦
    hne (congrArg FiniteMeasure.toMeasure heq)
  have hex_g : ∃ g₀ : BoundedContinuousFunction S₀ ℝ, ∫ x, g₀ x ∂σ ≠ ∫ x, g₀ x ∂μ₁ := by
    by_contra hall; push Not at hall
    exact hfin_ne (FiniteMeasure.ext_of_forall_integral_eq hall)
  obtain ⟨g₀, hg₀_ne⟩ := hex_g
  obtain ⟨g, hg_cont, hg_lt⟩ : ∃ g : S₀ → ℝ, Continuous g ∧ ∫ x, g x ∂μ₁ < ∫ x, g x ∂σ := by
    rcases lt_or_gt_of_ne hg₀_ne with hlt | hgt
    · refine ⟨fun x ↦ -g₀ x, g₀.continuous.neg, ?_⟩
      simp only [integral_neg]; linarith
    · exact ⟨g₀, g₀.continuous, hgt⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM : ∀ x, |g x| ≤ M := fun x ↦ (hM₀ x (Set.mem_univ _)).trans (le_max_left _ _)
  let c₂ : ℝ := ∫ x, g x ∂μ₁
  let c₁_tot : ℝ := ∫ x, g x ∂σ
  let δ : ℝ := c₁_tot - c₂
  have hδ : 0 < δ := sub_pos.mpr hg_lt
  let c₁ : ℝ := c₂ + δ / 2
  have hc : c₂ < c₁ := by dsimp only [c₁]; linarith
  have hno : NoVerticalSaddleConnection α₁ :=
    no_vertical_saddle_connection_of_geodesic_recurrent hp₀ hβ hrec
  have hmp_σ : ∀ s : ℝ, MeasurePreserving (verticalFlowTotal α₁ s) σ σ := fun s ↦
    measurePreserving_verticalFlowTotal_of_localFlowInvariant hσ_inv
      (measure_compl_verticalGoodSet_eq_zero_of_noSaddle hno hσ_inv hσ_sing) s
  have hmp_μ₁ : ∀ s : ℝ, MeasurePreserving (verticalFlowTotal α₁ s) μ₁ μ₁ := fun s ↦
    measurePreserving_verticalFlowTotal_of_localFlowInvariant
      (isLocalVerticalFlowInvariant_normAreaMeasure α₁)
      (measure_compl_verticalGoodSet_eq_zero_of_noSaddle hno
        (isLocalVerticalFlowInvariant_normAreaMeasure α₁) (normAreaMeasure_range_eq_zero α₁)) s
  obtain ⟨h, hh_meas, hh_int, hh_eq, hh_inv, hh_lim⟩ :=
    exists_verticalAvg_L1_limit α₁ hmp_σ hg_cont
  obtain ⟨h₁, hh₁_meas, hh₁_int, hh₁_eq, hh₁_inv, hh₁_lim⟩ :=
    exists_verticalAvg_L1_limit α₁ hmp_μ₁ hg_cont
  have hh₁_const : h₁ =ᵐ[μ₁] fun _ ↦ c₂ := by
    filter_upwards [ae_eq_integral_of_ergodic_verticalFlow hp₀ hβ hrec hh₁_meas hh₁_int hh₁_inv]
      with x hx
    exact hx.trans hh₁_eq
  let B : Set S₀ := {x | c₁ ≤ h x}
  have hB_meas : MeasurableSet B := hh_meas measurableSet_Ici
  have hB_ne0 : σ B ≠ 0 := by
    intro hB0
    have hae_lt : ∀ᵐ x ∂σ, h x ≤ c₁ := by
      have h1 : ∀ᵐ x ∂σ, h x < c₁ := ae_iff.mpr (by simpa [B, not_lt] using hB0)
      exact h1.mono fun _ hx ↦ hx.le
    have hle : c₁_tot ≤ c₁ := by
      calc c₁_tot = ∫ x, h x ∂σ := hh_eq.symm
        _ ≤ ∫ _x, c₁ ∂σ := integral_mono_ae hh_int (integrable_const _) hae_lt
        _ = c₁ := by rw [integral_const, probReal_univ, one_smul]
    dsimp only [c₁, δ] at hle; linarith
  have hB_lt_top : σ B ≠ ⊤ := measure_ne_top σ B
  have hB_inv : ∀ s : ℝ, (verticalFlowTotal α₁ s ⁻¹' B : Set S₀) =ᵐ[σ] B := fun s ↦ by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hh_inv s] with x hx
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, Function.comp_apply] at hx ⊢
    rw [hx]
  let σ_B : Measure S₀ := (σ B)⁻¹ • σ.restrict B
  have hσB_prob : IsProbabilityMeasure σ_B := ⟨by
    simp only [σ_B, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hB_ne0 hB_lt_top⟩
  have hσB_inv : IsLocalVerticalFlowInvariant α₁ σ_B :=
    isLocalVerticalFlowInvariant_smul
      (isLocalVerticalFlowInvariant_restrict_ae_inv α₁ hno hσ_inv hσ_sing hB_meas hB_inv) _
  have hσB_sing : σ_B (Set.range p₀) = 0 := by
    simp only [σ_B, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : (σ.restrict B) (Set.range p₀) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq hσ_sing) bot_le
    rw [h0, mul_zero]
  rcases hrec with ⟨t, τ, α_def, ht, hτ, hstep⟩
  choose f hfp hfω using fun k ↦ (hstep k).2
  let ν₁ : ℕ → ProbabilityMeasure S₀ := fun k ↦ mapProbMeasure σ_B (f k)
  let ν₂ : ℕ → ProbabilityMeasure S₀ := fun k ↦ mapProbMeasure μ₁ (f k)
  obtain ⟨μLim₁, μLim₂, φ, hφ_mono, hlim₁, hlim₂⟩ := seqCompact_probMeasure_pair ν₁ ν₂
  have hτφ : Tendsto (τ ∘ φ) atTop (𝓝 t₀) := hτ.comp hφ_mono.tendsto_atTop
  have htφ : Tendsto (t ∘ φ) atTop atTop := ht.comp hφ_mono.tendsto_atTop
  have hmap_sing : ∀ k : ℕ, (σ_B.map (f k)) (Set.range p₀) = 0 := fun k ↦ by
    have hrange_meas : MeasurableSet (Set.range p₀) := (Set.finite_range p₀).measurableSet
    rw [Measure.map_apply (f k).continuous.measurable hrange_meas]
    have hpre : (f k) ⁻¹' Set.range p₀ = Set.range p₀ := by
      ext x; constructor
      · rintro ⟨i, hi⟩; exact ⟨i, (f k).injective ((hfp k i).trans hi)⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, (hfp k i).symm⟩
    rw [hpre]; exact hσB_sing
  have hμLim₁_sing : (μLim₁ : Measure S₀) (Set.range p₀) = 0 :=
    limit_range_eq_zero_of_continuousFamily hp₀ hβ hτφ hlim₁
      (fun k ↦ isLocalVerticalFlowInvariant_map_diffeo (f (φ k)) (hfp (φ k)) (hfω (φ k))
        (isLocalVerticalFlowInvariant_linearDeform_diag (hstep (φ k)).1 hσB_inv))
      (fun k ↦ hmap_sing (φ k))
  have hν₂_eq : ∀ k : ℕ, ν₂ (φ k) = normAreaProbMeasure (β (τ (φ k))) := fun k ↦ by
    apply Subtype.ext
    change μ₁.map (f (φ k)) = normAreaMeasure (β (τ (φ k)))
    have hdet : (sl2Geodesic (t (φ k))).1.det = 1 := (sl2Geodesic (t (φ k))).2
    dsimp only [μ₁]
    rw [← normAreaMeasure_of_linearDeform hdet (hstep (φ k)).1]
    exact normAreaMeasure_map_diffeo (f (φ k)) (hfω (φ k))
  have hμLim₂_eq : μLim₂ = normAreaProbMeasure (β t₀) :=
    tendsto_nhds_unique hlim₂
      ((tendsto_normAreaMeasure_of_continuousFamily hβ hτφ).congr fun k ↦ (hν₂_eq k).symm)
  obtain ⟨x₀, hx₀_reg, hx₀_supp₁⟩ :=
    exists_mem_support_compl_range (p₀ := p₀) (μLim₁ : Measure S₀) hμLim₁_sing
  have hx₀_supp₂ : x₀ ∈ (μLim₂ : Measure S₀).support := by
    rw [hμLim₂_eq]
    change x₀ ∈ (normAreaMeasure (β t₀)).support
    have : (normAreaMeasure (β t₀)).IsOpenPosMeasure :=
      isOpenPosMeasure_normAreaMeasure (β t₀)
    exact (Measure.mem_support_iff_forall x₀).mpr fun U hU ↦ by
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
      exact (pos_iff_ne_zero.mpr (hVo.measure_ne_zero _ ⟨x₀, hxV⟩)).trans_le (measure_mono hVU)
  refine false_of_disjoint_verticalAvg_concentration (M := M) hp₀ hβ hno (fun k ↦ f (φ k))
    htφ hτφ (fun k ↦ (hstep (φ k)).1) (fun k ↦ hfp (φ k)) (fun k ↦ hfω (φ k))
    hσB_inv (isLocalVerticalFlowInvariant_normAreaMeasure α₁) hσB_sing
    (normAreaMeasure_range_eq_zero α₁) hlim₁ hlim₂ hx₀_reg hx₀_supp₁ hx₀_supp₂ hc fun δ_m hδ_m ↦ ?_
  refine ⟨g, hg_cont, hM, ?_⟩
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < δ_m := by
    by_cases htop : δ_m = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < δ_m.toReal := ENNReal.toReal_pos hδ_m.ne' htop
      refine ⟨δ_m.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (δ_m.toReal / 2)
          < ENNReal.ofReal δ_m.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = δ_m := ENNReal.ofReal_toReal htop
  have hgap : (c₁ - c₂) / 4 = δ / 8 := by dsimp only [c₁]; ring
  have hB_rpos : 0 < (σ B).toReal := ENNReal.toReal_pos hB_ne0 hB_lt_top
  have hε₁ : 0 < (σ B).toReal * (δ / 8) * (η / 2) := by positivity
  have hε₂ : 0 < (δ / 8) * (η / 2) := by positivity
  have hev₁ := hh_lim (Metric.ball_mem_nhds 0 hε₁)
  have hev₂ := hh₁_lim (Metric.ball_mem_nhds 0 hε₂)
  filter_upwards [hev₁, hev₂, Filter.eventually_ge_atTop (1 : ℝ)] with L hL_1 hL_2 hL1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hbound₁ : (∫ x, |verticalAvg α₁ L g x - h x| ∂σ) < (σ B).toReal * (δ / 8) * (η / 2) := by
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hL_1
    exact hL_1
  have hbound₂ : (∫ x, |verticalAvg α₁ L g x - h₁ x| ∂μ₁) < (δ / 8) * (η / 2) := by
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hL_2
    exact hL_2
  have hint_σ : Integrable (fun x ↦ |verticalAvg α₁ L g x - h x|) σ := by
    refine ((integrable_const M).add hh_int.norm).mono'
      ((measurable_verticalAvg α₁ L hg_cont).sub hh_meas).norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_verticalAvg_le α₁ hL hM x) le_rfl)
  have hint_σB : Integrable (fun x ↦ |verticalAvg α₁ L g x - h x|) σ_B :=
    (hint_σ.restrict).smul_measure (ENNReal.inv_ne_top.mpr hB_ne0)
  have hint_μ₁ : Integrable (fun x ↦ |verticalAvg α₁ L g x - c₂|) μ₁ := by
    refine (integrable_const (M + |c₂|)).mono'
      ((measurable_verticalAvg α₁ L hg_cont).sub measurable_const).norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_verticalAvg_le α₁ hL hM x) le_rfl)
  constructor
  · have hsub₁ : {x | verticalAvg α₁ L g x ≤ c₁ - (c₁ - c₂) / 4} ∩ B ⊆
        {x | δ / 8 ≤ |verticalAvg α₁ L g x - h x|} := by
      intro x ⟨hx_avg, hx_B⟩
      change verticalAvg α₁ L g x ≤ c₁ - (c₁ - c₂) / 4 at hx_avg
      change c₁ ≤ h x at hx_B
      change δ / 8 ≤ |verticalAvg α₁ L g x - h x|
      rw [hgap] at hx_avg
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have hσB_compl : σ_B Bᶜ = 0 := by
      simp only [σ_B, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply hB_meas.compl, Set.compl_inter_self, measure_empty, mul_zero]
    have hmeas_le : σ_B {x | verticalAvg α₁ L g x ≤ c₁ - (c₁ - c₂) / 4} ≤
        σ_B {x | δ / 8 ≤ |verticalAvg α₁ L g x - h x|} := by
      calc σ_B {x | verticalAvg α₁ L g x ≤ c₁ - (c₁ - c₂) / 4}
          = σ_B ({x | verticalAvg α₁ L g x ≤ c₁ - (c₁ - c₂) / 4} ∩ B) := by
            rw [← measure_inter_add_sdiff _ hB_meas,
              measure_mono_null (Set.sdiff_subset_iff.mpr fun _ _ ↦ by tauto) hσB_compl, add_zero]
        _ ≤ σ_B {x | δ / 8 ≤ |verticalAvg α₁ L g x - h x|} := measure_mono hsub₁
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all σ_B fun x ↦ abs_nonneg (verticalAvg α₁ L g x - h x)) hint_σB (δ / 8)
    rw [Measure.real] at hm
    have hint_le : (∫ x, |verticalAvg α₁ L g x - h x| ∂σ_B) < (δ / 8) * (η / 2) := by
      have h1 : (∫ x, |verticalAvg α₁ L g x - h x| ∂σ_B) ≤
          (σ B).toReal⁻¹ * ∫ x, |verticalAvg α₁ L g x - h x| ∂σ := by
        simp only [σ_B, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_σ (ae_of_all _ fun _ ↦ abs_nonneg _))
          (inv_nonneg.mpr hB_rpos.le)
      calc (∫ x, |verticalAvg α₁ L g x - h x| ∂σ_B)
          ≤ (σ B).toReal⁻¹ * ∫ x, |verticalAvg α₁ L g x - h x| ∂σ := h1
        _ < (σ B).toReal⁻¹ * ((σ B).toReal * (δ / 8) * (η / 2)) :=
            mul_lt_mul_of_pos_left hbound₁ (inv_pos.mpr hB_rpos)
        _ = (δ / 8) * (η / 2) := by field_simp [hB_rpos.ne']
    have hreal_lt : (σ_B {x | δ / 8 ≤ |verticalAvg α₁ L g x - h x|}).toReal < η := by
      have hδ8 : 0 < δ / 8 := by positivity
      nlinarith
    calc σ_B {x | verticalAvg α₁ L g x ≤ c₁ - (c₁ - c₂) / 4}
        ≤ σ_B {x | δ / 8 ≤ |verticalAvg α₁ L g x - h x|} := hmeas_le
      _ = ENNReal.ofReal (σ_B {x | δ / 8 ≤ |verticalAvg α₁ L g x - h x|}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr hreal_lt
      _ < δ_m := hη_lt
  · have hsub₂ : {x | c₂ + (c₁ - c₂) / 4 ≤ verticalAvg α₁ L g x} ⊆
        {x | δ / 8 ≤ |verticalAvg α₁ L g x - c₂|} := by
      intro x hx
      change c₂ + (c₁ - c₂) / 4 ≤ verticalAvg α₁ L g x at hx
      change δ / 8 ≤ |verticalAvg α₁ L g x - c₂|
      rw [hgap] at hx
      exact le_trans (by linarith) (le_abs_self _)
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ₁ fun x ↦ abs_nonneg (verticalAvg α₁ L g x - c₂)) hint_μ₁ (δ / 8)
    rw [Measure.real] at hm
    have heq_int : (∫ x, |verticalAvg α₁ L g x - c₂| ∂μ₁) =
        ∫ x, |verticalAvg α₁ L g x - h₁ x| ∂μ₁ :=
      integral_congr_ae (hh₁_const.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    have hreal_lt : (μ₁ {x | δ / 8 ≤ |verticalAvg α₁ L g x - c₂|}).toReal < η := by
      rw [heq_int] at hm
      have hδ8 : 0 < δ / 8 := by positivity
      nlinarith
    calc μ₁ {x | c₂ + (c₁ - c₂) / 4 ≤ verticalAvg α₁ L g x}
        ≤ μ₁ {x | δ / 8 ≤ |verticalAvg α₁ L g x - c₂|} := measure_mono hsub₂
      _ = ENNReal.ofReal (μ₁ {x | δ / 8 ≤ |verticalAvg α₁ L g x - c₂|}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr hreal_lt
      _ < δ_m := hη_lt

/-! ### 3. Uniform vertical Birkhoff convergence for mean-zero continuous observables -/

private lemma verticalFlow_shift_neg (α : TranslationStructure S₀ p₀ κ) {u s : ℝ} {x : S₀}
    (hu : (u, x) ∈ verticalFlowDomain α) (hus : (u + s, x) ∈ verticalFlowDomain α) :
    (-s, verticalFlow α (u + s) x) ∈ verticalFlowDomain α ∧
      verticalFlow α (-s) (verticalFlow α (u + s) x) = verticalFlow α u x := by
  have hneg := neg_mem_verticalFlowDomain α hus
  have hu' : (u, verticalFlow α (-(u + s)) (verticalFlow α (u + s) x)) ∈ verticalFlowDomain α := by
    rwa [verticalFlow_neg_verticalFlow α hus]
  have hadd := verticalFlow_add α hneg hu'
  have htime : -(u + s) + u = -s := by ring
  rw [htime] at hadd
  exact ⟨hadd.1, by rw [← hadd.2, verticalFlow_neg_verticalFlow α hus]⟩

private def empProbMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (L : ℝ) (hL : 0 < L) (x : S₀)
    (hdom : ∀ s ∈ Set.Icc (0 : ℝ) L, (s, x) ∈ verticalFlowDomain α) : ProbabilityMeasure S₀ :=
  let γ : ℝ → S₀ := fun s ↦ verticalFlow α (max 0 (min L s)) x
  have hγ_cont : Continuous γ :=
    (continuousOn_verticalFlow α).comp_continuous
      ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const)
      fun s ↦ hdom _ ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
  ⟨((ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) L)).map γ, ⟨by
    rw [Measure.map_apply hγ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top⟩⟩

private lemma integral_empProbMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {L : ℝ} (hL : 0 < L) {x : S₀}
    (hdom : ∀ s ∈ Set.Icc (0 : ℝ) L, (s, x) ∈ verticalFlowDomain α)
    {φ : S₀ → ℝ} (hφ : Continuous φ) :
    (∫ y, φ y ∂(empProbMeasure α L hL x hdom : Measure S₀)) =
      (1 / L) * ∫ s in (0 : ℝ)..L, φ (verticalFlow α s x) := by
  let γ : ℝ → S₀ := fun s ↦ verticalFlow α (max 0 (min L s)) x
  have hγ_cont : Continuous γ :=
    (continuousOn_verticalFlow α).comp_continuous
      ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const)
      fun s ↦ hdom _ ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
  change ∫ y, φ y ∂(((ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) L)).map γ) = _
  rw [integral_map hγ_cont.measurable.aemeasurable hφ.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hL.le,
    ← one_div, intervalIntegral.integral_of_le hL.le]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  simp only [γ, min_eq_right hs.2, max_eq_right hs.1.le]

private lemma empLimit_isLocalVerticalFlowInvariant [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {L : ℕ → ℝ} {x : ℕ → S₀}
    (hL_pos : ∀ k, 0 < L k) (hL_top : Tendsto L atTop atTop)
    (hdom : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) (L k), (s, x k) ∈ verticalFlowDomain α)
    {σ : ProbabilityMeasure S₀}
    (hlim : Tendsto (fun k ↦ empProbMeasure α (L k) (hL_pos k) (x k) (hdom k)) atTop (𝓝 σ)) :
    IsLocalVerticalFlowInvariant α (σ : Measure S₀) := by
  have : (σ : Measure S₀).WeaklyRegular := weaklyRegular_of_isFiniteMeasure (σ : Measure S₀)
  have hclosed_le : ∀ (s : ℝ) {F : Set S₀}, IsClosed F →
      (∀ y ∈ F, (s, y) ∈ verticalFlowDomain α) →
      (σ : Measure S₀) (verticalFlow α s '' F) ≤ (σ : Measure S₀) F := by
    intro s F hF_closed hF_dom
    classical
    rw [Set.measure_eq_iInf_isOpen F (σ : Measure S₀)]
    refine le_iInf fun U ↦ le_iInf fun hFU ↦ le_iInf fun hU_open ↦ ?_
    let D_s : Set S₀ := {y | (s, y) ∈ verticalFlowDomain α}
    have hDs_open : IsOpen D_s :=
      (isOpen_verticalFlowDomain α).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨W, hW_open, hFW, hclW_sub⟩ :=
      normal_exists_closure_subset hF_closed (hU_open.inter hDs_open) (Set.subset_inter hFU hF_dom)
    obtain ⟨η, hη_zero, hη_one, hη_Icc⟩ := exists_continuous_zero_one_of_isClosed
      hW_open.isClosed_compl hF_closed (Set.disjoint_compl_left_iff_subset.mpr hFW)
    let η_s : S₀ → ℝ := fun y ↦
      if (-s, y) ∈ verticalFlowDomain α then η (verticalFlow α (-s) y) else 0
    have hηs_cont : Continuous η_s := by
      let O₁ : Set S₀ := {y | (-s, y) ∈ verticalFlowDomain α}
      have hO₁_open : IsOpen O₁ :=
        (isOpen_verticalFlowDomain α).preimage (continuous_const.prodMk continuous_id)
      have himg_cpt : IsCompact (verticalFlow α s '' closure W) :=
        isClosed_closure.isCompact.image_of_continuousOn
          ((continuousOn_verticalFlow α).comp (continuousOn_const.prodMk continuousOn_id)
            fun y hy ↦ (hclW_sub hy).2)
      let O₂ : Set S₀ := (verticalFlow α s '' closure W)ᶜ
      have hO₂_open : IsOpen O₂ := himg_cpt.isClosed.isOpen_compl
      have hcont₁ : ContinuousOn η_s O₁ := by
        have h1 : ContinuousOn (fun y ↦ η (verticalFlow α (-s) y)) O₁ :=
          η.continuous.comp_continuousOn ((continuousOn_verticalFlow α).comp
            (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ hy)
        exact h1.congr fun y hy ↦ by simp [η_s, show (-s, y) ∈ verticalFlowDomain α from hy]
      have hcont₂ : ContinuousOn η_s O₂ := by
        refine continuousOn_const (c := (0 : ℝ)) |>.congr fun y hy ↦ ?_
        dsimp only [η_s]
        split_ifs with hmem
        · apply hη_zero
          intro hW
          apply hy
          refine ⟨verticalFlow α (-s) y, subset_closure hW, ?_⟩
          simpa using verticalFlow_neg_verticalFlow α hmem
        · rfl
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      by_cases hy : y ∈ O₂
      · exact hcont₂.continuousAt (hO₂_open.mem_nhds hy)
      · rw [Set.notMem_compl_iff] at hy
        obtain ⟨z, hzW, rfl⟩ := hy
        have hz_dom : (s, z) ∈ verticalFlowDomain α := (hclW_sub hzW).2
        exact hcont₁.continuousAt (hO₁_open.mem_nhds (neg_mem_verticalFlowDomain α hz_dom))
    have hηs_Icc : ∀ y, η_s y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
      dsimp only [η_s]
      split_ifs
      · exact hη_Icc _
      · exact ⟨le_rfl, zero_le_one⟩
    have hηs_one : ∀ y ∈ verticalFlow α s '' F, η_s y = 1 := by
      rintro _ ⟨z, hzF, rfl⟩
      have hz_dom : (s, z) ∈ verticalFlowDomain α := hF_dom z hzF
      have hneg := neg_mem_verticalFlowDomain α hz_dom
      simp only [η_s, hneg, ↓reduceIte, verticalFlow_neg_verticalFlow α hz_dom]
      exact hη_one hzF
    have hη_le_U : ∀ y, η y ≤ U.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]; exact (hη_Icc y).2
      · rw [Set.indicator_of_notMem hy]
        have hyW : y ∉ W := fun hW ↦ hy (hclW_sub (subset_closure hW)).1
        exact le_of_eq (hη_zero hyW)
    have hηs_ge_F : ∀ y, (verticalFlow α s '' F).indicator (fun _ ↦ (1 : ℝ)) y ≤ η_s y := fun y ↦ by
      by_cases hy : y ∈ verticalFlow α s '' F
      · rw [Set.indicator_of_mem hy, hηs_one y hy]
      · rw [Set.indicator_of_notMem hy]; exact (hηs_Icc y).1
    let η_bc : BoundedContinuousFunction S₀ ℝ := BoundedContinuousFunction.mkOfCompact η
    let ηs_bc : BoundedContinuousFunction S₀ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨η_s, hηs_cont⟩
    have hlim_η := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim η_bc
    have hlim_ηs := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim ηs_bc
    have hdiff_zero : Tendsto (fun k ↦
        (∫ y, ηs_bc y ∂(empProbMeasure α (L k) (hL_pos k) (x k) (hdom k) : Measure S₀)) -
        (∫ y, η_bc y ∂(empProbMeasure α (L k) (hL_pos k) (x k) (hdom k) : Measure S₀)))
        atTop (𝓝 0) := by
      have hbd_lim : Tendsto (fun k ↦ (2 * |s|) / L k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hL_top
      refine squeeze_zero_norm' ?_ hbd_lim
      filter_upwards [hL_top (Filter.eventually_ge_atTop (|s| + 1))] with k hk
      have hk' : |s| + 1 ≤ L k := hk
      have hLk : 0 < L k := hL_pos k
      change ‖(∫ y, η_s y ∂(empProbMeasure α (L k) hLk (x k) (hdom k) : Measure S₀)) -
        (∫ y, η y ∂(empProbMeasure α (L k) hLk (x k) (hdom k) : Measure S₀))‖ ≤ _
      rw [integral_empProbMeasure α hLk (hdom k) hηs_cont,
        integral_empProbMeasure α hLk (hdom k) η.continuous, ← mul_sub, Real.norm_eq_abs,
        abs_mul, abs_of_pos (one_div_pos.mpr hLk)]
      have hint_ηs : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (L k) → b ∈ Set.Icc (0 : ℝ) (L k) →
          IntervalIntegrable (fun u ↦ η_s (verticalFlow α u (x k))) volume a b := fun a b ha hb ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) (L k) :=
          Set.uIcc_subset_Icc ha hb
        exact hηs_cont.comp_continuousOn ((continuousOn_verticalFlow α).comp
          (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ hdom k u (hsub hu))
      have hint_η : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (L k) → b ∈ Set.Icc (0 : ℝ) (L k) →
          IntervalIntegrable (fun u ↦ η (verticalFlow α u (x k))) volume a b := fun a b ha hb ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) (L k) :=
          Set.uIcc_subset_Icc ha hb
        exact η.continuous.comp_continuousOn ((continuousOn_verticalFlow α).comp
          (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ hdom k u (hsub hu))
      have hshift_eq : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) (L k) → u + s ∈ Set.Icc (0 : ℝ) (L k) →
          η_s (verticalFlow α (u + s) (x k)) = η (verticalFlow α u (x k)) := fun u hu hus ↦ by
        have hsh := verticalFlow_shift_neg α (hdom k u hu) (hdom k (u + s) hus)
        simp only [η_s, hsh.1, ↓reduceIte, hsh.2]
      have hηs_norm : ∀ y, ‖η_s y‖ ≤ 1 := fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hηs_Icc y).1]; exact (hηs_Icc y).2
      have hη_norm : ∀ y, ‖η y‖ ≤ 1 := fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hη_Icc y).1]; exact (hη_Icc y).2
      have hdiff_le : |(∫ v in (0 : ℝ)..(L k), η_s (verticalFlow α v (x k))) -
          (∫ u in (0 : ℝ)..(L k), η (verticalFlow α u (x k)))| ≤ 2 * |s| := by
        rcases le_total 0 s with hs0 | hs0
        · have hs_le : s ≤ L k := by linarith [abs_of_nonneg hs0]
          have h1 := (intervalIntegral.integral_add_adjacent_intervals
            (hint_ηs 0 s ⟨le_rfl, hLk.le⟩ ⟨hs0, hs_le⟩)
            (hint_ηs s (L k) ⟨hs0, hs_le⟩ ⟨hLk.le, le_rfl⟩)).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals
            (hint_η 0 (L k - s) ⟨le_rfl, hLk.le⟩ ⟨by linarith, by linarith⟩)
            (hint_η (L k - s) (L k) ⟨by linarith, by linarith⟩ ⟨hLk.le, le_rfl⟩)).symm
          have hmid : (∫ v in s..(L k), η_s (verticalFlow α v (x k))) =
              ∫ u in (0 : ℝ)..(L k - s), η (verticalFlow α u (x k)) := by
            have hsub_s := intervalIntegral.integral_comp_add_right
              (fun v ↦ η_s (verticalFlow α v (x k))) s (a := (0 : ℝ)) (b := L k - s)
            rw [zero_add, sub_add_cancel] at hsub_s
            rw [← hsub_s]
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ L k - s)] at hu
            exact hshift_eq u ⟨hu.1, by linarith [hu.2]⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hb1 : |∫ v in (0 : ℝ)..s, η_s (verticalFlow α v (x k))| ≤ 1 * |s - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun v _ ↦ hηs_norm _
          have hb2 : |∫ u in (L k - s)..(L k), η (verticalFlow α u (x k))| ≤
              1 * |L k - (L k - s)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hη_norm _
          rw [h1, h2, hmid]
          have hcancel :
              (∫ v in (0 : ℝ)..s, η_s (verticalFlow α v (x k))) +
                (∫ u in (0 : ℝ)..(L k - s), η (verticalFlow α u (x k))) -
              ((∫ u in (0 : ℝ)..(L k - s), η (verticalFlow α u (x k))) +
                ∫ u in (L k - s)..(L k), η (verticalFlow α u (x k))) =
              (∫ v in (0 : ℝ)..s, η_s (verticalFlow α v (x k))) -
                ∫ u in (L k - s)..(L k), η (verticalFlow α u (x k)) := by ring
          rw [hcancel]
          calc |(∫ v in (0 : ℝ)..s, η_s (verticalFlow α v (x k))) -
                  ∫ u in (L k - s)..(L k), η (verticalFlow α u (x k))|
              ≤ |∫ v in (0 : ℝ)..s, η_s (verticalFlow α v (x k))| +
                  |∫ u in (L k - s)..(L k), η (verticalFlow α u (x k))| := abs_sub _ _
            _ ≤ 1 * |s - 0| + 1 * |L k - (L k - s)| := add_le_add hb1 hb2
            _ = 2 * |s| := by simp [sub_sub_cancel]; ring
        · let a : ℝ := -s
          have ha0 : 0 ≤ a := neg_nonneg.mpr hs0
          have ha_le : a ≤ L k := by
            have : |s| = a := abs_of_nonpos hs0
            linarith
          have h1 := (intervalIntegral.integral_add_adjacent_intervals
            (hint_ηs 0 (L k - a) ⟨le_rfl, hLk.le⟩ ⟨by linarith, by linarith⟩)
            (hint_ηs (L k - a) (L k) ⟨by linarith, by linarith⟩ ⟨hLk.le, le_rfl⟩)).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals
            (hint_η 0 a ⟨le_rfl, hLk.le⟩ ⟨ha0, ha_le⟩)
            (hint_η a (L k) ⟨ha0, ha_le⟩ ⟨hLk.le, le_rfl⟩)).symm
          have hmid : (∫ v in (0 : ℝ)..(L k - a), η_s (verticalFlow α v (x k))) =
              ∫ u in a..(L k), η (verticalFlow α u (x k)) := by
            have hsub_s := intervalIntegral.integral_comp_add_right
              (fun v ↦ η_s (verticalFlow α v (x k))) s (a := a) (b := L k)
            have ha_add : a + s = 0 := neg_add_cancel s
            have hL_add : L k + s = L k - a := by dsimp only [a]; ring
            rw [ha_add, hL_add] at hsub_s
            rw [← hsub_s]
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [Set.uIcc_of_le ha_le] at hu
            exact hshift_eq u ⟨by linarith [hu.1], hu.2⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hb1 : |∫ v in (L k - a)..(L k), η_s (verticalFlow α v (x k))| ≤
              1 * |L k - (L k - a)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun v _ ↦ hηs_norm _
          have hb2 : |∫ u in (0 : ℝ)..a, η (verticalFlow α u (x k))| ≤ 1 * |a - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hη_norm _
          rw [h1, h2, hmid]
          have hcancel :
              (∫ u in a..(L k), η (verticalFlow α u (x k))) +
                (∫ v in (L k - a)..(L k), η_s (verticalFlow α v (x k))) -
              ((∫ u in (0 : ℝ)..a, η (verticalFlow α u (x k))) +
                ∫ u in a..(L k), η (verticalFlow α u (x k))) =
              (∫ v in (L k - a)..(L k), η_s (verticalFlow α v (x k))) -
                ∫ u in (0 : ℝ)..a, η (verticalFlow α u (x k)) := by ring
          rw [hcancel]
          calc |(∫ v in (L k - a)..(L k), η_s (verticalFlow α v (x k))) -
                  ∫ u in (0 : ℝ)..a, η (verticalFlow α u (x k))|
              ≤ |∫ v in (L k - a)..(L k), η_s (verticalFlow α v (x k))| +
                  |∫ u in (0 : ℝ)..a, η (verticalFlow α u (x k))| := abs_sub _ _
            _ ≤ 1 * |L k - (L k - a)| + 1 * |a - 0| := add_le_add hb1 hb2
            _ = 2 * |s| := by
                have habs : |a| = |s| := by simp [a]
                simp [sub_sub_cancel, habs]; ring
      calc (1 / L k) * |(∫ v in (0 : ℝ)..(L k), η_s (verticalFlow α v (x k))) -
              (∫ u in (0 : ℝ)..(L k), η (verticalFlow α u (x k)))|
          ≤ (1 / L k) * (2 * |s|) := mul_le_mul_of_nonneg_left hdiff_le (one_div_pos.mpr hLk).le
        _ = (2 * |s|) / L k := by ring
    have hint_eq : (∫ y, η_s y ∂(σ : Measure S₀)) = ∫ y, η y ∂(σ : Measure S₀) :=
      sub_eq_zero.mp (tendsto_nhds_unique (hlim_ηs.sub hlim_η) hdiff_zero)
    have hF_img_meas : MeasurableSet (verticalFlow α s '' F) :=
      measurableSet_image_verticalFlow α s hF_closed.measurableSet hF_dom
    have hreal_le : ((σ : Measure S₀) (verticalFlow α s '' F)).toReal ≤
        ((σ : Measure S₀) U).toReal := by
      have h1 : ((σ : Measure S₀) (verticalFlow α s '' F)).toReal ≤
          ∫ y, η_s y ∂(σ : Measure S₀) := by
        have hind : ∫ y, (verticalFlow α s '' F).indicator (fun _ ↦ (1 : ℝ)) y ∂(σ : Measure S₀) =
            ((σ : Measure S₀) (verticalFlow α s '' F)).toReal := by
          rw [integral_indicator hF_img_meas, setIntegral_const, smul_eq_mul, mul_one]; rfl
        rw [← hind]
        exact integral_mono ((integrable_const (1 : ℝ)).indicator hF_img_meas)
          (ηs_bc.integrable _) hηs_ge_F
      have h2 : ∫ y, η y ∂(σ : Measure S₀) ≤ ((σ : Measure S₀) U).toReal := by
        have hind : ∫ y, U.indicator (fun _ ↦ (1 : ℝ)) y ∂(σ : Measure S₀) =
            ((σ : Measure S₀) U).toReal := by
          rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
          rfl
        rw [← hind]
        exact integral_mono (η_bc.integrable _)
          ((integrable_const (1 : ℝ)).indicator hU_open.measurableSet) hη_le_U
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ (verticalFlow α s '' F)),
      ← ENNReal.ofReal_toReal (measure_ne_top _ U)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hmeas_le : ∀ (s : ℝ) {E : Set S₀}, MeasurableSet E →
      (∀ y ∈ E, (s, y) ∈ verticalFlowDomain α) →
      (σ : Measure S₀) (verticalFlow α s '' E) ≤ (σ : Measure S₀) E := by
    intro s E hE_meas hE_dom
    let E' : Set S₀ := verticalFlow α s '' E
    have hE'_meas : MeasurableSet E' := measurableSet_image_verticalFlow α s hE_meas hE_dom
    rw [hE'_meas.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ E')]
    refine iSup_le fun K ↦ iSup_le fun hKE' ↦ iSup_le fun hK_closed ↦ ?_
    have hK_dom : ∀ z ∈ K, (-s, z) ∈ verticalFlowDomain α := by
      intro z hzK
      obtain ⟨y, hyE, rfl⟩ := hKE' hzK
      exact neg_mem_verticalFlowDomain α (hE_dom y hyE)
    let F : Set S₀ := verticalFlow α (-s) '' K
    have hF_closed : IsClosed F :=
      (hK_closed.isCompact.image_of_continuousOn
        ((continuousOn_verticalFlow α).comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz ↦ hK_dom z hz)).isClosed
    have hFE : F ⊆ E := by
      rintro _ ⟨z, hzK, rfl⟩
      obtain ⟨y, hyE, rfl⟩ := hKE' hzK
      rwa [verticalFlow_neg_verticalFlow α (hE_dom y hyE)]
    have himg_F : verticalFlow α s '' F = K := by
      ext z; constructor
      · rintro ⟨_, ⟨w, hwK, rfl⟩, rfl⟩
        have hinv := verticalFlow_neg_verticalFlow α (hK_dom w hwK)
        rw [neg_neg] at hinv
        rwa [hinv]
      · intro hzK
        refine ⟨verticalFlow α (-s) z, ⟨z, hzK, rfl⟩, ?_⟩
        have hinv := verticalFlow_neg_verticalFlow α (hK_dom z hzK)
        rwa [neg_neg] at hinv
    calc (σ : Measure S₀) K
        = (σ : Measure S₀) (verticalFlow α s '' F) := by rw [himg_F]
      _ ≤ (σ : Measure S₀) F := hclosed_le s hF_closed (fun y hy ↦ hE_dom y (hFE hy))
      _ ≤ (σ : Measure S₀) E := measure_mono hFE
  intro s E hE_meas hE_dom
  let E' : Set S₀ := verticalFlow α s '' E
  have hE'_meas : MeasurableSet E' := measurableSet_image_verticalFlow α s hE_meas hE_dom
  have hE'_dom : ∀ z ∈ E', (-s, z) ∈ verticalFlowDomain α := by
    rintro _ ⟨y, hyE, rfl⟩
    exact neg_mem_verticalFlowDomain α (hE_dom y hyE)
  have hback : verticalFlow α (-s) '' E' = E := by
    ext y; constructor
    · rintro ⟨_, ⟨w, hwE, rfl⟩, rfl⟩
      rwa [verticalFlow_neg_verticalFlow α (hE_dom w hwE)]
    · intro hyE
      exact ⟨verticalFlow α s y, ⟨y, hyE, rfl⟩, verticalFlow_neg_verticalFlow α (hE_dom y hyE)⟩
  exact le_antisymm (hmeas_le s hE_meas hE_dom)
    (by simpa only [hback] using hmeas_le (-s) hE'_meas hE'_dom)

/-- **Uniform Vertical Birkhoff Convergence**: for a Teichmüller-geodesically recurrent translation
structure `α₁` and any continuous function `ψ : S₀ → ℝ` vanishing on `Set.range p₀` with
`∫ ψ ∂(areaMeasure α₁) = 0`, the Birkhoff averages along all sufficiently long vertical trajectory
segments of `α₁` are uniformly smaller than any prescribed `ε > 0`. -/
theorem tendsto_uniform_verticalBirkhoff_zero [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {α₁ : TranslationStructure S₀ p₀ κ} {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {t₀ : T}
    (hrec : IsGeodesicRecurrentTo α₁ β t₀)
    {ψ : S₀ → ℝ} (hψ_cont : Continuous ψ) (hψ_sing : ∀ i : Fin m, ψ (p₀ i) = 0)
    (hψ_int : ∫ x, ψ x ∂(areaMeasure α₁) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ x : S₀,
      (∀ s ∈ Set.Icc (0 : ℝ) L, (s, x) ∈ verticalFlowDomain α₁) →
      |(1 / L) * ∫ s in (0 : ℝ)..L, ψ (verticalFlow α₁ s x)| < ε := by
  by_contra hnot
  push Not at hnot
  have hex_seq : ∀ n : ℕ, ∃ L : ℝ, (n : ℝ) + 1 ≤ L ∧ ∃ x : S₀,
      (∀ s ∈ Set.Icc (0 : ℝ) L, (s, x) ∈ verticalFlowDomain α₁) ∧
      ε ≤ |(1 / L) * ∫ s in (0 : ℝ)..L, ψ (verticalFlow α₁ s x)| := fun n ↦
    hnot ((n : ℝ) + 1) (by positivity)
  choose L hL_ge x hdom hge using hex_seq
  have hL_pos : ∀ n : ℕ, 0 < L n := fun n ↦ lt_of_lt_of_le (by positivity) (hL_ge n)
  let μ_seq : ℕ → ProbabilityMeasure S₀ := fun n ↦ empProbMeasure α₁ (L n) (hL_pos n) (x n) (hdom n)
  obtain ⟨σ, _, φ, hφ_mono, hlim, _⟩ := seqCompact_probMeasure_pair μ_seq μ_seq
  have hLφ_top : Tendsto (L ∘ φ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨Nat.ceil (max M 0), fun k hk ↦ by
      have h1 : M ≤ (φ k : ℝ) := by
        calc M ≤ max M 0 := le_max_left _ _
          _ ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
          _ ≤ (k : ℝ) := by exact_mod_cast hk
          _ ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
      change M ≤ L (φ k)
      linarith [hL_ge (φ k)]⟩
  have hσ_inv : IsLocalVerticalFlowInvariant α₁ (σ : Measure S₀) :=
    empLimit_isLocalVerticalFlowInvariant α₁ (fun k ↦ hL_pos (φ k)) hLφ_top
      (fun k ↦ hdom (φ k)) hlim
  let ψ_bc : BoundedContinuousFunction S₀ ℝ := BoundedContinuousFunction.mkOfCompact ⟨ψ, hψ_cont⟩
  have hlim_ψ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim ψ_bc
  have hlim_abs : Tendsto (fun k ↦
      |(1 / L (φ k)) * ∫ s in (0 : ℝ)..(L (φ k)), ψ (verticalFlow α₁ s (x (φ k)))|) atTop
      (𝓝 |∫ y, ψ y ∂(σ : Measure S₀)|) := by
    refine (continuous_abs.tendsto _).comp (hlim_ψ.congr fun k ↦ ?_)
    exact integral_empProbMeasure α₁ (hL_pos (φ k)) (hdom (φ k)) hψ_cont
  have habs_ge : ε ≤ |∫ y, ψ y ∂(σ : Measure S₀)| :=
    ge_of_tendsto hlim_abs (Eventually.of_forall fun k ↦ hge (φ k))
  let σ_reg : Measure S₀ := (σ : Measure S₀).restrict (Set.range p₀)ᶜ
  have hrange_meas : MeasurableSet (Set.range p₀) := (Set.finite_range p₀).measurableSet
  have hint_eq_reg : (∫ y, ψ y ∂(σ : Measure S₀)) = ∫ y, ψ y ∂σ_reg := by
    have hsplit : (∫ y in Set.range p₀, ψ y ∂(σ : Measure S₀)) +
        (∫ y in (Set.range p₀)ᶜ, ψ y ∂(σ : Measure S₀)) = ∫ y, ψ y ∂(σ : Measure S₀) :=
      integral_add_compl hrange_meas (ψ_bc.integrable (σ : Measure S₀))
    have hzero : ∫ y in Set.range p₀, ψ y ∂(σ : Measure S₀) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        obtain ⟨i, rfl⟩ := hy; exact hψ_sing i
    change ∫ y, ψ y ∂(σ : Measure S₀) = ∫ y in (Set.range p₀)ᶜ, ψ y ∂(σ : Measure S₀)
    linarith [hsplit, hzero]
  have hint_zero : ∫ y, ψ y ∂(σ : Measure S₀) = 0 := by
    rw [hint_eq_reg]
    by_cases hmass : σ_reg Set.univ = 0
    · have h0 : σ_reg = 0 := Measure.measure_univ_eq_zero.mp hmass
      rw [h0, integral_zero_measure]
    · have hlt_top : σ_reg Set.univ ≠ ⊤ := measure_ne_top σ_reg Set.univ
      let σ_norm : Measure S₀ := (σ_reg Set.univ)⁻¹ • σ_reg
      have hprob : IsProbabilityMeasure σ_norm := ⟨by
        simp only [σ_norm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hmass hlt_top⟩
      have hinv : IsLocalVerticalFlowInvariant α₁ σ_norm :=
        isLocalVerticalFlowInvariant_smul
          (isLocalVerticalFlowInvariant_restrict_compl_range hσ_inv) _
      have hsing : σ_norm (Set.range p₀) = 0 := by
        simp only [σ_norm, σ_reg, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.restrict_apply hrange_meas, Set.inter_compl_self, measure_empty, mul_zero]
      have heq_norm : σ_norm = normAreaMeasure α₁ :=
        eq_normAreaMeasure_of_localVerticalFlowInvariant hp₀ hβ hrec hinv hsing
      have hreg_eq : σ_reg = σ_reg Set.univ • normAreaMeasure α₁ := by
        rw [← heq_norm, smul_smul, ENNReal.mul_inv_cancel hmass hlt_top, one_smul]
      rw [hreg_eq, integral_smul_measure, smul_eq_mul, normAreaMeasure_def,
        integral_smul_measure, smul_eq_mul, hψ_int, mul_zero, mul_zero]
  rw [hint_zero, abs_zero] at habs_ge
  linarith

end Dynamics

end
