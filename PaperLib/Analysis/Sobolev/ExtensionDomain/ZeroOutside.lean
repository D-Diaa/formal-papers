module

public import TauCeti.Analysis.Sobolev.W1p.Restriction

import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Zero-Outside Sobolev Subspace

This module defines the linear subspace `Sobolev.zeroOutsideSubmodule mu U Omega p` of
`W^{1,p}(Omega, mu)` consisting of classes admitting a continuous representative on `Omega`
vanishing pointwise on `Omega \ U`, together with vanishing of its weak gradient off `U`, norm
preservation under restriction to `Omega ∩ U`, and exact disjoint-support `p`-norm additivity for
finite exponents `1 ≤ p < ∞`.

## Main declarations

* `Sobolev.zeroOutsideSubmodule`, `Sobolev.zeroOutsideSubmodule_def`,
  `Sobolev.mem_zeroOutsideSubmodule_iff`, `Sobolev.zeroOutsideSubmodule_mono`: subspace of
  `W^{1,p}(Ω, μ)` functions admitting continuous representatives on `Ω` vanishing on `Ω \ U`,
  and monotonicity in `U`.
* `Sobolev.value_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule`,
  `Sobolev.gradient_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule`,
  `Sobolev.eq_zero_of_mem_zeroOutsideSubmodule_of_disjoint`: almost-everywhere vanishing of both
  the value and weak gradient on `Ω \ U` (`1 ≤ p < ∞`), and triviality when `U` is disjoint
  from `Ω`.
* `Sobolev.enorm_restrictL_inter_of_mem_zeroOutsideSubmodule`,
  `Sobolev.norm_restrictL_inter_of_mem_zeroOutsideSubmodule`,
  `Sobolev.norm_sum_smul_rpow_of_pairwise_disjoint`: preservation of the `W^{1,p}` norm under
  restriction to `Ω ∩ U` (for open `U`) and exact additivity of `‖∑ αᵢ • uᵢ‖ ^ p` over pairwise
  disjoint open sets `Uᵢ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Sobolev

section General

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

/-- Subspace of `W^{1,p}(Omega, mu)` functions admitting a continuous representative on `Omega`
that vanishes everywhere on `Omega \ U`. -/
def zeroOutsideSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (U : Set E)
    (Omega : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (W1p mu Omega p) where
  carrier :=
    {u : W1p mu Omega p | ∃ f : E → ℝ, ContinuousOn f (Omega : Set E) ∧
      (∀ x ∈ (Omega : Set E) \ U, f x = 0) ∧
      (W1p.value u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] f}
  zero_mem' := ⟨0, continuousOn_const, fun _ _ ↦ rfl, by
    simpa only [← W1p.valueL_apply, map_zero] using
      Lp.coeFn_zero ℝ p (mu.restrict (Omega : Set E))⟩
  add_mem' := by
    rintro u v ⟨f, hf_cont, hf_zero, hf_ae⟩ ⟨g, hg_cont, hg_zero, hg_ae⟩
    refine ⟨f + g, hf_cont.add hg_cont, fun x hx ↦ ?_, (W1p.value_add_ae u v).trans ?_⟩
    · simp [hf_zero x hx, hg_zero x hx]
    · exact hf_ae.add hg_ae
  smul_mem' := by
    rintro c u ⟨f, hf_cont, hf_zero, hf_ae⟩
    refine ⟨c • f, continuousOn_const.smul hf_cont, fun x hx ↦ ?_,
      (W1p.value_smul_ae c u).trans ?_⟩
    · simp [hf_zero x hx]
    · exact hf_ae.fun_comp (c * ·)

/-- Definitional unfolding of `Sobolev.zeroOutsideSubmodule`. -/
theorem zeroOutsideSubmodule_def (mu : Measure E) [mu.IsAddHaarMeasure] (U : Set E)
    (Omega : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (zeroOutsideSubmodule mu U Omega p : Set (W1p mu Omega p)) =
      {u : W1p mu Omega p | ∃ f : E → ℝ, ContinuousOn f (Omega : Set E) ∧
        (∀ x ∈ (Omega : Set E) \ U, f x = 0) ∧
        (W1p.value u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] f} := by
  rfl

/-- Membership characterization for `Sobolev.zeroOutsideSubmodule`. -/
@[simp, grind =]
theorem mem_zeroOutsideSubmodule_iff {mu : Measure E} [mu.IsAddHaarMeasure] {U : Set E}
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : W1p mu Omega p} :
    u ∈ zeroOutsideSubmodule mu U Omega p ↔
      ∃ f : E → ℝ, ContinuousOn f (Omega : Set E) ∧
        (∀ x ∈ (Omega : Set E) \ U, f x = 0) ∧
        (W1p.value u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] f :=
  Iff.rfl

/-- Monotonicity of `Sobolev.zeroOutsideSubmodule` with respect to `U`. -/
theorem zeroOutsideSubmodule_mono {mu : Measure E} [mu.IsAddHaarMeasure] {U V : Set E}
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hUV : U ⊆ V) :
    zeroOutsideSubmodule mu U Omega p ≤ zeroOutsideSubmodule mu V Omega p := by
  rintro u ⟨f, hf_cont, hf_zero, hf_ae⟩
  exact ⟨f, hf_cont, fun x hx ↦ hf_zero x ⟨hx.1, fun hxU ↦ hx.2 (hUV hxU)⟩, hf_ae⟩

/-- Any member of `Sobolev.zeroOutsideSubmodule` has value vanishing almost everywhere on
`Omega \ U` (without measurability assumptions on `U`). -/
theorem value_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule {mu : Measure E}
    [mu.IsAddHaarMeasure] {U : Set E} {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : W1p mu Omega p} (hu : u ∈ zeroOutsideSubmodule mu U Omega p) :
    ∀ᵐ x ∂mu.restrict ((Omega : Set E) \ U), W1p.value u x = 0 := by
  obtain ⟨f, hf_cont, hf_zero, hf_ae⟩ := hu
  let V : Set E := (Omega : Set E) ∩ f ⁻¹' ({(0 : ℝ)}ᶜ)
  have hV : IsOpen V := hf_cont.isOpen_inter_preimage Omega.isOpen isClosed_singleton.isOpen_compl
  let Z : Set E := (Omega : Set E) \ V
  have hZ_meas : MeasurableSet Z := Omega.isOpen.measurableSet.diff hV.measurableSet
  have hZ_sub : Z ⊆ (Omega : Set E) := sdiff_subset
  have hsdiff_sub : (Omega : Set E) \ U ⊆ Z := by
    intro x hx
    refine ⟨hx.1, fun hxV ↦ ?_⟩
    exact hxV.2 (hf_zero x hx)
  have haeZ : ∀ᵐ x ∂mu.restrict Z, W1p.value u x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hZ_sub hf_ae, ae_restrict_mem hZ_meas]
      with x hx_ae hxZ
    rw [hx_ae]
    by_contra hne
    exact hxZ.2 ⟨hxZ.1, hne⟩
  exact ae_restrict_of_ae_restrict_of_subset hsdiff_sub haeZ

end General

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `1 ≤ p < ∞`, any member of `Sobolev.zeroOutsideSubmodule` has weak gradient vanishing
almost everywhere on `Omega \ U`. -/
theorem gradient_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule {mu : Measure E}
    [mu.IsAddHaarMeasure] {U : Set E} {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {u : W1p mu Omega p} (hu : u ∈ zeroOutsideSubmodule mu U Omega p) :
    ∀ᵐ x ∂mu.restrict ((Omega : Set E) \ U), W1p.gradient u x = 0 := by
  have hval := value_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule hu
  have hlev := ae_restrict_of_ae_restrict_of_subset (sdiff_subset : (Omega : Set E) \ U ⊆ Omega)
    (W1p.gradient_ae_eq_zero_on_level_set hp u 0)
  filter_upwards [hval, hlev] with x hvx hlx
  exact hlx hvx

/-- If `U` is disjoint from `Omega`, the only member of `Sobolev.zeroOutsideSubmodule` is `0`. -/
theorem eq_zero_of_mem_zeroOutsideSubmodule_of_disjoint {mu : Measure E} [mu.IsAddHaarMeasure]
    {U : Set E} {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hdisj : Disjoint U (Omega : Set E))
    {u : W1p mu Omega p} (hu : u ∈ zeroOutsideSubmodule mu U Omega p) :
    u = 0 := by
  have hsdiff : (Omega : Set E) \ U = (Omega : Set E) := hdisj.symm.sdiff_eq_left
  have hval_ae : ∀ᵐ x ∂mu.restrict (Omega : Set E), W1p.value u x = 0 :=
    ae_restrict_of_ae_restrict_of_subset hsdiff.ge
      (value_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule hu)
  have hgrad_ae : ∀ᵐ x ∂mu.restrict (Omega : Set E), W1p.gradient u x = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (le_rfl : Omega ≤ Omega) hval_ae
  apply W1p.ext
  · rw [← W1p.valueL_apply u, ← W1p.valueL_apply 0, map_zero]
    apply Lp.ext
    filter_upwards [hval_ae, Lp.coeFn_zero ℝ p (mu.restrict (Omega : Set E))] with x hx1 hx2
    rw [W1p.valueL_apply, hx1, hx2, Pi.zero_apply]
  · rw [← W1p.gradientL_apply u, ← W1p.gradientL_apply 0, map_zero]
    apply Lp.ext
    filter_upwards [hgrad_ae, Lp.coeFn_zero E p (mu.restrict (Omega : Set E))] with x hx1 hx2
    rw [W1p.gradientL_apply, hx1, hx2, Pi.zero_apply]

/-- For `1 ≤ p < ∞` and open `U`, restricting `u ∈ zeroOutsideSubmodule mu U Omega p` to
`Omega ∩ U` preserves its `ℝ≥0∞`-norm `‖·‖ₑ`. -/
theorem enorm_restrictL_inter_of_mem_zeroOutsideSubmodule {mu : Measure E}
    [mu.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {u : W1p mu Omega p} (hu : u ∈ zeroOutsideSubmodule mu U Omega p) :
    ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
      inter_subset_left) u‖ₑ = ‖u‖ₑ := by
  let O : Opens E := ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩
  have hO : O ≤ Omega := inter_subset_left
  let uO : W1p mu O p := W1p.restrictL hO u
  have hJ_sdiff : ∀ᵐ x ∂mu.restrict ((Omega : Set E) \ U),
      (u : Sobolev1JetLp mu Omega p) x = 0 := by
    have hval := value_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule hu
    have hgrad := gradient_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule hp hu
    have hcoe := ae_restrict_of_ae_restrict_of_subset (sdiff_subset : (Omega : Set E) \ U ⊆ Omega)
      (W1p.coe_ae_eq_toLp_value_gradient u)
    filter_upwards [hval, hgrad, hcoe] with x hv hg hc
    rw [hc, hv, hg]
    rfl
  have hJ_O : (uO : Sobolev1JetLp mu O p) =ᵐ[mu.restrict (O : Set E)]
      (u : Sobolev1JetLp mu Omega p) := by
    have hcoe_u := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : (O : Set E) ⊆ Omega)
      (W1p.coe_ae_eq_toLp_value_gradient u)
    filter_upwards [W1p.coe_ae_eq_toLp_value_gradient uO, hcoe_u,
      W1p.value_restrictL_ae hO u, W1p.gradient_restrictL_ae hO u] with x h1 h2 hv hg
    rw [h1, h2, hv, hg]
  have hind : (O : Set E).indicator (u : Sobolev1JetLp mu Omega p) =ᵐ[mu.restrict (Omega : Set E)]
      (u : Sobolev1JetLp mu Omega p) := by
    have hsdiff_meas : MeasurableSet ((Omega : Set E) \ U) :=
      Omega.isOpen.measurableSet.diff hU.measurableSet
    have hsdiff_ae : ∀ᵐ x ∂mu, x ∈ (Omega : Set E) \ U →
        (u : Sobolev1JetLp mu Omega p) x = 0 :=
      (ae_restrict_iff' hsdiff_meas).1 hJ_sdiff
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet,
      hsdiff_ae.filter_mono ae_restrict_le] with x hxΩ hx_sdiff
    by_cases hxU : x ∈ U
    · exact indicator_of_mem (s := (O : Set E)) ⟨hxΩ, hxU⟩ _
    · rw [indicator_of_notMem (s := (O : Set E)) (fun hxO ↦ hxU hxO.2), hx_sdiff ⟨hxΩ, hxU⟩]
  have heLp_eq : eLpNorm (uO : Sobolev1JetLp mu O p) p (mu.restrict (O : Set E)) =
      eLpNorm (u : Sobolev1JetLp mu Omega p) p (mu.restrict (Omega : Set E)) := by
    calc eLpNorm (uO : Sobolev1JetLp mu O p) p (mu.restrict (O : Set E))
        = eLpNorm (u : Sobolev1JetLp mu Omega p) p (mu.restrict (O : Set E)) :=
          eLpNorm_congr_ae hJ_O
      _ = eLpNorm (u : Sobolev1JetLp mu Omega p) p
            ((mu.restrict (Omega : Set E)).restrict (O : Set E)) := by
          rw [Measure.restrict_restrict O.isOpen.measurableSet, inter_eq_left.2 hO]
      _ = eLpNorm ((O : Set E).indicator (u : Sobolev1JetLp mu Omega p)) p
            (mu.restrict (Omega : Set E)) :=
          (eLpNorm_indicator_eq_eLpNorm_restrict O.isOpen.measurableSet.nullMeasurableSet).symm
      _ = eLpNorm (u : Sobolev1JetLp mu Omega p) p (mu.restrict (Omega : Set E)) :=
          eLpNorm_congr_ae hind
  change ‖(uO : Sobolev1JetLp mu O p)‖ₑ = ‖(u : Sobolev1JetLp mu Omega p)‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, Lp.norm_def, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact heLp_eq

/-- For `1 ≤ p < ∞` and open `U`, restricting `u ∈ zeroOutsideSubmodule mu U Omega p` to
`Omega ∩ U` preserves its norm `‖·‖`. -/
theorem norm_restrictL_inter_of_mem_zeroOutsideSubmodule {mu : Measure E}
    [mu.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {u : W1p mu Omega p} (hu : u ∈ zeroOutsideSubmodule mu U Omega p) :
    ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
      inter_subset_left) u‖ = ‖u‖ := by
  have h := congrArg ENNReal.toReal
    (enorm_restrictL_inter_of_mem_zeroOutsideSubmodule hU hp hu)
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using h

/-- **Exact disjoint-support `p`-norm additivity.** For `1 ≤ p < ∞`, pairwise disjoint open sets
`U : Fin m → Set E`, functions `u i ∈ zeroOutsideSubmodule mu (U i) Omega p`, and scalars
`α : Fin m → ℝ`,
`‖∑ i, α i • u i‖ ^ p.toReal = ∑ i, |α i| ^ p.toReal * ‖u i‖ ^ p.toReal`. -/
theorem norm_sum_smul_rpow_of_pairwise_disjoint {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : ℕ}
    {U : Fin m → Set E} (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Function.onFun Disjoint U))
    {u : Fin m → W1p mu Omega p} (hu : ∀ i, u i ∈ zeroOutsideSubmodule mu (U i) Omega p)
    (α : Fin m → ℝ) :
    ‖∑ i : Fin m, α i • u i‖ ^ p.toReal = ∑ i : Fin m, |α i| ^ p.toReal * ‖u i‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let J : Fin m → Sobolev1JetLp mu Omega p := fun i ↦ (u i : Sobolev1JetLp mu Omega p)
  let Jsum : Sobolev1JetLp mu Omega p := ∑ i : Fin m, α i • J i
  have hJsum_coe : ((∑ i : Fin m, α i • u i : W1p mu Omega p) : Sobolev1JetLp mu Omega p) =
      Jsum := by
    change ((∑ i : Fin m, α i • u i : W1p mu Omega p) : Sobolev1JetLp mu Omega p) =
      ∑ i : Fin m, α i • (u i : Sobolev1JetLp mu Omega p)
    simp only [Submodule.coe_sum, SetLike.val_smul]
  have hJ_zero : ∀ i : Fin m, ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∉ U i → J i x = 0 := by
    intro i
    have hsdiff : ∀ᵐ x ∂mu.restrict ((Omega : Set E) \ U i), J i x = 0 := by
      have hval := value_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule (hu i)
      have hgrad := gradient_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule hp (hu i)
      have hcoe := ae_restrict_of_ae_restrict_of_subset
        (sdiff_subset : (Omega : Set E) \ U i ⊆ Omega) (W1p.coe_ae_eq_toLp_value_gradient (u i))
      filter_upwards [hval, hgrad, hcoe] with x hv hg hc
      rw [hc, hv, hg]
      rfl
    have hmeas : MeasurableSet ((Omega : Set E) \ U i) :=
      Omega.isOpen.measurableSet.diff (hU i).measurableSet
    have h_ae := (ae_restrict_iff' hmeas).1 hsdiff
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, ae_restrict_of_ae h_ae]
      with x hxΩ hx_sdiff hxnot
    exact hx_sdiff ⟨hxΩ, hxnot⟩
  have hJ_sum_ae : (Jsum : E → Sobolev1Jet E) =ᵐ[mu.restrict (Omega : Set E)]
      fun x ↦ ∑ i : Fin m, α i • J i x := by
    have h1 := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m ↦ α i • J i)
    have h2 : ∀ i : Fin m, ∀ᵐ x ∂mu.restrict (Omega : Set E),
        (α i • J i : Sobolev1JetLp mu Omega p) x = α i • J i x :=
      fun i ↦ Lp.coeFn_smul (α i) (J i)
    filter_upwards [h1, ae_all_iff.2 h2] with x hx1 hx2
    rw [hx1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hx2 i
  have hpt : (fun x ↦ ‖Jsum x‖ ^ p.toReal) =ᵐ[mu.restrict (Omega : Set E)]
      fun x ↦ ∑ i : Fin m, |α i| ^ p.toReal * ‖J i x‖ ^ p.toReal := by
    filter_upwards [hJ_sum_ae, ae_all_iff.2 hJ_zero] with x hx_sum hx_zero
    rw [hx_sum]
    by_cases hex : ∃ i₀ : Fin m, x ∈ U i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have hother : ∀ j : Fin m, j ≠ i₀ → J j x = 0 := fun j hj ↦
        hx_zero j fun hxj ↦ (hdisj hj).le_bot ⟨hxj, hi₀⟩
      have hsum_single : (∑ i : Fin m, α i • J i x) = α i₀ • J i₀ x :=
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hother j hj, smul_zero])
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
      have hrhs_single : (∑ i : Fin m, |α i| ^ p.toReal * ‖J i x‖ ^ p.toReal) =
          |α i₀| ^ p.toReal * ‖J i₀ x‖ ^ p.toReal :=
        Finset.sum_eq_single i₀
          (fun j _ hj ↦ by rw [hother j hj, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero])
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
      rw [hsum_single, hrhs_single, norm_smul, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    · push Not at hex
      have hall : ∀ i : Fin m, J i x = 0 := fun i ↦ hx_zero i (hex i)
      simp [hall, Real.zero_rpow hp_pos.ne']
  have hint : ∀ i : Fin m,
      Integrable (fun x ↦ |α i| ^ p.toReal * ‖J i x‖ ^ p.toReal) (mu.restrict (Omega : Set E)) :=
    fun i ↦ ((Lp.memLp (J i)).integrable_norm_rpow hp0 hp).const_mul _
  calc ‖∑ i : Fin m, α i • u i‖ ^ p.toReal
      = ‖Jsum‖ ^ p.toReal := by
          change ‖((∑ i : Fin m, α i • u i : W1p mu Omega p) : Sobolev1JetLp mu Omega p)‖ ^
            p.toReal = _
          rw [hJsum_coe]
    _ = ∫ x in Omega, ‖Jsum x‖ ^ p.toReal ∂mu :=
        (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp Jsum).symm
    _ = ∫ x in Omega, ∑ i : Fin m, |α i| ^ p.toReal * ‖J i x‖ ^ p.toReal ∂mu :=
        integral_congr_ae hpt
    _ = ∑ i : Fin m, ∫ x in Omega, |α i| ^ p.toReal * ‖J i x‖ ^ p.toReal ∂mu :=
        integral_finsetSum Finset.univ fun i _ ↦ hint i
    _ = ∑ i : Fin m, |α i| ^ p.toReal * ∫ x in Omega, ‖J i x‖ ^ p.toReal ∂mu := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_const_mul _ _
    _ = ∑ i : Fin m, |α i| ^ p.toReal * ‖u i‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (J i)]
        rfl

end FiniteDim

end Sobolev

end
