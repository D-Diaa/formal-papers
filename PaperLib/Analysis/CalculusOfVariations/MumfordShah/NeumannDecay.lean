/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.EnergyForm.HyperplaneReflection
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.Exhaustion
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation

/-!
# Sobolev Convex Upgrade, Neumann Hyperplane Reflection, and Morrey Decay

Dimension- and exponent-general elliptic PDE and Sobolev regularity tools on finite-dimensional
real inner product spaces:

1. **Convex `W^{1,p}` upgrade**: `PaperLib.MumfordShah.memLp_of_memWkpLoc_convex_finite_grad`
   upgrades a locally `L^p` function (`1 ≤ p < ∞`) on a bounded convex open set `Ω ⊆ E` whose
   weak Fréchet derivative lies in `L^p(Ω)` to global `L^p(Ω)` integrability via convex exhaustion
   and the Poincaré–Wirtinger inequality.
2. **Hyperplane even reflection in `W^{1,p}`**: `PaperLib.MumfordShah.exists_w1p_evenReflection`
   reflects an element of `W^{1,p}(U ∩ H)` evenly across a hyperplane `{x | ⟪x, ν⟫_ℝ = c₀}` into
   `W^{1,p}(U)` on any reflection-invariant open set `U`.
3. **Neumann hyperplane reflection**: `PaperLib.MumfordShah.exists_w1p_evenReflection_neumann`
   shows that the even reflection of a weak homogeneous Neumann solution of `-div(a ∇v) = 0` on
   `U ∩ H` satisfies `-div((reflectPrincipal ν c₀ a) ∇W) = 0` weakly on `U`.
4. **Small-oscillation Morrey gradient decay**:
   `PaperLib.MumfordShah.exists_morrey_gradient_decay_smallOsc` proves the Campanato–Morrey gradient
   energy decay `∫_{B_ρ(y)} ‖∇w‖² ≤ C₀ (ρ / r)^γ ∫_{B_r(y)} ‖∇w‖²` for any `γ ∈ (0, n + 1)`
   when `a` is uniformly close in operator norm to a constant uniformly elliptic matrix `A₀`.

## Main results

- `PaperLib.MumfordShah.memLp_of_memWkpLoc_convex_finite_grad`
- `PaperLib.MumfordShah.exists_w1p_evenReflection`
- `PaperLib.MumfordShah.exists_w1p_evenReflection_neumann`
- `PaperLib.MumfordShah.exists_morrey_gradient_decay_smallOsc`

## References

- M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 5.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics, Vol. 19,
  American Mathematical Society, 2010, Chapter 5.
-/

public section

namespace PaperLib.MumfordShah

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Upgrading `W^{1,p}_loc` with finite `L^p` gradient on a bounded convex open set -/

/-- On a bounded convex open set `Ω` in a finite-dimensional real inner product space `E`, for any
exponent `1 ≤ p < ∞`, any function `u` that is locally `L^p` on `Ω` and whose weak Fréchet
derivative `Du` belongs to `L^p(Ω)` belongs to `L^p(Ω)`. -/
theorem memLp_of_memWkpLoc_convex_finite_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hconv : Convex ℝ (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {u : E → ℝ}
    (hu_loc : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      MemLp u p (μ.restrict (V : Set E)))
    {Du : E → E →L[ℝ] ℝ} (hDu : TauCeti.HasWeakFDerivOn μ Ω u Du)
    (hDuLp : MemLp Du p (μ.restrict (Ω : Set E))) :
    MemLp u p (μ.restrict (Ω : Set E)) := by
  by_cases hne : (Ω : Set E).Nonempty
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    obtain ⟨V, hVmono, hVopen, hVconv, hVcompact, -, hVclosure, hVunion⟩ :=
      TauCeti.exists_seq_isOpen_convex_isCompact_closure_subset_iUnion_eq Ω.isOpen hconv
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀U : x₀ ∈ ⋃ n, V n := hVunion.symm ▸ hx₀
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hx₀U
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (hVopen n₀) x₀ hn₀
    set S : Set E := ball x₀ r₀
    have hSpos : μ S ≠ 0 := (measure_ball_pos μ x₀ hr₀).ne'
    have hSm : NullMeasurableSet S μ := isOpen_ball.measurableSet.nullMeasurableSet
    have hSΩ : S ⊆ (Ω : Set E) := hball.trans (subset_closure.trans (hVclosure n₀))
    have hOfin : μ (Ω : Set E) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
    have hSfin : μ S ≠ ⊤ := ne_top_of_le_ne_top hOfin (measure_mono hSΩ)
    have hSRpos : 0 < μ.real S := ENNReal.toReal_pos hSpos hSfin
    set c : ℝ := ⨍ y in S, u y ∂μ
    set K : ℝ := μ.real (ball (0 : E) 1) * diam (Ω : Set E) ^ (Module.finrank ℝ E + 1) /
        μ.real S
    -- On every exhausting convex piece `V n` (for `n ≥ n₀`), Poincaré–Wirtinger bounds `u - c`.
    have hpiece : ∀ n ≥ n₀, eLpNorm (fun x ↦ u x - c) p (μ.restrict (V n)) ≤
        ENNReal.ofReal K * eLpNorm Du p (μ.restrict (Ω : Set E)) := by
      intro n hn
      set Wn : Opens E := ⟨V n, hVopen n⟩
      have hWn_sub : (Wn : Set E) ⊆ Ω := subset_closure.trans (hVclosure n)
      obtain ⟨vn, hvn, hgn⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
        (hu_loc Wn (hVcompact n) (hVclosure n))
        (hDuLp.mono_measure (Measure.restrict_mono hWn_sub le_rfl))
        (hDu.mono hWn_sub)
      have hSVn : S ⊆ (Wn : Set E) := hball.trans (hVmono hn)
      have hvnS : TauCeti.W1p.value vn =ᵐ[μ.restrict S] u :=
        ae_mono (Measure.restrict_mono hSVn le_rfl) hvn
      have havg : (⨍ y in S, TauCeti.W1p.value vn y ∂μ) = c := by
        simp only [c, setAverage_eq, integral_congr_ae hvnS]
      have hPW := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex (hp := hp)
        (Omega := Wn) (hVconv n) (hb.subset hWn_sub) hSm hSVn hSpos vn
      rw [havg] at hPW
      have heq_lhs : eLpNorm (fun x ↦ u x - c) p (μ.restrict (V n)) =
          eLpNorm (fun x ↦ TauCeti.W1p.value vn x - c) p (μ.restrict (Wn : Set E)) :=
        eLpNorm_congr_ae (hvn.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      have hdiam : diam (Wn : Set E) ≤ diam (Ω : Set E) := diam_mono hWn_sub hb
      have hK_le : μ.real (ball (0 : E) 1) * diam (Wn : Set E) ^ (Module.finrank ℝ E + 1) /
          μ.real S ≤ K := by
        dsimp only [K]
        gcongr
      have hgrad_le : ‖TauCeti.W1p.gradient vn‖ₑ ≤ eLpNorm Du p (μ.restrict (Ω : Set E)) := by
        rw [Lp.eNorm_def]
        calc eLpNorm (TauCeti.W1p.gradient vn) p (μ.restrict (Wn : Set E))
            = eLpNorm Du p (μ.restrict (Wn : Set E)) := by
              refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
                (hDuLp.aestronglyMeasurable.mono_measure
                  (Measure.restrict_mono hWn_sub le_rfl)) ?_
              filter_upwards [hgn] with x hx
              rw [hx, LinearIsometryEquiv.norm_map]
          _ ≤ eLpNorm Du p (μ.restrict (Ω : Set E)) :=
              eLpNorm_mono_measure _ (Measure.restrict_mono hWn_sub le_rfl)
      rw [heq_lhs]
      exact hPW.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hK_le) hgrad_le)
    -- Upgrade to `Ω` via monotone convergence on `V (n + n₀)`.
    have hu_meas : AEStronglyMeasurable u (μ.restrict (Ω : Set E)) :=
      hDu.locallyIntegrableOn.aestronglyMeasurable
    have hsub_meas : AEStronglyMeasurable (fun x ↦ u x - c) (μ.restrict (Ω : Set E)) :=
      hu_meas.sub aestronglyMeasurable_const
    have hU_shift : (⋃ n, V (n + n₀)) = (Ω : Set E) := by
      refine Subset.antisymm (iUnion_subset fun n ↦ subset_closure.trans (hVclosure (n + n₀))) ?_
      rw [← hVunion]
      exact iUnion_subset fun n ↦ subset_iUnion_of_subset n (hVmono (Nat.le_add_right n n₀))
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
    have hpt_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hbound_top : eLpNorm (fun x ↦ u x - c) p (μ.restrict (Ω : Set E)) ≤
        ENNReal.ofReal K * eLpNorm Du p (μ.restrict (Ω : Set E)) := by
      have hmono_seq : Monotone (fun n ↦ V (n + n₀)) :=
        fun _ _ hab ↦ hVmono (Nat.add_le_add_right hab n₀)
      have hle_seq : ∀ n, ∫⁻ x in V (n + n₀), ‖u x - c‖ₑ ^ p.toReal ∂μ ≤
          (ENNReal.ofReal K * eLpNorm Du p (μ.restrict (Ω : Set E))) ^ p.toReal := by
        intro n
        have hmeas_n : AEStronglyMeasurable (fun x ↦ u x - c) (μ.restrict (V (n + n₀))) :=
          hsub_meas.mono_measure (Measure.restrict_mono
            (subset_closure.trans (hVclosure (n + n₀))) le_rfl)
        have hpn := hpiece (n + n₀) (Nat.le_add_left n₀ n)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_n] at hpn
        have hpow := ENNReal.rpow_le_rpow hpn hpt_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpt_pos.ne', ENNReal.rpow_one] at hpow
      have hlint_eq : ∫⁻ x in (Ω : Set E), ‖u x - c‖ₑ ^ p.toReal ∂μ =
          ⨆ n, ∫⁻ x in V (n + n₀), ‖u x - c‖ₑ ^ p.toReal ∂μ := by
        have hf_am : AEMeasurable (fun x ↦ ‖u x - c‖ₑ ^ p.toReal) (μ.restrict (Ω : Set E)) :=
          hsub_meas.eNorm.pow_const p.toReal
        have h_ind : ∀ n, ∫⁻ x in V (n + n₀), ‖u x - c‖ₑ ^ p.toReal ∂μ =
            ∫⁻ x in (Ω : Set E), (V (n + n₀)).indicator (fun y ↦ ‖u y - c‖ₑ ^ p.toReal) x ∂μ := by
          intro n
          rw [lintegral_indicator (hVopen (n + n₀)).measurableSet,
            Measure.restrict_restrict (hVopen (n + n₀)).measurableSet,
            inter_eq_self_of_subset_left (subset_closure.trans (hVclosure (n + n₀)))]
        simp_rw [h_ind]
        rw [← lintegral_iSup']
        · refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
          have hxU : x ∈ ⋃ n, V (n + n₀) := hU_shift.symm ▸ hx
          obtain ⟨m, hm⟩ := mem_iUnion.1 hxU
          refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
          · exact le_iSup_of_le m (by rw [indicator_of_mem hm])
          · by_cases hxn : x ∈ V (n + n₀)
            · rw [indicator_of_mem hxn]
            · rw [indicator_of_notMem hxn]; exact bot_le
        · intro n
          exact hf_am.indicator (hVopen (n + n₀)).measurableSet
        · exact Eventually.of_forall fun x a b hab ↦ by
            dsimp only
            by_cases hxa : x ∈ V (a + n₀)
            · rw [indicator_of_mem hxa, indicator_of_mem (hmono_seq hab hxa)]
            · rw [indicator_of_notMem hxa]; exact bot_le
      have hlint : ∫⁻ x in (Ω : Set E), ‖u x - c‖ₑ ^ p.toReal ∂μ ≤
          (ENNReal.ofReal K * eLpNorm Du p (μ.restrict (Ω : Set E))) ^ p.toReal :=
        hlint_eq ▸ iSup_le hle_seq
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hsub_meas]
      have hpow := ENNReal.rpow_le_rpow hlint (by positivity : 0 ≤ 1 / p.toReal)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hpt_pos.ne', ENNReal.rpow_one] at hpow
    have hsub_memLp : MemLp (fun x ↦ u x - c) p (μ.restrict (Ω : Set E)) :=
      hbound_top.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDuLp.eLpNorm_lt_top)
    have hconst_memLp : MemLp (fun _ : E ↦ c) p (μ.restrict (Ω : Set E)) :=
      let _ : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hOfin
      memLp_const c
    exact MemLp.ae_eq (Eventually.of_forall fun x ↦ by simp) (hsub_memLp.add hconst_memLp)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty]
    simp [MemLp]

/-! ### Even reflection in `W^{1,p}` and Neumann PDEs across a hyperplane -/

private lemma measure_hyperplane_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ν : E} (hν : ν ≠ 0) (c₀ : ℝ) :
    μ {x : E | ⟪x, ν⟫_ℝ = c₀} = 0 := by
  let shift : E := (c₀ / ‖ν‖ ^ 2) • ν
  have hpre : (fun x : E ↦ x - shift) ⁻¹' ((Submodule.span ℝ {ν})ᗮ : Set E) =
      {x : E | ⟪x, ν⟫_ℝ = c₀} := by
    ext x
    rw [mem_preimage, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hν)), sub_eq_zero]
    rfl
  rw [← hpre, (measurePreserving_sub_right μ shift).measure_preimage
    ((Submodule.span ℝ {ν})ᗮ.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet)]
  refine Measure.addHaar_submodule μ _ fun htop ↦ ?_
  have hmem : ν ∈ (Submodule.span ℝ {ν})ᗮ := htop ▸ Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hmem
  exact hν (norm_eq_zero.1 (sq_eq_zero_iff.1 hmem))

private lemma hasWeakFDerivOn_smul_measure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {u : E → F} {D : E → E →L[ℝ] F} (h : TauCeti.HasWeakFDerivOn μ Ω u D)
    {c : ℝ≥0} :
    TauCeti.HasWeakFDerivOn ((c : ℝ≥0∞) • μ) Ω u D := by
  rw [TauCeti.hasWeakFDerivOn_iff] at h ⊢
  intro v
  obtain ⟨hcs, hlu, hlD, hint⟩ := TauCeti.hasWeakLineDerivOn_iff_testFunction.1 (h v)
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
    ⟨hcs, hlu.smul_measure ENNReal.coe_ne_top, hlD.smul_measure ENNReal.coe_ne_top, fun φ ↦ ?_⟩
  rw [integral_smul_measure, integral_smul_measure, hint φ, smul_neg]

private lemma hasWeakFDerivOn_of_smul_measure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {u : E → F} {D : E → E →L[ℝ] F} {c : ℝ≥0} (hc : c ≠ 0)
    (h : TauCeti.HasWeakFDerivOn ((c : ℝ≥0∞) • μ) Ω u D) :
    TauCeti.HasWeakFDerivOn μ Ω u D := by
  have h1 := hasWeakFDerivOn_smul_measure h (c := c⁻¹)
  rwa [smul_smul, ← ENNReal.coe_mul, inv_mul_cancel₀ hc, ENNReal.coe_one, one_smul] at h1

private lemma inner_hyperplaneReflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (c₀ : ℝ) (x : E) :
    ⟪TauCeti.hyperplaneReflection ν c₀ x, ν⟫_ℝ = 2 * c₀ - ⟪x, ν⟫_ℝ := by
  rw [TauCeti.hyperplaneReflection_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.2 hν]
  ring

private lemma hyperplaneReflection_eq_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (c₀ : ℝ) :
    TauCeti.hyperplaneReflection ν c₀ =
      TauCeti.hyperplaneReflection ((‖ν‖⁻¹ : ℝ) • ν) (c₀ / ‖ν‖) := by
  ext x
  have hn : ‖ν‖ ≠ 0 := norm_ne_zero_iff.2 hν
  simp only [TauCeti.hyperplaneReflection_apply, norm_smul, Real.norm_eq_abs, abs_of_pos
    (inv_pos.2 (norm_pos_iff.2 hν)), inv_mul_cancel₀ hn, one_pow, div_one, real_inner_smul_right,
    smul_smul]
  congr 1
  field_simp [hn]

private noncomputable def splitHyperplaneEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ↥(Submodule.span ℝ {u₀})ᗮ) where
  toFun x := WithLp.toLp 2 (⟪x, u₀⟫_ℝ, ⟨x - ⟪x, u₀⟫_ℝ • u₀, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, sub_self]⟩)
  invFun p := p.fst • u₀ + (p.snd : E)
  left_inv x := by simp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext
    · have hp : ⟪(p.snd : E), u₀⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).1 p.snd.2
      simp [inner_add_left, real_inner_smul_left, hu₀, hp]
    · have hp : ⟪(p.snd : E), u₀⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).1 p.snd.2
      simp [inner_add_left, real_inner_smul_left, hu₀, hp]
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext
    · simp [inner_add_left]
    · simp [inner_add_left, add_smul]; abel
  map_smul' r x := by
    apply WithLp.ofLp_injective
    ext
    · simp [real_inner_smul_left]
    · simp [real_inner_smul_left, smul_sub, smul_smul]
  norm_map' x := by
    have hproj : ⟪⟪x, u₀⟫_ℝ • u₀, x - ⟪x, u₀⟫_ℝ • u₀⟫_ℝ = 0 := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, real_inner_comm x u₀, sub_self,
        mul_zero]
    rw [← sq_eq_sq₀ (by positivity) (norm_nonneg x), WithLp.prod_norm_sq_eq_of_L2]
    have hdecomp : x = ⟪x, u₀⟫_ℝ • u₀ + (x - ⟪x, u₀⟫_ℝ • u₀) := by abel
    conv_rhs => rw [hdecomp, norm_add_sq_real]
    simp [hproj, norm_smul, hu₀, Real.norm_eq_abs, sq_abs]

private lemma splitHyperplaneEquiv_hyperplaneReflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u₀ : E} (hu₀ : ‖u₀‖ = 1) (c₁ : ℝ) (x : E) :
    splitHyperplaneEquiv hu₀ (TauCeti.hyperplaneReflection u₀ c₁ x) =
      TauCeti.normalReflection ↥(Submodule.span ℝ {u₀})ᗮ c₁ (splitHyperplaneEquiv hu₀ x) := by
  apply WithLp.ofLp_injective
  ext
  · simp [splitHyperplaneEquiv, TauCeti.normalReflection_apply, TauCeti.hyperplaneReflection_apply,
      hu₀, inner_sub_left, real_inner_smul_left]
    ring
  · simp [splitHyperplaneEquiv, TauCeti.normalReflection_apply, TauCeti.hyperplaneReflection_apply,
      hu₀, inner_sub_left, real_inner_smul_left]
    module

private lemma splitHyperplaneEquiv_normalLinearReflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u₀ : E} (hu₀ : ‖u₀‖ = 1) (x : E) :
    (splitHyperplaneEquiv hu₀).symm
        (TauCeti.normalLinearReflection ↥(Submodule.span ℝ {u₀})ᗮ
          (splitHyperplaneEquiv hu₀ x)) =
      (Submodule.span ℝ {u₀})ᗮ.reflection x := by
  have h1 := TauCeti.hasFDerivAt_hyperplaneReflection u₀ 0 x
  let L₁ : WithLp 2 (ℝ × ↥(Submodule.span ℝ {u₀})ᗮ) →L[ℝ] E :=
    (splitHyperplaneEquiv hu₀).symm.toContinuousLinearEquiv
  let L₂ : WithLp 2 (ℝ × ↥(Submodule.span ℝ {u₀})ᗮ) →L[ℝ]
      WithLp 2 (ℝ × ↥(Submodule.span ℝ {u₀})ᗮ) :=
    (TauCeti.normalLinearReflection ↥(Submodule.span ℝ {u₀})ᗮ).toContinuousLinearEquiv
  let L₃ : E →L[ℝ] WithLp 2 (ℝ × ↥(Submodule.span ℝ {u₀})ᗮ) :=
    (splitHyperplaneEquiv hu₀).toContinuousLinearEquiv
  have h2 : HasFDerivAt (fun y : E ↦ (splitHyperplaneEquiv hu₀).symm
      (TauCeti.normalReflection ↥(Submodule.span ℝ {u₀})ᗮ 0 (splitHyperplaneEquiv hu₀ y)))
      (L₁.comp (L₂.comp L₃)) x := by
    refine (splitHyperplaneEquiv hu₀).symm.toContinuousLinearEquiv.hasFDerivAt.comp x ?_
    refine (TauCeti.hasFDerivAt_normalReflection (0 : ℝ) (splitHyperplaneEquiv hu₀ x)).comp x
      (splitHyperplaneEquiv hu₀).toContinuousLinearEquiv.hasFDerivAt
  have heq : (fun y : E ↦ (splitHyperplaneEquiv hu₀).symm
      (TauCeti.normalReflection ↥(Submodule.span ℝ {u₀})ᗮ 0 (splitHyperplaneEquiv hu₀ y))) =
      TauCeti.hyperplaneReflection u₀ 0 := by
    funext y
    rw [← splitHyperplaneEquiv_hyperplaneReflection hu₀ 0 y,
      LinearIsometryEquiv.symm_apply_apply]
  rw [heq] at h2
  have hd := h1.unique h2
  exact congrArg (· x) hd.symm

private lemma span_unit_eq_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ν ≠ 0) :
    Submodule.span ℝ {(‖ν‖⁻¹ : ℝ) • ν} = Submodule.span ℝ {ν} := by
  ext y
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a * ‖ν‖⁻¹, by rw [← ha, smul_smul, mul_comm]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a * ‖ν‖, ?_⟩
    rw [← ha, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hν), mul_one]

/-- **Even reflection across a hyperplane in `W^{1,p}`.** Let `E` be a finite-dimensional real
inner product space, let `μ` be an additive Haar measure on `E`, let `1 ≤ p`, and let
`U, H : Opens E` satisfy `H = {x | c₀ < ⟪x, ν⟫_ℝ}` (`ν ≠ 0`) with `U` invariant under
`TauCeti.hyperplaneReflection ν c₀`. Then any `v ∈ W^{1,p}(U ∩ H)` reflects evenly to an element
`W ∈ W^{1,p}(U)` with weak gradient `(ℝ ∙ ν)ᗮ.reflection (∇v(ρ x))` on `{⟪x, ν⟫_ℝ < c₀}`. -/
theorem exists_w1p_evenReflection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [hp1_inst : Fact (1 ≤ p)]
    {U H : Opens E} {ν : E} (hν : ν ≠ 0) {c₀ : ℝ}
    (hH : ∀ x : E, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hU : MapsTo (TauCeti.hyperplaneReflection ν c₀) (U : Set E) (U : Set E))
    (v : TauCeti.W1p μ (U ⊓ H) p) :
    ∃ W : TauCeti.W1p μ U p,
      (TauCeti.W1p.value W =ᵐ[μ.restrict (U : Set E)] fun x ↦
        if c₀ ≤ ⟪x, ν⟫_ℝ then TauCeti.W1p.value v x
        else TauCeti.W1p.value v (TauCeti.hyperplaneReflection ν c₀ x)) ∧
      (TauCeti.W1p.gradient W =ᵐ[μ.restrict ((U : Set E) ∩ (H : Set E))]
        TauCeti.W1p.gradient v) ∧
      (TauCeti.W1p.gradient W =ᵐ[μ.restrict ((U : Set E) ∩ {x : E | ⟪x, ν⟫_ℝ < c₀})]
        fun x ↦ (ℝ ∙ ν)ᗮ.reflection
          (TauCeti.W1p.gradient v (TauCeti.hyperplaneReflection ν c₀ x))) := by
  classical
  have hp1 : 1 ≤ p := hp1_inst.out
  let ρ : E ≃ᵃⁱ[ℝ] E := TauCeti.hyperplaneReflection ν c₀
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ν)ᗮ.reflection
  let v₀ : E → ℝ := TauCeti.W1p.value v
  let G₀ : E → E := TauCeti.W1p.gradient v
  let v_ref : E → ℝ := fun x ↦ if c₀ ≤ ⟪x, ν⟫_ℝ then v₀ x else v₀ (ρ x)
  let G_ref : E → E := fun x ↦ if c₀ ≤ ⟪x, ν⟫_ℝ then G₀ x else R (G₀ (ρ x))
  let Dv_ref : E → E →L[ℝ] ℝ := fun x ↦ innerSL ℝ (G_ref x)
  have hρρ : ∀ x : E, ρ (ρ x) = x := TauCeti.hyperplaneReflection_hyperplaneReflection ν c₀
  have hρ_mp : MeasurePreserving ρ μ μ := TauCeti.measurePreserving_hyperplaneReflection μ ν c₀
  have hρ_emb : MeasurableEmbedding ρ := ρ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let Upos : Set E := (U : Set E) ∩ (H : Set E)
  let Uneg : Set E := (U : Set E) ∩ {x : E | ⟪x, ν⟫_ℝ < c₀}
  have hUpos_m : MeasurableSet Upos := (U.isOpen.inter H.isOpen).measurableSet
  have hUneg_o : IsOpen Uneg :=
    U.isOpen.inter (isOpen_lt (Continuous.inner continuous_id continuous_const) continuous_const)
  have hUneg_m : MeasurableSet Uneg := hUneg_o.measurableSet
  have hρ_pre : ρ ⁻¹' Upos = Uneg := by
    ext x
    simp only [mem_preimage, Upos, Uneg, mem_inter_iff, SetLike.mem_coe, hH, mem_ofPred_eq]
    rw [inner_hyperplaneReflection hν]
    constructor
    · rintro ⟨hxU, hgt⟩
      have hxU' : x ∈ (U : Set E) := by rw [← hρρ x]; exact hU hxU
      exact ⟨hxU', by linarith⟩
    · rintro ⟨hxU, hlt⟩
      exact ⟨hU hxU, by linarith⟩
  have hU_split : (U : Set E) =ᵐ[μ] Upos ∪ Uneg := by
    refine ae_eq_set.2 ⟨?_, measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_hyperplane_eq_zero μ hν c₀)
      simp only [Set.mem_sdiff, mem_union, Upos, Uneg, mem_inter_iff, SetLike.mem_coe, hH,
        mem_ofPred_eq, not_or, not_and, not_lt] at hx
      exact le_antisymm (hx.2.1 hx.1) (hx.2.2 hx.1)
    · simp only [Set.mem_sdiff, mem_union, Upos, Uneg, mem_inter_iff, SetLike.mem_coe] at hx
      exact hx.2 (hx.1.elim And.left And.left)
  have hmp_neg : MeasurePreserving ρ (μ.restrict Uneg) (μ.restrict Upos) := by
    simpa [hρ_pre] using hρ_mp.restrict_preimage_emb hρ_emb Upos
  have hv₀_lp : MemLp v₀ p (μ.restrict Upos) := Lp.memLp _
  have hG₀_lp : MemLp G₀ p (μ.restrict Upos) := Lp.memLp _
  have hv_ref_pos : v_ref =ᵐ[μ.restrict Upos] v₀ := by
    filter_upwards [ae_restrict_mem hUpos_m] with x hx
    simp [v_ref, ((hH x).1 hx.2).le]
  have hv_ref_neg : v_ref =ᵐ[μ.restrict Uneg] fun x ↦ v₀ (ρ x) := by
    filter_upwards [ae_restrict_mem hUneg_m] with x hx
    have hlt : ⟪x, ν⟫_ℝ < c₀ := hx.2
    simp [v_ref, not_le.2 hlt]
  have hG_ref_pos : G_ref =ᵐ[μ.restrict Upos] G₀ := by
    filter_upwards [ae_restrict_mem hUpos_m] with x hx
    simp [G_ref, ((hH x).1 hx.2).le]
  have hG_ref_neg : G_ref =ᵐ[μ.restrict Uneg] fun x ↦ R (G₀ (ρ x)) := by
    filter_upwards [ae_restrict_mem hUneg_m] with x hx
    have hlt : ⟪x, ν⟫_ℝ < c₀ := hx.2
    simp [G_ref, not_le.2 hlt]
  have hv_ref_ae : v_ref =ᵐ[μ.restrict (U : Set E)]
      (Upos.indicator v₀ + Uneg.indicator (fun x ↦ v₀ (ρ x))) := by
    rw [Measure.restrict_congr_set hU_split]
    filter_upwards [ae_restrict_mem (hUpos_m.union hUneg_m)] with x hx
    rcases hx with hx | hx
    · have hxn : x ∉ Uneg := fun h ↦ not_lt.2 ((hH x).1 hx.2).le h.2
      simp [v_ref, ((hH x).1 hx.2).le, indicator_of_mem hx, indicator_of_notMem hxn]
    · have hlt : ⟪x, ν⟫_ℝ < c₀ := hx.2
      have hxp : x ∉ Upos := fun h ↦ not_lt.2 ((hH x).1 h.2).le hlt
      simp [v_ref, not_le.2 hlt, indicator_of_mem hx, indicator_of_notMem hxp]
  have hG_ref_ae : G_ref =ᵐ[μ.restrict (U : Set E)]
      (Upos.indicator G₀ + Uneg.indicator (fun x ↦ R (G₀ (ρ x)))) := by
    rw [Measure.restrict_congr_set hU_split]
    filter_upwards [ae_restrict_mem (hUpos_m.union hUneg_m)] with x hx
    rcases hx with hx | hx
    · have hxn : x ∉ Uneg := fun h ↦ not_lt.2 ((hH x).1 hx.2).le h.2
      simp [G_ref, ((hH x).1 hx.2).le, indicator_of_mem hx, indicator_of_notMem hxn]
    · have hlt : ⟪x, ν⟫_ℝ < c₀ := hx.2
      have hxp : x ∉ Upos := fun h ↦ not_lt.2 ((hH x).1 h.2).le hlt
      simp [G_ref, not_le.2 hlt, indicator_of_mem hx, indicator_of_notMem hxp]
  have hv_ref_lp : MemLp v_ref p (μ.restrict (U : Set E)) := by
    refine MemLp.ae_eq hv_ref_ae.symm ?_
    have h1 : MemLp (Upos.indicator v₀) p (μ.restrict (U : Set E)) := by
      rw [memLp_indicator_iff_restrict hUpos_m.nullMeasurableSet,
        Measure.restrict_restrict hUpos_m, inter_eq_self_of_subset_left inter_subset_left]
      exact hv₀_lp
    have h2 : MemLp (Uneg.indicator (fun x ↦ v₀ (ρ x))) p (μ.restrict (U : Set E)) := by
      rw [memLp_indicator_iff_restrict hUneg_m.nullMeasurableSet,
        Measure.restrict_restrict hUneg_m, inter_eq_self_of_subset_left inter_subset_left]
      exact hv₀_lp.comp_measurePreserving hmp_neg
    exact h1.add h2
  have hG_ref_lp : MemLp G_ref p (μ.restrict (U : Set E)) := by
    refine MemLp.ae_eq hG_ref_ae.symm ?_
    have h1 : MemLp (Upos.indicator G₀) p (μ.restrict (U : Set E)) := by
      rw [memLp_indicator_iff_restrict hUpos_m.nullMeasurableSet,
        Measure.restrict_restrict hUpos_m, inter_eq_self_of_subset_left inter_subset_left]
      exact hG₀_lp
    have h2 : MemLp (Uneg.indicator (fun x ↦ R (G₀ (ρ x)))) p (μ.restrict (U : Set E)) := by
      rw [memLp_indicator_iff_restrict hUneg_m.nullMeasurableSet,
        Measure.restrict_restrict hUneg_m, inter_eq_self_of_subset_left inter_subset_left]
      have hcomp : MemLp (fun x ↦ G₀ (ρ x)) p (μ.restrict Uneg) :=
        hG₀_lp.comp_measurePreserving hmp_neg
      exact (hcomp.norm.const_mul ‖(R : E →L[ℝ] E)‖).mono'
        (R.continuous.comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ (R : E →L[ℝ] E).le_opNorm _)
    exact h1.add h2
  have hDv_ref_lp : MemLp Dv_ref p (μ.restrict (U : Set E)) := by
    let L : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
    exact (hG_ref_lp.norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable hG_ref_lp.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ L.le_opNorm _)
  have hDv_ref : TauCeti.HasWeakFDerivOn μ U v_ref Dv_ref := by
    rw [TauCeti.hasWeakFDerivOn_iff_locally]
    intro x hxU
    have hx_tri : c₀ < ⟪x, ν⟫_ℝ ∨ ⟪x, ν⟫_ℝ < c₀ ∨ ⟪x, ν⟫_ℝ = c₀ :=
      (lt_trichotomy c₀ ⟪x, ν⟫_ℝ).imp id (fun h ↦ h.symm.imp id Eq.symm)
    rcases hx_tri with hgt | hlt | heq
    · refine ⟨U ⊓ H, ⟨hxU, (hH x).2 hgt⟩, ?_⟩
      exact ((TauCeti.W1p.hasWeakFDerivOn v).congr_ae hv_ref_pos.symm).congr_ae_deriv
        (hG_ref_pos.symm.mono fun y hy ↦ congrArg (innerSL ℝ) hy)
    · refine ⟨⟨Uneg, hUneg_o⟩, ⟨hxU, hlt⟩, ?_⟩
      let shift : E := (2 * (c₀ / ‖ν‖ ^ 2)) • ν
      have hρ_eq : ∀ y : E, ρ y = R y + shift :=
        TauCeti.hyperplaneReflection_eq_reflection_add ν c₀
      have hR_mp : MeasurePreserving R μ μ := by
        have hsub_mp : MeasurePreserving (fun y : E ↦ y - shift) μ μ :=
          measurePreserving_sub_right μ shift
        have hcomp : (R : E → E) = (fun y : E ↦ y - shift) ∘ ρ := by
          funext y; simp [hρ_eq y]
        rw [hcomp]
        exact hsub_mp.comp hρ_mp
      have hV_maps : MapsTo (fun y : E ↦ R y + shift) Uneg ((U ⊓ H : Opens E) : Set E) := by
        intro y hy
        change R y + shift ∈ Upos
        rw [← hρ_eq y, ← Set.mem_preimage, hρ_pre]
        exact hy
      have hv_shift : TauCeti.HasWeakFDerivOn μ ⟨(fun y ↦ y + shift) ⁻¹' Upos,
          (U.isOpen.inter H.isOpen).preimage (continuous_id.add continuous_const)⟩
          (fun y ↦ v₀ (y + shift)) (fun y ↦ innerSL ℝ (G₀ (y + shift))) :=
        (TauCeti.W1p.hasWeakFDerivOn v).comp_add_right
          (fun _ hy ↦ hy : MapsTo (· + shift) ((fun y ↦ y + shift) ⁻¹' Upos) Upos)
      have hv_comp : TauCeti.HasWeakFDerivOn μ ⟨Uneg, hUneg_o⟩ (fun y ↦ v₀ (R y + shift))
          (fun y ↦ (innerSL ℝ (G₀ (R y + shift))).comp (R : E →L[ℝ] E)) :=
        hv_shift.comp_continuousLinearEquiv R.toContinuousLinearEquiv hR_mp fun y hy ↦ hV_maps hy
      have hv_comp' : TauCeti.HasWeakFDerivOn μ ⟨Uneg, hUneg_o⟩ (fun y ↦ v₀ (ρ y))
          (fun y ↦ innerSL ℝ (R (G₀ (ρ y)))) := by
        have hfeq : (fun y ↦ v₀ (R y + shift)) = (fun y ↦ v₀ (ρ y)) :=
          funext fun y ↦ congrArg v₀ (hρ_eq y).symm
        refine (hv_comp.congr_ae (Eventually.of_forall (congrFun hfeq))).congr_ae_deriv
          (Eventually.of_forall fun y ↦ ?_)
        ext z
        rw [ContinuousLinearMap.comp_apply]
        change ⟪G₀ (R y + shift), R z⟫_ℝ = ⟪R (G₀ (ρ y)), z⟫_ℝ
        rw [← hρ_eq y]
        calc ⟪G₀ (ρ y), R z⟫_ℝ
            = ⟪R (G₀ (ρ y)), R (R z)⟫_ℝ := (R.inner_map_map _ _).symm
          _ = ⟪R (G₀ (ρ y)), z⟫_ℝ := by rw [Submodule.reflection_reflection]
      exact (hv_comp'.congr_ae hv_ref_neg.symm).congr_ae_deriv
        (hG_ref_neg.symm.mono fun y hy ↦ congrArg (innerSL ℝ) hy)
    · -- Near `x ∈ U` with `⟪x, ν⟫_ℝ = c₀`, use a symmetric bump + `add_comp_normalReflection`.
      obtain ⟨R₀, hR₀, hballU⟩ := Metric.isOpen_iff.1 U.isOpen x hxU
      set r : ℝ := R₀ / 2
      have hr : 0 < r := half_pos hR₀
      have h2r : ball x (2 * r) ⊆ (U : Set E) := by
        rwa [show 2 * r = R₀ by dsimp only [r]; ring]
      let f : ContDiffBump x := ⟨r, 3 / 2 * r, hr, by linarith⟩
      let η : E → ℝ := fun y ↦ (f y + f (ρ y)) / 2
      have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) (ρ : E → E) := by
        have heq_fn : (ρ : E → E) =
            fun y ↦ ((R : E →L[ℝ] E) y + ((2 * (c₀ / ‖ν‖ ^ 2)) • ν)) :=
          funext (TauCeti.hyperplaneReflection_eq_reflection_add ν c₀)
        rw [heq_fn]
        exact (R : E →L[ℝ] E).contDiff.add contDiff_const
      have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
        (f.contDiff.add (f.contDiff.comp hρ_cd)).div_const 2
      have hρx : ρ x = x := by
        simp only [ρ, TauCeti.hyperplaneReflection_apply, heq, sub_self, zero_div, mul_zero,
          zero_smul, sub_zero]
      have hη_one : ∀ y ∈ closedBall x r, η y = 1 := by
        intro y hy
        have hy' : ρ y ∈ closedBall x r := by
          rw [mem_closedBall, ← hρx, ρ.dist_map]
          exact hy
        simp [η, f.one_of_mem_closedBall hy, f.one_of_mem_closedBall hy']
      have hη_zero : ∀ y ∉ closedBall x (3 / 2 * r), η y = 0 := by
        intro y hy
        have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport (by rwa [f.tsupport_eq])
        have hy' : ρ y ∉ closedBall x (3 / 2 * r) := fun h ↦ hy (by
          rw [mem_closedBall, ← hρx, ρ.dist_map] at h
          exact h)
        have hfy' : f (ρ y) = 0 := image_eq_zero_of_notMem_tsupport (by rwa [f.tsupport_eq])
        simp [η, hfy, hfy']
      have hgrad_η_zero : ∀ y ∉ closedBall x (3 / 2 * r), ∇ η y = 0 := by
        intro y hy
        have hev : η =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem
          (isClosed_closedBall.isOpen_compl.mem_nhds hy) fun z hz ↦ hη_zero z hz
        simp [gradient, hev.fderiv_eq]
      have hgrad_η_ball : ∀ y ∈ ball x r, ∇ η y = 0 := by
        intro y hy
        have hev : η =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
          (isOpen_ball.mem_nhds hy) fun z hz ↦ hη_one z (ball_subset_closedBall hz)
        simp [gradient, hev.fderiv_eq]
      have hη_subU : closedBall x (3 / 2 * r) ⊆ (U : Set E) :=
        (closedBall_subset_ball (by linarith)).trans h2r
      let w : E → ℝ := fun y ↦ if y ∈ Upos then η y * v₀ y else 0
      let G : E → E := fun y ↦ if y ∈ Upos then η y • G₀ y + v₀ y • ∇ η y else 0
      have hw_zero : ∀ y ∉ (H : Set E), w y = 0 := fun y hy ↦ by
        simp [w, show y ∉ Upos from fun h ↦ hy h.2]
      have hG_zero : ∀ y ∉ (H : Set E), G y = 0 := fun y hy ↦ by
        simp [G, show y ∉ Upos from fun h ↦ hy h.2]
      have hw_weak : TauCeti.HasWeakFDerivOn μ H w (fun y ↦ innerSL ℝ (G y)) := by
        rw [TauCeti.hasWeakFDerivOn_iff_locally]
        intro y hyH
        by_cases hyU : y ∈ (U : Set E)
        · refine ⟨U ⊓ H, ⟨hyU, hyH⟩, ?_⟩
          have hw_eq : (fun z ↦ η z * v₀ z) =ᵐ[μ.restrict Upos] w := by
            filter_upwards [ae_restrict_mem hUpos_m] with z hz
            simp [w, hz]
          have hG_eq : (fun z ↦ η z • innerSL ℝ (G₀ z) + (fderiv ℝ η z).smulRight (v₀ z)) =ᵐ[
              μ.restrict Upos] fun z ↦ innerSL ℝ (G z) := by
            filter_upwards [ae_restrict_mem hUpos_m] with z hz
            ext ξ
            simp [G, hz, smul_eq_mul, gradient, InnerProductSpace.toDual_symm_apply]
            ring
          exact ((TauCeti.W1p.hasWeakFDerivOn v).contDiff_smul hη_cd).congr_ae hw_eq
            |>.congr_ae_deriv hG_eq
        · have hy_out : y ∉ closedBall x (3 / 2 * r) := fun h ↦ hyU (hη_subU h)
          let Vout : Opens E := H ⊓ ⟨(closedBall x (3 / 2 * r))ᶜ, isClosed_closedBall.isOpen_compl⟩
          refine ⟨Vout, ⟨hyH, hy_out⟩, ?_⟩
          have hw0 : (0 : E → ℝ) =ᵐ[μ.restrict (Vout : Set E)] w := by
            filter_upwards [ae_restrict_mem Vout.isOpen.measurableSet] with z hz
            by_cases hzU : z ∈ Upos
            · simp [w, hzU, hη_zero z hz.2]
            · simp [w, hzU]
          have hG0 : (0 : E → E →L[ℝ] ℝ) =ᵐ[μ.restrict (Vout : Set E)]
              fun z ↦ innerSL ℝ (G z) := by
            filter_upwards [ae_restrict_mem Vout.isOpen.measurableSet] with z hz
            by_cases hzU : z ∈ Upos
            · simp [G, hzU, hη_zero z hz.2, hgrad_η_zero z hz.2]
            · simp [G, hzU]
          exact TauCeti.hasWeakFDerivOn_zero.congr_ae hw0 |>.congr_ae_deriv hG0
      -- Show `w` and `G` are integrable on `E`.
      let K_supp : Set E := closedBall x (3 / 2 * r)
      have hKH_m : MeasurableSet (K_supp ∩ (H : Set E)) :=
        isClosed_closedBall.measurableSet.inter H.isOpen.measurableSet
      have hKH_fin : μ (K_supp ∩ (H : Set E)) < ⊤ :=
        (measure_mono inter_subset_left).trans_lt (isCompact_closedBall _ _).measure_lt_top
      have hKH_sub : K_supp ∩ (H : Set E) ⊆ Upos :=
        fun z hz ↦ ⟨hη_subU hz.1, hz.2⟩
      have hv_int_KH : IntegrableOn v₀ (K_supp ∩ (H : Set E)) μ := by
        have : IsFiniteMeasure (μ.restrict (K_supp ∩ (H : Set E))) :=
          isFiniteMeasure_restrict.2 hKH_fin.ne
        exact (hv₀_lp.mono_measure (Measure.restrict_mono hKH_sub le_rfl)).integrable hp1
      have hG_int_KH : IntegrableOn G₀ (K_supp ∩ (H : Set E)) μ := by
        have : IsFiniteMeasure (μ.restrict (K_supp ∩ (H : Set E))) :=
          isFiniteMeasure_restrict.2 hKH_fin.ne
        exact (hG₀_lp.mono_measure (Measure.restrict_mono hKH_sub le_rfl)).integrable hp1
      have hη_bdd : ∃ C : ℝ, ∀ z ∈ K_supp, ‖η z‖ ≤ C := by
        obtain ⟨C, hC⟩ := (isCompact_closedBall x (3 / 2 * r)).exists_bound_of_continuousOn
          hη_cd.continuous.continuousOn
        exact ⟨C, fun z hz ↦ hC z hz⟩
      have hgrad_bdd : ∃ C : ℝ, ∀ z ∈ K_supp, ‖∇ η z‖ ≤ C := by
        have hcont : Continuous (fun z ↦ ∇ η z) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (hη_cd.continuous_fderiv (by simp))
        obtain ⟨C, hC⟩ := (isCompact_closedBall x (3 / 2 * r)).exists_bound_of_continuousOn
          hcont.continuousOn
        exact ⟨C, fun z hz ↦ hC z hz⟩
      have hw_int : Integrable w μ := by
        obtain ⟨Cη, hCη⟩ := hη_bdd
        have hind : w = (K_supp ∩ (H : Set E)).indicator (fun z ↦ η z * v₀ z) := by
          ext z
          by_cases hz : z ∈ K_supp ∩ (H : Set E)
          · simp [w, hKH_sub hz, indicator_of_mem hz]
          · by_cases hzU : z ∈ Upos
            · have hzK : z ∉ K_supp := fun hK ↦ hz ⟨hK, hzU.2⟩
              simp [w, hzU, indicator_of_notMem hz, hη_zero z hzK]
            · simp [w, hzU, indicator_of_notMem hz]
        rw [hind]
        refine IntegrableOn.integrable_indicator ?_ hKH_m
        exact hv_int_KH.bdd_mul (hη_cd.continuous.aestronglyMeasurable)
          ((ae_restrict_iff' hKH_m).2 (Eventually.of_forall fun z hz ↦ hCη z hz.1))
      have hG_int : Integrable G μ := by
        obtain ⟨Cη, hCη⟩ := hη_bdd
        obtain ⟨Cg, hCg⟩ := hgrad_bdd
        have hind : G = (K_supp ∩ (H : Set E)).indicator (fun z ↦ η z • G₀ z + v₀ z • ∇ η z) := by
          ext z
          by_cases hz : z ∈ K_supp ∩ (H : Set E)
          · simp [G, hKH_sub hz, indicator_of_mem hz]
          · by_cases hzU : z ∈ Upos
            · have hzK : z ∉ K_supp := fun hK ↦ hz ⟨hK, hzU.2⟩
              simp [G, hzU, indicator_of_notMem hz, hη_zero z hzK, hgrad_η_zero z hzK]
            · simp [G, hzU, indicator_of_notMem hz]
        rw [hind]
        refine IntegrableOn.integrable_indicator ?_ hKH_m
        have h1 : IntegrableOn (fun z ↦ η z • G₀ z) (K_supp ∩ (H : Set E)) μ := by
          refine (hG_int_KH.norm.const_mul (max Cη 0)).mono'
            (hη_cd.continuous.aestronglyMeasurable.smul hG_int_KH.aestronglyMeasurable)
            ((ae_restrict_iff' hKH_m).2 (Eventually.of_forall fun z hz ↦ ?_))
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hCη z hz.1).trans (le_max_left _ _)) (norm_nonneg _)
        have h2 : IntegrableOn (fun z ↦ v₀ z • ∇ η z) (K_supp ∩ (H : Set E)) μ := by
          have hgrad_c : Continuous (fun z ↦ ∇ η z) :=
            (InnerProductSpace.toDual ℝ E).symm.continuous.comp
              (hη_cd.continuous_fderiv (by simp))
          refine (hv_int_KH.norm.const_mul (max Cg 0)).mono'
            (hv_int_KH.aestronglyMeasurable.smul hgrad_c.aestronglyMeasurable)
            ((ae_restrict_iff' hKH_m).2 (Eventually.of_forall fun z hz ↦ ?_))
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hCg z hz.1).trans (le_max_left _ _)) (norm_nonneg _)
        exact h1.add h2
      -- Transport `(w, G)` to `WithLp 2 (ℝ × E₀)` and apply `add_comp_normalReflection`.
      let u₀ : E := (‖ν‖⁻¹ : ℝ) • ν
      have hu₀ : ‖u₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hν)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hν)]
      let c₁ : ℝ := c₀ / ‖ν‖
      let E₀ := ↥(Submodule.span ℝ {u₀})ᗮ
      let Φ : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E₀) := splitHyperplaneEquiv hu₀
      have hH_equiv : ∀ y : E, y ∈ (H : Set E) ↔ c₁ < (Φ y).fst := by
        intro y
        rw [SetLike.mem_coe, hH]
        change c₀ < ⟪y, ν⟫_ℝ ↔ c₀ / ‖ν‖ < ⟪y, u₀⟫_ℝ
        have hn : 0 < ‖ν‖ := norm_pos_iff.2 hν
        rw [real_inner_smul_right, div_lt_iff₀ hn, mul_comm (‖ν‖⁻¹), mul_assoc,
          inv_mul_cancel₀ hn.ne', mul_one]
      have hΦ_maps : MapsTo Φ.symm
          ((TauCeti.normalHalfSpace (E := E₀) c₁ : Opens (WithLp 2 (ℝ × E₀))) :
            Set (WithLp 2 (ℝ × E₀))) (H : Set E) := by
        intro z hz
        rw [SetLike.mem_coe, TauCeti.mem_normalHalfSpace] at hz
        rwa [hH_equiv, Φ.apply_symm_apply]
      have hΦ_maps' : MapsTo Φ (H : Set E)
          ((TauCeti.normalHalfSpace (E := E₀) c₁ : Opens (WithLp 2 (ℝ × E₀))) :
            Set (WithLp 2 (ℝ × E₀))) := by
        intro y hy
        rw [SetLike.mem_coe, TauCeti.mem_normalHalfSpace]
        exact (hH_equiv y).1 hy
      have : (Measure.map (Φ : E → WithLp 2 (ℝ × E₀)) μ).IsAddHaarMeasure :=
        Φ.toContinuousLinearEquiv.isAddHaarMeasure_map μ
      let μ' : Measure (WithLp 2 (ℝ × E₀)) := Measure.map (Φ : E → WithLp 2 (ℝ × E₀)) μ
      let c_vol : ℝ≥0 := μ'.addHaarScalarFactor volume
      have hc_vol : c_vol ≠ 0 :=
        (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' volume).ne'
      have hmap_eq : μ' = (c_vol : ℝ≥0∞) • volume :=
        Measure.isAddLeftInvariant_eq_smul μ' volume
      have hΦ_mp : MeasurePreserving Φ μ μ' :=
        Φ.continuous.measurable.measurePreserving μ
      have hΦ_symm_mp : MeasurePreserving Φ.symm μ' μ :=
        ⟨Φ.symm.continuous.measurable, by
          dsimp only [μ']
          rw [Measure.map_map Φ.symm.continuous.measurable Φ.continuous.measurable]
          simp⟩
      let w' : WithLp 2 (ℝ × E₀) → ℝ := w ∘ Φ.symm
      let G' : WithLp 2 (ℝ × E₀) → WithLp 2 (ℝ × E₀) := fun z ↦ Φ (G (Φ.symm z))
      have hw'_weak_smul : TauCeti.HasWeakFDerivOn μ'
          (TauCeti.normalHalfSpace c₁) w' (fun z ↦ innerSL ℝ (G' z)) := by
        have h1 := hw_weak.comp_continuousLinearEquiv Φ.symm.toContinuousLinearEquiv hΦ_symm_mp
          hΦ_maps
        refine h1.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
        ext ξ
        rw [ContinuousLinearMap.comp_apply]
        change ⟪G (Φ.symm z), Φ.symm ξ⟫_ℝ = ⟪G' z, ξ⟫_ℝ
        dsimp only [G']
        conv_rhs => rw [← Φ.apply_symm_apply ξ]
        exact (Φ.inner_map_map (G (Φ.symm z)) (Φ.symm ξ)).symm
      have hw'_weak : TauCeti.HasWeakFDerivOn volume (TauCeti.normalHalfSpace c₁) w'
          (fun z ↦ innerSL ℝ (G' z)) := by
        rw [hmap_eq] at hw'_weak_smul
        exact hasWeakFDerivOn_of_smul_measure hc_vol hw'_weak_smul
      have hw'_loc : LocallyIntegrable w' volume := by
        have h1 : Integrable w' μ' :=
          (hΦ_symm_mp.integrable_comp_emb
            Φ.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hw_int
        rw [hmap_eq] at h1
        exact ((integrable_smul_measure (ENNReal.coe_ne_zero.2 hc_vol) ENNReal.coe_ne_top).1
          h1).locallyIntegrable
      have hG'_loc : LocallyIntegrable G' volume := by
        have h1 : Integrable (fun z ↦ G (Φ.symm z)) μ' :=
          (hΦ_symm_mp.integrable_comp_emb
            Φ.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hG_int
        have h2 : Integrable G' μ' :=
          Φ.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h1
        rw [hmap_eq] at h2
        exact ((integrable_smul_measure (ENNReal.coe_ne_zero.2 hc_vol) ENNReal.coe_ne_top).1
          h2).locallyIntegrable
      have hw'_zero : ∀ z ∉ TauCeti.normalHalfSpace c₁, w' z = 0 := fun z hz ↦
        hw_zero (Φ.symm z) fun hmem ↦ hz (by simpa [Φ.apply_symm_apply] using hΦ_maps' hmem)
      have hG'_zero : ∀ z ∉ TauCeti.normalHalfSpace c₁, G' z = 0 := fun z hz ↦ by
        simp [G', hG_zero (Φ.symm z) fun hmem ↦ hz (by
          simpa [Φ.apply_symm_apply] using hΦ_maps' hmem)]
      have hadd := TauCeti.HasWeakFDerivOn.add_comp_normalReflection hw'_weak hw'_loc hG'_loc
        hw'_zero hG'_zero
      have hadd_smul : TauCeti.HasWeakFDerivOn μ' ⊤
          (fun z ↦ w' z + w' (TauCeti.normalReflection E₀ c₁ z))
          (fun z ↦ innerSL ℝ (G' z + TauCeti.normalLinearReflection E₀
            (G' (TauCeti.normalReflection E₀ c₁ z)))) := by
        rw [hmap_eq]
        exact hasWeakFDerivOn_smul_measure hadd
      have hback0 := hadd_smul.comp_continuousLinearEquiv (U := (⊤ : Opens E))
        Φ.toContinuousLinearEquiv hΦ_mp (mapsTo_univ _ _)
      have hρ_eq_u₀ : ∀ y : E, ρ y = TauCeti.hyperplaneReflection u₀ c₁ y :=
        fun y ↦ congrArg (· y) (hyperplaneReflection_eq_unit hν c₀)
      have hR_eq_u₀ : ∀ y : E, R y = (Submodule.span ℝ {u₀})ᗮ.reflection y := fun y ↦ by
        simp only [R, u₀, span_unit_eq_span hν]
      have hback_val : ∀ y : E,
          ((fun z ↦ w' z + w' (TauCeti.normalReflection E₀ c₁ z)) ∘ Φ) y = w y + w (ρ y) := by
        intro y
        dsimp only [Function.comp_apply, w']
        rw [Φ.symm_apply_apply, ← splitHyperplaneEquiv_hyperplaneReflection hu₀ c₁ y,
          Φ.symm_apply_apply, ← hρ_eq_u₀ y]
      have hback_deriv : ∀ y : E,
          ((innerSL ℝ (G' (Φ y) + TauCeti.normalLinearReflection E₀
            (G' (TauCeti.normalReflection E₀ c₁ (Φ y))))).comp
            (Φ.toContinuousLinearEquiv : E →L[ℝ] WithLp 2 (ℝ × E₀))) =
          innerSL ℝ (G y + R (G (ρ y))) := by
        intro y; ext ξ
        rw [ContinuousLinearMap.comp_apply]
        have h1 : Φ.symm (G' (Φ y)) = G y := by simp [G', Φ.symm_apply_apply]
        have h2 : Φ.symm (TauCeti.normalLinearReflection E₀
            (G' (TauCeti.normalReflection E₀ c₁ (Φ y)))) = R (G (ρ y)) := by
          dsimp only [G']
          rw [← splitHyperplaneEquiv_hyperplaneReflection hu₀ c₁ y, Φ.symm_apply_apply,
            ← hρ_eq_u₀ y, splitHyperplaneEquiv_normalLinearReflection hu₀ (G (ρ y)), hR_eq_u₀]
        change ⟪G' (Φ y) + TauCeti.normalLinearReflection E₀
            (G' (TauCeti.normalReflection E₀ c₁ (Φ y))), Φ ξ⟫_ℝ = ⟪G y + R (G (ρ y)), ξ⟫_ℝ
        have hinner := Φ.symm.inner_map_map
          (G' (Φ y) + TauCeti.normalLinearReflection E₀
            (G' (TauCeti.normalReflection E₀ c₁ (Φ y))))
          (Φ ξ)
        rw [Φ.symm_apply_apply, map_add, h1, h2] at hinner
        exact hinner.symm
      have hback : TauCeti.HasWeakFDerivOn μ ⊤ (fun y ↦ w y + w (ρ y))
          (fun y ↦ innerSL ℝ (G y + R (G (ρ y)))) :=
        (hback0.congr_ae (Eventually.of_forall hback_val)).congr_ae_deriv
          (Eventually.of_forall hback_deriv)
      let B_x : Opens E := ⟨ball x r, isOpen_ball⟩
      have hBx_sub : (B_x : Set E) ⊆ (U : Set E) := (ball_subset_ball (by linarith)).trans h2r
      have hw_ext_ae : (fun y ↦ w y + w (ρ y)) =ᵐ[μ.restrict (B_x : Set E)] v_ref := by
        have hzero : {y : E | ⟪y, ν⟫_ℝ = c₀}ᶜ ∈ ae μ :=
          mem_ae_iff.2 (by simpa using measure_hyperplane_eq_zero μ hν c₀)
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
          ae_restrict_of_ae hzero] with y hyB hy_ne
        have hyU : y ∈ (U : Set E) := hBx_sub hyB
        have hρyU : ρ y ∈ (U : Set E) := hU hyU
        have hηy : η y = 1 := hη_one y (ball_subset_closedBall hyB)
        have hρyB : ρ y ∈ closedBall x r := by
          rw [mem_closedBall, ← hρx, ρ.dist_map]
          exact ball_subset_closedBall hyB
        have hηρy : η (ρ y) = 1 := hη_one (ρ y) hρyB
        rcases lt_or_gt_of_ne hy_ne with hlt | hgt
        · have hyP : y ∉ Upos := fun h ↦ not_lt.2 ((hH y).1 h.2).le hlt
          have hρyP : ρ y ∈ Upos :=
            ⟨hρyU, (hH _).2 (by rw [inner_hyperplaneReflection hν]; linarith)⟩
          simp [w, hyP, hρyP, hηρy, v_ref, not_le.2 hlt]
        · have hyP : y ∈ Upos := ⟨hyU, (hH y).2 hgt⟩
          have hρyP : ρ y ∉ Upos := fun h ↦ by
            have := (hH _).1 h.2
            rw [inner_hyperplaneReflection hν] at this; linarith
          simp [w, hyP, hρyP, hηy, v_ref, hgt.le]
      have hG_ext_ae : (fun y ↦ innerSL ℝ (G y + R (G (ρ y)))) =ᵐ[μ.restrict (B_x : Set E)]
          Dv_ref := by
        have hzero : {y : E | ⟪y, ν⟫_ℝ = c₀}ᶜ ∈ ae μ :=
          mem_ae_iff.2 (by simpa using measure_hyperplane_eq_zero μ hν c₀)
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
          ae_restrict_of_ae hzero] with y hyB hy_ne
        have hyU : y ∈ (U : Set E) := hBx_sub hyB
        have hρyU : ρ y ∈ (U : Set E) := hU hyU
        have hηy : η y = 1 := hη_one y (ball_subset_closedBall hyB)
        have hgrad_y : ∇ η y = 0 := hgrad_η_ball y hyB
        have hρyB : ρ y ∈ ball x r := by
          rw [mem_ball, ← hρx, ρ.dist_map]
          exact hyB
        have hηρy : η (ρ y) = 1 := hη_one (ρ y) (ball_subset_closedBall hρyB)
        have hgrad_ρy : ∇ η (ρ y) = 0 := hgrad_η_ball (ρ y) hρyB
        rcases lt_or_gt_of_ne hy_ne with hlt | hgt
        · have hyP : y ∉ Upos := fun h ↦ not_lt.2 ((hH y).1 h.2).le hlt
          have hρyP : ρ y ∈ Upos :=
            ⟨hρyU, (hH _).2 (by rw [inner_hyperplaneReflection hν]; linarith)⟩
          simp [Dv_ref, G_ref, G, hyP, hρyP, hηρy, hgrad_ρy, not_le.2 hlt]
        · have hyP : y ∈ Upos := ⟨hyU, (hH y).2 hgt⟩
          have hρyP : ρ y ∉ Upos := fun h ↦ by
            have := (hH _).1 h.2
            rw [inner_hyperplaneReflection hν] at this; linarith
          simp [Dv_ref, G_ref, G, hyP, hρyP, hηy, hgrad_y, hgt.le]
      exact ⟨B_x, mem_ball_self hr,
        ((hback.mono (subset_univ _)).congr_ae hw_ext_ae).congr_ae_deriv hG_ext_ae⟩
  obtain ⟨W, hW_val, hW_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv_ref_lp hDv_ref_lp hDv_ref
  refine ⟨W, hW_val.mono fun x hx ↦ hx, ?_, ?_⟩
  · filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hW_grad,
      hG_ref_pos] with x hxW hxG
    have hxW' : TauCeti.W1p.gradient W x = G_ref x :=
      hxW.trans ((InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl)
    exact hxW'.trans hxG
  · filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hW_grad,
      hG_ref_neg] with x hxW hxG
    have hxW' : TauCeti.W1p.gradient W x = G_ref x :=
      hxW.trans ((InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl)
    exact hxW'.trans hxG

private noncomputable def reflectTestFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Opens E} {ν : E} {c₀ : ℝ}
    (hU : MapsTo (TauCeti.hyperplaneReflection ν c₀) (U : Set E) (U : Set E))
    (φ : 𝓓(U, ℝ)) : 𝓓(U, ℝ) :=
  let ρ : E ≃ᵃⁱ[ℝ] E := TauCeti.hyperplaneReflection ν c₀
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ν)ᗮ.reflection
  let iso : E ≃ₜ E := ρ.toHomeomorph
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (ρ : E → E) := by
    have heq : (ρ : E → E) =
        fun y ↦ ((R : E →L[ℝ] E) y + (2 * (c₀ / ‖ν‖ ^ 2)) • ν) := by
      funext y
      exact TauCeti.hyperplaneReflection_eq_reflection_add ν c₀ y
    rw [heq]
    exact (R : E →L[ℝ] E).contDiff.add contDiff_const
  have hρρ : ∀ x : E, ρ (ρ x) = x := TauCeti.hyperplaneReflection_hyperplaneReflection ν c₀
  ⟨fun y ↦ (φ : E → ℝ) (ρ y),
    φ.contDiff.comp hcd,
    φ.hasCompactSupport.comp_homeomorph iso,
    by
      intro y hy
      have hy' : ρ y ∈ tsupport (φ : E → ℝ) := by
        by_contra hnot
        have h0 : (φ : E → ℝ) =ᶠ[𝓝 (ρ y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have h0' : (fun z ↦ (φ : E → ℝ) (ρ z)) =ᶠ[𝓝 y] 0 :=
          h0.comp_tendsto iso.continuous.continuousAt
        exact notMem_tsupport_iff_eventuallyEq.mpr h0' hy
      have hρy : ρ y ∈ (U : Set E) := φ.tsupport_subset hy'
      have h2 : ρ (ρ y) ∈ (U : Set E) := hU hρy
      rwa [hρρ y] at h2⟩

private lemma gradient_reflectTestFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Opens E} {ν : E} {c₀ : ℝ}
    (hU : MapsTo (TauCeti.hyperplaneReflection ν c₀) (U : Set E) (U : Set E))
    (φ : 𝓓(U, ℝ)) (x : E) :
    ∇ (reflectTestFun hU φ : E → ℝ) (TauCeti.hyperplaneReflection ν c₀ x) =
      (ℝ ∙ ν)ᗮ.reflection (∇ (φ : E → ℝ) x) := by
  let ρ : E → E := ⇑(TauCeti.hyperplaneReflection ν c₀)
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ν)ᗮ.reflection
  have hφd : HasFDerivAt (φ : E → ℝ) (innerSL ℝ (∇ (φ : E → ℝ) x)) x :=
    ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt.congr_fderiv (by
      ext v; simp [gradient, innerSL_apply_apply])
  have hρd : HasFDerivAt ρ (R : E →L[ℝ] E) (ρ x) :=
    TauCeti.hasFDerivAt_hyperplaneReflection ν c₀ (ρ x)
  have hρρ : ρ (ρ x) = x := TauCeti.hyperplaneReflection_hyperplaneReflection ν c₀ x
  have hφd' : HasFDerivAt (φ : E → ℝ) (innerSL ℝ (∇ (φ : E → ℝ) x)) (ρ (ρ x)) := by
    rwa [hρρ]
  have hc : HasFDerivAt (reflectTestFun hU φ : E → ℝ)
      ((innerSL ℝ (∇ (φ : E → ℝ) x)).comp (R : E →L[ℝ] E)) (ρ x) :=
    hφd'.comp (ρ x) hρd
  apply ext_inner_right ℝ
  intro w
  rw [gradient, InnerProductSpace.toDual_symm_apply, hc.fderiv, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  change ⟪∇ (φ : E → ℝ) x, R w⟫_ℝ = ⟪R (∇ (φ : E → ℝ) x), w⟫_ℝ
  conv_lhs => rw [← Submodule.reflection_reflection (ℝ ∙ ν)ᗮ (∇ (φ : E → ℝ) x)]
  exact R.inner_map_map _ w

private lemma integrableOn_halfSpace_matrix_grad {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {U H : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha_meas : AEStronglyMeasurable a (μ.restrict ((U : Set _) ∩ (H : Set _))))
    {Lam : ℝ} (ha_bd : ∀ x ∈ (U : Set _) ∩ (H : Set _),
      ‖TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ Lam)
    {Gpos : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hGpos_L2 : MemLp Gpos 2 (μ.restrict ((U : Set _) ∩ (H : Set _))))
    (ψ : 𝓓(U, ℝ)) :
    IntegrableOn (fun y ↦
      TauCeti.PDE.matrixBilinearForm (a y) (∇ (ψ : EuclideanSpace ℝ ι → ℝ) y) (Gpos y))
      ((U : Set _) ∩ (H : Set _)) μ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let Upos : Set (EuclideanSpace ℝ ι) := (U : Set _) ∩ (H : Set _)
  have hUpos_m : MeasurableSet Upos := (U.isOpen.inter H.isOpen).measurableSet
  have hgradψ_L2 : MemLp (∇ (ψ : EuclideanSpace ℝ ι → ℝ)) 2 (μ.restrict Upos) := by
    have h1 : MemLp (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ U 2 ψ)) 2
        (μ.restrict (U : Set _)) := Lp.memLp _
    have h2 : MemLp (∇ (ψ : EuclideanSpace ℝ ι → ℝ)) 2 (μ.restrict (U : Set _)) :=
      MemLp.ae_eq (by
        filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := U) 2 ψ]
          with x hx
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx]) h1
    exact h2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hmeas_a : AEStronglyMeasurable (fun y ↦ TauCeti.PDE.matrixBilinearForm (a y))
      (μ.restrict Upos) :=
    TauCeti.PDE.continuous_matrixBilinearForm.comp_aestronglyMeasurable ha_meas
  have hmeas_a1 : AEStronglyMeasurable
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (a y) (∇ (ψ : EuclideanSpace ℝ ι → ℝ) y))
      (μ.restrict Upos) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hmeas_a.prodMk hgradψ_L2.aestronglyMeasurable)
  have hmeas_g : AEStronglyMeasurable
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (a y) (∇ (ψ : EuclideanSpace ℝ ι → ℝ) y) (Gpos y))
      (μ.restrict Upos) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hmeas_a1.prodMk hGpos_L2.aestronglyMeasurable)
  have hprod : Integrable (fun y ↦ max Lam 0 * (‖∇ (ψ : EuclideanSpace ℝ ι → ℝ) y‖ * ‖Gpos y‖))
      (μ.restrict Upos) :=
    (hgradψ_L2.norm.integrable_mul hGpos_L2.norm).const_mul (max Lam 0)
  refine hprod.mono' hmeas_g ((ae_restrict_iff' hUpos_m).2 (Eventually.of_forall fun y hy ↦ ?_))
  calc ‖TauCeti.PDE.matrixBilinearForm (a y) (∇ (ψ : EuclideanSpace ℝ ι → ℝ) y) (Gpos y)‖
      ≤ ‖TauCeti.PDE.matrixBilinearForm (a y)‖ * ‖∇ (ψ : EuclideanSpace ℝ ι → ℝ) y‖ * ‖Gpos y‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ max Lam 0 * ‖∇ (ψ : EuclideanSpace ℝ ι → ℝ) y‖ * ‖Gpos y‖ := by
        gcongr; exact (ha_bd y hy).trans (le_max_left Lam 0)
    _ = max Lam 0 * (‖∇ (ψ : EuclideanSpace ℝ ι → ℝ) y‖ * ‖Gpos y‖) := mul_assoc _ _ _

/-- **Neumann even reflection across an arbitrary hyperplane.** Let
`U, H : Opens (EuclideanSpace ℝ ι)` with `H = {x | c₀ < ⟪x, ν⟫_ℝ}` (`ν ≠ 0`) and `U` invariant
under `TauCeti.hyperplaneReflection ν c₀`. Let `v ∈ W^{1,2}(U ∩ H)` and let `a` be bounded and
measurable on `U ∩ H`. Suppose `v` satisfies the weak homogeneous Neumann equation
`∫_{U ∩ H} ⟨a ∇φ, ∇v⟩ dμ = 0` for every `φ ∈ 𝓓(U, ℝ)`. Then the even reflection `W ∈ W^{1,2}(U)`
solves `energyFormH1 (reflectPrincipal ν c₀ a) 0 0 W φ = 0` for all `φ ∈ 𝓓(U, ℝ)`. -/
theorem exists_w1p_evenReflection_neumann
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {U H : Opens (EuclideanSpace ℝ ι)} {ν : EuclideanSpace ℝ ι} (hν : ν ≠ 0) {c₀ : ℝ}
    (hH : ∀ x : EuclideanSpace ℝ ι, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hU : MapsTo (TauCeti.hyperplaneReflection ν c₀)
      (U : Set (EuclideanSpace ℝ ι)) (U : Set (EuclideanSpace ℝ ι)))
    (v : TauCeti.W1p μ (U ⊓ H) 2)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha_meas : AEStronglyMeasurable a (μ.restrict ((U : Set _) ∩ (H : Set _))))
    {Lam : ℝ} (ha_bd : ∀ x ∈ (U : Set _) ∩ (H : Set _),
      ‖TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ Lam)
    (hNeumann : ∀ φ : 𝓓(U, ℝ),
      ∫ x in (U : Set _) ∩ (H : Set _),
        TauCeti.PDE.matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (TauCeti.W1p.gradient v x) ∂μ = 0) :
    ∃ W : TauCeti.W1p μ U 2,
      (TauCeti.W1p.value W =ᵐ[μ.restrict (U : Set _)] fun x ↦
        if c₀ ≤ ⟪x, ν⟫_ℝ then TauCeti.W1p.value v x
        else TauCeti.W1p.value v (TauCeti.hyperplaneReflection ν c₀ x)) ∧
      (TauCeti.W1p.gradient W =ᵐ[μ.restrict ((U : Set _) ∩ (H : Set _))]
        TauCeti.W1p.gradient v) ∧
      (TauCeti.W1p.gradient W =ᵐ[μ.restrict ((U : Set _) ∩ {x | ⟪x, ν⟫_ℝ < c₀})]
        fun x ↦ (ℝ ∙ ν)ᗮ.reflection
          (TauCeti.W1p.gradient v (TauCeti.hyperplaneReflection ν c₀ x))) ∧
      (∀ φ : 𝓓(U, ℝ),
        TauCeti.PDE.energyFormH1 (TauCeti.PDE.reflectPrincipal ν c₀ a) 0 0 W
          (TauCeti.W1p.ofTestFunctionₗ μ U 2 φ) = 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨W, hW_val, hW_pos, hW_neg⟩ :=
    exists_w1p_evenReflection hν hH hU v
  refine ⟨W, hW_val, hW_pos, hW_neg, fun φ ↦ ?_⟩
  let ρ : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] EuclideanSpace ℝ ι := TauCeti.hyperplaneReflection ν c₀
  have hρρ : ∀ x, ρ (ρ x) = x := TauCeti.hyperplaneReflection_hyperplaneReflection ν c₀
  let Upos : Set (EuclideanSpace ℝ ι) := (U : Set _) ∩ (H : Set _)
  let Uneg : Set (EuclideanSpace ℝ ι) := (U : Set _) ∩ {x | ⟪x, ν⟫_ℝ < c₀}
  have hUpos_m : MeasurableSet Upos := (U.isOpen.inter H.isOpen).measurableSet
  have hUneg_m : MeasurableSet Uneg :=
    (U.isOpen.inter (isOpen_lt (Continuous.inner continuous_id continuous_const)
      continuous_const)).measurableSet
  have hsplit_ae : (U : Set (EuclideanSpace ℝ ι)) =ᵐ[μ] Upos ∪ Uneg := by
    refine ae_eq_set.2 ⟨?_, measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_hyperplane_eq_zero μ hν c₀)
      simp only [Set.mem_sdiff, mem_union, Upos, Uneg, mem_inter_iff, SetLike.mem_coe, hH,
        mem_ofPred_eq, not_or, not_and, not_lt] at hx
      exact le_antisymm (hx.2.1 hx.1) (hx.2.2 hx.1)
    · simp only [Set.mem_sdiff, mem_union, Upos, Uneg, mem_inter_iff, SetLike.mem_coe] at hx
      exact hx.2 (hx.1.elim And.left And.left)
  have hdisj : Disjoint Upos Uneg :=
    disjoint_left.2 fun x h1 h2 ↦ not_lt.2 ((hH x).1 h1.2).le h2.2
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  let f_int : EuclideanSpace ℝ ι → ℝ := fun x ↦
    TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.reflectPrincipal ν c₀ a x)
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ U 2 φ) x)
      (TauCeti.W1p.gradient W x)
  have hφ_grad := TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := U) 2 φ
  have hGpos_L2 : MemLp (TauCeti.W1p.gradient v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (μ.restrict Upos) := Lp.memLp _
  have hint_pos_fn : ∀ ψ : 𝓓(U, ℝ), IntegrableOn (fun y ↦
      TauCeti.PDE.matrixBilinearForm (a y) (∇ (ψ : EuclideanSpace ℝ ι → ℝ) y)
        (TauCeti.W1p.gradient v y)) Upos μ :=
    fun ψ ↦ integrableOn_halfSpace_matrix_grad ha_meas ha_bd hGpos_L2 ψ
  have hf_pos_ae : f_int =ᵐ[μ.restrict Upos]
      fun x ↦ TauCeti.PDE.matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        (TauCeti.W1p.gradient v x) := by
    have hφp := ae_mono (Measure.restrict_mono (show Upos ⊆ (U : Set _) from inter_subset_left)
      le_rfl) hφ_grad
    filter_upwards [hφp, hW_pos, ae_restrict_mem hUpos_m] with x hxφ hxW hx
    have hpos : c₀ ≤ ⟪x, ν⟫_ℝ := ((hH x).1 hx.2).le
    simp only [f_int, TauCeti.W1p.gradient_ofTestFunctionₗ, hxφ, hxW,
      TauCeti.PDE.reflectPrincipal_of_le hpos]
  have hf_pos : IntegrableOn f_int Upos μ := (hint_pos_fn φ).congr_fun_ae hf_pos_ae.symm
  have hρ_mp : MeasurePreserving ρ μ μ := TauCeti.measurePreserving_hyperplaneReflection μ ν c₀
  have hρ_emb : MeasurableEmbedding ρ := ρ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hρ_pre : ρ ⁻¹' Upos = Uneg := by
    ext x
    simp only [ρ, Upos, Uneg, mem_preimage, mem_inter_iff, SetLike.mem_coe, hH, mem_ofPred_eq,
      inner_hyperplaneReflection hν]
    constructor
    · rintro ⟨hxU, hgt⟩
      exact ⟨by simpa [hρρ x] using hU hxU, by linarith⟩
    · rintro ⟨hxU, hlt⟩
      exact ⟨hU hxU, by linarith⟩
  let φ_ref : 𝓓(U, ℝ) := reflectTestFun hU φ
  have hf_neg_ae : f_int =ᵐ[μ.restrict Uneg]
      fun x ↦ TauCeti.PDE.matrixBilinearForm (a (ρ x))
        (∇ (φ_ref : EuclideanSpace ℝ ι → ℝ) (ρ x)) (TauCeti.W1p.gradient v (ρ x)) := by
    have hφn := ae_mono (Measure.restrict_mono (show Uneg ⊆ (U : Set _) from inter_subset_left)
      le_rfl) hφ_grad
    filter_upwards [hφn, hW_neg, ae_restrict_mem hUneg_m] with x hxφ hxW hx
    have hlt : ⟪x, ν⟫_ℝ < c₀ := hx.2
    have h1 := TauCeti.PDE.energyIntegrand_pullback_hyperplaneReflection (a := a)
      (b := (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (c := (0 : EuclideanSpace ℝ ι → ℝ))
      (ν := ν) (c₀ := c₀) (x := x) (0, TauCeti.W1p.gradient W x)
      (0, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.driftForm_apply,
      TauCeti.PDE.massForm_apply, Pi.zero_apply, mul_zero, inner_zero_left, add_zero] at h1
    have h2 : f_int x = TauCeti.PDE.matrixBilinearForm (a (ρ x))
        ((ℝ ∙ ν)ᗮ.reflection (∇ (φ : EuclideanSpace ℝ ι → ℝ) x))
        ((ℝ ∙ ν)ᗮ.reflection (TauCeti.W1p.gradient W x)) := by
      simp only [f_int, TauCeti.W1p.gradient_ofTestFunctionₗ, hxφ,
        TauCeti.PDE.reflectPrincipal_of_lt hlt]
      exact h1
    rw [h2, hxW, Submodule.reflection_reflection, gradient_reflectTestFun]
  have hf_neg : IntegrableOn f_int Uneg μ := by
    have h1 : IntegrableOn (fun x ↦ TauCeti.PDE.matrixBilinearForm (a (ρ x))
        (∇ (φ_ref : EuclideanSpace ℝ ι → ℝ) (ρ x)) (TauCeti.W1p.gradient v (ρ x))) Uneg μ := by
      rw [← hρ_pre]
      exact (hρ_mp.integrableOn_comp_preimage hρ_emb).2 (hint_pos_fn φ_ref)
    exact h1.congr_fun_ae hf_neg_ae.symm
  have hneg_eq_pos : ∫ x in Uneg, f_int x ∂μ =
      ∫ y in Upos, TauCeti.PDE.matrixBilinearForm (a y)
        (∇ (φ_ref : EuclideanSpace ℝ ι → ℝ) y) (TauCeti.W1p.gradient v y) ∂μ := by
    rw [integral_congr_ae hf_neg_ae, ← hρ_pre]
    exact hρ_mp.setIntegral_preimage_emb hρ_emb
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (a y)
        (∇ (φ_ref : EuclideanSpace ℝ ι → ℝ) y) (TauCeti.W1p.gradient v y)) Upos
  rw [setIntegral_congr_set hsplit_ae, setIntegral_union hdisj hUneg_m hf_pos hf_neg,
    integral_congr_ae hf_pos_ae, hneg_eq_pos, hNeumann φ, hNeumann φ_ref, add_zero]

/-! ### Small-oscillation Morrey gradient energy decay in `ℝ^{n + 1}` -/

/-- **Morrey gradient decay for small-oscillation divergence-form equations.** For any dimension
`n + 1`, any constant uniformly elliptic reference matrix `A₀`, and any Campanato–Morrey exponent
`γ ∈ (0, n + 1)`, there exist constants `ε₀ > 0` and `C₀ > 0` such that if
`a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` is measurable on an
open set `Ω` with `‖matrixBilinearForm (a x) - matrixBilinearForm A₀‖ ≤ ε₀` on `Ω`, and
`w ∈ W^{1,2}(Ω)` satisfies `energyFormH1 a 0 0 w φ = 0` for every test function `φ ∈ 𝓓(Ω, ℝ)`,
then every ball `ball y r ⊆ Ω` and `0 < ρ ≤ r` satisfy
`∫_{ball y ρ} ‖∇w‖² ≤ C₀ (ρ / r)^γ ∫_{ball y r} ‖∇w‖²`. -/
theorem exists_morrey_gradient_decay_smallOsc
    {n : ℕ} {A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hA₀ : TauCeti.PDE.UniformlyEllipticOn
      (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ ↦ A₀) lam Lam)
    {γ : ℝ} (hγ0 : 0 < γ) (hγn : γ < (n + 1 : ℝ)) :
    ∃ ε₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a (volume.restrict (Ω : Set _)) →
        (∀ x ∈ (Ω : Set _), ‖TauCeti.PDE.matrixBilinearForm (a x) -
          TauCeti.PDE.matrixBilinearForm A₀‖ ≤ ε₀) →
        ∀ {w : TauCeti.W1p volume Ω 2},
          (∀ φ : 𝓓(Ω, ℝ), TauCeti.PDE.energyFormH1 a 0 0 w
            (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = 0) →
          ∀ {y : EuclideanSpace ℝ (Fin (n + 1))} {r ρ : ℝ},
            ball y r ⊆ (Ω : Set _) → 0 < ρ → ρ ≤ r →
            ∫ x in ball y ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
              C₀ * (ρ / r) ^ γ * ∫ x in ball y r, ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
  have hlam : 0 < lam := hA₀.pos
  have hA₀_lo : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      lam * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ.ofLp :=
    fun ξ ↦ hA₀.lower_bound (mem_univ (0 : EuclideanSpace ℝ (Fin (n + 1)))) ξ
  have hA₀_hi : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      A₀.toQuadraticForm' ξ.ofLp ≤ Lam * ‖ξ‖ ^ 2 :=
    fun ξ ↦ hA₀.toQuadraticForm'_le (mem_univ (0 : EuclideanSpace ℝ (Fin (n + 1)))) ξ
  set K₀ : ℝ := 4 * (2 ^ (n + 1) * √(Lam / lam) ^ (n + 1))
  have hK₀_pos : 0 < K₀ := by
    have hlam_le : 0 < Lam := hlam.trans_le hA₀.le
    positivity
  set δ : ℝ := (n + 1 : ℝ) - γ
  have hδ_pos : 0 < δ := sub_pos.2 hγn
  set τ : ℝ := min (1 / 2 : ℝ) ((1 / (2 * K₀)) ^ (1 / δ))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hτ_lt : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ_n : K₀ * τ ^ (n + 1) ≤ (1 / 2 : ℝ) * τ ^ γ := by
    have hτ_δ : τ ^ δ ≤ 1 / (2 * K₀) := by
      calc τ ^ δ ≤ ((1 / (2 * K₀)) ^ (1 / δ)) ^ δ :=
            Real.rpow_le_rpow hτ_pos.le (min_le_right _ _) hδ_pos.le
        _ = (1 / (2 * K₀)) ^ ((1 / δ) * δ) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / (2 * K₀) := by rw [one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
    have hpow_eq : τ ^ (n + 1) = τ ^ δ * τ ^ γ := by
      rw [← Real.rpow_natCast τ (n + 1), ← Real.rpow_add hτ_pos]
      congr 1; push_cast; ring
    calc K₀ * τ ^ (n + 1) = (K₀ * τ ^ δ) * τ ^ γ := by rw [hpow_eq]; ring
      _ ≤ (K₀ * (1 / (2 * K₀))) * τ ^ γ := by gcongr
      _ = (1 / 2 : ℝ) * τ ^ γ := by field_simp [hK₀_pos.ne']
  set C_diff : ℝ := (K₀ + 2) * (2 / lam ^ 2)
  have hCdiff_pos : 0 < C_diff := by positivity
  set ε₀ : ℝ := Real.sqrt (τ ^ γ / (2 * C_diff))
  have hτγ_pos : 0 < τ ^ γ := Real.rpow_pos_of_pos hτ_pos γ
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.2 (by positivity)
  have hε₀_sq : C_diff * ε₀ ^ 2 = (1 / 2 : ℝ) * τ ^ γ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hCdiff_pos.ne']
  refine ⟨ε₀, hε₀_pos, τ ^ (-γ), Real.rpow_pos_of_pos hτ_pos _,
    fun {Ω a} ha_meas ha_eps {w} hw {y r ρ} hball hρ hρr ↦ ?_⟩
  have hr : 0 < r := hρ.trans_le hρr
  -- One-step decay on any subball `ball y s ⊆ Ω` with `0 < s`:
  have hone : ∀ s : ℝ, 0 < s → ball y s ⊆ (Ω : Set _) →
      ∫ x in ball y (τ * s), ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
        τ ^ γ * ∫ x in ball y s, ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
    intro s hs hBs
    set Bs : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y s, isOpen_ball⟩
    have hA_ell : TauCeti.PDE.UniformlyEllipticOn (Bs : Set _) (fun _ ↦ A₀) lam Lam :=
      hA₀.mono_set (subset_univ _)
    obtain ⟨h, ⟨hhw, hh0⟩, -⟩ :=
      hA_ell.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
        (b := 0) (c := 0) aestronglyMeasurable_const aestronglyMeasurable_const
        aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (gamma := 0)
        (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (z := y) (R := s) Subset.rfl
        (by simpa using hlam) 0 (TauCeti.W1p.restrictL hBs w)
    have hwh : TauCeti.W1p.restrictL hBs w - h ∈ TauCeti.w1p0Submodule volume Bs 2 := by
      simpa using (TauCeti.w1p0Submodule volume Bs 2).neg_mem hhw
    have hfrozen := TauCeti.PDE.setIntegral_norm_gradient_sq_le_add_of_frozen
      (n := n) (A := A₀) (u := w) (lam := lam) (Lam := Lam)
      hlam hA₀_lo hA₀_hi (w := h) hh0 hBs (mul_pos hτ_pos hs)
      (mul_le_of_le_one_left hs.le hτ_lt.le)
    have hdiff := TauCeti.PDE.UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le
      (B := Bs) (A := A₀) hA_ell hBs
      (ha_meas.mono_measure (Measure.restrict_mono hBs le_rfl))
      (ε := ε₀) (fun x hx ↦ ha_eps x (hBs hx))
      (G := 0) (fun φ ↦ by simp [hw φ]) (c := 0) (by simp) hwh hh0
    have hgrad_int : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) (ball y s) :=
      ((Lp.memLp (TauCeti.W1p.gradient w)).mono_measure
        (Measure.restrict_mono hBs le_rfl)).integrable_norm_pow two_ne_zero
    have hdev_le : ∫ x in ball y s,
        ‖TauCeti.PDE.matrixBilinearForm (a x) - TauCeti.PDE.matrixBilinearForm A₀‖ ^ 2 *
          ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
        ε₀ ^ 2 * ∫ x in ball y s, ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ (hgrad_int.const_mul _) isOpen_ball.measurableSet fun x hx ↦ ?_
      · have hθm : AEStronglyMeasurable
            (fun x ↦ ‖TauCeti.PDE.matrixBilinearForm (a x) -
              TauCeti.PDE.matrixBilinearForm A₀‖ ^ 2)
            (volume.restrict (ball y s)) :=
          (TauCeti.PDE.aestronglyMeasurable_norm_matrixBilinearForm_sub
            (ha_meas.mono_measure (Measure.restrict_mono hBs le_rfl)) A₀).pow 2
        refine hgrad_int.bdd_mul (c := ε₀ ^ 2) hθm
          ((ae_restrict_iff' isOpen_ball.measurableSet).2
            (Eventually.of_forall fun x hx ↦ ?_))
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        gcongr
        exact ha_eps x (hBs hx)
      · gcongr
        exact ha_eps x (hBs hx)
    simp only [sub_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero,
      add_zero, mul_div_cancel_right₀ _ hs.ne'] at hfrozen hdiff
    have hE0 : 0 ≤ ∫ x in ball y s, ‖TauCeti.W1p.gradient w x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    let E : ℝ := ∫ x in ball y s, ‖TauCeti.W1p.gradient w x‖ ^ 2
    let D : ℝ := ∫ x in ball y s, ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient h x‖ ^ 2
    have hD : D ≤ (2 / lam ^ 2) * (ε₀ ^ 2 * E) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hdev_le (by positivity))
    have hstep : ∫ x in ball y (τ * s), ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
        (K₀ * τ ^ (n + 1) + C_diff * ε₀ ^ 2) * E := by
      have hK_nn : 0 ≤ K₀ + 2 := by positivity
      calc ∫ x in ball y (τ * s), ‖TauCeti.W1p.gradient w x‖ ^ 2
          ≤ K₀ * τ ^ (n + 1) * E + (K₀ + 2) * D := hfrozen
        _ ≤ K₀ * τ ^ (n + 1) * E + (K₀ + 2) * ((2 / lam ^ 2) * (ε₀ ^ 2 * E)) := by
            gcongr
        _ = (K₀ * τ ^ (n + 1) + C_diff * ε₀ ^ 2) * E := by
            dsimp only [C_diff]; ring
    have hcoeff : K₀ * τ ^ (n + 1) + C_diff * ε₀ ^ 2 ≤ τ ^ γ := by
      linarith [hτ_n, hε₀_sq]
    exact hstep.trans (mul_le_mul_of_nonneg_right hcoeff hE0)
  -- Iterate `hone` along `τ^k * r`.
  have hiter : ∀ k : ℕ, ∫ x in ball y (τ ^ k * r), ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
      (τ ^ k) ^ γ * ∫ x in ball y r, ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : ball y (τ ^ k * r) ⊆ (Ω : Set _) :=
        (ball_subset_ball (mul_le_of_le_one_left hr.le
          (pow_le_one₀ hτ_pos.le hτ_lt.le))).trans hball
      have h1 := hone (τ ^ k * r) (mul_pos (pow_pos hτ_pos k) hr) hsub
      rw [show τ * (τ ^ k * r) = τ ^ (k + 1) * r by ring] at h1
      calc ∫ x in ball y (τ ^ (k + 1) * r), ‖TauCeti.W1p.gradient w x‖ ^ 2
          ≤ τ ^ γ * ∫ x in ball y (τ ^ k * r), ‖TauCeti.W1p.gradient w x‖ ^ 2 := h1
        _ ≤ τ ^ γ * ((τ ^ k) ^ γ * ∫ x in ball y r, ‖TauCeti.W1p.gradient w x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg hτ_pos.le _)
        _ = (τ ^ (k + 1)) ^ γ * ∫ x in ball y r, ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
            rw [← mul_assoc, ← Real.mul_rpow hτ_pos.le (pow_nonneg hτ_pos.le k), pow_succ']
  -- Find `k : ℕ` with `τ^(k+1) * r < ρ ≤ τ^k * r`.
  have hex : ∃ k : ℕ, τ ^ (k + 1) * r < ρ ∧ ρ ≤ τ ^ k * r := by
    have htend : Tendsto (fun n : ℕ ↦ τ ^ n * r) atTop (𝓝 (0 * r)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hτ_pos.le hτ_lt).mul_const r
    rw [zero_mul] at htend
    have hlt_ex : ∃ n : ℕ, τ ^ n * r < ρ := ((tendsto_order.1 htend).2 ρ hρ).exists
    let m : ℕ := Nat.find hlt_ex
    have hm : τ ^ m * r < ρ := Nat.find_spec hlt_ex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero, one_mul] at hm
      exact not_lt_of_ge hρr hm
    refine ⟨m - 1, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel hm_pos]
    · exact not_lt.1 (Nat.find_min hlt_ex (Nat.sub_lt hm_pos zero_lt_one))
  obtain ⟨k, hlo, hhi⟩ := hex
  have hmono : ∫ x in ball y ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
      ∫ x in ball y (τ ^ k * r), ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (ball_subset_ball hhi))
    exact ((Lp.memLp (TauCeti.W1p.gradient w)).mono_measure
      (Measure.restrict_mono ((ball_subset_ball
        (mul_le_of_le_one_left hr.le (pow_le_one₀ hτ_pos.le hτ_lt.le))).trans hball)
        le_rfl)).integrable_norm_pow two_ne_zero
  have hpow_le : (τ ^ k) ^ γ ≤ τ ^ (-γ) * (ρ / r) ^ γ := by
    have hdiv : τ ^ (k + 1) ≤ ρ / r := (le_div_iff₀ hr).2 hlo.le
    have h1 : (τ ^ (k + 1)) ^ γ ≤ (ρ / r) ^ γ :=
      Real.rpow_le_rpow (pow_nonneg hτ_pos.le _) hdiv hγ0.le
    rw [pow_succ', Real.mul_rpow hτ_pos.le (pow_nonneg hτ_pos.le _)] at h1
    calc (τ ^ k) ^ γ
        = τ ^ (-γ) * (τ ^ γ * (τ ^ k) ^ γ) := by
          rw [← mul_assoc, ← Real.rpow_add hτ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ τ ^ (-γ) * (ρ / r) ^ γ :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hτ_pos.le _)
  have hE0 : 0 ≤ ∫ x in ball y r, ‖TauCeti.W1p.gradient w x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact hmono.trans ((hiter k).trans (mul_le_mul_of_nonneg_right hpow_le hE0))

end PaperLib.MumfordShah
