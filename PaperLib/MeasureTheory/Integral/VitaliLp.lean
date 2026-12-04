module

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.NormedSpace.KadecKlee
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Vitali Convergence, Weak `Lᵖ` Limits, and the Kadec–Klee Bridge

This module combines Vitali's convergence theorem, Hölder duality, σ-finite exhaustion by
`spanningSets`, uniform convexity of `Lᵖ` (`1 < p < ∞`), and the Kadec–Klee property into a
reusable `Lᵖ` weak-to-strong convergence toolkit:

1. **Finite-measure weak-pairing convergence**: uniformly `Lᵖ`-bounded sequences (`1 < p`) that
   converge almost everywhere yield `Lᵖ` limits and convergent integral pairings against every
   `L^q` test function (`p⁻¹ + q⁻¹ = 1`).
2. **Subcritical strong `L^b` convergence**: on finite-measure spaces, uniform `L^a`-boundedness
   with almost-everywhere convergence implies strong `L^b` convergence for all `1 ≤ b < a`.
3. **σ-Finite weak convergence**: combining the finite-measure pairing theorem with exhaustion by
   `spanningSets` and `L^q` dominated convergence yields weak `Lᵖ` pairing convergence and
   convergence in `WeakSpace 𝕜 (Lp 𝕜 p μ)` for `1 < p < ∞`.
4. **Kadec–Klee / Radon–Riesz `Lᵖ` bridge**: weak convergence in `Lᵖ(μ)` (`1 < p < ∞`) together
   with `limsup ‖u k‖_p ≤ ‖v‖_p` implies strong `Lᵖ` convergence, in both `WeakSpace` and
   test-pairing formulations, as well as the Vitali–Scheffé `a.e.`-plus-`limsup` corollary.
5. **Sharpness witnesses** on `([0, 1], volume.restrict (Icc 0 1))`: a concentrating `L²`-bounded
   sequence converging weakly in `L²` and strongly in `L^b` (`1 ≤ b < 2`) while failing strong `L²`
   convergence, and an `L¹`-bounded sequence converging almost everywhere to `0` while failing weak
   pairing against `1 ∈ L^∞`.

## Main declarations

* `MeasureTheory.memLp_of_eLpNorm_le_of_ae_tendsto`: uniform `Lᵖ` boundedness and `a.e.`
  convergence yield `MemLp` for the limit on any measure space.
* `MeasureTheory.unifIntegrable_mul_of_bdd_lp`: uniform `Lᵖ` boundedness (`1 < p`) paired with an
  `L^q` test function produces an `L¹`-uniformly integrable family.
* `MeasureTheory.tendsto_integral_mul_of_bdd_lp_of_ae_tendsto`: finite-measure Vitali weak-pairing
  convergence.
* `MeasureTheory.unifIntegrable_of_eLpNorm_le`: uniform `Lᵖ` boundedness implies `L^q` uniform
  integrability for `1 ≤ q < p`.
* `MeasureTheory.tendsto_eLpNorm_sub_zero_of_bdd_lp_of_ae_tendsto`,
  `MeasureTheory.tendsto_eLpNorm_zero_of_bdd_lp_of_ae_tendsto`,
  `MeasureTheory.tendsto_integral_rpow_zero_of_bdd_lp_of_ae_tendsto`,
  `MeasureTheory.tendsto_integral_rpow_sub_zero_of_bdd_lp_of_ae_tendsto`,
  `MeasureTheory.tendsto_integral_abs_rpow_zero_of_bdd_lp_of_ae_tendsto`: subcritical strong `L^b`
  and `L^b`-power integral convergence (`1 ≤ b < a`) on finite-measure spaces.
* `MeasureTheory.tendsto_integral_mul_of_bdd_lp_of_ae_tendsto_sigmaFinite`,
  `MeasureTheory.tendsto_toWeakSpace_of_bdd_lp_of_ae_tendsto`,
  `MeasureTheory.Lp.tendsto_toWeakSpace_of_bdd_of_ae_tendsto`: weak `Lᵖ` convergence on σ-finite
  measure spaces.
* `MeasureTheory.Lp.tendsto_of_tendsto_weak_of_limsup_le`,
  `MeasureTheory.tendsto_eLpNorm_sub_zero_of_tendsto_weak_of_limsup_le`,
  `MeasureTheory.tendsto_eLpNorm_sub_zero_of_forall_integral_mul_tendsto`,
  `MeasureTheory.tendsto_eLpNorm_sub_zero_of_ae_tendsto_of_limsup_le`: Kadec–Klee / Radon–Riesz
  `Lᵖ` strong convergence bridge (`1 < p < ∞`).
* `MeasureTheory.exists_vitali_l2_weak_subcritical_not_strong`,
  `MeasureTheory.exists_vitali_l1_weak_convergence_failure`: sharpness witnesses on `[0, 1]`.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section FiniteWeakPairing

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- On any measure space, if a sequence of `μ`-a.e. strongly measurable functions `f k` is
uniformly bounded in `Lᵖ(μ)` by `M < ∞` and converges `μ`-a.e. to `g`, then `g ∈ Lᵖ(μ)` with
`eLpNorm g p μ ≤ M`. -/
theorem memLp_of_eLpNorm_le_of_ae_tendsto {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : ℕ → α → E} {g : α → E} (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞}
    (hM_top : M ≠ ∞) (hM : ∀ k, eLpNorm (f k) p μ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) : MemLp g p μ := by
  have hg_meas : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  exact (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hM) hf hg_meas hlim).trans_lt
    hM_top.lt_top

/-- On any measure space, if `1 < p` with Hölder conjugate `q`, `f k` is uniformly bounded in
`Lᵖ(μ)` by `M < ∞`, and `ψ ∈ L^q(μ)`, then the products `x ↦ f k x * ψ x` are uniformly
integrable in `L¹(μ)`. -/
theorem unifIntegrable_mul_of_bdd_lp {𝕜 : Type*} [NormedRing 𝕜] {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hp : 1 < p) {f : ℕ → α → 𝕜} {ψ : α → 𝕜} {M : ℝ≥0∞}
    (hM_top : M ≠ ∞) (hM : ∀ k, eLpNorm (f k) p μ ≤ M) (hψ : MemLp ψ q μ) :
    UnifIntegrable (fun k x ↦ f k x * ψ x) 1 μ := by
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hM1_ne_top : M + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hM_top, ENNReal.one_ne_top⟩
  refine unifIntegrable_iff.2 fun ε hε ↦ ?_
  have hε' : 0 < ε / (M + 1) := ENNReal.div_pos hε.ne' hM1_ne_top
  obtain ⟨δ, hδ_pos, hδ⟩ := unifIntegrable_iff.1 (unifIntegrable_const (ι := Unit) hq1 hq_top hψ)
    (ε / (M + 1)) hε'
  refine ⟨δ, hδ_pos, fun k s hs ↦ ?_⟩
  calc eLpNorm (fun x ↦ f k x * ψ x) 1 (μ.restrict s)
      ≤ eLpNorm (f k) p (μ.restrict s) * eLpNorm ψ q (μ.restrict s) := by
        change eLpNorm (f k • ψ) 1 (μ.restrict s) ≤ _
        exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f k) (f := ψ) zero_lt_one
    _ ≤ eLpNorm (f k) p μ * eLpNorm ψ q (μ.restrict s) :=
        mul_le_mul' (eLpNorm_mono_measure (f k) Measure.restrict_le_self) le_rfl
    _ ≤ M * (ε / (M + 1)) := mul_le_mul' (hM k) (hδ () s hs)
    _ ≤ (M + 1) * (ε / (M + 1)) := by gcongr; exact le_self_add
    _ ≤ ε := ENNReal.mul_div_le

/-- **Finite-measure Vitali weak-pairing convergence**: on a finite measure space, if `1 < p` with
Hölder conjugate `q`, `f : ℕ → α → 𝕜` is `μ`-a.e. strongly measurable, uniformly `Lᵖ`-bounded,
converges `μ`-a.e. to `g`, and `ψ ∈ L^q(μ)`, then `∫ x, f k x * ψ x ∂μ → ∫ x, g x * ψ x ∂μ`. -/
theorem tendsto_integral_mul_of_bdd_lp_of_ae_tendsto [IsFiniteMeasure μ] {𝕜 : Type*}
    [RCLike 𝕜] {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 < p) {f : ℕ → α → 𝕜} {g ψ : α → 𝕜}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) p μ ≤ M) (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hψ : MemLp ψ q μ) :
    Tendsto (fun k ↦ ∫ x, f k x * ψ x ∂μ) atTop (𝓝 (∫ x, g x * ψ x ∂μ)) := by
  have hf_mem (k : ℕ) : MemLp (f k) p μ := (hM k).trans_lt hM_top.lt_top
  have hg_mem : MemLp g p μ := memLp_of_eLpNorm_le_of_ae_tendsto hf hM_top hM hlim
  have hprod_meas (k : ℕ) : AEStronglyMeasurable (fun x ↦ f k x * ψ x) μ :=
    (hf k).mul hψ.aestronglyMeasurable
  have hgψ_mem : MemLp (fun x ↦ g x * ψ x) 1 μ := hg_mem.mul hψ
  have hui : UnifIntegrable (fun k x ↦ f k x * ψ x) 1 μ :=
    unifIntegrable_mul_of_bdd_lp hp hM_top hM hψ
  have hprod_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x * ψ x) atTop (𝓝 (g x * ψ x)) :=
    hlim.mono fun x hx ↦ hx.mul_const (ψ x)
  have hL1 : Tendsto (fun k ↦ eLpNorm ((fun x ↦ f k x * ψ x) - (fun x ↦ g x * ψ x)) 1 μ)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hprod_meas hgψ_mem hui hprod_lim
  rw [tendsto_iff_edist_tendsto_0]
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hL1 ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hint_fk : Integrable (fun x ↦ f k x * ψ x) μ := (hf_mem k).integrable_mul hψ
  have hint_g : Integrable (fun x ↦ g x * ψ x) μ := hg_mem.integrable_mul hψ
  calc edist (∫ x, f k x * ψ x ∂μ) (∫ x, g x * ψ x ∂μ)
      = ‖∫ x, (f k x * ψ x - g x * ψ x) ∂μ‖ₑ := by
        rw [eDist_eq_eNorm_sub, ← integral_sub hint_fk hint_g]
    _ ≤ ∫⁻ x, ‖f k x * ψ x - g x * ψ x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm ((fun x ↦ f k x * ψ x) - (fun x ↦ g x * ψ x)) 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ ε := hN k hk

end FiniteWeakPairing

section SubcriticalStrong

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- On any measure space, uniform boundedness in `Lᵖ(μ)` by `M < ∞` implies uniform integrability
in `L^q(μ)` for every exponent `1 ≤ q < p`. -/
theorem unifIntegrable_of_eLpNorm_le {ι : Type*} {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q < p)
    {f : ι → α → E} {M : ℝ≥0∞} (hM_top : M ≠ ∞) (hM : ∀ i, eLpNorm (f i) p μ ≤ M) :
    UnifIntegrable f q μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_top : q ≠ ∞ := hqp.ne_top
  have hθ_pos : 0 < 1 / q.toReal - 1 / p.toReal := by
    rw [sub_pos]
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp only [ENNReal.toReal_top, div_zero, one_div, inv_pos]
      exact ENNReal.toReal_pos hq0 hq_top
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      exact one_div_lt_one_div_of_lt hq_pos (ENNReal.toReal_strict_mono hp_top hqp)
  set θ : ℝ := 1 / q.toReal - 1 / p.toReal
  have hM1_ne_top : M + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hM_top, ENNReal.one_ne_top⟩
  refine unifIntegrable_iff.2 fun ε hε ↦ ?_
  set η : ℝ≥0∞ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_le : η ≤ ε := min_le_left ε 1
  set δ : ℝ≥0∞ := (η / (M + 1)) ^ θ⁻¹
  have hδ_pos : 0 < δ :=
    ENNReal.rpow_pos (ENNReal.div_pos hη_pos.ne' hM1_ne_top)
      (ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1))
        (by simp))
  refine ⟨δ, hδ_pos, fun i s hs ↦ ?_⟩
  calc eLpNorm (f i) q (μ.restrict s)
      ≤ eLpNorm (f i) p (μ.restrict s) * (μ.restrict s Set.univ) ^ θ :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hqp.le (zero_lt_one.trans_le hq)
    _ ≤ M * δ ^ θ := by
        gcongr
        · exact (eLpNorm_mono_measure (f i) Measure.restrict_le_self).trans (hM i)
        · simpa [Measure.restrict_apply_univ] using hs
    _ = M * (η / (M + 1)) := by
        rw [ENNReal.rpow_inv_rpow hθ_pos.ne']
    _ ≤ (M + 1) * (η / (M + 1)) := by gcongr; exact le_self_add
    _ = η := ENNReal.mul_div_cancel (by positivity) hM1_ne_top
    _ ≤ ε := hη_le

/-- Subcritical strong `L^q` convergence on a finite measure space for `1 ≤ q < p ≤ ∞`. -/
theorem tendsto_eLpNorm_sub_zero_of_eLpNorm_le_of_ae_tendsto [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q < p) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) p μ ≤ M) (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k ↦ eLpNorm (f k - g) q μ) atTop (𝓝 0) := by
  have hg_p : MemLp g p μ := memLp_of_eLpNorm_le_of_ae_tendsto hf hM_top hM hlim
  have hg_q : MemLp g q μ := hg_p.mono_exponent hqp.le
  have hui : UnifIntegrable f q μ := unifIntegrable_of_eLpNorm_le hq hqp hM_top hM
  exact tendsto_Lp_finite_of_tendsto_ae hq hqp.ne_top hf hg_q hui hlim

/-- **Vitali subcritical strong `L^b` convergence (difference form)**: on a finite measure space,
if `1 ≤ b < a`, `f : ℕ → α → E` is `μ`-a.e. strongly measurable, uniformly `L^a`-bounded, and
converges `μ`-a.e. to `g`, then `eLpNorm (f k - g) (ENNReal.ofReal b) μ → 0`. -/
theorem tendsto_eLpNorm_sub_zero_of_bdd_lp_of_ae_tendsto [IsFiniteMeasure μ]
    {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) (ENNReal.ofReal a) μ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k ↦ eLpNorm (f k - g) (ENNReal.ofReal b) μ) atTop (𝓝 0) := by
  have hq : 1 ≤ ENNReal.ofReal b := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hb
  have hqp : ENNReal.ofReal b < ENNReal.ofReal a :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hba
  exact tendsto_eLpNorm_sub_zero_of_eLpNorm_le_of_ae_tendsto hq hqp hf hM_top hM hlim

/-- **Vitali subcritical strong `L^b` convergence**: on a finite measure space, if `1 ≤ b < a`,
`f : ℕ → α → E` is `μ`-a.e. strongly measurable, uniformly `L^a`-bounded, and converges `μ`-a.e.
to `0`, then `eLpNorm (f k) (ENNReal.ofReal b) μ → 0`. -/
theorem tendsto_eLpNorm_zero_of_bdd_lp_of_ae_tendsto [IsFiniteMeasure μ]
    {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) {f : ℕ → α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) (ENNReal.ofReal a) μ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (f k) (ENNReal.ofReal b) μ) atTop (𝓝 0) := by
  have hsub := tendsto_eLpNorm_sub_zero_of_bdd_lp_of_ae_tendsto hb hba hf hM_top hM hlim
  exact hsub.congr fun k ↦ by congr 1; ext x; simp

/-- **Vitali subcritical `L^b`-power integral convergence**: on a finite measure space, if
`1 ≤ b < a`, `f : ℕ → α → E` is `μ`-a.e. strongly measurable, uniformly `L^a`-bounded, and
converges `μ`-a.e. to `0`, then `∫ x, ‖f k x‖ ^ b ∂μ → 0`. -/
theorem tendsto_integral_rpow_zero_of_bdd_lp_of_ae_tendsto [IsFiniteMeasure μ]
    {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) {f : ℕ → α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) (ENNReal.ofReal a) μ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, ‖f k x‖ ^ b ∂μ) atTop (𝓝 0) := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hnorm_tendsto := tendsto_eLpNorm_zero_of_bdd_lp_of_ae_tendsto hb hba hf hM_top hM hlim
  have hreal_tendsto :
      Tendsto (fun k ↦ (eLpNorm (f k) (ENNReal.ofReal b) μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm_tendsto
  have hrpow_tendsto :
      Tendsto (fun k ↦ (eLpNorm (f k) (ENNReal.ofReal b) μ).toReal ^ b) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hb_pos.ne'] using hreal_tendsto.rpow_const (Or.inr hb_pos.le)
  have hq0 : ENNReal.ofReal b ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hb_pos
  have hq_top : ENNReal.ofReal b ≠ ∞ := ENNReal.ofReal_ne_top
  refine hrpow_tendsto.congr fun k ↦ ?_
  have hk_a : MemLp (f k) (ENNReal.ofReal a) μ := (hM k).trans_lt hM_top.lt_top
  have hk_b : MemLp (f k) (ENNReal.ofReal b) μ :=
    hk_a.mono_exponent (ENNReal.ofReal_le_ofReal hba.le)
  have heq := hk_b.eLpNorm_eq_integral_rpow_norm hq0 hq_top
  rw [ENNReal.toReal_ofReal hb_pos.le] at heq
  have hI_nonneg : 0 ≤ ∫ x, ‖f k x‖ ^ b ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI_nonneg _), ← Real.rpow_mul hI_nonneg,
    inv_mul_cancel₀ hb_pos.ne', Real.rpow_one]

/-- **Vitali subcritical `L^b`-power integral convergence (difference form)**: on a finite measure
space, if `1 ≤ b < a`, `f : ℕ → α → E` is `μ`-a.e. strongly measurable, uniformly `L^a`-bounded,
and converges `μ`-a.e. to `g`, then `∫ x, ‖f k x - g x‖ ^ b ∂μ → 0`. -/
theorem tendsto_integral_rpow_sub_zero_of_bdd_lp_of_ae_tendsto [IsFiniteMeasure μ]
    {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) (ENNReal.ofReal a) μ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k ↦ ∫ x, ‖f k x - g x‖ ^ b ∂μ) atTop (𝓝 0) := by
  have ha1 : 1 ≤ ENNReal.ofReal a :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hb.trans hba.le)
  have hg_mem : MemLp g (ENNReal.ofReal a) μ :=
    memLp_of_eLpNorm_le_of_ae_tendsto hf hM_top hM hlim
  have hg_le : eLpNorm g (ENNReal.ofReal a) μ ≤ M :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hM) hf hg_mem.aestronglyMeasurable hlim
  have hsub_M : ∀ k, eLpNorm (f k - g) (ENNReal.ofReal a) μ ≤ 2 * M := fun k ↦
    (eLpNorm_sub_le ha1).trans (by rw [two_mul]; exact add_le_add (hM k) hg_le)
  have hsub_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ (f k - g) x) atTop (𝓝 0) :=
    hlim.mono fun x hx ↦ by simpa only [Pi.sub_apply, sub_self] using hx.sub_const (g x)
  exact tendsto_integral_rpow_zero_of_bdd_lp_of_ae_tendsto hb hba
    (fun k ↦ (hf k).sub hg_mem.aestronglyMeasurable)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM_top) hsub_M hsub_lim

/-- Real absolute-value specialization of `tendsto_integral_rpow_zero_of_bdd_lp_of_ae_tendsto`:
under the same hypotheses for `f : ℕ → α → ℝ`, `∫ x, |f k x| ^ b ∂μ → 0`. -/
theorem tendsto_integral_abs_rpow_zero_of_bdd_lp_of_ae_tendsto [IsFiniteMeasure μ]
    {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) {f : ℕ → α → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) (ENNReal.ofReal a) μ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, |f k x| ^ b ∂μ) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using
    tendsto_integral_rpow_zero_of_bdd_lp_of_ae_tendsto hb hba hf hM_top hM hlim

end SubcriticalStrong

section SigmaFiniteWeak

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **σ-Finite Vitali weak-pairing convergence**: on a σ-finite measure space, if `1 < p` with
Hölder conjugate `q`, `f : ℕ → α → 𝕜` is `μ`-a.e. strongly measurable, uniformly `Lᵖ`-bounded,
converges `μ`-a.e. to `g`, and `ψ ∈ L^q(μ)`, then `∫ x, f k x * ψ x ∂μ → ∫ x, g x * ψ x ∂μ`. -/
theorem tendsto_integral_mul_of_bdd_lp_of_ae_tendsto_sigmaFinite [SigmaFinite μ] {𝕜 : Type*}
    [RCLike 𝕜] {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 < p) {f : ℕ → α → 𝕜} {g ψ : α → 𝕜}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) p μ ≤ M) (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hψ : MemLp ψ q μ) :
    Tendsto (fun k ↦ ∫ x, f k x * ψ x ∂μ) atTop (𝓝 (∫ x, g x * ψ x ∂μ)) := by
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hf_mem (k : ℕ) : MemLp (f k) p μ := (hM k).trans_lt hM_top.lt_top
  have hg_mem : MemLp g p μ := memLp_of_eLpNorm_le_of_ae_tendsto hf hM_top hM hlim
  let S (m : ℕ) : Set α := spanningSets μ m
  let ψm (m : ℕ) : α → 𝕜 := (S m).indicator ψ
  have hψm_mem (m : ℕ) : MemLp (ψm m) q μ :=
    hψ.indicator (measurableSet_spanningSets μ m).nullMeasurableSet
  -- Approximate `ψ` in `L^q(μ)` by its cutoffs to `spanningSets μ m`.
  have hψm_tendsto : Tendsto (fun m ↦ eLpNorm (ψm m - ψ) q μ) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (C := 1) hq_top
      (Eventually.of_forall fun m ↦ (hψm_mem m).aestronglyMeasurable) hψ ?_ ?_
    · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_
      rw [ENNReal.coe_one, one_mul]
      by_cases hx : x ∈ S m
      · simp [ψm, hx]
      · simp [ψm, hx]
    · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_spanningSets μ x] with m hm
      exact (Set.indicator_of_mem hm ψ).symm
  -- On each `S m`, finite-measure Vitali pairing convergence applies.
  have h_fin (m : ℕ) :
      Tendsto (fun k ↦ ∫ x, f k x * ψm m x ∂μ) atTop (𝓝 (∫ x, g x * ψm m x ∂μ)) := by
    have hfin_m : IsFiniteMeasure (μ.restrict (S m)) :=
      isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top μ m).ne
    have hm_set : MeasurableSet (S m) := measurableSet_spanningSets μ m
    have h_res := tendsto_integral_mul_of_bdd_lp_of_ae_tendsto (μ := μ.restrict (S m)) hp
      (fun k ↦ (hf k).restrict) hM_top
      (fun k ↦ (eLpNorm_mono_measure (f k) Measure.restrict_le_self).trans (hM k))
      (hlim.filter_mono ae_restrict_le) (hψ.restrict (S m))
    have heq_g : ∫ x in S m, g x * ψ x ∂μ = ∫ x, g x * ψm m x ∂μ := by
      rw [← integral_indicator hm_set]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ S m <;> simp [ψm, hx]
    rw [← heq_g]
    refine h_res.congr' (Eventually.of_forall fun k ↦ ?_)
    rw [← integral_indicator hm_set]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S m <;> simp [ψm, hx]
  -- Combine cutoff approximation with Hölder on the full space.
  rw [tendsto_iff_edist_tendsto_0]
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_
  have hM1_ne_top : M + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hM_top, ENNReal.one_ne_top⟩
  have hmul_tendsto : Tendsto (fun m ↦ (M + 1) * eLpNorm (ψm m - ψ) q μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hψm_tendsto (.inr hM1_ne_top)
  obtain ⟨m, hm_forall⟩ := ENNReal.tendsto_atTop_zero.1 hmul_tendsto (ε / 3)
    (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
  have hm : (M + 1) * eLpNorm (ψm m - ψ) q μ ≤ ε / 3 := hm_forall m le_rfl
  have hm_M : M * eLpNorm (ψm m - ψ) q μ ≤ ε / 3 :=
    (mul_le_mul' (le_self_add (a := M) (b := 1)) le_rfl).trans hm
  obtain ⟨K, hK⟩ := ENNReal.tendsto_atTop_zero.1 (tendsto_iff_edist_tendsto_0.1 (h_fin m))
    (ε / 3) (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hint_fkψ : Integrable (fun x ↦ f k x * ψ x) μ := (hf_mem k).integrable_mul hψ
  have hint_fkψm : Integrable (fun x ↦ f k x * ψm m x) μ := (hf_mem k).integrable_mul (hψm_mem m)
  have hint_gψ : Integrable (fun x ↦ g x * ψ x) μ := hg_mem.integrable_mul hψ
  have hint_gψm : Integrable (fun x ↦ g x * ψm m x) μ := hg_mem.integrable_mul (hψm_mem m)
  have h_diff1 :
      ‖∫ x, f k x * ψ x ∂μ - ∫ x, f k x * ψm m x ∂μ‖ₑ ≤ ε / 3 := by
    have heq : ∫ x, f k x * ψ x ∂μ - ∫ x, f k x * ψm m x ∂μ =
        ∫ x, f k x * (ψ x - ψm m x) ∂μ := by
      rw [← integral_sub hint_fkψ hint_fkψm]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    rw [heq]
    calc ‖∫ x, f k x * (ψ x - ψm m x) ∂μ‖ₑ
        ≤ eLpNorm (f k) p μ * eLpNorm (ψ - ψm m) q μ := TauCeti.enorm_integral_mul_le
      _ = eLpNorm (f k) p μ * eLpNorm (ψm m - ψ) q μ := by
          rw [eLpNorm_sub_comm]
      _ ≤ M * eLpNorm (ψm m - ψ) q μ := by gcongr; exact hM k
      _ ≤ ε / 3 := hm_M
  have h_diff2 :
      ‖∫ x, g x * ψm m x ∂μ - ∫ x, g x * ψ x ∂μ‖ₑ ≤ ε / 3 := by
    have heq : ∫ x, g x * ψm m x ∂μ - ∫ x, g x * ψ x ∂μ =
        ∫ x, g x * (ψm m x - ψ x) ∂μ := by
      rw [← integral_sub hint_gψm hint_gψ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    rw [heq]
    calc ‖∫ x, g x * (ψm m x - ψ x) ∂μ‖ₑ
        ≤ eLpNorm g p μ * eLpNorm (ψm m - ψ) q μ := TauCeti.enorm_integral_mul_le
      _ ≤ M * eLpNorm (ψm m - ψ) q μ := by
          gcongr
          exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hM) hf
            hg_mem.aestronglyMeasurable hlim
      _ ≤ ε / 3 := hm_M
  have h_mid :
      ‖∫ x, f k x * ψm m x ∂μ - ∫ x, g x * ψm m x ∂μ‖ₑ ≤ ε / 3 := by
    simpa only [eDist_eq_eNorm_sub] using hK k hk
  calc edist (∫ x, f k x * ψ x ∂μ) (∫ x, g x * ψ x ∂μ)
      ≤ edist (∫ x, f k x * ψ x ∂μ) (∫ x, f k x * ψm m x ∂μ) +
          edist (∫ x, f k x * ψm m x ∂μ) (∫ x, g x * ψm m x ∂μ) +
          edist (∫ x, g x * ψm m x ∂μ) (∫ x, g x * ψ x ∂μ) :=
        edist_triangle4 _ _ _ _
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        simp only [eDist_eq_eNorm_sub]
        gcongr
    _ = ε := ENNReal.add_thirds ε

/-- **σ-Finite weak `Lᵖ` convergence**: on a σ-finite measure space with `1 < p < ∞`, a
uniformly `Lᵖ`-bounded sequence of `MemLp` functions `f k` converging `μ`-a.e. to `g ∈ Lᵖ(μ)`
converges weakly in `Lp 𝕜 p μ` to the class of `g`. -/
theorem tendsto_toWeakSpace_of_bdd_lp_of_ae_tendsto [SigmaFinite μ] {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {f : ℕ → α → 𝕜} {g : α → 𝕜}
    (hf : ∀ k, MemLp (f k) p μ) (hg : MemLp g p μ) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ k, eLpNorm (f k) p μ ≤ M) (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k ↦ toWeakSpace 𝕜 (Lp 𝕜 p μ) ((hf k).toLp (f k))) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 p μ) (hg.toLp g))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Λ
  set q : ℝ≥0∞ := p.conjExponent
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let φ : Lp 𝕜 q μ := (Lp.dualEquiv 𝕜 μ q p hp hp_top).symm Λ
  have hpair := tendsto_integral_mul_of_bdd_lp_of_ae_tendsto_sigmaFinite (μ := μ) hp
    (fun k ↦ (hf k).aestronglyMeasurable) hM_top hM hlim (Lp.memLp φ)
  have h_lim_eq : Λ (hg.toLp g) = ∫ x, g x * φ x ∂μ := by
    rw [← Lp.integral_dualEquiv_symm_mul (p := q) hp hp_top Λ (hg.toLp g)]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, mul_comm]
  rw [h_lim_eq]
  refine hpair.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [← Lp.integral_dualEquiv_symm_mul (p := q) hp hp_top Λ ((hf k).toLp (f k))]
  refine integral_congr_ae ?_
  filter_upwards [(hf k).coeFn_toLp] with x hx
  rw [hx, mul_comm]

/-- `Lp`-bundled form of `tendsto_toWeakSpace_of_bdd_lp_of_ae_tendsto`: on a σ-finite measure
space with `1 < p < ∞`, a norm-bounded sequence `u : ℕ → Lp 𝕜 p μ` converging `μ`-a.e. to `v`
converges to `v` in `WeakSpace 𝕜 (Lp 𝕜 p μ)`. -/
theorem Lp.tendsto_toWeakSpace_of_bdd_of_ae_tendsto [SigmaFinite μ] {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → Lp 𝕜 p μ} {v : Lp 𝕜 p μ}
    {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) :
    Tendsto (fun k ↦ toWeakSpace 𝕜 (Lp 𝕜 p μ) (u k)) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 p μ) v)) := by
  have h_eLp (k : ℕ) : eLpNorm (u k : α → 𝕜) p μ ≤ ENNReal.ofReal (max M 0) := by
    rw [← Lp.eNorm_def (u k), eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, Lp.coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal ((hM k).trans (le_max_left M 0))
  have hweak := tendsto_toWeakSpace_of_bdd_lp_of_ae_tendsto hp hp_top
    (fun k ↦ Lp.memLp (u k)) (Lp.memLp v) ENNReal.ofReal_ne_top h_eLp hlim
  simpa only [Lp.toLp_coeFn] using hweak

end SigmaFiniteWeak

section KadecKleeBridge

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Kadec–Klee / Radon–Riesz theorem on `Lp E p μ`** (`1 < p < ∞`) when `E` is uniformly convex:
weak convergence `u k ⇀ v` together with `limsup ‖u k‖ ≤ ‖v‖` implies strong convergence
`u k → v` in `Lp E p μ`. -/
theorem Lp.tendsto_of_tendsto_weak_of_limsup_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : ℕ → Lp E p μ} {v : Lp E p μ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E p μ) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p μ) v)))
    (hlim : limsup (fun k ↦ ‖u k‖) atTop ≤ ‖v‖) :
    Tendsto u atTop (𝓝 v) := by
  have huc : UniformConvexSpace (Lp E p μ) := Lp.uniformConvexSpace hp hp_top
  have hluc : NormedSpace.IsLocallyUniformlyConvex (Lp E p μ) :=
    UniformConvexSpace.toIsLocallyUniformlyConvex
  have hkk : NormedSpace.HasKadecKlee ℝ (Lp E p μ) :=
    NormedSpace.IsLocallyUniformlyConvex.hasKadecKlee
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hweak.isBounded_range_of_toWeakSpace
  have h_above : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖u k‖) :=
    isBoundedUnder_of ⟨C, fun k ↦ hC (u k) (Set.mem_range_self k)⟩
  have h_below : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖u k‖) :=
    isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg (u k)⟩
  have h_liminf : ‖v‖ ≤ liminf (fun k ↦ ‖u k‖) atTop :=
    NormedSpace.norm_le_liminf_of_tendsto_weak hweak
  have hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖v‖) :=
    tendsto_of_le_liminf_of_limsup_le h_liminf hlim h_above h_below
  exact NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hweak hnorm

/-- **Kadec–Klee / Radon–Riesz `Lᵖ` strong convergence bridge**: for `1 < p < ∞` and a uniformly
convex real Banach/normed space `E` (in particular `E = ℝ`), if `u k` converges weakly to `v` in
`Lp E p μ` and `limsup (fun k ↦ eLpNorm (u k) p μ) atTop ≤ eLpNorm v p μ`, then
`eLpNorm (fun x ↦ u k x - v x) p μ → 0`. -/
theorem tendsto_eLpNorm_sub_zero_of_tendsto_weak_of_limsup_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : ℕ → α → E} {v : α → E} (hu : ∀ k, MemLp (u k) p μ) (hv : MemLp v p μ)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E p μ) ((hu k).toLp (u k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p μ) (hv.toLp v))))
    (hlim : limsup (fun k ↦ eLpNorm (u k) p μ) atTop ≤ eLpNorm v p μ) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - v x) p μ) atTop (𝓝 0) := by
  have h_limsup_norm : limsup (fun k ↦ ‖(hu k).toLp (u k)‖) atTop ≤ ‖hv.toLp v‖ := by
    have h_below : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖(hu k).toLp (u k)‖) :=
      isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg _⟩
    have h_ev_lt : ∀ᶠ k in atTop, eLpNorm (u k) p μ < eLpNorm v p μ + 1 :=
      eventually_lt_of_limsup_lt (hlim.trans_lt (ENNReal.lt_add_right hv.eLpNorm_ne_top
        one_ne_zero))
    have h_above : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖(hu k).toLp (u k)‖) := by
      refine ⟨(eLpNorm v p μ + 1).toReal, eventually_map.2 (h_ev_lt.mono fun k hk ↦ ?_)⟩
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hv.eLpNorm_ne_top, ENNReal.one_ne_top⟩) hk.le
    refine (Filter.limsup_le_iff' h_below.isCobounded_le h_above).2 fun b hb ↦ ?_
    have hb_pos : 0 < b := (norm_nonneg (hv.toLp v)).trans_lt hb
    have hv_lt : eLpNorm v p μ < ENNReal.ofReal b := by
      rw [Lp.norm_toLp] at hb
      rwa [← ENNReal.toReal_lt_toReal hv.eLpNorm_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hb_pos.le]
    have hev : ∀ᶠ k in atTop, eLpNorm (u k) p μ < ENNReal.ofReal b :=
      eventually_lt_of_limsup_lt (hlim.trans_lt hv_lt)
    refine hev.mono fun k hk ↦ ?_
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk.le).trans_eq
      (ENNReal.toReal_ofReal hb_pos.le)
  have hLp : Tendsto (fun k ↦ (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) :=
    Lp.tendsto_of_tendsto_weak_of_limsup_le hp hp_top hweak h_limsup_norm
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).1 hLp

/-- **Test-pairing Kadec–Klee / Radon–Riesz `Lᵖ` strong convergence bridge**: on a σ-finite measure
space with `1 < p < ∞` and Hölder conjugate `q`, if `u k ∈ Lᵖ(μ)` and `v ∈ Lᵖ(μ)` satisfy
`∫ x, u k x * ψ x ∂μ → ∫ x, v x * ψ x ∂μ` for all `ψ ∈ L^q(μ)` and
`limsup (fun k ↦ eLpNorm (u k) p μ) atTop ≤ eLpNorm v p μ`, then
`eLpNorm (fun x ↦ u k x - v x) p μ → 0`. -/
theorem tendsto_eLpNorm_sub_zero_of_forall_integral_mul_tendsto [SigmaFinite μ] {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ k, MemLp (u k) p μ) (hv : MemLp v p μ)
    (hpair : ∀ ψ : α → ℝ, MemLp ψ q μ →
      Tendsto (fun k ↦ ∫ x, u k x * ψ x ∂μ) atTop (𝓝 (∫ x, v x * ψ x ∂μ)))
    (hlim : limsup (fun k ↦ eLpNorm (u k) p μ) atTop ≤ eLpNorm v p μ) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - v x) p μ) atTop (𝓝 0) := by
  have hp1 : Fact (1 ≤ p) := ⟨hp.le⟩
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) ((hu k).toLp (u k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) (hv.toLp v))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro Λ
    let φ : Lp ℝ q μ := (Lp.dualEquiv ℝ μ q p hp hp_top).symm Λ
    have h_lim_eq : Λ (hv.toLp v) = ∫ x, v x * φ x ∂μ := by
      rw [← Lp.integral_dualEquiv_symm_mul (p := q) hp hp_top Λ (hv.toLp v)]
      refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [hx, mul_comm]
    rw [h_lim_eq]
    refine (hpair φ (Lp.memLp φ)).congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [← Lp.integral_dualEquiv_symm_mul (p := q) hp hp_top Λ ((hu k).toLp (u k))]
    refine integral_congr_ae ?_
    filter_upwards [(hu k).coeFn_toLp] with x hx
    rw [hx, mul_comm]
  exact tendsto_eLpNorm_sub_zero_of_tendsto_weak_of_limsup_le hp hp_top hu hv hweak hlim

/-- **Radon–Riesz / Vitali–Scheffé `Lᵖ` convergence**: on a σ-finite measure space with `1 < p < ∞`,
if `u k ∈ Lᵖ(μ)`, `v ∈ Lᵖ(μ)`, `u k → v` `μ`-a.e., and
`limsup (fun k ↦ eLpNorm (u k) p μ) atTop ≤ eLpNorm v p μ`, then
`eLpNorm (fun x ↦ u k x - v x) p μ → 0`. -/
theorem tendsto_eLpNorm_sub_zero_of_ae_tendsto_of_limsup_le [SigmaFinite μ] {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ k, MemLp (u k) p μ) (hv : MemLp v p μ)
    (hlim_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hlim_norm : limsup (fun k ↦ eLpNorm (u k) p μ) atTop ≤ eLpNorm v p μ) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - v x) p μ) atTop (𝓝 0) := by
  have h_ev : ∀ᶠ k in atTop, eLpNorm (u k) p μ ≤ eLpNorm v p μ + 1 :=
    (eventually_lt_of_limsup_lt (hlim_norm.trans_lt (ENNReal.lt_add_right hv.eLpNorm_ne_top
      one_ne_zero))).mono fun _ hk ↦ hk.le
  obtain ⟨K, hK⟩ := eventually_atTop.1 h_ev
  set M_init : ℝ≥0∞ := (Finset.range K).sup fun k ↦ eLpNorm (u k) p μ
  set M : ℝ≥0∞ := max M_init (eLpNorm v p μ + 1)
  have hM_init_lt : M_init < ∞ :=
    (Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun k _ ↦ (hu k).eLpNorm_lt_top
  have hM_top : M ≠ ∞ :=
    (max_lt hM_init_lt (ENNReal.add_lt_top.2 ⟨hv.eLpNorm_lt_top, ENNReal.one_lt_top⟩)).ne
  have hM (k : ℕ) : eLpNorm (u k) p μ ≤ M := by
    by_cases hk : k < K
    · have hk_le : eLpNorm (u k) p μ ≤ M_init :=
        Finset.le_sup (f := fun j ↦ eLpNorm (u j) p μ) (Finset.mem_range.2 hk)
      exact hk_le.trans (le_max_left _ _)
    · exact (hK k (not_lt.1 hk)).trans (le_max_right _ _)
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.le
  exact tendsto_eLpNorm_sub_zero_of_forall_integral_mul_tendsto (p := p) (q := p.conjExponent)
    hp hp_top hu hv
    (fun ψ hψ ↦ tendsto_integral_mul_of_bdd_lp_of_ae_tendsto_sigmaFinite hp
      (fun k ↦ (hu k).aestronglyMeasurable) hM_top hM hlim_ae hψ)
    hlim_norm

end KadecKleeBridge

section Witnesses

private lemma ae_ne_zero_volume_restrict_Icc :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ≠ 0 := by
  rw [ae_iff, Measure.restrict_apply₀ (NullMeasurableSet.of_null (by simp))]
  have hset : {a : ℝ | ¬ a ≠ 0} = {0} := by
    ext x
    simp
  rw [hset]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma ae_tendsto_zero_shrink_Icc {c r : ℕ → ℝ} (hr_tendsto : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun k ↦ c k * (Icc (0 : ℝ) (r k)).indicator 1 x) atTop (𝓝 0) := by
  filter_upwards [ae_ne_zero_volume_restrict_Icc] with x hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnot : x ∉ Icc (0 : ℝ) (r k) := fun hmem ↦ hx_neg.not_ge hmem.1
    simp [hnot]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr_tendsto.eventually (Iio_mem_nhds hx_pos)] with k hk
    have hnot : x ∉ Icc (0 : ℝ) (r k) := fun hmem ↦ hk.not_ge hmem.2
    simp [hnot]

private lemma eLpNorm_mul_indicator_Icc {c r : ℝ} (hc : 0 ≤ c) (hr1 : r ≤ 1)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ c * (Icc (0 : ℝ) r).indicator 1 x) p (volume.restrict (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal c * ENNReal.ofReal r ^ (1 / p.toReal) := by
  have heq : (fun x ↦ c * (Icc (0 : ℝ) r).indicator (1 : ℝ → ℝ) x) =
      (Icc (0 : ℝ) r).indicator (fun _ ↦ c) := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) r <;> simp [hx]
  rw [heq, eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet hp0 hp_top,
    Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc_right hr1), Real.volume_Icc, sub_zero,
    ← ofReal_norm, Real.norm_of_nonneg hc]

/-- **Positive sharpness witness** on `([0, 1], volume.restrict (Icc 0 1))`: the concentrating
sequence `f k x = (k + 1) * 1_{[0, 1 / (k + 1)²]}(x)` satisfies `eLpNorm (f k) 2 μ = 1`, converges
to `0` `μ`-a.e., converges weakly in `L²(μ)` to `0` (both via integral pairings and in
`WeakSpace ℝ (Lp ℝ 2 μ)`), and converges strongly to `0` in `L^b(μ)` for every `1 ≤ b < 2`, yet
fails strong `L²(μ)` convergence. -/
theorem exists_vitali_l2_weak_subcritical_not_strong :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℕ → ℝ → ℝ :=
      fun k x ↦ ((k : ℝ) + 1) * (Icc (0 : ℝ) (1 / ((k : ℝ) + 1) ^ 2)).indicator 1 x
    IsFiniteMeasure μ ∧
      (∀ k, MemLp (f k) 2 μ) ∧
      (∀ k, eLpNorm (f k) 2 μ = 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0)) ∧
      (∀ ψ : ℝ → ℝ, MemLp ψ 2 μ → Tendsto (fun k ↦ ∫ x, f k x * ψ x ∂μ) atTop (𝓝 0)) ∧
      (∀ (hf : ∀ k, MemLp (f k) 2 μ),
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) ((hf k).toLp (f k))) atTop (𝓝 0)) ∧
      (∀ b : ℝ, 1 ≤ b → b < 2 →
        Tendsto (fun k ↦ eLpNorm (f k) (ENNReal.ofReal b) μ) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun k ↦ eLpNorm (f k) 2 μ) atTop (𝓝 0) := by
  intro μ f
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have h_meas (k : ℕ) : AEStronglyMeasurable (f k) μ :=
    ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Icc).const_mul _
  have h_eLp2 (k : ℕ) : eLpNorm (f k) 2 μ = 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr1 : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    rw [eLpNorm_mul_indicator_Icc hk_pos.le hr1 two_ne_zero ENNReal.ofNat_ne_top]
    have hpow : (ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2)) ^ (1 / (2 : ℝ≥0∞).toReal) =
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      norm_num
    rw [hpow, ← ENNReal.ofReal_mul hk_pos.le, mul_one_div_cancel hk_pos.ne', ENNReal.ofReal_one]
  have h_mem (k : ℕ) : MemLp (f k) 2 μ := by
    rw [MemLp, h_eLp2 k]
    exact ENNReal.one_lt_top
  have h_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
    refine ae_tendsto_zero_shrink_Icc ?_
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1
  have h_pair (ψ : ℝ → ℝ) (hψ : MemLp ψ 2 μ) :
      Tendsto (fun k ↦ ∫ x, f k x * ψ x ∂μ) atTop (𝓝 0) := by
    have hres := tendsto_integral_mul_of_bdd_lp_of_ae_tendsto (μ := μ) (p := 2) (q := 2)
      (by norm_num : (1 : ℝ≥0∞) < 2) h_meas ENNReal.one_ne_top (fun k ↦ (h_eLp2 k).le) h_ae hψ
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hres
  have h_weak (hf : ∀ k, MemLp (f k) 2 μ) :
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) ((hf k).toLp (f k))) atTop (𝓝 0) := by
    have hres := tendsto_toWeakSpace_of_bdd_lp_of_ae_tendsto (μ := μ) (p := 2)
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hf (MemLp.zero (p := 2) (μ := μ))
      ENNReal.one_ne_top (fun k ↦ (h_eLp2 k).le) h_ae
    simpa only [MemLp.toLp_zero, map_zero] using hres
  have h_subcrit (b : ℝ) (hb : 1 ≤ b) (hba : b < 2) :
      Tendsto (fun k ↦ eLpNorm (f k) (ENNReal.ofReal b) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_bdd_lp_of_ae_tendsto (μ := μ) hb hba h_meas ENNReal.one_ne_top
      (fun k ↦ by simpa only [ENNReal.ofReal_ofNat] using (h_eLp2 k).le) h_ae
  have h_not_strong : ¬ Tendsto (fun k ↦ eLpNorm (f k) 2 μ) atTop (𝓝 0) := by
    intro hconv
    simp only [h_eLp2] at hconv
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hconv)
  exact ⟨hfin, h_mem, h_eLp2, h_ae, h_pair, h_weak, h_subcrit, h_not_strong⟩

/-- **Negative sharpness witness** (`L¹` failure of weak convergence) on
`([0, 1], volume.restrict (Icc 0 1))`: `f k x = (k + 1) * 1_{[0, 1 / (k + 1)]}(x)` satisfies
`eLpNorm (f k) 1 μ = 1` and converges to `0` `μ`-a.e., yet testing against `1 ∈ L^∞(μ)` gives
`∫ x, f k x * 1 ∂μ = 1` for every `k`, so the pairing does not converge to `0`. -/
theorem exists_vitali_l1_weak_convergence_failure :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℕ → ℝ → ℝ :=
      fun k x ↦ ((k : ℝ) + 1) * (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))).indicator 1 x
    let ψ : ℝ → ℝ := 1
    IsFiniteMeasure μ ∧
      (∀ k, AEStronglyMeasurable (f k) μ) ∧
      (∀ k, eLpNorm (f k) 1 μ = 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0)) ∧
      MemLp ψ ∞ μ ∧
      (∀ k, ∫ x, f k x * ψ x ∂μ = 1) ∧
      ¬ Tendsto (fun k ↦ ∫ x, f k x * ψ x ∂μ) atTop (𝓝 0) := by
  intro μ f ψ
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have h_meas (k : ℕ) : AEStronglyMeasurable (f k) μ :=
    ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Icc).const_mul _
  have h_eLp1 (k : ℕ) : eLpNorm (f k) 1 μ = 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 hk_pos.le
    rw [eLpNorm_mul_indicator_Icc hk_pos.le hr1 one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ← ENNReal.ofReal_mul hk_pos.le,
      mul_one_div_cancel hk_pos.ne', ENNReal.ofReal_one]
  have h_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
    refine ae_tendsto_zero_shrink_Icc ?_
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hψ_top : MemLp ψ ∞ μ := memLp_const 1
  have h_int (k : ℕ) : ∫ x, f k x * ψ x ∂μ = 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 hk_pos.le
    have hsub : Icc (0 : ℝ) (1 / ((k : ℝ) + 1)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr1
    have heq : (fun x ↦ f k x * ψ x) = fun x ↦
        ((k : ℝ) + 1) * (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))).indicator (fun _ ↦ (1 : ℝ)) x := by
      ext x
      dsimp only [f, ψ, Pi.one_apply]
      rw [mul_one]
      rfl
    rw [heq, integral_const_mul]
    change ((k : ℝ) + 1) * ∫ x in Icc (0 : ℝ) 1,
      (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))).indicator (fun _ ↦ (1 : ℝ)) x = 1
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hsub,
      setIntegral_one_eq_measureReal, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), mul_one_div_cancel hk_pos.ne']
  have h_not_tendsto : ¬ Tendsto (fun k ↦ ∫ x, f k x * ψ x ∂μ) atTop (𝓝 0) := by
    intro hconv
    simp only [h_int] at hconv
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hconv)
  exact ⟨hfin, h_meas, h_eLp1, h_ae, hψ_top, h_int, h_not_tendsto⟩

end Witnesses

end MeasureTheory
