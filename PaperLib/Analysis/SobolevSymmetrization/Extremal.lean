module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.SobolevSymmetrization.SobolevConstant
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
import PaperLib.Analysis.Sobolev.Compactness
import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Extremals, Euler–Lagrange Equations, and Critical Non-Attainment

Variational attainment, Euler–Lagrange equations, and critical non-attainment for the sharp
Sobolev constants `TauCeti.esobolevConstant` / `TauCeti.sobolevConstant` on `W^{1,p}_0(Ω, μ)`
(`TauCeti.W1p0`) over a finite-dimensional real inner product space `E` with additive Haar
measure `μ`:

## Main declarations

* `TauCeti.exists_nonneg_extremal_subcritical`: direct-method existence of nonnegative extremals
  on bounded nonempty open `Ω` in the subcritical/borderline regime (`1 < p < ∞`, `1 ≤ q < ∞`,
  `p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹`).
* `TauCeti.exists_nonneg_extremal_top`: existence of nonnegative continuous extremals attaining
  the sharp supercritical `L^∞` Sobolev constant (`finrank ℝ E < p < ∞`).
* `TauCeti.eulerLagrange_of_extremal`, `TauCeti.eulerLagrange_of_nonneg_extremal`: weak
  `p`-Laplace Euler–Lagrange equations satisfied by nontrivial and nonnegative extremals
  (`1 < p < ∞`, `1 < q < ∞`).
* `TauCeti.not_exists_extremal_critical`: non-attainment of the critical Sobolev constant on
  bounded open domains (`1 < p < finrank ℝ E`, `q⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`).
* `TauCeti.exists_nonneg_extremal_unitBall_two`, `TauCeti.not_exists_extremal_critical_unitBall`:
  concrete non-vacuity witnesses on Euclidean unit balls in `EuclideanSpace ℝ (Fin 2)` and
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup

/-! ### Existence of nonnegative Sobolev extremals on bounded domains -/

section WeakLimits

private theorem norm_map_le_of_tendsto_toWeakSpace {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    {u : ℕ → X} {x₀ : X} {C : ℝ}
    (htend : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hbound : ∀ k, ‖T (u k)‖ ≤ C) : ‖T x₀‖ ≤ C := by
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ (T x₀)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx
  exact hfx ▸ le_of_tendsto (((WeakBilin.eval_continuous (topDualPairing ℝ X).flip
    (f.comp T)).tendsto _).comp htend) (Eventually.of_forall fun k ↦ (le_abs_self _).trans <|
      (f.le_opNorm _).trans <| (mul_le_mul hf (hbound k) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul C))

private theorem eq_of_tendsto_toWeakSpace_of_tendsto {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    {u : ℕ → X} {x₀ : X} {y : Y}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hs : Tendsto (fun k ↦ T (u k)) atTop (𝓝 y)) : y = T x₀ := by
  by_contra hne; obtain ⟨f, -, hfx⟩ := exists_dual_vector'' ℝ (y - T x₀)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx
  have h1 : Tendsto (fun k ↦ f (T (u k))) atTop (𝓝 (f (T x₀))) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip (f.comp T)).tendsto _).comp hw
  exact hne <| sub_eq_zero.1 <| norm_eq_zero.1 <| by
    rw [← hfx, map_sub, tendsto_nhds_unique ((f.continuous.tendsto y).comp hs) h1, sub_self]

private theorem exists_subseq_tendsto_bcf_of_holder {E : Type*} [NormedAddCommGroup E]
    {K : Set E} [CompactSpace K] {g : ℕ → E → ℝ} {M C α : ℝ} (hα : 0 < α)
    (hcont : ∀ k, Continuous (g k)) (hbound : ∀ k, ∀ x ∈ K, g k x ∈ Icc 0 M)
    (hholder : ∀ k, ∀ x ∈ K, ∀ y ∈ K, dist (g k x) (g k y) ≤ C * dist x y ^ α) :
    ∃ (G : BoundedContinuousFunction K ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun k ↦ BoundedContinuousFunction.mkOfCompact (α := K)
        ⟨fun x ↦ g (ψ k) x.1, (hcont (ψ k)).comp continuous_subtype_val⟩) atTop (𝓝 G) := by
  let F : ℕ → BoundedContinuousFunction K ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ g k x.1, (hcont k).comp continuous_subtype_val⟩
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Icc 0 M) isCompact_Icc (range F)
    (by rintro _ x ⟨k, rfl⟩; exact hbound k x.1 x.2)
    (Metric.equicontinuous_of_continuity_modulus (fun t ↦ C * t ^ α)
      (by simpa [Real.zero_rpow hα.ne'] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).tendsto (0 : ℝ)).const_mul C)
      _ (by rintro x y ⟨_, ⟨k, rfl⟩⟩; exact hholder k x.1 x.2 y.1 y.2))
  obtain ⟨G, -, ψ, hψ, hG⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  exact ⟨G, ψ, hψ, hG⟩

end WeakLimits

section Extremals

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {q p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem w1p0_eq_zero_of_value_ae {u : W1p0 mu Omega p}
    (h : (W1p.value (u : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega] 0) : u = 0 :=
  Subtype.ext <| W1p.ext_value <|
    (Lp.ext (h.trans (Lp.coeFn_zero ℝ p (mu.restrict Omega)).symm)).trans
      (by rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero])

private theorem enorm_gradient_eq_one_of_weak_of_val_eq [Nontrivial E] (hp : p ≠ ∞) (hq0 : q ≠ 0)
    (hOmega_ne : (Omega : Set E).Nonempty) (hfin : mu (Omega : Set E) ≠ ∞)
    (hK_fin : esobolevConstant mu Omega q p ≠ ∞) {u : ℕ → W1p0 mu Omega p} {u₀ : W1p0 mu Omega p}
    (hu_grad : ∀ k, ‖W1p.gradient (u k : W1p mu Omega p)‖ₑ = 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0 mu Omega p) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 mu Omega p) u₀)))
    (hval : eLpNorm (W1p.value (u₀ : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) =
      esobolevConstant mu Omega q p) : ‖W1p.gradient (u₀ : W1p mu Omega p)‖ₑ = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := norm_map_le_of_tendsto_toWeakSpace (W1p0.gradientL (mu := mu) (Omega := Omega))
      hweak fun k ↦ by rw [W1p0.gradientL_apply, ← toReal_eNorm, hu_grad k, ENNReal.toReal_one]
    simpa [W1p0.gradientL_apply, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hle
  · have hle := hval ▸ eLpNorm_value_le_esobolevConstant_mul_of_measure_ne_top (q := q) hp hfin u₀
    exact (ENNReal.mul_le_mul_iff_right (esobolevConstant_pos hOmega_ne hq0).ne' hK_fin).1
      (by simpa using hle)

private theorem exists_maximizing_seq_nonneg [Nontrivial E] (hp : p ≠ ∞) (hq0 : q ≠ 0)
    (hOmega_ne : (Omega : Set E).Nonempty) (hK_fin : esobolevConstant mu Omega q p ≠ ∞) :
    ∃ u : ℕ → W1p0 mu Omega p,
      (∀ k, 0 ≤ᵐ[mu.restrict Omega] (W1p.value (u k : W1p mu Omega p) : E → ℝ)) ∧
      (∀ k, ‖W1p.gradient (u k : W1p mu Omega p)‖ₑ = 1) ∧
      Tendsto (fun k ↦ eLpNorm (W1p.value (u k : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega))
        atTop (𝓝 (esobolevConstant mu Omega q p)) := by
  set K := esobolevConstant mu Omega q p
  have hKr_pos : 0 < K.toReal := ENNReal.toReal_pos (esobolevConstant_pos hOmega_ne hq0).ne' hK_fin
  have hstep (k : ℕ) : ∃ w : W1p0 mu Omega p,
      (0 ≤ᵐ[mu.restrict Omega] (W1p.value (w : W1p mu Omega p) : E → ℝ)) ∧
      ‖W1p.gradient (w : W1p mu Omega p)‖ₑ = 1 ∧
      ENNReal.ofReal (K.toReal - ((k : ℝ) + 1)⁻¹) ≤
        eLpNorm (W1p.value (w : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) := by
    have hlt : ENNReal.ofReal (K.toReal - ((k : ℝ) + 1)⁻¹) < esobolevConstant mu Omega q p := by
      conv_rhs => rw [show esobolevConstant mu Omega q p = K from rfl,
        ← ENNReal.ofReal_toReal hK_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff hKr_pos).2 (sub_lt_self _ (by positivity))
    rw [esobolevConstant_def] at hlt
    obtain ⟨v, hv⟩ := lt_iSup_iff.1 hlt; obtain ⟨hv_grad, hv_lt⟩ := lt_iSup_iff.1 hv
    set g := ‖W1p.gradient (v : W1p mu Omega p)‖
    have hg_pos : 0 < g := norm_pos_iff.2 (eNorm_ne_zero.1 hv_grad)
    let w : W1p0 mu Omega p := ⟨W1p.abs hp (g⁻¹ • (v : W1p mu Omega p)),
      W1p.abs_mem_w1p0Submodule hp (Submodule.smul_mem _ g⁻¹ v.2)⟩
    have hval_ae : (W1p.value (w : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega]
        fun x ↦ |g⁻¹ * W1p.value (v : W1p mu Omega p) x| := by
      have hv_s : W1p.value (g⁻¹ • (v : W1p mu Omega p)) =
          g⁻¹ • W1p.value (v : W1p mu Omega p) := by simp [← W1p.valueL_apply]
      filter_upwards [W1p.value_abs_ae hp (g⁻¹ • (v : W1p mu Omega p)),
        hv_s ▸ Lp.coeFn_smul g⁻¹ (W1p.value (v : W1p mu Omega p))] with _ h1 h2
      simpa [w, smul_eq_mul] using h1.trans (congrArg abs h2)
    have hgrad_w : ‖W1p.gradient (w : W1p mu Omega p)‖ₑ = 1 := by
      have hgs : W1p.gradient (g⁻¹ • (v : W1p mu Omega p)) =
          g⁻¹ • W1p.gradient (v : W1p mu Omega p) := by simp [← W1p.gradientL_apply]
      rw [Lp.eNorm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) (W1p.norm_gradient_abs_ae hp _), ← Lp.eNorm_def, hgs,
        ← ofReal_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le),
        inv_mul_cancel₀ hg_pos.ne', ENNReal.ofReal_one]
    have hval_w : eLpNorm (W1p.value (w : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) =
        eLpNorm (W1p.value (v : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) /
          ‖W1p.gradient (v : W1p mu Omega p)‖ₑ := by
      rw [eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
          ((Lp.aestronglyMeasurable (W1p.value (v : W1p mu Omega p))).const_smul g⁻¹)
          (hval_ae.mono fun _ hx ↦ by simp [hx, abs_mul]),
        eLpNorm_const_smul (c := g⁻¹) (f := (W1p.value (v : W1p mu Omega p) : E → ℝ)),
        Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hg_pos), ENNReal.ofReal_inv_of_pos hg_pos,
        ← ofReal_norm, ← ENNReal.div_eq_inv_mul]
    exact ⟨w, hval_ae.mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact abs_nonneg _,
      hgrad_w, hval_w ▸ hv_lt.le⟩
  choose u hu_nn hu_grad hu_lb using hstep
  refine ⟨u, hu_nn, hu_grad,
    tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hu_lb fun k ↦ ?_⟩
  · have hsub : Tendsto (fun k : ℕ ↦ K.toReal - ((k : ℝ) + 1)⁻¹) atTop (𝓝 K.toReal) := by
      simpa using (tendsto_const_nhds (x := K.toReal)).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [Function.comp_def, ENNReal.ofReal_toReal hK_fin] using
      (ENNReal.continuous_ofReal.tendsto K.toReal).comp hsub
  · have h := eLpNorm_value_le_esobolevConstant_mul (q := q) (hu_grad k ▸ one_ne_zero)
    rwa [hu_grad k, mul_one] at h

private theorem isBounded_range_of_enorm_gradient_eq_one [Nontrivial E] (hp : p ≠ ∞)
    (hOmega_bd : IsBounded (Omega : Set E)) {u : ℕ → W1p0 mu Omega p}
    (hgrad : ∀ k, ‖W1p.gradient (u k : W1p mu Omega p)‖ₑ = 1) : IsBounded (range u) := by
  have hKp_fin := esobolevConstant_ne_top_of_subcritical (mu := mu) hp hp
    (ENNReal.lt_add_right (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne')
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).ne') hOmega_bd.measure_lt_top.ne
  refine isBounded_iff_forall_norm_le.2 ⟨sobolevConstant mu Omega p p + 1, ?_⟩; rintro _ ⟨k, rfl⟩
  have hgrad1 : ‖W1p.gradient (u k : W1p mu Omega p)‖ = 1 := by
    rw [← toReal_eNorm, hgrad k, ENNReal.toReal_one]
  have hval_le : ‖W1p.value (u k : W1p mu Omega p)‖ ≤ sobolevConstant mu Omega p p := by
    have hle := eLpNorm_value_le_esobolevConstant_mul (q := p) (hgrad k ▸ one_ne_zero)
    rw [hgrad k, mul_one, ← Lp.eNorm_def] at hle
    simpa [sobolevConstant_def, toReal_eNorm] using ENNReal.toReal_mono hKp_fin hle
  rw [← Submodule.norm_coe]
  linarith [W1p.norm_le_norm_value_add_norm_gradient (u k : W1p mu Omega p)]

/-- **Existence of nonnegative subcritical/borderline Sobolev extremals**: on bounded nonempty
open `Ω` (`1 < p < ∞`, `1 ≤ q < ∞`, `p⁻¹ < q⁻¹ + n⁻¹`), there exists `u ∈ W^{1,p}_0(Ω, μ)` with
`u ≥ 0` a.e., `‖∇u‖_{L^p(Ω)} = 1`, and `‖u‖_{L^q(Ω)} = K_{q,p}(Ω)`. -/
theorem exists_nonneg_extremal_subcritical [Nontrivial E] (hp1 : 1 < p) (hp : p ≠ ∞)
    [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega_ne : (Omega : Set E).Nonempty) (hOmega_bd : IsBounded (Omega : Set E)) :
    ∃ u : W1p0 mu Omega p,
      (0 ≤ᵐ[mu.restrict Omega] (W1p.value (u : W1p mu Omega p) : E → ℝ)) ∧
      ‖W1p.gradient (u : W1p mu Omega p)‖ₑ = 1 ∧
      eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) =
        esobolevConstant mu Omega q p := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hfin : mu (Omega : Set E) ≠ ∞ := hOmega_bd.measure_lt_top.ne
  have hK_fin := esobolevConstant_ne_top_of_subcritical (mu := mu) hp hq hpq hfin
  obtain ⟨u, hu_nn, hu_grad, hu_lim⟩ := exists_maximizing_seq_nonneg hp hq0 hOmega_ne hK_fin
  have hu_bd := isBounded_range_of_enorm_gradient_eq_one hp hOmega_bd hu_grad
  obtain ⟨u₀, φ, hφ, hweak⟩ := W1p0.exists_subseq_tendsto_toWeakSpace hp1 hp hu_bd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hu_bd
  let ι := W1p0.subcriticalEmbeddingL (mu := mu) (Omega := Omega) hp hq hpq hOmega_bd
  obtain ⟨y, ψ, hψ, hy⟩ := (W1p0.isCompactOperator_subcriticalEmbeddingL hp hq hpq
    hOmega_bd).exists_subseq_tendsto (u := fun k ↦ u (φ k)) (R := R) (fun k ↦ hR _ ⟨φ k, rfl⟩)
  rw [eq_of_tendsto_toWeakSpace_of_tendsto ι (hweak.comp hψ.tendsto_atTop) hy] at hy
  have hnorm (w : W1p0 mu Omega p) :
      ‖ι w‖ₑ = eLpNorm (W1p.value (w : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) :=
    (Lp.eNorm_def _).trans
      (eLpNorm_congr_ae (W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega_bd w))
  have hu₀_val : eLpNorm (W1p.value (u₀ : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) =
      esobolevConstant mu Omega q p := hnorm u₀ ▸ tendsto_nhds_unique
    ((continuous_eNorm.tendsto _).comp hy)
    ((hu_lim.comp (hφ.comp hψ).tendsto_atTop).congr fun _ ↦ (hnorm _).symm)
  have hu₀_nn : 0 ≤ᵐ[mu.restrict Omega] (W1p.value (u₀ : W1p mu Omega p) : E → ℝ) := by
    obtain ⟨η, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    have hnn_all : ∀ᵐ x ∂mu.restrict Omega, ∀ k, 0 ≤ (ι (u (φ (ψ (η k)))) : E → ℝ) x :=
      ae_all_iff.2 fun k ↦ (W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega_bd _).mp
        ((hu_nn _).mono fun _ hnn hx ↦ by rwa [hx])
    filter_upwards [hae, hnn_all, W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega_bd u₀] with
      _ hlim hnn hx0
    exact hx0 ▸ ge_of_tendsto' hlim hnn
  exact ⟨u₀, hu₀_nn, enorm_gradient_eq_one_of_weak_of_val_eq hp hq0 hOmega_ne hfin hK_fin
    (fun k ↦ hu_grad (φ k)) hweak hu₀_val, hu₀_val⟩

end Extremals

section MorreyExtremal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

private abbrev morreyRep {p₀ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))] (hp_nn : (finrank ℝ E : ℝ≥0) < p₀)
    (w : W1p0 mu Omega (p₀ : ℝ≥0∞)) : E → ℝ :=
  W1p.morreyRepresentative (W1p0.extendByZeroL le_top w : W1p mu ⊤ (p₀ : ℝ≥0∞)) hp_nn

private abbrev morreyConst (mu : Measure E) (p₀ : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (2 ^ (finrank ℝ E + 1) / (finrank ℝ E * mu.real (ball 0 1)) *
    (finrank ℝ E * mu.real (ball 0 1) * (p₀ - 1) / (p₀ - finrank ℝ E)) ^ (1 - 1 / (p₀ : ℝ)) *
    2 ^ (1 - finrank ℝ E / (p₀ : ℝ)))

private theorem morrey_edist_le {p₀ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))]
    (hp_nn : (finrank ℝ E : ℝ≥0) < p₀) (w : W1p0 mu Omega (p₀ : ℝ≥0∞)) (x y : E) :
    edist (morreyRep hp_nn w x) (morreyRep hp_nn w y) ≤
      (morreyConst mu p₀ : ℝ≥0∞) * ‖W1p.gradient (w : W1p mu Omega (p₀ : ℝ≥0∞))‖ₑ *
        edist x y ^ ((1 - (finrank ℝ E : ℝ≥0) / p₀ : ℝ≥0) : ℝ) := by
  have hgn : ‖W1p.gradient (W1p0.extendByZeroL le_top w : W1p mu ⊤ (p₀ : ℝ≥0∞))‖₊ =
      ‖W1p.gradient (w : W1p mu Omega (p₀ : ℝ≥0∞))‖₊ := by
    rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, W1p0.norm_gradient_extendByZeroL]
  simpa only [morreyRep, morreyConst, ENNReal.coe_mul, hgn, eNorm_eq_nnNorm] using
    W1p.holderWith_morreyRepresentative
      (W1p0.extendByZeroL le_top w : W1p mu ⊤ (p₀ : ℝ≥0∞)) hp_nn x y

private theorem morreyRepresentative_nonneg {p₀ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))]
    (hp_nn : (finrank ℝ E : ℝ≥0) < p₀) (w : W1p0 mu Omega (p₀ : ℝ≥0∞))
    (hw : 0 ≤ᵐ[mu.restrict Omega] (W1p.value (w : W1p mu Omega (p₀ : ℝ≥0∞)) : E → ℝ)) (x : E) :
    0 ≤ morreyRep hp_nn w x := by
  have hrep := W1p0.isContinuousRepresentative_morreyRepresentative hp_nn w
  by_cases hxO : x ∈ (Omega : Set E)
  · by_contra hlt; push Not at hlt
    have hpos := ((isOpen_lt hrep.continuous continuous_const).inter Omega.isOpen).measure_pos
      mu ⟨x, hlt, hxO⟩
    have hae : ∀ᵐ y ∂mu.restrict Omega, 0 ≤ morreyRep hp_nn w y :=
      (W1p0.isContinuousRepresentative_iff.1 hrep).2.2.mp
        (hw.mono fun _ hnn hy ↦ by dsimp only [morreyRep]; rwa [hy])
    exact hpos.ne' <| (Measure.restrict_apply (isOpen_lt hrep.continuous
      continuous_const).measurableSet).symm.trans
      (measure_mono_null (fun _ (hy : _ < 0) ↦ hy.not_ge) (ae_iff.1 hae))
  · exact ((W1p0.isContinuousRepresentative_iff.1 hrep).2.1 x hxO).ge

private theorem eq_morrey_of_tendsto_on_closure [Nontrivial E] {p₀ : ℝ≥0}
    [Fact (1 ≤ (p₀ : ℝ≥0∞))] (hp_nn : (finrank ℝ E : ℝ≥0) < p₀)
    (hOmega_bd : IsBounded (Omega : Set E)) {u : ℕ → W1p0 mu Omega (p₀ : ℝ≥0∞)}
    {u₀ : W1p0 mu Omega (p₀ : ℝ≥0∞)}
    (hu_grad : ∀ k, ‖W1p.gradient (u k : W1p mu Omega (p₀ : ℝ≥0∞))‖ₑ = 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0 mu Omega (p₀ : ℝ≥0∞)) (u k))
      atTop (𝓝 (toWeakSpace ℝ (W1p0 mu Omega (p₀ : ℝ≥0∞)) u₀)))
    {G : BoundedContinuousFunction (closure (Omega : Set E)) ℝ}
    (hG : ∀ x : closure (Omega : Set E),
      Tendsto (fun k ↦ morreyRep hp_nn (u k) x.1) atTop (𝓝 (G x))) :
    ∀ x : closure (Omega : Set E), G x = morreyRep hp_nn u₀ x.1 := by
  classical
  have hrep (w : W1p0 mu Omega (p₀ : ℝ≥0∞)) :=
    W1p0.isContinuousRepresentative_morreyRepresentative hp_nn w
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_range_of_enorm_gradient_eq_one ENNReal.coe_ne_top hOmega_bd hu_grad)
  obtain ⟨y_val, η, hη, hy_val⟩ := (W1p0.isCompactOperator_valueL (mu := mu) (Omega := Omega)
    ENNReal.coe_ne_top hOmega_bd).exists_subseq_tendsto (u := u) (R := R) (fun k ↦ hR _ ⟨k, rfl⟩)
  have hy_eq := eq_of_tendsto_toWeakSpace_of_tendsto W1p0.valueL
    (hweak.comp hη.tendsto_atTop) hy_val
  rw [hy_eq] at hy_val
  obtain ⟨σ, hσ, hae_val⟩ := (tendstoInMeasure_of_tendsto_Lp hy_val).exists_seq_tendsto_ae
  let Gext : E → ℝ := fun x ↦ if hx : x ∈ closure (Omega : Set E) then G ⟨x, hx⟩ else 0
  have hae_G : Gext =ᵐ[mu.restrict Omega] morreyRep hp_nn u₀ := by
    have hreps : ∀ᵐ x ∂mu.restrict Omega,
        ∀ k, morreyRep hp_nn (u (η (σ k))) x = W1p0.valueL (u (η (σ k))) x :=
      ae_all_iff.2 fun k ↦ (W1p0.isContinuousRepresentative_iff.1 (hrep _)).2.2.mono
        fun _ hx ↦ by simpa [W1p0.valueL_apply] using hx
    filter_upwards [hae_val, hreps, (W1p0.isContinuousRepresentative_iff.1 (hrep u₀)).2.2,
      ae_restrict_mem Omega.isOpen.measurableSet] with x hx_lim hx_rep hx0 hxO
    simp only [Gext, subset_closure hxO, ↓reduceDIte]
    exact tendsto_nhds_unique ((hG ⟨x, subset_closure hxO⟩).comp (hη.comp hσ).tendsto_atTop) <| by
      dsimp only [morreyRep]; rw [hx0, ← W1p0.valueL_apply u₀]
      exact hx_lim.congr fun k ↦ (hx_rep k).symm
  have hcont_G : ContinuousOn Gext (Omega : Set E) := ContinuousOn.mono (fun x hx ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 G.continuous.continuousAt ε hε
    exact ⟨δ, hδ, fun y hy hxy ↦ by
      simpa [Gext, hx, hy] using hb (x := ⟨y, hy⟩) hxy⟩) subset_closure
  have hG_on_O := Measure.eqOn_open_of_ae_eq hae_G Omega.isOpen hcont_G
    (hrep u₀).continuous.continuousOn
  have hdense : Dense {y : closure (Omega : Set E) | y.1 ∈ (Omega : Set E)} := fun y ↦ by
    rw [_root_.mem_closure_iff]; rintro U hU hyU; obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨w, hwV, hwO⟩ := _root_.mem_closure_iff.1 y.2 V hV hyU
    exact ⟨⟨w, subset_closure hwO⟩, hwV, hwO⟩
  exact congrFun (G.continuous.ext_on hdense ((hrep u₀).continuous.comp continuous_subtype_val)
    fun y hy ↦ by simpa [Gext, y.2] using hG_on_O hy)

private theorem exists_subseq_tendsto_morrey_of_weak [Nontrivial E] {p₀ : ℝ≥0}
    [Fact (1 ≤ (p₀ : ℝ≥0∞))] (hp_nn : (finrank ℝ E : ℝ≥0) < p₀)
    (hOmega_bd : IsBounded (Omega : Set E)) {u : ℕ → W1p0 mu Omega (p₀ : ℝ≥0∞)}
    {u₀ : W1p0 mu Omega (p₀ : ℝ≥0∞)}
    (hu_nn : ∀ k, 0 ≤ᵐ[mu.restrict Omega] (W1p.value (u k : W1p mu Omega (p₀ : ℝ≥0∞)) : E → ℝ))
    (hu_grad : ∀ k, ‖W1p.gradient (u k : W1p mu Omega (p₀ : ℝ≥0∞))‖ₑ = 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0 mu Omega (p₀ : ℝ≥0∞)) (u k))
      atTop (𝓝 (toWeakSpace ℝ (W1p0 mu Omega (p₀ : ℝ≥0∞)) u₀))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ x, 0 ≤ morreyRep hp_nn u₀ x) ∧
      Tendsto (fun k ↦ closureSupNorm (Omega : Set E) (morreyRep hp_nn (u (ψ k))))
        atTop (𝓝 (closureSupNorm (Omega : Set E) (morreyRep hp_nn u₀))) := by
  have : CompactSpace (closure (Omega : Set E)) :=
    isCompact_iff_compactSpace.1 hOmega_bd.isCompact_closure
  have hK_fin := esobolevConstant_ne_top_of_finrank_lt (mu := mu) (by exact_mod_cast hp_nn)
    ENNReal.coe_ne_top hOmega_bd ∞
  have hrep (w : W1p0 mu Omega (p₀ : ℝ≥0∞)) :=
    W1p0.isContinuousRepresentative_morreyRepresentative hp_nn w
  have hα_pos : 0 < ((1 - (finrank ℝ E : ℝ≥0) / p₀ : ℝ≥0) : ℝ) := by
    have hdiv : (finrank ℝ E : ℝ≥0) / p₀ < 1 :=
      (div_lt_one ((Nat.cast_nonneg _).trans_lt hp_nn)).2 hp_nn
    rw [NNReal.coe_sub hdiv.le, NNReal.coe_one]; exact sub_pos.2 (by exact_mod_cast hdiv)
  obtain ⟨G, ψ, hψ, hG⟩ := exists_subseq_tendsto_bcf_of_holder (g := fun k ↦ morreyRep hp_nn (u k))
    hα_pos (fun k ↦ (hrep (u k)).continuous) (fun k x hx ↦ by
      have h1 : morreyRep hp_nn (u k) x ≤ closureSupNorm (Omega : Set E) (morreyRep hp_nn (u k)) :=
        (le_abs_self _).trans (abs_le_closureSupNorm
          (hOmega_bd.isCompact_closure.bddAbove_image (hrep (u k)).continuous.abs.continuousOn) hx)
      rw [← (hrep (u k)).toReal_eLpNorm_top_eq hOmega_bd] at h1
      have h2 := eLpNorm_value_le_esobolevConstant_mul (q := ∞) (hu_grad k ▸ one_ne_zero)
      rw [hu_grad k, mul_one] at h2
      exact ⟨morreyRepresentative_nonneg hp_nn (u k) (hu_nn k) x,
        h1.trans (ENNReal.toReal_mono hK_fin h2)⟩)
    (fun k x _ y _ ↦ by
      have h := morrey_edist_le hp_nn (u k) x y; rw [hu_grad k, mul_one] at h
      simpa [edist_dist, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono (ENNReal.mul_ne_top
          ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (NNReal.coe_nonneg _)
            (edist_ne_top x y))) h)
  have hG_at (x : closure (Omega : Set E)) :
      Tendsto (fun k ↦ morreyRep hp_nn (u (ψ k)) x.1) atTop (𝓝 (G x)) :=
    (((continuous_apply x).comp BoundedContinuousFunction.continuous_coe).tendsto G).comp hG
  have hG_eq := eq_morrey_of_tendsto_on_closure hp_nn hOmega_bd (fun k ↦ hu_grad (ψ k))
    (hweak.comp hψ.tendsto_atTop) hG_at
  have hnorm_eq (w : W1p0 mu Omega (p₀ : ℝ≥0∞))
      (f : BoundedContinuousFunction (closure (Omega : Set E)) ℝ)
      (hf : ∀ x : closure (Omega : Set E), f x = morreyRep hp_nn w x.1) :
      ‖f‖ = closureSupNorm (Omega : Set E) (morreyRep hp_nn w) := by
    have hbdd := hOmega_bd.isCompact_closure.bddAbove_image (hrep w).continuous.abs.continuousOn
    exact le_antisymm ((BoundedContinuousFunction.norm_le (closureSupNorm_nonneg _ _)).2
      fun x ↦ hf x ▸ abs_le_closureSupNorm hbdd x.2) ((closureSupNorm_le_iff hbdd (norm_nonneg _)).2
      fun x hx ↦ by simpa only [hf ⟨x, hx⟩, Real.norm_eq_abs] using f.norm_coe_le_norm ⟨x, hx⟩)
  refine ⟨ψ, hψ, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ closure (Omega : Set E)
    · exact hG_eq ⟨x, hx⟩ ▸ ge_of_tendsto' (hG_at ⟨x, hx⟩)
        fun _ ↦ morreyRepresentative_nonneg hp_nn _ (hu_nn _) x
    · exact ((W1p0.isContinuousRepresentative_iff.1 (hrep u₀)).2.1 x
        fun h ↦ hx (subset_closure h)).ge
  · exact (hnorm_eq u₀ G hG_eq ▸ (continuous_norm.tendsto G).comp hG).congr
      fun k ↦ hnorm_eq (u (ψ k)) _ fun _ ↦ rfl

/-- **Existence of nonnegative supercritical `L^∞` Sobolev extremals**: on bounded nonempty open `Ω`
(`finrank ℝ E < p < ∞`), there exist `u ∈ W^{1,p}_0(Ω, μ)`, its continuous zero-boundary
representative `g`, and `z ∈ Ω` with `0 ≤ g`, `‖∇u‖_{L^p(Ω)} = 1`, `g z = K_{∞,p}(Ω)`, and
`‖u‖_{L^∞(Ω)} = K_{∞,p}(Ω)`. -/
theorem exists_nonneg_extremal_top [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpn : (finrank ℝ E : ℝ≥0∞) < p) (hp : p ≠ ∞) (hOmega_ne : (Omega : Set E).Nonempty)
    (hOmega_bd : IsBounded (Omega : Set E)) :
    ∃ (u : W1p0 mu Omega p) (g : E → ℝ) (z : E),
      W1p0.IsContinuousRepresentative u g ∧ (∀ x, 0 ≤ g x) ∧ z ∈ (Omega : Set E) ∧
      ‖W1p.gradient (u : W1p mu Omega p)‖ₑ = 1 ∧ g z = sobolevConstant mu Omega ∞ p ∧
      eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) ∞ (mu.restrict Omega) =
        esobolevConstant mu Omega ∞ p := by
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : ℝ≥0, (p₀ : ℝ≥0∞) = p := ⟨p.toNNReal, ENNReal.coe_toNNReal hp⟩
  have hp_nn : (finrank ℝ E : ℝ≥0) < p₀ := by exact_mod_cast hpn
  have hp1 : (1 : ℝ≥0∞) < (p₀ : ℝ≥0∞) :=
    (show (1 : ℝ≥0∞) ≤ (finrank ℝ E : ℝ≥0∞) by exact_mod_cast finrank_pos).trans_lt hpn
  have hK_fin := esobolevConstant_ne_top_of_finrank_lt (mu := mu) hpn hp hOmega_bd ∞
  have hKr_pos := sobolevConstant_pos (p := (p₀ : ℝ≥0∞)) hOmega_ne ENNReal.top_ne_zero hK_fin
  obtain ⟨u, hu_nn, hu_grad, hu_lim⟩ :=
    exists_maximizing_seq_nonneg (mu := mu) (q := ∞) hp ENNReal.top_ne_zero hOmega_ne hK_fin
  obtain ⟨u₀, φ, hφ, hweak⟩ := W1p0.exists_subseq_tendsto_toWeakSpace hp1 hp
    (isBounded_range_of_enorm_gradient_eq_one hp hOmega_bd hu_grad)
  obtain ⟨ψ, hψ, hg₀_nn, hsup_lim⟩ := exists_subseq_tendsto_morrey_of_weak hp_nn hOmega_bd
    (fun k ↦ hu_nn (φ k)) (fun k ↦ hu_grad (φ k)) hweak
  have hrep₀ := W1p0.isContinuousRepresentative_morreyRepresentative hp_nn u₀
  have hval_r : (eLpNorm (W1p.value (u₀ : W1p mu Omega (p₀ : ℝ≥0∞)) : E → ℝ) ∞
      (mu.restrict Omega)).toReal = sobolevConstant mu Omega ∞ (p₀ : ℝ≥0∞) := by
    rw [hrep₀.toReal_eLpNorm_top_eq hOmega_bd, sobolevConstant_def]
    exact tendsto_nhds_unique hsup_lim (((ENNReal.continuousAt_toReal hK_fin).tendsto.comp
      (hu_lim.comp (hφ.comp hψ).tendsto_atTop)).congr fun _ ↦
        (W1p0.isContinuousRepresentative_morreyRepresentative hp_nn _).toReal_eLpNorm_top_eq
          hOmega_bd)
  have hu₀_val : eLpNorm (W1p.value (u₀ : W1p mu Omega (p₀ : ℝ≥0∞)) : E → ℝ) ∞ (mu.restrict Omega) =
      esobolevConstant mu Omega ∞ (p₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (hrep₀.memLp_top hOmega_bd).eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal hK_fin, hval_r, sobolevConstant_def]
  obtain ⟨z, hz_cl, hz_max⟩ := hOmega_bd.isCompact_closure.exists_isMaxOn
    hOmega_ne.closure hrep₀.continuous.continuousOn
  have hgz : morreyRep hp_nn u₀ z = sobolevConstant mu Omega ∞ (p₀ : ℝ≥0∞) := by
    rw [← hval_r, hrep₀.toReal_eLpNorm_top_eq hOmega_bd]
    have hbdd := hOmega_bd.isCompact_closure.bddAbove_image hrep₀.continuous.abs.continuousOn
    exact le_antisymm (by simpa [abs_of_nonneg (hg₀_nn z)] using abs_le_closureSupNorm hbdd hz_cl)
      ((closureSupNorm_le_iff hbdd (hg₀_nn z)).2 fun x hx ↦
        (abs_of_nonneg (hg₀_nn x)).symm ▸ hz_max hx)
  exact ⟨u₀, morreyRep hp_nn u₀, z, hrep₀, hg₀_nn, by
    by_contra hnot; linarith [(W1p0.isContinuousRepresentative_iff.1 hrep₀).2.1 z hnot],
    enorm_gradient_eq_one_of_weak_of_val_eq hp ENNReal.top_ne_zero hOmega_ne
      hOmega_bd.measure_lt_top.ne hK_fin (fun k ↦ hu_grad (φ k)) hweak hu₀_val, hgz, hu₀_val⟩

end MorreyExtremal

/-! ### Euler–Lagrange equation for Sobolev extremals -/

section EulerLagrange

private theorem memLp_norm_rpow_sub_one {E : Type*} [MeasurableSpace E] {ν : Measure E} {q : ℝ≥0∞}
    (hq1 : 1 < q) (hq : q ≠ ∞) {f : E → ℝ} (hf : MemLp f q ν) :
    MemLp (fun x ↦ ‖f x‖ ^ (q.toReal - 1)) (ENNReal.conjExponent q) ν := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  rw [← integrable_norm_rpow_iff ((continuous_norm.rpow_const fun _ ↦
    Or.inr (sub_pos.2 hq_gt).le).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent q) q)
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent q) q).2 hq1).ne]
  exact (hf.integrable_norm_rpow (zero_lt_one.trans hq1).ne' hq).congr <| Eventually.of_forall
    fun _ ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent q) hq_gt).conjugate_eq,
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (sub_pos.2 hq_gt).ne']

private theorem hasDerivAt_integral_abs_rpow_div {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ∞) {a b : E → ℝ} (ha : MemLp a q ν) (hb : MemLp b q ν) :
    HasDerivAt (fun t : ℝ ↦ (∫ x, |a x + t * b x| ^ q.toReal ∂ν) / q.toReal)
      (∫ x, |a x| ^ (q.toReal - 2) * a x * b x ∂ν) 0 := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hq_pos : 0 < q.toReal := zero_lt_one.trans hq_gt
  let F (t : ℝ) (x : E) := |a x + t * b x| ^ q.toReal / q.toReal
  let F' (t : ℝ) (x : E) := |a x + t * b x| ^ (q.toReal - 2) * (a x + t * b x) * b x
  have hF'_meas : AEStronglyMeasurable (F' 0) ν := by
    rw [show F' 0 = fun x ↦ PDE.pLaplaceVec q.toReal (a x) * b x from
      funext fun _ ↦ by simp [F', PDE.pLaplaceVec_def, Real.norm_eq_abs]]
    exact ((PDE.continuous_pLaplaceVec hq_gt).comp_aestronglyMeasurable
      ha.aestronglyMeasurable).mul hb.aestronglyMeasurable
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x ↦ (|a x| + |b x|) ^ (q.toReal - 1) * |b x|)
    (ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t ↦ ((continuous_abs.rpow_const fun _ ↦
      Or.inr hq_pos.le).div_const _).comp_aestronglyMeasurable
        (ha.aestronglyMeasurable.add (hb.aestronglyMeasurable.const_mul t)))
    (by simpa [F, Real.norm_eq_abs] using
      (ha.integrable_norm_rpow (zero_lt_one.trans hq1).ne' hq).div_const _)
    hF'_meas
    (Eventually.of_forall fun x t ht ↦ by
      have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.1 ht).le
      rw [show F' t x = ⟪PDE.pLaplaceVec q.toReal (a x + t * b x), b x⟫_ℝ by
        simp [F', PDE.pLaplaceVec_def, RCLike.inner_apply, Real.norm_eq_abs]; ring,
        Real.norm_eq_abs]
      refine (PDE.abs_inner_pLaplaceVec_le hq_gt _ _).trans ?_; simp only [Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
        ((abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (b x)]))
        (sub_pos.2 hq_gt).le) (abs_nonneg _))
    (((memLp_norm_rpow_sub_one hq1 hq (ha.norm.add hb.norm)).integrable_mul hb.norm).congr
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]))
    (Eventually.of_forall fun x t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ a x + s * b x) (b x) t :=
        (((hasDerivAt_id' t).mul_const (b x)).const_add (a x)).congr_deriv (one_mul (b x))
      refine (((hasFDerivAt_norm_rpow (a x + t * b x) hq_gt).comp_hasDerivAt t hlin).div_const
          q.toReal).congr_deriv ?_
      simp only [F', smul_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, smul_eq_mul]; field_simp [hq_pos.ne'])).2
  rw [show (fun t : ℝ ↦ ∫ x, F t x ∂ν) = fun t ↦ (∫ x, |a x + t * b x| ^ q.toReal ∂ν) / q.toReal
    from funext fun _ ↦ integral_div _ _] at hres
  simpa [F'] using hres

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {q p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Euler–Lagrange equation for nontrivial Sobolev extremals** (`1 < p < ∞`, `1 < q < ∞`):
if `u ∈ W^{1,p}_0(Ω, μ)` is nonzero and attains `‖u‖_{L^q(Ω)} = K_{q,p}(Ω) ‖∇u‖_{L^p(Ω)}` with
`K_{q,p}(Ω) < ∞`, then for every `v ∈ W^{1,p}_0(Ω, μ)`,
`∫_Ω ⟪|∇u|^{p-2} ∇u, ∇v⟫ dμ = ((∫_Ω ‖∇u‖^p dμ) / (∫_Ω |u|^q dμ)) * ∫_Ω |u|^{q-2} u v dμ`. -/
theorem eulerLagrange_of_extremal (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) (hq : q ≠ ∞)
    (hK_fin : esobolevConstant mu Omega q p ≠ ∞) {u : W1p0 mu Omega p} (hu0 : u ≠ 0)
    (hext : eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) =
      esobolevConstant mu Omega q p * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ)
    (v : W1p0 mu Omega p) :
    ∫ x in Omega, ⟪PDE.pLaplaceVec p.toReal (W1p.gradient (u : W1p mu Omega p) x),
        W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu =
      ((∫ x in Omega, ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ p.toReal ∂mu) /
        (∫ x in Omega, |W1p.value (u : W1p mu Omega p) x| ^ q.toReal ∂mu)) *
      ∫ x in Omega, |W1p.value (u : W1p mu Omega p) x| ^ (q.toReal - 2) *
        W1p.value (u : W1p mu Omega p) x * W1p.value (v : W1p mu Omega p) x ∂mu := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'; have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq; have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hval_ne : eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) ≠ 0 :=
    fun h0 ↦ hu0 (w1p0_eq_zero_of_value_ae ((eLpNorm_eq_zero_iff hq0).1 h0))
  have hgrad_ne : ‖W1p.gradient (u : W1p mu Omega p)‖ₑ ≠ 0 :=
    fun h0 ↦ hval_ne (by rwa [h0, mul_zero] at hext)
  have hKr_pos : 0 < sobolevConstant mu Omega q p := by
    rw [sobolevConstant_def]
    exact ENNReal.toReal_pos (fun h0 ↦ hval_ne (by rwa [h0, zero_mul] at hext)) hK_fin
  have hu_mem : MemLp (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) :=
    (hext ▸ ENNReal.mul_ne_top hK_fin eNorm_ne_top).lt_top
  have hv_mem : MemLp (W1p.value (v : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) := by
    by_cases hvg : ‖W1p.gradient (v : W1p mu Omega p)‖ₑ = 0
    · have huv_g : ‖W1p.gradient ((u + v : W1p0 mu Omega p) : W1p mu Omega p)‖ₑ ≠ 0 := by
        rwa [Submodule.coe_add, W1p.gradient_add, eNorm_eq_zero.1 hvg, add_zero]
      have huv_m : MemLp (W1p.value ((u + v : W1p0 mu Omega p) : W1p mu Omega p) : E → ℝ) q
          (mu.restrict Omega) :=
        (eLpNorm_value_le_esobolevConstant_mul (q := q) huv_g).trans_lt
          (ENNReal.mul_ne_top hK_fin eNorm_ne_top).lt_top
      exact (huv_m.sub hu_mem).ae_eq <|
        (W1p.value_add_ae (u : W1p mu Omega p) (v : W1p mu Omega p)).mono fun _ hx ↦ by
          rw [Pi.sub_apply, Submodule.coe_add, hx, Pi.add_apply, add_sub_cancel_left]
    · exact (eLpNorm_value_le_esobolevConstant_mul (q := q) hvg).trans_lt
        (ENNReal.mul_ne_top hK_fin eNorm_ne_top).lt_top
  set K_r := sobolevConstant mu Omega q p
  set a : E → ℝ := (W1p.value (u : W1p mu Omega p) : E → ℝ)
  set b : E → ℝ := (W1p.value (v : W1p mu Omega p) : E → ℝ)
  let H (t : ℝ) := (∫ x in Omega, |a x + t * b x| ^ q.toReal ∂mu) / q.toReal
  let Ep (t : ℝ) := PDE.pDirichletEnergy ((u : W1p mu Omega p) + t • (v : W1p mu Omega p))
  let Φ (t : ℝ) := K_r ^ p.toReal * (p.toReal * Ep t) - (q.toReal * H t) ^ (p.toReal / q.toReal)
  have hH_eq (t : ℝ) : q.toReal * H t =
      (eLpNorm (a + t • b) q (mu.restrict Omega)).toReal ^ q.toReal := by
    have hmt : MemLp (a + t • b) q (mu.restrict Omega) := hu_mem.add (hv_mem.const_smul t)
    have hint : ∫ x in Omega, |a x + t * b x| ^ q.toReal ∂mu =
        ∫ x in Omega, ‖(hmt.toLp (a + t • b)) x‖ ^ q.toReal ∂mu :=
      integral_congr_ae (hmt.coeFn_toLp.symm.mono fun _ hx ↦ by
        dsimp only; rw [← hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs])
    simp only [H, mul_div_cancel₀ _ hq_pos.ne', hint,
      Lp.integral_norm_rpow_eq_norm_rpow hq0 hq (hmt.toLp (a + t • b)), Lp.norm_toLp]
  have hH0_pos : 0 < q.toReal * H 0 := by
    rw [hH_eq 0, zero_smul, add_zero]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hval_ne hu_mem.eLpNorm_ne_top) _
  have hΦ0 : Φ 0 = 0 := by
    have hval_r : (eLpNorm a q (mu.restrict Omega)).toReal =
        K_r * ‖W1p.gradient (u : W1p mu Omega p)‖ := by
      simpa [K_r, sobolevConstant_def, ENNReal.toReal_mul, toReal_eNorm, a] using
        congrArg ENNReal.toReal hext
    simp only [Φ, hH_eq 0, Ep, zero_smul, add_zero, PDE.pDirichletEnergy_def,
      mul_div_cancel₀ _ hp_pos.ne']
    rw [hval_r, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq_pos.ne',
      Real.mul_rpow hKr_pos.le (norm_nonneg _), sub_self]
  have hΦ_nonneg : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ Φ t := by
    have hcont : Continuous (fun t : ℝ ↦
        ‖W1p.gradient (u : W1p mu Omega p) + t • W1p.gradient (v : W1p mu Omega p)‖) :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm
    filter_upwards [(hcont.isOpen_preimage _ isOpen_Ioi).mem_nhds (show 0 < _ by
      simpa using norm_pos_iff.2 (eNorm_ne_zero.1 hgrad_ne))] with t ht
    have hgt_ne : ‖W1p.gradient ((u + t • v : W1p0 mu Omega p) : W1p mu Omega p)‖ₑ ≠ 0 := by
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, ← W1p.gradientL_apply, map_add, map_smul,
        W1p.gradientL_apply, W1p.gradientL_apply, eNorm_ne_zero, ← norm_pos_iff]; exact ht
    have hval_ae : (W1p.value ((u + t • v : W1p0 mu Omega p) : W1p mu Omega p) : E → ℝ)
        =ᵐ[mu.restrict Omega] a + t • b := by
      have hv_s : W1p.value (t • (v : W1p mu Omega p)) = t • W1p.value (v : W1p mu Omega p) := by
        simp [← W1p.valueL_apply]
      filter_upwards [W1p.value_add_ae (u : W1p mu Omega p) (t • (v : W1p mu Omega p)),
        hv_s ▸ Lp.coeFn_smul t (W1p.value (v : W1p mu Omega p))] with _ h1 h2
      simpa [a, b] using h1.trans (congrArg (_ + ·) h2)
    have hsob_r : (eLpNorm (a + t • b) q (mu.restrict Omega)).toReal ≤
        K_r * ‖W1p.gradient ((u : W1p mu Omega p) + t • (v : W1p mu Omega p))‖ := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK_fin eNorm_ne_top)
        (eLpNorm_congr_ae hval_ae ▸ eLpNorm_value_le_esobolevConstant_mul (q := q) hgt_ne)
      simpa only [K_r, sobolevConstant_def, ENNReal.toReal_mul, toReal_eNorm, Submodule.coe_add,
        Submodule.coe_smul_of_tower] using h1
    have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hsob_r hp_pos.le
    rw [Real.mul_rpow hKr_pos.le (norm_nonneg _)] at hpow
    have hH_t : (q.toReal * H t) ^ (p.toReal / q.toReal) =
        (eLpNorm (a + t • b) q (mu.restrict Omega)).toReal ^ p.toReal := by
      rw [hH_eq t, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hq_pos.ne']
    simp only [Φ, Ep, PDE.pDirichletEnergy_def, mul_div_cancel₀ _ hp_pos.ne', hH_t]; linarith
  have hd_pow : HasDerivAt (fun t ↦ (q.toReal * H t) ^ (p.toReal / q.toReal))
      ((p.toReal / q.toReal) * (q.toReal * H 0) ^ (p.toReal / q.toReal - 1) *
        (q.toReal * ∫ x in Omega, |a x| ^ (q.toReal - 2) * a x * b x ∂mu)) 0 := by
    convert ((hasDerivAt_integral_abs_rpow_div hq1 hq hu_mem hv_mem).const_mul q.toReal).rpow_const
      (p := p.toReal / q.toReal) (Or.inl hH0_pos.ne') using 1; ring
  have hzero := (show IsLocalMin Φ 0 from hΦ_nonneg.mono fun _ ht ↦ hΦ0.symm ▸ ht)
    |>.hasDerivAt_eq_zero ((((PDE.hasDerivAt_pDirichletEnergy_line hp1 hp (u : W1p mu Omega p)
      (v : W1p mu Omega p)).const_mul p.toReal).const_mul (K_r ^ p.toReal)).sub hd_pow)
  have hEp0_eq : p.toReal * Ep 0 =
      ∫ x in Omega, ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ p.toReal ∂mu := by
    simp only [Ep, zero_smul, add_zero, PDE.pDirichletEnergy_eq_integral hp,
      mul_div_cancel₀ _ hp_pos.ne']
  have hH0_int : q.toReal * H 0 = ∫ x in Omega, |a x| ^ q.toReal ∂mu := by
    simp [H, mul_div_cancel₀ _ hq_pos.ne']
  rw [← PDE.pLaplacePairing_def, ← hEp0_eq, ← hH0_int]
  rw [show (q.toReal * H 0) ^ (p.toReal / q.toReal - 1) =
    (K_r ^ p.toReal * (p.toReal * Ep 0)) / (q.toReal * H 0) by
      rw [Real.rpow_sub hH0_pos, Real.rpow_one]; congr 1; linarith [hΦ0]] at hzero
  have hcalc : K_r ^ p.toReal * p.toReal *
      (PDE.pLaplacePairing (u : W1p mu Omega p) (v : W1p mu Omega p) -
        (p.toReal * Ep 0 / (q.toReal * H 0)) *
          ∫ x in Omega, |a x| ^ (q.toReal - 2) * a x * b x ∂mu) = 0 := by
    have hq_ne := hq_pos.ne'; have hH0_ne := hH0_pos.ne'
    field_simp [hq_ne, hH0_ne] at hzero ⊢; linarith
  exact sub_eq_zero.1 <| (mul_eq_zero.1 hcalc).resolve_left
    (mul_ne_zero (Real.rpow_pos_of_pos hKr_pos _).ne' hp_pos.ne')

/-- **Euler–Lagrange equation for nonnegative Sobolev extremals** (`1 < p < ∞`, `1 < q < ∞`):
when `u ≥ 0` a.e. on `Ω`, `|u|^{q-2} u` simplifies to `u^{q-1}`. -/
theorem eulerLagrange_of_nonneg_extremal (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) (hq : q ≠ ∞)
    (hK_fin : esobolevConstant mu Omega q p ≠ ∞) {u : W1p0 mu Omega p} (hu0 : u ≠ 0)
    (hu_nn : 0 ≤ᵐ[mu.restrict Omega] (W1p.value (u : W1p mu Omega p) : E → ℝ))
    (hext : eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) =
      esobolevConstant mu Omega q p * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ)
    (v : W1p0 mu Omega p) :
    ∫ x in Omega, ⟪PDE.pLaplaceVec p.toReal (W1p.gradient (u : W1p mu Omega p) x),
        W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu =
      ((∫ x in Omega, ‖W1p.gradient (u : W1p mu Omega p) x‖ ^ p.toReal ∂mu) /
        (∫ x in Omega, (W1p.value (u : W1p mu Omega p) x) ^ q.toReal ∂mu)) *
      ∫ x in Omega, (W1p.value (u : W1p mu Omega p) x) ^ (q.toReal - 1) *
        W1p.value (v : W1p mu Omega p) x ∂mu := by
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  rw [eulerLagrange_of_extremal hp1 hp hq1 hq hK_fin hu0 hext v]; congr 1
  · congr 1; exact integral_congr_ae (hu_nn.mono fun _ hx ↦ by dsimp only; rw [abs_of_nonneg hx])
  · refine integral_congr_ae (hu_nn.mono fun _ hx ↦ ?_); dsimp only
    rcases eq_or_lt_of_le (show 0 ≤ W1p.value (u : W1p mu Omega p) _ from hx) with h0 | hpos
    · rw [← h0, Real.zero_rpow (sub_pos.2 hq_gt).ne']; simp
    · rw [abs_of_pos hpos, show q.toReal - 2 = (q.toReal - 1) - 1 by ring,
        Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']

end EulerLagrange

/-! ### Non-attainment of the critical Sobolev constant on bounded domains -/

section CriticalNonAttainment

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {q p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Non-attainment of the critical Sobolev constant on bounded open domains**: for `1 < p < n`
and `q = np / (n - p)` (equivalently `q⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, `q < ∞`), no nonzero function
`u ∈ W^{1,p}_0(Ω, μ)` attains `‖u‖_{L^q(Ω)} = K_{q,p}(Ω) ‖∇u‖_{L^p(Ω)}` on bounded open `Ω`. -/
theorem not_exists_extremal_critical (hp1 : 1 < p) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (hOmega_bd : IsBounded (Omega : Set E)) :
    ¬ ∃ u : W1p0 mu Omega p, u ≠ 0 ∧
      eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) =
        esobolevConstant mu Omega q p * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ := by
  rintro ⟨u, hu0, hext⟩
  have hp_top : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have : Nontrivial E :=
    nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv hp0 hexp))
  have hq1 : 1 < q := hp1.trans <| ENNReal.inv_lt_inv.1 <| hexp ▸ ENNReal.lt_add_right
    (ENNReal.inv_ne_top.2 fun h0 ↦ hp0 (ENNReal.inv_eq_top.1 (by simpa [h0] using hexp.symm)))
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).ne'
  have : Fact (1 ≤ q) := ⟨hq1.le⟩; have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  let u_abs : W1p0 mu Omega p :=
    ⟨W1p.abs hp_top (u : W1p mu Omega p), W1p.abs_mem_w1p0Submodule hp_top u.2⟩
  have hu_abs_nn : 0 ≤ᵐ[mu.restrict Omega] (W1p.value (u_abs : W1p mu Omega p) : E → ℝ) :=
    (W1p.value_abs_ae hp_top _).mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact abs_nonneg _
  have hu_abs_ne : u_abs ≠ 0 := fun h0 ↦ hu0 <| w1p0_eq_zero_of_value_ae <| by
    have hv0 : W1p.value (u_abs : W1p mu Omega p) = 0 := by
      rw [h0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    filter_upwards [W1p.value_abs_ae hp_top (u : W1p mu Omega p),
      hv0 ▸ Lp.coeFn_zero ℝ p (mu.restrict Omega)] with _ h1 h2
    exact abs_eq_zero.1 (h1.symm.trans h2)
  have hOmega_ne : (Omega : Set E).Nonempty := by
    by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
    exact hu_abs_ne <| w1p0_eq_zero_of_value_ae (by simp [Filter.EventuallyEq, hne])
  obtain ⟨R, hR⟩ := hOmega_bd.subset_ball (0 : E); set R' : ℝ := max R 1
  have hO_ball : (Omega : Set E) ⊆ ball (0 : E) R' := hR.trans (ball_subset_ball (le_max_left R 1))
  let B : Opens E := ⟨ball (0 : E) (R' + 2), isOpen_ball⟩
  have hsub : Omega ≤ B := hO_ball.trans (ball_subset_ball (by linarith))
  let uB : W1p0 mu B p := W1p0.extendByZeroL hsub u_abs
  have huB_val_ae : (W1p.value (uB : W1p mu B p) : E → ℝ) =ᵐ[mu.restrict B]
      (Omega : Set E).indicator (W1p.value (u_abs : W1p mu Omega p) : E → ℝ) :=
    W1p0.value_extendByZeroL hsub u_abs ▸
      coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.2 hsub) _
  have huB_grad_ae : (W1p.gradient (uB : W1p mu B p) : E → E) =ᵐ[mu.restrict B]
      (Omega : Set E).indicator (W1p.gradient (u_abs : W1p mu Omega p) : E → E) :=
    W1p0.gradient_extendByZeroL hsub u_abs ▸
      coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.2 hsub) _
  have huB_nn : 0 ≤ᵐ[mu.restrict B] (W1p.value (uB : W1p mu B p) : E → ℝ) := by
    have hae_O : ∀ᵐ x ∂mu.restrict B,
        x ∈ (Omega : Set E) → 0 ≤ W1p.value (u_abs : W1p mu Omega p) x := by
      rwa [← ae_restrict_iff' Omega.isOpen.measurableSet,
        Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.2 hsub)]
    filter_upwards [huB_val_ae, hae_O] with x hx hnn
    rw [Pi.zero_apply, hx]; by_cases hxO : x ∈ (Omega : Set E) <;> simp [hxO, hnn]
  have huB_ne : uB ≠ 0 := fun h0 ↦ hu_abs_ne <|
    eq_zero_of_gradient_eq_zero_of_measure_ne_top hp_top hOmega_bd.measure_lt_top.ne <|
      norm_eq_zero.1 <| by
        rw [← W1p0.norm_gradient_extendByZeroL hsub u_abs]
        change ‖W1p.gradient (uB : W1p mu B p)‖ = 0
        rw [h0, Submodule.coe_zero, ← W1p.gradientL_apply, map_zero, norm_zero]
  have huB_ext : eLpNorm (W1p.value (uB : W1p mu B p) : E → ℝ) q (mu.restrict B) =
      esobolevConstant mu B q p * ‖W1p.gradient (uB : W1p mu B p)‖ₑ := by
    have hKB := (esobolevConstant_eq_top_of_critical (mu := mu)
      (⟨0, mem_ball_self (by linarith [le_max_right R 1])⟩ : (B : Set E).Nonempty) hq hexp).trans
      (esobolevConstant_eq_top_of_critical (mu := mu) hOmega_ne hq hexp).symm
    have hval_uB : eLpNorm (W1p.value (uB : W1p mu B p) : E → ℝ) q (mu.restrict B) =
        eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) := by
      rw [eLpNorm_congr_ae huB_val_ae,
        eLpNorm_indicator_eq_eLpNorm_restrict Omega.isOpen.measurableSet.nullMeasurableSet,
        Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.2 hsub)]
      exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) <|
        (W1p.value_abs_ae hp_top (u : W1p mu Omega p)).mono fun _ hx ↦ by simp [u_abs, hx]
    have hgrad_uB : ‖W1p.gradient (uB : W1p mu B p)‖ₑ = ‖W1p.gradient (u : W1p mu Omega p)‖ₑ := by
      rw [eNorm_eq_iff_norm_eq, W1p0.norm_gradient_extendByZeroL, ← eNorm_eq_iff_norm_eq,
        Lp.eNorm_def, Lp.eNorm_def]
      exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
        (W1p.norm_gradient_abs_ae hp_top (u : W1p mu Omega p))
    rw [hval_uB, hgrad_uB, hKB, hext]
  let b : ContDiffBump (0 : E) := ⟨R', R' + 1, zero_lt_one.trans_le (le_max_right R 1), by linarith⟩
  let phi : 𝓓(B, ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, b.tsupport_eq ▸ closedBall_subset_ball (by linarith)⟩
  let v : W1p0 mu B p := ⟨W1p.ofTestFunctionₗ mu B p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hEL := eulerLagrange_of_nonneg_extremal hp1 hp_top hq1 hq
    (esobolevConstant_ne_top_critical hq hexp) huB_ne huB_nn huB_ext v
  have hLHS : ∫ x in B, ⟪PDE.pLaplaceVec p.toReal (W1p.gradient (uB : W1p mu B p) x),
      W1p.gradient (v : W1p mu B p) x⟫_ℝ ∂mu = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hgv : (W1p.gradient (v : W1p mu B p) : E → E) =ᵐ[mu.restrict B]
        fun x ↦ ∇ (b : E → ℝ) x := by
      change (W1p.gradient (W1p.ofTestFunctionₗ mu B p phi) : E → E) =ᵐ[mu.restrict B] _
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := mu) p phi
    filter_upwards [huB_grad_ae, hgv] with x hgu hgv_x; rw [Pi.zero_apply]
    by_cases hxO : x ∈ (Omega : Set E)
    · have hev : (b : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (hO_ball hxO)) fun _ hy ↦
          b.one_of_mem_closedBall (ball_subset_closedBall hy)
      rw [hgv_x, gradient, hev.fderiv_eq, fderiv_const_apply 1, map_zero, inner_zero_right]
    · rw [hgu, Set.indicator_of_notMem hxO, PDE.pLaplaceVec_def, smul_zero, inner_zero_left]
  have hgrad_pos : 0 < ∫ x in B, ‖W1p.gradient (uB : W1p mu B p) x‖ ^ p.toReal ∂mu := by
    rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]
    exact Real.rpow_pos_of_pos (norm_pos_iff.2 fun h0 ↦ huB_ne
      (eq_zero_of_gradient_eq_zero_of_measure_ne_top hp_top measure_ball_lt_top.ne h0)) _
  have huB_memq : MemLp (W1p.value (uB : W1p mu B p) : E → ℝ) q (mu.restrict B) :=
    (huB_ext ▸ ENNReal.mul_ne_top (esobolevConstant_ne_top_critical hq hexp) eNorm_ne_top).lt_top
  have hq_pos_int : 0 < ∫ x in B, (W1p.value (uB : W1p mu B p) x) ^ q.toReal ∂mu := by
    have heq : ∫ x in B, (W1p.value (uB : W1p mu B p) x) ^ q.toReal ∂mu =
        ∫ x in B, ‖(huB_memq.toLp _) x‖ ^ q.toReal ∂mu :=
      integral_congr_ae (huB_nn.mp (huB_memq.coeFn_toLp.mono fun _ hx hnn ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs, abs_of_nonneg hnn]))
    rw [heq, Lp.integral_norm_rpow_eq_norm_rpow hq0 hq _, Lp.norm_toLp]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos
      (fun h0 ↦ huB_ne (w1p0_eq_zero_of_value_ae ((eLpNorm_eq_zero_iff hq0).1 h0)))
      huB_memq.eLpNorm_ne_top) _
  have hrhs_pos : 0 < ∫ x in B, (W1p.value (uB : W1p mu B p) x) ^ (q.toReal - 1) *
      W1p.value (v : W1p mu B p) x ∂mu := by
    rw [integral_congr_ae (by
      filter_upwards [huB_val_ae, W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) phi] with
        x hv hvx
      by_cases hxO : x ∈ (Omega : Set E)
      · rw [hvx.trans (b.one_of_mem_closedBall (ball_subset_closedBall (hO_ball hxO))), mul_one]
      · rw [hv, Set.indicator_of_notMem hxO, Real.zero_rpow (sub_pos.2 hq_gt).ne', zero_mul])]
    have : IsFiniteMeasure (mu.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hint : Integrable (fun x ↦ (W1p.value (uB : W1p mu B p) x) ^ (q.toReal - 1))
        (mu.restrict B) := ((memLp_norm_rpow_sub_one hq1 hq huB_memq).integrable
      (ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q)).congr
      (huB_nn.mono fun _ hx ↦ by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hx])
    have hnn : 0 ≤ᵐ[mu.restrict B] fun x ↦ (W1p.value (uB : W1p mu B p) x) ^ (q.toReal - 1) :=
      huB_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm fun h0 ↦ huB_ne <|
      w1p0_eq_zero_of_value_ae ?_)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0, huB_nn] with _ hx hnx
    exact (Real.rpow_eq_zero hnx (sub_pos.2 hq_gt).ne').1 hx
  rw [hLHS] at hEL; linarith [mul_pos (div_pos hgrad_pos hq_pos_int) hrhs_pos]

end CriticalNonAttainment

/-! ### Concrete non-vacuity witnesses on Euclidean unit balls -/

section NonVacuity

/-- Concrete non-vacuity witness for subcritical Sobolev extremal attainment on the open unit ball
in `EuclideanSpace ℝ (Fin 2)` with `p = q = 2`. -/
theorem exists_nonneg_extremal_unitBall_two :
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    0 < esobolevConstant (volume : Measure (EuclideanSpace ℝ (Fin 2))) B 2 2 ∧
      esobolevConstant (volume : Measure (EuclideanSpace ℝ (Fin 2))) B 2 2 ≠ ∞ ∧
      ∃ u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2))) B 2,
        (0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict B]
          (W1p.value (u : W1p volume B 2) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
        ‖W1p.gradient (u : W1p volume B 2)‖ₑ = 1 ∧
        eLpNorm (W1p.value (u : W1p volume B 2) : EuclideanSpace ℝ (Fin 2) → ℝ) 2
            ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict B) =
          esobolevConstant (volume : Measure (EuclideanSpace ℝ (Fin 2))) B 2 2 := by
  intro B
  have hB_ne : (B : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hB_bd : IsBounded (B : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_ball
  have hpq : (2 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞)⁻¹ :=
    ENNReal.lt_add_right (ENNReal.inv_ne_top.2 (by norm_num))
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).ne'
  refine ⟨esobolevConstant_pos hB_ne (by norm_num),
    esobolevConstant_ne_top_of_subcritical ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hpq
      hB_bd.measure_lt_top.ne,
    exists_nonneg_extremal_subcritical (by norm_num) ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hpq
      hB_ne hB_bd⟩

/-- Concrete non-vacuity witness for critical non-attainment on the open unit ball in
`EuclideanSpace ℝ (Fin 3)` with `p = 2` and critical exponent `q = 6` (`6⁻¹ + 3⁻¹ = 2⁻¹`). -/
theorem not_exists_extremal_critical_unitBall :
    let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    ¬ ∃ u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) B 2, u ≠ 0 ∧
      eLpNorm (W1p.value (u : W1p volume B 2) : EuclideanSpace ℝ (Fin 3) → ℝ) 6
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict B) =
        esobolevConstant (volume : Measure (EuclideanSpace ℝ (Fin 3))) B 6 2 *
          ‖W1p.gradient (u : W1p volume B 2)‖ₑ := by
  intro B
  have hexp : (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    have h6 : (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := rfl
    have h3 : ((3 : ℕ) : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) := by norm_num
    have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
    rw [h6, h3, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    congr 1; norm_num
  exact not_exists_extremal_critical (by norm_num) ENNReal.ofNat_ne_top hexp isBounded_ball

end NonVacuity

end TauCeti

end
