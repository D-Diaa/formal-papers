module

public import PaperLib.Analysis.QuasilinearElliptic.Galerkin

import PaperLib.Analysis.NonlinearPotentialPDE.SobolevSubsequence
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Holder

/-!
# Reflexive Weak Compactness and Minty–Leray–Lions Limit in `D^{1,p}_0(ℝ^N)`

This module establishes the reflexive weak-compactness, local Rellich diagonalization, and
Minty–Leray–Lions monotone weak-limit extraction step for divergence-form second-order quasilinear
elliptic operators $-\mathrm{div}\, A(x, u, \nabla u)$ on $D^{1,p}_0(\mathbb{R}^N)$ ($1 < p < N$,
$N \ge 1$):

1. **Local Rellich–Kondrachov diagonalization on $D^{1,p}_0(\mathbb{R}^N)$**: lifting restrictions
   to balls $B(0, k+1)$ into $W^{1,p}(B(0, k+1))$ via the Sobolev embedding $D^{1,p}_0(\mathbb{R}^N)
   \hookrightarrow L^{p^*}(\mathbb{R}^N)$ and applying compact embedding on balls to extract a
   subsequence converging both weakly in $D^{1,p}_0(\mathbb{R}^N)$ and almost everywhere on
   $\mathbb{R}^N$.
2. **Minty–Leray–Lions variational inequality** (`exists_monotone_limit_d1p0`): passing to the
   limit in the Galerkin approximations from `Galerkin.lean` to produce
   $u \in D^{1,p}_0(\mathbb{R}^N)$ satisfying
   $\int_{\mathbb{R}^N} \langle A(x, u, \nabla v), \nabla u - \nabla v \rangle \le F(u - v)$ for
   every $v \in D^{1,p}_0(\mathbb{R}^N)$.

## Main declarations

* `PDE.exists_monotone_limit_d1p0`: weak limit and Minty–Leray–Lions variational inequality in
  $D^{1,p}_0(\mathbb{R}^N)$.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

open TauCeti TauCeti.PDE

section MonotoneLimit

variable {N : ℕ}

private abbrev Rn (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev TopRn (N : ℕ) : Opens (Rn N) := ⊤

private abbrev GradLp (N : ℕ) (p : ℝ) :=
  Lp (Rn N) (ENNReal.ofReal p) (volume.restrict ((TopRn N : Opens (Rn N)) : Set (Rn N)))

private abbrev D1p0Top (N : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :=
  TauCeti.D1p0 volume (TopRn N) (ENNReal.ofReal p)

private lemma fact_one_le_pstar_of_exp {p : ℝ} (hp1 : 1 < p)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹) :
    Fact (1 ≤ pstar) := ⟨by
  have h1 : pstar⁻¹ ≤ (ENNReal.ofReal p)⁻¹ := by rw [← hexp]; exact le_self_add
  have h2 : (ENNReal.ofReal p)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr hp1.le)
  exact ENNReal.inv_le_one.mp (h1.trans h2)⟩

private lemma holderConjugate_ennreal_ofReal_local {p : ℝ} (hp1 : 1 < p) :
    (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  refine ENNReal.holderConjugate_iff.mpr ?_
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp0.ne', hp_sub.ne']; ring, ENNReal.ofReal_one]

private lemma gradLp_memLp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : D1p0Top N p) :
    MemLp ((u : GradLp N p) : Rn N → Rn N) (ENNReal.ofReal p) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (u : GradLp N p)

private lemma gradLp_norm_eq {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : D1p0Top N p) :
    (eLpNorm ((u : GradLp N p) : Rn N → Rn N) (ENNReal.ofReal p) volume).toReal = ‖u‖ := by
  rw [← Submodule.norm_coe, Lp.norm_def (u : GradLp N p)]
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma eLpNorm_toReal_rpow_eq_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} (hp0 : 0 < p) {f : α → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hpE_pos : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_pos.ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hcongr : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hcongr, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable]

private lemma integrable_inner_d1p0 {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u v w : D1p0Top N p) :
    Integrable (fun x ↦ ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
      ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ, IntegrableOn] using
    hAp.integrable_inner_comp hAc (S := ((TopRn N : Opens (Rn N)) : Set (Rn N)))
      (Lp.aestronglyMeasurable _) (Lp.memLp _) (Lp.memLp _)

private lemma memLp_comp_d1p0 {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u v : D1p0Top N p) :
    MemLp (fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
      ((v : GradLp N p) x)) (ENNReal.ofReal (p / (p - 1))) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    hAp.memLp_comp hAc (S := ((TopRn N : Opens (Rn N)) : Set (Rn N)))
      (Lp.aestronglyMeasurable _) (Lp.memLp _)

private lemma sobolevEmb_memLp
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (B₂ : Opens (Rn N)) [IsFiniteMeasure (volume.restrict (B₂ : Set (Rn N)))]
    (u : D1p0Top N p) :
    MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
      (ENNReal.ofReal p) (volume.restrict (B₂ : Set (Rn N))) := by
  have hp_le_pstar : ENNReal.ofReal p ≤ pstar :=
    ENNReal.inv_le_inv.mp (by rw [← hexp]; exact le_self_add)
  have hmem_vol : MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) pstar volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)
  exact (hmem_vol.restrict (B₂ : Set (Rn N))).mono_exponent hp_le_pstar

private def ballValRestrictCLM
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (B₂ : Opens (Rn N)) [IsFiniteMeasure (volume.restrict (B₂ : Set (Rn N)))] :
    D1p0Top N p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict (B₂ : Set (Rn N))) :=
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have : Fact (1 ≤ pstar) := fact_one_le_pstar_of_exp hp1 hexp
  have hp_le_pstar : ENNReal.ofReal p ≤ pstar :=
    ENNReal.inv_le_inv.mp (by rw [← hexp]; exact le_self_add)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (sobolevEmb_memLp hexp B₂ u).toLp
        (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
      map_add' := fun u₁ u₂ ↦ by
        ext
        have hadd_ae : (TauCeti.D1p0.sobolevEmbeddingL hexp (u₁ + u₂) : Rn N → ℝ) =ᵐ[volume]
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₁ : Rn N → ℝ) +
              (TauCeti.D1p0.sobolevEmbeddingL hexp u₂ : Rn N → ℝ) := by
          rw [map_add]
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.coeFn_add (TauCeti.D1p0.sobolevEmbeddingL hexp u₁)
              (TauCeti.D1p0.sobolevEmbeddingL hexp u₂)
        filter_upwards [(sobolevEmb_memLp hexp B₂ (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((sobolevEmb_memLp hexp B₂ u₁).toLp _)
            ((sobolevEmb_memLp hexp B₂ u₂).toLp _),
          (sobolevEmb_memLp hexp B₂ u₁).coeFn_toLp,
          (sobolevEmb_memLp hexp B₂ u₂).coeFn_toLp,
          ae_restrict_of_ae hadd_ae] with x h1 h2 h3 h4 h5
        simp only [h1, h2, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext
        have hsmul_ae : (TauCeti.D1p0.sobolevEmbeddingL hexp (c • u) : Rn N → ℝ) =ᵐ[volume]
            c • (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) := by
          rw [map_smul]
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.coeFn_smul c (TauCeti.D1p0.sobolevEmbeddingL hexp u)
        filter_upwards [(sobolevEmb_memLp hexp B₂ (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((sobolevEmb_memLp hexp B₂ u).toLp _),
          (sobolevEmb_memLp hexp B₂ u).coeFn_toLp,
          ae_restrict_of_ae hsmul_ae] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, h3, h4, Pi.smul_apply] }
    ((volume.restrict (B₂ : Set (Rn N)) Set.univ ^
        (1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal)).toReal *
      ‖TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N)
        (p := ENNReal.ofReal p) hexp‖)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
      have hfin_pow : volume.restrict (B₂ : Set (Rn N)) Set.univ ^
          (1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal) ≠ ∞ := by
        refine ENNReal.rpow_ne_top_of_nonneg ?_
          (measure_ne_top (volume.restrict (B₂ : Set (Rn N))) Set.univ)
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp_pos.ne' ENNReal.ofReal_ne_top)
          (ENNReal.toReal_mono hpstar hp_le_pstar)
      have hmem_vol : MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) pstar volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)
      have heLp : eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
            (ENNReal.ofReal p) (volume.restrict (B₂ : Set (Rn N))) ≤
          eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
            pstar (volume.restrict (B₂ : Set (Rn N))) *
            volume.restrict (B₂ : Set (Rn N)) Set.univ ^
              (1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le_pstar
          (hmem_vol.restrict (B₂ : Set (Rn N))).aestronglyMeasurable
      have hres_le : eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
            pstar (volume.restrict (B₂ : Set (Rn N))) ≤
          eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) pstar volume :=
        eLpNorm_restrict_le _ _ _ _
      have hemb_norm : (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
            pstar volume).toReal = ‖TauCeti.D1p0.sobolevEmbeddingL hexp u‖ := by
        rw [Lp.norm_def]; simp only [Opens.coe_top, Measure.restrict_univ]
      rw [Lp.norm_def, eLpNorm_congr_ae (sobolevEmb_memLp hexp B₂ u).coeFn_toLp]
      calc (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
              (ENNReal.ofReal p) (volume.restrict (B₂ : Set (Rn N)))).toReal
          ≤ (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) pstar volume *
              volume.restrict (B₂ : Set (Rn N)) Set.univ ^
                (1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hmem_vol.eLpNorm_lt_top.ne hfin_pow)
              (heLp.trans (mul_le_mul' hres_le le_rfl))
        _ = ‖TauCeti.D1p0.sobolevEmbeddingL hexp u‖ *
              (volume.restrict (B₂ : Set (Rn N)) Set.univ ^
                (1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal)).toReal := by
            rw [ENNReal.toReal_mul, hemb_norm]
        _ ≤ (‖TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N)
                (p := ENNReal.ofReal p) hexp‖ * ‖u‖) *
              (volume.restrict (B₂ : Set (Rn N)) Set.univ ^
                (1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal)).toReal :=
            mul_le_mul_of_nonneg_right
              ((TauCeti.D1p0.sobolevEmbeddingL hexp).le_opNorm u) ENNReal.toReal_nonneg
        _ = ((volume.restrict (B₂ : Set (Rn N)) Set.univ ^
                (1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal)).toReal *
              ‖TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N)
                (p := ENNReal.ofReal p) hexp‖) * ‖u‖ := by ring)

private lemma ballValRestrictCLM_ae
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (B₂ : Opens (Rn N)) [IsFiniteMeasure (volume.restrict (B₂ : Set (Rn N)))]
    (u : D1p0Top N p) :
    (ballValRestrictCLM hp1 hpstar hexp B₂ u : Rn N → ℝ) =ᵐ[volume.restrict (B₂ : Set (Rn N))]
      (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) := by
  simpa only [ballValRestrictCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    using (sobolevEmb_memLp hexp B₂ u).coeFn_toLp

private def ballGradRestrictCLM {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (B₂ : Opens (Rn N)) :
    D1p0Top N p →L[ℝ] Lp (Rn N) (ENNReal.ofReal p) (volume.restrict (B₂ : Set (Rn N))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((gradLp_memLp u).restrict (B₂ : Set (Rn N))).toLp
        ((u : GradLp N p) : Rn N → Rn N)
      map_add' := fun u₁ u₂ ↦ by
        ext
        have hadd_ae := Lp.coeFn_add (u₁ : GradLp N p) (u₂ : GradLp N p)
        simp only [Opens.coe_top, Measure.restrict_univ] at hadd_ae
        filter_upwards [MemLp.coeFn_toLp ((gradLp_memLp (u₁ + u₂)).restrict (B₂ : Set (Rn N))),
          Lp.coeFn_add (((gradLp_memLp u₁).restrict (B₂ : Set (Rn N))).toLp _)
            (((gradLp_memLp u₂).restrict (B₂ : Set (Rn N))).toLp _),
          MemLp.coeFn_toLp ((gradLp_memLp u₁).restrict (B₂ : Set (Rn N))),
          MemLp.coeFn_toLp ((gradLp_memLp u₂).restrict (B₂ : Set (Rn N))),
          ae_restrict_of_ae hadd_ae] with x h1 h2 h3 h4 h5
        have hsum : ((u₁ + u₂ : D1p0Top N p) : GradLp N p) =
            (u₁ : GradLp N p) + (u₂ : GradLp N p) := rfl
        simp only [h1, h2, h3, h4, Pi.add_apply]
        rw [hsum, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext
        have hsmul_ae := Lp.coeFn_smul c (u : GradLp N p)
        simp only [Opens.coe_top, Measure.restrict_univ] at hsmul_ae
        filter_upwards [MemLp.coeFn_toLp ((gradLp_memLp (c • u)).restrict (B₂ : Set (Rn N))),
          Lp.coeFn_smul c (((gradLp_memLp u).restrict (B₂ : Set (Rn N))).toLp _),
          MemLp.coeFn_toLp ((gradLp_memLp u).restrict (B₂ : Set (Rn N))),
          ae_restrict_of_ae hsmul_ae] with x h1 h2 h3 h4
        have hsmul : ((c • u : D1p0Top N p) : GradLp N p) = c • (u : GradLp N p) := rfl
        simp only [RingHom.id_apply, h1, h2, h3, Pi.smul_apply]
        rw [hsmul, h4, Pi.smul_apply] }
    1
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← gradLp_norm_eq u, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp ((gradLp_memLp u).restrict (B₂ : Set (Rn N))))]
      exact ENNReal.toReal_mono (gradLp_memLp u).eLpNorm_lt_top.ne
        (eLpNorm_restrict_le _ _ _ _))

private lemma ballGradRestrictCLM_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (B₂ : Opens (Rn N)) (u : D1p0Top N p) :
    (ballGradRestrictCLM B₂ u : Rn N → Rn N) =ᵐ[volume.restrict (B₂ : Set (Rn N))]
      ((u : GradLp N p) : Rn N → Rn N) := by
  simpa only [ballGradRestrictCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    using MemLp.coeFn_toLp ((gradLp_memLp u).restrict (B₂ : Set (Rn N)))

private lemma w1p_value_add {B₂ : Opens (Rn N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p volume B₂ p) :
    TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v := by
  simp only [← TauCeti.W1p.valueL_apply, map_add]

private lemma w1p_value_smul {B₂ : Opens (Rn N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (u : TauCeti.W1p volume B₂ p) :
    TauCeti.W1p.value (c • u) = c • TauCeti.W1p.value u := by
  simp only [← TauCeti.W1p.valueL_apply, map_smul]

private lemma w1p_gradient_smul {B₂ : Opens (Rn N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (u : TauCeti.W1p volume B₂ p) :
    TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
  simp only [← TauCeti.W1p.gradientL_apply, map_smul]

private def w1pPairCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B₂ : Opens (Rn N)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (V_op : X →L[ℝ] Lp ℝ q (volume.restrict (B₂ : Set (Rn N))))
    (G_op : X →L[ℝ] Lp (Rn N) q (volume.restrict (B₂ : Set (Rn N))))
    (hweak : ∀ u : X, HasWeakFDerivOn volume B₂ (V_op u) (fun x ↦ innerSL ℝ (G_op u x))) :
    X →L[ℝ] TauCeti.W1p volume B₂ q :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.W1p.mk (V_op u) (G_op u) (hweak u)
      map_add' := fun u₁ u₂ ↦ by
        apply TauCeti.W1p.ext
        · rw [TauCeti.W1p.value_mk, w1p_value_add, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk]
          exact map_add V_op u₁ u₂
        · rw [TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_add,
            TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_mk]
          exact map_add G_op u₁ u₂
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext
        · rw [RingHom.id_apply, TauCeti.W1p.value_mk, w1p_value_smul, TauCeti.W1p.value_mk]
          exact map_smul V_op c u
        · rw [RingHom.id_apply, TauCeti.W1p.gradient_mk, w1p_gradient_smul, TauCeti.W1p.gradient_mk]
          exact map_smul G_op c u }
    (‖V_op‖ + ‖G_op‖)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖TauCeti.W1p.mk (V_op u) (G_op u) (hweak u)‖
          ≤ ‖TauCeti.W1p.value (TauCeti.W1p.mk (V_op u) (G_op u) (hweak u))‖ +
            ‖TauCeti.W1p.gradient (TauCeti.W1p.mk (V_op u) (G_op u) (hweak u))‖ :=
            TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
        _ = ‖V_op u‖ + ‖G_op u‖ := by rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
        _ ≤ ‖V_op‖ * ‖u‖ + ‖G_op‖ * ‖u‖ := add_le_add (V_op.le_opNorm u) (G_op.le_opNorm u)
        _ = (‖V_op‖ + ‖G_op‖) * ‖u‖ := by ring)

private def ballW1pLiftCLM
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (B₂ : Opens (Rn N)) [IsFiniteMeasure (volume.restrict (B₂ : Set (Rn N)))] :
    D1p0Top N p →L[ℝ] TauCeti.W1p volume B₂ (ENNReal.ofReal p) :=
  w1pPairCLM (ballValRestrictCLM hp1 hpstar hexp B₂) (ballGradRestrictCLM (N := N) (p := p) B₂)
    fun u ↦ by
      have hgrad_ae :
          (fun x ↦ innerSL ℝ (ballGradRestrictCLM (N := N) (p := p) B₂ u x)) =ᵐ[
            volume.restrict (B₂ : Set (Rn N))]
          (fun x ↦ innerSL ℝ (((u : GradLp N p) : Rn N → Rn N) x)) := by
        filter_upwards [ballGradRestrictCLM_ae B₂ u] with x hx
        rw [hx]
      exact (((TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u).mono
        (le_top : B₂ ≤ ⊤)).congr_ae
        (ballValRestrictCLM_ae hp1 hpstar hexp B₂ u).symm).congr_ae_deriv
        hgrad_ae.symm

private lemma exists_ball_compact_value_op
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (r : ℝ) :
    ∃ K : D1p0Top N p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : Rn N) r)),
      IsCompactOperator K ∧
      ∀ u : D1p0Top N p, (K u : Rn N → ℝ) =ᵐ[volume.restrict (Metric.ball 0 r)]
        (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) := by
  let B₁ : Opens (Rn N) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  let B₂ : Opens (Rn N) := ⟨Metric.ball 0 (r + 1), Metric.isOpen_ball⟩
  have hB₁c : IsCompact (closure (B₁ : Set (Rn N))) :=
    (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hB₁₂ : closure (B₁ : Set (Rn N)) ⊆ (B₂ : Set _) :=
    closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hB₁_le_B₂ : B₁ ≤ B₂ := subset_closure.trans hB₁₂
  have : IsFiniteMeasure (volume.restrict (B₂ : Set (Rn N))) :=
    isFiniteMeasure_restrict.2 ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall 0 (r + 1)).measure_lt_top).ne
  let J := ballW1pLiftCLM hp1 hpstar hexp B₂
  let R_op : TauCeti.W1p volume B₂ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume.restrict (B₁ : Set (Rn N))) :=
    (TauCeti.W1p.valueL (mu := volume) (Omega := B₁) (p := ENNReal.ofReal p)).comp
      (TauCeti.W1p.restrictL hB₁_le_B₂)
  refine ⟨R_op.comp J, (TauCeti.W1p.isCompactOperator_valueL_restrictL hB₁c hB₁₂).comp_clm J,
    fun u ↦ ?_⟩
  filter_upwards [TauCeti.W1p.value_restrictL_ae (mu := volume) (p := ENNReal.ofReal p)
        hB₁_le_B₂ (J u),
      ae_restrict_of_ae_restrict_of_subset hB₁_le_B₂ (ballValRestrictCLM_ae hp1 hpstar hexp B₂ u)]
    with x h1 h2
  dsimp only [R_op, ContinuousLinearMap.comp_apply]
  rw [TauCeti.W1p.valueL_apply, h1]
  dsimp only [J, ballW1pLiftCLM, w1pPairCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.W1p.value_mk, h2]

private lemma exists_weak_ae_subseq_d1p0
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    {uSeq : ℕ → D1p0Top N p} {M : ℝ} (_hM : 0 ≤ M) (hbdd : ∀ n, ‖uSeq n‖ ≤ M) :
    ∃ (u : D1p0Top N p) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (D1p0Top N p) (uSeq (ψ j))) atTop
        (𝓝 (toWeakSpace ℝ (D1p0Top N p) u)) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) :
        Rn N → ℝ) x) atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)) := by
  have hpE_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp1)).mpr hp1
  have hu_bdd : Bornology.IsBounded (Set.range uSeq) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  obtain ⟨u, φ₁, hφ₁, hweak₁⟩ :=
    TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace hpE_gt1 ENNReal.ofReal_ne_top hu_bdd
  let P : ℕ → (ℕ → ℕ) → Prop := fun k η ↦
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Rn N) ((k : ℝ) + 1)),
      Tendsto (fun j ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (φ₁ (η j))) : Rn N → ℝ) x)
        atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x))
  have hstep : ∀ k (ψ : ℕ → ℕ), StrictMono ψ → ∃ η : ℕ → ℕ, StrictMono η ∧ P k (ψ ∘ η) := by
    intro k ψ hψ
    obtain ⟨K, hK_comp, hK_ae⟩ :=
      exists_ball_compact_value_op hp1 hpstar hexp ((k : ℝ) + 1)
    obtain ⟨L, -, η₁, hη₁, hL_tend⟩ :=
      (hK_comp.isCompact_closure_image_of_bounded isBounded_closedBall).tendsto_subseq
        (x := fun j ↦ K (uSeq (φ₁ (ψ j))))
        (fun j ↦ subset_closure ⟨uSeq (φ₁ (ψ j)), mem_closedBall_zero_iff.mpr (hbdd _), rfl⟩)
    have hweak_sub : Tendsto (fun j ↦ toWeakSpace ℝ (D1p0Top N p) (uSeq (φ₁ (ψ (η₁ j)))))
        atTop (𝓝 (toWeakSpace ℝ (D1p0Top N p) u)) :=
      hweak₁.comp (hψ.comp hη₁).tendsto_atTop
    have hL_eq : L = K u := by
      by_contra hne
      obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
      have h1 := (f.continuous.tendsto L).comp hL_tend
      have h2 :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ _).flip (f.comp K)).continuousAt.tendsto).comp
          hweak_sub
      exact hf (tendsto_nhds_unique h1 h2)
    rw [hL_eq] at hL_tend
    obtain ⟨η₂, hη₂, hae_K⟩ := (tendstoInMeasure_of_tendsto_Lp hL_tend).exists_seq_tendsto_ae
    refine ⟨η₁ ∘ η₂, hη₁.comp hη₂, ?_⟩
    filter_upwards [hae_K, hK_ae u,
      ae_all_iff.mpr fun j ↦ hK_ae (uSeq (φ₁ (ψ (η₁ (η₂ j)))))] with x hx hKu hKj
    have hx' := hx.congr fun j ↦ hKj j
    rwa [hKu] at hx'
  obtain ⟨φ₂, hφ₂, hP_all⟩ := exists_diag_subseq hstep
    (fun _ _ _ _ hη hP ↦ hP.mono fun _ hx ↦ hx.comp hη.tendsto_atTop)
    (fun k _ _ hP ↦ hP.mono fun _ hx ↦ (tendsto_add_atTop_iff_nat k).mp hx)
  refine ⟨u, φ₁ ∘ φ₂, hφ₁.comp hφ₂, hweak₁.comp hφ₂.tendsto_atTop, ?_⟩
  have hball_ae : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Rn N) ((k : ℝ) + 1) →
      Tendsto (fun j ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (φ₁ (φ₂ j))) : Rn N → ℝ) x)
        atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)) :=
    fun k ↦ (ae_restrict_iff' measurableSet_ball).mp (hP_all k)
  filter_upwards [ae_all_iff.mpr hball_ae] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact hx k (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))

private lemma pointwise_sub_rpow_le_of_isPStructure
    {p C₁ C₂ : ℝ} (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAp : IsPStructure p C₁ C₂ A) :
    ∀ᵐ x ∂volume, ∀ (s₁ s₂ : ℝ) (ξ : Rn N),
      ‖A x s₁ ξ - A x s₂ ξ‖ ^ (p / (p - 1)) ≤ (2 * C₂) ^ (p / (p - 1)) * ‖ξ‖ ^ p := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp1) hp_sub
  filter_upwards [hAp.2.2.2] with x hx s₁ s₂ ξ
  have hsub : ‖A x s₁ ξ - A x s₂ ξ‖ ≤ (2 * C₂) * ‖ξ‖ ^ (p - 1) := by
    calc ‖A x s₁ ξ - A x s₂ ξ‖ ≤ ‖A x s₁ ξ‖ + ‖A x s₂ ξ‖ := norm_sub_le _ _
      _ ≤ C₂ * ‖ξ‖ ^ (p - 1) + C₂ * ‖ξ‖ ^ (p - 1) := add_le_add (hx s₁ ξ).2 (hx s₂ ξ).2
      _ = (2 * C₂) * ‖ξ‖ ^ (p - 1) := by ring
  calc ‖A x s₁ ξ - A x s₂ ξ‖ ^ (p / (p - 1))
      ≤ ((2 * C₂) * ‖ξ‖ ^ (p - 1)) ^ (p / (p - 1)) :=
        Real.rpow_le_rpow (norm_nonneg _) hsub hq0.le
    _ = (2 * C₂) ^ (p / (p - 1)) * (‖ξ‖ ^ (p - 1)) ^ (p / (p - 1)) :=
        Real.mul_rpow (mul_nonneg zero_le_two hAp.2.1.le) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (2 * C₂) ^ (p / (p - 1)) * ‖ξ‖ ^ p := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_sub.ne']

private lemma holderConj_fact_of_one_lt {p : ℝ} (hp1 : 1 < p) :
    Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) ∧
      (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
  ⟨⟨ENNReal.one_le_ofReal.mpr ((one_le_div (sub_pos.mpr hp1)).mpr (by linarith))⟩,
    holderConjugate_ennreal_ofReal_local hp1⟩

private lemma abs_integral_inner_le_eLpNorm_mul {p : ℝ} (hp1 : 1 < p)
    {f g : Rn N → Rn N}
    (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂volume| ≤
      (eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume).toReal *
        (eLpNorm g (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨_, hconj⟩ := holderConj_fact_of_one_lt hp1
  have h_abs : Integrable (fun x ↦ |⟪f x, g x⟫_ℝ|) volume :=
    (hf.continuousLinearMap_comp (innerSL ℝ) |>.integrable_apply hg).abs
  have h_prod : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) volume := hf.norm.integrable_mul hg.norm
  have h_enorm : ‖∫ x, ‖f x‖ • ‖g x‖ ∂volume‖ₑ ≤
      eLpNorm (fun x ↦ ‖f x‖) (ENNReal.ofReal (p / (p - 1))) volume *
        eLpNorm (fun x ↦ ‖g x‖) (ENNReal.ofReal p) volume :=
    TauCeti.enorm_integral_smul_le
  rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable] at h_enorm
  simp only [smul_eq_mul] at h_enorm
  rw [← ofReal_norm,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    at h_enorm
  have h_toReal : ∫ x, ‖f x‖ * ‖g x‖ ∂volume ≤
      (eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume).toReal *
        (eLpNorm g (ENNReal.ofReal p) volume).toReal := by
    rw [← ENNReal.toReal_ofReal
          (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) h_enorm
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae h_abs h_prod (Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)).trans
      h_toReal)

private lemma tendsto_eLpNorm_comp_of_ae
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    {uSeq : ℕ → D1p0Top N p} {u : D1p0Top N p}
    (hae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) :
      Rn N → ℝ) x) atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)))
    (v : D1p0Top N p) :
    Tendsto (fun j ↦ (eLpNorm (fun x ↦
      A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x) ((v : GradLp N p) x) -
      A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((v : GradLp N p) x))
      (ENNReal.ofReal (p / (p - 1))) volume).toReal) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  have hB_memLp := memLp_comp_d1p0 hAc hAp hexp u v
  have hBj_memLp : ∀ j, MemLp (fun x ↦
      A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x) ((v : GradLp N p) x))
      (ENNReal.ofReal (p / (p - 1))) volume :=
    fun j ↦ memLp_comp_d1p0 hAc hAp hexp (uSeq j) v
  have hdom :
      Integrable (fun x ↦ (2 * C₂) ^ (p / (p - 1)) * ‖((v : GradLp N p) x)‖ ^ p) volume := by
    have hi := (gradLp_memLp v).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    exact hi.const_mul _
  have hint_tend : Tendsto (fun j ↦ ∫ x,
      ‖A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x) ((v : GradLp N p) x) -
        A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((v : GradLp N p) x)‖ ^
        (p / (p - 1)) ∂volume) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun j x ↦
        ‖A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x) ((v : GradLp N p) x) -
          A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((v : GradLp N p) x)‖ ^
          (p / (p - 1)))
      (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ (2 * C₂) ^ (p / (p - 1)) * ‖((v : GradLp N p) x)‖ ^ p)
      (fun j ↦ (((hBj_memLp j).aestronglyMeasurable.sub
        hB_memLp.aestronglyMeasurable).norm.aemeasurable.pow_const _).aestronglyMeasurable)
      hdom
      (fun j ↦ by
        filter_upwards [pointwise_sub_rpow_le_of_isPStructure hp1 hAp] with x hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hx _ _ _)
      (by
        filter_upwards [hAc.2, hae] with x hcont hux
        have hprod := hux.prodMk (tendsto_const_nhds (x := ((v : GradLp N p) x)))
        rw [← nhds_prod_eq] at hprod
        have hsub_tend : Tendsto (fun j ↦
            A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x)
              ((v : GradLp N p) x) -
            A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
              ((v : GradLp N p) x))
            atTop (𝓝 0) := by
          have h1 := ((hcont.tendsto _).comp hprod).sub_const
            (A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((v : GradLp N p) x))
          simpa only [Function.comp_apply, sub_self] using h1
        have htnorm : Tendsto (fun j ↦
            ‖A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x)
              ((v : GradLp N p) x) -
            A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
              ((v : GradLp N p) x)‖)
            atTop (𝓝 0) := by
          have h2 := (continuous_norm.tendsto (0 : Rn N)).comp hsub_tend
          rw [norm_zero] at h2
          exact h2
        have htp := ((Real.continuous_rpow_const hq0.le).tendsto 0).comp htnorm
        rwa [Real.zero_rpow hq0.ne'] at htp)
  have hpow :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (p / (p - 1)))).tendsto 0).comp
      hint_tend
  rw [Real.zero_rpow (one_div_ne_zero hq0.ne')] at hpow
  refine hpow.congr fun j ↦ ?_
  have heq := eLpNorm_toReal_rpow_eq_integral hq0 ((hBj_memLp j).sub hB_memLp)
  dsimp only [Function.comp_apply]
  change (∫ x, ‖((fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x)
        ((v : GradLp N p) x)) -
      fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x)) x‖ ^ (p / (p - 1)) ∂volume) ^ (1 / (p / (p - 1))) =
    (eLpNorm ((fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x)
        ((v : GradLp N p) x)) -
      fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x)) (ENNReal.ofReal (p / (p - 1))) volume).toReal
  rw [← heq, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma tendsto_integral_inner_fixed_grad_of_ae
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    {uSeq : ℕ → D1p0Top N p} {u : D1p0Top N p} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ j, ‖uSeq j‖ ≤ M)
    (hweak : Tendsto (fun j ↦ toWeakSpace ℝ (D1p0Top N p) (uSeq j)) atTop
      (𝓝 (toWeakSpace ℝ (D1p0Top N p) u)))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) :
      Rn N → ℝ) x) atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)))
    (v : D1p0Top N p) :
    Tendsto (fun j ↦ ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((u : GradLp N p) x)⟫_ℝ ∂volume)) := by
  let _ := hpstar
  obtain ⟨_, hconj⟩ := holderConj_fact_of_one_lt hp1
  let B : Rn N → Rn N := fun x ↦
    A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((v : GradLp N p) x)
  let Bj : ℕ → Rn N → Rn N := fun j x ↦
    A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq j) : Rn N → ℝ) x) ((v : GradLp N p) x)
  have hB_memLp := memLp_comp_d1p0 hAc hAp hexp u v
  have hBj_memLp : ∀ j, MemLp (Bj j) (ENNReal.ofReal (p / (p - 1))) volume :=
    fun j ↦ memLp_comp_d1p0 hAc hAp hexp (uSeq j) v
  have hB_tail := tendsto_eLpNorm_comp_of_ae hp1 hAc hAp hexp hae v
  have hB_mem_top : MemLp B (ENNReal.ofReal (p / (p - 1))) (volume.restrict (TopRn N)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hB_memLp
  let dualB : StrongDual ℝ (D1p0Top N p) :=
    ((innerSL ℝ (E := Rn N)).lpPairing (volume.restrict (TopRn N))
      (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) (hB_mem_top.toLp B)).comp
      (D1p0Top N p).subtypeL
  have hdualB_apply : ∀ w : D1p0Top N p, dualB w = ∫ x, ⟪B x, ((w : GradLp N p) x)⟫_ℝ ∂volume :=
    fun w ↦ by
      dsimp only [dualB, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      simp only [Opens.coe_top, Measure.restrict_univ]
      have hcoe := hB_mem_top.coeFn_toLp
      simp only [Opens.coe_top, Measure.restrict_univ] at hcoe
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, innerSL_apply_apply]
      rfl
  have hweak_B : Tendsto (fun j ↦ ∫ x, ⟪B x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x, ⟪B x, ((u : GradLp N p) x)⟫_ℝ ∂volume)) := by
    have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ (D1p0Top N p)).flip
      dualB).continuousAt.tendsto).comp hweak
    change Tendsto (fun j ↦ dualB (uSeq j)) atTop (𝓝 (dualB u)) at h1
    simpa only [hdualB_apply] using h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hB_tail (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hweak_B (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  have hu_j_lp := gradLp_memLp (uSeq j)
  have hint_sub : (∫ x, ⟪Bj j x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume) -
      ∫ x, ⟪B x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume =
      ∫ x, ⟪Bj j x - B x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume := by
    have hi1 : Integrable (fun x ↦ ⟪Bj j x, ((uSeq j : GradLp N p) x)⟫_ℝ) volume :=
      (hBj_memLp j).continuousLinearMap_comp (innerSL ℝ) |>.integrable_apply hu_j_lp
    have hi2 : Integrable (fun x ↦ ⟪B x, ((uSeq j : GradLp N p) x)⟫_ℝ) volume :=
      hB_memLp.continuousLinearMap_comp (innerSL ℝ) |>.integrable_apply hu_j_lp
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
  have hB_lt : (eLpNorm (fun x ↦ Bj j x - B x) (ENNReal.ofReal (p / (p - 1))) volume).toReal <
      ε / (2 * (M + 1)) := by
    have h := hN₁ j ((le_max_left N₁ N₂).trans hj)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  have h1_lt : |∫ x, ⟪Bj j x - B x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume| < ε / 2 := by
    have hcs : |∫ x, ⟪Bj j x - B x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume| ≤
        (eLpNorm (fun x ↦ Bj j x - B x) (ENNReal.ofReal (p / (p - 1))) volume).toReal *
          ‖uSeq j‖ := by
      rw [← gradLp_norm_eq (uSeq j)]
      exact abs_integral_inner_le_eLpNorm_mul hp1 ((hBj_memLp j).sub hB_memLp) hu_j_lp
    calc _ ≤ (eLpNorm (fun x ↦ Bj j x - B x) (ENNReal.ofReal (p / (p - 1))) volume).toReal *
            (M + 1) := hcs.trans (mul_le_mul_of_nonneg_left (by linarith [hbdd j])
              ENNReal.toReal_nonneg)
      _ < (ε / (2 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right hB_lt (by positivity)
      _ = ε / 2 := by field_simp
  have h2_lt : |(∫ x, ⟪B x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume) -
      ∫ x, ⟪B x, ((u : GradLp N p) x)⟫_ℝ ∂volume| < ε / 2 := by
    simpa only [Real.dist_eq] using hN₂ j ((le_max_right N₁ N₂).trans hj)
  have hsplit := abs_sub_le (∫ x, ⟪Bj j x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume)
    (∫ x, ⟪B x, ((uSeq j : GradLp N p) x)⟫_ℝ ∂volume)
    (∫ x, ⟪B x, ((u : GradLp N p) x)⟫_ℝ ∂volume)
  rw [hint_sub] at hsplit
  linarith

private lemma eLpNorm_comp_le_of_isPStructure
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (z : D1p0Top N p) :
    (eLpNorm (fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
      ((z : GradLp N p) x)) (ENNReal.ofReal (p / (p - 1))) volume).toReal ≤
      C₂ * ‖z‖ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  have hA_mem := memLp_comp_d1p0 hAc hAp hexp z z
  have hz_lp := gradLp_memLp z
  have hint_le : ∫ x, ‖A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
      ((z : GradLp N p) x)‖ ^ (p / (p - 1)) ∂volume ≤ C₂ ^ (p / (p - 1)) * ‖z‖ ^ p := by
    have hz_norm_pow : ‖z‖ ^ p = ∫ x, ‖((z : GradLp N p) x)‖ ^ p ∂volume := by
      rw [← Submodule.norm_coe, Lp.norm_def (z : GradLp N p)]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        eLpNorm_toReal_rpow_eq_integral hp0 hz_lp
    rw [hz_norm_pow, ← integral_const_mul]
    have hi1 := hA_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    have hi2 := hz_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at hi1
    rw [ENNReal.toReal_ofReal hp0.le] at hi2
    refine integral_mono_ae hi1 (hi2.const_mul _) ?_
    filter_upwards [hAp.2.2.2] with x hx
    calc ‖A x ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
          ((z : GradLp N p) x)‖ ^ (p / (p - 1))
        ≤ (C₂ * ‖((z : GradLp N p) x)‖ ^ (p - 1)) ^ (p / (p - 1)) :=
          Real.rpow_le_rpow (norm_nonneg _)
            (hx ((TauCeti.D1p0.sobolevEmbeddingL hexp z : Rn N → ℝ) x)
              ((z : GradLp N p) x)).2 hq0.le
      _ = C₂ ^ (p / (p - 1)) * ‖((z : GradLp N p) x)‖ ^ p := by
          rw [Real.mul_rpow hAp.2.1.le (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_sub.ne']
  have hpow := Real.rpow_le_rpow (by positivity)
    ((eLpNorm_toReal_rpow_eq_integral hq0 hA_mem) ▸ hint_le) (one_div_nonneg.mpr hq0.le)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hAp.2.1.le _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul hAp.2.1.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
    ← Real.rpow_mul (norm_nonneg _),
    show p * (1 / (p / (p - 1))) = p - 1 by field_simp [hp0.ne', hp_sub.ne']] at hpow
  exact hpow

private lemma tendsto_integral_inner_diag_of_ae
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    {uSub : ℕ → D1p0Top N p} {u : D1p0Top N p}
    (hae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (uSub j) :
      Rn N → ℝ) x) atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)))
    (v : D1p0Top N p) :
    Tendsto (fun j ↦ ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSub j) : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hdom : Integrable (fun x ↦ C₂ * ‖((v : GradLp N p) x)‖ ^ p) volume := by
    have hi := (gradLp_memLp v).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi; exact hi.const_mul C₂
  refine tendsto_integral_of_dominated_convergence _
    (fun j ↦ (integrable_inner_d1p0 hAc hAp hexp (uSub j) v v).aestronglyMeasurable)
    hdom (fun j ↦ ?_) ?_
  · filter_upwards [hAp.2.2.2] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hpow_split : ‖((v : GradLp N p) x)‖ ^ p =
        ‖((v : GradLp N p) x)‖ ^ (p - 1) * ‖((v : GradLp N p) x)‖ := by
      by_cases hv0 : ‖((v : GradLp N p) x)‖ = 0
      · rw [hv0, Real.zero_rpow hp0.ne', mul_zero]
      · rw [← Real.rpow_add_one hv0, sub_add_cancel]
    rw [hpow_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hx ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSub j) : Rn N → ℝ) x) ((v : GradLp N p) x)).2
      (norm_nonneg _)
  · filter_upwards [hAc.2, hae] with x hcont hux
    have hprod := hux.prodMk (tendsto_const_nhds (x := ((v : GradLp N p) x)))
    rw [← nhds_prod_eq] at hprod
    exact ((hcont.tendsto _).comp hprod).inner tendsto_const_nhds

private lemma tendsto_integral_inner_galerkin_subseq
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (F : StrongDual ℝ (D1p0Top N p))
    {w : ℕ → D1p0Top N p} (hw_dense : DenseRange w)
    {S : ℕ → Submodule ℝ (D1p0Top N p)} (hS_mono : Monotone S) (hw_mem_S : ∀ m, w m ∈ S (m + 1))
    {uSeq : ℕ → D1p0Top N p} {M₀ : ℝ} (hM₀_pos : 0 < M₀) (huSeq_norm : ∀ m, ‖uSeq m‖ ≤ M₀)
    (huSeq_eq : ∀ m, ∀ v ∈ S m,
      ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq m) : Rn N → ℝ) x)
        ((uSeq m : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume = F v)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (v : D1p0Top N p) :
    Tendsto (fun j ↦ ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
      ((uSeq (ψ j) : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) atTop (𝓝 (F v)) := by
  obtain ⟨_, hconj⟩ := holderConj_fact_of_one_lt hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_lip : ℝ := C₂ * M₀ ^ (p - 1) + ‖F‖ + 1
  have hClip_pos : 0 < C_lip := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hAp.2.1.le (Real.rpow_nonneg hM₀_pos.le _)) (norm_nonneg F))
    zero_lt_one
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hw_dense v (ε / C_lip) (div_pos hε hClip_pos)
  refine ⟨m + 1, fun j hj ↦ ?_⟩
  have hj_eq : ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
      ((uSeq (ψ j) : GradLp N p) x), ((w m : GradLp N p) x)⟫_ℝ ∂volume = F (w m) :=
    huSeq_eq (ψ j) (w m) (hS_mono (hj.trans (hψ.id_le j)) (hw_mem_S m))
  have hA_j_mem := memLp_comp_d1p0 hAc hAp hexp (uSeq (ψ j)) (uSeq (ψ j))
  have hsub_int : (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
      ((uSeq (ψ j) : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) - F (w m) =
      ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
        ((uSeq (ψ j) : GradLp N p) x), ((v - w m : D1p0Top N p) : GradLp N p) x⟫_ℝ ∂volume := by
    have hi1 : Integrable (fun x ↦ ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) :
        Rn N → ℝ) x) ((uSeq (ψ j) : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ) volume :=
      hA_j_mem.continuousLinearMap_comp (innerSL ℝ) |>.integrable_apply (gradLp_memLp v)
    have hi2 : Integrable (fun x ↦ ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) :
        Rn N → ℝ) x) ((uSeq (ψ j) : GradLp N p) x), ((w m : GradLp N p) x)⟫_ℝ) volume :=
      hA_j_mem.continuousLinearMap_comp (innerSL ℝ) |>.integrable_apply (gradLp_memLp (w m))
    rw [← hj_eq, ← integral_sub hi1 hi2]
    have hsub_ae := Lp.coeFn_sub (v : GradLp N p) (w m : GradLp N p)
    simp only [Opens.coe_top, Measure.restrict_univ] at hsub_ae
    refine integral_congr_ae ?_
    filter_upwards [hsub_ae] with x hx
    change _ = ⟪_, ((v : GradLp N p) - (w m : GradLp N p)) x⟫_ℝ
    rw [hx, Pi.sub_apply, inner_sub_right]
  have hdiff_lp := gradLp_memLp (v - w m)
  have h1_le : |(∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
      ((uSeq (ψ j) : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) - F (w m)| ≤
      C₂ * M₀ ^ (p - 1) * dist v (w m) := by
    rw [hsub_int]
    have hcs : |∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
        ((uSeq (ψ j) : GradLp N p) x), ((v - w m : D1p0Top N p) : GradLp N p) x⟫_ℝ ∂volume| ≤
        (eLpNorm (fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
          ((uSeq (ψ j) : GradLp N p) x)) (ENNReal.ofReal (p / (p - 1))) volume).toReal *
          ‖v - w m‖ := by
      rw [← gradLp_norm_eq (v - w m)]
      exact abs_integral_inner_le_eLpNorm_mul hp1 hA_j_mem hdiff_lp
    have hA_norm_le : (eLpNorm (fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) :
        Rn N → ℝ) x) ((uSeq (ψ j) : GradLp N p) x))
        (ENNReal.ofReal (p / (p - 1))) volume).toReal ≤ C₂ * M₀ ^ (p - 1) :=
      (eLpNorm_comp_le_of_isPStructure hp1 hAc hAp hexp (uSeq (ψ j))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (huSeq_norm (ψ j)) hp_sub.le)
          hAp.2.1.le)
    calc _ ≤ (C₂ * M₀ ^ (p - 1)) * ‖v - w m‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hA_norm_le (norm_nonneg _))
      _ = C₂ * M₀ ^ (p - 1) * dist v (w m) := by rw [dist_eq_norm]
  have h2_le : |F (w m) - F v| ≤ ‖F‖ * dist v (w m) := by
    rw [← map_sub, dist_comm, dist_eq_norm]; exact F.le_opNorm (w m - v)
  rw [Real.dist_eq]
  calc _ ≤ |(∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) : Rn N → ℝ) x)
          ((uSeq (ψ j) : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) - F (w m)| +
          |F (w m) - F v| := abs_sub_le _ _ _
    _ ≤ C₂ * M₀ ^ (p - 1) * dist v (w m) + ‖F‖ * dist v (w m) := add_le_add h1_le h2_le
    _ ≤ C_lip * dist v (w m) := by dsimp only [C_lip]; nlinarith [dist_nonneg (x := v) (y := w m)]
    _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left hm hClip_pos
    _ = ε := mul_div_cancel₀ ε hClip_pos.ne'

private lemma integral_inner_monotone_expand
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAm : IsMonotonePStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (w v : D1p0Top N p) :
    0 ≤ (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume) -
        (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) -
        (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume) +
        (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((v : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) := by
  have hi1 := integrable_inner_d1p0 hAc hAm.1 hexp w w w
  have hi2 := integrable_inner_d1p0 hAc hAm.1 hexp w w v
  have hi3 := integrable_inner_d1p0 hAc hAm.1 hexp w v w
  have hi4 := integrable_inner_d1p0 hAc hAm.1 hexp w v v
  have hint_eq : (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((w : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume) -
      (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((w : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) -
      (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume) +
      (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume) =
      ∫ x, (⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ -
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ -
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ +
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((v : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ) ∂volume := by
    have h12 : Integrable (fun x ↦
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ -
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ) volume := hi1.sub hi2
    have h123 : Integrable (fun x ↦
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ -
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((w : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ -
        ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
          ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ) volume := h12.sub hi3
    rw [← integral_sub hi1 hi2, ← integral_sub h12 hi3, ← integral_add h123 hi4]
  rw [hint_eq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hAm.2] with x hx
  have hsub_eq : ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x) ((w : GradLp N p) x) -
      A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x) ((v : GradLp N p) x),
      ((w : GradLp N p) x) - ((v : GradLp N p) x)⟫_ℝ =
      ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((w : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ -
      ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((w : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ -
      ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ +
      ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp w : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [← hsub_eq]; exact hx _ _ _

/-- Minty–Leray–Lions weak-limit extraction in `D^{1,p}_0(ℝ^N)`: given a Carathéodory monotone
`p`-structure operator `A` and `F ∈ D^{1,p}_0(ℝ^N)^*`, there exists `u ∈ D^{1,p}_0(ℝ^N)`
satisfying `∫ ⟪A(x, u, ∇v), ∇u - ∇v⟫ ≤ F(u - v)` for every `v ∈ D^{1,p}_0(ℝ^N)`. -/
theorem exists_monotone_limit_d1p0
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAm : IsMonotonePStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (F : StrongDual ℝ (TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      (ENNReal.ofReal p))) :
    ∃ u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p),
      ∀ v : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p),
        ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin N) → ℝ) x)
          ((v : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
              Set (EuclideanSpace ℝ (Fin N))))) x),
          ((u : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
              Set (EuclideanSpace ℝ (Fin N))))) x) -
          ((v : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
              Set (EuclideanSpace ℝ (Fin N))))) x)⟫_ℝ ∂volume ≤ F (u - v) := by
  have hAp : IsPStructure p C₁ C₂ A := hAm.1
  have : TopologicalSpace.SeparableSpace (D1p0Top N p) :=
    TauCeti.D1p0.separableSpace ENNReal.ofReal_ne_top
  obtain ⟨w, hw_dense⟩ := TopologicalSpace.exists_dense_seq (D1p0Top N p)
  let S : ℕ → Submodule ℝ (D1p0Top N p) :=
    fun m ↦ Submodule.span ℝ ((Finset.range m : Set ℕ).image w)
  have hS_fin : ∀ m, FiniteDimensional ℝ (S m) := fun m ↦
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range m)).image w)
  have hS_mono : Monotone S := fun _ _ hmn ↦
    Submodule.span_mono (Set.image_mono (Finset.range_mono hmn))
  have hw_mem_S : ∀ m, w m ∈ S (m + 1) := fun m ↦
    Submodule.subset_span ⟨m, Finset.mem_coe.mpr (Finset.self_mem_range_succ m), rfl⟩
  set M₀ : ℝ := (‖F‖ / C₁) ^ (1 / (p - 1)) + 1
  have hM₀_pos : 0 < M₀ := add_pos_of_nonneg_of_pos
    (Real.rpow_nonneg (div_nonneg (norm_nonneg F) hAp.1.le) _) zero_lt_one
  choose uSeq huSeq_mem huSeq_norm huSeq_eq using
    fun m ↦ exists_galerkin_sol_subspace hp1 hAc hAp hpstar hexp F (S m)
  obtain ⟨u, ψ, hψ, hweak, hae⟩ :=
    exists_weak_ae_subseq_d1p0 hp1 hpstar hexp hM₀_pos.le huSeq_norm
  have henergy : Tendsto (fun j ↦ ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (ψ j)) :
        Rn N → ℝ) x) ((uSeq (ψ j) : GradLp N p) x), ((uSeq (ψ j) : GradLp N p) x)⟫_ℝ ∂volume)
      atTop (𝓝 (F u)) := by
    have hF_tend : Tendsto (fun j ↦ F (uSeq (ψ j))) atTop (𝓝 (F u)) := by
      have h1 :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ _).flip F).continuousAt.tendsto).comp
          hweak
      change Tendsto (fun j ↦ F (uSeq (ψ j))) atTop (𝓝 (F u)) at h1
      exact h1
    exact hF_tend.congr fun j ↦ (huSeq_eq (ψ j) (uSeq (ψ j)) (huSeq_mem (ψ j))).symm
  refine ⟨u, fun v ↦ ?_⟩
  have hweak_v := tendsto_integral_inner_galerkin_subseq hp1 hAc hAp hexp F hw_dense
    hS_mono hw_mem_S hM₀_pos huSeq_norm huSeq_eq hψ v
  have hterm3 := tendsto_integral_inner_fixed_grad_of_ae hp1 hAc hAp hpstar hexp hM₀_pos.le
    (fun j ↦ huSeq_norm (ψ j)) hweak hae v
  have hterm4 := tendsto_integral_inner_diag_of_ae hp1 hAc hAp hexp hae v
  have hlim_nonneg := ge_of_tendsto (((henergy.sub hweak_v).sub hterm3).add hterm4)
    (Eventually.of_forall fun j ↦ integral_inner_monotone_expand hAc hAm hexp (uSeq (ψ j)) v)
  have hlim_split : (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((u : GradLp N p) x) - ((v : GradLp N p) x)⟫_ℝ ∂volume) =
      (∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((u : GradLp N p) x)⟫_ℝ ∂volume) -
      ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume := by
    rw [← integral_sub (integrable_inner_d1p0 hAc hAp hexp u v u)
      (integrable_inner_d1p0 hAc hAp hexp u v v)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_right _ _ _)
  rw [map_sub, hlim_split]
  linarith

end MonotoneLimit

end PDE
