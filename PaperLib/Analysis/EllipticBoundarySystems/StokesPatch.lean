/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesCommutator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unified Chart-Localized Step-j Stokes Regularity Lift

This module combines the sheared cutoff commutators from `StokesCommutator` with
`stokes_halfSpace_higher_regularity` and `chartPullbackWkpL` into the unified step-`j`
regularity lift `stokes_chart_step_lift`, covering interior, Dirichlet, and Neumann patches.
-/

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti BigOperators NNReal ENorm
open scoped ContDiff InnerProductSpace Gradient NNReal ENNReal

namespace TauCeti.PDE

public section

/-! ### Section 2: Unified chart-localized step-`j` Stokes regularity lift -/

section ChartStepLift

variable {d : ℕ}

private theorem nontrivial_euclideanSpace_sub_one (hd : 2 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) := by
  have hpos : 0 < d - 1 := by omega
  refine ⟨⟨0, EuclideanSpace.single ⟨0, hpos⟩ 1, ?_⟩⟩
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d - 1)) => v ⟨0, hpos⟩) h
  simp at h0

private theorem value_unrotVec_wkp_ae {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (w₀ : Wkp volume U 2 m) (w' : Fin (d - 1) → Wkp volume U 2 m) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      Wkp.value m (unrotVec g w₀ w' i) x =
        chartFrame g none i * Wkp.value m w₀ x +
          ∑ j : Fin (d - 1), chartFrame g (some j) i * Wkp.value m (w' j) x := by
  have hval : Wkp.value m (unrotVec g w₀ w' i) =
      (chartFrame g none i) • Wkp.value m w₀ +
        ∑ j : Fin (d - 1), (chartFrame g (some j) i) • Wkp.value m (w' j) := by
    rw [unrotVec_apply, ← Wkp.valueL_apply, map_add, map_smul, map_sum]
    simp only [map_smul, Wkp.valueL_apply]
  rw [hval]
  have hsum := Lp.coeFn_finsetSum Finset.univ (fun j : Fin (d - 1) =>
    (chartFrame g (some j) i) • Wkp.value m (w' j))
  have hsm_all := ae_all_iff.2 fun j : Fin (d - 1) =>
    Lp.coeFn_smul (chartFrame g (some j) i) (Wkp.value m (w' j))
  filter_upwards [Lp.coeFn_add ((chartFrame g none i) • Wkp.value m w₀)
      (∑ j : Fin (d - 1), (chartFrame g (some j) i) • Wkp.value m (w' j)),
    Lp.coeFn_smul (chartFrame g none i) (Wkp.value m w₀),
    hsum, hsm_all] with x hadd hsm0 hs hsj
  rw [hadd, Pi.add_apply, hsm0, Pi.smul_apply, smul_eq_mul, hs, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsj j, Pi.smul_apply, smul_eq_mul]

private theorem integral_wkp_add_smul_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {j : ℕ} {ν : ℝ}
    (a b c : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 j)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ z in (normalHalfSpace (E := E) 0 : Set _),
        Wkp.value j (a + ν • b + c) z * W1p.value w z =
      (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j a z * W1p.value w z) +
      ν * (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j b z * W1p.value w z) +
      (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j c z * W1p.value w z) := by
  have hlp : Wkp.value j (a + ν • b + c) =
      Wkp.value j a + ν • Wkp.value j b + Wkp.value j c := by
    simp only [← Wkp.valueL_apply, map_add, map_smul]
  have hi1 : Integrable (fun z => Wkp.value j a z * W1p.value w z)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) := by
    simpa only [Pi.mul_def] using (Lp.memLp (Wkp.value j a)).integrable_mul (Lp.memLp (W1p.value w))
  have hi2 : Integrable (fun z => ν * (Wkp.value j b z * W1p.value w z))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) := by
    have h : Integrable (fun z => Wkp.value j b z * W1p.value w z)
        (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) := by
      simpa only [Pi.mul_def] using
        (Lp.memLp (Wkp.value j b)).integrable_mul (Lp.memLp (W1p.value w))
    exact h.const_mul ν
  have hi3 : Integrable (fun z => Wkp.value j c z * W1p.value w z)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) := by
    simpa only [Pi.mul_def] using (Lp.memLp (Wkp.value j c)).integrable_mul (Lp.memLp (W1p.value w))
  have hi12 : Integrable
      (fun z => Wkp.value j a z * W1p.value w z + ν * (Wkp.value j b z * W1p.value w z))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) :=
    hi1.add hi2
  have hae : ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0 : Set _),
      Wkp.value j (a + ν • b + c) z * W1p.value w z =
        (Wkp.value j a z * W1p.value w z + ν * (Wkp.value j b z * W1p.value w z)) +
          Wkp.value j c z * W1p.value w z := by
    rw [hlp]
    filter_upwards [Lp.coeFn_add (Wkp.value j a + ν • Wkp.value j b) (Wkp.value j c),
      Lp.coeFn_add (Wkp.value j a) (ν • Wkp.value j b),
      Lp.coeFn_smul ν (Wkp.value j b)] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]

private theorem integral_halfSpaceTrace_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {j : ℕ} {ν : ℝ}
    (a b : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (j + 1))
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (a + ν • b)) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y =
      (∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j a) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) +
      ν * (∫ y : E,
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j b) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) := by
  let tr := W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
  let ta : Lp ℝ 2 (volume : Measure E) := tr (Wkp.firstOrder j a)
  let tb : Lp ℝ 2 (volume : Measure E) := tr (Wkp.firstOrder j b)
  let tw : Lp ℝ 2 (volume : Measure E) := tr w
  let fo := Wkp.firstOrderL (mu := (volume : Measure (WithLp 2 (ℝ × E))))
    (Omega := normalHalfSpace (E := E) 0) (p := 2) j
  have hfo : Wkp.firstOrder j (a + ν • b) = Wkp.firstOrder j a + ν • Wkp.firstOrder j b :=
    (Wkp.firstOrderL_apply j (a + ν • b)).symm.trans <|
      (fo.map_add a (ν • b)).trans <|
        congrArg₂ (· + ·) (Wkp.firstOrderL_apply j a)
          ((fo.map_smul ν b).trans (congrArg (ν • ·) (Wkp.firstOrderL_apply j b)))
  have hlp : tr (Wkp.firstOrder j (a + ν • b)) = ta + ν • tb :=
    (congrArg tr hfo).trans ((tr.map_add _ _).trans (congrArg (ta + ·) (tr.map_smul ν _)))
  have hi1 : Integrable (fun y : E => ta y * tw y) := by
    simpa only [Pi.mul_def] using (Lp.memLp ta).integrable_mul (Lp.memLp tw)
  have hi2 : Integrable (fun y : E => ν * (tb y * tw y)) := by
    have h : Integrable (fun y : E => tb y * tw y) := by
      simpa only [Pi.mul_def] using (Lp.memLp tb).integrable_mul (Lp.memLp tw)
    exact h.const_mul ν
  have hae : ∀ᵐ y : E, tr (Wkp.firstOrder j (a + ν • b)) y * tw y =
      ta y * tw y + ν * (tb y * tw y) := by
    rw [hlp]
    filter_upwards [Lp.coeFn_add ta (ν • tb), Lp.coeFn_smul ν tb] with y h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    ring
  change ∫ y, tr (Wkp.firstOrder j (a + ν • b)) y * tw y =
    (∫ y, ta y * tw y) + ν * (∫ y, tb y * tw y)
  rw [integral_congr_ae hae, integral_add hi1 hi2, integral_const_mul]

private theorem measurePreserving_graphFlattening_halfSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ψ_loc : E → ℝ} (hcont : Continuous ψ_loc) :
    MeasurePreserving (graphFlattening ψ_loc hcont)
      (volume.restrict (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  have hmp := (measurePreserving_graphFlattening ψ_loc hcont).restrict_preimage_emb
    (graphFlattening ψ_loc hcont).measurableEmbedding
    (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have hpre : graphFlattening ψ_loc hcont ⁻¹'
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E))) := by
    ext z
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_normalEpigraph, mem_normalHalfSpace,
      graphFlattening_apply, ContinuousMap.coe_mk, WithLp.toLp_fst]
    constructor <;> intro h <;> linarith only [h]
  rwa [hpre] at hmp

private theorem pullback_unrotVec_ae_eq {k j : ℕ} (hjk : j ≤ k)
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hη₁_one_V : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin d))), η₁ x = 1)
    (hVO_sub : V ⊓ Ω ≤ chartEpigraph g_chart hψ_cd.continuous)
    (U_j : SobolevHkVec Ω (j + 1))
    (U_hat0 : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 2))
    (U_hat' : Fin (d - 1) →
      Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 2))
    (hU0_eq : Wkp.firstOrder (j + 1) U_hat0 =
      chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
        (Wkp.firstOrder j (rotCompL g_chart none U_j)))
    (hU'_eq : ∀ i, Wkp.firstOrder (j + 1) (U_hat' i) =
      chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
        (Wkp.firstOrder j (rotCompL g_chart (some i) U_j)))
    (i : Fin d) :
    let pbU := chartPullbackWkpL (by omega : 1 ≤ j + 2) (by omega : j + 2 ≤ k + 2)
      hL_fl hψ_cd hψ_bd hVO_sub
    Wkp.value (j + 2) (unrotVec g_chart (pbU U_hat0) (fun m => pbU (U_hat' m)) i)
      =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
    Wkp.value (j + 1) (U_j i) := by
  intro pbU
  have hmp_fl : MeasurePreserving (graphFlattening ψ_loc hψ_cd.continuous)
      (volume.restrict (normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩ : Set _))
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :=
    measurePreserving_graphFlattening_halfSpace hψ_cd.continuous
  have hmp_g : MeasurePreserving g_chart
      (volume.restrict (chartEpigraph g_chart hψ_cd.continuous : Set _))
      (volume.restrict (normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩ : Set _)) :=
    (coe_chartEpigraph_eq_preimage' hψ_cd.continuous) ▸
      g_chart.measurePreserving.restrict_preimage
        (normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩).isOpen.measurableSet
  have hqmp := (hmp_fl.comp hmp_g).quasiMeasurePreserving
  have hcomp_ae : ∀ α : Option (Fin (d - 1)),
      Wkp.value (j + 2) (pbU (Option.elim α U_hat0 U_hat'))
        =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
      Wkp.value (j + 1) (rotCompL g_chart α U_j) := fun α => by
    have h1 := value_chartPullbackWkpL_ae (by omega : 1 ≤ j + 2) (by omega : j + 2 ≤ k + 2)
      hL_fl hψ_cd hψ_bd hVO_sub (Option.elim α U_hat0 U_hat')
    have h2_H : Wkp.value (j + 2) (Option.elim α U_hat0 U_hat')
        =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
        fun z => (Ω : Set _).indicator
          (fun x => η₁ x * Wkp.value (j + 1) (rotCompL g_chart α U_j) x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) := by
      have hv1 : Wkp.value (j + 2) (Option.elim α U_hat0 U_hat') =
          W1p.value (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
            (Wkp.firstOrder j (rotCompL g_chart α U_j))) := by
        cases α with
        | none =>
          exact (Wkp.value_firstOrder (j + 1) U_hat0).symm.trans (congrArg W1p.value hU0_eq)
        | some m =>
          exact (Wkp.value_firstOrder (j + 1) (U_hat' m)).symm.trans
            (congrArg W1p.value (hU'_eq m))
      rw [hv1]
      filter_upwards [value_chartForwardLocalizeL_ae hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
        hη₁_supp (Wkp.firstOrder j (rotCompL g_chart α U_j))] with z hz
      rw [hz, Wkp.value_firstOrder j (rotCompL g_chart α U_j)]
    have h2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO_sub)
      (hqmp.ae h2_H)
    filter_upwards [h1, h2, ae_restrict_mem (V ⊓ Ω).isOpen.measurableSet] with x hx1 hx2 hxVO
    dsimp only [Function.comp_apply] at hx2
    have hinv : g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm
        (graphFlattening ψ_loc hψ_cd.continuous (g_chart x))) = x := by
      rw [Homeomorph.symm_apply_apply, g_chart.symm_apply_apply]
    rw [hx1, hx2, hinv, indicator_of_mem hxVO.2, hη₁_one_V x hxVO.1, one_mul]
  have hrot_ae : ∀ α : Option (Fin (d - 1)),
      Wkp.value (j + 1) (rotCompL g_chart α U_j)
        =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
      fun x => ∑ m : Fin d, chartFrame g_chart α m * Wkp.value (j + 1) (U_j m) x := fun α => by
    have hlin : Wkp.value (j + 1) (rotCompL g_chart α U_j) =
        ∑ m : Fin d, (chartFrame g_chart α m) • Wkp.value (j + 1) (U_j m) := by
      rw [rotCompL_apply, ← Wkp.valueL_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, Wkp.valueL_apply]
    rw [hlin]
    have hsub : ((V ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      fun _ hx => hx.2
    have hs := ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_finsetSum Finset.univ fun m : Fin d =>
        (chartFrame g_chart α m) • Wkp.value (j + 1) (U_j m))
    have hsm := ae_all_iff.2 fun m : Fin d =>
      ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_smul (chartFrame g_chart α m) (Wkp.value (j + 1) (U_j m)))
    filter_upwards [hs, hsm] with x h1 h2
    rw [h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [h2 m, Pi.smul_apply, smul_eq_mul]
  filter_upwards [value_unrotVec_wkp_ae g_chart (pbU U_hat0) (fun m => pbU (U_hat' m)) i,
    ae_all_iff.2 hcomp_ae, ae_all_iff.2 hrot_ae] with x h1 h2 h3
  have h2_0 : Wkp.value (j + 2) (pbU U_hat0) x = Wkp.value (j + 1) (rotCompL g_chart none U_j) x :=
    h2 none
  rw [h1, h2_0, h3 none]
  have hsum_s : ∑ m : Fin (d - 1), chartFrame g_chart (some m) i *
        Wkp.value (j + 2) (pbU (U_hat' m)) x =
      ∑ m : Fin (d - 1), chartFrame g_chart (some m) i *
        ∑ r : Fin d, chartFrame g_chart (some m) r * Wkp.value (j + 1) (U_j r) x :=
    Finset.sum_congr rfl fun m _ => by
      have h2m : Wkp.value (j + 2) (pbU (U_hat' m)) x =
          Wkp.value (j + 1) (rotCompL g_chart (some m) U_j) x := h2 (some m)
      rw [h2m, h3 (some m)]
  rw [hsum_s]
  have hvec : (unrotVec g_chart (rotCompL g_chart none
        (WithLp.toLp 2 fun r : Fin d => Wkp.value (j + 1) (U_j r) x))
      (fun m => rotCompL g_chart (some m)
        (WithLp.toLp 2 fun r : Fin d => Wkp.value (j + 1) (U_j r) x))) i =
      Wkp.value (j + 1) (U_j i) x := by
    rw [unrotVec_rotCompL]
  simpa only [unrotVec_apply, rotCompL_apply, smul_eq_mul, WithLp.ofLp_toLp] using hvec

private theorem pullback_pressure_ae_eq {k j : ℕ} (hjk : j ≤ k)
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη₁_one_V : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin d))), η₁ x = 1)
    (hVO_sub : V ⊓ Ω ≤ chartEpigraph g_chart hψ_cd.continuous)
    (P_j : Wkp volume Ω 2 j)
    (p_hat : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 j)
    (P_hat : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hp_hat_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value j p_hat z =
        (Ω : Set _).indicator (fun x => η₁ x * Wkp.value j P_j x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)))
    (hP_eq : Wkp.value (j + 1) P_hat = Wkp.value j p_hat) :
    let pbP := chartPullbackWkpL (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k + 2)
      hL_fl hψ_cd hψ_bd hVO_sub
    Wkp.value (j + 1) (pbP P_hat) =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
      Wkp.value j P_j := by
  intro pbP
  have hmp_fl : MeasurePreserving (graphFlattening ψ_loc hψ_cd.continuous)
      (volume.restrict (normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩ : Set _))
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :=
    measurePreserving_graphFlattening_halfSpace hψ_cd.continuous
  have hmp_g : MeasurePreserving g_chart
      (volume.restrict (chartEpigraph g_chart hψ_cd.continuous : Set _))
      (volume.restrict (normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩ : Set _)) :=
    (coe_chartEpigraph_eq_preimage' hψ_cd.continuous) ▸
      g_chart.measurePreserving.restrict_preimage
        (normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩).isOpen.measurableSet
  have hqmp := (hmp_fl.comp hmp_g).quasiMeasurePreserving
  have h1 := value_chartPullbackWkpL_ae (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k + 2)
    hL_fl hψ_cd hψ_bd hVO_sub P_hat
  have h2_H : Wkp.value (j + 1) P_hat
      =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
      fun z => (Ω : Set _).indicator (fun x => η₁ x * Wkp.value j P_j x)
        (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) := by
    rw [hP_eq]
    exact hp_hat_ae
  have h2 := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr hVO_sub) (hqmp.ae h2_H)
  filter_upwards [h1, h2, ae_restrict_mem (V ⊓ Ω).isOpen.measurableSet] with x hx1 hx2 hxVO
  dsimp only [Function.comp_apply] at hx2
  have hinv : g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm
      (graphFlattening ψ_loc hψ_cd.continuous (g_chart x))) = x := by
    rw [Homeomorph.symm_apply_apply, g_chart.symm_apply_apply]
  rw [hx1, hx2, hinv, indicator_of_mem hxVO.2, hη₁_one_V x hxVO.1, one_mul]

private theorem stokes_chart_step_real_bound
    {ν C_hs C_u C_p C_vc C_pc C_div C_f C_rotU C_rot1 C_valP C_unrot C_pbU C_pbP C_fwd1 C_cast1
      nUloc nPloc nUhat nPhat nftot nghat nGtot nuhat nphat nPc npval
      nf ng nG nU nP nFc nGc ngfl nufl npfl : ℝ}
    (hν : 0 ≤ ν) (hChs : 0 ≤ C_hs) (hCu : 0 ≤ C_u) (hCp : 0 ≤ C_p) (hCvc : 0 ≤ C_vc)
    (hCpc : 0 ≤ C_pc) (hCdiv : 0 ≤ C_div) (hCf : 0 ≤ C_f)
    (hCrotU : 0 ≤ C_rotU) (hCrot1 : 0 ≤ C_rot1) (hCvalP : 0 ≤ C_valP)
    (hCunrot : 0 ≤ C_unrot) (hCpbU : 0 ≤ C_pbU) (hCpbP : 0 ≤ C_pbP)
    (hCfwd1 : 0 ≤ C_fwd1) (hCcast1 : 0 ≤ C_cast1)
    (hnUhat : 0 ≤ nUhat) (hnPhat : 0 ≤ nPhat) (hnphat : 0 ≤ nphat) (hnPc : 0 ≤ nPc)
    (hnf : 0 ≤ nf) (hng : 0 ≤ ng) (hnG : 0 ≤ nG) (hnU : 0 ≤ nU) (hnP : 0 ≤ nP)
    (hUloc : nUloc ≤ C_unrot * C_pbU * nUhat)
    (hPloc : nPloc ≤ C_pbP * nPhat)
    (hHS : nUhat + nPhat ≤ C_hs * (nftot + nghat + nGtot + nuhat + npval))
    (hufl : nufl ≤ C_u * C_rotU * nU)
    (hgfl : ngfl ≤ C_u * ng)
    (hpfl : npfl ≤ C_p * nP)
    (hFG : nFc + nGc ≤ C_vc * (C_u * C_rotU * nU))
    (hftot : nftot ≤ C_f * nf + ν * nFc + nPc)
    (hGtot : nGtot ≤ nG + ν * nGc)
    (hghat : nghat ≤ C_div * (ngfl + nufl))
    (huhat : nuhat ≤ C_fwd1 * C_rot1 * C_cast1 * nU)
    (hpcomb : nphat + nPc ≤ C_pc * npfl)
    (hpval : npval ≤ C_valP * nphat) :
    let K_pb := (C_unrot * C_pbU + C_pbP + 1) * C_hs
    let K_in := C_f + C_div * C_u + 1 +
      (ν * C_vc + C_div) * C_u * (C_rotU + 1) + C_fwd1 * C_rot1 * C_cast1 +
      (C_pc + C_valP * C_pc) * C_p + 1
    nUloc + nPloc ≤ (K_pb * K_in + 1) * (nf + ng + nG + nU + nP) := by
  intro K_pb K_in
  have hPtot : nPc + npval ≤ (C_pc + C_valP * C_pc) * C_p * nP := by
    have h1 : nphat ≤ C_pc * npfl := by linarith only [hpcomb, hnPc]
    have h2 : nPc ≤ C_pc * npfl := by linarith only [hpcomb, hnphat]
    have h3 : npval ≤ C_valP * (C_pc * npfl) :=
      hpval.trans (mul_le_mul_of_nonneg_left h1 hCvalP)
    have h4 : nPc + npval ≤ (C_pc + C_valP * C_pc) * npfl := by
      have : C_pc * npfl + C_valP * (C_pc * npfl) = (C_pc + C_valP * C_pc) * npfl := by ring
      linarith only [h2, h3, this]
    have hnn : 0 ≤ C_pc + C_valP * C_pc := by positivity
    calc nPc + npval ≤ (C_pc + C_valP * C_pc) * npfl := h4
      _ ≤ (C_pc + C_valP * C_pc) * (C_p * nP) := mul_le_mul_of_nonneg_left hpfl hnn
      _ = (C_pc + C_valP * C_pc) * C_p * nP := by ring
  have hghat2 : nghat ≤ C_div * C_u * ng + C_div * C_u * C_rotU * nU := by
    have h1 : ngfl + nufl ≤ C_u * ng + C_u * C_rotU * nU := add_le_add hgfl hufl
    calc nghat ≤ C_div * (ngfl + nufl) := hghat
      _ ≤ C_div * (C_u * ng + C_u * C_rotU * nU) := mul_le_mul_of_nonneg_left h1 hCdiv
      _ = C_div * C_u * ng + C_div * C_u * C_rotU * nU := by ring
  have hnuFG : ν * nFc + ν * nGc ≤ ν * C_vc * C_u * C_rotU * nU := by
    have h := mul_le_mul_of_nonneg_left hFG hν
    have heq1 : ν * (nFc + nGc) = ν * nFc + ν * nGc := by ring
    have heq2 : ν * (C_vc * (C_u * C_rotU * nU)) = ν * C_vc * C_u * C_rotU * nU := by ring
    linarith only [h, heq1, heq2]
  have hstep : nftot + nghat + nGtot + nuhat + npval ≤
      C_f * nf + (C_div * C_u) * ng + 1 * nG +
        ((ν * C_vc + C_div) * C_u * C_rotU + C_fwd1 * C_rot1 * C_cast1) * nU +
        ((C_pc + C_valP * C_pc) * C_p) * nP := by
    have hUeq : ((ν * C_vc + C_div) * C_u * C_rotU + C_fwd1 * C_rot1 * C_cast1) * nU =
        ν * C_vc * C_u * C_rotU * nU + C_div * C_u * C_rotU * nU +
          C_fwd1 * C_rot1 * C_cast1 * nU := by ring
    linarith only [hftot, hghat2, hGtot, huhat, hPtot, hnuFG, hUeq]
  have hKeq : K_in = C_f + C_div * C_u + 1 + (ν * C_vc + C_div) * C_u * C_rotU +
      (ν * C_vc + C_div) * C_u + C_fwd1 * C_rot1 * C_cast1 +
      (C_pc + C_valP * C_pc) * C_p + 1 := by dsimp only [K_in]; ring
  have hB : 0 ≤ C_div * C_u := by positivity
  have hD1 : 0 ≤ (ν * C_vc + C_div) * C_u * C_rotU := by positivity
  have hD2 : 0 ≤ (ν * C_vc + C_div) * C_u := by positivity
  have hE : 0 ≤ C_fwd1 * C_rot1 * C_cast1 := by positivity
  have hF : 0 ≤ (C_pc + C_valP * C_pc) * C_p := by positivity
  have hRHS : nftot + nghat + nGtot + nuhat + npval ≤ K_in * (nf + ng + nG + nU + nP) := by
    have h1 : C_f ≤ K_in := by linarith only [hKeq, hB, hD1, hD2, hE, hF]
    have h2 : C_div * C_u ≤ K_in := by linarith only [hKeq, hCf, hD1, hD2, hE, hF]
    have h3 : 1 ≤ K_in := by linarith only [hKeq, hCf, hB, hD1, hD2, hE, hF]
    have h4 : (ν * C_vc + C_div) * C_u * C_rotU + C_fwd1 * C_rot1 * C_cast1 ≤ K_in := by
      linarith only [hKeq, hCf, hB, hD2, hF]
    have h5 : (C_pc + C_valP * C_pc) * C_p ≤ K_in := by
      linarith only [hKeq, hCf, hB, hD1, hD2, hE]
    calc nftot + nghat + nGtot + nuhat + npval
        ≤ C_f * nf + (C_div * C_u) * ng + 1 * nG +
            ((ν * C_vc + C_div) * C_u * C_rotU + C_fwd1 * C_rot1 * C_cast1) * nU +
            ((C_pc + C_valP * C_pc) * C_p) * nP := hstep
      _ ≤ K_in * nf + K_in * ng + K_in * nG + K_in * nU + K_in * nP := by gcongr
      _ = K_in * (nf + ng + nG + nU + nP) := by ring
  have hUP : nUloc + nPloc ≤ (C_unrot * C_pbU + C_pbP + 1) * (nUhat + nPhat) := by
    have h1 : C_unrot * C_pbU ≤ C_unrot * C_pbU + C_pbP + 1 := by linarith only [hCpbP]
    have h2 : C_pbP ≤ C_unrot * C_pbU + C_pbP + 1 := by
      have : 0 ≤ C_unrot * C_pbU := by positivity
      linarith only [this]
    calc nUloc + nPloc ≤ C_unrot * C_pbU * nUhat + C_pbP * nPhat := add_le_add hUloc hPloc
      _ ≤ (C_unrot * C_pbU + C_pbP + 1) * nUhat + (C_unrot * C_pbU + C_pbP + 1) * nPhat :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hnUhat) (mul_le_mul_of_nonneg_right h2 hnPhat)
      _ = (C_unrot * C_pbU + C_pbP + 1) * (nUhat + nPhat) := by ring
  calc nUloc + nPloc
      ≤ (C_unrot * C_pbU + C_pbP + 1) * (nUhat + nPhat) := hUP
    _ ≤ (C_unrot * C_pbU + C_pbP + 1) * (C_hs * (nftot + nghat + nGtot + nuhat + npval)) :=
        mul_le_mul_of_nonneg_left hHS (by positivity)
    _ = K_pb * (nftot + nghat + nGtot + nuhat + npval) := by dsimp only [K_pb]; ring
    _ ≤ K_pb * (K_in * (nf + ng + nG + nU + nP)) :=
        mul_le_mul_of_nonneg_left hRHS (by dsimp only [K_pb]; positivity)
    _ = (K_pb * K_in) * (nf + ng + nG + nU + nP) := by ring
    _ ≤ (K_pb * K_in + 1) * (nf + ng + nG + nU + nP) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

private theorem stokes_weak_real_eq {ν G_Ω G₀ G_s P_Ω P_H P_c0 P_cs F_Ω F_c0 F_cs F_h0 F_hs
    T₀ T_s T_c0 T_cs A₀ A_s F_tot0 F_tots G_tot0 G_tots : ℝ}
    (hw_Ω : ν * G_Ω - P_Ω = F_Ω + (T₀ + T_s))
    (hgrad : G_Ω = G₀ + G_s)
    (hvc0 : A₀ - G₀ = F_c0 + T_c0)
    (hvcs : A_s - G_s = F_cs + T_cs)
    (hp : P_Ω = (P_H + P_c0) + P_cs)
    (hf : F_Ω = F_h0 + F_hs)
    (hf0 : F_tot0 = F_h0 + ν * F_c0 + P_c0)
    (hfs : F_tots = F_hs + ν * F_cs + P_cs)
    (hG0 : G_tot0 = T₀ + ν * T_c0)
    (hGs : G_tots = T_s + ν * T_cs) :
    ν * (A₀ + A_s) - P_H = F_tot0 + F_tots + (G_tot0 + G_tots) := by
  have h1 := congrArg (ν * ·) hgrad
  have h2 := congrArg (ν * ·) hvc0
  have h3 := congrArg (ν * ·) hvcs
  rw [mul_add] at h1 ⊢
  rw [mul_sub, mul_add] at h2 h3
  linarith only [hw_Ω, h1, h2, h3, hp, hf, hf0, hG0, hfs, hGs]

private theorem sum_sub_eq_sum_add {ι : Type*} (s : Finset ι) {a b c d : ι → ℝ}
    (h : ∀ i, a i - b i = c i + d i) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, b i) = (∑ i ∈ s, c i) + (∑ i ∈ s, d i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

private theorem sum_eq_add_mul_add {ι : Type*} (s : Finset ι) {ν : ℝ} {t a b c : ι → ℝ}
    (h : ∀ i, t i = a i + ν * b i + c i) :
    (∑ i ∈ s, t i) = (∑ i ∈ s, a i) + ν * (∑ i ∈ s, b i) + (∑ i ∈ s, c i) := by
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

private theorem sum_eq_add_mul {ι : Type*} (s : Finset ι) {ν : ℝ} {t a b : ι → ℝ}
    (h : ∀ i, t i = a i + ν * b i) :
    (∑ i ∈ s, t i) = (∑ i ∈ s, a i) + ν * (∑ i ∈ s, b i) := by
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem stokes_weak_H_of_eqs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (a : E → E) {j : ℕ} {ν : ℝ}
    (isDirichlet : Bool)
    (f_hat0 P_c0 F_c0 : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 j)
    (f_hat' P_c' F_c' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 j)
    (G₀ G_c0 : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (j + 1))
    (G' G_c' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (j + 1))
    (g_hat : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (j + 1))
    (u_hat0 : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u_hat' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (p_hat : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 j)
    (G_Ω P_Ω F_Ω : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →
      (ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) → ℝ)
    (G₀_Ω : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 → ℝ)
    (G'_Ω : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 → ℝ)
    (hdir : isDirichlet = true →
      u_hat0 ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
      ∀ i, u_hat' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (hdiv : ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0 : Set _),
      shearDiv b (a z.snd) (W1p.gradient u_hat0 z) (fun i => W1p.gradient (u_hat' i) z) =
        Wkp.value (j + 1) g_hat z)
    (hweak : ∀ (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
      (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      (isDirichlet = true →
        w₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
        ∀ i, w' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) →
      ν * G_Ω w₀ w' - P_Ω w₀ w' = F_Ω w₀ w' +
        ((∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G₀) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
          ∑ i, ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G' i)) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y))
    (hgrad : ∀ w₀ w', G_Ω w₀ w' = G₀_Ω w₀ + ∑ i, G'_Ω i (w' i))
    (hvc0 : ∀ w₀,
      (∫ z in (normalHalfSpace (E := E) 0 : Set _),
        ⟪shearGrad (a z.snd) (W1p.gradient u_hat0 z),
         shearGrad (a z.snd) (W1p.gradient w₀ z)⟫_ℝ) - G₀_Ω w₀ =
        (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j F_c0 z * W1p.value w₀ z) +
        (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G_c0) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y))
    (hvc' : ∀ i w,
      (∫ z in (normalHalfSpace (E := E) 0 : Set _),
        ⟪shearGrad (a z.snd) (W1p.gradient (u_hat' i) z),
         shearGrad (a z.snd) (W1p.gradient w z)⟫_ℝ) - G'_Ω i w =
        (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j (F_c' i) z * W1p.value w z) +
        (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_c' i)) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y))
    (hp : ∀ w₀ w', P_Ω w₀ w' =
      (∫ z in (normalHalfSpace (E := E) 0 : Set _),
        Wkp.value j p_hat z *
          shearDiv b (a z.snd) (W1p.gradient w₀ z) (fun i => W1p.gradient (w' i) z)) +
      (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j P_c0 z * W1p.value w₀ z) +
      ∑ i, ∫ z in (normalHalfSpace (E := E) 0 : Set _),
        Wkp.value j (P_c' i) z * W1p.value (w' i) z)
    (hf : ∀ w₀ w', F_Ω w₀ w' =
      (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j f_hat0 z * W1p.value w₀ z) +
      ∑ i, ∫ z in (normalHalfSpace (E := E) 0 : Set _),
        Wkp.value j (f_hat' i) z * W1p.value (w' i) z) :
    IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value j (f_hat0 + ν • F_c0 + P_c0))
      (fun i => Wkp.value j (f_hat' i + ν • F_c' i + P_c' i))
      (Wkp.value (j + 1) g_hat)
      (Wkp.firstOrder j (G₀ + ν • G_c0))
      (fun i => Wkp.firstOrder j (G' i + ν • G_c' i))
      u_hat0 u_hat' (Wkp.value j p_hat) := by
  rw [isWeakFlattenedStokes_iff]
  refine ⟨hdir, fun w₀ w' hwD => ?_, hdiv⟩
  exact stokes_weak_real_eq (hweak w₀ w' hwD) (hgrad w₀ w') (hvc0 w₀)
    (sum_sub_eq_sum_add Finset.univ fun i => hvc' i (w' i))
    (hp w₀ w') (hf w₀ w')
    (integral_wkp_add_smul_add (ν := ν) f_hat0 F_c0 P_c0 w₀)
    (sum_eq_add_mul_add Finset.univ fun i =>
      integral_wkp_add_smul_add (ν := ν) (f_hat' i) (F_c' i) (P_c' i) (w' i))
    (integral_halfSpaceTrace_add_smul (ν := ν) G₀ G_c0 w₀)
    (sum_eq_add_mul Finset.univ fun i =>
      integral_halfSpaceTrace_add_smul (ν := ν) (G' i) (G_c' i) (w' i))

private theorem norm_add_smul_add_option_le {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {m : ℕ} {ν B : ℝ} (hν : 0 < ν)
    (a₀ : X) (a' : Fin m → X) (b : Option (Fin m) → X) (c₀ : X) (c' : Fin m → X)
    (ha : ‖a₀‖ + ∑ i, ‖a' i‖ ≤ B) :
    ‖a₀ + ν • b none + c₀‖ + ∑ i, ‖a' i + ν • b (some i) + c' i‖ ≤
      B + ν * (∑ α, ‖b α‖) + (‖c₀‖ + ∑ i, ‖c' i‖) := by
  have htri : ∀ x y z : X, ‖x + ν • y + z‖ ≤ ‖x‖ + ν * ‖y‖ + ‖z‖ := fun x y z => by
    calc ‖x + ν • y + z‖
        ≤ ‖x + ν • y‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖ν • y‖ + ‖z‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖x‖ + ν * ‖y‖ + ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
  have h0 := htri a₀ (b none) c₀
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htri (a' i) (b (some i)) (c' i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hopt : ν * ‖b none‖ + ν * ∑ i : Fin m, ‖b (some i)‖ = ν * ∑ α : Option (Fin m), ‖b α‖ := by
    rw [← mul_add, ← Fintype.sum_option (fun α : Option (Fin m) => ‖b α‖)]
  linarith only [h0, hsum, hopt, ha]

private theorem norm_add_smul_option_le {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {m : ℕ} {ν : ℝ} (hν : 0 < ν)
    (a₀ : X) (a' : Fin m → X) (b : Option (Fin m) → X) :
    ‖a₀ + ν • b none‖ + ∑ i, ‖a' i + ν • b (some i)‖ ≤
      (‖a₀‖ + ∑ i, ‖a' i‖) + ν * (∑ α, ‖b α‖) := by
  have htri : ∀ x y : X, ‖x + ν • y‖ ≤ ‖x‖ + ν * ‖y‖ := fun x y => by
    calc ‖x + ν • y‖ ≤ ‖x‖ + ‖ν • y‖ := norm_add_le _ _
      _ = ‖x‖ + ν * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
  have h0 := htri a₀ (b none)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htri (a' i) (b (some i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hopt : ν * ‖b none‖ + ν * ∑ i : Fin m, ‖b (some i)‖ = ν * ∑ α : Option (Fin m), ‖b α‖ := by
    rw [← mul_add, ← Fintype.sum_option (fun α : Option (Fin m) => ‖b α‖)]
  linarith only [h0, hsum, hopt]

private theorem sum_option_comp_le {X Y Z : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ}
    (A : Y →L[ℝ] Z) (B : Option (Fin m) → X →L[ℝ] Y) (x : X) :
    ‖A (B none x)‖ + ∑ i, ‖A (B (some i) x)‖ ≤ ‖A‖ * (∑ α, ‖B α‖) * ‖x‖ := by
  rw [← Fintype.sum_option (fun α : Option (Fin m) => ‖A (B α x)‖)]
  calc ∑ α : Option (Fin m), ‖A (B α x)‖
      ≤ ∑ α : Option (Fin m), ‖A‖ * (‖B α‖ * ‖x‖) :=
        Finset.sum_le_sum fun α _ =>
          (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B α).le_opNorm x) (norm_nonneg _))
    _ = ‖A‖ * (∑ α : Option (Fin m), ‖B α‖) * ‖x‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring

private theorem sum_option_scaled_opNorm_le {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (B : Option (Fin m) → X →L[ℝ] Y) (x : X) {u : Option (Fin m) → ℝ}
    (hu : ∀ α, u α ≤ C * ‖B α x‖) :
    ∑ α, u α ≤ C * (∑ α, ‖B α‖) * ‖x‖ := by
  calc ∑ α : Option (Fin m), u α
      ≤ ∑ α : Option (Fin m), C * ‖B α x‖ := Finset.sum_le_sum fun α _ => hu α
    _ ≤ ∑ α : Option (Fin m), C * (‖B α‖ * ‖x‖) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((B α).le_opNorm x) hC
    _ = C * (∑ α : Option (Fin m), ‖B α‖) * ‖x‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring

private theorem inner_sobolevGradL_unrot_firstOrder {j : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (U_j : SobolevHkVec Ω (j + 1))
    (v₀ : W1p volume Ω 2) (v' : Fin (d - 1) → W1p volume Ω 2) :
    ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j),
      sobolevGradL (unrotVec g_chart v₀ v')⟫_ℝ =
      ⟪W1p.gradient (Wkp.firstOrder j (rotCompL g_chart none U_j)), W1p.gradient v₀⟫_ℝ +
      ∑ i : Fin (d - 1),
        ⟪W1p.gradient (Wkp.firstOrder j (rotCompL g_chart (some i) U_j)),
          W1p.gradient (v' i)⟫_ℝ :=
  (inner_sobolevGradL_eq_rot g_chart _ _).trans <| congrArg₂ (· + ·)
    (congrArg₂ (fun x y => ⟪W1p.gradient x, W1p.gradient y⟫_ℝ)
      (rotCompL_sobolevHkVecCastLEL_one g_chart j none U_j).symm
      (rotCompL_unrotVec g_chart v₀ v' none))
    (Finset.sum_congr rfl fun i _ =>
      congrArg₂ (fun x y => ⟪W1p.gradient x, W1p.gradient y⟫_ℝ)
        (rotCompL_sobolevHkVecCastLEL_one g_chart j (some i) U_j).symm
        (rotCompL_unrotVec g_chart v₀ v' (some i)))

private theorem norm_unrot_pb_le {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ} {C nU : ℝ} (hC : 0 ≤ C)
    (A : X →L[ℝ] Y) (u₀ : X) (u' : Fin m → X)
    (h : nU ≤ C * (‖A u₀‖ + ∑ i, ‖A (u' i)‖)) :
    nU ≤ C * ‖A‖ * (‖u₀‖ + ∑ i, ‖u' i‖) := by
  have h2 : ‖A u₀‖ + ∑ i : Fin m, ‖A (u' i)‖ ≤ ‖A‖ * (‖u₀‖ + ∑ i : Fin m, ‖u' i‖) := by
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (A.le_opNorm _) (Finset.sum_le_sum fun i _ => A.le_opNorm _)
  calc nU ≤ C * (‖A u₀‖ + ∑ i : Fin m, ‖A (u' i)‖) := h
    _ ≤ C * (‖A‖ * (‖u₀‖ + ∑ i, ‖u' i‖)) := mul_le_mul_of_nonneg_left h2 hC
    _ = C * ‖A‖ * (‖u₀‖ + ∑ i, ‖u' i‖) := by ring

private theorem sum_option_add_le_mul {ι : Type*} [Fintype ι] {C B : ℝ} (hC : 0 ≤ C)
    {a b c : ι → ℝ} (hab : ∀ i, a i + b i ≤ C * c i) (hc : ∑ i, c i ≤ B) :
    (∑ i, a i) + (∑ i, b i) ≤ C * B := by
  rw [← Finset.sum_add_distrib]
  calc ∑ i, (a i + b i) ≤ ∑ i, C * c i := Finset.sum_le_sum fun i _ => hab i
    _ = C * ∑ i, c i := (Finset.mul_sum _ _ _).symm
    _ ≤ C * B := mul_le_mul_of_nonneg_left hc hC

private theorem norm_u_hat_le {X Y Z W : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (L_fwd : Z →L[ℝ] W) (rot1 : Option (Fin m) → Y →L[ℝ] Z) (L_cast : X →L[ℝ] Y) (U : X)
    {u₀ : W} {u' : Fin m → W}
    (h0 : u₀ = L_fwd (rot1 none (L_cast U))) (h' : ∀ i, u' i = L_fwd (rot1 (some i) (L_cast U))) :
    ‖u₀‖ + ∑ i, ‖u' i‖ ≤ ‖L_fwd‖ * (∑ α, ‖rot1 α‖) * ‖L_cast‖ * ‖U‖ := by
  rw [h0, Finset.sum_congr rfl fun i _ => congrArg norm (h' i)]
  have h1 := sum_option_comp_le L_fwd rot1 (L_cast U)
  have hnn : 0 ≤ ‖L_fwd‖ * ∑ α : Option (Fin m), ‖rot1 α‖ :=
    mul_nonneg (norm_nonneg L_fwd) (Finset.sum_nonneg fun α _ => norm_nonneg (rot1 α))
  have h2 := mul_le_mul_of_nonneg_left (L_cast.le_opNorm U) hnn
  have h3 : ‖L_fwd‖ * (∑ α, ‖rot1 α‖) * (‖L_cast‖ * ‖U‖) =
      ‖L_fwd‖ * (∑ α, ‖rot1 α‖) * ‖L_cast‖ * ‖U‖ := by ring
  exact (h1.trans h2).trans_eq h3

private theorem stokes_chart_step_weak_H {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (a : E → E)
    {j : ℕ} {ν : ℝ} (isDirichlet : Bool) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (L_fwd : W1p volume Ω 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (L_pb : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      W1p volume Ω 2)
    (unrot : W1p volume Ω 2 → (ι → W1p volume Ω 2) → SobolevH1Vec Ω)
    (f : SobolevHkVec Ω j)
    (G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (j + 1))
    (G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (j + 1))
    (u₁ : SobolevH1Vec Ω) (u_rot u_rot1 : Option ι → W1p volume Ω 2)
    (P_j : Wkp volume Ω 2 j)
    (f_hat0 P_c0 : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 j)
    (f_hat' P_c' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 j)
    (F_c : Option ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 j)
    (G_c : Option ι →
      Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (j + 1))
    (p_hat : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 j)
    (g_hat : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (j + 1))
    (hcast : ∀ α, u_rot α = u_rot1 α)
    (hgrad : ∀ (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      ⟪sobolevGradL u₁, sobolevGradL (unrot (L_pb w₀) (fun i => L_pb (w' i)))⟫_ℝ =
        ⟪W1p.gradient (u_rot none), W1p.gradient (L_pb w₀)⟫_ℝ +
        ∑ i, ⟪W1p.gradient (u_rot (some i)), W1p.gradient (L_pb (w' i))⟫_ℝ)
    (hdir_u : isDirichlet = true → ∀ α : Option ι,
      L_fwd (u_rot1 α) ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (hg_hat : ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0 : Set _),
      shearDiv b (a z.snd) (W1p.gradient (L_fwd (u_rot none)) z)
        (fun i => W1p.gradient (L_fwd (u_rot (some i))) z) = Wkp.value (j + 1) g_hat z)
    (hweak : ∀ (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      (isDirichlet = true →
        w₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
        ∀ i, w' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) →
      let v_Ω : SobolevH1Vec Ω := unrot (L_pb w₀) (fun i => L_pb (w' i))
      ν * ⟪sobolevGradL u₁, sobolevGradL v_Ω⟫_ℝ - ⟪Wkp.value j P_j, sobolevDivL v_Ω⟫_ℝ =
        ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ +
        ((∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G₀) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
          ∑ i, ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G' i)) y *
            W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y))
    (hvc : ∀ α (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      (∫ z in (normalHalfSpace (E := E) 0 : Set _),
        ⟪shearGrad (a z.snd) (W1p.gradient (L_fwd (u_rot α)) z),
          shearGrad (a z.snd) (W1p.gradient w z)⟫_ℝ) -
        ⟪W1p.gradient (u_rot α), W1p.gradient (L_pb w)⟫_ℝ =
        (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j (F_c α) z * W1p.value w z) +
        (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G_c α)) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y))
    (hp : ∀ (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      ⟪Wkp.value j P_j, sobolevDivL (unrot (L_pb w₀) (fun i => L_pb (w' i)))⟫_ℝ =
        (∫ z in (normalHalfSpace (E := E) 0 : Set _),
          Wkp.value j p_hat z *
            shearDiv b (a z.snd) (W1p.gradient w₀ z) (fun i => W1p.gradient (w' i) z)) +
        (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j P_c0 z * W1p.value w₀ z) +
        ∑ i, ∫ z in (normalHalfSpace (E := E) 0 : Set _),
          Wkp.value j (P_c' i) z * W1p.value (w' i) z)
    (hf : ∀ (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      ⟪sobolevHkVecCastLEL (Nat.zero_le j) f,
        sobolevH1VecValueL (unrot (L_pb w₀) (fun i => L_pb (w' i)))⟫_ℝ =
        (∫ z in (normalHalfSpace (E := E) 0 : Set _), Wkp.value j f_hat0 z * W1p.value w₀ z) +
        ∑ i, ∫ z in (normalHalfSpace (E := E) 0 : Set _),
          Wkp.value j (f_hat' i) z * W1p.value (w' i) z) :
    IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value j (f_hat0 + ν • F_c none + P_c0))
      (fun i => Wkp.value j (f_hat' i + ν • F_c (some i) + P_c' i))
      (Wkp.value (j + 1) g_hat)
      (Wkp.firstOrder j (G₀ + ν • G_c none))
      (fun i => Wkp.firstOrder j (G' i + ν • G_c (some i)))
      (L_fwd (u_rot none)) (fun i => L_fwd (u_rot (some i))) (Wkp.value j p_hat) :=
  stokes_weak_H_of_eqs b a (j := j) (ν := ν) isDirichlet
    f_hat0 P_c0 (F_c none) f_hat' P_c' (fun i => F_c (some i))
    G₀ (G_c none) G' (fun i => G_c (some i)) g_hat
    (L_fwd (u_rot none)) (fun i => L_fwd (u_rot (some i))) p_hat
    (fun w₀ w' => ⟪sobolevGradL u₁, sobolevGradL (unrot (L_pb w₀) (fun i => L_pb (w' i)))⟫_ℝ)
    (fun w₀ w' => ⟪Wkp.value j P_j, sobolevDivL (unrot (L_pb w₀) (fun i => L_pb (w' i)))⟫_ℝ)
    (fun w₀ w' => ⟪sobolevHkVecCastLEL (Nat.zero_le j) f,
      sobolevH1VecValueL (unrot (L_pb w₀) (fun i => L_pb (w' i)))⟫_ℝ)
    (fun w₀ => ⟪W1p.gradient (u_rot none), W1p.gradient (L_pb w₀)⟫_ℝ)
    (fun i w => ⟪W1p.gradient (u_rot (some i)), W1p.gradient (L_pb w)⟫_ℝ)
    (fun hD =>
      ⟨Eq.subst (motive := fun x => L_fwd x ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
          (hcast none).symm (hdir_u hD none),
        fun i => Eq.subst
          (motive := fun x => L_fwd x ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
          (hcast (some i)).symm (hdir_u hD (some i))⟩)
    hg_hat hweak hgrad (hvc none) (fun i => hvc (some i)) hp hf

/-- **Unified chart-localized step-`j` Stokes regularity lift**: on any `C^{k+2}` chart
`(g_chart, ψ_loc)` with gradient oscillation `≤ 1 / 4`, nested cutoffs `η₁ ≺ η₂` (`η₁ = 1` on `V`,
`η₂ = 1` on open `W₁ ⊇ tsupport η₁`), and `V ⊓ Ω ≤ chartEpigraph`, every weak Stokes solution
`(U_j, P_j) ∈ H^{j+1}(Ω) × H^j(Ω)` (`j ≤ k`) lifts on `V ⊓ Ω` to `H^{j+2}(V ⊓ Ω) × H^{j+1}(V ⊓ Ω)`
with a uniform linear shift bound. Covers interior, Dirichlet, and Neumann patches uniformly. -/
theorem stokes_chart_step_lift {k j : ℕ} (hd : 2 ≤ d) (hjk : j ≤ k)
    {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool)
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a₀ : EuclideanSpace ℝ (Fin (d - 1))}
    {a_c δ M₁ M₂ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 →
      ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    (hosc : ∀ y, ‖_root_.gradient ψ_loc y - a₀‖ ≤ 1 / 4)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂)
    (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_supp : tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {W₁ : Set (EuclideanSpace ℝ (Fin d))} (hW₁_open : IsOpen W₁)
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (hη₁_one_V : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin d))), η₁ x = 1)
    (hVO_sub : V ⊓ Ω ≤ chartEpigraph g_chart hψ_cd.continuous) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let H := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω j) (g : Wkp volume Ω 2 (j + 1))
        (G₀ : Wkp volume H 2 (j + 1)) (G' : Fin (d - 1) → Wkp volume H 2 (j + 1))
        (U_j : SobolevHkVec Ω (j + 1)) (P_j : Wkp volume Ω 2 j),
        let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U_j
        (isDirichlet = true → ∀ α : Option (Fin (d - 1)),
          chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
            (rotCompL g_chart α u₁) ∈ w1p0Submodule volume H 2) →
        (∀ (w₀ : W1p volume H 2) (w' : Fin (d - 1) → W1p volume H 2),
          (isDirichlet = true →
            w₀ ∈ w1p0Submodule volume H 2 ∧ ∀ i, w' i ∈ w1p0Submodule volume H 2) →
          let v_Ω : SobolevH1Vec Ω := unrotVec g_chart
            (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀)
            (fun i => chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (w' i))
          ν * ⟪sobolevGradL u₁, sobolevGradL v_Ω⟫_ℝ -
            ⟪Wkp.value j P_j, sobolevDivL v_Ω⟫_ℝ =
            ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ +
            ((∫ y : E,
                W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j G₀) y *
                  W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w₀ y) +
              ∑ i : Fin (d - 1),
                ∫ y : E,
                  W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder j (G' i)) y *
                    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (w' i) y)) →
        sobolevDivL u₁ = Wkp.value (j + 1) g →
        ∃ (U_loc : SobolevHkVec (V ⊓ Ω) (j + 2)) (P_loc : Wkp volume (V ⊓ Ω) 2 (j + 1)),
          (∀ i : Fin d, Wkp.value (j + 2) (U_loc i) =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
            Wkp.value (j + 1) (U_j i)) ∧
          (Wkp.value (j + 1) P_loc =ᵐ[volume.restrict ((V ⊓ Ω : Opens _) : Set _)]
            Wkp.value j P_j) ∧
          ‖U_loc‖ + ‖P_loc‖ ≤
            C * (‖f‖ + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) + ‖U_j‖ + ‖P_j‖) := by
  intro E H
  refine Exists.elim (@stokes_halfSpace_higher_regularity (EuclideanSpace ℝ (Fin (d - 1)))
    _ _ _ _ _ (nontrivial_euclideanSpace_sub_one hd) (Fin (d - 1)) _
    (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) j (fun y => _root_.gradient ψ_loc y) a₀
    (hψ_grad.of_le (by omega)) hosc ν hν isDirichlet) fun C_hs hhs_s => ?_
  refine Exists.elim (exists_chart_forward_lift_wkp (by omega : j + 1 ≤ k + 2) hL_fl
    hψ_cd hψ_bd hchart η₂ hη₂_cd hη₂_supp) fun C_u hu_s => ?_
  refine Exists.elim (exists_chart_forward_lift_wkp (by omega : j ≤ k + 2) hL_fl
    hψ_cd hψ_bd hchart η₂ hη₂_cd hη₂_supp) fun C_p hp_s => ?_
  refine Exists.elim (exists_sheared_viscosity_commutator hjk hψ_cd hψ_grad hchart
    η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_supp
    hW₁_open hη₁_sub_W₁ hη₂_one) fun C_vc hvc_s => ?_
  refine Exists.elim (exists_sheared_pressure_commutator hjk hψ_cd hψ_grad hchart
    η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp hη₁_sub_W₁ hη₂_one) fun C_pc hpc_s => ?_
  refine Exists.elim (exists_sheared_div_rhs hjk hψ_cd hψ_grad hchart
    η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_supp
    hW₁_open hη₁_sub_W₁ hη₂_one) fun C_div hdiv_s => ?_
  refine Exists.elim (exists_sheared_body_force hjk hL_fl hψ_cd hψ_bd hchart
    η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp) fun C_f hf_s => ?_
  have hC_hs := hhs_s.1; have hhs := hhs_s.2
  have hC_u := hu_s.1; have hu_fwd := hu_s.2
  have hC_p := hp_s.1; have hp_fwd := hp_s.2
  have hC_vc := hvc_s.1; have hvc := hvc_s.2
  have hC_pc := hpc_s.1; have hpc := hpc_s.2
  have hC_div := hdiv_s.1; have hdiv_rhs := hdiv_s.2
  have hC_f := hf_s.1; have hf_rhs := hf_s.2
  let pbU := chartPullbackWkpL (by omega : 1 ≤ j + 2) (by omega : j + 2 ≤ k + 2)
    hL_fl hψ_cd hψ_bd hVO_sub
  let pbP := chartPullbackWkpL (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k + 2)
    hL_fl hψ_cd hψ_bd hVO_sub
  let L_fwd₁ := chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
  let L_pb₁ := chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
  let L_cast₁ : SobolevHkVec Ω (j + 1) →L[ℝ] SobolevH1Vec Ω :=
    sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega)
  let C_rotU : ℝ :=
    ∑ α : Option (Fin (d - 1)), ‖rotCompL (X := Wkp volume Ω 2 (j + 1)) g_chart α‖
  let C_rot1 : ℝ :=
    ∑ α : Option (Fin (d - 1)), ‖rotCompL (X := W1p volume Ω 2) g_chart α‖
  let C_valP : ℝ := ‖Wkp.valueL (mu := volume) (Omega := H) (p := 2) j‖
  let C_unrot : ℝ := (d : ℝ)
  let K_pb : ℝ := (C_unrot * ‖pbU‖ + ‖pbP‖ + 1) * C_hs
  let K_in : ℝ := C_f + C_div * C_u + 1 +
    (ν * C_vc + C_div) * C_u * (C_rotU + 1) + ‖L_fwd₁‖ * C_rot1 * ‖L_cast₁‖ +
    (C_pc + C_valP * C_pc) * C_p + 1
  have hC_rotU_nn : 0 ≤ C_rotU := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC_rot1_nn : 0 ≤ C_rot1 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hK_pb_nn : 0 ≤ K_pb :=
    mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg _))
      (norm_nonneg _)) zero_le_one) hC_hs.le
  have hK_in_nn : 0 ≤ K_in := by
    have h1 : 0 ≤ C_f + C_div * C_u + 1 :=
      add_nonneg (add_nonneg hC_f.le (mul_nonneg hC_div.le hC_u.le)) zero_le_one
    have h2 : 0 ≤ (ν * C_vc + C_div) * C_u * (C_rotU + 1) :=
      mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hν.le hC_vc.le) hC_div.le) hC_u.le)
        (add_nonneg hC_rotU_nn zero_le_one)
    have h3 : 0 ≤ ‖L_fwd₁‖ * C_rot1 * ‖L_cast₁‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hC_rot1_nn) (norm_nonneg _)
    have h4 : 0 ≤ (C_pc + C_valP * C_pc) * C_p :=
      mul_nonneg (add_nonneg hC_pc.le (mul_nonneg (norm_nonneg _) hC_pc.le)) hC_p.le
    dsimp only [K_in]
    linarith only [h1, h2, h3, h4]
  refine ⟨K_pb * K_in + 1, by linarith only [mul_nonneg hK_pb_nn hK_in_nn],
    fun f g G₀ G' U_j P_j => ?_⟩
  intro u₁ hdir_u hweak hdiv_u
  refine Exists.elim (Classical.axiomOfChoice fun α => hu_fwd (rotCompL g_chart α U_j))
    fun u_fl hu_fl => ?_
  refine Exists.elim (hu_fwd g) fun g_fl hg_fl => ?_
  refine Exists.elim (hp_fwd P_j) fun p_fl hp_fl => ?_
  refine Exists.elim (Classical.axiomOfChoice fun α =>
    hvc (rotCompL g_chart α U_j) (u_fl α) (hu_fl α).2) fun F_c hFc => ?_
  refine Exists.elim (Classical.axiomOfChoice hFc) fun G_c hGc => ?_
  refine Exists.elim (hpc P_j p_fl hp_fl.2) fun p_hat hp1 =>
    Exists.elim hp1 fun P_c0 hp2 => Exists.elim hp2 fun P_c' hp3 => ?_
  refine Exists.elim (hdiv_rhs U_j g u_fl g_fl hdiv_u (fun α => (hu_fl α).2) hg_fl.2)
    fun g_hat hg_hat => ?_
  refine Exists.elim (hf_rhs f) fun f_hat0 hf1 => Exists.elim hf1 fun f_hat' hf2 => ?_
  let u_hat0 := L_fwd₁ (Wkp.firstOrder j (rotCompL g_chart none U_j))
  let u_hat' := fun i => L_fwd₁ (Wkp.firstOrder j (rotCompL g_chart (some i) U_j))
  have hrot_cast : ∀ α : Option (Fin (d - 1)),
      Wkp.firstOrder j (rotCompL g_chart α U_j) = rotCompL g_chart α u₁ := fun α =>
    rotCompL_sobolevHkVecCastLEL_one g_chart j α U_j
  have hweak_H := stokes_chart_step_weak_H (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    (fun y => _root_.gradient ψ_loc y) (j := j) (ν := ν) isDirichlet L_fwd₁ L_pb₁
    (unrotVec g_chart) f G₀ G' u₁
    (fun α => Wkp.firstOrder j (rotCompL g_chart α U_j)) (fun α => rotCompL g_chart α u₁) P_j
    f_hat0 P_c0 f_hat' P_c' F_c G_c p_hat g_hat hrot_cast
    (fun w₀ w' =>
      inner_sobolevGradL_unrot_firstOrder g_chart U_j (L_pb₁ w₀) (fun i => L_pb₁ (w' i)))
    hdir_u hg_hat.2 hweak (fun α => (hGc α).2) hp3.2.2 hf2.2
  refine Exists.elim (hhs (f_hat0 + ν • F_c none + P_c0)
    (fun i => f_hat' i + ν • F_c (some i) + P_c' i) g_hat
    (G₀ + ν • G_c none) (fun i => G' i + ν • G_c (some i)) u_hat0 u_hat' (Wkp.value j p_hat)
    hweak_H) fun U_hat0 hU1 => Exists.elim hU1 fun U_hat' hU2 => Exists.elim hU2 fun P_hat hU3 => ?_
  let U_loc : SobolevHkVec (V ⊓ Ω) (j + 2) :=
    unrotVec g_chart (pbU U_hat0) (fun i => pbU (U_hat' i))
  let P_loc : Wkp volume (V ⊓ Ω) 2 (j + 1) := pbP P_hat
  refine ⟨U_loc, P_loc, ?_, ?_, ?_⟩
  · exact fun i => pullback_unrotVec_ae_eq hjk hL_fl hψ_cd hψ_bd hchart η₁ hη₁_cd hM₁ hη₁_bd
      hη₁_grad hη₁_supp hη₁_one_V hVO_sub U_j U_hat0 U_hat' hU3.1 hU3.2.1 i
  · exact pullback_pressure_ae_eq hjk hL_fl hψ_cd hψ_bd hchart η₁ hη₁_one_V hVO_sub P_j p_hat
      P_hat hp3.2.1 hU3.2.2.1
  · have hu_fl_sum : ∑ α, ‖u_fl α‖ ≤ C_u * C_rotU * ‖U_j‖ :=
      sum_option_scaled_opNorm_le hC_u.le
        (fun α => rotCompL (X := Wkp volume Ω 2 (j + 1)) g_chart α) U_j (fun α => (hu_fl α).1)
    have hUloc : ‖U_loc‖ ≤ C_unrot * ‖pbU‖ * (‖U_hat0‖ + ∑ i, ‖U_hat' i‖) :=
      norm_unrot_pb_le (Nat.cast_nonneg d) pbU U_hat0 U_hat'
        (norm_unrotVec_le g_chart (pbU U_hat0) (fun i => pbU (U_hat' i)))
    have hFG : (∑ α, ‖F_c α‖) + (∑ α, ‖G_c α‖) ≤ C_vc * (C_u * C_rotU * ‖U_j‖) :=
      sum_option_add_le_mul hC_vc.le (fun α => (hGc α).1) hu_fl_sum
    have hftot := norm_add_smul_add_option_le hν f_hat0 f_hat' F_c P_c0 P_c' hf2.1
    have hGtot := norm_add_smul_option_le hν G₀ G' G_c
    have huhat : ‖u_hat0‖ + ∑ i, ‖u_hat' i‖ ≤ ‖L_fwd₁‖ * C_rot1 * ‖L_cast₁‖ * ‖U_j‖ :=
      norm_u_hat_le L_fwd₁ (fun α => rotCompL (X := W1p volume Ω 2) g_chart α) L_cast₁ U_j
        (congrArg L_fwd₁ (hrot_cast none)) (fun i => congrArg L_fwd₁ (hrot_cast (some i)))
    have hpval : ‖Wkp.value j p_hat‖ ≤ C_valP * ‖p_hat‖ :=
      (congrArg norm (Wkp.valueL_apply j p_hat)).symm.trans_le
        ((Wkp.valueL (mu := volume) (Omega := H) (p := 2) j).le_opNorm p_hat)
    exact stokes_chart_step_real_bound hν.le hC_hs.le hC_u.le hC_p.le hC_vc.le hC_pc.le
      hC_div.le hC_f.le hC_rotU_nn hC_rot1_nn
      (norm_nonneg (Wkp.valueL (mu := volume) (Omega := H) (p := 2) j))
      (Nat.cast_nonneg d) (norm_nonneg pbU) (norm_nonneg pbP)
      (norm_nonneg L_fwd₁) (norm_nonneg L_cast₁)
      (add_nonneg (norm_nonneg U_hat0) (Finset.sum_nonneg fun i _ => norm_nonneg (U_hat' i)))
      (norm_nonneg P_hat) (norm_nonneg p_hat)
      (add_nonneg (norm_nonneg P_c0) (Finset.sum_nonneg fun i _ => norm_nonneg (P_c' i)))
      (norm_nonneg f) (norm_nonneg g)
      (add_nonneg (norm_nonneg G₀) (Finset.sum_nonneg fun i _ => norm_nonneg (G' i)))
      (norm_nonneg U_j) (norm_nonneg P_j)
      hUloc (pbP.le_opNorm P_hat) hU3.2.2.2 hu_fl_sum hg_fl.1 hp_fl.1
      hFG hftot hGtot hg_hat.1 huhat hp3.1 hpval

/-- Construct a pair of nested `C^∞` cutoff functions `η₁`, `η₂` around `z ∈ U` with open
neighborhoods `z ∈ V ⊆ W₁ ⊆ U`, `tsupport η₁ ⊆ W₁`, `η₁ = 1` on `V`, `tsupport η₂ ⊆ U`, and
`η₂ = 1` on `W₁`. -/
theorem exists_nested_cutoffs_in_open {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (W₁ : Set (EuclideanSpace ℝ (Fin d)))
      (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (M₁ : ℝ)
      (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (M₂ : ℝ),
      z ∈ (V : Set _) ∧ (V : Set _) ⊆ W₁ ∧ IsOpen W₁ ∧ W₁ ⊆ U ∧
      ContDiff ℝ ∞ η₁ ∧ 0 ≤ M₁ ∧ (∀ x, |η₁ x| ≤ M₁) ∧ (∀ x, ‖∇ η₁ x‖ ≤ M₁) ∧
      tsupport η₁ ⊆ W₁ ∧ (∀ x ∈ (V : Set _), η₁ x = 1) ∧
      ContDiff ℝ ∞ η₂ ∧ 0 ≤ M₂ ∧ (∀ x, |η₂ x| ≤ M₂) ∧ (∀ x, ‖∇ η₂ x‖ ≤ M₂) ∧
      HasCompactSupport η₂ ∧ tsupport η₂ ⊆ U ∧ (∀ x ∈ W₁, η₂ x = 1) := by
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.1 hU z hz
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcb_sub : Metric.closedBall z r ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith only [hR])).trans hballR
  let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball z (r / 4), Metric.isOpen_ball⟩
  let W₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball z (r / 2)
  have hcb1 : Metric.closedBall z (r / 4) ⊆ W₁ :=
    Metric.closedBall_subset_ball (by linarith only [hr])
  obtain ⟨η₁, M₁, hη₁_cd, -, hη₁_one, -, hη₁_ts, hM₁, hη₁_bd, hη₁_grad⟩ :=
    (isCompact_closedBall z (r / 4)).exists_contDiff_cutoff_with_bounds Metric.isOpen_ball hcb1
  have hcb2 : Metric.closedBall z (r / 2) ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith only [hr])).trans hcb_sub
  obtain ⟨η₂, M₂, hη₂_cd, -, hη₂_one, hη₂_cpt, hη₂_ts, hM₂, hη₂_bd, hη₂_grad⟩ :=
    (isCompact_closedBall z (r / 2)).exists_contDiff_cutoff_with_bounds hU hcb2
  refine ⟨V, W₁, η₁, M₁, η₂, M₂, Metric.mem_ball_self (by positivity),
    Metric.ball_subset_ball (by linarith only [hr]), Metric.isOpen_ball,
    Metric.ball_subset_closedBall.trans hcb2,
    hη₁_cd, hM₁, hη₁_bd, hη₁_grad, hη₁_ts,
    fun x hx => interior_subset (hη₁_one (Metric.ball_subset_closedBall hx)),
    hη₂_cd, hM₂, hη₂_bd, hη₂_grad, hη₂_cpt, hη₂_ts,
    fun x hx => interior_subset (hη₂_one (Metric.ball_subset_closedBall hx))⟩

/-- Flat interior chart geometry: around an interior point `z` mapped to `(r, 0)`, the half-ball
`B(z, 6r) ∩ {x | 0 < (g_chart x).fst}` is a flat `0`-Lipschitz chart whose cylinder contains
`B(z, r / 2)`. -/
theorem interior_chart_setup {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (hg_z : g_chart z = WithLp.toLp 2 (r, (0 : EuclideanSpace ℝ (Fin (d - 1))))) :
    (Metric.ball z (6 * r) ∩ {x | 0 < (g_chart x).fst}).IsLipschitzChartWith
        0 g_chart (fun _ => 0) (3 * r) r ∧
    Metric.ball z (r / 2) ⊆ g_chart ⁻¹' normalCylinder (3 * r) r ∧
    Metric.ball z (r / 2) ⊆ Metric.ball z (6 * r) ∩ {x | 0 < (g_chart x).fst} := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let p₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (r, (0 : E))
  have hgz' : g_chart z = p₀ := hg_z
  have hfst_half : ∀ x ∈ Metric.ball z (r / 2), |(g_chart x).fst - r| < r / 2 := fun x hx => by
    have hd_x : ‖g_chart x - p₀‖ < r / 2 := by
      rw [← dist_eq_norm, ← hgz', g_chart.dist_map]
      exact Metric.mem_ball.1 hx
    have h1 : ‖(g_chart x - p₀).fst‖ ≤ ‖g_chart x - p₀‖ :=
      WithLp.norm_fst_le (x := g_chart x - p₀)
    rw [Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt h1 hd_x
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.isLipschitzChartWith_iff]
    refine ⟨by positivity, hr, rfl, LipschitzWith.const 0, fun w hw => ?_⟩
    rw [mem_normalCylinder] at hw
    have hmem_ball : g_chart.symm w ∈ Metric.ball z (6 * r) := by
      rw [Metric.mem_ball, ← g_chart.dist_map, g_chart.apply_symm_apply, hgz', dist_eq_norm]
      have hfst : |(w - p₀).fst| ≤ 4 * r := by
        change |w.fst - r| ≤ 4 * r
        rw [abs_le]
        constructor <;> linarith only [hw.1, hw.2.1, hr]
      have hsnd : ‖(w - p₀).snd‖ < r := by
        change ‖w.snd - 0‖ < r
        simpa only [sub_zero] using hw.2.2
      have hnorm : ‖w - p₀‖ ≤ |(w - p₀).fst| + ‖(w - p₀).snd‖ := by
        have hsq : ‖w - p₀‖ ^ 2 ≤ (|(w - p₀).fst| + ‖(w - p₀).snd‖) ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
          have hnn1 : 0 ≤ |(w - p₀).fst| := abs_nonneg _
          have hnn2 : 0 ≤ ‖(w - p₀).snd‖ := norm_nonneg _
          have hprod : 0 ≤ 2 * |(w - p₀).fst| * ‖(w - p₀).snd‖ := by positivity
          have hexp : (|(w - p₀).fst| + ‖(w - p₀).snd‖) ^ 2 =
              |(w - p₀).fst| ^ 2 + ‖(w - p₀).snd‖ ^ 2 + 2 * |(w - p₀).fst| * ‖(w - p₀).snd‖ := by
            ring
          linarith only [hexp, hprod]
        exact le_of_sq_le_sq hsq (add_nonneg (abs_nonneg _) (norm_nonneg _))
      linarith only [hnorm, hfst, hsnd, hr]
    have hg_eq : (g_chart (g_chart.symm w)).fst = w.fst := by rw [g_chart.apply_symm_apply]
    exact ⟨fun h => hg_eq ▸ h.2,
      fun h => ⟨hmem_ball, show 0 < (g_chart (g_chart.symm w)).fst by rw [hg_eq]; exact h⟩⟩
  · intro x hx
    rw [mem_preimage, mem_normalCylinder]
    have hd_x : ‖g_chart x - p₀‖ < r / 2 := by
      rw [← dist_eq_norm, ← hgz', g_chart.dist_map]
      exact Metric.mem_ball.1 hx
    have hsnd : ‖(g_chart x).snd‖ < r / 2 := by
      have h1 : ‖(g_chart x - p₀).snd‖ ≤ ‖g_chart x - p₀‖ :=
        WithLp.norm_snd_le (x := g_chart x - p₀)
      have heq : (g_chart x - p₀).snd = (g_chart x).snd := by
        change (g_chart x).snd - 0 = (g_chart x).snd; rw [sub_zero]
      rw [heq] at h1
      exact lt_of_le_of_lt h1 hd_x
    have habs := abs_lt.1 (hfst_half x hx)
    refine ⟨by linarith only [habs.1, hr], by linarith only [habs.2, hr],
      by linarith only [hsnd, hr]⟩
  · intro x hx
    have habs := abs_lt.1 (hfst_half x hx)
    exact ⟨Metric.ball_subset_ball (by linarith only [hr]) hx,
      show 0 < (g_chart x).fst by linarith only [habs.1, hr]⟩

/-- Localized boundary `C^{k+2}` chart and nested cutoffs `(η₁, η₂)` around a boundary point
`z ∈ ∂Ω \ Γ_other` disjoint from the closed complementary boundary piece `Γ_other`. -/
theorem boundary_chart_cutoffs {k : ℕ} {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Γ_other : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hclosed : IsClosed Γ_other) {z : EuclideanSpace ℝ (Fin d)}
    (hz_fr : z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hz_not : z ∉ Γ_other) :
    ∃ (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
      (ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (a_c δ : ℝ) (K : ℝ≥0) (L_fl : ℝ)
      (a₀ : EuclideanSpace ℝ (Fin (d - 1)))
      (V : Opens (EuclideanSpace ℝ (Fin d))) (W₁ : Set (EuclideanSpace ℝ (Fin d)))
      (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (M₁ : ℝ)
      (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (M₂ : ℝ),
      0 ≤ L_fl ∧ ContDiff ℝ (k + 2 : ℕ) ψ_loc ∧
      (∀ i, 1 ≤ i → i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl) ∧
      IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
        (fun y => _root_.gradient ψ_loc y) ∧
      (∀ y, ‖_root_.gradient ψ_loc y - a₀‖ ≤ 1 / 4) ∧
      (Ω : Set _).IsLipschitzChartWith K g_chart ψ_loc a_c δ ∧
      z ∈ (V : Set _) ∧ IsOpen W₁ ∧
      ContDiff ℝ ∞ η₁ ∧ 0 ≤ M₁ ∧ (∀ x, |η₁ x| ≤ M₁) ∧ (∀ x, ‖∇ η₁ x‖ ≤ M₁) ∧
      tsupport η₁ ⊆ W₁ ∧ (∀ x ∈ (V : Set _), η₁ x = 1) ∧
      tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ ∧ Disjoint (tsupport η₁) Γ_other ∧
      ContDiff ℝ ∞ η₂ ∧ 0 ≤ M₂ ∧ (∀ x, |η₂ x| ≤ M₂) ∧ (∀ x, ‖∇ η₂ x‖ ≤ M₂) ∧
      tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ ∧ (∀ x ∈ W₁, η₂ x = 1) ∧
      ∀ x ∈ (V ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))),
        ψ_loc (g_chart x).snd < (g_chart x).fst := by
  let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, _, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C_ch, hcent, h0, hcd, _, _, hmatch⟩ := hcharts z hz_fr
  obtain ⟨ψ_loc, δ, K, L_fl, hδ_pos, -, hL_fl, -, -, hψ_cd, -, hψ_bd, hψ_grad, hosc, hchart, -⟩ :=
    exists_localized_profile (k := k) hd hr₀ hM C_ch h0 hcd hmatch
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ _ (-C_ch.center)).trans
      (C_ch.rotation.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)
  let a_c : ℝ := (2 * M + 2) * r₀
  have ha_c : 0 < a_c := by dsimp only [a_c]; positivity
  let U_open : Set (EuclideanSpace ℝ (Fin d)) := (g_chart ⁻¹' normalCylinder a_c δ) ∩ Γ_otherᶜ
  have hU_open : IsOpen U_open :=
    ((isOpen_normalCylinder a_c δ).preimage g_chart.continuous).inter hclosed.isOpen_compl
  have hz_U : z ∈ U_open := by
    refine ⟨?_, hz_not⟩
    rw [mem_preimage, mem_normalCylinder]
    have hgz : g_chart z = 0 := by
      change (euclideanSplitEquiv hd) (C_ch.rotation ((-C_ch.center) +ᵥ z)) = 0
      rw [hcent, vadd_eq_add, neg_add_cancel, map_zero, map_zero]
    have h0fst : (0 : WithLp 2 (ℝ × E)).fst = 0 := rfl
    have h0snd : (0 : WithLp 2 (ℝ × E)).snd = 0 := rfl
    rw [hgz, h0fst, h0snd, norm_zero]
    exact ⟨by linarith only [ha_c], ha_c, hδ_pos⟩
  obtain ⟨V, W₁, η₁, M₁, η₂, M₂, hzV, hVW₁, hW₁_open, hW₁_sub,
    hη₁_cd, hM₁, hη₁_bd, hη₁_grad, hη₁_sub_W₁, hη₁_one_V,
    hη₂_cd, hM₂, hη₂_bd, hη₂_grad, -, hη₂_ts, hη₂_one⟩ :=
    exists_nested_cutoffs_in_open hU_open hz_U
  refine ⟨g_chart, ψ_loc, a_c, δ, K, L_fl, _root_.gradient C_ch.profile 0,
    V, W₁, η₁, M₁, η₂, M₂, hL_fl, hψ_cd, hψ_bd, hψ_grad, hosc, hchart, hzV, hW₁_open,
    hη₁_cd, hM₁, hη₁_bd, hη₁_grad, hη₁_sub_W₁, hη₁_one_V,
    hη₁_sub_W₁.trans (hW₁_sub.trans Set.inter_subset_left),
    Set.disjoint_iff.2 fun x hx => (hW₁_sub (hη₁_sub_W₁ hx.1)).2 hx.2,
    hη₂_cd, hM₂, hη₂_bd, hη₂_grad, hη₂_ts.trans Set.inter_subset_left, hη₂_one, fun x hx => ?_⟩
  have hcyl : g_chart x ∈ normalCylinder a_c δ := (hW₁_sub (hVW₁ hx.1)).1
  have hmem := (Set.isLipschitzChartWith_iff (Ω : Set _) K g_chart ψ_loc a_c δ).1 hchart
  exact (hmem.2.2.2.2 (g_chart x) hcyl).1 (by rw [g_chart.symm_apply_apply]; exact hx.2)

end ChartStepLift

end

end TauCeti.PDE
