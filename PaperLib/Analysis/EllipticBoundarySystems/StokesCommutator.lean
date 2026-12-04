/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesViscosity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart-Localized Sheared Pressure, Divergence, and Body-Force Commutators

This module computes the remaining three sheared cutoff commutators on a localized `C^{k+2}`
boundary chart `(g_chart, ψ_loc)` with nested cutoffs `η₁ ≺ η₂`:

1. Sheared pressure divergence commutator (`exists_sheared_pressure_commutator`).
2. Sheared divergence right-hand side (`exists_sheared_div_rhs`).
3. Sheared body force transport (`exists_sheared_body_force`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti BigOperators NNReal ENorm
open scoped ContDiff InnerProductSpace Gradient NNReal ENNReal

namespace TauCeti.PDE

public section

/-! ### Section 1: Sheared pressure, divergence, and body-force commutators -/

section ShearedCommutators

variable {d : ℕ}

private noncomputable abbrev chartCutFlat
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ_loc)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
  fun z => η₁ (g_chart.symm ((graphFlattening ψ_loc hψ).symm z))

private noncomputable abbrev chartCutShear
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ_loc)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  fun z => shearGrad (_root_.gradient ψ_loc z.snd)
    (_root_.gradient (chartCutFlat g_chart hψ η₁) z)

private theorem measurePreserving_chartPull_halfSpace
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ_loc) :
    MeasurePreserving (fun z => g_chart.symm ((graphFlattening ψ_loc hψ).symm z))
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))
      (volume.restrict (chartEpigraph g_chart hψ : Set _)) :=
  ((coe_normalEpigraph_eq_preimage' hψ) ▸ g_chart.symm.measurePreserving.restrict_preimage
    (chartEpigraph g_chart hψ).isOpen.measurableSet).comp
    (measurePreserving_graphFlattening_symm_halfSpace hψ)

private theorem inner_chartFrame_eq_map
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (v : EuclideanSpace ℝ (Fin d)) (α : Option (Fin (d - 1))) :
    ⟪v, chartFrame g_chart α⟫_ℝ =
      ⟪g_chart.linearIsometryEquiv v,
        halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α⟫_ℝ :=
  (g_chart.linearIsometryEquiv.inner_map_map v (chartFrame g_chart α)).symm.trans
    (congrArg (fun u => ⟪g_chart.linearIsometryEquiv v, u⟫_ℝ)
      (linearIsometryEquiv_chartFrame g_chart α))

private theorem shearDiv_indicator_pointwise
    (a : EuclideanSpace ℝ (Fin (d - 1)))
    (g₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (g' : Fin (d - 1) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (v₀ : ℝ) (v' : Fin (d - 1) → ℝ) (c : ℝ)
    (Svec : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let e := halfSpaceBasis b
    ⟪c • shearGrad a g₀ + v₀ • Svec, e none⟫_ℝ +
        ∑ i : Fin (d - 1), ⟪c • shearGrad a (g' i) + v' i • Svec, e (some i)⟫_ℝ =
      c * shearDiv b a g₀ g' + v₀ * ⟪e none, Svec⟫_ℝ +
        ∑ i : Fin (d - 1), v' i * ⟪e (some i), Svec⟫_ℝ := by
  intro b e
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_comm Svec (e none)]
  have hsum_i : ∑ i : Fin (d - 1),
        ⟪c • shearGrad a (g' i) + v' i • Svec, e (some i)⟫_ℝ =
      c * (∑ i : Fin (d - 1), ⟪(shearGrad a (g' i)).snd, b i⟫_ℝ) +
        ∑ i : Fin (d - 1), v' i * ⟪e (some i), Svec⟫_ℝ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_comm Svec (e (some i))]
    congr 1
    simp [e, WithLp.prod_inner_apply]
  rw [hsum_i, shearDiv_eq_shearGrad]
  have hfst0 : ⟪shearGrad a g₀, e none⟫_ℝ = (shearGrad a g₀).fst := by
    simp [e, WithLp.prod_inner_apply]
  rw [hfst0]
  ring

private theorem sheared_pressure_div_ae {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (w₀ : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w' : Fin (d - 1) →
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let e := halfSpaceBasis b
    let fl := graphFlattening ψ_loc hψ_cd.continuous
    let S := chartCutShear g_chart hψ_cd.continuous η₁
    let v_Ω : SobolevH1Vec Ω := unrotVec g_chart
      (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀)
      (fun i => chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (w' i))
    ∀ᵐ x ∂volume.restrict (Ω : Set _),
      sobolevDivL v_Ω x =
        (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _).indicator
          (fun y =>
            let z := fl (g_chart y)
            η₁ y * shearDiv b (_root_.gradient ψ_loc z.snd) (W1p.gradient w₀ z)
                (fun i => W1p.gradient (w' i) z) +
              W1p.value w₀ z * ⟪e none, S z⟫_ℝ +
              ∑ i : Fin (d - 1), W1p.value (w' i) z * ⟪e (some i), S z⟫_ℝ) x := by
  intro b e fl S v_Ω
  have hcut := isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp
  let pb := chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
  have hrot_none : rotCompL g_chart none v_Ω = pb w₀ := rotCompL_unrotVec g_chart _ _ none
  have hrot_some : ∀ i : Fin (d - 1), rotCompL g_chart (some i) v_Ω = pb (w' i) :=
    fun i => rotCompL_unrotVec g_chart _ _ (some i)
  have hg0 := gradient_chartPullbackTestL_ae hψ_cd hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀
  have hgi := ae_all_iff.2 fun i : Fin (d - 1) =>
    gradient_chartPullbackTestL_ae hψ_cd hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (w' i)
  filter_upwards [sobolevDivL_eq_rot_ae g_chart v_Ω, hg0, hgi] with x hdiv h0 hi
  have hterm0 : ⟪W1p.gradient (rotCompL g_chart none v_Ω) x, chartFrame g_chart none⟫_ℝ =
      ⟪g_chart.linearIsometryEquiv (W1p.gradient (pb w₀) x), e none⟫_ℝ :=
    (congrArg (fun u => ⟪W1p.gradient u x, chartFrame g_chart none⟫_ℝ) hrot_none).trans
      (inner_chartFrame_eq_map g_chart _ none)
  have htermi : ∀ i : Fin (d - 1),
      ⟪W1p.gradient (rotCompL g_chart (some i) v_Ω) x, chartFrame g_chart (some i)⟫_ℝ =
      ⟪g_chart.linearIsometryEquiv (W1p.gradient (pb (w' i)) x), e (some i)⟫_ℝ := fun i =>
    (congrArg (fun u => ⟪W1p.gradient u x, chartFrame g_chart (some i)⟫_ℝ) (hrot_some i)).trans
      (inner_chartFrame_eq_map g_chart _ (some i))
  refine hdiv.trans ((congrArg₂ (· + ·) hterm0 (Finset.sum_congr rfl fun i _ => htermi i)).trans ?_)
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _)
  by_cases hxU : x ∈ U
  · have h0' : g_chart.linearIsometryEquiv (W1p.gradient (pb w₀) x) =
        η₁ x • shearGrad (_root_.gradient ψ_loc (fl (g_chart x)).snd)
            (W1p.gradient w₀ (fl (g_chart x))) +
          W1p.value w₀ (fl (g_chart x)) • g_chart.linearIsometryEquiv (∇ η₁ x) :=
      h0.trans (indicator_of_mem hxU _)
    have hi' : ∀ i : Fin (d - 1), g_chart.linearIsometryEquiv (W1p.gradient (pb (w' i)) x) =
        η₁ x • shearGrad (_root_.gradient ψ_loc (fl (g_chart x)).snd)
            (W1p.gradient (w' i) (fl (g_chart x))) +
          W1p.value (w' i) (fl (g_chart x)) • g_chart.linearIsometryEquiv (∇ η₁ x) := fun i =>
      (hi i).trans (indicator_of_mem hxU _)
    have hfl_symm : g_chart.symm (fl.symm (fl (g_chart x))) = x := by
      rw [Homeomorph.symm_apply_apply, g_chart.symm_apply_apply]
    have hS_eq : g_chart.linearIsometryEquiv (∇ η₁ x) = S (fl (g_chart x)) := by
      have hc := hcut.2 (fl (g_chart x))
      rw [hfl_symm] at hc
      exact hc
    have h0'' : ⟪g_chart.linearIsometryEquiv (W1p.gradient (pb w₀) x), e none⟫_ℝ =
        ⟪η₁ x • shearGrad (_root_.gradient ψ_loc (fl (g_chart x)).snd)
            (W1p.gradient w₀ (fl (g_chart x))) +
          W1p.value w₀ (fl (g_chart x)) • S (fl (g_chart x)), e none⟫_ℝ :=
      congrArg (fun u => ⟪u, e none⟫_ℝ)
        (h0'.trans (congrArg (_ + W1p.value w₀ (fl (g_chart x)) • ·) hS_eq))
    have hsum_rw : ∑ i : Fin (d - 1),
          ⟪g_chart.linearIsometryEquiv (W1p.gradient (pb (w' i)) x), e (some i)⟫_ℝ =
        ∑ i : Fin (d - 1),
          ⟪η₁ x • shearGrad (_root_.gradient ψ_loc (fl (g_chart x)).snd)
              (W1p.gradient (w' i) (fl (g_chart x))) +
            W1p.value (w' i) (fl (g_chart x)) • S (fl (g_chart x)), e (some i)⟫_ℝ :=
      Finset.sum_congr rfl fun i _ =>
        congrArg (fun u => ⟪u, e (some i)⟫_ℝ)
          ((hi' i).trans (congrArg (_ + W1p.value (w' i) (fl (g_chart x)) • ·) hS_eq))
    refine (congrArg₂ (· + ·) h0'' hsum_rw).trans ?_
    rw [indicator_of_mem hxU]
    exact shearDiv_indicator_pointwise (_root_.gradient ψ_loc (fl (g_chart x)).snd)
      (W1p.gradient w₀ (fl (g_chart x))) (fun i => W1p.gradient (w' i) (fl (g_chart x)))
      (W1p.value w₀ (fl (g_chart x))) (fun i => W1p.value (w' i) (fl (g_chart x)))
      (η₁ x) (S (fl (g_chart x)))
  · have h0'' : ⟪g_chart.linearIsometryEquiv (W1p.gradient (pb w₀) x), e none⟫_ℝ = 0 :=
      (congrArg (fun u => ⟪u, e none⟫_ℝ) (h0.trans (indicator_of_notMem hxU _))).trans
        (inner_zero_left _)
    have hsum0 : ∑ i : Fin (d - 1),
          ⟪g_chart.linearIsometryEquiv (W1p.gradient (pb (w' i)) x), e (some i)⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ =>
        (congrArg (fun u => ⟪u, e (some i)⟫_ℝ) ((hi i).trans (indicator_of_notMem hxU _))).trans
          (inner_zero_left _)
    rw [indicator_of_notMem hxU]
    exact (congrArg₂ (· + ·) h0'' hsum0).trans (add_zero 0)

private theorem memLp_shearDiv_w1p
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) 1
      (fun y => _root_.gradient ψ_loc y))
    (w₀ : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w' : Fin (d - 1) →
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    MemLp (fun z =>
      shearDiv (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (_root_.gradient ψ_loc z.snd)
        (W1p.gradient w₀ z) (fun i => W1p.gradient (w' i) z))
      2 (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) := by
  let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  have hmem0 := memLp_shearGrad_w1p hψ_grad w₀
  have hfst0 : MemLp (fun z =>
      (shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w₀ z)).fst) 2
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :=
    (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp_memLp' hmem0
  have hmemi : ∀ i : Fin (d - 1),
      MemLp (fun z => ⟪(shearGrad (_root_.gradient ψ_loc z.snd)
        (W1p.gradient (w' i) z)).snd, b i⟫_ℝ) 2
        (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :=
    fun i => by
      have hsnd : MemLp (fun z =>
          (shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient (w' i) z)).snd) 2
          (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :=
        (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp_memLp'
          (memLp_shearGrad_w1p hψ_grad (w' i))
      exact (memLp_inner_const_left (b i) hsnd).ae_eq
        (Filter.EventuallyEq.of_eq (funext fun z => real_inner_comm _ (b i)))
  have hsum_mem : MemLp (fun z => ∑ i : Fin (d - 1),
      ⟪(shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient (w' i) z)).snd, b i⟫_ℝ) 2
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :=
    (memLp_finsetSum' Finset.univ (fun i _ => hmemi i)).ae_eq
      (Filter.EventuallyEq.of_eq (funext fun z => Finset.sum_apply z _ _))
  exact (hfst0.add hsum_mem).ae_eq
    (Filter.EventuallyEq.of_eq (funext fun z => (shearDiv_eq_shearGrad _ _ _ _).symm))

private theorem sheared_pressure_pairing_eq {k j : ℕ} (hjk : j ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {η₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {W₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (p : Wkp volume Ω 2 j)
    (p_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 j)
    (hp_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value j p_fl z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value j p x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)))
    (w₀ : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w' : Fin (d - 1) →
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let e := halfSpaceBasis b
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let η_fl := chartCutFlat g_chart hψ_cd.continuous η₁
    let S := chartCutShear g_chart hψ_cd.continuous η₁
    let hη_fl_j : IsBoundedContDiff j η_fl :=
      ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1).of_le (by omega)
    let hS_j : ∀ α : Option (Fin (d - 1)), IsBoundedContDiff j (fun z => ⟪e α, S z⟫_ℝ) :=
      fun α => ((isBoundedContDiff_shearCutCoeff hψ_cd hψ_grad hη₁_cd hη₁_supp).1 α).of_le
        (by omega)
    let v_Ω : SobolevH1Vec Ω := unrotVec g_chart
      (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀)
      (fun i => chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (w' i))
    ⟪Wkp.value j p, sobolevDivL v_Ω⟫_ℝ =
      (∫ z in (H : Set _),
        Wkp.value j (wkpBoundedSMulL (Ω := H) j hη_fl_j p_fl) z *
          shearDiv b (_root_.gradient ψ_loc z.snd) (W1p.gradient w₀ z)
            (fun i => W1p.gradient (w' i) z)) +
      (∫ z in (H : Set _),
        Wkp.value j (wkpBoundedSMulL (Ω := H) j (hS_j none) p_fl) z * W1p.value w₀ z) +
      ∑ i : Fin (d - 1),
        ∫ z in (H : Set _),
          Wkp.value j (wkpBoundedSMulL (Ω := H) j (hS_j (some i)) p_fl) z *
            W1p.value (w' i) z := by
  intro b e H η_fl S hη_fl_j hS_j v_Ω
  let fl := graphFlattening ψ_loc hψ_cd.continuous
  have hcut := isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp
  have hdiv_ae := sheared_pressure_div_ae hψ_cd hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀ w'
  let A : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun z =>
    Wkp.value j (wkpBoundedSMulL (Ω := H) j hη_fl_j p_fl) z *
      shearDiv b (_root_.gradient ψ_loc z.snd) (W1p.gradient w₀ z)
        (fun i => W1p.gradient (w' i) z)
  let B : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun z =>
    Wkp.value j (wkpBoundedSMulL (Ω := H) j (hS_j none) p_fl) z * W1p.value w₀ z
  let C : Fin (d - 1) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun i z =>
    Wkp.value j (wkpBoundedSMulL (Ω := H) j (hS_j (some i)) p_fl) z * W1p.value (w' i) z
  have hLHS_ch : ⟪Wkp.value j p, sobolevDivL v_Ω⟫_ℝ =
      ∫ z in (H : Set _), ((A z + B z) + ∑ i : Fin (d - 1), C i z) := by
    refine (L2.inner_def _ _).trans ?_
    have hF0 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) →
          ⟪Wkp.value j p x, sobolevDivL v_Ω x⟫_ℝ = 0 := by
      filter_upwards [hdiv_ae] with x hx hxU
      rw [hx, indicator_of_notMem hxU, inner_zero_right]
    refine (setIntegral_omega_eq_halfSpace_of_chart hchart hF0).trans ?_
    have hdiv_pull := (measurePreserving_chartPull_halfSpace g_chart
        hchart.lipschitzWith.continuous).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hdiv_ae))
    have hM_η_ae := value_wkpBoundedSMulL_ae (Ω := H) j hη_fl_j p_fl
    have hM_S_ae := ae_all_iff.2 fun α => value_wkpBoundedSMulL_ae (Ω := H) j (hS_j α) p_fl
    refine integral_congr_ae ?_
    filter_upwards [hdiv_pull, hp_fl_ae, hM_η_ae, hM_S_ae,
      ae_restrict_mem H.isOpen.measurableSet] with z hdp hpfl hMη hMS hzH
    let x := g_chart.symm (fl.symm z)
    have hxU : x ∈ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) := by
      dsimp only [x, fl]
      rw [coe_chartEpigraph_eq_preimage' hchart.lipschitzWith.continuous, Set.mem_preimage,
        g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
      simp only [ContinuousMap.coe_mk]
      have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
      change ψ_loc z.snd < z.fst + ψ_loc z.snd
      linarith only [hzH']
    dsimp only [A, B, C]
    rw [hMη, hMS none]
    simp_rw [hMS]
    by_cases hxΩ : x ∈ (Ω : Set _)
    · have hdp' := hdp hxΩ
      dsimp only [Function.comp_apply] at hdp'
      have hfl_inv : fl (g_chart x) = z := by
        dsimp only [x]; rw [g_chart.apply_symm_apply]; exact Homeomorph.apply_symm_apply _ z
      rw [indicator_of_mem hxΩ, hdp', indicator_of_mem hxU, hfl_inv, hpfl, indicator_of_mem hxΩ,
        RCLike.inner_apply, starRingEnd_apply, star_trivial]
      change (η_fl z * shearDiv b (_root_.gradient ψ_loc z.snd) (W1p.gradient w₀ z)
            (fun i => W1p.gradient (w' i) z) +
          W1p.value w₀ z * ⟪e none, S z⟫_ℝ +
          ∑ i : Fin (d - 1), W1p.value (w' i) z * ⟪e (some i), S z⟫_ℝ) *
          Wkp.value j p x = _
      by_cases hxt : x ∈ tsupport η₁
      · rw [hη₂_one x (hη₁_sub_W₁ hxt), one_mul, add_mul, add_mul, Finset.sum_mul]
        congr 1
        · congr 1 <;> ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      · have hη₁_0 : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hxt
        have hgrad_η₁_0 : ∇ η₁ x = 0 := by
          have hnhds : η₁ =ᶠ[𝓝 x] Function.const _ (0 : ℝ) :=
            notMem_tsupport_iff_eventuallyEq.1 hxt
          rw [hnhds.gradient_eq, gradient_const]
        have hS0 : S z = 0 := by
          have hc := (hcut.2 z).symm
          change S z = g_chart.linearIsometryEquiv (∇ η₁ x) at hc
          rw [hc, hgrad_η₁_0, map_zero]
        have hη_fl0 : η_fl z = 0 := hη₁_0
        rw [hη_fl0, hS0]
        simp
    · rw [indicator_of_notMem hxΩ, hpfl, indicator_of_notMem hxΩ]
      simp
  have hint_A : Integrable A (volume.restrict (H : Set _)) := by
    simpa only [A, Pi.mul_def] using
      (Lp.memLp (Wkp.value j (wkpBoundedSMulL (Ω := H) j hη_fl_j p_fl))).integrable_mul
        (memLp_shearDiv_w1p (hψ_grad.of_le (by omega)) w₀ w')
  have hint_B : Integrable B (volume.restrict (H : Set _)) := by
    simpa only [B, Pi.mul_def] using
      (Lp.memLp (Wkp.value j (wkpBoundedSMulL (Ω := H) j (hS_j none) p_fl))).integrable_mul
        (Lp.memLp (W1p.value w₀))
  have hint_C : ∀ i : Fin (d - 1), Integrable (C i) (volume.restrict (H : Set _)) := fun i => by
    simpa only [C, Pi.mul_def] using
      (Lp.memLp (Wkp.value j (wkpBoundedSMulL (Ω := H) j (hS_j (some i)) p_fl))).integrable_mul
        (Lp.memLp (W1p.value (w' i)))
  have hsplit : (∫ z in (H : Set _), ((A z + B z) + ∑ i : Fin (d - 1), C i z)) =
      ((∫ z in (H : Set _), A z) + (∫ z in (H : Set _), B z)) +
        ∑ i : Fin (d - 1), ∫ z in (H : Set _), C i z := by
    refine (integral_add (hint_A.add hint_B)
      (integrable_finsetSum Finset.univ fun i _ => hint_C i)).trans ?_
    exact congrArg₂ (· + ·) (integral_add hint_A hint_B)
      (integral_finsetSum Finset.univ fun i _ => hint_C i)
  exact hLHS_ch.trans hsplit

/-- **Sheared pressure divergence commutator**: converts `⟪p, div v_Ω⟫` for a chart-pulled-back
test vector `v_Ω = unrotVec g_chart (chartPullbackTestL η₁ w₀) (chartPullbackTestL η₁ w')` into
the half-space pressure pairing `∫_H p_hat * shearDiv(∇w)` plus lower-order `W^{j,2}(H)`
commutators against `(w₀, w')`. -/
theorem exists_sheared_pressure_commutator {k j : ℕ} (hjk : j ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {η₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {W₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let H := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Wkp volume Ω 2 j) (p_fl : Wkp volume H 2 j),
        (∀ᵐ z ∂volume.restrict (H : Set _),
          Wkp.value j p_fl z =
            (Ω : Set _).indicator (fun x => η₂ x * Wkp.value j p x)
              (g_chart.symm
                ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) →
        ∃ (p_hat : Wkp volume H 2 j)
          (P_comm₀ : Wkp volume H 2 j)
          (P_comm' : Fin (d - 1) → Wkp volume H 2 j),
          ‖p_hat‖ + (‖P_comm₀‖ + ∑ i, ‖P_comm' i‖) ≤ C * ‖p_fl‖ ∧
          (∀ᵐ z ∂volume.restrict (H : Set _),
            Wkp.value j p_hat z =
              (Ω : Set _).indicator (fun x => η₁ x * Wkp.value j p x)
                (g_chart.symm
                  ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) ∧
          ∀ (w₀ : W1p volume H 2) (w' : Fin (d - 1) → W1p volume H 2),
            let v_Ω : SobolevH1Vec Ω := unrotVec g_chart
              (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀)
              (fun i => chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (w' i))
            ⟪Wkp.value j p, sobolevDivL v_Ω⟫_ℝ =
              (∫ z in (H : Set _),
                Wkp.value j p_hat z *
                  shearDiv b (_root_.gradient ψ_loc z.snd) (W1p.gradient w₀ z)
                    (fun i => W1p.gradient (w' i) z)) +
              (∫ z in (H : Set _), Wkp.value j P_comm₀ z * W1p.value w₀ z) +
              ∑ i : Fin (d - 1),
                ∫ z in (H : Set _), Wkp.value j (P_comm' i) z * W1p.value (w' i) z := by
  intro E b H
  let e := halfSpaceBasis b
  let fl := graphFlattening ψ_loc hψ_cd.continuous
  let η_fl : WithLp 2 (ℝ × E) → ℝ := fun z => η₁ (g_chart.symm (fl.symm z))
  let S : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun z => shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z)
  have hη_fl_j : IsBoundedContDiff j η_fl :=
    ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1).of_le (by omega)
  have hS_j : ∀ α : Option (Fin (d - 1)), IsBoundedContDiff j (fun z => ⟪e α, S z⟫_ℝ) :=
    fun α => ((isBoundedContDiff_shearCutCoeff hψ_cd hψ_grad hη₁_cd hη₁_supp).1 α).of_le (by omega)
  let M_η := wkpBoundedSMulL (Ω := H) j hη_fl_j
  let M_S : Option (Fin (d - 1)) → (Wkp volume H 2 j →L[ℝ] Wkp volume H 2 j) :=
    fun α => wkpBoundedSMulL (Ω := H) j (hS_j α)
  let C_tot : ℝ := ‖M_η‖ + ‖M_S none‖ + (∑ i : Fin (d - 1), ‖M_S (some i)‖) + 1
  refine ⟨C_tot, by positivity, fun p p_fl hp_fl_ae => ?_⟩
  refine ⟨M_η p_fl, M_S none p_fl, fun i => M_S (some i) p_fl, ?_, ?_, fun w₀ w' => ?_⟩
  · have h1 := M_η.le_opNorm p_fl
    have h2 := (M_S none).le_opNorm p_fl
    have h3 : ∑ i : Fin (d - 1), ‖M_S (some i) p_fl‖ ≤
        (∑ i : Fin (d - 1), ‖M_S (some i)‖) * ‖p_fl‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (M_S (some i)).le_opNorm p_fl
    calc ‖M_η p_fl‖ + (‖M_S none p_fl‖ + ∑ i : Fin (d - 1), ‖M_S (some i) p_fl‖)
        ≤ ‖M_η‖ * ‖p_fl‖ + (‖M_S none‖ * ‖p_fl‖ +
            (∑ i : Fin (d - 1), ‖M_S (some i)‖) * ‖p_fl‖) :=
          add_le_add h1 (add_le_add h2 h3)
      _ ≤ ‖M_η‖ * ‖p_fl‖ + (‖M_S none‖ * ‖p_fl‖ +
            (∑ i : Fin (d - 1), ‖M_S (some i)‖) * ‖p_fl‖) + 1 * ‖p_fl‖ := by
          linarith only [norm_nonneg p_fl]
      _ = C_tot * ‖p_fl‖ := by dsimp only [C_tot]; ring
  · filter_upwards [value_wkpBoundedSMulL_ae (Ω := H) j hη_fl_j p_fl, hp_fl_ae] with z h1 h2
    rw [h1, h2]
    let x := g_chart.symm (fl.symm z)
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      by_cases hxt : x ∈ tsupport η₁
      · rw [hη₂_one x (hη₁_sub_W₁ hxt), one_mul]
      · have h0 : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hxt
        change η₁ x * (η₂ x * Wkp.value j p x) = η₁ x * Wkp.value j p x
        rw [h0, zero_mul, zero_mul]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, mul_zero]
  · exact sheared_pressure_pairing_eq hjk hψ_cd hψ_grad hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
      hη₁_supp hη₁_sub_W₁ hη₂_one p p_fl hp_fl_ae w₀ w'

private theorem shearDiv_smul_add_grad
    (a : EuclideanSpace ℝ (Fin (d - 1))) (c : ℝ)
    (gradη : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (g : Option (Fin (d - 1)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (v : Option (Fin (d - 1)) → ℝ) :
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let e := halfSpaceBasis b
    shearDiv b a (c • g none + v none • gradη)
        (fun i => c • g (some i) + v (some i) • gradη) =
      c * shearDiv b a (g none) (fun i => g (some i)) +
        ∑ α : Option (Fin (d - 1)), ⟪e α, shearGrad a gradη⟫_ℝ * v α := by
  intro b e
  have hfst : ∀ (x y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (r s : ℝ),
      (r • x + s • y).fst = r * x.fst + s * y.fst := fun _ _ _ _ => rfl
  have hsnd : ∀ (x y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (r s : ℝ),
      (r • x + s • y).snd = r • x.snd + s • y.snd := fun _ _ _ _ => rfl
  rw [shearDiv_eq_shearGrad, shearDiv_eq_shearGrad, shearGrad_add,
    shearGrad_smul, shearGrad_smul, hfst, Fintype.sum_option]
  have hS0 : (shearGrad a gradη).fst = ⟪e none, shearGrad a gradη⟫_ℝ := by
    simp [e, WithLp.prod_inner_apply]
  have hSi : ∀ i : Fin (d - 1),
      ⟪(shearGrad a (c • g (some i) + v (some i) • gradη)).snd, b i⟫_ℝ =
      c * ⟪(shearGrad a (g (some i))).snd, b i⟫_ℝ +
        ⟪e (some i), shearGrad a gradη⟫_ℝ * v (some i) := fun i => by
    rw [shearGrad_add, shearGrad_smul, shearGrad_smul, hsnd,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have h1 : ⟪(shearGrad a gradη).snd, b i⟫_ℝ = ⟪e (some i), shearGrad a gradη⟫_ℝ := by
      simp [e, WithLp.prod_inner_apply, real_inner_comm]
    rw [h1, mul_comm (v (some i))]
  simp_rw [hSi, Finset.sum_add_distrib, ← Finset.mul_sum, hS0]
  ring

private theorem linearIsometryEquiv_fst_eq_inner_chartFrame
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (w : EuclideanSpace ℝ (Fin d)) :
    (g_chart.linearIsometryEquiv w).fst = ⟪w, chartFrame g_chart none⟫_ℝ := by
  have h1 : ⟪g_chart.linearIsometryEquiv w,
      halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) none⟫_ℝ =
      ⟪w, chartFrame g_chart none⟫_ℝ := by
    rw [← linearIsometryEquiv_chartFrame g_chart none,
      g_chart.linearIsometryEquiv.inner_map_map]
  rw [← h1]
  simp [WithLp.prod_inner_apply]

private theorem linearIsometryEquiv_snd_inner_eq_chartFrame
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin (d - 1)) :
    ⟪(g_chart.linearIsometryEquiv w).snd, EuclideanSpace.basisFun (Fin (d - 1)) ℝ i⟫_ℝ =
      ⟪w, chartFrame g_chart (some i)⟫_ℝ := by
  have h1 : ⟪g_chart.linearIsometryEquiv w,
      halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (some i)⟫_ℝ =
      ⟪w, chartFrame g_chart (some i)⟫_ℝ := by
    rw [← linearIsometryEquiv_chartFrame g_chart (some i),
      g_chart.linearIsometryEquiv.inner_map_map]
  rw [← h1]
  simp [WithLp.prod_inner_apply]

private theorem sheared_div_u_fl_on_ae {k j : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₂ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂)
    (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_supp : tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {W₁ : Set (EuclideanSpace ℝ (Fin d))} (hW₁_open : IsOpen W₁)
    (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (U : SobolevHkVec Ω (j + 1)) (g : Wkp volume Ω 2 (j + 1))
    (u_fl : Option (Fin (d - 1)) →
      Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (g_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hdiv : sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U) = Wkp.value (j + 1) g)
    (hu_fl_ae : ∀ α : Option (Fin (d - 1)), ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (j + 1) (u_fl α) z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) (rotCompL g_chart α U) x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)))
    (hg_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (j + 1) g_fl z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) g x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) :
    ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z) ∈ W₁ →
        shearDiv (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (_root_.gradient ψ_loc z.snd)
            (W1p.gradient (Wkp.firstOrder j (u_fl none)) z)
            (fun i => W1p.gradient (Wkp.firstOrder j (u_fl (some i))) z) =
          Wkp.value (j + 1) g_fl z := by
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U
  have hrot_cast : ∀ α : Option (Fin (d - 1)),
      Wkp.firstOrder j (rotCompL g_chart α U) = rotCompL g_chart α u₁ := fun α =>
    rotCompL_sobolevHkVecCastLEL_one g_chart j α U
  have hu_fl1_eq : ∀ α : Option (Fin (d - 1)),
      Wkp.firstOrder j (u_fl α) =
        chartForwardLocalizeL hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_supp
          (Wkp.firstOrder j (rotCompL g_chart α U)) := fun α => by
    refine W1p.ext_value (Lp.ext ?_)
    have hv2 := value_chartForwardLocalizeL_ae hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
      hη₂_supp (Wkp.firstOrder j (rotCompL g_chart α U))
    filter_upwards [hu_fl_ae α, hv2] with z h1 h2
    rw [Wkp.value_firstOrder, h1, h2, Wkp.value_firstOrder]
  have hmp_ch := measurePreserving_chartPull_halfSpace g_chart hchart.lipschitzWith.continuous
  have hdiv_pull := hmp_ch.quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1
      (sobolevDivL_eq_rot_ae g_chart u₁)))
  have hdiv_g_pull := hmp_ch.quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.ext_iff.1 hdiv)))
  have hgu_on := ae_all_iff.2 fun α =>
    gradient_chartForwardLocalizeL_on_ae hψ_cd hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
      hη₂_supp hW₁_open hη₂_one (Wkp.firstOrder j (rotCompL g_chart α U))
  filter_upwards [hdiv_pull, hdiv_g_pull, hgu_on, hg_fl_ae,
    ae_restrict_mem H.isOpen.measurableSet] with z hdp hdg hgu hgfl hzH hxW
  let x := g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z)
  have hxU : x ∈ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) := by
    dsimp only [x]
    rw [coe_chartEpigraph_eq_preimage' hchart.lipschitzWith.continuous, Set.mem_preimage,
      g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
    simp only [ContinuousMap.coe_mk]
    have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
    change ψ_loc z.snd < z.fst + ψ_loc z.snd
    linarith only [hzH']
  have hxη₂ : x ∈ tsupport η₂ :=
    subset_tsupport η₂ (by rw [Function.mem_support, hη₂_one x hxW]; exact one_ne_zero)
  have hxΩ : x ∈ (Ω : Set _) :=
    mem_omega_of_mem_chartEpigraph_tsupport hchart hη₂_supp hxU hxη₂
  have hdp' : sobolevDivL u₁ x =
      ⟪W1p.gradient (rotCompL g_chart none u₁) x, chartFrame g_chart none⟫_ℝ +
        ∑ i : Fin (d - 1),
          ⟪W1p.gradient (rotCompL g_chart (some i) u₁) x, chartFrame g_chart (some i)⟫_ℝ :=
    hdp hxΩ
  have hdg' : sobolevDivL u₁ x = Wkp.value (j + 1) g x := hdg hxΩ
  have hgfl' : Wkp.value (j + 1) g_fl z = Wkp.value (j + 1) g x := by
    rw [hgfl, indicator_of_mem hxΩ, hη₂_one x hxW, one_mul]
  have hgu_eq : ∀ α : Option (Fin (d - 1)),
      shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient (Wkp.firstOrder j (u_fl α)) z) =
        g_chart.linearIsometryEquiv (W1p.gradient (rotCompL g_chart α u₁) x) := fun α =>
    (congrArg (fun u => shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient u z))
      (hu_fl1_eq α)).trans
      ((hgu α hxW).2.trans
        (congrArg (fun u => g_chart.linearIsometryEquiv (W1p.gradient u x)) (hrot_cast α)))
  have h0 : (shearGrad (_root_.gradient ψ_loc z.snd)
      (W1p.gradient (Wkp.firstOrder j (u_fl none)) z)).fst =
      ⟪W1p.gradient (rotCompL g_chart none u₁) x, chartFrame g_chart none⟫_ℝ :=
    (congrArg Prod.fst (congrArg WithLp.ofLp (hgu_eq none))).trans
      (linearIsometryEquiv_fst_eq_inner_chartFrame g_chart _)
  have hi : ∀ i : Fin (d - 1),
      ⟪(shearGrad (_root_.gradient ψ_loc z.snd)
        (W1p.gradient (Wkp.firstOrder j (u_fl (some i))) z)).snd,
        EuclideanSpace.basisFun (Fin (d - 1)) ℝ i⟫_ℝ =
      ⟪W1p.gradient (rotCompL g_chart (some i) u₁) x, chartFrame g_chart (some i)⟫_ℝ := fun i =>
    (congrArg (fun v => ⟪v.snd, EuclideanSpace.basisFun (Fin (d - 1)) ℝ i⟫_ℝ)
      (hgu_eq (some i))).trans
      (linearIsometryEquiv_snd_inner_eq_chartFrame g_chart _ i)
  refine (shearDiv_eq_shearGrad _ _ _ _).trans ?_
  refine (congrArg₂ (· + ·) h0 (Finset.sum_congr rfl fun i _ => hi i)).trans ?_
  exact (hdp'.symm.trans hdg').trans hgfl'.symm

private theorem sheared_div_rhs_ae {k j : ℕ} (hjk : j ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ M₂ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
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
    (U : SobolevHkVec Ω (j + 1)) (g : Wkp volume Ω 2 (j + 1))
    (u_fl : Option (Fin (d - 1)) →
      Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (g_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (j + 1))
    (hdiv : sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U) = Wkp.value (j + 1) g)
    (hu_fl_ae : ∀ α : Option (Fin (d - 1)), ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (j + 1) (u_fl α) z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) (rotCompL g_chart α U) x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)))
    (hg_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (j + 1) g_fl z =
        (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) g x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) :
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let e := halfSpaceBasis b
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let η_fl := chartCutFlat g_chart hψ_cd.continuous η₁
    let S := chartCutShear g_chart hψ_cd.continuous η₁
    let hη_fl_j1 : IsBoundedContDiff (j + 1) η_fl :=
      ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1).of_le (by omega)
    let hS_j1 : ∀ α : Option (Fin (d - 1)), IsBoundedContDiff (j + 1) (fun z => ⟪e α, S z⟫_ℝ) :=
      fun α => ((isBoundedContDiff_shearCutCoeff hψ_cd hψ_grad hη₁_cd hη₁_supp).1 α).of_le
        (by omega)
    let g_hat : Wkp volume H 2 (j + 1) :=
      wkpBoundedSMulL (Ω := H) (j + 1) hη_fl_j1 g_fl +
        ∑ α : Option (Fin (d - 1)), wkpBoundedSMulL (Ω := H) (j + 1) (hS_j1 α) (u_fl α)
    ∀ᵐ z ∂volume.restrict (H : Set _),
      shearDiv b (_root_.gradient ψ_loc z.snd)
        (W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
          (Wkp.firstOrder j (rotCompL g_chart none U))) z)
        (fun i => W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
          hη₁_supp (Wkp.firstOrder j (rotCompL g_chart (some i) U))) z) =
        Wkp.value (j + 1) g_hat z := by
  intro b e H η_fl S hη_fl_j1 hS_j1 g_hat
  let fl := graphFlattening ψ_loc hψ_cd.continuous
  have hη_fl_1 : IsBoundedContDiff 1 η_fl :=
    ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1).of_le (by omega)
  have hu_hat_eq : ∀ α : Option (Fin (d - 1)),
      chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
        (Wkp.firstOrder j (rotCompL g_chart α U)) =
      w1pBoundedSMulL (Ω := H) hη_fl_1 (Wkp.firstOrder j (u_fl α)) := fun α =>
    chartForwardLocalizeL_eq_w1pBoundedSMulL hjk hψ_cd hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
      hη₁_supp hη₁_sub_W₁ hη₂_one (rotCompL g_chart α U) (u_fl α) (hu_fl_ae α)
  have hon := sheared_div_u_fl_on_ae hψ_cd hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_supp
    hW₁_open hη₂_one U g u_fl g_fl hdiv hu_fl_ae hg_fl_ae
  have hgrad_hat := ae_all_iff.2 fun α =>
    gradient_w1pBoundedSMulL_ae (Ω := H) hη_fl_1 (Wkp.firstOrder j (u_fl α))
  have hg_hat_lp : Wkp.value (j + 1) g_hat =
      Wkp.value (j + 1) (wkpBoundedSMulL (Ω := H) (j + 1) hη_fl_j1 g_fl) +
        ∑ α : Option (Fin (d - 1)),
          Wkp.value (j + 1) (wkpBoundedSMulL (Ω := H) (j + 1) (hS_j1 α) (u_fl α)) := by
    simp only [g_hat, ← Wkp.valueL_apply, map_add, map_sum]
  have hM_η_ae := value_wkpBoundedSMulL_ae (Ω := H) (j + 1) hη_fl_j1 g_fl
  have hM_S_ae := ae_all_iff.2 fun α =>
    value_wkpBoundedSMulL_ae (Ω := H) (j + 1) (hS_j1 α) (u_fl α)
  have hsum_lp := Lp.coeFn_finsetSum Finset.univ (fun α : Option (Fin (d - 1)) =>
    Wkp.value (j + 1) (wkpBoundedSMulL (Ω := H) (j + 1) (hS_j1 α) (u_fl α)))
  have hadd_lp := Lp.coeFn_add
    (Wkp.value (j + 1) (wkpBoundedSMulL (Ω := H) (j + 1) hη_fl_j1 g_fl))
    (∑ α : Option (Fin (d - 1)),
      Wkp.value (j + 1) (wkpBoundedSMulL (Ω := H) (j + 1) (hS_j1 α) (u_fl α)))
  filter_upwards [hon, hgrad_hat, hM_η_ae, hM_S_ae, hsum_lp, hadd_lp]
    with z hz_on hgh hMη hMS hsum hadd
  have hRHS : Wkp.value (j + 1) g_hat z =
      η_fl z * Wkp.value (j + 1) g_fl z +
        ∑ α : Option (Fin (d - 1)), ⟪e α, S z⟫_ℝ * Wkp.value (j + 1) (u_fl α) z := by
    rw [hg_hat_lp, hadd, Pi.add_apply, hsum, Finset.sum_apply, hMη]
    congr 1
    exact Finset.sum_congr rfl fun α _ => hMS α
  have hLHS : shearDiv b (_root_.gradient ψ_loc z.snd)
        (W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
          (Wkp.firstOrder j (rotCompL g_chart none U))) z)
        (fun i => W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
          hη₁_supp (Wkp.firstOrder j (rotCompL g_chart (some i) U))) z) =
      η_fl z * shearDiv b (_root_.gradient ψ_loc z.snd)
          (W1p.gradient (Wkp.firstOrder j (u_fl none)) z)
          (fun i => W1p.gradient (Wkp.firstOrder j (u_fl (some i))) z) +
        ∑ α : Option (Fin (d - 1)), ⟪e α, S z⟫_ℝ * Wkp.value (j + 1) (u_fl α) z := by
    have h0 := (congrArg (fun u => W1p.gradient u z) (hu_hat_eq none)).trans (hgh none)
    have hi : ∀ i : Fin (d - 1),
        W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
          (Wkp.firstOrder j (rotCompL g_chart (some i) U))) z =
        η_fl z • W1p.gradient (Wkp.firstOrder j (u_fl (some i))) z +
          W1p.value (Wkp.firstOrder j (u_fl (some i))) z • ∇ η_fl z := fun i =>
      (congrArg (fun u => W1p.gradient u z) (hu_hat_eq (some i))).trans (hgh (some i))
    refine (congrArg₂ (shearDiv b (_root_.gradient ψ_loc z.snd)) h0 (funext hi)).trans ?_
    simpa only [Wkp.value_firstOrder] using shearDiv_smul_add_grad (_root_.gradient ψ_loc z.snd)
      (η_fl z) (∇ η_fl z) (fun α => W1p.gradient (Wkp.firstOrder j (u_fl α)) z)
      (fun α => W1p.value (Wkp.firstOrder j (u_fl α)) z)
  refine hLHS.trans ((congrArg (· + _) ?_).trans hRHS.symm)
  by_cases hxW : g_chart.symm (fl.symm z) ∈ W₁
  · exact congrArg (η_fl z * ·) (hz_on hxW)
  · have hη_fl0 : η_fl z = 0 :=
      show η₁ (g_chart.symm (fl.symm z)) = 0 from
        image_eq_zero_of_notMem_tsupport fun hm => hxW (hη₁_sub_W₁ hm)
    rw [hη_fl0, zero_mul, zero_mul]

/-- **Sheared divergence RHS**: for `U ∈ H^{j+1}(Ω; ℝ^d)` (`j ≤ k`) with `div U = g` and
forward lifts `(u_fl, g_fl)` via `η₂`, the sheared divergence of the `η₁`-localized velocity
equals `Wkp.value (j + 1) g_hat` a.e. for an explicit `g_hat ∈ W^{j+1,2}(H)` bounded linearly
by `‖g_fl‖ + ∑ α, ‖u_fl α‖`. -/
theorem exists_sheared_div_rhs {k j : ℕ} (hjk : j ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ M₂ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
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
    (hη₁_sub_W₁ : tsupport η₁ ⊆ W₁) (hη₂_one : ∀ x ∈ W₁, η₂ x = 1) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let H := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : SobolevHkVec Ω (j + 1)) (g : Wkp volume Ω 2 (j + 1))
        (u_fl : Option (Fin (d - 1)) → Wkp volume H 2 (j + 1))
        (g_fl : Wkp volume H 2 (j + 1)),
        sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ j + 1 by omega) U) = Wkp.value (j + 1) g →
        (∀ α : Option (Fin (d - 1)), ∀ᵐ z ∂volume.restrict (H : Set _),
          Wkp.value (j + 1) (u_fl α) z =
            (Ω : Set _).indicator
              (fun x => η₂ x * Wkp.value (j + 1) (rotCompL g_chart α U) x)
              (g_chart.symm
                ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) →
        (∀ᵐ z ∂volume.restrict (H : Set _),
          Wkp.value (j + 1) g_fl z =
            (Ω : Set _).indicator (fun x => η₂ x * Wkp.value (j + 1) g x)
              (g_chart.symm
                ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) →
        ∃ g_hat : Wkp volume H 2 (j + 1),
          ‖g_hat‖ ≤ C * (‖g_fl‖ + ∑ α, ‖u_fl α‖) ∧
          ∀ᵐ z ∂volume.restrict (H : Set _),
            shearDiv b (_root_.gradient ψ_loc z.snd)
              (W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
                (Wkp.firstOrder j (rotCompL g_chart none U))) z)
              (fun i => W1p.gradient (chartForwardLocalizeL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad
                hη₁_supp (Wkp.firstOrder j (rotCompL g_chart (some i) U))) z) =
              Wkp.value (j + 1) g_hat z := by
  intro E b H
  let e := halfSpaceBasis b
  let fl := graphFlattening ψ_loc hψ_cd.continuous
  let η_fl : WithLp 2 (ℝ × E) → ℝ := fun z => η₁ (g_chart.symm (fl.symm z))
  let S : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun z => shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z)
  have hη_fl_j1 : IsBoundedContDiff (j + 1) η_fl :=
    ((isBoundedContDiff_chartCutoff hψ_cd hη₁_cd hη₁_supp).1).of_le (by omega)
  have hS_j1 : ∀ α : Option (Fin (d - 1)), IsBoundedContDiff (j + 1) (fun z => ⟪e α, S z⟫_ℝ) :=
    fun α => ((isBoundedContDiff_shearCutCoeff hψ_cd hψ_grad hη₁_cd hη₁_supp).1 α).of_le (by omega)
  let M_η := wkpBoundedSMulL (Ω := H) (j + 1) hη_fl_j1
  let M_S : Option (Fin (d - 1)) → (Wkp volume H 2 (j + 1) →L[ℝ] Wkp volume H 2 (j + 1)) :=
    fun α => wkpBoundedSMulL (Ω := H) (j + 1) (hS_j1 α)
  let C_tot : ℝ := max ‖M_η‖ (∑ α : Option (Fin (d - 1)), ‖M_S α‖) + 1
  refine ⟨C_tot, by positivity, fun U g u_fl g_fl hdiv hu_fl_ae hg_fl_ae => ?_⟩
  let g_hat : Wkp volume H 2 (j + 1) :=
    M_η g_fl + ∑ α : Option (Fin (d - 1)), M_S α (u_fl α)
  refine ⟨g_hat, ?_, ?_⟩
  · have h1 : ‖M_η g_fl‖ ≤ ‖M_η‖ * ‖g_fl‖ := M_η.le_opNorm g_fl
    have h2 : ‖∑ α : Option (Fin (d - 1)), M_S α (u_fl α)‖ ≤
        (∑ α : Option (Fin (d - 1)), ‖M_S α‖) * (∑ α : Option (Fin (d - 1)), ‖u_fl α‖) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun α _ => (M_S α).le_opNorm (u_fl α)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ => ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun β _ => norm_nonneg (u_fl β)) (Finset.mem_univ α))
        (norm_nonneg _)
    have h3 : ‖g_hat‖ ≤ ‖M_η‖ * ‖g_fl‖ +
        (∑ α : Option (Fin (d - 1)), ‖M_S α‖) * (∑ α : Option (Fin (d - 1)), ‖u_fl α‖) :=
      (norm_add_le _ _).trans (add_le_add h1 h2)
    have hmax1 : ‖M_η‖ ≤ C_tot := by
      dsimp only [C_tot]; linarith only [le_max_left ‖M_η‖ (∑ α : Option (Fin (d - 1)), ‖M_S α‖)]
    have hmax2 : ∑ α : Option (Fin (d - 1)), ‖M_S α‖ ≤ C_tot := by
      dsimp only [C_tot]; linarith only [le_max_right ‖M_η‖ (∑ α : Option (Fin (d - 1)), ‖M_S α‖)]
    have hnn1 : 0 ≤ ‖g_fl‖ := norm_nonneg _
    have hnn2 : 0 ≤ ∑ α : Option (Fin (d - 1)), ‖u_fl α‖ :=
      Finset.sum_nonneg fun α _ => norm_nonneg _
    calc ‖g_hat‖
        ≤ ‖M_η‖ * ‖g_fl‖ +
            (∑ α : Option (Fin (d - 1)), ‖M_S α‖) * (∑ α : Option (Fin (d - 1)), ‖u_fl α‖) := h3
      _ ≤ C_tot * ‖g_fl‖ + C_tot * (∑ α : Option (Fin (d - 1)), ‖u_fl α‖) :=
          add_le_add (mul_le_mul_of_nonneg_right hmax1 hnn1)
            (mul_le_mul_of_nonneg_right hmax2 hnn2)
      _ = C_tot * (‖g_fl‖ + ∑ α : Option (Fin (d - 1)), ‖u_fl α‖) := by ring
  · exact sheared_div_rhs_ae hjk hψ_cd hψ_grad hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
      η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_supp hW₁_open hη₁_sub_W₁ hη₂_one U g u_fl g_fl
      hdiv hu_fl_ae hg_fl_ae

private theorem sheared_body_force_comp_eq {j : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (f_s : Wkp volume Ω 2 j)
    (f_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 j)
    (hf_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value j f_fl z =
        (Ω : Set _).indicator (fun x => η₁ x * Wkp.value j f_s x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)))
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    ⟪Wkp.value j f_s,
      W1p.value (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w)⟫_ℝ =
    ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value j f_fl z * W1p.value w z := by
  refine (L2.inner_def _ _).trans ?_
  have hvp := value_chartPullbackTestL_ae hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w
  have hF0 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      x ∉ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) →
        ⟪Wkp.value j f_s x,
          W1p.value (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w) x⟫_ℝ =
          0 := by
    filter_upwards [hvp] with x hx hxU
    rw [hx, indicator_of_notMem hxU, inner_zero_right]
  refine (setIntegral_omega_eq_halfSpace_of_chart hchart hF0).trans ?_
  have hvp_pull := (measurePreserving_chartPull_halfSpace g_chart
      hchart.lipschitzWith.continuous).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hvp))
  refine integral_congr_ae ?_
  filter_upwards [hvp_pull, hf_ae,
    ae_restrict_mem (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0).isOpen.measurableSet]
    with z hv hfa hzH
  let x := g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)
  have hxU : x ∈ (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) := by
    dsimp only [x]
    rw [coe_chartEpigraph_eq_preimage' hchart.lipschitzWith.continuous, Set.mem_preimage,
      g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
    simp only [ContinuousMap.coe_mk]
    have hzH' : 0 < z.fst := by simpa [mem_normalHalfSpace] using hzH
    change ψ_loc z.snd < z.fst + ψ_loc z.snd
    linarith only [hzH']
  rw [hfa]
  by_cases hxΩ : x ∈ (Ω : Set _)
  · have hv' := hv hxΩ
    have hfl_inv : graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x) = z := by
      dsimp only [x]
      rw [g_chart.apply_symm_apply]
      exact Homeomorph.apply_symm_apply _ z
    rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, hv', indicator_of_mem hxU, hfl_inv,
      RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, zero_mul]

/-- **Sheared body force transport**: lifts a vector force `f ∈ H^j(Ω; ℝ^d)` (`j ≤ k`) via `η₁`
into rotated half-space components `(f_hat₀, f_hat') ∈ W^{j,2}(H)` matching the `L²` pairing
against any chart-pulled-back test vector `v_Ω`. -/
theorem exists_sheared_body_force {k j : ℕ} (hjk : j ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₁ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 →
      ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₁ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₁_cd : ContDiff ℝ ∞ η₁)
    (hM₁ : 0 ≤ M₁) (hη₁_bd : ∀ x, |η₁ x| ≤ M₁)
    (hη₁_grad : ∀ x, ‖∇ η₁ x‖ ≤ M₁)
    (hη₁_supp : tsupport η₁ ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let H := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ f : SobolevHkVec Ω j,
        ∃ (f_hat₀ : Wkp volume H 2 j) (f_hat' : Fin (d - 1) → Wkp volume H 2 j),
          ‖f_hat₀‖ + ∑ i, ‖f_hat' i‖ ≤ C * ‖f‖ ∧
          ∀ (w₀ : W1p volume H 2) (w' : Fin (d - 1) → W1p volume H 2),
            let v_Ω : SobolevH1Vec Ω := unrotVec g_chart
              (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀)
              (fun i => chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (w' i))
            ⟪sobolevHkVecCastLEL (Nat.zero_le j) f, sobolevH1VecValueL v_Ω⟫_ℝ =
              (∫ z in (H : Set _), Wkp.value j f_hat₀ z * W1p.value w₀ z) +
              ∑ i : Fin (d - 1),
                ∫ z in (H : Set _), Wkp.value j (f_hat' i) z * W1p.value (w' i) z := by
  intro E H
  refine (exists_chart_forward_lift_wkp (by omega : j ≤ k + 2) hL_fl hψ_cd hψ_bd hchart
    η₁ hη₁_cd hη₁_supp).elim fun C_fwd ⟨hC_fwd, hfwd⟩ => ?_
  let C_rot : ℝ := ∑ α : Option (Fin (d - 1)), ‖rotCompL (X := Wkp volume Ω 2 j) g_chart α‖
  refine ⟨C_fwd * (C_rot + 1) + 1, by positivity, fun f => ?_⟩
  have hlift : ∀ α : Option (Fin (d - 1)),
      ∃ u_fl : Wkp volume H 2 j,
        ‖u_fl‖ ≤ C_fwd * ‖rotCompL g_chart α f‖ ∧
        ∀ᵐ z ∂volume.restrict (H : Set _),
          Wkp.value j u_fl z =
            (Ω : Set _).indicator (fun x => η₁ x * Wkp.value j (rotCompL g_chart α f) x)
              (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) :=
    fun α => hfwd (rotCompL g_chart α f)
  choose f_hat hf_bd hf_ae using hlift
  refine ⟨f_hat none, fun i => f_hat (some i), ?_, fun w₀ w' => ?_⟩
  · have hsum : ‖f_hat none‖ + ∑ i : Fin (d - 1), ‖f_hat (some i)‖ =
        ∑ α : Option (Fin (d - 1)), ‖f_hat α‖ :=
      (Fintype.sum_option (fun α : Option (Fin (d - 1)) => ‖f_hat α‖)).symm
    rw [hsum]
    calc ∑ α : Option (Fin (d - 1)), ‖f_hat α‖
        ≤ ∑ α : Option (Fin (d - 1)), C_fwd * ‖rotCompL g_chart α f‖ :=
          Finset.sum_le_sum fun α _ => hf_bd α
      _ ≤ ∑ α : Option (Fin (d - 1)),
            C_fwd * (‖rotCompL (X := Wkp volume Ω 2 j) g_chart α‖ * ‖f‖) :=
          Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_left ((rotCompL g_chart α).le_opNorm f) hC_fwd.le
      _ = (C_fwd * C_rot) * ‖f‖ := by
          dsimp only [C_rot]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ ≤ (C_fwd * (C_rot + 1) + 1) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (by rw [mul_add, mul_one]; linarith only [hC_fwd]) (norm_nonneg f)
  · intro v_Ω
    have hrot_f : ∀ α : Option (Fin (d - 1)),
        rotCompL g_chart α (sobolevHkVecCastLEL (Nat.zero_le j) f) =
          Wkp.value j (rotCompL g_chart α f) := fun α => by
      have hcast : sobolevHkVecCastLEL (Nat.zero_le j) f =
          WithLp.toLp 2 fun i => Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) j (f i) := by
        refine PiLp.ext fun i => ?_
        simp only [sobolevHkVecCastLEL_apply, Wkp.valueL_apply]
        have h := value_wkpCastLEL (Nat.zero_le j) (f i)
        rw [Wkp.value_zero] at h
        exact h
      exact (congrArg (rotCompL g_chart α) hcast).trans
        ((rotCompL_piLpMap g_chart (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) j) α
          f).symm.trans (Wkp.valueL_apply j _))
    have hrot_v_none : rotCompL g_chart none (sobolevH1VecValueL v_Ω) =
        W1p.value (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp w₀) :=
      (rotCompL_sobolevH1VecValueL g_chart none v_Ω).trans
        (congrArg W1p.value (rotCompL_unrotVec g_chart _ _ none))
    have hrot_v_some : ∀ i : Fin (d - 1),
        rotCompL g_chart (some i) (sobolevH1VecValueL v_Ω) =
          W1p.value (chartPullbackTestL hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp (w' i)) :=
      fun i =>
        (rotCompL_sobolevH1VecValueL g_chart (some i) v_Ω).trans
          (congrArg W1p.value (rotCompL_unrotVec g_chart _ _ (some i)))
    rw [sum_inner_eq_rotCompL g_chart, hrot_f none, hrot_v_none,
      sheared_body_force_comp_eq hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
        (rotCompL g_chart none f) (f_hat none) (hf_ae none) w₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrot_f (some i), hrot_v_some i]
    exact sheared_body_force_comp_eq hchart η₁ hη₁_cd hM₁ hη₁_bd hη₁_grad hη₁_supp
      (rotCompL g_chart (some i) f) (f_hat (some i)) (hf_ae (some i)) (w' i)

end ShearedCommutators

end

end TauCeti.PDE
