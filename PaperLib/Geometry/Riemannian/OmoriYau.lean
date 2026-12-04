/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.OmoriYauBarrier
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.BusemannFunction
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Geometric Omori–Yau Hessian Maximum Principle under Curvature Decay

This module develops the cut-locus-free geometric realization of the Omori–Yau Hessian maximum
principle on complete Riemannian manifolds under radial sectional curvature decay and
iterated-logarithm scalar curvature decay, building on the Pigola–Rigoli–Setti barrier engine in
`PaperLib.Geometry.Riemannian.OmoriYauBarrier`.

## Main declarations

* `TauCeti.Manifold.exists_sectionalCurvature_ge_of_scalarCurvature_ge_of_le`:
  pointwise scalar-to-sectional curvature lower bound bridge under a uniform sectional curvature
  upper bound `K₀`.
* `TauCeti.Manifold.exists_omoriYau_hessian_sequence_of_radialSectionalCurvature_ge`:
  cut-locus-free Omori–Yau Hessian maximum principle on complete Riemannian manifolds with radial
  sectional curvature bounded below by `-B² G(r)` for a PRS comparison function `G`.
* `TauCeti.Manifold.exists_omoriYau_hessian_sequence_of_scalarCurvature_iteratedLog_decay`:
  specialization to upper-bounded sectional curvature and iterated-logarithm scalar curvature decay.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Real Set
  Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Pointwise scalar-to-sectional lower bound bridge -/

section CurvatureOmoriYau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise scalar-to-sectional lower bound bridge.** On a smooth Riemannian manifold of
dimension `m ≥ 2`, if all sectional curvatures at `x` are bounded above by `K₀` and the scalar
curvature satisfies `S_lb ≤ S(x)`, then every tangent two-plane at `x` has sectional curvature at
least `(S_lb - (m (m - 1) - 2) K₀) / 2`. -/
theorem exists_sectionalCurvature_ge_of_scalarCurvature_ge_of_le
    (hm : 2 ≤ Module.finrank ℝ E) {x : M} {K₀ S_lb : ℝ}
    (hK_le : ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ K₀)
    (hS_ge : S_lb ≤ (leviCivitaConnection I M).scalarCurvature x)
    (u v : TangentSpace I x) (huv : LinearIndependent ℝ ![u, v]) :
    (S_lb - ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) - 2) * K₀) / 2 ≤
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v := by
  let cov := leviCivitaConnection I M
  have hcov : cov.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) :=
    isMetricCompatible_leviCivitaConnection I
  have hu_ne : u ≠ 0 := huv.ne_zero 0
  set e₀ : TangentSpace I x := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := norm_smul_inv_norm hu_ne
  set w : TangentSpace I x := v - inner ℝ e₀ v • e₀
  have hw_orth : inner ℝ e₀ w = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = (inner ℝ e₀ v * ‖u‖⁻¹) • u := by
      have hv1 : v = inner ℝ e₀ v • e₀ := sub_eq_zero.mp hw0
      calc v = inner ℝ e₀ v • (‖u‖⁻¹ • u) := hv1
        _ = (inner ℝ e₀ v * ‖u‖⁻¹) • u := smul_smul _ _ _
    exact (LinearIndependent.pair_iff' hu_ne).mp huv (inner ℝ e₀ v * ‖u‖⁻¹) hv_eq.symm
  set e₁ : TangentSpace I x := ‖w‖⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := norm_smul_inv_norm hw_ne
  have he01_orth : inner ℝ e₀ e₁ = 0 := by
    rw [real_inner_smul_right, hw_orth, mul_zero]
  have hK_eq : cov.sectionalCurvature hcov x u v = cov.sectionalCurvature hcov x e₀ e₁ := by
    have h1 := cov.sectionalCurvature_smul_smul hcov x u v ‖u‖⁻¹ 1
      (inv_ne_zero (norm_ne_zero_iff.mpr hu_ne)) one_ne_zero
    rw [one_smul] at h1
    have h2 := cov.sectionalCurvature_add_smul_right hcov x e₀ v (-inner ℝ e₀ v)
    have hw_eq : v + (-inner ℝ e₀ v) • e₀ = w := by simp [w, sub_eq_add_neg]
    rw [hw_eq] at h2
    have h3 := cov.sectionalCurvature_smul_smul hcov x e₀ w 1 ‖w‖⁻¹
      one_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne))
    rw [one_smul] at h3
    exact h1.symm.trans (h2.symm.trans h3.symm)
  let pair : Fin 2 → TangentSpace I x := ![e₀, e₁]
  have hpair_orth : Orthonormal ℝ pair := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pair, he₀_norm, he₁_norm, he01_orth, real_inner_comm]
  let m : ℕ := Module.finrank ℝ (TangentSpace I x)
  have hm_eq : m = Module.finrank ℝ E := TauCeti.finrank_tangentSpace (I := I) (x := x)
  have h2m : 2 ≤ m := hm_eq.symm ▸ hm
  let W : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ (range pair)
  have hfin_W : Module.finrank ℝ W = 2 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hpair_orth.linearIndependent
  have hfin_Wperp : Module.finrank ℝ Wᗮ = m - 2 := by
    have hsum_fin := Submodule.finrank_add_finrank_orthogonal W
    omega
  let bWperp := stdOrthonormalBasis ℝ Wᗮ
  let e : Fin m → TangentSpace I x := fun i ↦
    if h : i.val < 2 then pair ⟨i.val, h⟩
    else (bWperp ⟨i.val - 2, by omega⟩ : TangentSpace I x)
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · simp only [e, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin 2) = ⟨j.val, hj⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      rw [orthonormal_iff_ite.mp hpair_orth]
      simp only [hij]
    · simp only [e, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [ite_eq_right hne]
      have hmemW : pair ⟨i.val, hi⟩ ∈ W := Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hmemW (bWperp ⟨j.val - 2, by omega⟩).2
    · simp only [e, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [ite_eq_right hne, real_inner_comm]
      have hmemW : pair ⟨j.val, hj⟩ ∈ W := Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hmemW (bWperp ⟨i.val - 2, by omega⟩).2
    · simp only [e, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val - 2, by omega⟩ : Fin (Module.finrank ℝ Wᗮ)) =
          ⟨j.val - 2, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      have hbw := orthonormal_iff_ite.mp bWperp.orthonormal
        ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
      simpa only [Submodule.coe_inner, hij] using hbw
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let b0 := basisOfLinearIndependentOfCardEqFinrank he_orth.linearIndependent (Fintype.card_fin m)
  have hb0_coe : (⇑b0 : Fin m → TangentSpace I x) = e :=
    coe_basisOfLinearIndependentOfCardEqFinrank he_orth.linearIndependent (Fintype.card_fin m)
  let b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x) :=
    b0.toOrthonormalBasis (by rwa [hb0_coe])
  have hb_eq : ∀ i, b i = e i := fun i ↦ by
    rw [Basis.coe_toOrthonormalBasis]
    exact congrFun hb0_coe i
  have hS_eq : cov.scalarCurvature x =
      ∑ j : Fin m, ∑ k : Fin m, inner ℝ (cov.curvatureTensor x (e k) (e j) (e j)) (e k) := by
    rw [cov.scalarCurvature_eq_sum_inner_curvatureTensor x b]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hb_eq j, hb_eq k, real_inner_comm]
  have h2o_pair : ∀ j k : Fin m, j ≠ k → Orthonormal ℝ ![e k, e j] := fun j k hjk ↦ by
    rw [orthonormal_iff_ite]
    intro a c
    fin_cases a <;> fin_cases c
    · change inner ℝ (e k) (e k) = if (0 : Fin 2) = 0 then 1 else 0
      simpa only [↓reduceIte] using (orthonormal_iff_ite.mp he_orth k k)
    · change inner ℝ (e k) (e j) = if (0 : Fin 2) = 1 then 1 else 0
      simpa only [Fin.reduceEq, ↓reduceIte, ite_eq_right hjk.symm] using
        (orthonormal_iff_ite.mp he_orth k j)
    · change inner ℝ (e j) (e k) = if (1 : Fin 2) = 0 then 1 else 0
      simpa only [Fin.reduceEq, ↓reduceIte, ite_eq_right hjk] using
        (orthonormal_iff_ite.mp he_orth j k)
    · change inner ℝ (e j) (e j) = if (1 : Fin 2) = 1 then 1 else 0
      simpa only [↓reduceIte] using (orthonormal_iff_ite.mp he_orth j j)
  have hpair_ij : ∀ j k : Fin m, j ≠ k →
      inner ℝ (cov.curvatureTensor x (e k) (e j) (e j)) (e k) =
        cov.sectionalCurvature hcov x (e k) (e j) := fun j k hjk ↦
    (cov.sectionalCurvature_eq_of_orthonormal hcov x (e k) (e j) (h2o_pair j k hjk)).symm
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have he_i0 : e i0 = e₀ := by simp [e, i0, pair]
  have he_i1 : e i1 = e₁ := by simp [e, i1, pair]
  have hterm_le : ∀ j k : Fin m,
      inner ℝ (cov.curvatureTensor x (e k) (e j) (e j)) (e k) ≤
        if j = k then 0
        else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then cov.sectionalCurvature hcov x e₀ e₁
        else K₀ := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [cov.curvatureTensor_self]
    · rw [ite_eq_right hjk, hpair_ij j k hjk]
      by_cases hsp : (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0)
      · rw [ite_eq_left hsp]
        rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [he_i0, he_i1, hcov.sectionalCurvature_comm]
        · rw [he_i0, he_i1]
      · rw [ite_eq_right hsp]
        exact hK_le (e k) (e j) (h2o_pair j k hjk).linearIndependent
  have hsum_le : cov.scalarCurvature x ≤
      2 * cov.sectionalCurvature hcov x e₀ e₁ + ((m : ℝ) * ((m : ℝ) - 1) - 2) * K₀ := by
    rw [hS_eq]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_le j k
    refine h1.trans_eq ?_
    have hm_sub2 : ((m - 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
    have hsplit : ∀ j : Fin m,
        (∑ k : Fin m, if j = k then (0 : ℝ)
          else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then cov.sectionalCurvature hcov x e₀ e₁
          else K₀) =
        if j = i0 ∨ j = i1 then
          cov.sectionalCurvature hcov x e₀ e₁ + ((m : ℝ) - 2) * K₀
        else ((m : ℝ) - 1) * K₀ := fun j ↦ by
      have hcard_m : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, zero_add]
      have hcongr : ∀ k ∈ Finset.univ.erase j,
          (if j = k then (0 : ℝ)
            else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then cov.sectionalCurvature hcov x e₀ e₁
            else K₀) =
          if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then cov.sectionalCurvature hcov x e₀ e₁
          else K₀ := fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk).symm
      rw [Finset.sum_congr rfl hcongr]
      by_cases hj0 : j = i0
      · subst hj0
        rw [ite_eq_left (Or.inl rfl)]
        have hi1_mem : i1 ∈ (Finset.univ.erase i0 : Finset (Fin m)) :=
          Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
        rw [← Finset.add_sum_erase _ _ hi1_mem, ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
        have hrest : ∀ k ∈ (Finset.univ.erase i0).erase i1,
            (if (i0 = i0 ∧ k = i1) ∨ (i0 = i1 ∧ k = i0) then cov.sectionalCurvature hcov x e₀ e₁
              else K₀) = K₀ := fun k hk ↦
          ite_eq_right fun h ↦ by
            rcases h with ⟨_, rfl⟩ | ⟨h01, _⟩
            · exact (Finset.ne_of_mem_erase hk) rfl
            · exact hi01 h01
        rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
          hcard_m, nsmul_eq_mul, hm_sub2]
      · by_cases hj1 : j = i1
        · subst hj1
          rw [ite_eq_left (Or.inr rfl)]
          have hi0_mem : i0 ∈ (Finset.univ.erase i1 : Finset (Fin m)) :=
            Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩
          rw [← Finset.add_sum_erase _ _ hi0_mem, ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
          have hrest : ∀ k ∈ (Finset.univ.erase i1).erase i0,
              (if (i1 = i0 ∧ k = i1) ∨ (i1 = i1 ∧ k = i0) then cov.sectionalCurvature hcov x e₀ e₁
                else K₀) = K₀ := fun k hk ↦
            ite_eq_right fun h ↦ by
              rcases h with ⟨h10, _⟩ | ⟨_, rfl⟩
              · exact hi01 h10.symm
              · exact (Finset.ne_of_mem_erase hk) rfl
          rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hi0_mem,
            hcard_m, nsmul_eq_mul, hm_sub2]
        · rw [ite_eq_right (not_or.mpr ⟨hj0, hj1⟩)]
          have hrest : ∀ k ∈ Finset.univ.erase j,
              (if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then cov.sectionalCurvature hcov x e₀ e₁
                else K₀) = K₀ := fun k _ ↦
            ite_eq_right fun h ↦ by
              rcases h with ⟨h0, _⟩ | ⟨h1, _⟩
              · exact hj0 h0
              · exact hj1 h1
          rw [Finset.sum_congr rfl hrest, Finset.sum_const, hcard_m, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    simp_rw [hsplit]
    have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ite_eq_left (Or.inl rfl)]
    have hi1_mem : i1 ∈ (Finset.univ.erase i0 : Finset (Fin m)) :=
      Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem, ite_eq_left (Or.inr rfl)]
    have hrest : ∀ j ∈ (Finset.univ.erase i0).erase i1,
        (if j = i0 ∨ j = i1 then cov.sectionalCurvature hcov x e₀ e₁ + ((m : ℝ) - 2) * K₀
          else ((m : ℝ) - 1) * K₀) = ((m : ℝ) - 1) * K₀ := fun j hj ↦
      ite_eq_right fun h ↦ by
        rcases h with rfl | rfl
        · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) rfl
        · exact (Finset.ne_of_mem_erase hj) rfl
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i0), hcard_univ, nsmul_eq_mul, hm_sub2]
    ring
  rw [hK_eq]; rw [hm_eq] at hsum_le; linarith

end CurvatureOmoriYau

/-! ### 2. Cut-locus-free geometric Omori–Yau under curvature decay -/

section CutLocusFreeOmoriYau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem isGeodesicCurve_exp_smul [CompleteSpace M] (q : M) (w : TangentSpace I q) :
    IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M q (s • w)) := by
  have hJ : geodesicInterval I M q w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace q, preimage_univ]
  have heq : (fun s : ℝ ↦ riemannianExp I M q (s • w)) = maximalGeodesic I M q w :=
    funext fun s ↦ riemannianExp_smul q w s
  rw [heq, ← isGeodesicCurveOn_univ, ← hJ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic q w).isGeodesicCurveOn

/-- Any `C²` upper support function `g` at `q` with `g q = dist p q` and `dist p x ≤ g x` near `q`
has `‖mgradient I g q‖ ≤ 1` on a complete Riemannian manifold. -/
private theorem norm_mgradient_le_one_of_dist_le [CompleteSpace M] {p q : M} {g : M → ℝ}
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g q) (hg_q : g q = dist p q)
    (hge : ∀ᶠ x in 𝓝 q, dist p x ≤ g x) :
    ‖mgradient I g q‖ ≤ 1 := by
  by_cases h0 : mgradient I g q = 0
  · simp [h0]
  set w : TangentSpace I q := -(‖mgradient I g q‖⁻¹ • mgradient I g q)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurve_exp_smul q w
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : curveVelocity I η 0 = (hη0.symm ▸ w : TangentSpace I (η 0)) := by
    have h1 : curveVelocity I η 0 = w := curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q w
    have hcast0 : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q') (w' : TangentSpace I q),
        HEq v w' → v = (hq'.symm ▸ w' : TangentSpace I q') := by
      intro q' hq' v w' hheq; subst hq'; exact eq_of_heq hheq
    exact hcast0 (η 0) hη0 (curveVelocity I η 0) w (heq_of_eq h1)
  have hderiv : HasDerivAt (g ∘ η) (-(‖mgradient I g q‖)) 0 := by
    have hη_md : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 :=
      (hη_geo.contMDiff_infty 0).mdifferentiableAt (by simp)
    have hgf : MDifferentiableAt I 𝓘(ℝ) g (η 0) := by
      simpa only [hη0] using hg.mdifferentiableAt two_ne_zero
    have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hgf.hasMFDerivAt.comp 0 hη_md.hasMFDerivAt)
    have hcomp : HasDerivAt (g ∘ η) (mvfderiv I g (η 0) (curveVelocity I η 0)) 0 := by
      refine hasDerivAt_iff_hasFDerivAt.mpr
        (hm.congr_fderiv (ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_))
      have h1 : (mfderiv 𝓘(ℝ, ℝ) I η (0 : ℝ)) x = x • curveVelocity I η 0 := by
        have hx1 : (x : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
            x • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := by
          change x = x * 1; ring
        conv_lhs => rw [hx1]
        rw [map_smul, curveVelocity_apply]
        rfl
      change (mfderiv I 𝓘(ℝ) g (η 0)) ((mfderiv 𝓘(ℝ, ℝ) I η (0 : ℝ)) x) =
        x • mvfderiv I g (η 0) (curveVelocity I η 0)
      rw [h1, map_smul]; rfl
    refine hcomp.congr_deriv ?_
    have hcast : ∀ (q' : M) (hq' : q' = q),
        mvfderiv I g q' (hq'.symm ▸ w : TangentSpace I q') = mvfderiv I g q w := by
      intro q' hq'; subst hq'; rfl
    rw [hη_vel0, hcast (η 0) hη0, ← inner_mgradient]
    simp only [w, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_ne : ‖mgradient I g q‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp [hnorm_ne]
  have hslope_ge : ∀ᶠ s in 𝓝[>] (0 : ℝ), -(1 : ℝ) ≤ (g (η s) - g (η 0)) / s := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (η s) ≤ g (η s) := by
      have hge' : {x | dist p x ≤ g x} ∈ 𝓝 (η 0) := by rwa [hη0]
      exact hη_geo.contMDiff_infty.continuous.continuousAt.preimage_mem_nhds hge'
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs_pos
    have hdist_η : dist q (η s) ≤ s := by
      simpa only [η, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (le_of_lt hs_pos)] using
        dist_riemannianExp_le q (s • w)
    have htri : dist p q - s ≤ dist p (η s) := by
      have htri0 := dist_triangle p (η s) q
      rw [dist_comm (η s) q] at htri0
      linarith
    rw [le_div_iff₀ hs_pos, hη0, hg_q]; linarith
  have hlim : Tendsto (fun s : ℝ ↦ (g (η s) - g (η 0)) / s) (𝓝[>] 0)
      (𝓝 (-(‖mgradient I g q‖))) := by
    have hsub_compl : Ioi (0 : ℝ) ⊆ (univ : Set ℝ) \ {(0 : ℝ)} := fun s hs ↦
      ⟨mem_univ s, fun h0s ↦ ne_of_gt hs (mem_singleton_iff.mp h0s)⟩
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 hsub_compl)
    exact h1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul])
  linarith [ge_of_tendsto hlim hslope_ge]

/-- Smooth energy upper barrier along a unit-speed geodesic `σ` starting at `q` for ALL tangent
directions `v : TangentSpace I q`, using linear-cutoff parallel-transported exponential
variations on `[0, δ]`. -/
private theorem exists_smooth_segment_energy_barrier [CompleteSpace M]
    {σ : ℝ → M} {q : M} (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = q)
    (hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : M → ℝ) (P : TangentSpace I q → ∀ t, TangentSpace I (σ t)),
      ContMDiffAt I 𝓘(ℝ) ∞ g q ∧ g q = c ∧
      (∀ᶠ x in 𝓝 q, c - δ + dist x (σ δ) ≤ g x) ∧
      (∀ v t, ‖P v t‖ = ‖v‖) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (P v t))) ∧
      (∀ v : TangentSpace I q, hessian I g q v v =
        ∫ t in (0 : ℝ)..δ,
          ((1 / δ) ^ 2 * ‖v‖ ^ 2 - (1 - t / δ) ^ 2 *
            inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (P v t)
              (curveVelocity I σ t) (curveVelocity I σ t)) (P v t))) := by
  have hcomp_all : ∀ x : M, expDomain I M x = univ :=
    fun x ↦ expDomain_eq_univ_of_completeSpace x
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  have hpar_ex : ∀ i, ∃ W : ∀ t, TangentSpace I (σ t),
      W 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)) ∧
      (∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ W t = 0) := fun i ↦ by
    obtain ⟨W, hW0, hWsm, hWpar, -⟩ :=
      hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ b i : TangentSpace I (σ 0))
    exact ⟨W, hW0, hWsm, hWpar⟩
  let Eframe : Fin (Module.finrank ℝ (TangentSpace I q)) → ∀ t, TangentSpace I (σ t) :=
    fun i ↦ (hpar_ex i).choose
  have hEf0 : ∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) :=
    fun i ↦ (hpar_ex i).choose_spec.1
  have hEf_sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)) := fun i ↦ (hpar_ex i).choose_spec.2.1
  have hEf_par : ∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0 :=
    fun i ↦ (hpar_ex i).choose_spec.2.2
  have hEf_inner : ∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0 := by
    intro i j t
    have hconst :=
      (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
        (s := univ) isPreconnected_univ
        (fun s _ ↦ ((hσ_smooth s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
        (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe i)
          ((hEf_sm i s).mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
        (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe j)
          ((hEf_sm j s).mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
        (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par i s)
        (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par j s)
        (mem_univ t) (mem_univ 0)
    rw [hconst, hEf0 i, hEf0 j]
    have hcast : ∀ (q' : M) (hq' : q' = q) (x y : TangentSpace I q),
        inner ℝ (hq'.symm ▸ x : TangentSpace I q') (hq'.symm ▸ y : TangentSpace I q') =
          inner ℝ x y := by intro q' hq' x y; subst hq'; rfl
    rw [hcast (σ 0) hσ0 (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]
  let P : TangentSpace I q → ∀ t, TangentSpace I (σ t) :=
    fun v t ↦ ∑ i, inner ℝ (b i) v • Eframe i t
  have hP0 : ∀ v, P v 0 = (hσ0.symm ▸ v : TangentSpace I (σ 0)) := fun v ↦ by
    dsimp only [P]; simp_rw [hEf0]
    have hcast : ∀ (q' : M) (hq' : q' = q) (w : TangentSpace I q),
        (∑ i, inner ℝ (b i) w • (hq'.symm ▸ b i : TangentSpace I q')) =
          (hq'.symm ▸ w : TangentSpace I q') := by intro q' hq' w; subst hq'; exact b.sum_repr' w
    exact hcast (σ 0) hσ0 v
  have hP_smul : ∀ (s : ℝ) (v : TangentSpace I q) (t : ℝ), P (s • v) t = s • P v t := fun s v t ↦ by
    simp only [P, inner_smul_right, Finset.smul_sum, mul_smul]
  have hP_norm : ∀ v t, ‖P v t‖ = ‖v‖ := fun v t ↦ by
    have hsq : ‖P v t‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [P, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hEf_inner,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h1 := b.sum_inner_mul_inner v v
      simpa only [real_inner_comm v (b _)] using h1
    nlinarith [norm_nonneg (P v t), norm_nonneg v]
  have hP_sm : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (σ t) (P v t)) := fun v ↦
    ContMDiff.sum_sectionAlong Finset.univ (fun i t ↦ inner ℝ (b i) v • Eframe i t)
      hσ_smooth fun i _ ↦ contMDiff_const.smul_totalSpace (hEf_sm i)
  have hP_par : ∀ v t, alongCurve (leviCivitaConnection I M) σ (P v) t = 0 := fun v t ↦ by
    have hEf_coord : ∀ i, DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (Eframe i) (σ t)) t :=
      fun i ↦ differentiableAt_sectionCoord σ (Eframe i) ((hEf_sm i t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hterm_coord : ∀ i, DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) σ (fun r ↦ inner ℝ (b i) v • Eframe i r) (σ t)) t := fun i ↦
      differentiableAt_sectionCoord σ _
        ((contMDiff_const.smul_totalSpace (hEf_sm i) t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hsum := alongCurveWithin_sum (leviCivitaConnection I M) σ Finset.univ
      (fun i r ↦ inner ℝ (b i) v • Eframe i r) (s := univ) (t := t)
      fun i _ ↦ (hterm_coord i).differentiableWithinAt
    rw [alongCurveWithin_univ] at hsum
    change alongCurve (leviCivitaConnection I M) σ (fun r ↦ ∑ i, inner ℝ (b i) v • Eframe i r) t = 0
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsmul := alongCurveWithin_smul (leviCivitaConnection I M) σ (Eframe i)
      (fun _ ↦ inner ℝ (b i) v) univ (t := t)
      (differentiableWithinAt_const (inner ℝ (b i) v)) (hEf_coord i).differentiableWithinAt
    rw [alongCurveWithin_univ, alongCurveWithin_univ, derivWithin_univ, deriv_const, zero_smul,
      zero_add, hEf_par i t, smul_zero] at hsmul
    rw [alongCurveWithin_univ]
    exact hsmul
  let χ : ℝ → ℝ := fun t ↦ 1 - t / δ
  let V : TangentSpace I q → ∀ t, TangentSpace I (σ t) := fun v t ↦ χ t • P v t
  let F : TangentSpace I q × ℝ → M := fun z ↦ riemannianExp I M (σ z.2) (V z.1 z.2)
  have hV_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I.tangent ∞
      (fun z : TangentSpace I q × ℝ ↦ TotalSpace.mk' E (σ z.2) (V z.1 z.2)) := by
    have hχ_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) 𝓘(ℝ) ∞
        (fun z : TangentSpace I q × ℝ ↦ χ z.2) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_snd.div_const δ))
    have hP_sm' : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I.tangent ∞
        (fun z : TangentSpace I q × ℝ ↦ TotalSpace.mk' E (σ z.2) (P z.1 z.2)) := by
      refine ContMDiff.sum_sectionAlong Finset.univ
        (fun i (z : TangentSpace I q × ℝ) ↦ inner ℝ (b i) z.1 • Eframe i z.2)
        (hσ_smooth.comp contDiff_snd.contMDiff) fun i _ ↦ ?_
      exact (contMDiff_iff_contDiff.mpr (contDiff_const.inner ℝ contDiff_fst)).smul_totalSpace
        ((hEf_sm i).comp contDiff_snd.contMDiff)
    exact hχ_sm.smul_totalSpace hP_sm'
  have hF_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I ∞ F := by
    have hexp_all : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) := by
      have huniv : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = univ := by
        ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact hcomp_all z.proj ▸ mem_univ z.2
      simpa only [huniv, contMDiffOn_univ] using
        contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    exact hexp_all.comp hV_sm
  let G : TangentSpace I q × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F z (0, (1 : ℝ)))
      (mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F z (0, (1 : ℝ)))
  have hG_sm : ContDiff ℝ ∞ G := by
    simpa only [contDiffOn_univ] using
      hF_sm.contMDiffOn.contDiffOn_inner_mfderiv (m := (∞ : ℕ∞ω)) (by simp) isOpen_univ
        ((0 : TangentSpace I q), (1 : ℝ)) ((0 : TangentSpace I q), (1 : ℝ))
  have hG_eq : ∀ (v : TangentSpace I q) (t : ℝ),
      G (v, t) = ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2 := fun v t ↦ by
    rw [← real_inner_self_eq_norm_sq]
    have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace I q × ℝ) I F (v, t) :=
      (hF_sm (v, t)).mdifferentiableAt (by simp)
    have hpath := hasMFDerivAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_const (𝕜 := ℝ) v t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
    have hcomp := (hmd.hasMFDerivAt.comp t hpath).mfderiv
    have hvel : curveVelocity I (fun s ↦ F (v, s)) t =
        mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F (v, t) (0, 1) := by
      rw [curveVelocity_apply]
      exact (congrFun (congrArg DFunLike.coe hcomp) (1 : ℝ)).trans rfl
    rw [hvel]
  let Efun : TangentSpace I q → ℝ := fun v ↦ c - δ / 2 + energy I (fun t ↦ F (v, t)) 0 δ
  have hEfun_sm : ContDiff ℝ ∞ Efun := by
    let μ : Measure (Icc (0 : ℝ) δ) := Measure.comap Subtype.val volume
    have hmeas_emb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) δ → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hmeas_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
        Set.image_univ, Subtype.range_coe_subtype]
      exact measure_Icc_lt_top⟩
    have hint_sm : ContDiff ℝ ∞ (fun v ↦ ∫ t in (0 : ℝ)..δ, G (v, t)) := by
      have hsm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ)
        (g := fun _ : Icc (0 : ℝ) δ ↦ (1 : ℝ)) (ι := Subtype.val) (W := univ) (U := univ)
        (n := (⊤ : ℕ∞)) (integrable_const 1) continuous_subtype_val isOpen_univ hG_sm.contDiffOn
        (fun _ _ _ ↦ mem_univ _)
      exact contDiffOn_univ.mp <| hsm.congr fun v _ ↦ by
        rw [intervalIntegral.integral_of_le hδ.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_subtype_comap measurableSet_Icc (fun t ↦ G (v, t))]
        simp only [μ, one_smul]
    exact contDiffOn_univ.mp <| (contDiff_const.add (hint_sm.div_const 2)).contDiffOn.congr
      fun v _ ↦ by
        dsimp only [Efun]; rw [energy_def]; congr 2
        exact intervalIntegral.integral_congr fun t _ ↦ (hG_eq v t).symm
  obtain ⟨R, hR_pos, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) q
  let U : Set (TangentSpace I q) := ball 0 R
  let g : M → ℝ := fun x ↦ Efun (riemannianLog I M q U x)
  have hq_img : q ∈ riemannianExp I M q '' U := ⟨0, mem_ball_self hR_pos, riemannianExp_zero q⟩
  have hg_sm : ContMDiffAt I 𝓘(ℝ) ∞ g q :=
    hEfun_sm.contMDiff.contMDiffAt.comp q
      (hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hq_img))
  have hF_zero : (fun t ↦ F (0, t)) = σ := funext fun t ↦ by
    dsimp only [F, V, P]
    simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, smul_zero, riemannianExp_zero]
  have hg_q : g q = c := by
    dsimp only [g, Efun]; rw [hU.riemannianLog_self, hF_zero, energy_def]
    simp_rw [hσ_speed, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  have hg_ge : ∀ᶠ x in 𝓝 q, c - δ + dist x (σ δ) ≤ g x := by
    filter_upwards [hU.isOpen_image.mem_nhds hq_img] with x hx
    set v := riemannianLog I M q U x
    have hv_exp : riemannianExp I M q v = x := riemannianExp_riemannianLog hx
    have hcv_0 : F (v, 0) = x := by
      dsimp only [F, V, χ]; rw [zero_div, sub_zero, one_smul, hP0 v]
      have hcast : ∀ (q' : M) (hq' : q' = q) (w : TangentSpace I q),
          riemannianExp I M q' (hq'.symm ▸ w : TangentSpace I q') = riemannianExp I M q w := by
        intro q' hq' w; subst hq'; rfl
      rw [hcast (σ 0) hσ0 v, hv_exp]
    have hcv_δ : F (v, δ) = σ δ := by
      dsimp only [F, V, χ]; rw [div_self hδ.ne', sub_self, zero_smul, riemannianExp_zero]
    have hcv_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t ↦ F (v, t)) (Icc 0 δ) :=
      ((hF_sm.comp (contDiff_const.prodMk contDiff_id).contMDiff).of_le (by simp)).contMDiffOn
    have hG_int : IntervalIntegrable
        (fun t : ℝ ↦ ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2) volume 0 δ :=
      ((hG_sm.continuous.comp (continuous_const.prodMk continuous_id)).congr
        fun t ↦ hG_eq v t).intervalIntegrable 0 δ
    have hdist_le : dist x (σ δ) ≤ √(2 * δ * energy I (fun t ↦ F (v, t)) 0 δ) := by
      have hed : edist x (σ δ) ≤
          ENNReal.ofReal √(2 * (δ - 0) * energy I (fun t ↦ F (v, t)) 0 δ) :=
        calc edist x (σ δ)
            = edist (F (v, 0)) (F (v, δ)) := by rw [hcv_0, hcv_δ]
          _ ≤ pathELength I (fun t ↦ F (v, t)) 0 δ :=
              IsRiemannianManifold.edist_le_pathELength hcv_c1 hδ.le
          _ ≤ ENNReal.ofReal √(2 * (δ - 0) * energy I (fun t ↦ F (v, t)) 0 δ) :=
              pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hδ.le hG_int
      rw [sub_zero, edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed
    have hE_nn : 0 ≤ energy I (fun t ↦ F (v, t)) 0 δ := energy_nonneg _ hδ.le
    have hsq : √(2 * δ * energy I (fun t ↦ F (v, t)) 0 δ) ^ 2 ≤
        (δ / 2 + energy I (fun t ↦ F (v, t)) 0 δ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (δ / 2 - energy I (fun t ↦ F (v, t)) 0 δ)]
    have hamgm : √(2 * δ * energy I (fun t ↦ F (v, t)) 0 δ) ≤
        δ / 2 + energy I (fun t ↦ F (v, t)) 0 δ := by
      nlinarith [Real.sqrt_nonneg (2 * δ * energy I (fun t ↦ F (v, t)) 0 δ)]
    dsimp only [g, Efun]; linarith
  refine ⟨g, P, hg_sm, hg_q, hg_ge, hP_norm, hP_sm, fun v ↦ ?_⟩
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • v)
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurve_exp_smul q v
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I q) = v := by
    have h1 : curveVelocity I η 0 = v := curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q v
    have hcast0 : ∀ (q' : M) (hq' : q' = q) (u' : TangentSpace I q') (w' : TangentSpace I q),
        HEq u' w' → (hq' ▸ u' : TangentSpace I q) = w' := by
      intro q' hq' u' w' hheq; subst hq'; exact eq_of_heq hheq
    exact hcast0 (η 0) hη0 (curveVelocity I η 0) v (heq_of_eq h1)
  have h1 := hasDerivAt_deriv_comp_geodesic_eq_hessian (hg_sm.of_le (by simp)) hη_geo hη0
  rw [hη_vel0] at h1
  let Vv : ∀ t, TangentSpace I (σ t) := fun t ↦ χ t • P v t
  have hVv_eq : ∀ s t, F (s • v, t) = exponentialVariation I σ Vv s t := fun s t ↦ by
    dsimp only [F, V, Vv]; rw [hP_smul, smul_comm, exponentialVariation_apply]
  have hgη_ev : g ∘ η =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ c - δ / 2 + energy I (exponentialVariation I σ Vv s) 0 δ := by
    have hball_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), s • v ∈ U :=
      ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by simpa [U] using isOpen_ball.mem_nhds (mem_ball_self hR_pos))
    filter_upwards [hball_nhds] with s hs
    dsimp only [Function.comp_apply, g, η, Efun]
    rw [hU.riemannianLog_riemannianExp hs]; congr 1
    exact energy_congr fun t _ ↦ hVv_eq s t
  have hVv_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (Vv t)) :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_id.div_const δ))).smul_totalSpace
      (hP_sm v)
  have hσ_uIoo : IsGeodesicCurveOn I σ (uIoo 0 δ) := by
    rw [uIoo_of_le hδ.le]
    exact (isGeodesicCurveOn_univ.mpr hσ_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have h2 := hasDerivAt_deriv_energy_exponentialVariation hσ_uIoo
    (fun t _ ↦ (hVv_sm t).of_le (by simp))
  have hderiv_ev : deriv (g ∘ η) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun s ↦ energy I (exponentialVariation I σ Vv s) 0 δ) := by
    filter_upwards [hgη_ev.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, deriv_const_add]
  have hhess_idx : hessian I g q v v = geodesicIndexForm I σ Vv Vv 0 δ :=
    h1.unique (h2.congr_of_eventuallyEq hderiv_ev)
  rw [hhess_idx, geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
    (hVv_sm.of_le (by simp)).contMDiffOn (hVv_sm.of_le (by simp)).contMDiffOn]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hχ_deriv : HasDerivAt χ (-(1 / δ)) t := by
    simpa only [zero_sub] using
      (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const δ)
  have hP_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (P v) (σ t)) t :=
    differentiableAt_sectionCoord σ (P v) ((hP_sm v t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDtVv : alongCurve (leviCivitaConnection I M) σ Vv t = (-(1 / δ)) • P v t := by
    simpa only [alongCurveWithin_univ, derivWithin_univ, hχ_deriv.deriv, hP_par v t, smul_zero,
      add_zero] using
      alongCurveWithin_smul (leviCivitaConnection I M) σ (P v) χ univ
        hχ_deriv.differentiableAt.differentiableWithinAt hP_coord.differentiableWithinAt
  rw [hDtVv, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hP_norm]
  dsimp only [Vv, χ]
  simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Calabi-type smooth upper support function `g` for `x ↦ dist p x` at `q ≠ p` along a minimizing
unit-speed geodesic `γ` from `p` to `q` (`γ L = q`), with radial sectional curvature bounded below
by `-κ` on `[L - δ, L]`: `‖grad g q‖ ≤ 1` and `Hess g q v v ≤ (1 / δ + δ * κ / 3) * ‖v‖²`. -/
private theorem exists_smooth_dist_upperBarrier [CompleteSpace M] (p q : M)
    {L δ κ : ℝ} (hL : dist p q = L) (hδ_pos : 0 < δ) (hδ_le : δ ≤ L) (hκ_nn : 0 ≤ κ)
    (hcurv : ∀ (γ : ℝ → M), IsGeodesicCurve I γ → γ 0 = p →
      (∀ t : ℝ, ‖curveVelocity I γ t‖ = 1) →
      (∀ t ∈ Icc (0 : ℝ) L, dist p (γ t) = t) → γ L = q →
      ∀ t ∈ Icc (L - δ) L, ∀ v : TangentSpace I (γ t),
        v ≠ 0 → inner ℝ v (curveVelocity I γ t) = 0 →
        -κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) (γ t) v (curveVelocity I γ t)) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g q ∧ g q = L ∧
      (∀ᶠ x in 𝓝 q, dist p x ≤ g x) ∧
      ‖mgradient I g q‖ ≤ 1 ∧
      ∀ v : TangentSpace I q, hessian I g q v v ≤ (1 / δ + δ * κ / 3) * ‖v‖ ^ 2 := by
  have hL_pos : 0 < L := hδ_pos.trans_le hδ_le
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (I := I) (expDomain_eq_univ_of_completeSpace p) q
  rw [hL] at hv₀_norm
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm ▸ hL_pos.ne')
  set u : TangentSpace I p := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀_ne
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul p u
  have hγ0 : γ 0 = p := by simp [γ]
  have hγL : γ L = q := by
    dsimp only [γ]; rw [← hv₀_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv₀_ne), hv₀_exp]
  have hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    have heq : γ = maximalGeodesic I M p u := funext fun s ↦ riemannianExp_smul p u s
    have hJ : geodesicInterval I M p u = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace p,
        preimage_univ]
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u)
      (hJ ▸ mem_univ t)
    rwa [hJ, curveVelocityWithin_univ, ← heq, hu_norm] at h1
  have hγ_min : ∀ t ∈ Icc (0 : ℝ) L, dist p (γ t) = t := fun t ht ↦ by
    have hmin : dist p (riemannianExp I M p (L • u)) = ‖L • u‖ := by
      rw [show riemannianExp I M p (L • u) = q from hγL, hL, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg hL_pos.le]
    have h := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin
      (left_mem_Icc.mpr hL_pos.le) ht
    simpa only [zero_smul, riemannianExp_zero, zero_sub, abs_neg, abs_of_nonneg ht.1,
      hu_norm, mul_one] using h
  let σ : ℝ → M := γ ∘ fun s : ℝ ↦ (-1 : ℝ) * s + L
  have hσ_eq : ∀ s : ℝ, σ s = γ (L - s) := fun s ↦ by
    dsimp only [σ, Function.comp_apply]; congr 1; ring
  have hσ_geo : IsGeodesicCurve I σ := hγ_geo.comp_affine (-1) L
  have hσ0 : σ 0 = q := by rw [hσ_eq, sub_zero, hγL]
  have hσ_vel : ∀ s : ℝ, curveVelocity I σ s = -curveVelocity I γ ((-1 : ℝ) * s + L) := fun s ↦ by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ ((-1 : ℝ) * s + L) :=
      (hγ_geo.contMDiff_infty ((-1 : ℝ) * s + L)).mdifferentiableAt (by simp)
    have haff : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) * t + L) (-1 : ℝ) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-1 : ℝ)).add_const L
    simpa only [neg_one_smul] using curveVelocity_comp haff hmd
  have hσ_speed : ∀ s : ℝ, ‖curveVelocity I σ s‖ = 1 := fun s ↦ by
    rw [hσ_vel, norm_neg, hγ_speed]
  obtain ⟨g, P, hg_sm, hg_q, hg_ge_seg, hP_norm, hP_sm, hhess_eq⟩ :=
    exists_smooth_segment_energy_barrier hσ_geo hσ0 hσ_speed L hδ_pos
  have hg_ge : ∀ᶠ x in 𝓝 q, dist p x ≤ g x := by
    filter_upwards [hg_ge_seg] with x hx
    have hdist_pσ : dist p (σ δ) = L - δ := by
      rw [hσ_eq]; exact hγ_min (L - δ) ⟨by linarith, by linarith⟩
    have htri : dist p x ≤ dist p (σ δ) + dist x (σ δ) := by
      rw [dist_comm x (σ δ)]; exact dist_triangle p (σ δ) x
    linarith
  have hgrad_le : ‖mgradient I g q‖ ≤ 1 :=
    norm_mgradient_le_one_of_dist_le (hg_sm.of_le (by simp)) (hg_q.trans hL.symm) hg_ge
  refine ⟨g, hg_sm.of_le (by simp), hg_q, hg_ge, hgrad_le, fun v ↦ ?_⟩
  rw [hhess_eq v]
  let cov := leviCivitaConnection I M
  have hcov : cov.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) :=
    isMetricCompatible_leviCivitaConnection I
  have hcurv_ge : ∀ s ∈ Icc (0 : ℝ) δ,
      -κ * ‖v‖ ^ 2 ≤ inner ℝ (cov.curvatureTensor (σ s) (P v s) (curveVelocity I σ s)
        (curveVelocity I σ s)) (P v s) := fun s hs ↦ by
    set t := (-1 : ℝ) * s + L
    have ht_mem : t ∈ Icc (L - δ) L := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    set vγ : TangentSpace I (γ t) := curveVelocity I γ t
    have hvγ_norm : ‖vγ‖ = 1 := hγ_speed t
    have hR_neg :
        inner ℝ (cov.curvatureTensor (σ s) (P v s) (curveVelocity I σ s) (curveVelocity I σ s))
          (P v s) =
        inner ℝ (cov.curvatureTensor (γ t) (P v s) vγ vγ) (P v s) := by
      rw [hσ_vel s]
      change inner ℝ (cov.curvatureTensor (γ t) (P v s) (-vγ) (-vγ)) (P v s) =
        inner ℝ (cov.curvatureTensor (γ t) (P v s) vγ vγ) (P v s)
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [hR_neg]
    set z : TangentSpace I (γ t) := P v s
    set c_proj : ℝ := inner ℝ z vγ
    set z_perp : TangentSpace I (γ t) := z - c_proj • vγ
    have hz_orth : inner ℝ z_perp vγ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hvγ_norm]
      simp only [c_proj]; ring
    have hz_eq : inner ℝ (cov.curvatureTensor (γ t) z vγ vγ) z =
        inner ℝ (cov.curvatureTensor (γ t) z_perp vγ vγ) z_perp := by
      have hz_decomp : z = z_perp + c_proj • vγ := by simp [z_perp]
      have hRvγ : cov.curvatureTensor (γ t) vγ vγ vγ = 0 := by
        rw [cov.curvatureTensor_self]; rfl
      have horth_curv : inner ℝ (cov.curvatureTensor (γ t) z_perp vγ vγ) vγ = 0 := by
        apply CharZero.eq_neg_self_iff.mp
        simpa [real_inner_comm] using hcov.inner_curvatureTensor_eq_neg (γ t) z_perp vγ vγ vγ
      conv_lhs => rw [hz_decomp]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hRvγ, smul_zero,
        add_zero, inner_add_right, real_inner_smul_right, horth_curv, mul_zero]
    rw [hz_eq]
    have hnorm_perp_sq : ‖z_perp‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖z_perp‖ ^ 2 = ‖z‖ ^ 2 - c_proj ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq vγ, real_inner_self_eq_norm_sq z,
          hvγ_norm, real_inner_comm z vγ]
        simp only [c_proj]; ring
      rw [h1, hP_norm v s]; nlinarith [sq_nonneg c_proj]
    by_cases hz0 : z_perp = 0
    · simp only [hz0, map_zero, LinearMap.zero_apply, inner_zero_left]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ_nn) (sq_nonneg _)
    · have hK_ge := hcurv γ hγ_geo hγ0 hγ_speed hγ_min hγL t ht_mem z_perp hz0 hz_orth
      have hdet : (Matrix.gram ℝ ![z_perp, vγ]).det = ‖z_perp‖ ^ 2 := by
        rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hvγ_norm, hz_orth]; ring
      have hdet_pos : 0 < (Matrix.gram ℝ ![z_perp, vγ]).det := by
        rw [hdet]; exact sq_pos_of_pos (norm_pos_iff.mpr hz0)
      rw [cov.sectionalCurvature_apply, le_div_iff₀ hdet_pos, hdet] at hK_ge
      have hle_mul : -κ * ‖v‖ ^ 2 ≤ -κ * ‖z_perp‖ ^ 2 := by nlinarith
      exact hle_mul.trans hK_ge
  have hupper : ∀ s ∈ Icc (0 : ℝ) δ,
      (1 / δ) ^ 2 * ‖v‖ ^ 2 - (1 - s / δ) ^ 2 *
        inner ℝ (cov.curvatureTensor (σ s) (P v s) (curveVelocity I σ s)
          (curveVelocity I σ s)) (P v s) ≤
      ((1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) * ‖v‖ ^ 2 := fun s hs ↦ by
    nlinarith [mul_le_mul_of_nonneg_left (hcurv_ge s hs) (sq_nonneg (1 - s / δ))]
  have hint_lhs : IntervalIntegrable (fun s : ℝ ↦
      (1 / δ) ^ 2 * ‖v‖ ^ 2 - (1 - s / δ) ^ 2 *
        inner ℝ (cov.curvatureTensor (σ s) (P v s) (curveVelocity I σ s)
          (curveVelocity I σ s)) (P v s)) volume 0 δ := by
    have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun s ↦ TotalSpace.mk' E (σ s) (curveVelocity I σ s)) (Icc 0 δ) := by
      have hv := (isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty
      refine ((hv.of_le (by simp)).mono (subset_univ _)).congr fun s _ ↦ ?_
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hP_sm_v : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun s ↦ TotalSpace.mk' E (σ s) (P v s)) (Icc 0 δ) :=
      ((hP_sm v).of_le (by simp)).contMDiffOn
    have hR := contMDiffOn_curvatureTensor_sectionAlong cov hP_sm_v hvel_sm hvel_sm
    have hcurv_cont : ContinuousOn (fun s ↦
        inner ℝ (cov.curvatureTensor (σ s) (P v s) (curveVelocity I σ s)
          (curveVelocity I σ s)) (P v s)) (Icc 0 δ) :=
      continuousOn_inner_sectionAlong hR.continuousOn hP_sm_v.continuousOn
    have hχ2 : ContinuousOn (fun s : ℝ ↦ (1 - s / δ) ^ 2) (Icc 0 δ) := by fun_prop
    exact (continuousOn_const.sub (hχ2.mul hcurv_cont)).intervalIntegrable_of_Icc hδ_pos.le
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ ((1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) * ‖v‖ ^ 2) volume 0 δ :=
    (by fun_prop : Continuous (fun s : ℝ ↦
      ((1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) * ‖v‖ ^ 2)).intervalIntegrable 0 δ
  calc ∫ s in (0 : ℝ)..δ,
        ((1 / δ) ^ 2 * ‖v‖ ^ 2 - (1 - s / δ) ^ 2 *
          inner ℝ (cov.curvatureTensor (σ s) (P v s) (curveVelocity I σ s)
            (curveVelocity I σ s)) (P v s))
      ≤ ∫ s in (0 : ℝ)..δ, ((1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) * ‖v‖ ^ 2 :=
        intervalIntegral.integral_mono_on hδ_pos.le hint_lhs hint_rhs hupper
    _ = (1 / δ + δ * κ / 3) * ‖v‖ ^ 2 := by
        let Fint : ℝ → ℝ := fun s ↦ ((1 / δ) ^ 2 * s - δ / 3 * (1 - s / δ) ^ 3 * κ) * ‖v‖ ^ 2
        have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) δ,
            HasDerivAt Fint (((1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) * ‖v‖ ^ 2) s := fun s _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ (1 / δ) ^ 2 * t) ((1 / δ) ^ 2) s := by
            simpa only [mul_one] using (hasDerivAt_id' s).const_mul ((1 / δ) ^ 2)
          have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t / δ) (-(1 / δ)) s := by
            simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub
              ((hasDerivAt_id' s).div_const δ)
          have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t / δ) ^ 3)
              (3 * (1 - s / δ) ^ 2 * (-(1 / δ))) s := by
            simpa only [Nat.add_one_sub_one, Nat.cast_ofNat] using h2.fun_pow 3
          have h4 := (h1.fun_sub ((h3.const_mul (δ / 3)).mul_const κ)).mul_const (‖v‖ ^ 2)
          refine h4.congr_deriv ?_
          simp only [one_div, inv_pow]
          field_simp [hδ_pos.ne']
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_rhs]
        dsimp only [Fint]
        simp only [one_div, inv_pow, zero_div, sub_zero, one_pow, mul_zero,
          div_self hδ_pos.ne', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul]
        field_simp [hδ_pos.ne']
        ring

/-- **Cut-locus-free Omori–Yau Hessian maximum principle under radial sectional curvature decay.**
On a complete boundaryless `C^∞` Riemannian manifold `M`, suppose `G` is a PRS comparison function
and there exist `p : M`, `B > 0`, and `R₀ ≥ 0` such that along every unit-speed minimizing geodesic
`γ` from `p`, every radial two-plane at `γ t` (`t ≥ R₀`, `v ⊥ γ'(t)`, `v ≠ 0`) has sectional
curvature at least `-B² G(t)`. Then the Omori–Yau Hessian maximum principle holds for every
bounded-above `C²` function `u : M → ℝ`. -/
theorem exists_omoriYau_hessian_sequence_of_radialSectionalCurvature_ge [CompleteSpace M]
    (p : M) {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) {B R₀ : ℝ} (hB : 0 < B) (hR₀ : 0 ≤ R₀)
    (hcurv : ∀ (γ : ℝ → M) (L : ℝ), IsGeodesicCurve I γ → γ 0 = p →
      (∀ t : ℝ, ‖curveVelocity I γ t‖ = 1) →
      (∀ t ∈ Icc (0 : ℝ) L, dist p (γ t) = t) →
      ∀ t ∈ Icc R₀ L, ∀ v : TangentSpace I (γ t),
        v ≠ 0 → inner ℝ v (curveVelocity I γ t) = 0 →
        -(B ^ 2) * G t ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) (γ t) v (curveVelocity I γ t))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u)) :
    ∃ xSeq : ℕ → M, ∀ k : ℕ, 1 ≤ k →
      sSup (range u) - 1 / (k : ℝ) < u (xSeq k) ∧
        ‖mgradient I u (xSeq k)‖ < 1 / (k : ℝ) ∧
        (∀ v : TangentSpace I (xSeq k), hessian I u (xSeq k) v v ≤ (1 / (k : ℝ)) * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I (xSeq k), v ≠ 0 →
          hessian I u (xSeq k) v v < (1 / (k : ℝ)) * ‖v‖ ^ 2) := by
  have _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  have _ : Nonempty M := ⟨p⟩
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)
  let φ : M → ℝ := fun x ↦ Φ (dist p x)
  have hφ_cont : Continuous φ :=
    (continuousOn_prsExpTransform hG).comp_continuous (continuous_const.dist continuous_id)
      fun x ↦ mem_Ici.mpr dist_nonneg
  have hφ_one : ∀ x, 1 ≤ φ x := fun x ↦ by
    refine Real.one_le_exp ?_
    exact intervalIntegral.integral_nonneg dist_nonneg fun s _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hφ_lim : Tendsto φ (cocompact M) atTop :=
    (Real.tendsto_exp_atTop.comp hG.2.2.2.1).comp (tendsto_dist_left_cocompact_atTop p)
  set K₁ : Set M := closedBall p (R₀ + 1)
  have hK₁ : IsCompact K₁ := isCompact_closedBall p (R₀ + 1)
  have hG0_pos : 0 < G 0 := hG.2.1
  have hsqG0_pos : 0 < Real.sqrt (G 0) := Real.sqrt_pos.mpr hG0_pos
  set M₁ : ℝ := 1 / Real.sqrt (G 0)
  set M₂ : ℝ := 1 / Real.sqrt (G 0) + 4 / 3 * B + 1 / G 0
  have hpt : ∀ ε > 0, ∃ x : M,
      sSup (range u) - ε < u x ∧ ‖mgradient I u x‖ < ε ∧
        (∀ v : TangentSpace I x, hessian I u x v v ≤ ε * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → hessian I u x v v < ε * ‖v‖ ^ 2) := fun ε hε ↦ by
    refine exists_omoriYau_point_of_local_upperBarrier (M₁ := M₁) (M₂ := M₂) hK₁ hφ_cont hφ_one
      hφ_lim (by positivity) (by positivity) (fun q hq ↦ ?_) hu hubdd hε
    set L : ℝ := dist p q
    have hL_gt : R₀ + 1 < L := by
      simpa only [K₁, mem_closedBall, dist_comm, not_le] using hq
    have hL_pos : 0 < L := by linarith
    have hGL_pos : 0 < G L := hG.pos hL_pos.le
    have hsqGL_pos : 0 < Real.sqrt (G L) := Real.sqrt_pos.mpr hGL_pos
    set δ : ℝ := min 1 (1 / (B * Real.sqrt (G L)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    set κ : ℝ := B ^ 2 * G L
    obtain ⟨g, hg_c2, hg_q, hg_ge, hg_grad, hg_hess⟩ :=
      exists_smooth_dist_upperBarrier (I := I) p q (L := L) (δ := δ) (κ := κ) rfl hδ_pos
        (by linarith) (by positivity) fun γ hγ hγ0 hγ_sp hγ_min _ t ht v hv horth ↦ by
          have ht0 : 0 ≤ t := by linarith [ht.1]
          have hGt_le : G t ≤ G L := hG.monotoneOn ht0 hL_pos.le ht.2
          have h1 := hcurv γ L hγ hγ0 hγ_sp hγ_min t ⟨by linarith [ht.1], ht.2⟩ v hv horth
          calc -κ = -(B ^ 2) * G L := by dsimp only [κ]; ring
            _ ≤ -(B ^ 2) * G t := by nlinarith [sq_nonneg B]
            _ ≤ _ := h1
    have hΦ_mono : MonotoneOn Φ (Ici 0) := fun a ha b hb hab ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hint : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ (Real.sqrt (G s))⁻¹) volume 0 r :=
        fun r hr ↦
          ((hG.1.continuousOn.sqrt.inv₀ fun s hs ↦ (Real.sqrt_pos.mpr (hG.pos hs)).ne').mono
            (by rw [uIcc_of_le hr]; exact fun y hy ↦ hy.1)).intervalIntegrable
      have hint_ab : IntervalIntegrable (fun s ↦ (Real.sqrt (G s))⁻¹) volume a b :=
        (hint b hb).mono_set (by
          rw [uIcc_of_le hb, uIcc_of_le hab]
          exact fun y hy ↦ ⟨ha.trans hy.1, hy.2⟩)
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint a ha) hint_ab
      have hnn : 0 ≤ ∫ s in a..b, (Real.sqrt (G s))⁻¹ :=
        intervalIntegral.integral_nonneg hab fun s _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    obtain ⟨hφg_c2, hgrad_b, hhess_b⟩ := prsExpTransform_comp_grad_hess_le hG hg_c2
      (hg_q.symm ▸ hL_pos) hg_grad hg_hess
    refine ⟨Φ ∘ g, hφg_c2, by simp [φ, hg_q, L], ?_, ?_, fun v ↦ ?_⟩
    · filter_upwards [hg_ge] with x hx
      exact hΦ_mono dist_nonneg (dist_nonneg.trans hx) hx
    · rw [hg_q] at hgrad_b
      exact hgrad_b.trans (div_le_div_of_nonneg_left zero_le_one hsqG0_pos
        (Real.sqrt_le_sqrt (hG.zero_le hL_pos.le)))
    · rw [hg_q] at hhess_b
      refine (hhess_b v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have h1_div_δ : 1 / δ ≤ 1 + B * Real.sqrt (G L) := by
        dsimp only [δ]
        rcases min_cases (1 : ℝ) (1 / (B * Real.sqrt (G L))) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, div_one]; linarith [mul_pos hB hsqGL_pos]
        · rw [h, one_div_one_div]; linarith
      have hδ_mul_κ : δ * κ ≤ B * Real.sqrt (G L) := by
        have h1 : δ ≤ 1 / (B * Real.sqrt (G L)) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ κ by positivity)
        have hsq : (Real.sqrt (G L)) ^ 2 = G L := Real.sq_sqrt hGL_pos.le
        have heq : 1 / (B * Real.sqrt (G L)) * κ = B * Real.sqrt (G L) := by
          dsimp only [κ]; field_simp [hB.ne', hsqGL_pos.ne']; nlinarith [hsq]
        linarith
      have hterm1 : (1 / δ + δ * κ / 3) / Real.sqrt (G L) ≤
          1 / Real.sqrt (G 0) + 4 / 3 * B := by
        have hnum : 1 / δ + δ * κ / 3 ≤ 1 + 4 / 3 * (B * Real.sqrt (G L)) := by linarith
        have hdiv := div_le_div_of_nonneg_right hnum hsqGL_pos.le
        have hsimp : (1 + 4 / 3 * (B * Real.sqrt (G L))) / Real.sqrt (G L) =
            1 / Real.sqrt (G L) + 4 / 3 * B := by field_simp [hsqGL_pos.ne']
        have hinv_le : 1 / Real.sqrt (G L) ≤ 1 / Real.sqrt (G 0) :=
          div_le_div_of_nonneg_left zero_le_one hsqG0_pos
            (Real.sqrt_le_sqrt (hG.zero_le hL_pos.le))
        linarith
      have hterm2 : (1 : ℝ) ^ 2 / G L ≤ 1 / G 0 := by
        simpa only [one_pow] using
          div_le_div_of_nonneg_left zero_le_one hG0_pos (hG.zero_le hL_pos.le)
      dsimp only [M₂]
      linarith
  have hex : ∀ k : ℕ, ∃ x : M, 1 ≤ k →
      sSup (range u) - 1 / (k : ℝ) < u x ∧ ‖mgradient I u x‖ < 1 / (k : ℝ) ∧
        (∀ v : TangentSpace I x, hessian I u x v v ≤ (1 / (k : ℝ)) * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → hessian I u x v v < (1 / (k : ℝ)) * ‖v‖ ^ 2) := fun k ↦ by
    by_cases hk : 1 ≤ k
    · obtain ⟨x, hx⟩ := hpt (1 / (k : ℝ)) (by positivity)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨p, fun h ↦ absurd h hk⟩
  exact ⟨fun k ↦ (hex k).choose, fun k hk ↦ (hex k).choose_spec hk⟩

/-- **Omori–Yau Hessian maximum principle under upper-bounded sectional curvature and
iterated-logarithm scalar curvature decay.**
On a complete boundaryless `C^∞` Riemannian manifold of dimension `m ≥ 2` whose sectional curvatures
are bounded above by `K₀` and whose scalar curvature obeys the iterated-logarithm lower bound
`-C * Real.iteratedLogQuadFactor k (dist p x) ≤ S(x)` outside a ball `R₀`, the Omori–Yau Hessian
maximum principle holds for every bounded-above `C²` function `u : M → ℝ`. -/
theorem exists_omoriYau_hessian_sequence_of_scalarCurvature_iteratedLog_decay [CompleteSpace M]
    (hm : 2 ≤ Module.finrank ℝ E) (p : M) (k : ℕ) {K₀ C R₀ : ℝ}
    (hC : 0 < C) (hR₀ : Real.iteratedExp k 1 ≤ R₀)
    (hK_le : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ K₀)
    (hS_ge : ∀ x : M, R₀ ≤ dist p x →
      -C * Real.iteratedLogQuadFactor k (dist p x) ≤
        (leviCivitaConnection I M).scalarCurvature x)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u)) :
    ∃ xSeq : ℕ → M, ∀ n : ℕ, 1 ≤ n →
      sSup (range u) - 1 / (n : ℝ) < u (xSeq n) ∧
        ‖mgradient I u (xSeq n)‖ < 1 / (n : ℝ) ∧
        (∀ v : TangentSpace I (xSeq n), hessian I u (xSeq n) v v ≤ (1 / (n : ℝ)) * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I (xSeq n), v ≠ 0 →
          hessian I u (xSeq n) v v < (1 / (n : ℝ)) * ‖v‖ ^ 2) := by
  set D : ℝ := C / 2 +
    |((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) - 2) * K₀| / 2
  have hD_pos : 0 < D := by positivity
  set B : ℝ := Real.sqrt D
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hD_pos
  have hR₀_nn : 0 ≤ R₀ := le_trans (by linarith [Real.one_le_iteratedExp_one k]) hR₀
  refine exists_omoriYau_hessian_sequence_of_radialSectionalCurvature_ge p
    (isPRSComparisonFunction_iteratedLogPRSKernel k) hB_pos hR₀_nn ?_ hu hubdd
  intro γ L _ _ hγ_sp hγ_min t ht v hv horth
  have ht0 : 0 ≤ t := hR₀_nn.trans ht.1
  have hdist : dist p (γ t) = t := hγ_min t ⟨ht0, ht.2⟩
  have hS_t : -C * Real.iteratedLogQuadFactor k t ≤
      (leviCivitaConnection I M).scalarCurvature (γ t) := by
    simpa only [hdist] using hS_ge (γ t) (by rw [hdist]; exact ht.1)
  have hv_lin : LinearIndependent ℝ ![v, curveVelocity I γ t] := by
    have hdet : (Matrix.gram ℝ ![v, curveVelocity I γ t]).det ≠ 0 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        horth]
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      have hvel_pos : 0 < ‖curveVelocity I γ t‖ ^ 2 := by
        rw [hγ_sp t]; norm_num
      nlinarith
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdet
  have hbridge := exists_sectionalCurvature_ge_of_scalarCurvature_ge_of_le hm (hK_le (γ t)) hS_t
    v (curveVelocity I γ t) hv_lin
  have hG_ge_one : 1 ≤ Real.iteratedLogPRSKernel k t :=
    (Real.one_le_iteratedLogPRSKernel_zero k).trans
      ((isPRSComparisonFunction_iteratedLogPRSKernel k).zero_le ht0)
  have hquad_le_G : Real.iteratedLogQuadFactor k t ≤ Real.iteratedLogPRSKernel k t := by
    rw [Real.iteratedLogPRSKernel_def]
    have hexp_pos : 0 < Real.iteratedExp k 1 :=
      lt_of_lt_of_le zero_lt_one (Real.one_le_iteratedExp_one k)
    have hlt : Real.iteratedExp k 0 < t :=
      (Real.strictMono_iteratedExp k zero_lt_one).trans_le (hR₀.trans ht.1)
    exact (Real.strictMonoOn_iteratedLogQuadFactor k).monotoneOn hlt
      (by change Real.iteratedExp k 0 < t + Real.iteratedExp k 1; linarith) (by linarith)
  have hBsq : B ^ 2 = D := Real.sq_sqrt hD_pos.le
  have h1 : C / 2 * Real.iteratedLogQuadFactor k t ≤ C / 2 * Real.iteratedLogPRSKernel k t :=
    mul_le_mul_of_nonneg_left hquad_le_G (by positivity)
  have h2 : ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) - 2) * K₀ / 2 ≤
      |((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) - 2) * K₀| / 2 *
        Real.iteratedLogPRSKernel k t := by
    calc ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) - 2) * K₀ / 2
        ≤ |((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) - 2) * K₀| / 2 :=
          div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hG_ge_one
  have h3 : -(B ^ 2) * Real.iteratedLogPRSKernel k t ≤
      (-C * Real.iteratedLogQuadFactor k t -
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) - 2) * K₀) / 2 := by
    rw [hBsq]; dsimp only [D]; linarith
  exact h3.trans hbridge

end CutLocusFreeOmoriYau

end TauCeti.Manifold

end
