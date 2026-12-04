/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TakensEmbedding.PeriodicOrbit
public import TauCeti.Geometry.Diffeomorphism.Topology

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Linear Perturbation Rays and Openness of Periodic-Point Loci

This module provides the linear perturbation ray for $N$-elementary endomorphisms and the weak
Whitney $C^2$ continuity, compact-set openness, and local persistence estimates for fixed points of
iterates of $C^2$ diffeomorphisms on a Hausdorff boundaryless $C^\infty$ manifold $M$ modelled on a
finite-dimensional real normed space $E$. All results are proved unconditionally under standard
Lean axioms and accompany
(`\label{sec:takens-periodic-openness}`).

## Main declarations

* `Dynamics.exists_linear_perturbation_ray_isElementaryEnd`: given a bijective linear endomorphism
  $A$ of $E$ and $N \in \mathbb{N}$, there exist $L \in \mathrm{End}(E)$ and $t_0 > 0$ such that
  $(\mathrm{id} + t L) \circ A$ is $N$-elementary for all $t \in (0, t_0)$.
* `Dynamics.continuous_diffeomorph_trans`: joint weak Whitney $C^2$ continuity of diffeomorphism
  composition $(\varphi, \psi) \mapsto \psi \circ \varphi$.
* `Dynamics.isOpen_setOf_mapsTo_on_compact`: openness in $\mathrm{Diff}^2(M)$ of mapping a compact
  subset $D \subseteq M$ into an open subset $V \subseteq M$ under $\varphi^k$.
* `Dynamics.isOpen_setOf_no_fixed_on_compact`: openness in $\mathrm{Diff}^2(M)$ of having no
  fixed points of $\varphi^k$ on a compact set $K \subseteq M$.
* `Dynamics.bijective_fderiv_extChartAt_sub_id_iff`: chart-coordinate conjugation characterization
  of nondegeneracy of a fixed point.
* `Dynamics.isOpen_setOf_fixed_nondegenerate_on_compact`: openness in $\mathrm{Diff}^2(M)$ of
  nondegeneracy of all fixed points of $\varphi^k$ lying in a compact set $D \subseteq M$.
* `Dynamics.exists_mem_nhds_uniform_unique_fixed`: uniform local uniqueness of fixed points of
  $\varphi^k$ near a nondegenerate fixed point of $\varphi_0^k$.
* `Dynamics.exists_mem_nhds_fixed_eq_of_nondegenerate`: on a compact manifold $M$, a $C^2$-nearby
  diffeomorphism preserving all fixed points of $\varphi_0^k$ introduces no new fixed points when
  all fixed points of $\varphi_0^k$ are nondegenerate.
-/

public section

noncomputable section

open Filter Function Metric Polynomial Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Dynamics

section LinearRay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem bijective_iff_det_ne_zero (T : E →L[ℝ] E) :
    Function.Bijective T ↔ LinearMap.det T.toLinearMap ≠ 0 := by
  constructor
  · intro hbij
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective T.toLinearMap hbij)).ne_zero
  · intro hdet
    exact (LinearMap.equivOfDetNeZero T.toLinearMap hdet).bijective

private theorem derivative_natDegree_of_monic_pos {p : ℝ[X]} (hp : p.Monic)
    (hpos : 0 < p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
  have hne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, hp.coeff_natDegree, one_mul]
    positivity
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

private theorem separable_iff_sylvester_det_ne_zero {d : ℕ} (hd : 0 < d) {p : ℝ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = d) :
    p.Separable ↔ (Polynomial.sylvester p p.derivative d (d - 1)).det ≠ 0 := by
  have hdeg' : p.derivative.natDegree = d - 1 := by
    rw [← hdeg]
    exact derivative_natDegree_of_monic_pos hp (hdeg ▸ hd)
  rw [Polynomial.separable_def, ← Polynomial.isUnit_resultant_iff_isCoprime hp,
    isUnit_iff_ne_zero, Polynomial.resultant, hdeg, hdeg']

private theorem exists_pos_forall_Ioo_eval_ne_zero {Q : ℝ[X]} (hQ : Q ≠ 0) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ → Q.eval t ≠ 0 := by
  classical
  set S : Finset ℝ := Q.roots.toFinset.filter (0 < ·)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun t ht0 htlt hev ↦ ?_⟩
    have htS : t ∈ S := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hev), ht0⟩
    exact (Finset.min'_le S t htS).not_gt htlt
  · refine ⟨1, zero_lt_one, fun t ht0 _ hev ↦ hS ⟨t, ?_⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hev), ht0⟩

/-- **Linear perturbation ray for `N`-elementary endomorphisms.** Given a bijective continuous
linear endomorphism `A` of a finite-dimensional real normed space `E` and `N : ℕ`, there exist a
continuous linear endomorphism `L` and a threshold `t₀ > 0` such that `(id + t • L).comp A` is
`N`-elementary for every `t ∈ (0, t₀)`. -/
theorem exists_linear_perturbation_ray_isElementaryEnd
    (A : E →L[ℝ] E) (hA : Function.Bijective A) (N : ℕ) :
    ∃ L : E →L[ℝ] E, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ →
      IsElementaryEnd N ((ContinuousLinearMap.id ℝ E + t • L).comp A) := by
  set d := Module.finrank ℝ E
  by_cases hd : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨0, 1, zero_lt_one, fun t _ _ ↦ ?_⟩
    rw [isElementaryEnd_def]
    refine ⟨fun m _ _ ↦ Function.bijective_of_subsingleton _, ?_⟩
    have hdeg : (LinearMap.charpoly
        ((ContinuousLinearMap.id ℝ E + t • (0 : E →L[ℝ] E)).comp A).toLinearMap).natDegree =
        0 := by
      rw [LinearMap.charpoly_natDegree]
      exact hd
    rw [Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) hdeg]
    exact Polynomial.separable_one
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨L, _, hL⟩ := exists_small_linear_perturbation_isElementaryEnd A hA N zero_lt_one
    set b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
    set M_A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b A.toLinearMap
    set M_LA : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b (L.comp A).toLinearMap
    set M_poly : Matrix (Fin d) (Fin d) ℝ[X] :=
      Matrix.of fun i j ↦ C (M_A i j) + X * C (M_LA i j)
    have hM_eval : ∀ t : ℝ,
        M_poly.map (Polynomial.evalRingHom t) =
          LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E + t • L).comp A).toLinearMap := by
      intro t
      have hlin : ((ContinuousLinearMap.id ℝ E + t • L).comp A).toLinearMap =
          A.toLinearMap + t • (L.comp A).toLinearMap := by
        ext v
        simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]
      rw [hlin, map_add, map_smul]
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M_poly, M_A, M_LA]
    set P_m : ℕ → ℝ[X] := fun m ↦ (M_poly ^ m - 1).det
    set P_sep : ℝ[X] :=
      (Polynomial.sylvester M_poly.charpoly M_poly.charpoly.derivative d (d - 1)).det
    set Q : ℝ[X] := P_sep * ∏ m ∈ Finset.Icc 1 N, P_m m
    have hPm_eval : ∀ (m : ℕ) (t : ℝ),
        (P_m m).eval t =
          LinearMap.det
            ((((ContinuousLinearMap.id ℝ E + t • L).comp A) ^ m -
              ContinuousLinearMap.id ℝ E).toLinearMap) := by
      intro m t
      change (Polynomial.evalRingHom t) (M_poly ^ m - 1).det = _
      rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
      congr 1
      change (M_poly ^ m - 1).map (Polynomial.evalRingHom t) = _
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
        ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hM_eval,
        ContinuousLinearMap.toLinearMap_sub, map_sub, ContinuousLinearMap.toLinearMap_pow,
        ← LinearMap.toMatrix_pow, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]
    have hPsep_eval : ∀ t : ℝ,
        P_sep.eval t =
          (Polynomial.sylvester
            (LinearMap.charpoly ((ContinuousLinearMap.id ℝ E + t • L).comp A).toLinearMap)
            (LinearMap.charpoly
              ((ContinuousLinearMap.id ℝ E + t • L).comp A).toLinearMap).derivative
            d (d - 1)).det := by
      intro t
      change (Polynomial.evalRingHom t)
        (Polynomial.sylvester M_poly.charpoly M_poly.charpoly.derivative d (d - 1)).det = _
      rw [RingHom.map_det, ← Polynomial.sylvester_map_map,
        ← Matrix.charpoly_map, ← Polynomial.derivative_map, ← Matrix.charpoly_map,
        hM_eval, LinearMap.charpoly_toMatrix]
    have hQ1 : Q.eval 1 ≠ 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hL' := (isElementaryEnd_def N _).mp hL
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_)
      · rw [hPsep_eval 1, one_smul]
        exact (separable_iff_sylvester_det_ne_zero hdpos (LinearMap.charpoly_monic _)
          (LinearMap.charpoly_natDegree _)).mp hL'.2
      · rw [Finset.mem_Icc] at hm
        rw [hPm_eval m 1, one_smul]
        exact (bijective_iff_det_ne_zero _).mp (hL'.1 m hm.1 hm.2)
    have hQne : Q ≠ 0 := fun h0 ↦ hQ1 (by simp [h0])
    obtain ⟨t₀, ht₀, hQt⟩ := exists_pos_forall_Ioo_eval_ne_zero hQne
    refine ⟨L, t₀, ht₀, fun t ht0 htlt ↦ ?_⟩
    have hne : Q.eval t ≠ 0 := hQt t ht0 htlt
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at hne
    rw [isElementaryEnd_def]
    refine ⟨fun m hm1 hmN ↦ ?_, ?_⟩
    · rw [bijective_iff_det_ne_zero, ← hPm_eval m t]
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) m
        (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)
    · rw [separable_iff_sylvester_det_ne_zero hdpos (LinearMap.charpoly_monic _)
        (LinearMap.charpoly_natDegree _), ← hPsep_eval t]
      exact left_ne_zero_of_mul hne

end LinearRay

section ContinuityAndOpenness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isOpen_setOf_bijective_sub_id :
    IsOpen {A : E →L[ℝ] E | Function.Bijective (A - ContinuousLinearMap.id ℝ E)} := by
  have heq : {A : E →L[ℝ] E | Function.Bijective (A - ContinuousLinearMap.id ℝ E)} =
      (fun A : E →L[ℝ] E ↦ A - ContinuousLinearMap.id ℝ E) ⁻¹'
        {L : E →L[ℝ] E | Function.Injective L} := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  rw [heq]
  exact ContinuousLinearMap.isOpen_injective.preimage (continuous_id.sub continuous_const)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Chart-coordinate characterization of fixed-point nondegeneracy: at a fixed point `z` of a
differentiable self-map `f` lying in the extended chart source around `x`, `D(f)_z - id` is
bijective if and only if the chart-conjugated Fréchet derivative minus the identity is bijective. -/
theorem bijective_fderiv_extChartAt_sub_id_iff
    {f : M → M} {x z : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f z)
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).source) (hfz : f z = z) :
    Function.Bijective
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) x ∘ f ∘ (extChartAt 𝓘(ℝ, E) x).symm)
          (extChartAt 𝓘(ℝ, E) x z) - ContinuousLinearMap.id ℝ E) ↔
      Function.Bijective (mfderivEnd (E := E) f z - ContinuousLinearMap.id ℝ E) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by decide)
  set e := extChartAt 𝓘(ℝ, E) x
  set L : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) z x z
  set R : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x z z
  have hconj : fderiv ℝ (e ∘ f ∘ e.symm) (e z) = L.comp ((mfderivEnd (E := E) f z).comp R) := by
    have h := hf.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm
      (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (β := x) (α := x) hz (hfz.symm ▸ hz)
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h
    rw [h, hfz]
    rfl
  have hz_self : z ∈ (extChartAt 𝓘(ℝ, E) z).source := mem_extChartAt_source z
  have hLR : L.comp R = ContinuousLinearMap.id ℝ E := by
    ext v
    have hcomp := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (w := x) (x := z) (y := x) (z := z)
      ⟨⟨hz, hz_self⟩, hz⟩ (v := v)
    have hself := tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := x) (z := z) hz (v := v)
    exact hcomp.trans hself
  have hRL : R.comp L = ContinuousLinearMap.id ℝ E := by
    ext v
    have hcomp := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (w := z) (x := x) (y := z) (z := z)
      ⟨⟨hz_self, hz⟩, hz_self⟩ (v := v)
    have hself := tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := z) (z := z) hz_self (v := v)
    exact hcomp.trans hself
  have hsub : fderiv ℝ (e ∘ f ∘ e.symm) (e z) - ContinuousLinearMap.id ℝ E =
      L.comp ((mfderivEnd (E := E) f z - ContinuousLinearMap.id ℝ E).comp R) := by
    rw [hconj, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.id_comp, hLR]
  rw [hsub]
  have hLbij : Function.Bijective L :=
    ⟨Function.LeftInverse.injective (fun v ↦ by simpa using DFunLike.congr_fun hRL v),
      Function.RightInverse.surjective (fun v ↦ by simpa using DFunLike.congr_fun hLR v)⟩
  have hRbij : Function.Bijective R :=
    ⟨Function.LeftInverse.injective (fun v ↦ by simpa using DFunLike.congr_fun hLR v),
      Function.RightInverse.surjective (fun v ↦ by simpa using DFunLike.congr_fun hRL v)⟩
  constructor
  · intro h
    have h1 := (hRbij.comp h).comp hLbij
    convert h1 using 1
    ext v
    simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
    have hRLv := DFunLike.congr_fun hRL
      ((mfderivEnd (E := E) f z - ContinuousLinearMap.id ℝ E) (R (L v)))
    have hRLv' := DFunLike.congr_fun hRL v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hRLv hRLv'
    rw [hRLv, hRLv']
  · intro h
    exact hLbij.comp (h.comp hRbij)

variable [CompactSpace M] [T2Space M]

private def contMDiffMapIterate {k : ℕ∞ω} :
    ℕ → C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), M⟯ → C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), M⟯
  | 0, _ => ContMDiffMap.id
  | i + 1, φ => (contMDiffMapIterate i φ).comp φ

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem coe_contMDiffMapIterate {k : ℕ∞ω}
    (φ : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), M⟯) :
    ∀ i : ℕ, ⇑(contMDiffMapIterate (E := E) (M := M) i φ) = (⇑φ)^[i]
  | 0 => rfl
  | i + 1 => by
    change ⇑(contMDiffMapIterate (E := E) (M := M) i φ) ∘ ⇑φ = (⇑φ)^[i + 1]
    rw [coe_contMDiffMapIterate φ i, Function.iterate_succ]

omit [CompactSpace M] [T2Space M] in
private theorem continuous_contMDiffMapIterate (i : ℕ) :
    Continuous (contMDiffMapIterate (E := E) (M := M) (k := 2) i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (ih.prodMk continuous_id)

omit [T2Space M] in
private theorem continuous_diffeomorphIterate_toContMDiffMap (k : ℕ) :
    Continuous (fun φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M ↦
      contMDiffMapIterate (E := E) (M := M) k φ.toContMDiffMap) :=
  (continuous_contMDiffMapIterate k).comp Diffeomorph.continuous_toContMDiffMap

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem coe_contMDiffMapIterate_diffeomorph (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (k : ℕ) :
    ⇑(contMDiffMapIterate (E := E) (M := M) k φ.toContMDiffMap) = (⇑φ)^[k] := by
  rw [coe_contMDiffMapIterate]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem contMDiff_diffeomorph_iterate (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    ∀ k : ℕ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (φ^[k])
  | 0 => contMDiff_id
  | k + 1 => by
    rw [Function.iterate_succ']
    exact φ.contMDiff.comp (contMDiff_diffeomorph_iterate φ k)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem fderivWithin_extChartAt_iterate_eq_mfderivEnd
    (φ₀ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (k : ℕ) {x : M} (hfix : φ₀^[k] x = x) :
    fderivWithin ℝ
        (extChartAt 𝓘(ℝ, E) x ∘ ⇑(contMDiffMapIterate (E := E) (M := M) k φ₀.toContMDiffMap) ∘
          (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x).target (extChartAt 𝓘(ℝ, E) x x) =
      mfderivEnd (E := E) (φ₀^[k]) x := by
  have hw₀ : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds hw₀)]
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ₀^[k]) x :=
    (contMDiff_diffeomorph_iterate φ₀ k).mdifferentiable (by decide) x
  have h1 := hmd.mfderiv_eq_fderiv_extChartAt_conj (y := x) hfix
  ext v
  rw [mfderivEnd_apply, h1, coe_contMDiffMapIterate_diffeomorph]
  rfl

omit [T2Space M] in
/-- Joint continuity of diffeomorphism composition `(φ, ψ) ↦ φ.trans ψ` in the weak Whitney $C^2$
topology. -/
theorem continuous_diffeomorph_trans :
    Continuous (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) ↦
      p.1.trans p.2) := by
  rw [Diffeomorph.continuous_weakWhitney_iff]
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((Diffeomorph.continuous_toContMDiffMap.comp continuous_snd).prodMk
      (Diffeomorph.continuous_toContMDiffMap.comp continuous_fst))

omit [T2Space M] in
private theorem continuous_eval_iterate (k : ℕ) :
    Continuous (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × M ↦ (p.1)^[k] p.2) := by
  have heq : (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × M ↦ (p.1)^[k] p.2) =
      fun p ↦ (contMDiffMapIterate (E := E) (M := M) k p.1.toContMDiffMap) p.2 := by
    ext ⟨φ, z⟩
    rw [coe_contMDiffMapIterate_diffeomorph]
  rw [heq]
  exact ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
    (((continuous_diffeomorphIterate_toContMDiffMap k).comp continuous_fst).prodMk continuous_snd)

omit [T2Space M] in
/-- Openness in the weak Whitney $C^2$ topology of the set of diffeomorphisms whose $k$-th iterate
maps a compact subset `D ⊆ M` into an open subset `V ⊆ M`. -/
theorem isOpen_setOf_mapsTo_on_compact {D V : Set M} (hD : IsCompact D) (hV : IsOpen V)
    (k : ℕ) :
    IsOpen {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M | ∀ z ∈ D, φ^[k] z ∈ V} := by
  have hopen : IsOpen ((fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × M ↦ (p.1)^[k] p.2) ⁻¹' V) :=
    hV.preimage (continuous_eval_iterate k)
  rw [isOpen_iff_eventually]
  intro φ₀ hφ₀
  refine hD.eventually_forall_of_forall_eventually fun z hz ↦ ?_
  exact hopen.mem_nhds (hφ₀ z hz)

/-- Openness in the weak Whitney $C^2$ topology of the set of diffeomorphisms whose $k$-th iterate
has no fixed points on a compact subset `K ⊆ M`. -/
theorem isOpen_setOf_no_fixed_on_compact {K : Set M} (hK : IsCompact K) (k : ℕ) :
    IsOpen {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M | ∀ z ∈ K, φ^[k] z ≠ z} := by
  let evalPair : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × M → M × M := fun p ↦ ((p.1)^[k] p.2, p.2)
  have heval : Continuous evalPair := (continuous_eval_iterate k).prodMk continuous_snd
  have hopen : IsOpen (evalPair ⁻¹' (Set.diagonal M)ᶜ) :=
    isClosed_diagonal.isOpen_compl.preimage heval
  rw [isOpen_iff_eventually]
  intro φ₀ hφ₀
  refine hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
  exact hopen.mem_nhds (hφ₀ z hz)

private theorem exists_open_fixed_nondegenerate_at
    (φ₀ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (k : ℕ) (x : M)
    (hx : φ₀^[k] x = x →
      Function.Bijective (mfderivEnd (E := E) (φ₀^[k]) x - ContinuousLinearMap.id ℝ E)) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀, ∀ z ∈ O, φ^[k] z = z →
        Function.Bijective (mfderivEnd (E := E) (φ^[k]) z - ContinuousLinearMap.id ℝ E) := by
  by_cases hfix : φ₀^[k] x = x
  · set e := extChartAt 𝓘(ℝ, E) x
    set w₀ := e x
    have hw₀ : w₀ ∈ e.target := mem_extChartAt_target x
    set ψ : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), M⟯ :=
      fun φ ↦ contMDiffMapIterate (E := E) (M := M) k φ.toContMDiffMap
    have hψ_cont : Continuous ψ := continuous_diffeomorphIterate_toContMDiffMap k
    have hψ₀x : ψ φ₀ (e.symm w₀) ∈ e.source := by
      rw [coe_contMDiffMapIterate_diffeomorph, e.left_inv (mem_extChartAt_source x), hfix]
      exact mem_extChartAt_source x
    have hfd₀ : fderivWithin ℝ (e ∘ ψ φ₀ ∘ e.symm) e.target w₀ =
        mfderivEnd (E := E) (φ₀^[k]) x :=
      fderivWithin_extChartAt_iterate_eq_mfderivEnd φ₀ k hfix
    have hV_mem : {A : E →L[ℝ] E | Function.Bijective (A - ContinuousLinearMap.id ℝ E)} ∈
        𝓝 (fderivWithin ℝ (e ∘ ψ φ₀ ∘ e.symm) e.target w₀) := by
      rw [hfd₀]
      exact isOpen_setOf_bijective_sub_id.mem_nhds (hx hfix)
    have ht_map : Tendsto (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × E ↦ (ψ p.1, p.2))
        (𝓝 φ₀ ×ˢ 𝓝 w₀) (𝓝 (ψ φ₀) ×ˢ 𝓝[e.target] w₀) := by
      rw [(isOpen_extChartAt_target x).nhdsWithin_eq hw₀]
      exact hψ_cont.continuousAt.tendsto.prodMap tendsto_id
    have ht : ∀ᶠ p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × E in 𝓝 φ₀ ×ˢ 𝓝 w₀,
        Function.Bijective
          (fderivWithin ℝ (e ∘ ψ p.1 ∘ e.symm) e.target p.2 - ContinuousLinearMap.id ℝ E) :=
      ((TauCeti.tendsto_fderivWithin_extChartAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (x := x) (y := x)
        (by decide : (1 : ℕ∞ω) ≤ 2) hw₀ hψ₀x).comp ht_map).eventually hV_mem
    rw [← nhds_prod_eq] at ht
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨W', hW'sub, hW'open, hw₀W'⟩ := _root_.mem_nhds_iff.mp hW
    let O : Set M := e.source ∩ e ⁻¹' (e.target ∩ W')
    have hO_open : IsOpen O :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        ((isOpen_extChartAt_target x).inter hW'open)
    have hO_mem : x ∈ O := ⟨mem_extChartAt_source x, hw₀, hw₀W'⟩
    refine ⟨O, hO_open, hO_mem, Filter.eventually_of_mem hU fun φ hφU z hzO hzf ↦ ?_⟩
    have hp := hUW (mk_mem_prod hφU (hW'sub hzO.2.2))
    simp only [mem_ofPred_eq] at hp
    have hψeq : (⇑(ψ φ) : M → M) = φ^[k] := coe_contMDiffMapIterate_diffeomorph φ k
    rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds hzO.2.1), hψeq] at hp
    have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[k]) z :=
      (contMDiff_diffeomorph_iterate φ k).mdifferentiable (by decide) z
    exact (bijective_fderiv_extChartAt_sub_id_iff hmd hzO.1 hzf).mp hp
  · let evalPair : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × M → M × M := fun p ↦ ((p.1)^[k] p.2, p.2)
    have hopen : IsOpen (evalPair ⁻¹' (Set.diagonal M)ᶜ) :=
      isClosed_diagonal.isOpen_compl.preimage ((continuous_eval_iterate k).prodMk continuous_snd)
    have ht : evalPair ⁻¹' (Set.diagonal M)ᶜ ∈ 𝓝 (φ₀, x) := hopen.mem_nhds hfix
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨O, hOW, hO_open, hxO⟩ := _root_.mem_nhds_iff.mp hW
    exact ⟨O, hO_open, hxO, Filter.eventually_of_mem hU fun φ hφU z hzO hzf ↦
      absurd hzf (hUW (mk_mem_prod hφU (hOW hzO)))⟩

/-- Openness in the weak Whitney $C^2$ topology of the locus of diffeomorphisms whose $k$-th
iterate has nondegenerate fixed points throughout a compact set `D ⊆ M`. -/
theorem isOpen_setOf_fixed_nondegenerate_on_compact {D : Set M} (hD : IsCompact D) (k : ℕ) :
    IsOpen {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M |
      ∀ z ∈ D, φ^[k] z = z →
        Function.Bijective (mfderivEnd (E := E) (φ^[k]) z - ContinuousLinearMap.id ℝ E)} := by
  rw [isOpen_iff_eventually]
  intro φ₀ hφ₀
  have hcov : ∀ x : M, ∃ O : Set M, IsOpen O ∧ (x ∈ D → x ∈ O) ∧
      (x ∈ D → ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀, ∀ z ∈ O, φ^[k] z = z →
        Function.Bijective (mfderivEnd (E := E) (φ^[k]) z - ContinuousLinearMap.id ℝ E)) := by
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨O, hO, hxO, hev⟩ := exists_open_fixed_nondegenerate_at φ₀ k x (hφ₀ x hx)
      exact ⟨O, hO, fun _ ↦ hxO, fun _ ↦ hev⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hx, fun h ↦ absurd h hx⟩
  choose O hO_open hO_mem hO_ev using hcov
  obtain ⟨t, htD, ht_fin, ht⟩ := hD.elim_finite_subcover_image (fun x _ ↦ hO_open x)
    fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hO_mem x hx⟩
  have hU : ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀, ∀ x ∈ t, ∀ z ∈ O x, φ^[k] z = z →
      Function.Bijective (mfderivEnd (E := E) (φ^[k]) z - ContinuousLinearMap.id ℝ E) :=
    ht_fin.eventually_all.mpr fun x hx ↦ hO_ev x (htD hx)
  filter_upwards [hU] with φ hφ z hzD hzf
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hzD)
  exact hφ x hx z hzx hzf

omit [T2Space M] in
/-- Uniform local uniqueness of fixed points near a nondegenerate fixed point `x` of `φ₀^[k]`:
there exists an open neighbourhood `O` of `x` such that every $C^2$-nearby diffeomorphism `φ` has
at most one fixed point of `φ^[k]` in `O`. -/
theorem exists_mem_nhds_uniform_unique_fixed
    {φ₀ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {k : ℕ} {x : M}
    (hfix : φ₀^[k] x = x)
    (hnd : Function.Bijective (mfderivEnd (E := E) (φ₀^[k]) x - ContinuousLinearMap.id ℝ E)) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀,
        ∀ y ∈ O, ∀ z ∈ O, φ^[k] y = y → φ^[k] z = z → y = z := by
  set e := extChartAt 𝓘(ℝ, E) x
  set w₀ := e x
  have hw₀ : w₀ ∈ e.target := mem_extChartAt_target x
  set A₀ : E →L[ℝ] E := mfderivEnd (E := E) (φ₀^[k]) x - ContinuousLinearMap.id ℝ E
  let L₀ : E ≃L[ℝ] E := (LinearEquiv.ofBijective A₀.toLinearMap hnd).toContinuousLinearEquiv
  set c : ℝ := (‖(L₀.symm : E →L[ℝ] E)‖ + 1)⁻¹
  have hc : 0 < c := by positivity
  have hc_le : ∀ v : E, c * ‖v‖ ≤ ‖A₀ v‖ := by
    intro v
    have h1 : ‖v‖ ≤ (‖(L₀.symm : E →L[ℝ] E)‖ + 1) * ‖A₀ v‖ := by
      have hsymm : L₀.symm (A₀ v) = v := L₀.symm_apply_apply v
      calc ‖v‖ = ‖L₀.symm (A₀ v)‖ := by rw [hsymm]
        _ ≤ ‖(L₀.symm : E →L[ℝ] E)‖ * ‖A₀ v‖ := (L₀.symm : E →L[ℝ] E).le_opNorm (A₀ v)
        _ ≤ (‖(L₀.symm : E →L[ℝ] E)‖ + 1) * ‖A₀ v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hdiv : c * ‖v‖ = ‖v‖ / (‖(L₀.symm : E →L[ℝ] E)‖ + 1) := by
      simp only [c, inv_mul_eq_div]
    rw [hdiv]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  set ψ : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), M⟯ :=
    fun φ ↦ contMDiffMapIterate (E := E) (M := M) k φ.toContMDiffMap
  have hψ_cont : Continuous ψ := continuous_diffeomorphIterate_toContMDiffMap k
  have hψ₀x : ψ φ₀ (e.symm w₀) ∈ e.source := by
    rw [coe_contMDiffMapIterate_diffeomorph, e.left_inv (mem_extChartAt_source x), hfix]
    exact mem_extChartAt_source x
  have hfd₀ : fderivWithin ℝ (e ∘ ψ φ₀ ∘ e.symm) e.target w₀ =
      mfderivEnd (E := E) (φ₀^[k]) x :=
    fderivWithin_extChartAt_iterate_eq_mfderivEnd φ₀ k hfix
  have ht_map : Tendsto (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × E ↦ (ψ p.1, p.2))
      (𝓝 φ₀ ×ˢ 𝓝 w₀) (𝓝 (ψ φ₀) ×ˢ 𝓝[e.target] w₀) := by
    rw [(isOpen_extChartAt_target x).nhdsWithin_eq hw₀]
    exact hψ_cont.continuousAt.tendsto.prodMap tendsto_id
  have hfd_ev : ∀ᶠ p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × E in 𝓝 φ₀ ×ˢ 𝓝 w₀,
      ‖fderivWithin ℝ (e ∘ ψ p.1 ∘ e.symm) e.target p.2 - mfderivEnd (E := E) (φ₀^[k]) x‖ <
        c / 2 := by
    have hball : Metric.ball (fderivWithin ℝ (e ∘ ψ φ₀ ∘ e.symm) e.target w₀) (c / 2) ∈
        𝓝 (fderivWithin ℝ (e ∘ ψ φ₀ ∘ e.symm) e.target w₀) :=
      Metric.ball_mem_nhds _ (half_pos hc)
    have ht := ((TauCeti.tendsto_fderivWithin_extChartAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
      (x := x) (y := x) (by decide : (1 : ℕ∞ω) ≤ 2) hw₀ hψ₀x).comp ht_map).eventually hball
    filter_upwards [ht] with p hp
    dsimp only [Function.comp_apply] at hp
    rwa [dist_eq_norm, hfd₀] at hp
  have hsrc_ev : ∀ᶠ p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × E in 𝓝 φ₀ ×ˢ 𝓝 w₀,
      ψ p.1 (e.symm p.2) ∈ e.source :=
    ht_map.eventually (ContMDiffMap.eventually_mem_extChartAt_source hw₀ hψ₀x)
  have hboth := hfd_ev.and hsrc_ev
  rw [← nhds_prod_eq] at hboth
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hboth
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem hW ((isOpen_extChartAt_target x).mem_nhds hw₀))
  let O : Set M := e.source ∩ e ⁻¹' Metric.ball w₀ r
  have hO_open : IsOpen O :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  have hO_mem : x ∈ O := ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  refine ⟨O, hO_open, hO_mem, Filter.eventually_of_mem hU fun φ hφU y hyO z hzO hyf hzf ↦ ?_⟩
  let h : E → E := fun u ↦ e (ψ φ (e.symm u)) - u - A₀ u
  have hdiff : ∀ u ∈ Metric.ball w₀ r,
      DifferentiableAt ℝ h u ∧ ‖fderiv ℝ h u‖ ≤ c / 2 := by
    intro u hu
    have huW : u ∈ W := (hrsub hu).1
    have hut : u ∈ e.target := (hrsub hu).2
    have hpair := hUW (mk_mem_prod hφU huW)
    have hcd : ContDiffWithinAt ℝ 2 (e ∘ ψ φ ∘ e.symm) e.target u :=
      (ψ φ).contDiffWithinAt_extChartAt hut hpair.2
    have hda_f : DifferentiableAt ℝ (e ∘ ψ φ ∘ e.symm) u :=
      (hcd.differentiableWithinAt (by decide)).differentiableAt
        ((isOpen_extChartAt_target x).mem_nhds hut)
    have hda_h : DifferentiableAt ℝ h u :=
      (hda_f.sub differentiableAt_id).sub A₀.differentiableAt
    have hfd_h : fderiv ℝ h u =
        fderivWithin ℝ (e ∘ ψ φ ∘ e.symm) e.target u - mfderivEnd (E := E) (φ₀^[k]) x := by
      have h1 : HasFDerivAt h
          (fderiv ℝ (e ∘ ψ φ ∘ e.symm) u - ContinuousLinearMap.id ℝ E - A₀) u :=
        (hda_f.hasFDerivAt.sub (hasFDerivAt_id u)).sub A₀.hasFDerivAt
      rw [h1.fderiv, fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds hut)]
      ext v
      simp [A₀]
    exact ⟨hda_h, hfd_h ▸ hpair.1.le⟩
  have hmvt : ‖h (e y) - h (e z)‖ ≤ (c / 2) * ‖e y - e z‖ :=
    (convex_ball w₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ (hdiff u hu).1) (fun u hu ↦ (hdiff u hu).2) hzO.2 hyO.2
  have hψeq : (⇑(ψ φ) : M → M) = φ^[k] := coe_contMDiffMapIterate_diffeomorph φ k
  have hhy : h (e y) = -A₀ (e y) := by
    dsimp only [h]
    rw [hψeq, e.left_inv hyO.1, hyf, sub_self, zero_sub]
  have hhz : h (e z) = -A₀ (e z) := by
    dsimp only [h]
    rw [hψeq, e.left_inv hzO.1, hzf, sub_self, zero_sub]
  have hnorm : ‖h (e y) - h (e z)‖ = ‖A₀ (e y - e z)‖ := by
    rw [hhy, hhz, map_sub, neg_sub_neg, norm_sub_rev]
  have hle : c * ‖e y - e z‖ ≤ (c / 2) * ‖e y - e z‖ :=
    (hc_le (e y - e z)).trans (hnorm ▸ hmvt)
  have hzero : ‖e y - e z‖ = 0 := by
    have hnn : 0 ≤ ‖e y - e z‖ := norm_nonneg _
    nlinarith
  exact e.injOn hyO.1 hzO.1 (sub_eq_zero.mp (norm_eq_zero.mp hzero))

/-- If all fixed points of `φ₀^[k]` on a compact manifold `M` are nondegenerate, then every
$C^2$-nearby diffeomorphism `φ` that still fixes all fixed points of `φ₀^[k]` has the exact same
fixed-point set for its $k$-th iterate. -/
theorem exists_mem_nhds_fixed_eq_of_nondegenerate
    {φ₀ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {k : ℕ}
    (hnd : ∀ y : M, φ₀^[k] y = y →
      Function.Bijective (mfderivEnd (E := E) (φ₀^[k]) y - ContinuousLinearMap.id ℝ E)) :
    ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀,
      (∀ y : M, φ₀^[k] y = y → φ^[k] y = y) →
        {y : M | φ^[k] y = y} = {y : M | φ₀^[k] y = y} := by
  have hcont_it : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (φ₀^[k]) := contMDiff_diffeomorph_iterate φ₀ k
  have hSfin : {y : M | φ₀^[k] y = y}.Finite :=
    finite_setOf_fixed_of_bijective_mfderivEnd_sub_id hcont_it hnd
  have hcov : ∀ y : M, ∃ O : Set M, IsOpen O ∧ (φ₀^[k] y = y → y ∈ O) ∧
      (φ₀^[k] y = y → ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀,
        ∀ a ∈ O, ∀ b ∈ O, φ^[k] a = a → φ^[k] b = b → a = b) := by
    intro y
    by_cases hy : φ₀^[k] y = y
    · obtain ⟨O, hO, hyO, hev⟩ := exists_mem_nhds_uniform_unique_fixed hy (hnd y hy)
      exact ⟨O, hO, fun _ ↦ hyO, fun _ ↦ hev⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hy, fun h ↦ absurd h hy⟩
  choose O hO_open hO_mem hO_ev using hcov
  let K_out : Set M := (⋃ y ∈ {z : M | φ₀^[k] z = z}, O y)ᶜ
  have hK_cpt : IsCompact K_out :=
    (isOpen_biUnion fun y _ ↦ hO_open y).isClosed_compl.isCompact
  have hno_out : ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀, ∀ z ∈ K_out, φ^[k] z ≠ z :=
    (isOpen_setOf_no_fixed_on_compact hK_cpt k).mem_nhds fun z hz hzf ↦
      hz (mem_iUnion₂.mpr ⟨z, hzf, hO_mem z hzf⟩)
  have hall : ∀ᶠ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M in 𝓝 φ₀,
      ∀ y ∈ {z : M | φ₀^[k] z = z},
        ∀ a ∈ O y, ∀ b ∈ O y, φ^[k] a = a → φ^[k] b = b → a = b :=
    hSfin.eventually_all.mpr fun y hy ↦ hO_ev y hy
  filter_upwards [hno_out, hall] with φ hφ_out hφ_uniq hsub
  ext z
  constructor
  · intro hzf
    by_contra hznot
    have hzmem : z ∈ ⋃ y ∈ {w : M | φ₀^[k] w = w}, O y := by
      by_contra hnout
      exact hφ_out z hnout hzf
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hzmem
    have hzy_eq : z = y := hφ_uniq y hy z hzy y (hO_mem y hy) hzf (hsub y hy)
    exact hznot (hzy_eq.symm ▸ hy)
  · exact hsub z

end ContinuityAndOpenness

end Dynamics
