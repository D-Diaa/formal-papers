/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.LocalSpectral.Duality
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Module.FilledHull

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Module.RieszLemma
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Invariant-Subspace Restrictions, Filled-Hull Enclosure, and Shift Witnesses

This module proves local-spectrum bounds and the Radjavi--Rosenthal filled-hull spectral enclosure
theorem for restrictions `T.restrict hM` of bounded operators on complex Banach spaces to closed
invariant subspaces, together with concrete shift witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$
and $\ell^2(\mathbb{Z}; \mathbb{C})$ establishing both separation of SVEP and sharpness of the
filled-hull enclosure in Lean with standard Lean axioms.

## Main declarations

* `PaperLib.ContinuousLinearMap.mem_glocalSubspace_spectrum_restrict`,
  `PaperLib.ContinuousLinearMap.localSpectrum_subset_spectrum_restrict`: **Laursen--Neumann
  Proposition 1.2.16(e)** — for every closed $T$-invariant subspace $M \subseteq X$ and $m \in M$,
  $m \in \mathcal{X}_T(\sigma(T|_M))$ and $\sigma_T(m) \subseteq \sigma(T|_M)$.
* `PaperLib.ContinuousLinearMap.spectrum_restrict_subset_filledHull`,
  `PaperLib.ContinuousLinearMap.spectrum_restrict_subset_of_isPreconnected_compl`:
  **Radjavi--Rosenthal Theorem 0.8** — for every closed $T$-invariant subspace $M \subseteq X$,
  $\sigma(T|_M) \subseteq \mathrm{filledHull}(\sigma(T))$; when $(\sigma(T))^c$ is preconnected,
  $\sigma(T|_M) \subseteq \sigma(T)$.
* `PaperLib.lp.hasSVEP_rightShift`, `PaperLib.lp.not_hasSVEP_adjoint_rightShift`,
  `PaperLib.lp.localSpectrum_adjoint_rightShift_single_zero`: the unilateral right shift on
  $\ell^2(\mathbb{N}; \mathbb{C})$ has empty point spectrum and satisfies SVEP, whereas its
  Hilbert-space adjoint (the unilateral left shift) fails SVEP and has
  $\sigma_L(e_0) = \emptyset$ at $e_0 \ne 0$.
* `PaperLib.lp.spectrum_rightShift`, `PaperLib.JacobiOperator.spectrum_bilateralShift_symm`,
  `PaperLib.JacobiOperator.spectrum_halfLine_restrict_bilateralShift_symm`,
  `PaperLib.JacobiOperator.filledHull_sharpness_bilateralShift_symm`: the unitary bilateral right
  shift $U$ on $\ell^2(\mathbb{Z}; \mathbb{C})$ has $\sigma(U) = \{z \in \mathbb{C} : \|z\| = 1\}$,
  while its restriction to the closed invariant half-line subspace $M_{\ge 0}$ satisfies
  $\sigma(U|_{M_{\ge 0}}) = \overline{B(0, 1)} = \mathrm{filledHull}(\sigma(U))$, demonstrating
  sharpness of `PaperLib.ContinuousLinearMap.spectrum_restrict_subset_filledHull`.

## References

* Kjeld B. Laursen and Michael M. Neumann, *An Introduction to Local Spectral Theory*,
  London Mathematical Society Monographs, New Series, Vol. 20, Oxford University Press, 2000.
  DOI: `10.1093/oso/9780198523819.001.0001`.
* Heydar Radjavi and Peter Rosenthal, *Invariant Subspaces*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Vol. 77, Springer-Verlag, Berlin--Heidelberg, 1973.
  DOI: `10.1007/978-3-642-65574-6`.
-/

public section

noncomputable section

open Bornology Filter Metric Set TopologicalSpace _root_.ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.ContinuousLinearMap

/-! ### 1. Local Spectrum Bound and Radjavi--Rosenthal Filled-Hull Enclosure -/

section Restriction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Glocal subspace bound for closed invariant restrictions: if $M \subseteq X$ is a closed
$T$-invariant subspace, then every vector $m \in M$ belongs to
$\mathcal{X}_T(\sigma(T|_M))$. -/
theorem mem_glocalSubspace_spectrum_restrict {T : X →L[ℂ] X} {M : Submodule ℂ X}
    (hM_closed : IsClosed (M : Set X)) (hM_inv : ∀ x ∈ M, T x ∈ M) (m : M) :
    (m : X) ∈ glocalSubspace T (spectrum ℂ (T.restrict hM_inv)) := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let TM : M →L[ℂ] M := T.restrict hM_inv
  have hmem : m ∈ glocalSubspace TM (spectrum ℂ TM) := by
    refine mem_glocalSubspace_iff.mpr ⟨fun z ↦ -resolvent TM z m, fun z hz ↦ ?_,
      fun z hz ↦ sub_smul_neg_resolvent_apply TM m (spectrum.notMem_iff.mp hz)⟩
    have hz' : z ∈ resolventSet ℂ TM := spectrum.notMem_iff.mp hz
    have hderiv : HasDerivAt (resolvent TM) (-resolvent TM z ^ (2 : ℕ)) z :=
      spectrum.hasDerivAt_resolvent_const_left hz'
    have heval : DifferentiableAt ℂ (fun A : M →L[ℂ] M ↦ -(A m)) (resolvent TM z) :=
      ((_root_.ContinuousLinearMap.apply ℂ M m).differentiableAt).neg
    exact (heval.comp z hderiv.differentiableAt).differentiableWithinAt
  obtain ⟨f, hf, hsol⟩ := mem_glocalSubspace_iff.mp hmem
  refine mem_glocalSubspace_iff.mpr
    ⟨M.subtypeL ∘ f, M.subtypeL.differentiable.comp_differentiableOn hf, fun z hz ↦ ?_⟩
  have hz_eq := congrArg Subtype.val (hsol z hz)
  simpa [TM, Function.comp_apply, sub_apply] using hz_eq

/-- Local spectrum bound for closed invariant restrictions: for any closed $T$-invariant subspace
$M \subseteq X$ and any $m \in M$, $\sigma_T(m) \subseteq \sigma(T|_M)$. -/
theorem localSpectrum_subset_spectrum_restrict {T : X →L[ℂ] X} {M : Submodule ℂ X}
    (hM_closed : IsClosed (M : Set X)) (hM_inv : ∀ x ∈ M, T x ∈ M) (m : M) :
    localSpectrum T (m : X) ⊆ spectrum ℂ (T.restrict hM_inv) := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  exact mem_spectralSubspace_iff.mp <|
    glocalSubspace_le_spectralSubspace T (spectrum.isClosed (𝕜 := ℂ) (T.restrict hM_inv))
      (mem_glocalSubspace_spectrum_restrict hM_closed hM_inv m)

/-- **Radjavi--Rosenthal filled-hull spectral enclosure**: let $T \in \mathcal{B}(X)$ be a bounded
linear operator on a complex Banach space $X$, and let $M \subseteq X$ be a closed $T$-invariant
subspace. Then
\[
  \sigma(T|_M) \subseteq \mathrm{filledHull}(\sigma(T)).
\] -/
theorem spectrum_restrict_subset_filledHull {T : X →L[ℂ] X} {M : Submodule ℂ X}
    (hM_closed : IsClosed (M : Set X)) (hM_inv : ∀ x ∈ M, T x ∈ M) :
    spectrum ℂ (T.restrict hM_inv) ⊆ TauCeti.filledHull (spectrum ℂ T) := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let TM : M →L[ℂ] M := T.restrict hM_inv
  intro z₀ hz₀
  by_contra hz₀_out
  have hz₀_compl : z₀ ∈ (spectrum ℂ T)ᶜ := fun h ↦ hz₀_out (TauCeti.subset_filledHull h)
  set C : Set ℂ := connectedComponentIn (spectrum ℂ T)ᶜ z₀
  have hC_unbdd : ¬ IsBounded C := by simpa [C, TauCeti.mem_filledHull_iff] using hz₀_out
  have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
  have hC_sub : C ⊆ (spectrum ℂ T)ᶜ := connectedComponentIn_subset _ _
  have hz₀_C : z₀ ∈ C := mem_connectedComponentIn hz₀_compl
  have hC_open : IsOpen C :=
    (spectrum.isClosed (𝕜 := ℂ) T).isOpen_compl.connectedComponentIn
  have hlow : ∀ w ∈ (spectrum ℂ T)ᶜ, ∃ K : ℝ, 0 < K ∧
      ∀ m : M, ‖m‖ ≤ K * ‖(w • (1 : M →L[ℂ] M) - TM) m‖ := by
    intro w hw
    have hw_res : w ∈ resolventSet ℂ T := spectrum.notMem_iff.mp hw
    let K : ℝ := ‖resolvent T w‖ + 1
    refine ⟨K, by positivity, fun m ↦ ?_⟩
    have h1 : ‖(m : X)‖ ≤ ‖resolvent T w‖ * ‖(algebraMap ℂ (X →L[ℂ] X) w - T) (m : X)‖ :=
      norm_le_norm_ringInverse_mul_norm_apply hw_res (m : X)
    have hcoe : ‖(algebraMap ℂ (X →L[ℂ] X) w - T) (m : X)‖ =
        ‖(w • (1 : M →L[ℂ] M) - TM) m‖ := by
      change ‖(algebraMap ℂ (X →L[ℂ] X) w - T) (m : X)‖ = ‖((w • (1 : M →L[ℂ] M) - TM) m : X)‖
      simp [Algebra.algebraMap_eq_smul_one, sub_apply, TM]
    rw [hcoe] at h1
    calc ‖m‖ = ‖(m : X)‖ := rfl
      _ ≤ ‖resolvent T w‖ * ‖(w • (1 : M →L[ℂ] M) - TM) m‖ := h1
      _ ≤ K * ‖(w • (1 : M →L[ℂ] M) - TM) m‖ := by
          gcongr; linarith
  -- Show `U := C ∩ (spectrum ℂ TM)ᶜ` is nonempty, open, and clopen inside `C`.
  let U : Set ℂ := C ∩ (spectrum ℂ TM)ᶜ
  have hU_open : IsOpen U := hC_open.inter (spectrum.isClosed (𝕜 := ℂ) TM).isOpen_compl
  have hU_ne : U.Nonempty := by
    have hnot_sub : ¬ C ⊆ closedBall (0 : ℂ) ‖TM‖ :=
      fun hsub ↦ hC_unbdd (isBounded_closedBall.subset hsub)
    obtain ⟨w, hwC, hw_out⟩ := not_subset.mp hnot_sub
    have hw_gt : ‖TM‖ < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw_out
    have hw_res : w ∈ resolventSet ℂ TM :=
      spectrum.mem_resolventSet_of_spectralRadius_lt
        ((spectralRadius_le_nnNorm (𝕜 := ℂ) TM).trans_lt (ENNReal.coe_lt_coe.mpr hw_gt))
    exact ⟨w, hwC, spectrum.notMem_iff.mpr hw_res⟩
  have hV_open : IsOpen (C \ U) := by
    rw [Metric.isOpen_iff]
    rintro w₁ ⟨hw₁C, hw₁_notU⟩
    have hw₁_sp : w₁ ∈ spectrum ℂ TM := not_not.mp fun hnot ↦ hw₁_notU ⟨hw₁C, hnot⟩
    obtain ⟨K, hK_pos, hK_bound⟩ := hlow w₁ (hC_sub hw₁C)
    -- `w₁ • 1 - TM` is bounded below (closed range, injective), hence not surjective.
    let A₁ : M →L[ℂ] M := w₁ • (1 : M →L[ℂ] M) - TM
    have hanti : AntilipschitzWith (Real.toNNReal K) A₁ :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [Real.coe_toNNReal K hK_pos.le, dist_eq_norm, dist_eq_norm, ← map_sub]
        exact hK_bound (x - y)
    have hclosed_range : IsClosed (A₁.range : Set M) := by
      rw [LinearMap.coe_range]
      exact hanti.isClosed_range A₁.uniformContinuous
    have hnot_surj : ¬ Function.Surjective A₁ := fun hsurj ↦ by
      obtain ⟨e, he⟩ := isInvertible_of_surjective_of_forall_norm_le hsurj hK_bound
      have hu : IsUnit A₁ := he ▸ isUnit_iff_bijective.mpr e.bijective
      exact spectrum.mem_iff.mp hw₁_sp (by rwa [Algebra.algebraMap_eq_smul_one])
    have hex_out : ∃ y : M, y ∉ A₁.range := by
      by_contra hall
      push Not at hall
      exact hnot_surj fun y ↦ hall y
    obtain ⟨y₀, _, hy₀_norm, hy₀_dist⟩ :=
      riesz_lemma_of_lt_one hclosed_range hex_out (r := (1 / 2 : ℝ)) (by norm_num)
    obtain ⟨ε, hε_pos, hball_C⟩ := Metric.isOpen_iff.mp hC_open w₁ hw₁C
    refine ⟨min ε (1 / (4 * K)), lt_min hε_pos (by positivity), fun w hw ↦ ?_⟩
    have hw_C : w ∈ C :=
      hball_C (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _)))
    have hw_dist : ‖w - w₁‖ < 1 / (4 * K) := by
      have hlt := lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _)
      rwa [dist_eq_norm] at hlt
    refine ⟨hw_C, fun ⟨_, hw_not_sp⟩ ↦ ?_⟩
    have hw_unit : IsUnit (w • (1 : M →L[ℂ] M) - TM) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact spectrum.notMem_iff.mp hw_not_sp
    obtain ⟨m, hm⟩ := (isUnit_iff_bijective.mp hw_unit).2 y₀
    have hA₁m : A₁ m = y₀ - (w - w₁) • m := by
      rw [← hm]; simp [A₁, sub_smul]
    have hm_bound1 : ‖m‖ ≤ K * (1 + ‖w - w₁‖ * ‖m‖) := by
      calc ‖m‖ ≤ K * ‖A₁ m‖ := hK_bound m
        _ = K * ‖y₀ - (w - w₁) • m‖ := by rw [hA₁m]
        _ ≤ K * (‖y₀‖ + ‖(w - w₁) • m‖) := by gcongr; exact norm_sub_le _ _
        _ = K * (1 + ‖w - w₁‖ * ‖m‖) := by rw [hy₀_norm, norm_smul]
    have hKw : K * ‖w - w₁‖ ≤ 1 / 4 := by
      have := mul_lt_mul_of_pos_left hw_dist hK_pos
      have hcancel : K * (1 / (4 * K)) = 1 / 4 := by field_simp
      linarith
    have hm_le : ‖m‖ ≤ 2 * K := by nlinarith [norm_nonneg m]
    have hdist_low : (1 / 2 : ℝ) ≤ ‖y₀ - A₁ m‖ := hy₀_dist (A₁ m) ⟨m, rfl⟩
    have hy_sub : y₀ - A₁ m = (w - w₁) • m := by rw [hA₁m, sub_sub_cancel]
    rw [hy_sub, norm_smul] at hdist_low
    have hlt_half : ‖w - w₁‖ * ‖m‖ < 1 / 2 := by
      by_cases hm0 : ‖m‖ = 0
      · rw [hm0, mul_zero]; norm_num
      · have hm_pos : 0 < ‖m‖ := lt_of_le_of_ne (norm_nonneg m) (Ne.symm hm0)
        calc ‖w - w₁‖ * ‖m‖ < (1 / (4 * K)) * ‖m‖ :=
              mul_lt_mul_of_pos_right hw_dist hm_pos
          _ ≤ (1 / (4 * K)) * (2 * K) := by gcongr
          _ = 1 / 2 := by field_simp; ring
    linarith
  have hCU_empty : (C \ U) = ∅ := by
    by_contra hCU_ne
    have hCU_nonempty : (C \ U).Nonempty := nonempty_iff_ne_empty.mpr hCU_ne
    have hcov : C ⊆ U ∪ (C \ U) := fun w hw ↦ by
      by_cases hwU : w ∈ U
      · exact Or.inl hwU
      · exact Or.inr ⟨hw, hwU⟩
    have hinter_U : (C ∩ U).Nonempty := by
      rwa [inter_eq_self_of_subset_right inter_subset_left]
    have hinter_CU : (C ∩ (C \ U)).Nonempty := by
      rwa [inter_eq_self_of_subset_right Set.sdiff_subset]
    obtain ⟨w, _, hwU, hwCU⟩ := hC_conn U (C \ U) hU_open hV_open hcov hinter_U hinter_CU
    exact hwCU.2 hwU
  have hz₀_U : z₀ ∈ U := by
    by_contra hnot
    have : z₀ ∈ C \ U := ⟨hz₀_C, hnot⟩
    rw [hCU_empty] at this
    exact this
  exact hz₀_U.2 hz₀

/-- Preconnected-complement spectral enclosure: when $(\sigma(T))^c$ is preconnected (note that
$(\sigma(T))^c$ is always unbounded since $\sigma(T)$ is bounded in $\mathbb{C}$), every closed
$T$-invariant subspace $M$ satisfies $\sigma(T|_M) \subseteq \sigma(T)$. -/
theorem spectrum_restrict_subset_of_isPreconnected_compl {T : X →L[ℂ] X} {M : Submodule ℂ X}
    (hM_closed : IsClosed (M : Set X)) (hM_inv : ∀ x ∈ M, T x ∈ M)
    (hconn : IsPreconnected (spectrum ℂ T)ᶜ) :
    spectrum ℂ (T.restrict hM_inv) ⊆ spectrum ℂ T := by
  have hunbdd : ¬ IsBounded (spectrum ℂ T)ᶜ := by
    intro hbdd
    have h_univ : IsBounded (Set.univ : Set ℂ) := by
      rw [← union_compl_self (spectrum ℂ T)]
      exact (spectrum.isCompact T).isBounded.union hbdd
    obtain ⟨R, hR⟩ := h_univ.subset_closedBall (0 : ℂ)
    have hmem := mem_closedBall_zero_iff.mp (hR (mem_univ ((|R| + 1 : ℝ) : ℂ)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_abs_self R]
  rw [← TauCeti.filledHull_eq_self hconn hunbdd]
  exact spectrum_restrict_subset_filledHull hM_closed hM_inv

end Restriction

end PaperLib.ContinuousLinearMap

/-! ### 2. Concrete Unilateral Shift Witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$ -/

namespace PaperLib.lp

open _root_.lp

/-- Coordinate evaluation of the Hilbert-space adjoint
`ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap` (the unilateral left shift) on
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
@[simp, grind =]
theorem adjoint_rightShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap x n = x (n + 1) := by
  have h1 : ⟪_root_.lp.single 2 n (1 : ℂ),
      ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap x⟫_ℂ =
      ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap x n := by
    simp [_root_.lp.inner_single_left]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right]
  have hsingle : rightShift.toContinuousLinearMap (_root_.lp.single 2 n (1 : ℂ)) =
      _root_.lp.single 2 (n + 1) (1 : ℂ) := by
    apply _root_.lp.ext; funext k
    cases k with
    | zero => simp [LinearIsometry.coe_toContinuousLinearMap]
    | succ k =>
      simp only [LinearIsometry.coe_toContinuousLinearMap, rightShift_apply_succ]
      by_cases hkn : k = n
      · subst hkn; simp
      · rw [_root_.lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 hkn,
          _root_.lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1
            (Nat.succ_ne_succ_iff.mpr hkn)]
  rw [hsingle]
  simp [_root_.lp.inner_single_left]

/-- Left-invertibility identity $L \circ R = I$ on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem adjoint_rightShift_comp_rightShift :
    (ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap).comp
      rightShift.toContinuousLinearMap = 1 := by
  ext x n
  simp

/-- The unilateral right shift $R$ on $\ell^2(\mathbb{N}; \mathbb{C})$ has empty point spectrum:
$R - z \cdot I$ is injective for every $z \in \mathbb{C}$. -/
theorem injective_rightShift_sub_smul (z : ℂ) :
    Function.Injective (rightShift.toContinuousLinearMap -
      z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro x₁ x₂ h_eq
  set x : lp (fun _ : ℕ ↦ ℂ) 2 := x₁ - x₂
  have hx : (rightShift.toContinuousLinearMap -
      z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) x = 0 := by
    rw [map_sub, h_eq, sub_self]
  have hcoord : ∀ k : ℕ, rightShift x k - z * x k = 0 := fun k ↦ by
    have hk : ((rightShift.toContinuousLinearMap -
        z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) x) k = 0 := by
      rw [hx]; rfl
    simpa only [sub_apply, _root_.smul_apply, one_apply_eq_self,
      LinearIsometry.coe_toContinuousLinearMap, _root_.lp.coeFn_sub, Pi.sub_apply,
      _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hk
  have hzero : ∀ n : ℕ, x n = 0 := fun n ↦ by
    by_cases hz : z = 0
    · subst hz
      have hsucc := hcoord (n + 1)
      simpa using hsucc
    · induction n with
      | zero =>
        have h0 := hcoord 0
        simp only [rightShift_apply_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
        exact h0.resolve_left hz
      | succ n ih =>
        have hn := hcoord (n + 1)
        rw [rightShift_apply_succ, ih, zero_sub, neg_eq_zero, mul_eq_zero] at hn
        exact hn.resolve_left hz
  have hx0 : x = 0 := by
    apply _root_.lp.ext; funext n
    simpa using hzero n
  exact sub_eq_zero.mp hx0

/-- Positive non-vacuity witness: the unilateral right shift on $\ell^2(\mathbb{N}; \mathbb{C})$
satisfies `HasSVEP`. -/
theorem hasSVEP_rightShift :
    rightShift.toContinuousLinearMap.HasSVEP :=
  PaperLib.ContinuousLinearMap.hasSVEP_of_pointSpectrum_eq_empty _ injective_rightShift_sub_smul

/-- Formal multilinear series $\sum_{n=0}^\infty z^n e_n$ in $\ell^2(\mathbb{N}; \mathbb{C})$
whose sum on $B(0, 1)$ parametrizes the kernel of $L - z \cdot I$. -/
private def kernelWaveSeries : FormalMultilinearSeries ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (_root_.lp.single 2 n (1 : ℂ))

private lemma one_le_radius_kernelWaveSeries : 1 ≤ kernelWaveSeries.radius := by
  refine kernelWaveSeries.le_radius_of_bound 1 fun n ↦ ?_
  rw [kernelWaveSeries, ContinuousMultilinearMap.norm_mkPiRing,
    _root_.lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  simp

/-- Coordinate evaluation of `kernelWaveSeries.sum z` for $\|z\| < 1$:
`(kernelWaveSeries.sum z) k = z ^ k`. -/
private lemma kernelWaveSeries_sum_apply {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    kernelWaveSeries.sum z k = z ^ k := by
  have hz_eball : z ∈ Metric.eball (0 : ℂ) kernelWaveSeries.radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact (ENNReal.coe_lt_one_iff.mpr hz).trans_le one_le_radius_kernelWaveSeries
  have hsum := kernelWaveSeries.hasSum hz_eball
  have heval := (_root_.lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k).hasSum hsum
  have hsingle : ∀ n : ℕ, (_root_.lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k)
      (kernelWaveSeries n fun _ ↦ z) = if n = k then z ^ k else 0 := by
    intro n
    rw [_root_.lp.evalCLM_apply, kernelWaveSeries, ContinuousMultilinearMap.mkPiRing_apply]
    simp only [Finset.prod_const, Finset.card_fin, _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hnk : n = k
    · subst hnk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk,
        _root_.lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 (Ne.symm hnk), mul_zero]
  simp_rw [hsingle] at heval
  have hunique := heval.unique (hasSum_ite_eq k (z ^ k))
  simpa only [_root_.lp.evalCLM_apply] using hunique

/-- At $e_0 = \mathrm{single}\, 2\, 0\, 1 \ne 0$, the unilateral left shift
$L = R^*$ has empty local spectrum $\sigma_L(e_0) = \emptyset$. -/
theorem localSpectrum_adjoint_rightShift_single_zero :
    PaperLib.ContinuousLinearMap.localSpectrum
      (ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap)
      (_root_.lp.single 2 0 (1 : ℂ)) = ∅ := by
  let L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := _root_.lp.single 2 0 (1 : ℂ)
  rw [PaperLib.ContinuousLinearMap.localSpectrum_def, compl_empty_iff]
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0
    have hr_pos : 0 < kernelWaveSeries.radius := zero_lt_one.trans_le one_le_radius_kernelWaveSeries
    have hsum_diff : DifferentiableOn ℂ kernelWaveSeries.sum (ball (0 : ℂ) 1) := by
      refine (kernelWaveSeries.hasFPowerSeriesOnBall hr_pos).analyticOnNhd.differentiableOn.mono
        fun w hw ↦ ?_
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      have hw1 : ‖w‖ < 1 := by simpa using hw
      exact (ENNReal.coe_lt_one_iff.mpr hw1).trans_le one_le_radius_kernelWaveSeries
    let f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 := rightShift.toContinuousLinearMap ∘ kernelWaveSeries.sum
    have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
      rightShift.toContinuousLinearMap.differentiable.comp_differentiableOn hsum_diff
    refine PaperLib.ContinuousLinearMap.subset_localResolventSet_of_differentiableOn isOpen_ball
      hf_diff (fun w hw ↦ ?_) (mem_ball_self zero_lt_one)
    have hw1 : ‖w‖ < 1 := by simpa using hw
    apply _root_.lp.ext; funext n
    simp only [f, Function.comp_apply, sub_apply, _root_.smul_apply, one_apply_eq_self,
      _root_.lp.coeFn_sub, Pi.sub_apply, _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      adjoint_rightShift_apply, LinearIsometry.coe_toContinuousLinearMap, rightShift_apply_succ]
    cases n with
    | zero =>
      simp [kernelWaveSeries_sum_apply hw1 0]
    | succ k =>
      rw [rightShift_apply_succ, kernelWaveSeries_sum_apply hw1 (k + 1),
        kernelWaveSeries_sum_apply hw1 k, pow_succ', sub_self,
        _root_.lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 1 (Nat.succ_ne_zero k)]
  · have hLe₀ : L e₀ = (0 : ℂ) • e₀ := by
      apply _root_.lp.ext; funext n
      simp [L, e₀]
    have hmem := PaperLib.ContinuousLinearMap.localSpectrum_subset_singleton_of_apply_eq_smul hLe₀
    by_contra hnot
    have hz_sp : z ∈ PaperLib.ContinuousLinearMap.localSpectrum L e₀ :=
      PaperLib.ContinuousLinearMap.mem_localSpectrum_iff.mpr hnot
    exact hz0 (mem_singleton_iff.mp (hmem hz_sp))

/-- Negative non-vacuity witness: the unilateral left shift $L = R^*$ on
$\ell^2(\mathbb{N}; \mathbb{C})$ does **not** satisfy `HasSVEP`. -/
theorem not_hasSVEP_adjoint_rightShift :
    ¬ (ContinuousLinearMap.adjoint rightShift.toContinuousLinearMap).HasSVEP := by
  intro hSVEP
  have he₀_zero :=
    (PaperLib.ContinuousLinearMap.HasSVEP.localSpectrum_eq_empty_iff hSVEP).mp
      localSpectrum_adjoint_rightShift_single_zero
  have he₀_norm : ‖(_root_.lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by
    simp [_root_.lp.norm_single]
  rw [he₀_zero, _root_.norm_zero] at he₀_norm
  exact zero_ne_one he₀_norm

/-- The operator norm of `rightShift.toContinuousLinearMap` is $1$. -/
theorem norm_rightShift_clm : ‖rightShift.toContinuousLinearMap‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (rightShift.norm_map x).le) ?_
  have h1 : ‖rightShift.toContinuousLinearMap (_root_.lp.single 2 0 (1 : ℂ))‖ ≤
      ‖rightShift.toContinuousLinearMap‖ *
        ‖(_root_.lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ :=
    rightShift.toContinuousLinearMap.le_opNorm _
  simpa [LinearIsometry.coe_toContinuousLinearMap, rightShift.norm_map,
    _root_.lp.norm_single] using h1

/-- Exact spectrum of the unilateral right shift on $\ell^2(\mathbb{N}; \mathbb{C})$:
$\sigma(R) = \overline{B(0, 1)}$. -/
theorem spectrum_rightShift :
    spectrum ℂ rightShift.toContinuousLinearMap = closedBall (0 : ℂ) 1 := by
  let R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := rightShift.toContinuousLinearMap
  let L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ContinuousLinearMap.adjoint R
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    have hz_res : z ∈ resolventSet ℂ R := by
      refine spectrum.mem_resolventSet_of_spectralRadius_lt ?_
      calc spectralRadius ℂ R ≤ ‖R‖₊ := spectralRadius_le_nnNorm (𝕜 := ℂ) R
        _ < ‖z‖₊ := by
          apply ENNReal.coe_lt_coe.mpr
          change ‖R‖ < ‖z‖
          rwa [norm_rightShift_clm]
    exact hz hz_res
  · have hball_sub : ball (0 : ℂ) 1 ⊆ spectrum ℂ R := by
      intro z hz
      have hzbar : ‖starRingEnd ℂ z‖ < 1 := by
        rw [RingHomIsometric.norm_map]
        simpa using hz
      let v : lp (fun _ : ℕ ↦ ℂ) 2 := kernelWaveSeries.sum (starRingEnd ℂ z)
      have hv0 : v 0 = 1 := by simp [v, kernelWaveSeries_sum_apply hzbar 0]
      have hLv : (L - starRingEnd ℂ z •
          (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) v = 0 := by
        apply _root_.lp.ext; funext n
        simp only [sub_apply, _root_.smul_apply, one_apply_eq_self, _root_.lp.coeFn_sub,
          Pi.sub_apply, _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, _root_.lp.coeFn_zero,
          Pi.zero_apply, L, R, adjoint_rightShift_apply, v]
        rw [kernelWaveSeries_sum_apply hzbar (n + 1), kernelWaveSeries_sum_apply hzbar n,
          pow_succ', sub_self]
      rw [spectrum.mem_iff]
      intro hunit
      rw [Algebra.algebraMap_eq_smul_one] at hunit
      obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2
        (_root_.lp.single 2 0 (1 : ℂ))
      have hinner :
          ⟪(z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - R) x, v⟫_ℂ = 0 := by
        calc ⟪(z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - R) x, v⟫_ℂ
            = ⟪z • x, v⟫_ℂ - ⟪R x, v⟫_ℂ := by
                rw [sub_apply, inner_sub_left, _root_.smul_apply, one_apply_eq_self]
          _ = ⟪x, starRingEnd ℂ z • v⟫_ℂ - ⟪x, L v⟫_ℂ := by
                rw [inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
          _ = -⟪x, (L - starRingEnd ℂ z •
                (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) v⟫_ℂ := by
                rw [sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right, neg_sub]
          _ = 0 := by rw [hLv, inner_zero_right, neg_zero]
      rw [hx] at hinner
      simp [_root_.lp.inner_single_left, hv0] at hinner
    calc closedBall (0 : ℂ) 1 = closure (ball (0 : ℂ) 1) := (closure_ball 0 one_ne_zero).symm
      _ ⊆ spectrum ℂ R := closure_minimal hball_sub (spectrum.isClosed (𝕜 := ℂ) R)

end PaperLib.lp

/-! ### 3. Sharpness of Filled-Hull Enclosure on $\ell^2(\mathbb{Z}; \mathbb{C})$ -/

namespace PaperLib.JacobiOperator

open _root_.JacobiOperator

/-- The closed half-line subspace $M_{\ge 0} = \mathrm{ran}(\iota_{\ge 0}) \subseteq
\ell^2(\mathbb{Z}; \mathbb{C})$ of sequences vanishing on negative integers. -/
def halfLineSubspace : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
  halfLineInclusion.toContinuousLinearMap.range

/-- `halfLineSubspace` is closed in $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem isClosed_halfLineSubspace :
    IsClosed (halfLineSubspace : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  rw [halfLineSubspace, LinearMap.coe_range]
  exact halfLineInclusion.isometry.isClosedEmbedding.isClosed_range

private lemma bilateralShift_symm_halfLineInclusion (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    bilateralShift.symm (halfLineInclusion x) = halfLineInclusion (_root_.lp.rightShift x) := by
  apply _root_.lp.ext; funext k
  rw [bilateralShift_symm_apply]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [halfLineInclusion_apply_natCast]
    cases k with
    | zero =>
      rw [_root_.lp.rightShift_apply_zero,
        halfLineInclusion_apply_neg (by omega : ((0 : ℕ) : ℤ) - 1 < 0)]
    | succ n =>
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [_root_.lp.rightShift_apply_succ, hsub, halfLineInclusion_apply_natCast]
  · rw [halfLineInclusion_apply_neg (not_le.mp hk),
      halfLineInclusion_apply_neg (by omega : k - 1 < 0)]

/-- `halfLineSubspace` is invariant under the bilateral right shift `bilateralShift.symm`. -/
theorem bilateralShift_symm_mem_halfLineSubspace :
    ∀ ψ ∈ halfLineSubspace,
      bilateralShift.symm.toLinearIsometry.toContinuousLinearMap ψ ∈ halfLineSubspace := by
  rintro _ ⟨x, rfl⟩
  refine ⟨_root_.lp.rightShift x, ?_⟩
  change halfLineInclusion (_root_.lp.rightShift x) = bilateralShift.symm (halfLineInclusion x)
  exact (bilateralShift_symm_halfLineInclusion x).symm

/-- Linear isometric equivalence $\ell^2(\mathbb{N}; \mathbb{C}) \simeq_{\ell_i} M_{\ge 0}$
induced by `halfLineInclusion`. -/
def halfLineLinearIsometryEquiv : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] halfLineSubspace :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := halfLineInclusion.toLinearMap.codRestrict halfLineSubspace fun x ↦ ⟨x, rfl⟩
      norm_map' := fun x ↦ halfLineInclusion.norm_map x }
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- Continuous linear equivalence $\ell^2(\mathbb{N}; \mathbb{C}) \simeq_L M_{\ge 0}$ induced by
`halfLineInclusion`. -/
def halfLineEquiv : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] halfLineSubspace :=
  halfLineLinearIsometryEquiv.toContinuousLinearEquiv

@[simp]
theorem halfLineEquiv_apply_coe (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (halfLineEquiv x : lp (fun _ : ℤ ↦ ℂ) 2) = halfLineInclusion x := by rfl

/-- The restriction of the bilateral right shift `bilateralShift.symm` to `halfLineSubspace` is
unitarily conjugate via `halfLineEquiv` to `_root_.lp.rightShift`. -/
theorem restrict_bilateralShift_symm_eq_conj :
    bilateralShift.symm.toLinearIsometry.toContinuousLinearMap.restrict
      bilateralShift_symm_mem_halfLineSubspace =
      halfLineEquiv.conjContinuousAlgEquiv _root_.lp.rightShift.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro m
  obtain ⟨x, rfl⟩ := halfLineEquiv.surjective m
  apply Subtype.ext
  rw [ContinuousLinearMap.restrict_apply, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  change bilateralShift.symm (halfLineInclusion x) =
    (halfLineEquiv (_root_.lp.rightShift (halfLineEquiv.symm (halfLineEquiv x))) :
      lp (fun _ : ℤ ↦ ℂ) 2)
  rw [halfLineEquiv.symm_apply_apply, halfLineEquiv_apply_coe]
  exact bilateralShift_symm_halfLineInclusion x

/-- Exact spectrum of the restriction of the bilateral right shift to `halfLineSubspace`:
$\sigma(U|_{M_{\ge 0}}) = \overline{B(0, 1)}$. -/
theorem spectrum_halfLine_restrict_bilateralShift_symm :
    spectrum ℂ (bilateralShift.symm.toLinearIsometry.toContinuousLinearMap.restrict
      bilateralShift_symm_mem_halfLineSubspace) = closedBall (0 : ℂ) 1 := by
  have : CompleteSpace halfLineSubspace := isClosed_halfLineSubspace.completeSpace_coe
  rw [restrict_bilateralShift_symm_eq_conj, ← PaperLib.lp.spectrum_rightShift]
  ext z
  simp only [spectrum.mem_iff, not_iff_not, Algebra.algebraMap_eq_smul_one]
  have hconj : z • (1 : halfLineSubspace →L[ℂ] halfLineSubspace) -
      halfLineEquiv.conjContinuousAlgEquiv _root_.lp.rightShift.toContinuousLinearMap =
      -(halfLineEquiv.conjContinuousAlgEquiv
        (_root_.lp.rightShift.toContinuousLinearMap -
          z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))) := by
    rw [map_sub, map_smul, map_one, neg_sub]
  rw [hconj, IsUnit.neg_iff]
  constructor
  · intro hu
    have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
    have hbij_orig : Function.Bijective
        (_root_.lp.rightShift.toContinuousLinearMap -
          z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
      have hcomp : _root_.lp.rightShift.toContinuousLinearMap -
          z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
          halfLineEquiv.symm.toContinuousLinearMap ∘L
            (halfLineEquiv.conjContinuousAlgEquiv
              (_root_.lp.rightShift.toContinuousLinearMap -
                z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))) ∘L
              halfLineEquiv.toContinuousLinearMap := by
        ext x
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
        simp
      rw [hcomp]
      exact halfLineEquiv.symm.bijective.comp (hbij.comp halfLineEquiv.bijective)
    have hu_orig := ContinuousLinearMap.isUnit_iff_bijective.mpr hbij_orig
    rw [← neg_sub]
    exact hu_orig.neg
  · intro hu
    have hu' : IsUnit (_root_.lp.rightShift.toContinuousLinearMap -
        z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
      rw [← neg_sub, IsUnit.neg_iff] at hu; exact hu
    have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu'
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr
      (halfLineEquiv.bijective.comp (hbij.comp halfLineEquiv.symm.bijective))

/-- Exact spectrum of the unitary bilateral right shift on $\ell^2(\mathbb{Z}; \mathbb{C})$:
$\sigma(U) = \{z \in \mathbb{C} : \|z\| = 1\}$. -/
theorem spectrum_bilateralShift_symm :
    spectrum ℂ bilateralShift.symm.toLinearIsometry.toContinuousLinearMap =
      sphere (0 : ℂ) 1 := by
  let U : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  have hU_unitary : U ∈ unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
    rw [Unitary.mem_iff]
    have hstar : star U = bilateralShift.toLinearIsometry.toContinuousLinearMap := by
      change ContinuousLinearMap.adjoint
        bilateralShift.symm.toLinearIsometry.toContinuousLinearMap = _
      rw [← adjoint_bilateralShift, ContinuousLinearMap.adjoint_adjoint]
    rw [hstar]
    constructor
    · ext ψ k; simp [U, mul_apply_eq_comp]
    · ext ψ k; simp [U, mul_apply_eq_comp]
  have hsub_circle : spectrum ℂ U ⊆ sphere (0 : ℂ) 1 := by
    intro z hz
    simpa [mem_sphere_zero_iff_norm] using spectrum.norm_eq_one_of_unitary hU_unitary hz
  refine Subset.antisymm hsub_circle fun z hz ↦ ?_
  by_contra hz_not
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  let ray : Set ℂ := (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) * z) '' Ici 0
  have hray_conn : IsPreconnected ray :=
    isPreconnected_Ici.image _
      (((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
        continuous_const).continuousOn)
  have hray_sub : ray ⊆ (spectrum ℂ U)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simpa using hz_not
    · intro hmem
      have hnorm1 := mem_sphere_zero_iff_norm.mp (hsub_circle hmem)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz_norm,
        mul_one] at hnorm1
      linarith
  have hz_ray : z ∈ ray := ⟨0, self_mem_Ici, by simp⟩
  have hz_hull : z ∈ TauCeti.filledHull (spectrum ℂ U) := by
    have hRR := PaperLib.ContinuousLinearMap.spectrum_restrict_subset_filledHull
      isClosed_halfLineSubspace bilateralShift_symm_mem_halfLineSubspace
    rw [spectrum_halfLine_restrict_bilateralShift_symm] at hRR
    exact hRR (sphere_subset_closedBall hz)
  obtain ⟨C, hC⟩ := ((TauCeti.mem_filledHull_iff.mp hz_hull).subset
    (hray_conn.subset_connectedComponentIn hz_ray hray_sub)).subset_closedBall (0 : ℂ)
  set t : ℝ := |C| + 1
  have ht_nonneg : (0 : ℝ) ≤ t := by positivity
  have ht_mem : ((1 + t : ℝ) : ℂ) * z ∈ ray := ⟨t, mem_Ici.mpr ht_nonneg, rfl⟩
  have hle := mem_closedBall_zero_iff.mp (hC ht_mem)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hz_norm, mul_one] at hle
  linarith [le_abs_self C]

/-- Sharpness of the Radjavi--Rosenthal filled-hull enclosure: on $\ell^2(\mathbb{Z}; \mathbb{C})$,
the unitary bilateral right shift $U$ and its closed invariant half-line subspace $M_{\ge 0}$
satisfy $\sigma(U|_{M_{\ge 0}}) = \mathrm{filledHull}(\sigma(U)) = \overline{B(0, 1)}$, whereas
$0 \in \sigma(U|_{M_{\ge 0}}) \setminus \sigma(U)$ so
$\sigma(U|_{M_{\ge 0}}) \not\subseteq \sigma(U)$. -/
theorem filledHull_sharpness_bilateralShift_symm :
    spectrum ℂ (bilateralShift.symm.toLinearIsometry.toContinuousLinearMap.restrict
      bilateralShift_symm_mem_halfLineSubspace) =
      TauCeti.filledHull (spectrum ℂ bilateralShift.symm.toLinearIsometry.toContinuousLinearMap) ∧
    (0 : ℂ) ∈ spectrum ℂ (bilateralShift.symm.toLinearIsometry.toContinuousLinearMap.restrict
      bilateralShift_symm_mem_halfLineSubspace) \
      spectrum ℂ bilateralShift.symm.toLinearIsometry.toContinuousLinearMap := by
  rw [spectrum_halfLine_restrict_bilateralShift_symm, spectrum_bilateralShift_symm,
    TauCeti.filledHull_sphere 0 zero_le_one]
  exact ⟨rfl, by simp⟩

end PaperLib.JacobiOperator

end
