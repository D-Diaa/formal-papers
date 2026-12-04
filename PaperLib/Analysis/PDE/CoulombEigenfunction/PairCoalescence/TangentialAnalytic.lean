/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.HardyCaccioppoli

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Tangential Smoothness and Differentiated Weak PDEs for 3D-Singular Coulomb Equations

This module establishes all-order tangential ($y$-direction) weak $H^1$ regularity for weak
solutions $u \in H^1(\Omega)$ of
$$-\Delta u + \left(\frac{c}{\|\mathrm{proj}_3 x\|} + W(x)\right) u = 0$$
on an open set $\Omega \subseteq \mathbb{R}^{3+d}$ (`EuclideanSpace ℝ (Fin (3 + d))`), where $W$
is smooth on $\Omega$.

Because the singular potential $c / \|\mathrm{proj}_3 x\|$ is invariant under translations in the
$d$-dimensional tangential directions `tangBasis m`, interior $H^2$ regularity for the Laplacian
(`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_setIntegral`)
together with smooth regularization of $1 / \|\mathrm{proj}_3 x\|$ propagates weak $H^1$ regularity
to all tangential derivatives $\partial_y^l u$.

## Main declarations

* `tangDeriv`, `tangProperSplits`: iterated tangential derivatives along `List (Fin d)` and the
  proper complementary splits indexing the differentiated Leibniz forcing.
* `hasWeakLineDerivOn_inv_norm_proj3_mul`: weak tangential differentiation commutes with
  multiplication by $1 / \|\mathrm{proj}_3 x\|$ on relatively compact subsets.
* `IsTangDerivOn`, `exists_tangential_w1p_family`: existence of all-order tangential weak
  derivatives `D : List (Fin d) → W1p volume V 2` solving the Leibniz-differentiated weak PDE on
  every relatively compact `V ⋐ Omega`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace ContDiff BigOperators Distributions Gradient

open TauCeti TauCeti.PDE

namespace CoulombEigenfunction

/-! ### Tangential Derivatives and Proper Leibniz Splits -/

section TangDeriv

/-- Iterated directional derivative along a list of tangential coordinate directions `tangBasis m`
in `EuclideanSpace ℝ (Fin (3 + d))`. -/
noncomputable def tangDeriv {d : ℕ} (g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ) :
    List (Fin d) → EuclideanSpace ℝ (Fin (3 + d)) → ℝ
  | [] => g
  | m :: l => fun x ↦ fderiv ℝ (tangDeriv g l) x (tangBasis m)

@[simp] theorem tangDeriv_nil {d : ℕ} (g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ) :
    tangDeriv g [] = g := rfl

@[simp] theorem tangDeriv_cons {d : ℕ} (g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ) (m : Fin d)
    (l : List (Fin d)) (x : EuclideanSpace ℝ (Fin (3 + d))) :
    tangDeriv g (m :: l) x = fderiv ℝ (tangDeriv g l) x (tangBasis m) := rfl

theorem tangDeriv_contDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (3 + d)))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ l : List (Fin d), ContDiffOn ℝ ∞ (tangDeriv g l) U
  | [] => hg
  | m :: l =>
      ((tangDeriv_contDiffOn hU hg l).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem norm_tangBasis {d : ℕ} (m : Fin d) : ‖tangBasis m‖ = 1 := by
  rw [tangBasis_def]
  exact (EuclideanSpace.basisFun (Fin (3 + d)) ℝ).orthonormal.1 (Fin.natAdd 3 m)

theorem proj3_tangBasis {d : ℕ} (m : Fin d) : proj3 (tangBasis m) = 0 := by
  ext i
  rw [proj3_apply, tangBasis_def, EuclideanSpace.basisFun_apply]
  have hne : Fin.castAdd d i ≠ Fin.natAdd 3 m := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  simp [hne]

theorem abs_tangDeriv_le_norm_iteratedFDeriv {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (3 + d)))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ (l : List (Fin d)) {x : EuclideanSpace ℝ (Fin (3 + d))}, x ∈ U →
      |tangDeriv g l x| ≤ ‖iteratedFDeriv ℝ l.length g x‖ := by
  suffices h : ∀ (l : List (Fin d)) {x : EuclideanSpace ℝ (Fin (3 + d))}, x ∈ U →
      tangDeriv g l x = iteratedFDeriv ℝ l.length g x (fun i ↦ tangBasis (l.get i)) by
    intro l x hx
    rw [h l hx, ← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ l.length g x (fun i ↦ tangBasis (l.get i))‖
        ≤ ‖iteratedFDeriv ℝ l.length g x‖ *
            ∏ i : Fin l.length, ‖tangBasis (l.get i)‖ :=
          (iteratedFDeriv ℝ l.length g x).le_opNorm _
      _ = ‖iteratedFDeriv ℝ l.length g x‖ := by simp [norm_tangBasis]
  intro l
  induction l with
  | nil => intro x _; simp [tangDeriv, iteratedFDeriv_zero_apply]
  | cons m l ih =>
      intro x hx
      have hev : tangDeriv g l =ᶠ[𝓝 x]
          fun y ↦ iteratedFDeriv ℝ l.length g y (fun i ↦ tangBasis (l.get i)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun _ hy ↦ ih hy⟩
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length g) x := by
        have h1 := hg.differentiableOn_iteratedFDerivWithin
          (by exact_mod_cast (ENat.natCast_lt_top l.length)) hU.uniqueDiffOn x hx
        have h2 : iteratedFDerivWithin ℝ l.length g U =ᶠ[𝓝 x] iteratedFDeriv ℝ l.length g :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨U, hU.mem_nhds hx, fun _ hy ↦ iteratedFDerivWithin_of_isOpen l.length hU hy⟩
        exact (h1.differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq h2.symm
      have hhd : HasFDerivAt
          (fun y ↦ iteratedFDeriv ℝ l.length g y (fun i ↦ tangBasis (l.get i)))
          ((ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin l.length ↦ EuclideanSpace ℝ (Fin (3 + d))) ℝ
            (fun i ↦ tangBasis (l.get i))).comp
            (fderiv ℝ (iteratedFDeriv ℝ l.length g) x)) x :=
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin l.length ↦ EuclideanSpace ℝ (Fin (3 + d))) ℝ
          (fun i ↦ tangBasis (l.get i))).hasFDerivAt.comp x hdiff.hasFDerivAt
      rw [tangDeriv_cons, hev.fderiv_eq, hhd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        List.length_cons, iteratedFDeriv_succ_apply_left]
      congr 1

/-- Proper complementary subsequence splits of a list, indexing the forcing terms
`(tangDeriv W p.1) * (D p.2)` where `p.1 ≠ []` (so `p.2.length < l.length`). -/
def tangProperSplits {α : Type*} : List α → List (List α × List α)
  | [] => []
  | a :: l => ([a], l) ::
      ((tangProperSplits l).map (fun p ↦ (a :: p.1, p.2)) ++
        (tangProperSplits l).map (fun p ↦ (p.1, a :: p.2)))

theorem tangProperSplits_length_add {α : Type*} :
    ∀ (l : List α) (p : List α × List α), p ∈ tangProperSplits l →
      1 ≤ p.1.length ∧ p.1.length + p.2.length = l.length
  | [], _, hp => by simp [tangProperSplits] at hp
  | _ :: l, p, hp => by
      simp only [tangProperSplits, List.mem_cons, List.mem_append, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · simp [Nat.add_comm]
      · have hq' := tangProperSplits_length_add l q hq
        simp only [List.length_cons]
        omega
      · have hq' := tangProperSplits_length_add l q hq
        simp only [List.length_cons]
        omega

theorem sum_tangProperSplits_length {α : Type*} (F : ℕ → ℕ → ℝ) :
    ∀ l : List α,
      ((tangProperSplits l).map fun p ↦ F p.1.length p.2.length).sum + F 0 l.length =
        ∑ j ∈ Finset.range (l.length + 1), (l.length.choose j : ℝ) * F j (l.length - j)
  | [] => by simp [tangProperSplits]
  | _ :: l => by
      simp only [tangProperSplits, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_map, Function.comp_def, List.length_cons, List.length_nil]
      have hA := sum_tangProperSplits_length (fun j k ↦ F (j + 1) k) l
      have hB := sum_tangProperSplits_length (fun j k ↦ F j (k + 1)) l
      have h1 : ∑ j ∈ Finset.range (l.length + 1),
            (l.length.choose j : ℝ) * F (j + 1) (l.length - j) =
          (∑ j ∈ Finset.range l.length, (l.length.choose j : ℝ) * F (j + 1) (l.length - j)) +
            F (l.length + 1) 0 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      have h2 : ∑ j ∈ Finset.range (l.length + 1),
            (l.length.choose j : ℝ) * F j (l.length - j + 1) =
          F 0 (l.length + 1) + ∑ j ∈ Finset.range l.length,
            (l.length.choose (j + 1) : ℝ) * F (j + 1) (l.length - j) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < l.length := Finset.mem_range.mp hj
        rw [show l.length - (j + 1) + 1 = l.length - j by omega]
      have h3 : ∑ j ∈ Finset.range (l.length + 1 + 1),
            ((l.length + 1).choose j : ℝ) * F j (l.length + 1 - j) =
          F 0 (l.length + 1) +
            (∑ j ∈ Finset.range l.length,
              ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length - j)) +
            F (l.length + 1) 0 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have heq : ∑ j ∈ Finset.range l.length,
              ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length + 1 - (j + 1)) =
            ∑ j ∈ Finset.range l.length,
              ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length - j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_add_right]
        rw [heq]; ring
      have hmid : (∑ j ∈ Finset.range l.length,
              (l.length.choose j : ℝ) * F (j + 1) (l.length - j)) +
          (∑ j ∈ Finset.range l.length,
            (l.length.choose (j + 1) : ℝ) * F (j + 1) (l.length - j)) =
          ∑ j ∈ Finset.range l.length,
            ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length - j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
      linarith

end TangDeriv

/-! ### Weak Tangential Differentiation Across the 3D Coulomb Singularity -/

section SingularDifferentiation

/-- Smooth regularization `(‖proj3 x‖² + ε²)^(-1/2)` has vanishing tangential derivative. -/
private lemma contDiff_and_fderiv_reg_inv_norm_proj3 {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (m : Fin d) :
    ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦
        (‖proj3 x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) ∧
      ∀ x, fderiv ℝ (fun y ↦ (‖proj3 y‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) x
        (tangBasis m) = 0 := by
  have hinner : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖ ^ 2 + ε ^ 2) := by
    have h1 : (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖ ^ 2 + ε ^ 2) =
        fun x ↦ ⟪proj3CLM d x, proj3CLM d x⟫_ℝ + ε ^ 2 := by
      ext x; rw [real_inner_self_eq_norm_sq, proj3CLM_apply]
    rw [h1]
    exact (((proj3CLM d).contDiff.inner ℝ (proj3CLM d).contDiff).add contDiff_const)
  have hpos : ∀ x : EuclideanSpace ℝ (Fin (3 + d)), ‖proj3 x‖ ^ 2 + ε ^ 2 ≠ 0 :=
    fun x ↦ ne_of_gt (by positivity)
  have hcd : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦
        (‖proj3 x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) :=
    hinner.rpow_const_of_ne hpos
  refine ⟨hcd, fun x ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ :=
    fun y ↦ (‖proj3 y‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))
  have hconst : ∀ t : ℝ, g (x + t • tangBasis m) = g x := fun t ↦ by
    have hp : proj3 (x + t • tangBasis m) = proj3 x := by
      rw [← proj3CLM_apply, map_add, map_smul, proj3CLM_apply, proj3CLM_apply,
        proj3_tangBasis, smul_zero, add_zero]
    simp only [g, hp]
  have hfd : HasDerivAt (fun t : ℝ ↦ g (x + t • tangBasis m))
      (fderiv ℝ g x (tangBasis m)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • tangBasis m) (tangBasis m) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (tangBasis m)).const_add x
    have hg : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • tangBasis m) := by
      rw [zero_smul, add_zero]
      exact (hcd.differentiable (by simp) x).hasFDerivAt
    exact hg.comp_hasDerivAt 0 hline
  have hfd0 : HasDerivAt (fun t : ℝ ↦ g (x + t • tangBasis m)) 0 0 := by
    simpa only [hconst] using hasDerivAt_const (0 : ℝ) (g x)
  exact hfd.unique hfd0

/-- Weak tangential differentiation commutes with multiplication by `1 / ‖proj3 x‖` on any
relatively compact open subset `V ⋐ Omega`. -/
theorem hasWeakLineDerivOn_inv_norm_proj3_mul {d : ℕ}
    {Omega V : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hcpV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (3 + d))))))
    (hclV : closure (V : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ Omega)
    {u u' : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2} {m : Fin d}
    (hd : HasWeakLineDerivOn volume Omega (W1p.value u) (W1p.value u') (tangBasis m)) :
    HasWeakLineDerivOn volume V
      (fun x ↦ W1p.value u x / ‖proj3 x‖)
      (fun x ↦ W1p.value u' x / ‖proj3 x‖) (tangBasis m) := by
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hclV)
  have hfinV :
      IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (3 + d))))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcpV.measure_lt_top⟩
  have hu_lp : MemLp (fun x ↦ W1p.value u x / ‖proj3 x‖) 2 (volume.restrict (V : Set _)) :=
    memLp_inv_norm_proj3_mul_w1p hcpV hclV u
  have hu'_lp : MemLp (fun x ↦ W1p.value u' x / ‖proj3 x‖) 2 (volume.restrict (V : Set _)) :=
    memLp_inv_norm_proj3_mul_w1p hcpV hclV u'
  have hu_intV : IntegrableOn (fun x ↦ W1p.value u x / ‖proj3 x‖) (V : Set _) volume :=
    hu_lp.integrable one_le_two
  have hu'_intV : IntegrableOn (fun x ↦ W1p.value u' x / ‖proj3 x‖) (V : Set _) volume :=
    hu'_lp.integrable one_le_two
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hu_intV.locallyIntegrableOn, hu'_intV.locallyIntegrableOn,
    fun φ ↦ ?_⟩
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  let w : ℕ → EuclideanSpace ℝ (Fin (3 + d)) → ℝ :=
    fun n x ↦ (‖proj3 x‖ ^ 2 + (ε n) ^ 2) ^ (-(1 / 2 : ℝ))
  have hw_ae_lim : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)),
      Tendsto (fun n ↦ w n x) atTop (𝓝 (‖proj3 x‖⁻¹)) := by
    have hzero : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)), proj3 x ≠ 0 := by
      rw [ae_iff]; simpa using volume_proj3_eq_zero d
    filter_upwards [hzero] with x hx
    have hnorm_pos : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
    have hε_lim : Tendsto (fun n : ℕ ↦ (ε n) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.pow 2
    have hbase : Tendsto (fun n : ℕ ↦ ‖proj3 x‖ ^ 2 + (ε n) ^ 2) atTop
        (𝓝 (‖proj3 x‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add hε_lim
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (‖proj3 x‖ ^ 2) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (sq_pos_of_pos hnorm_pos)))
    have hlim : (‖proj3 x‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖proj3 x‖⁻¹ := by
      rw [← Real.rpow_natCast ‖proj3 x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      exact Real.rpow_neg_one ‖proj3 x‖
    rw [← hlim]
    exact hcont.tendsto.comp hbase
  have hw_le : ∀ n x, proj3 x ≠ 0 → 0 ≤ w n x ∧ w n x ≤ ‖proj3 x‖⁻¹ := fun n x hx ↦ by
    have hnorm_pos : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
    refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
    have hle : ‖proj3 x‖ ^ 2 ≤ ‖proj3 x‖ ^ 2 + (ε n) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnorm_pos) hle
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have h2 : (‖proj3 x‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖proj3 x‖⁻¹ := by
      rw [← Real.rpow_natCast ‖proj3 x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      exact Real.rpow_neg_one ‖proj3 x‖
    rwa [h2] at h1
  have hstep : ∀ n : ℕ,
      ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) * (w n x * W1p.value u x) =
        -∫ x, φ x * (w n x * W1p.value u' x) := fun n ↦ by
    obtain ⟨hw_cd, hw_fd⟩ := contDiff_and_fderiv_reg_inv_norm_proj3 (hε_pos n) m
    have hwn := (hd.mono hVΩ).contDiff_smul hw_cd
    have hwn' : HasWeakLineDerivOn volume V
        (fun x ↦ w n x * W1p.value u x) (fun x ↦ w n x * W1p.value u' x) (tangBasis m) :=
      hwn.congr_ae_deriv (ae_of_all _ fun x ↦ by
        simp only [w, smul_eq_mul, hw_fd x, zero_mul, add_zero])
    simpa [smul_eq_mul] using hwn'.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hsupp_bound : ∀ (ψ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ)
      (hψ_cont : Continuous ψ) (hψ_ts : tsupport ψ ⊆ (V : Set _))
      (hψ_cs : HasCompactSupport ψ) {v : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
      (hv_int : IntegrableOn (fun x ↦ v x / ‖proj3 x‖) (V : Set _) volume),
      Tendsto (fun n ↦ ∫ x, ψ x * (w n x * v x)) atTop
        (𝓝 (∫ x, ψ x * (v x / ‖proj3 x‖))) := by
    intro ψ hψ_cont hψ_ts hψ_cs v hv_int
    obtain ⟨Mψ, hMψ⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
    have hMψ0 : 0 ≤ Mψ := le_trans (norm_nonneg _) (hMψ 0)
    have hbound_int : Integrable
        (fun x ↦ (V : Set _).indicator (fun y ↦ Mψ * ‖v y / ‖proj3 y‖‖) x) volume :=
      (integrable_indicator_iff V.isOpen.measurableSet).mpr (hv_int.norm.const_mul Mψ)
    have hzero : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)), proj3 x ≠ 0 := by
      rw [ae_iff]; simpa using volume_proj3_eq_zero d
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hbound_int (fun n ↦ ?_) ?_
    · have hw_cd := (contDiff_and_fderiv_reg_inv_norm_proj3 (hε_pos n) m).1
      have hv_m : AEStronglyMeasurable (fun x ↦ (V : Set _).indicator v x) volume := by
        have h1 : AEStronglyMeasurable
            (fun x ↦ (V : Set _).indicator (fun y ↦ v y / ‖proj3 y‖) x) volume :=
          (aestronglyMeasurable_indicator_iff V.isOpen.measurableSet).mpr
            hv_int.aestronglyMeasurable
        have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3CLM d x‖) := by
          fun_prop
        refine (h1.mul h2.aestronglyMeasurable).congr ?_
        filter_upwards [hzero] with x hx
        dsimp only [Pi.mul_apply]
        by_cases hxV : x ∈ (V : Set _)
        · rw [indicator_of_mem hxV, indicator_of_mem hxV, proj3CLM_apply]
          exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
        · simp [indicator_of_notMem hxV]
      refine ((hψ_cont.aestronglyMeasurable.mul hw_cd.continuous.aestronglyMeasurable).mul
        hv_m).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      by_cases hxV : x ∈ (V : Set _)
      · rw [indicator_of_mem hxV]; ring
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxV (hψ_ts hm)
        simp [hψ0]
    · filter_upwards [hzero] with x hx
      by_cases hxV : x ∈ (V : Set _)
      · rw [indicator_of_mem hxV, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_div,
          abs_norm]
        have hwx := hw_le n x hx
        rw [abs_of_nonneg hwx.1]
        have h1 : |ψ x| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ x
        have h2 : w n x * |v x| ≤ |v x| / ‖proj3 x‖ := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right hwx.2 (abs_nonneg _)
        exact mul_le_mul h1 h2 (by positivity) hMψ0
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxV (hψ_ts hm)
        simp [indicator_of_notMem hxV, hψ0]
    · filter_upwards [hw_ae_lim] with x hlim
      have h1 : Tendsto (fun n ↦ ψ x * (w n x * v x)) atTop
          (𝓝 (ψ x * (‖proj3 x‖⁻¹ * v x))) :=
        tendsto_const_nhds.mul (hlim.mul tendsto_const_nhds)
      simpa only [div_eq_inv_mul] using h1
  let dφ : 𝓓(V, ℝ) := LineDeriv.lineDerivOp (tangBasis m) φ
  have hLHS : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) *
      (w n x * W1p.value u x)) atTop
      (𝓝 (∫ x, lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) * (W1p.value u x / ‖proj3 x‖))) := by
    have h1 := hsupp_bound (dφ : _ → ℝ) dφ.contDiff.continuous dφ.tsupport_subset
      dφ.hasCompactSupport hu_intV
    simpa only [dφ, TestFunction.lineDerivOp_apply] using h1
  have hRHS := (hsupp_bound (φ : _ → ℝ) φ.contDiff.continuous φ.tsupport_subset
    φ.hasCompactSupport hu'_intV).neg
  have hRHS' : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) *
      (w n x * W1p.value u x)) atTop (𝓝 (-∫ x, φ x * (W1p.value u' x / ‖proj3 x‖))) := by
    simpa only [hstep] using hRHS
  simpa only [smul_eq_mul] using tendsto_nhds_unique hLHS hRHS'

end SingularDifferentiation

/-! ### All-Order Tangential $H^1$ Family -/

section TangentialFamily

/-- Inductive characterization: `v ∈ W^{1,2}(V)` is the iterated weak tangential derivative of
`u ∈ W^{1,2}(Omega)` along the list `l : List (Fin d)`. -/
def IsTangDerivOn {d : ℕ}
    {Omega V : Opens (EuclideanSpace ℝ (Fin (3 + d)))} (hVΩ : V ≤ Omega)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2) :
    List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) V 2 → Prop
  | [], v => v = W1p.restrictL hVΩ u
  | m :: l, v => ∃ v', IsTangDerivOn hVΩ u l v' ∧
      HasWeakLineDerivOn volume V (W1p.value v') (W1p.value v) (tangBasis m)

theorem IsTangDerivOn.unique {d : ℕ} {Omega V : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {hVΩ : V ≤ Omega} {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2} :
    ∀ {l : List (Fin d)} {v₁ v₂ : W1p volume V 2},
      IsTangDerivOn hVΩ u l v₁ → IsTangDerivOn hVΩ u l v₂ → v₁ = v₂
  | [], _, _, h1, h2 => h1.trans h2.symm
  | _ :: l, _, _, ⟨v₁', hv₁', hd₁⟩, ⟨v₂', hv₂', hd₂⟩ => by
      have heq' : v₁' = v₂' := IsTangDerivOn.unique hv₁' hv₂'
      subst heq'
      exact W1p.ext_value (Lp.ext (hd₁.ae_eq hd₂))

theorem IsTangDerivOn.restrict {d : ℕ} {Omega U V : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {hUΩ : U ≤ Omega} (hVU : V ≤ U)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2} :
    ∀ {l : List (Fin d)} {v : W1p volume U 2},
      IsTangDerivOn hUΩ u l v → IsTangDerivOn (hVU.trans hUΩ) u l (W1p.restrictL hVU v)
  | [], _, h => by
      rw [IsTangDerivOn] at h ⊢
      subst h
      exact W1p.ext_value (Lp.ext (by
        filter_upwards [W1p.value_restrictL_ae hVU (W1p.restrictL hUΩ u),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVU)
            (W1p.value_restrictL_ae hUΩ u),
          W1p.value_restrictL_ae (hVU.trans hUΩ) u] with x h1 h2 h3
        rw [h1, h2, h3]))
  | _ :: l, _, ⟨v', hv', hd⟩ => by
      refine ⟨W1p.restrictL hVU v', IsTangDerivOn.restrict hVU hv', ?_⟩
      exact ((hd.mono hVU).congr_ae (W1p.value_restrictL_ae hVU v').symm).congr_ae_deriv
        (W1p.value_restrictL_ae hVU _).symm

/-- Restricting a weak Coulomb-type PDE from `Omega` to a smaller open set `U ≤ Omega`. -/
theorem weakCoulombPDE_restrict {d : ℕ} {c : ℝ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin (3 + d)))} (hUΩ : U ≤ Omega)
    {W f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hv : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x) =
        ∫ x in Omega, f x * φ x)
    (φ : 𝓓(U, ℝ)) :
    (∫ x in U, ⟪W1p.gradient (W1p.restrictL hUΩ v) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
      (∫ x in U, (c / ‖proj3 x‖ + W x) * W1p.value (W1p.restrictL hUΩ v) x * φ x) =
      ∫ x in U, f x * φ x := by
  let φΩ : 𝓓(Omega, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hUΩ)⟩
  have hsupp_eq : ∀ h : EuclideanSpace ℝ (Fin (3 + d)) → ℝ,
      ∫ x in U, h x * φ x = ∫ x in Omega, h x * φΩ x := fun h ↦ by
    rw [← integral_indicator U.isOpen.measurableSet,
      ← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxU : x ∈ (U : Set _)
    · simp [indicator_of_mem hxU, indicator_of_mem (hUΩ hxU), φΩ]
    · have hφ0 : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (φ.tsupport_subset hm)
      by_cases hxO : x ∈ (Omega : Set _)
      · simp [indicator_of_notMem hxU, indicator_of_mem hxO, φΩ, hφ0]
      · simp [indicator_of_notMem hxU, indicator_of_notMem hxO]
  have h1 : ∫ x in U, ⟪W1p.gradient (W1p.restrictL hUΩ v) x, ∇ (φ : _ → ℝ) x⟫_ℝ =
      ∫ x in Omega, ⟪W1p.gradient v x, ∇ (φΩ : _ → ℝ) x⟫_ℝ := by
    have hA : ∫ x in U, ⟪W1p.gradient (W1p.restrictL hUΩ v) x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        ∫ x in U, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ :=
      integral_congr_ae (by
        filter_upwards [W1p.gradient_restrictL_ae hUΩ v] with x hx; rw [hx])
    rw [hA, ← integral_indicator U.isOpen.measurableSet,
      ← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem (hUΩ hxU)]; rfl
    · have h0 : ∇ (φΩ : _ → ℝ) x = 0 := by
        change ∇ (φ : _ → ℝ) x = 0
        rw [_root_.gradient,
          fderiv_of_notMem_tsupport ℝ fun hm ↦ hxU (φ.tsupport_subset hm), map_zero]
      by_cases hxO : x ∈ (Omega : Set _)
      · rw [indicator_of_notMem hxU, indicator_of_mem hxO, h0, inner_zero_right]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxO]
  have h2 : ∫ x in U, (c / ‖proj3 x‖ + W x) * W1p.value (W1p.restrictL hUΩ v) x * φ x =
      ∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value v x * φΩ x := by
    have hA : ∫ x in U, (c / ‖proj3 x‖ + W x) * W1p.value (W1p.restrictL hUΩ v) x * φ x =
        ∫ x in U, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x :=
      integral_congr_ae (by
        filter_upwards [W1p.value_restrictL_ae hUΩ v] with x hx; rw [hx])
    rw [hA]
    exact hsupp_eq (fun x ↦ (c / ‖proj3 x‖ + W x) * W1p.value v x)
  rw [h1, h2, hsupp_eq f]
  exact hv φΩ

/-- Given `V ⋐ Omega`, there exists an intermediate open set `U` with `V ⋐ U ⋐ Omega`. -/
private lemma exists_open_between {d : ℕ} {Omega V : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hcpV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (3 + d))))))
    (hclV : closure (V : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ (Omega : Set _)) :
    ∃ U : Opens (EuclideanSpace ℝ (Fin (3 + d))),
      closure (V : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ (U : Set _) ∧
        IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (3 + d))))) ∧
        closure (U : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ (Omega : Set _) := by
  let Vset : Set (EuclideanSpace ℝ (Fin (3 + d))) := V
  obtain ⟨δ, hδ, hct⟩ := hcpV.exists_cthickening_subset_open Omega.isOpen hclV
  have hVU : closure Vset ⊆ thickening (δ / 2) (closure Vset) :=
    self_subset_thickening (by positivity) _
  have hclU : closure (thickening (δ / 2) (closure Vset)) ⊆ cthickening δ (closure Vset) :=
    (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  have hcpU : IsCompact (closure (thickening (δ / 2) (closure Vset))) :=
    hcpV.cthickening.of_isClosed_subset isClosed_closure hclU
  exact ⟨⟨thickening (δ / 2) (closure Vset), isOpen_thickening⟩, hVU, hcpU, hclU.trans hct⟩

private lemma hasWeakLineDerivOn_list_sum {d : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin (3 + d)))} {e : EuclideanSpace ℝ (Fin (3 + d))} :
    ∀ {α : Type*} (L : List α) (f f' : α → EuclideanSpace ℝ (Fin (3 + d)) → ℝ),
      (∀ a ∈ L, HasWeakLineDerivOn volume V (f a) (f' a) e) →
      HasWeakLineDerivOn volume V
        (fun x ↦ (L.map fun a ↦ f a x).sum) (fun x ↦ (L.map fun a ↦ f' a x).sum) e
  | _, [], _, _, _ => by
      rw [hasWeakLineDerivOn_iff_testFunction]
      exact ⟨inferInstance, by simpa using locallyIntegrableOn_zero,
        by simpa using locallyIntegrableOn_zero, fun _ ↦ by simp⟩
  | _, a :: L, f, f', h => by
      have ha := h a (List.mem_cons_self ..)
      have hL := hasWeakLineDerivOn_list_sum L f f' fun b hb ↦ h b (List.mem_cons_of_mem a hb)
      simpa only [List.map_cons, List.sum_cons, Pi.add_def] using ha.add hL

theorem memLp_list_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {α : Type*} : ∀ (L : List α) (f : α → X → ℝ),
      (∀ a ∈ L, MemLp (f a) p μ) → MemLp (fun x ↦ (L.map fun a ↦ f a x).sum) p μ
  | [], _, _ => by simp
  | a :: L, f, h => by
      have ha := h a (List.mem_cons_self ..)
      have hL := memLp_list_sum L f fun b hb ↦ h b (List.mem_cons_of_mem a hb)
      simpa only [List.map_cons, List.sum_cons, Pi.add_def] using ha.add hL

/-- Helper: differentiate the Leibniz weak PDE of `F₂ l'` in direction `tangBasis m` on `U`. -/
private lemma differentiated_leibniz_pde_step {d : ℕ} {c : ℝ}
    {Omega U U₁ U₂ : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hcpU : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (3 + d))))))
    (hclU : closure (U : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ (Omega : Set _))
    (hUU₁_cl : closure (U : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ (U₁ : Set _))
    (hU₁U₂ : U₁ ≤ U₂) (hU₂Ω : U₂ ≤ Omega)
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hW : ContDiffOn ℝ ∞ W Omega)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    {m : Fin d} {l' : List (Fin d)}
    {F₂ : List (Fin d) → W1p volume U₂ 2}
    (hF₂_is : ∀ k, k.length ≤ l'.length → IsTangDerivOn hU₂Ω u k (F₂ k))
    {v : W1p volume U 2}
    (hv_wd : HasWeakLineDerivOn volume U
      (W1p.value (W1p.restrictL hU₁U₂ (F₂ l'))) (W1p.value v) (tangBasis m))
    (hv_eq : ∀ φ : 𝓓(U, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ)) 0 0 v
          (W1p.ofTestFunctionₗ volume U 2 φ) =
        -∫ x in U,
          (-((tangProperSplits l').map fun p ↦
              tangDeriv W p.1 x * W1p.value (F₂ p.2) x).sum -
            (c / ‖proj3 x‖ + W x) * W1p.value (F₂ l') x) *
          lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m))
    {F : List (Fin d) → W1p volume U 2}
    (hF : ∀ k, k.length < (m :: l').length →
      IsTangDerivOn (SetLike.coe_subset_coe.mp (subset_closure.trans hclU)) u k (F k))
    (φ : 𝓓(U, ℝ)) :
    (∫ x in U, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
      (∫ x in U, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x) =
      ∫ x in U,
        (-((tangProperSplits (m :: l')).map fun p ↦
          tangDeriv W p.1 x * W1p.value (F p.2) x).sum) * φ x := by
  have hUU₁ : U ≤ U₁ := SetLike.coe_subset_coe.mp (subset_closure.trans hUU₁_cl)
  have hUΩ : U ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hclU)
  let f_l' : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := fun x ↦
    -((tangProperSplits l').map fun p ↦ tangDeriv W p.1 x * W1p.value (F₂ p.2) x).sum
  let g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ :=
    fun x ↦ f_l' x - (c / ‖proj3 x‖ + W x) * W1p.value (F₂ l') x
  have hgrad_eq : energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ))
      0 0 v (W1p.ofTestFunctionₗ volume U 2 φ) =
      ∫ x in U, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hφx
    rw [W1p.gradient_ofTestFunctionₗ, hφx, matrixBilinearForm_one_apply]
    simpa using (EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ)
      (W1p.gradient v x) (∇ (φ : _ → ℝ) x)).symm
  have hv_eq_φ := hv_eq φ
  rw [hgrad_eq] at hv_eq_φ
  have hF₂_U_is : IsTangDerivOn hUΩ u l'
      (W1p.restrictL hUU₁ (W1p.restrictL hU₁U₂ (F₂ l'))) :=
    IsTangDerivOn.restrict hUU₁ (IsTangDerivOn.restrict hU₁U₂ (hF₂_is l' le_rfl))
  have hFl'_eq : F l' = W1p.restrictL hUU₁ (W1p.restrictL hU₁U₂ (F₂ l')) :=
    IsTangDerivOn.unique (hF l' (by simp)) hF₂_U_is
  have hFl'_ae : (W1p.value (F₂ l') : _ → ℝ) =ᵐ[volume.restrict (U : Set _)]
      (W1p.value (F l') : _ → ℝ) := by
    rw [hFl'_eq]
    filter_upwards [W1p.value_restrictL_ae hUU₁ (W1p.restrictL hU₁U₂ (F₂ l')),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hUU₁)
        (W1p.value_restrictL_ae hU₁U₂ (F₂ l'))] with x h1 h2
    rw [h1, h2]
  have hv_wd_Fl' : HasWeakLineDerivOn volume U (W1p.value (F l')) (W1p.value v) (tangBasis m) :=
    hv_wd.congr_ae (by rw [hFl'_eq]; exact (W1p.value_restrictL_ae hUU₁ _).symm)
  -- Pick `U₀` with `tsupport φ ⊆ U₀ ⋐ U` to apply `hasWeakLineDerivOn_inv_norm_proj3_mul`.
  let Kφ : Set (EuclideanSpace ℝ (Fin (3 + d))) := tsupport (φ : _ → ℝ)
  have hKφ_cp : IsCompact Kφ := φ.hasCompactSupport
  obtain ⟨δφ, hδφ, hctφ⟩ :=
    hKφ_cp.exists_cthickening_subset_open U.isOpen φ.tsupport_subset
  let U₀ : Opens (EuclideanSpace ℝ (Fin (3 + d))) :=
    ⟨thickening (δφ / 2) Kφ, isOpen_thickening⟩
  have hKφ_U₀ : Kφ ⊆ (U₀ : Set (EuclideanSpace ℝ (Fin (3 + d)))) := by
    change Kφ ⊆ thickening (δφ / 2) Kφ
    exact self_subset_thickening (by positivity) _
  have hclU₀_U : closure (U₀ : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆
      (U : Set (EuclideanSpace ℝ (Fin (3 + d)))) := by
    change closure (thickening (δφ / 2) Kφ) ⊆ (U : Set (EuclideanSpace ℝ (Fin (3 + d))))
    exact ((closure_thickening_subset_cthickening _ _).trans
      (cthickening_mono (by linarith) _)).trans hctφ
  have hcpU₀ : IsCompact (closure (U₀ : Set (EuclideanSpace ℝ (Fin (3 + d))))) :=
    (hKφ_cp.cthickening).of_isClosed_subset isClosed_closure (by
      change closure (thickening (δφ / 2) Kφ) ⊆ cthickening δφ Kφ
      exact (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _))
  have hU₀U : U₀ ≤ U := SetLike.coe_subset_coe.mp (subset_closure.trans hclU₀_U)
  -- Differentiate the three pieces of `g` on `U₀`.
  have hwd_coul : HasWeakLineDerivOn volume U₀
      (fun x ↦ c / ‖proj3 x‖ * W1p.value (F l') x)
      (fun x ↦ c / ‖proj3 x‖ * W1p.value v x) (tangBasis m) := by
    have h0 := (hasWeakLineDerivOn_inv_norm_proj3_mul hcpU₀ hclU₀_U hv_wd_Fl').const_smul c
    refine (h0.congr_ae (ae_of_all _ fun _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul]; ring)).congr_ae_deriv
      (ae_of_all _ fun _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring)
  have hwd_W : HasWeakLineDerivOn volume U₀
      (fun x ↦ W x * W1p.value (F l') x)
      (fun x ↦ W x * W1p.value v x + tangDeriv W [m] x * W1p.value (F l') x)
      (tangBasis m) := by
    have h1 := (hv_wd_Fl'.mono hU₀U).contDiffOn_smul
      (hW.mono (SetLike.coe_subset_coe.mpr (hU₀U.trans hUΩ)))
    simpa only [smul_eq_mul, tangDeriv_cons, tangDeriv_nil] using h1
  have hwd_f : HasWeakLineDerivOn volume U₀ f_l'
      (fun x ↦ -(((tangProperSplits l').map fun p ↦
        tangDeriv W (m :: p.1) x * W1p.value (F p.2) x).sum +
        ((tangProperSplits l').map fun p ↦
          tangDeriv W p.1 x * W1p.value (F (m :: p.2)) x).sum)) (tangBasis m) := by
    have hsum_wd : HasWeakLineDerivOn volume U₀
        (fun x ↦ ((tangProperSplits l').map fun p ↦
          tangDeriv W p.1 x * W1p.value (F₂ p.2) x).sum)
        (fun x ↦ ((tangProperSplits l').map fun p ↦
          tangDeriv W p.1 x * W1p.value (F (m :: p.2)) x +
            tangDeriv W (m :: p.1) x * W1p.value (F p.2) x).sum) (tangBasis m) := by
      refine hasWeakLineDerivOn_list_sum (tangProperSplits l') _ _ fun p hp ↦ ?_
      have hp_len := tangProperSplits_length_add l' p hp
      have hp2_lt : p.2.length < l'.length := by omega
      have hmp2_lt : (m :: p.2).length < (m :: l').length := by
        simp only [List.length_cons]; omega
      have hFp2_is : IsTangDerivOn hUΩ u p.2 (F p.2) :=
        hF p.2 (by simp only [List.length_cons]; omega)
      have hFmp2_is : IsTangDerivOn hUΩ u (m :: p.2) (F (m :: p.2)) :=
        hF (m :: p.2) hmp2_lt
      obtain ⟨v', hv'_is, hwd_p⟩ := hFmp2_is
      have hv'_eq : v' = F p.2 := IsTangDerivOn.unique hv'_is hFp2_is
      subst hv'_eq
      have hFp2_eq :
          F p.2 = W1p.restrictL hUU₁ (W1p.restrictL hU₁U₂ (F₂ p.2)) :=
        IsTangDerivOn.unique hFp2_is
          (IsTangDerivOn.restrict hUU₁ (IsTangDerivOn.restrict hU₁U₂
            (hF₂_is p.2 hp2_lt.le)))
      have hFp2_ae : (W1p.value (F₂ p.2) : _ → ℝ) =ᵐ[volume.restrict (U₀ : Set _)]
          (W1p.value (F p.2) : _ → ℝ) := by
        rw [hFp2_eq]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.mpr hU₀U)
            (W1p.value_restrictL_ae hUU₁ (W1p.restrictL hU₁U₂ (F₂ p.2))),
          ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.mpr (hU₀U.trans hUU₁))
            (W1p.value_restrictL_ae hU₁U₂ (F₂ p.2))] with x h1 h2
        rw [h1, h2]
      have hwd_p2 : HasWeakLineDerivOn volume U₀ (W1p.value (F₂ p.2))
          (W1p.value (F (m :: p.2))) (tangBasis m) :=
        (hwd_p.mono hU₀U).congr_ae hFp2_ae.symm
      have h1 := hwd_p2.contDiffOn_smul
        ((tangDeriv_contDiffOn Omega.isOpen hW p.1).mono
          (SetLike.coe_subset_coe.mpr (hU₀U.trans hUΩ)))
      refine h1.congr_ae_deriv ?_
      filter_upwards [hFp2_ae] with x hx
      simp only [smul_eq_mul, tangDeriv_cons, hx]
    refine hsum_wd.neg.congr_ae_deriv (ae_of_all _ fun x ↦ ?_)
    congr 1
    induction tangProperSplits l' with
    | nil => simp
    | cons q L ihL =>
        simp only [List.map_cons, List.sum_cons] at ihL ⊢
        linarith
  have hwd_g : HasWeakLineDerivOn volume U₀ g
      (fun x ↦
        -((tangProperSplits (m :: l')).map fun p ↦
            tangDeriv W p.1 x * W1p.value (F p.2) x).sum -
          (c / ‖proj3 x‖ + W x) * W1p.value v x) (tangBasis m) := by
    have hcomb := hwd_f.sub (hwd_coul.add hwd_W)
    refine (hcomb.congr_ae ?_).congr_ae_deriv (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hU₀U) hFl'_ae] with x hx
      dsimp only [g, Pi.sub_apply, Pi.add_apply]
      rw [hx]; ring
    · simp only [tangProperSplits, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_map, Function.comp_def, Pi.sub_apply, Pi.add_apply]
      ring
  let φ₀ : 𝓓(U₀, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hKφ_U₀⟩
  have hibp := hwd_g.integral_lineDeriv_smul_eq_neg_integral_smul φ₀
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← setIntegral_smul_eq_integral_smul] at hibp
  simp only [smul_eq_mul] at hibp
  have hU₀_to_U : ∀ (h : EuclideanSpace ℝ (Fin (3 + d)) → ℝ),
      ∫ x in U₀, h x * φ₀ x = ∫ x in U, h x * φ x := fun h ↦ by
    rw [← integral_indicator U₀.isOpen.measurableSet,
      ← integral_indicator U.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx0 : x ∈ (U₀ : Set _)
    · simp [indicator_of_mem hx0, indicator_of_mem (hU₀U hx0), φ₀]
    · have hφ0 : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx0 (hKφ_U₀ hm)
      by_cases hxU : x ∈ (U : Set _)
      · simp [indicator_of_notMem hx0, indicator_of_mem hxU, φ₀, hφ0]
      · simp [indicator_of_notMem hx0, indicator_of_notMem hxU]
  have hU₀_to_U_d :
      ∫ x in U₀, lineDeriv ℝ (φ₀ : _ → ℝ) x (tangBasis m) * g x =
        ∫ x in U, g x * lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) := by
    rw [← integral_indicator U₀.isOpen.measurableSet,
      ← integral_indicator U.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx0 : x ∈ (U₀ : Set _)
    · simp only [indicator_of_mem hx0, indicator_of_mem (hU₀U hx0)]
      change lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) * g x = _
      ring
    · have h_ev : (φ : _ → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (φ : _ → ℝ))ᶜ, (isClosed_tsupport (φ : _ → ℝ)).isOpen_compl.mem_nhds
            (fun hm ↦ hx0 (hKφ_U₀ hm)), fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      have h0 : lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) = 0 := by
        rw [((φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
          (tangBasis m)).lineDeriv, h_ev.fderiv_eq]
        simp [Pi.zero_def]
      by_cases hxU : x ∈ (U : Set _)
      · simp [indicator_of_notMem hx0, indicator_of_mem hxU, h0]
      · simp [indicator_of_notMem hx0, indicator_of_notMem hxU]
  have hrhs_ibp : -∫ x in U, g x * lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) =
      ∫ x in U,
        (-((tangProperSplits (m :: l')).map fun p ↦
            tangDeriv W p.1 x * W1p.value (F p.2) x).sum -
          (c / ‖proj3 x‖ + W x) * W1p.value v x) * φ x := by
    rw [← hU₀_to_U_d, hibp, neg_neg, ← hU₀_to_U]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hφ_lp : MemLp (φ : _ → ℝ) 2 (volume.restrict (U : Set _)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict _
  have hI_coul : Integrable (fun x ↦ (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x)
      (volume.restrict (U : Set _)) := by
    have hv_h : MemLp (fun x ↦ W1p.value v x / ‖proj3 x‖) 2 (volume.restrict (U₀ : Set _)) :=
      memLp_inv_norm_proj3_mul_w1p hcpU₀ hclU₀_U v
    have hW_U₀ : MemLp (fun x ↦ W x * W1p.value v x) 2 (volume.restrict (U₀ : Set _)) := by
      obtain ⟨M₀, hM₀⟩ := hcpU₀.exists_bound_of_continuousOn
        (hW.continuousOn.mono (hclU₀_U.trans (subset_closure.trans hclU)))
      have hv_lp : MemLp (W1p.value v : _ → ℝ) 2 (volume.restrict (U₀ : Set _)) :=
        (Lp.memLp (W1p.value v)).mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU₀U) le_rfl)
      refine hv_lp.of_le_mul (c := max M₀ 0)
        (((hW.continuousOn.mono
          (SetLike.coe_subset_coe.mpr (hU₀U.trans hUΩ))).aestronglyMeasurable
          U₀.isOpen.measurableSet).mul hv_lp.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem U₀.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hbd : |W x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x (subset_closure hx)
      exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (abs_nonneg _)
    have hcw : MemLp (fun x ↦ (c / ‖proj3 x‖ + W x) * W1p.value v x) 2
        (volume.restrict (U₀ : Set _)) :=
      ((hv_h.const_mul c).add hW_U₀).ae_eq (ae_of_all _ fun _ ↦ by
        dsimp only [Pi.add_apply]; ring)
    have hI0 : Integrable (fun x ↦ (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x)
        (volume.restrict (U₀ : Set _)) :=
      hcw.integrable_mul (hφ_lp.mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU₀U) le_rfl))
    change IntegrableOn _ (U : Set (EuclideanSpace ℝ (Fin (3 + d)))) volume
    change IntegrableOn _ (U₀ : Set (EuclideanSpace ℝ (Fin (3 + d)))) volume at hI0
    rw [← integrable_indicator_iff U.isOpen.measurableSet]
    rw [← integrable_indicator_iff U₀.isOpen.measurableSet] at hI0
    refine hI0.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx0 : x ∈ (U₀ : Set _)
    · simp [indicator_of_mem hx0, indicator_of_mem (hU₀U hx0)]
    · have hφ0 : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx0 (hKφ_U₀ hm)
      by_cases hxU : x ∈ (U : Set _)
      · simp [indicator_of_notMem hx0, indicator_of_mem hxU, hφ0]
      · simp [indicator_of_notMem hx0, indicator_of_notMem hxU]
  have hI_forc : Integrable
      (fun x ↦ (-((tangProperSplits (m :: l')).map fun p ↦
        tangDeriv W p.1 x * W1p.value (F p.2) x).sum) * φ x)
      (volume.restrict (U : Set _)) := by
    have hF_lp : MemLp (fun x ↦ -((tangProperSplits (m :: l')).map fun p ↦
        tangDeriv W p.1 x * W1p.value (F p.2) x).sum) 2
        (volume.restrict (U : Set _)) := by
      refine (memLp_list_sum (tangProperSplits (m :: l'))
        (fun p x ↦ tangDeriv W p.1 x * W1p.value (F p.2) x) fun p _ ↦ ?_).neg
      have hW_cd := tangDeriv_contDiffOn Omega.isOpen hW p.1
      obtain ⟨Mp, hMp⟩ := hcpU.exists_bound_of_continuousOn (hW_cd.continuousOn.mono hclU)
      have hv_lp : MemLp (W1p.value (F p.2) : _ → ℝ) 2 (volume.restrict (U : Set _)) :=
        Lp.memLp (W1p.value (F p.2))
      refine hv_lp.of_le_mul (c := max Mp 0)
        (((hW_cd.continuousOn.mono (subset_closure.trans hclU)).aestronglyMeasurable
          U.isOpen.measurableSet).mul hv_lp.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hbd : |tangDeriv W p.1 x| ≤ Mp := by
        simpa [Real.norm_eq_abs] using hMp x (subset_closure hx)
      exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (abs_nonneg _)
    exact hF_lp.integrable_mul hφ_lp
  have hsplit : ∫ x in U,
      (-((tangProperSplits (m :: l')).map fun p ↦
          tangDeriv W p.1 x * W1p.value (F p.2) x).sum -
        (c / ‖proj3 x‖ + W x) * W1p.value v x) * φ x =
      (∫ x in U, (-((tangProperSplits (m :: l')).map fun p ↦
        tangDeriv W p.1 x * W1p.value (F p.2) x).sum) * φ x) -
      ∫ x in U, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x := by
    rw [← integral_sub hI_forc hI_coul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  linarith [hv_eq_φ, hrhs_ibp, hsplit]

private lemma exists_tangential_w1p_aux {d : ℕ} {c : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hW : ContDiffOn ℝ ∞ W Omega)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0) :
    ∀ (N : ℕ) (U : Opens (EuclideanSpace ℝ (Fin (3 + d))))
      (_ : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (3 + d))))))
      (hclU : closure (U : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ (Omega : Set _))
      (l : List (Fin d)), l.length ≤ N →
        ∃ v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) U 2,
          IsTangDerivOn (SetLike.coe_subset_coe.mp (subset_closure.trans hclU)) u l v ∧
          ∀ (F : List (Fin d) → W1p volume U 2),
            (∀ l', l'.length < l.length →
              IsTangDerivOn (SetLike.coe_subset_coe.mp (subset_closure.trans hclU)) u
                l' (F l')) →
            ∀ φ : 𝓓(U, ℝ),
              (∫ x in U, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
                (∫ x in U, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x) =
                ∫ x in U,
                  (-((tangProperSplits l).map fun p ↦
                    tangDeriv W p.1 x * W1p.value (F p.2) x).sum) * φ x := by
  intro N
  induction N with
  | zero =>
      intro U _ hclU l hl
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
      subst hl0
      have hUΩ : U ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hclU)
      refine ⟨W1p.restrictL hUΩ u, rfl, fun _ _ φ ↦ ?_⟩
      have hres := weakCoulombPDE_restrict hUΩ (c := c) (W := W) (f := 0) (v := u) (fun ψ ↦ by
        simpa only [Pi.zero_apply, zero_mul, integral_zero] using hu ψ) φ
      simpa only [tangProperSplits, List.map_nil, List.sum_nil, neg_zero,
        Pi.zero_apply, zero_mul, integral_zero] using hres
  | succ N ih =>
      intro U hcpU hclU l hl
      by_cases hle : l.length ≤ N
      · exact ih U hcpU hclU l hle
      · cases l with
        | nil => exact ih U hcpU hclU [] (Nat.zero_le N)
        | cons m l' =>
            have hl'_le : l'.length ≤ N := by simp only [List.length_cons] at hl; omega
            obtain ⟨U₁, hUU₁_cl, hcpU₁, hclU₁⟩ := exists_open_between hcpU hclU
            have hU₁Ω : U₁ ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hclU₁)
            have hUU₁ : U ≤ U₁ := SetLike.coe_subset_coe.mp (subset_closure.trans hUU₁_cl)
            have hUΩ : U ≤ Omega := hUU₁.trans hU₁Ω
            obtain ⟨U₂, hU₁U₂_cl, hcpU₂, hclU₂⟩ := exists_open_between hcpU₁ hclU₁
            have hU₂Ω : U₂ ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hclU₂)
            have hU₁U₂ : U₁ ≤ U₂ := SetLike.coe_subset_coe.mp (subset_closure.trans hU₁U₂_cl)
            let F₂ : List (Fin d) → W1p volume U₂ 2 := fun k ↦
              if hk : k.length ≤ N then (ih U₂ hcpU₂ hclU₂ k hk).choose
              else W1p.restrictL hU₂Ω u
            have hF₂_is : ∀ k, k.length ≤ N → IsTangDerivOn hU₂Ω u k (F₂ k) := fun k hk ↦ by
              dsimp only [F₂]
              split_ifs
              exact (ih U₂ hcpU₂ hclU₂ k hk).choose_spec.1
            have hF₂_pde : ∀ φ : 𝓓(U₂, ℝ),
                (∫ x in U₂, ⟪W1p.gradient (F₂ l') x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
                  (∫ x in U₂, (c / ‖proj3 x‖ + W x) * W1p.value (F₂ l') x * φ x) =
                  ∫ x in U₂,
                    (-((tangProperSplits l').map fun p ↦
                      tangDeriv W p.1 x * W1p.value (F₂ p.2) x).sum) * φ x := by
              have hspec := (ih U₂ hcpU₂ hclU₂ l' hl'_le).choose_spec.2
              have hF₂_l' : F₂ l' = (ih U₂ hcpU₂ hclU₂ l' hl'_le).choose := by
                dsimp only [F₂]; split_ifs; rfl
              rw [hF₂_l']
              exact hspec F₂ (fun k hk ↦ hF₂_is k (hk.le.trans hl'_le))
            let f_l' : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := fun x ↦
              -((tangProperSplits l').map fun p ↦
                tangDeriv W p.1 x * W1p.value (F₂ p.2) x).sum
            have hf_lp : MemLp f_l' 2 (volume.restrict (U₁ : Set _)) := by
              refine (memLp_list_sum (tangProperSplits l')
                (fun p x ↦ tangDeriv W p.1 x * W1p.value (F₂ p.2) x) fun p _ ↦ ?_).neg
              have hW_cd : ContDiffOn ℝ ∞ (tangDeriv W p.1) Omega :=
                tangDeriv_contDiffOn Omega.isOpen hW p.1
              obtain ⟨M_p, hM_p⟩ := hcpU₁.exists_bound_of_continuousOn
                (hW_cd.continuousOn.mono hclU₁)
              have hv_lp : MemLp (W1p.value (F₂ p.2) : _ → ℝ) 2
                  (volume.restrict (U₁ : Set _)) :=
                (Lp.memLp (W1p.value (F₂ p.2))).mono_measure
                  (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU₁U₂) le_rfl)
              refine hv_lp.of_le_mul (c := max M_p 0)
                (((hW_cd.continuousOn.mono (subset_closure.trans hclU₁)).aestronglyMeasurable
                  U₁.isOpen.measurableSet).mul hv_lp.aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem U₁.isOpen.measurableSet] with x hx
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              have hMp_x : |tangDeriv W p.1 x| ≤ M_p := by
                simpa [Real.norm_eq_abs] using hM_p x (subset_closure hx)
              exact mul_le_mul_of_nonneg_right (hMp_x.trans (le_max_left _ _)) (abs_nonneg _)
            obtain ⟨M_W, hM_W⟩ :=
              hcpU₁.exists_bound_of_continuousOn (hW.continuousOn.mono hclU₁)
            have hW_bdd : ∀ x ∈ (U₁ : Set _), |W x| ≤ M_W := fun x hx ↦ by
              simpa [Real.norm_eq_abs] using hM_W x (subset_closure hx)
            obtain ⟨hg_mem, hU₁_w1p0⟩ :=
              energyFormH1_restrict_coulomb_w1p0 hU₁U₂ hcpU₁ hU₁U₂_cl
                (hW.continuousOn.mono (subset_closure.trans hclU₁)) hW_bdd hf_lp hF₂_pde
            have hA : ∀ ξ : EuclideanSpace ℝ (Fin (3 + d)),
                (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec 1 ξ) := fun ξ ↦ by
              rw [Matrix.one_mulVec, one_mul, EuclideanSpace.norm_sq_eq]
              simp [dotProduct, sq]
            obtain ⟨v, hv_wd, hv_eq⟩ :=
              UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_setIntegral
                zero_lt_one hA hg_mem hU₁_w1p0 hcpU hUU₁_cl (tangBasis m)
            have hv_wd_F₂ : HasWeakLineDerivOn volume U (W1p.value (W1p.restrictL hUU₁
                (W1p.restrictL hU₁U₂ (F₂ l')))) (W1p.value v) (tangBasis m) :=
              hv_wd.congr_ae
                (W1p.value_restrictL_ae hUU₁ (W1p.restrictL hU₁U₂ (F₂ l'))).symm
            have hF₂_U_is : IsTangDerivOn hUΩ u l'
                (W1p.restrictL hUU₁ (W1p.restrictL hU₁U₂ (F₂ l'))) :=
              IsTangDerivOn.restrict hUU₁
                (IsTangDerivOn.restrict hU₁U₂ (hF₂_is l' hl'_le))
            refine ⟨v, ⟨_, hF₂_U_is, hv_wd_F₂⟩, fun F hF φ ↦ ?_⟩
            exact differentiated_leibniz_pde_step hcpU hclU hUU₁_cl hU₁U₂ hU₂Ω hW
              (fun k hk ↦ hF₂_is k (hk.trans hl'_le)) hv_wd hv_eq hF φ

/-- Existence of all-order tangential weak derivatives on every relatively compact `V ⋐ Omega` for
a weak solution of `-Δ u + (c / ‖proj3 x‖ + W) u = 0` with `W` smooth on `Omega`. -/
theorem exists_tangential_w1p_family {d : ℕ} {c : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hW : ContDiffOn ℝ ∞ W Omega)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0)
    {V : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hcpV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (3 + d))))))
    (hclV : closure (V : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ (Omega : Set _)) :
    ∃ D : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) V 2,
      D [] = W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hclV)) u ∧
      (∀ l m, HasWeakLineDerivOn volume V (W1p.value (D l)) (W1p.value (D (m :: l)))
        (tangBasis m)) ∧
      (∀ l (φ : 𝓓(V, ℝ)),
        (∫ x in V, ⟪W1p.gradient (D l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
          (∫ x in V, (c / ‖proj3 x‖ + W x) * W1p.value (D l) x * φ x) =
          ∫ x in V,
            (-((tangProperSplits l).map fun p ↦ tangDeriv W p.1 x * W1p.value (D p.2) x).sum) *
              φ x) := by
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hclV)
  let D : List (Fin d) → W1p volume V 2 := fun l ↦
    (exists_tangential_w1p_aux hW hu l.length V hcpV hclV l le_rfl).choose
  have hD_is : ∀ l, IsTangDerivOn hVΩ u l (D l) := fun l ↦
    (exists_tangential_w1p_aux hW hu l.length V hcpV hclV l le_rfl).choose_spec.1
  refine ⟨D, hD_is [], fun l m ↦ ?_, fun l φ ↦ ?_⟩
  · obtain ⟨v', hv'_is, hwd⟩ := hD_is (m :: l)
    have hv'_eq : v' = D l := IsTangDerivOn.unique hv'_is (hD_is l)
    rwa [← hv'_eq]
  · exact (exists_tangential_w1p_aux hW hu l.length V hcpV hclV l le_rfl).choose_spec.2
      D (fun l' _ ↦ hD_is l') φ

end TangentialFamily

end CoulombEigenfunction
