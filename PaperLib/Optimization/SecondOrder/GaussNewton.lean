/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Affine-Invariant Newton–Mysovskii and Outer-Inverse Gauss–Newton Convergence

Quantitative local quadratic convergence theory in real Banach and Hilbert spaces for:

1. **Affine-invariant Newton–Mysovskii iteration**
   (`PaperLib.Optimization.HasMysovskiiConditionOn`,
   `PaperLib.Optimization.mysovskiiNewtonIter`,
   `PaperLib.Optimization.tendsto_mysovskiiNewtonIter`): exact Newton steps
   $p_{k+1} = p_k - DN(p_k)^{-1}(N(p_k) - y)$ under the affine-invariant Mysovskii bound on
   $\|DN(q)^{-1}(DN(p + s(q - p)) - DN(p))(q - p)\|$ over convex $D$.
2. **Outer-inverse Gauss–Newton iteration** (`PaperLib.Optimization.outerRangeInv`,
   `PaperLib.Optimization.outerGaussNewtonStep`,
   `PaperLib.Optimization.outerGaussNewtonIter`,
   `PaperLib.Optimization.tendsto_outerGaussNewtonIter`): Gauss–Newton iterations for
   $N = F \circ \Psi$ with injective $F \colon X \to Y$ and bounded left-inverse family
   $B(p) \circ D\Psi(p) = \mathrm{id}_P$.
3. **True Moore–Penrose Gauss–Newton iteration**
   (`PaperLib.Optimization.moorePenroseGaussNewtonStep`,
   `PaperLib.Optimization.moorePenroseGaussNewtonIter`,
   `PaperLib.Optimization.tendsto_moorePenroseGaussNewtonIter`): reduction of
   $p_{k+1} = p_k - DN(p_k)^+(N(p_k) - y)$ to the outer-inverse theory when $P, Y$ are complete
   real Hilbert spaces with $P$ finite-dimensional and $DN(p)$ injective.
4. **Ball-centering sharpness counterexample**
   (`PaperLib.Optimization.exists_mysovskii_closedBall_init_leaves_domain`), together with
   private non-vacuity witnesses for each convergence theorem.

## Main declarations

* `PaperLib.Optimization.mysovskiiNewtonStep`, `PaperLib.Optimization.mysovskiiNewtonIter`,
  `PaperLib.Optimization.HasMysovskiiConditionOn`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.of_hasFDerivAt`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.of_contDiffOn`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.comp_continuousLinearEquiv`,
  `PaperLib.Optimization.hasMysovskiiConditionOn_continuousLinearEquiv_comp_iff`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.sub_eq_intervalIntegral`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.norm_mysovskiiNewtonStep_sub_le`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.mysovskiiNewtonIter_mem_closedBall`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.norm_mysovskiiNewtonIter_succ_sub_le`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.norm_mysovskiiNewtonIter_sub_le_linear`,
  `PaperLib.Optimization.HasMysovskiiConditionOn.norm_mysovskiiNewtonIter_sub_le_quadratic`,
  `PaperLib.Optimization.tendsto_mysovskiiNewtonIter`.
* `PaperLib.Optimization.outerRangeInv`, `PaperLib.Optimization.outerGaussNewtonStep`,
  `PaperLib.Optimization.outerGaussNewtonIter`,
  `PaperLib.Optimization.norm_outerGaussNewtonStep_sub_le`,
  `PaperLib.Optimization.outerGaussNewtonIter_mem_closedBall`,
  `PaperLib.Optimization.norm_outerGaussNewtonIter_succ_sub_le`,
  `PaperLib.Optimization.norm_outerGaussNewtonIter_sub_le_linear`,
  `PaperLib.Optimization.norm_outerGaussNewtonIter_sub_le_quadratic`,
  `PaperLib.Optimization.tendsto_outerGaussNewtonIter`,
  `PaperLib.Optimization.tendsto_outerGaussNewtonIter_of_hasFDerivAt`.
* `PaperLib.Optimization.moorePenroseGaussNewtonStep`,
  `PaperLib.Optimization.moorePenroseGaussNewtonIter`,
  `PaperLib.Optimization.moorePenroseGaussNewtonIter_mem_closedBall`,
  `PaperLib.Optimization.norm_moorePenroseGaussNewtonIter_succ_sub_le`,
  `PaperLib.Optimization.norm_moorePenroseGaussNewtonIter_sub_le_linear`,
  `PaperLib.Optimization.norm_moorePenroseGaussNewtonIter_sub_le_quadratic`,
  `PaperLib.Optimization.tendsto_moorePenroseGaussNewtonIter`,
  `PaperLib.Optimization.tendsto_moorePenroseGaussNewtonIter_of_hasFDerivAt`.
* `PaperLib.Optimization.exists_mysovskii_closedBall_init_leaves_domain`.
-/

public section

open Filter Set TauCeti Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Affine-Invariant Newton–Mysovskii Iteration and Condition -/

section MysovskiiDefs

variable {P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The *affine-invariant Newton step* for solving `N p = y`, given by
`p - (fderiv ℝ N p).inverse (N p - y)`. -/
@[expose]
noncomputable def mysovskiiNewtonStep (N : P → Y) (y : Y) (p : P) : P :=
  newtonStep (fun z ↦ N z - y) p

/-- Defining formula for `mysovskiiNewtonStep` in terms of `PaperLib.Optimization.newtonStep`. -/
theorem mysovskiiNewtonStep_def (N : P → Y) (y : Y) (p : P) :
    mysovskiiNewtonStep N y p = newtonStep (fun z ↦ N z - y) p := rfl

/-- Explicit derivative-inverse formula for `mysovskiiNewtonStep` using `fderiv ℝ N p`. -/
theorem mysovskiiNewtonStep_eq_sub_inverse (N : P → Y) (y : Y) (p : P) :
    mysovskiiNewtonStep N y p = p - (fderiv ℝ N p).inverse (N p - y) := by
  rw [mysovskiiNewtonStep_def, newtonStep_def, fderiv_sub_const]

/-- Any exact solution `N p = y` is a fixed point of `mysovskiiNewtonStep N y`. -/
theorem mysovskiiNewtonStep_of_eq {N : P → Y} {y : Y} {p : P} (hp : N p = y) :
    mysovskiiNewtonStep N y p = p :=
  newtonStep_of_eq_zero (sub_eq_zero.mpr hp)

private lemma mysovskiiNewtonStep_continuousLinearEquiv_comp (L : Y ≃L[ℝ] Z)
    (N : P → Y) (y : Y) (p : P) :
    mysovskiiNewtonStep (fun z ↦ L (N z)) (L y) p = mysovskiiNewtonStep N y p := by
  rw [mysovskiiNewtonStep_eq_sub_inverse, mysovskiiNewtonStep_eq_sub_inverse, ← map_sub]
  by_cases hN : DifferentiableAt ℝ N p
  · have hcomp : fderiv ℝ (fun z ↦ L (N z)) p = (L : Y →L[ℝ] Z).comp (fderiv ℝ N p) :=
      ((L : Y →L[ℝ] Z).hasFDerivAt.comp p hN.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.inverse_equiv_comp]; simp
  · have hcomp : ¬ DifferentiableAt ℝ (fun z ↦ L (N z)) p := fun hc ↦ hN <| by
      have heq : N = fun z ↦ L.symm (L (N z)) := by ext z; simp
      rw [heq]; exact (L.symm : Z →L[ℝ] Y).differentiableAt.comp p hc
    rw [fderiv_zero_of_not_differentiableAt hN, fderiv_zero_of_not_differentiableAt hcomp]; simp

/-- The *Newton–Mysovskii iterate sequence* for solving `N p = y` from initial point `p₀`. -/
@[expose]
noncomputable def mysovskiiNewtonIter (N : P → Y) (y : Y) (p₀ : P) : ℕ → P :=
  newtonIter (fun z ↦ N z - y) p₀

/-- Defining formula of `mysovskiiNewtonIter` as iterated `mysovskiiNewtonStep`. -/
theorem mysovskiiNewtonIter_def (N : P → Y) (y : Y) (p₀ : P) (k : ℕ) :
    mysovskiiNewtonIter N y p₀ k = (mysovskiiNewtonStep N y)^[k] p₀ :=
  newtonIter_def (fun z ↦ N z - y) p₀ k

@[simp, grind =]
theorem mysovskiiNewtonIter_zero (N : P → Y) (y : Y) (p₀ : P) :
    mysovskiiNewtonIter N y p₀ 0 = p₀ := rfl

@[simp, grind =]
theorem mysovskiiNewtonIter_succ (N : P → Y) (y : Y) (p₀ : P) (k : ℕ) :
    mysovskiiNewtonIter N y p₀ (k + 1) =
      mysovskiiNewtonStep N y (mysovskiiNewtonIter N y p₀ k) := rfl

/-- Starting at a solution `N p₀ = y` produces a constant Newton–Mysovskii sequence. -/
theorem mysovskiiNewtonIter_of_eq {N : P → Y} {y : Y} {p₀ : P} (hp₀ : N p₀ = y) (k : ℕ) :
    mysovskiiNewtonIter N y p₀ k = p₀ :=
  newtonIter_of_eq_zero (f := fun z ↦ N z - y) (sub_eq_zero.mpr hp₀) k

/-- Affine invariance of the Newton–Mysovskii iteration under post-composition by `L : Y ≃L[ℝ] Z`.
-/
theorem mysovskiiNewtonIter_continuousLinearEquiv_comp (L : Y ≃L[ℝ] Z)
    (N : P → Y) (y : Y) (p₀ : P) (k : ℕ) :
    mysovskiiNewtonIter (fun z ↦ L (N z)) (L y) p₀ k = mysovskiiNewtonIter N y p₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mysovskiiNewtonIter_succ, mysovskiiNewtonIter_succ, ih,
      mysovskiiNewtonStep_continuousLinearEquiv_comp]

/-- The **affine-invariant Mysovskii condition** on a convex domain `D ⊆ P` for `N : P → Y` with
constant `C_N > 0`: `N` is continuously Fréchet differentiable on `D`, `fderiv ℝ N p` is invertible
on `D`, and for all `p, q ∈ D` and `s ∈ [0, 1]`,
`‖(fderiv ℝ N q).inverse ((fderiv ℝ N (p + s • (q - p)) - fderiv ℝ N p) (q - p))‖ ≤
  s * C_N * ‖p - q‖ ^ 2`. -/
@[expose]
def HasMysovskiiConditionOn (D : Set P) (N : P → Y) (C_N : ℝ) : Prop :=
  Convex ℝ D ∧ 0 < C_N ∧ (∀ p ∈ D, DifferentiableAt ℝ N p) ∧
    ContinuousOn (fderiv ℝ N) D ∧ (∀ p ∈ D, (fderiv ℝ N p).IsInvertible) ∧
    ∀ p ∈ D, ∀ q ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(fderiv ℝ N q).inverse ((fderiv ℝ N (p + s • (q - p)) - fderiv ℝ N p) (q - p))‖ ≤
        s * C_N * ‖p - q‖ ^ 2

/-- Defining equality for `HasMysovskiiConditionOn`. -/
theorem hasMysovskiiConditionOn_def (D : Set P) (N : P → Y) (C_N : ℝ) :
    HasMysovskiiConditionOn D N C_N =
      (Convex ℝ D ∧ 0 < C_N ∧ (∀ p ∈ D, DifferentiableAt ℝ N p) ∧
        ContinuousOn (fderiv ℝ N) D ∧ (∀ p ∈ D, (fderiv ℝ N p).IsInvertible) ∧
        ∀ p ∈ D, ∀ q ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖(fderiv ℝ N q).inverse ((fderiv ℝ N (p + s • (q - p)) - fderiv ℝ N p) (q - p))‖ ≤
            s * C_N * ‖p - q‖ ^ 2) := rfl

@[grind =]
theorem hasMysovskiiConditionOn_iff {D : Set P} {N : P → Y} {C_N : ℝ} :
    HasMysovskiiConditionOn D N C_N ↔
      Convex ℝ D ∧ 0 < C_N ∧ (∀ p ∈ D, DifferentiableAt ℝ N p) ∧
        ContinuousOn (fderiv ℝ N) D ∧ (∀ p ∈ D, (fderiv ℝ N p).IsInvertible) ∧
        ∀ p ∈ D, ∀ q ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖(fderiv ℝ N q).inverse ((fderiv ℝ N (p + s • (q - p)) - fderiv ℝ N p) (q - p))‖ ≤
            s * C_N * ‖p - q‖ ^ 2 := Iff.rfl

section Projections

variable {D : Set P} {N : P → Y} {C_N : ℝ}

/-- Convexity of `D` under `HasMysovskiiConditionOn`. -/
theorem HasMysovskiiConditionOn.convex (hM : HasMysovskiiConditionOn D N C_N) : Convex ℝ D := hM.1

/-- Strict positivity `0 < C_N` under `HasMysovskiiConditionOn`. -/
theorem HasMysovskiiConditionOn.const_pos (hM : HasMysovskiiConditionOn D N C_N) : 0 < C_N := hM.2.1

/-- Ambient Fréchet differentiability of `N` on `D`. -/
theorem HasMysovskiiConditionOn.differentiableAt (hM : HasMysovskiiConditionOn D N C_N)
    {p : P} (hp : p ∈ D) : DifferentiableAt ℝ N p := hM.2.2.1 p hp

/-- `HasFDerivAt` form of differentiability on `D`. -/
theorem HasMysovskiiConditionOn.hasFDerivAt (hM : HasMysovskiiConditionOn D N C_N)
    {p : P} (hp : p ∈ D) : HasFDerivAt N (fderiv ℝ N p) p :=
  (hM.differentiableAt hp).hasFDerivAt

/-- Continuity of `fderiv ℝ N` on `D`. -/
theorem HasMysovskiiConditionOn.continuousOn_fderiv (hM : HasMysovskiiConditionOn D N C_N) :
    ContinuousOn (fderiv ℝ N) D := hM.2.2.2.1

/-- Invertibility of `fderiv ℝ N p` at every `p ∈ D`. -/
theorem HasMysovskiiConditionOn.isInvertible_fderiv (hM : HasMysovskiiConditionOn D N C_N)
    {p : P} (hp : p ∈ D) : (fderiv ℝ N p).IsInvertible := hM.2.2.2.2.1 p hp

/-- Affine-invariant Mysovskii bound on `D`. -/
theorem HasMysovskiiConditionOn.mysovskii_bound (hM : HasMysovskiiConditionOn D N C_N)
    {p q : P} (hp : p ∈ D) (hq : q ∈ D) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖(fderiv ℝ N q).inverse ((fderiv ℝ N (p + s • (q - p)) - fderiv ℝ N p) (q - p))‖ ≤
      s * C_N * ‖p - q‖ ^ 2 := hM.2.2.2.2.2 p hp q hq s hs

/-- Construct `HasMysovskiiConditionOn` from an explicit derivative family `N'`. -/
theorem HasMysovskiiConditionOn.of_hasFDerivAt {N' : P → P →L[ℝ] Y}
    (hD : Convex ℝ D) (hC : 0 < C_N) (hderiv : ∀ p ∈ D, HasFDerivAt N (N' p) p)
    (hcont : ContinuousOn N' D) (hinv : ∀ p ∈ D, (N' p).IsInvertible)
    (hbound : ∀ p ∈ D, ∀ q ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(N' q).inverse ((N' (p + s • (q - p)) - N' p) (q - p))‖ ≤ s * C_N * ‖p - q‖ ^ 2) :
    HasMysovskiiConditionOn D N C_N := by
  have hfd : ∀ p ∈ D, fderiv ℝ N p = N' p := fun p hp ↦ (hderiv p hp).fderiv
  refine ⟨hD, hC, fun p hp ↦ (hderiv p hp).differentiableAt, hcont.congr hfd,
    fun p hp ↦ ?_, fun p hp q hq s hs ↦ ?_⟩
  · rw [hfd p hp]; exact hinv p hp
  · have hseg : p + s • (q - p) ∈ D := by
      rw [show p + s • (q - p) = (1 - s) • p + s • q by
        simp only [smul_sub, sub_smul, one_smul]; abel]
      exact hD hp hq (sub_nonneg.mpr hs.2) hs.1 (by ring)
    rw [hfd q hq, hfd _ hseg, hfd p hp]; exact hbound p hp q hq s hs

/-- Construct `HasMysovskiiConditionOn` on an open convex set `D` from `ContDiffOn ℝ 1 N D`. -/
theorem HasMysovskiiConditionOn.of_contDiffOn (hD : Convex ℝ D) (hOpen : IsOpen D)
    (hC : 0 < C_N) (hCD : ContDiffOn ℝ 1 N D)
    (hinv : ∀ p ∈ D, (fderiv ℝ N p).IsInvertible)
    (hbound : ∀ p ∈ D, ∀ q ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(fderiv ℝ N q).inverse ((fderiv ℝ N (p + s • (q - p)) - fderiv ℝ N p) (q - p))‖ ≤
        s * C_N * ‖p - q‖ ^ 2) :
    HasMysovskiiConditionOn D N C_N :=
  ⟨hD, hC, fun _ hp ↦ (hCD.differentiableOn one_ne_zero).differentiableAt (hOpen.mem_nhds hp),
    hCD.continuousOn_fderiv_of_isOpen hOpen le_rfl, hinv, hbound⟩

/-- **Affine invariance of `HasMysovskiiConditionOn`**: post-composing `N` by a continuous linear
equivalence `L : Y ≃L[ℝ] Z` preserves the Mysovskii condition with the exact same `C_N`. -/
theorem HasMysovskiiConditionOn.comp_continuousLinearEquiv
    (hM : HasMysovskiiConditionOn D N C_N) (L : Y ≃L[ℝ] Z) :
    HasMysovskiiConditionOn D (fun p ↦ L (N p)) C_N := by
  have hfderiv : ∀ p ∈ D, fderiv ℝ (fun z ↦ L (N z)) p =
      (L : Y →L[ℝ] Z).comp (fderiv ℝ N p) := fun p hp ↦
    ((L : Y →L[ℝ] Z).hasFDerivAt.comp p (hM.hasFDerivAt hp)).fderiv
  refine ⟨hM.convex, hM.const_pos,
    fun p hp ↦ (L : Y →L[ℝ] Z).differentiableAt.comp p (hM.differentiableAt hp), ?_,
    fun p hp ↦ ?_, fun p hp q hq s hs ↦ ?_⟩
  · exact (ContinuousOn.clm_comp (continuousOn_const (c := (L : Y →L[ℝ] Z)))
      hM.continuousOn_fderiv).congr (fun p hp ↦ hfderiv p hp)
  · rw [hfderiv p hp, ContinuousLinearMap.isInvertible_equiv_comp]; exact hM.isInvertible_fderiv hp
  · have hseg : p + s • (q - p) ∈ D := by
      rw [show p + s • (q - p) = (1 - s) • p + s • q by
        simp only [smul_sub, sub_smul, one_smul]; abel]
      exact hM.convex hp hq (sub_nonneg.mpr hs.2) hs.1 (by ring)
    rw [hfderiv q hq, hfderiv _ hseg, hfderiv p hp, ContinuousLinearMap.inverse_equiv_comp]
    have heq : (fderiv ℝ N q).inverse.comp (L.symm : Z →L[ℝ] Y)
        (((L : Y →L[ℝ] Z).comp (fderiv ℝ N (p + s • (q - p))) -
          (L : Y →L[ℝ] Z).comp (fderiv ℝ N p)) (q - p)) =
        (fderiv ℝ N q).inverse ((fderiv ℝ N (p + s • (q - p)) - fderiv ℝ N p) (q - p)) := by simp
    rw [heq]; exact hM.mysovskii_bound hp hq hs

/-- Equivalence of `HasMysovskiiConditionOn` under post-composition by `L : Y ≃L[ℝ] Z`. -/
theorem hasMysovskiiConditionOn_continuousLinearEquiv_comp_iff (L : Y ≃L[ℝ] Z) :
    HasMysovskiiConditionOn D (fun p ↦ L (N p)) C_N ↔ HasMysovskiiConditionOn D N C_N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_continuousLinearEquiv L⟩
  have hback := h.comp_continuousLinearEquiv L.symm
  have hN : (fun p ↦ L.symm (L (N p))) = N := by ext p; simp
  rwa [hN] at hback

end Projections
end MysovskiiDefs

/-! ### Affine-Invariant Newton–Mysovskii Convergence Theory -/

section MysovskiiConvergence

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma segment_mem_of_convex {D : Set P} (hD : Convex ℝ D) {p q : P}
    (hp : p ∈ D) (hq : q ∈ D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p + t • (q - p) ∈ D := by
  rw [show p + t • (q - p) = (1 - t) • p + t • q by
    simp only [smul_sub, sub_smul, one_smul]; abel]
  exact hD hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Segment Fundamental Theorem of Calculus identity under `HasMysovskiiConditionOn`:
for `p, q ∈ D`, `N q - N p = ∫ t in (0 : ℝ)..1, fderiv ℝ N (p + t • (q - p)) (q - p)`. -/
theorem HasMysovskiiConditionOn.sub_eq_intervalIntegral [CompleteSpace Y]
    {D : Set P} {N : P → Y} {C_N : ℝ} (hM : HasMysovskiiConditionOn D N C_N)
    {p q : P} (hp : p ∈ D) (hq : q ∈ D) :
    N q - N p = ∫ t in (0 : ℝ)..1, fderiv ℝ N (p + t • (q - p)) (q - p) := by
  let v : P := q - p
  let γ : ℝ → P := fun t ↦ p + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦
    segment_mem_of_convex hM.convex hp hq (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add p
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (N ∘ γ) (fderiv ℝ N (γ t) v) t := fun t ht ↦
    (hM.hasFDerivAt (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
  have hcont : ContinuousOn (fun t ↦ fderiv ℝ N (γ t) v) (Set.uIcc (0 : ℝ) 1) :=
    ContinuousOn.clm_apply
      (hM.continuousOn_fderiv.comp hγ_cont.continuousOn (fun t ht ↦ hγ_mem t ht))
      continuousOn_const
  simpa [γ, v] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

/-- **One-step quadratic contraction** under `HasMysovskiiConditionOn`:
for `p_star ∈ D` with `N p_star = y` and `q ∈ D`,
`‖mysovskiiNewtonStep N y q - p_star‖ ≤ (C_N / 2) * ‖q - p_star‖ ^ 2`. -/
theorem HasMysovskiiConditionOn.norm_mysovskiiNewtonStep_sub_le
    [CompleteSpace P] [CompleteSpace Y]
    {D : Set P} {N : P → Y} {C_N : ℝ} (hM : HasMysovskiiConditionOn D N C_N)
    {y : Y} {p_star q : P} (hp_star : p_star ∈ D) (hy : N p_star = y) (hq : q ∈ D) :
    ‖mysovskiiNewtonStep N y q - p_star‖ ≤ (C_N / 2) * ‖q - p_star‖ ^ 2 := by
  let v : P := q - p_star
  let γ : ℝ → P := fun t ↦ p_star + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D :=
    fun t ht ↦ segment_mem_of_convex hM.convex hp_star hq ht
  have hcont_fderiv : ContinuousOn (fun t ↦ fderiv ℝ N (γ t) v) (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.clm_apply
      (hM.continuousOn_fderiv.comp hγ_cont.continuousOn (fun t ht ↦ hγ_mem t ht))
      continuousOn_const
  have hint_fderiv : IntervalIntegrable (fun t ↦ fderiv ℝ N (γ t) v)
      MeasureTheory.volume 0 1 := hcont_fderiv.intervalIntegrable_of_Icc zero_le_one
  let Lq := (fderiv ℝ N q).inverse
  have hint_inv : IntervalIntegrable (fun t ↦ Lq (fderiv ℝ N (γ t) v))
      MeasureTheory.volume 0 1 :=
    (Lq.continuous.comp_continuousOn hcont_fderiv).intervalIntegrable_of_Icc zero_le_one
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ v) MeasureTheory.volume 0 1 :=
    continuousOn_const.intervalIntegrable_of_Icc zero_le_one
  have herr_int : mysovskiiNewtonStep N y q - p_star =
      ∫ t in (0 : ℝ)..1, (v - Lq (fderiv ℝ N (γ t) v)) := by
    have hsub : N q - y = N q - N p_star := by rw [hy]
    have hv_int : (∫ _ in (0 : ℝ)..1, v) = v := by simp
    rw [mysovskiiNewtonStep_eq_sub_inverse, hsub, hM.sub_eq_intervalIntegral hp_star hq,
      ← Lq.intervalIntegral_comp_comm hint_fderiv,
      show (q - ∫ t in (0 : ℝ)..1, Lq (fderiv ℝ N (γ t) v)) - p_star =
        (∫ _ in (0 : ℝ)..1, v) - ∫ t in (0 : ℝ)..1, Lq (fderiv ℝ N (γ t) v) by
          rw [hv_int]; dsimp [v]; abel,
      ← intervalIntegral.integral_sub hint_const hint_inv]
  have hinv_q : Lq (fderiv ℝ N q v) = v := (hM.isInvertible_fderiv hq).inverse_apply_self v
  have hpointwise : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖v - Lq (fderiv ℝ N (γ t) v)‖ ≤ (1 - t) * (C_N * ‖v‖ ^ 2) := fun t ht ↦ by
    have hrew : v - Lq (fderiv ℝ N (γ t) v) = Lq ((fderiv ℝ N q - fderiv ℝ N (γ t)) v) := by
      calc v - Lq (fderiv ℝ N (γ t) v) = Lq (fderiv ℝ N q v) - Lq (fderiv ℝ N (γ t) v) := by
            rw [hinv_q]
        _ = Lq ((fderiv ℝ N q - fderiv ℝ N (γ t)) v) := by simp [map_sub]
    rw [hrew]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [γ, v]
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have hpt_mem : γ t ∈ D := hγ_mem t (Set.Ioc_subset_Icc_self ht)
      have hseg_eq : γ t + (1 : ℝ) • (q - γ t) = q := by simp [γ]
      have hdiff_eq : q - γ t = (1 - t) • v := by
        simp only [γ, v, sub_smul, one_smul]; abel
      have hbound := hM.mysovskii_bound hpt_mem hq (Set.right_mem_Icc.mpr zero_le_one)
      rw [hseg_eq, one_mul, hdiff_eq, map_smul, map_smul, norm_smul, Real.norm_of_nonneg h1t_pos.le,
        show γ t - q = -(1 - t) • v by simp only [γ, v, neg_smul, sub_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h1t_pos, mul_pow,
        show C_N * ((1 - t) ^ 2 * ‖v‖ ^ 2) = (1 - t) * ((1 - t) * (C_N * ‖v‖ ^ 2)) by ring]
        at hbound
      exact le_of_mul_le_mul_left hbound h1t_pos
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (C_N * ‖v‖ ^ 2))
      MeasureTheory.volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have hint_val : ∫ t in (0 : ℝ)..1, (1 - t) * (C_N * ‖v‖ ^ 2) = (C_N / 2) * ‖v‖ ^ 2 := by
    have hlin : ∫ t in (0 : ℝ)..1, (1 - t : ℝ) = 1 / 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2 / 2) (1 - t) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        convert ((h1.pow 2).neg.div_const 2) using 1; simp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuousOn_const.sub continuousOn_id).intervalIntegrable_of_Icc zero_le_one)
      linarith [hftc]
    rw [intervalIntegral.integral_mul_const, hlin]; ring
  rw [herr_int]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hpointwise) hint_rhs).trans_eq ?_
  simpa [v] using hint_val

private lemma mysovskii_iter_bounds [CompleteSpace P] [CompleteSpace Y]
    {D : Set P} {N : P → Y} {C_N : ℝ} (hM : HasMysovskiiConditionOn D N C_N)
    {y : Y} {p_star p₀ : P} (hy : N p_star = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D) (hh : ‖p_star - p₀‖ * C_N / 2 < 1) :
    ∀ k : ℕ, mysovskiiNewtonIter N y p₀ k ∈ Metric.closedBall p_star ‖p_star - p₀‖ ∧
      ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ≤
        (‖p_star - p₀‖ * C_N / 2) ^ (2 ^ k - 1) * ‖p_star - p₀‖ ∧
      ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ≤
        (‖p_star - p₀‖ * C_N / 2) ^ k * ‖p_star - p₀‖ := by
  set ρ := ‖p_star - p₀‖
  set h := ρ * C_N / 2
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hC0 : 0 ≤ C_N / 2 := by linarith [hM.const_pos]
  have hh0 : 0 ≤ h := div_nonneg (mul_nonneg hρ0 hM.const_pos.le) (by norm_num)
  have hp_star : p_star ∈ D := hball (Metric.mem_closedBall_self hρ0)
  intro k
  induction k with
  | zero =>
    have h0 : ‖p₀ - p_star‖ = ρ := norm_sub_rev p₀ p_star
    exact ⟨Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le h0.le),
      by simp [h0], by simp [h0]⟩
  | succ k ih =>
    rcases ih with ⟨hk_mem, hk_quad, hk_lin⟩
    have hstep := hM.norm_mysovskiiNewtonStep_sub_le hp_star hy (hball hk_mem)
    rw [← mysovskiiNewtonIter_succ] at hstep
    have hk_le_ρ : ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ≤ ρ := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk_mem
    have hlin_succ : ‖mysovskiiNewtonIter N y p₀ (k + 1) - p_star‖ ≤ h ^ (k + 1) * ρ := by
      calc ‖mysovskiiNewtonIter N y p₀ (k + 1) - p_star‖
          ≤ (C_N / 2) * ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ^ 2 := hstep
        _ = (C_N / 2) * ‖mysovskiiNewtonIter N y p₀ k - p_star‖ *
              ‖mysovskiiNewtonIter N y p₀ k - p_star‖ := by ring
        _ ≤ (C_N / 2) * ρ * (h ^ k * ρ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk_le_ρ hC0) hk_lin (norm_nonneg _)
              (mul_nonneg hC0 hρ0)
        _ = h ^ (k + 1) * ρ := by dsimp [h]; rw [pow_succ']; ring
    have hexp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hquad_succ :
        ‖mysovskiiNewtonIter N y p₀ (k + 1) - p_star‖ ≤ h ^ (2 ^ (k + 1) - 1) * ρ := by
      calc ‖mysovskiiNewtonIter N y p₀ (k + 1) - p_star‖
          ≤ (C_N / 2) * ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ^ 2 := hstep
        _ ≤ (C_N / 2) * (h ^ (2 ^ k - 1) * ρ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_quad 2) hC0
        _ = h * (h ^ (2 * (2 ^ k - 1)) * ρ) := by dsimp [h]; rw [mul_pow, ← pow_mul]; ring
        _ = h ^ (2 ^ (k + 1) - 1) * ρ := by rw [← mul_assoc, ← pow_succ', hexp]
    have hmem_succ : mysovskiiNewtonIter N y p₀ (k + 1) ∈ Metric.closedBall p_star ρ :=
      Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le
        (hlin_succ.trans (mul_le_of_le_one_left hρ0 (pow_le_one₀ hh0 hh.le))))
    exact ⟨hmem_succ, hquad_succ, hlin_succ⟩

/-- Ball invariance `mysovskiiNewtonIter N y p₀ k ∈ Metric.closedBall p_star ‖p_star - p₀‖`. -/
theorem HasMysovskiiConditionOn.mysovskiiNewtonIter_mem_closedBall
    [CompleteSpace P] [CompleteSpace Y] {D : Set P} {N : P → Y} {C_N : ℝ}
    (hM : HasMysovskiiConditionOn D N C_N) {y : Y} {p_star p₀ : P} (hy : N p_star = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hh : ‖p_star - p₀‖ * C_N / 2 < 1) (k : ℕ) :
    mysovskiiNewtonIter N y p₀ k ∈ Metric.closedBall p_star ‖p_star - p₀‖ :=
  (mysovskii_iter_bounds hM hy hball hh k).1

/-- Quadratic one-step error bound along the Newton–Mysovskii iterates:
`‖p_{k+1} - p_star‖ ≤ (C_N / 2) * ‖p_k - p_star‖ ^ 2`. -/
theorem HasMysovskiiConditionOn.norm_mysovskiiNewtonIter_succ_sub_le
    [CompleteSpace P] [CompleteSpace Y] {D : Set P} {N : P → Y} {C_N : ℝ}
    (hM : HasMysovskiiConditionOn D N C_N) {y : Y} {p_star p₀ : P} (hy : N p_star = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hh : ‖p_star - p₀‖ * C_N / 2 < 1) (k : ℕ) :
    ‖mysovskiiNewtonIter N y p₀ (k + 1) - p_star‖ ≤
      (C_N / 2) * ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ^ 2 :=
  hM.norm_mysovskiiNewtonStep_sub_le (hball (Metric.mem_closedBall_self (norm_nonneg _))) hy
    (hball (hM.mysovskiiNewtonIter_mem_closedBall hy hball hh k))

/-- Linear contraction bound `‖p_k - p_star‖ ≤ (‖p_star - p₀‖ * C_N / 2) ^ k * ‖p_star - p₀‖`. -/
theorem HasMysovskiiConditionOn.norm_mysovskiiNewtonIter_sub_le_linear
    [CompleteSpace P] [CompleteSpace Y] {D : Set P} {N : P → Y} {C_N : ℝ}
    (hM : HasMysovskiiConditionOn D N C_N) {y : Y} {p_star p₀ : P} (hy : N p_star = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hh : ‖p_star - p₀‖ * C_N / 2 < 1) (k : ℕ) :
    ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ≤
      (‖p_star - p₀‖ * C_N / 2) ^ k * ‖p_star - p₀‖ :=
  (mysovskii_iter_bounds hM hy hball hh k).2.2

/-- Quadratic decay bound
`‖p_k - p_star‖ ≤ (‖p_star - p₀‖ * C_N / 2) ^ (2 ^ k - 1) * ‖p_star - p₀‖`. -/
theorem HasMysovskiiConditionOn.norm_mysovskiiNewtonIter_sub_le_quadratic
    [CompleteSpace P] [CompleteSpace Y] {D : Set P} {N : P → Y} {C_N : ℝ}
    (hM : HasMysovskiiConditionOn D N C_N) {y : Y} {p_star p₀ : P} (hy : N p_star = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hh : ‖p_star - p₀‖ * C_N / 2 < 1) (k : ℕ) :
    ‖mysovskiiNewtonIter N y p₀ k - p_star‖ ≤
      (‖p_star - p₀‖ * C_N / 2) ^ (2 ^ k - 1) * ‖p_star - p₀‖ :=
  (mysovskii_iter_bounds hM hy hball hh k).2.1

/-- **Affine-Invariant Newton–Mysovskii Convergence Theorem**: under `HasMysovskiiConditionOn`,
with `N p_star = y`, `Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D`, and
`‖p_star - p₀‖ * C_N / 2 < 1`, the Newton–Mysovskii iterates converge to `p_star`. -/
theorem tendsto_mysovskiiNewtonIter [CompleteSpace P] [CompleteSpace Y]
    {D : Set P} {N : P → Y} {C_N : ℝ} (hM : HasMysovskiiConditionOn D N C_N)
    {y : Y} {p_star p₀ : P} (hy : N p_star = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hh : ‖p_star - p₀‖ * C_N / 2 < 1) :
    Tendsto (mysovskiiNewtonIter N y p₀) atTop (𝓝 p_star) := by
  have hh0 : 0 ≤ ‖p_star - p₀‖ * C_N / 2 :=
    div_nonneg (mul_nonneg (norm_nonneg _) hM.const_pos.le) (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ (‖p_star - p₀‖ * C_N / 2) ^ k * ‖p_star - p₀‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hh0 hh).mul_const ‖p_star - p₀‖
  exact tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ by
      rw [dist_eq_norm]
      exact hM.norm_mysovskiiNewtonIter_sub_le_linear hy hball hh k) hlim

end MysovskiiConvergence

/-! ### Outer-Inverse Gauss–Newton Convergence for `N = F ∘ Ψ` -/

section OuterGaussNewton

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Totalized inverse on the unique-preimage locus of `F : X →L[ℝ] Y` (in particular, `F⁻¹` on
`Set.range F` whenever `F` is injective), returning `0` elsewhere. -/
@[expose]
noncomputable def outerRangeInv (F : X →L[ℝ] Y) (z : Y) : X := by
  classical exact if h : ∃! x : X, F x = z then Classical.choose h.exists else 0

/-- Defining formula of `outerRangeInv`. -/
theorem outerRangeInv_def (F : X →L[ℝ] Y) (z : Y) :
    outerRangeInv F z =
      by classical exact if h : ∃! x : X, F x = z then Classical.choose h.exists else 0 := rfl

/-- When `F : X →L[ℝ] Y` is injective, `outerRangeInv F (F x) = x`. -/
@[simp, grind =]
theorem outerRangeInv_apply_self {F : X →L[ℝ] Y} (hF : Function.Injective F) (x : X) :
    outerRangeInv F (F x) = x := by
  classical
  have hex : ∃! x' : X, F x' = F x := ⟨x, rfl, fun _ hx' ↦ hF hx'⟩
  rw [outerRangeInv_def, dite_eq_left hex]
  exact hF (Classical.choose_spec hex.exists)

/-- Outside `Set.range F`, `outerRangeInv F z = 0`. -/
theorem outerRangeInv_of_not_mem_range {F : X →L[ℝ] Y} {z : Y} (hz : z ∉ Set.range F) :
    outerRangeInv F z = 0 := by
  classical
  have hnex : ¬ ∃! x : X, F x = z :=
    fun h ↦ hz ⟨Classical.choose h.exists, Classical.choose_spec h.exists⟩
  rw [outerRangeInv_def, dite_eq_right hnex]

/-- The outer-inverse Gauss–Newton step `p - B p (outerRangeInv F (F (Ψ p) - y))`. -/
@[expose]
noncomputable def outerGaussNewtonStep (F : X →L[ℝ] Y) (Ψ : P → X)
    (B : P → X →L[ℝ] P) (y : Y) (p : P) : P :=
  p - B p (outerRangeInv F (F (Ψ p) - y))

/-- Defining formula of `outerGaussNewtonStep`. -/
theorem outerGaussNewtonStep_def (F : X →L[ℝ] Y) (Ψ : P → X)
    (B : P → X →L[ℝ] P) (y : Y) (p : P) :
    outerGaussNewtonStep F Ψ B y p = p - B p (outerRangeInv F (F (Ψ p) - y)) := rfl

/-- When `F` is injective and `F (Ψ p_star) = y`, the outer-inverse Gauss–Newton step simplifies to
`p - B p (Ψ p - Ψ p_star)`. -/
theorem outerGaussNewtonStep_eq_of_injective {F : X →L[ℝ] Y} (hF : Function.Injective F)
    (Ψ : P → X) (B : P → X →L[ℝ] P) {y : Y} {p_star : P} (hy : F (Ψ p_star) = y) (p : P) :
    outerGaussNewtonStep F Ψ B y p = p - B p (Ψ p - Ψ p_star) := by
  rw [outerGaussNewtonStep_def, ← hy, ← map_sub, outerRangeInv_apply_self hF]

/-- Any solution `F (Ψ p) = y` with injective `F` is fixed by `outerGaussNewtonStep`. -/
theorem outerGaussNewtonStep_of_eq {F : X →L[ℝ] Y} (hF : Function.Injective F)
    {Ψ : P → X} (B : P → X →L[ℝ] P) {y : Y} {p : P} (hp : F (Ψ p) = y) :
    outerGaussNewtonStep F Ψ B y p = p := by
  rw [outerGaussNewtonStep_eq_of_injective hF Ψ B hp p, sub_self, map_zero, sub_zero]

/-- The outer-inverse Gauss–Newton iterate sequence starting at `p₀`. -/
@[expose]
noncomputable def outerGaussNewtonIter (F : X →L[ℝ] Y) (Ψ : P → X)
    (B : P → X →L[ℝ] P) (y : Y) (p₀ : P) : ℕ → P
  | 0 => p₀
  | k + 1 => outerGaussNewtonStep F Ψ B y (outerGaussNewtonIter F Ψ B y p₀ k)

/-- Defining formula of `outerGaussNewtonIter` as iterated `outerGaussNewtonStep`. -/
theorem outerGaussNewtonIter_def (F : X →L[ℝ] Y) (Ψ : P → X)
    (B : P → X →L[ℝ] P) (y : Y) (p₀ : P) (k : ℕ) :
    outerGaussNewtonIter F Ψ B y p₀ k = (outerGaussNewtonStep F Ψ B y)^[k] p₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg _ ih

@[simp, grind =]
theorem outerGaussNewtonIter_zero (F : X →L[ℝ] Y) (Ψ : P → X)
    (B : P → X →L[ℝ] P) (y : Y) (p₀ : P) :
    outerGaussNewtonIter F Ψ B y p₀ 0 = p₀ := rfl

@[simp, grind =]
theorem outerGaussNewtonIter_succ (F : X →L[ℝ] Y) (Ψ : P → X)
    (B : P → X →L[ℝ] P) (y : Y) (p₀ : P) (k : ℕ) :
    outerGaussNewtonIter F Ψ B y p₀ (k + 1) =
      outerGaussNewtonStep F Ψ B y (outerGaussNewtonIter F Ψ B y p₀ k) := rfl

/-- Starting at a solution `F (Ψ p₀) = y` with injective `F` yields a constant sequence. -/
theorem outerGaussNewtonIter_of_eq {F : X →L[ℝ] Y} (hF : Function.Injective F)
    {Ψ : P → X} (B : P → X →L[ℝ] P) {y : Y} {p₀ : P} (hp₀ : F (Ψ p₀) = y) (k : ℕ) :
    outerGaussNewtonIter F Ψ B y p₀ k = p₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [outerGaussNewtonIter_succ, ih, outerGaussNewtonStep_of_eq hF B hp₀]

private lemma norm_sub_fderiv_le_of_lipschitzOn {g : P → X} {S : Set P} (hS : Convex ℝ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ g z) {K : ℝ}
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ K * ‖y - x‖)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ K / 2 * ‖y - x‖ ^ 2 := by
  let v : P := y - x
  let γ : ℝ → P := fun t ↦ x + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S :=
    fun t ht ↦ segment_mem_of_convex hS hx hy ht
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  let φ : ℝ → X := fun t ↦ g (γ t) - g x - t • fderiv ℝ g x v
  let φ' : ℝ → X := fun t ↦ (fderiv ℝ g (γ t) - fderiv ℝ g x) v
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    (((hdiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).sub_const (g x)).sub
      (by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ g x v))
  have hBnd : ∀ t : ℝ, HasDerivAt (fun s ↦ K / 2 * ‖v‖ ^ 2 * s ^ 2) (K * ‖v‖ ^ 2 * t) t :=
    fun t ↦ by convert (hasDerivAt_pow 2 t).const_mul (K / 2 * ‖v‖ ^ 2) using 1; simp; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ K * ‖v‖ ^ 2 * t := fun t ht ↦ by
    have hop := hLip x hx (γ t) (hγ_mem t (Set.Ico_subset_Icc_self ht))
    have hval := ((fderiv ℝ g (γ t) - fderiv ℝ g x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
    rw [show ‖γ t - x‖ = t * ‖v‖ by simp [γ, norm_smul, abs_of_nonneg ht.1]] at hval
    exact hval.trans_eq (by ring)
  simpa [φ, γ, v] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, γ]) hBnd hbound (Set.right_mem_Icc.mpr zero_le_one)

/-- **One-step quadratic contraction for outer-inverse Gauss–Newton**:
for `q ∈ Metric.closedBall p_star ρ ⊆ D`,
`‖outerGaussNewtonStep F Ψ B y q - p_star‖ ≤ (C_B * C_L / 2) * ‖q - p_star‖ ^ 2`. -/
theorem norm_outerGaussNewtonStep_sub_le
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {B : P → X →L[ℝ] P} {y : Y} {p_star : P}
    {ρ C_L C_B : ℝ} (hρ : 0 ≤ ρ) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ρ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ρ, ∀ q ∈ Metric.closedBall p_star ρ,
      ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ρ, B p ∘L fderiv ℝ Ψ p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ρ, ‖B p‖ ≤ C_B)
    {q : P} (hq : q ∈ Metric.closedBall p_star ρ) :
    ‖outerGaussNewtonStep F Ψ B y q - p_star‖ ≤ (C_B * C_L / 2) * ‖q - p_star‖ ^ 2 := by
  have hp_ball : p_star ∈ Metric.closedBall p_star ρ := Metric.mem_closedBall_self hρ
  have hCB0 : 0 ≤ C_B := (norm_nonneg (B p_star)).trans (hB_norm p_star hp_ball)
  have hid : B q (fderiv ℝ Ψ q (p_star - q)) = p_star - q := by
    have := DFunLike.congr_fun (hB_left q hq) (p_star - q)
    simpa [ContinuousLinearMap.comp_apply] using this
  have hstep_eq : outerGaussNewtonStep F Ψ B y q - p_star =
      B q (Ψ p_star - Ψ q - fderiv ℝ Ψ q (p_star - q)) := by
    rw [outerGaussNewtonStep_eq_of_injective hF Ψ B hy q]
    calc q - B q (Ψ q - Ψ p_star) - p_star
        = B q (Ψ p_star - Ψ q) - (p_star - q) := by
            rw [show Ψ q - Ψ p_star = -(Ψ p_star - Ψ q) by abel, map_neg]; abel
      _ = B q (Ψ p_star - Ψ q) - B q (fderiv ℝ Ψ q (p_star - q)) := by rw [hid]
      _ = B q (Ψ p_star - Ψ q - fderiv ℝ Ψ q (p_star - q)) := (map_sub _ _ _).symm
  have hrem := norm_sub_fderiv_le_of_lipschitzOn (convex_closedBall p_star ρ)
    (fun z hz ↦ hdiff z (hball hz)) (fun a ha b hb ↦ hLip b hb a ha) hq hp_ball
  have hrem' : ‖Ψ p_star - Ψ q - fderiv ℝ Ψ q (p_star - q)‖ ≤ C_L / 2 * ‖q - p_star‖ ^ 2 := by
    simpa [norm_sub_rev] using hrem
  rw [hstep_eq]
  calc ‖B q (Ψ p_star - Ψ q - fderiv ℝ Ψ q (p_star - q))‖
      ≤ ‖B q‖ * ‖Ψ p_star - Ψ q - fderiv ℝ Ψ q (p_star - q)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C_B * (C_L / 2 * ‖q - p_star‖ ^ 2) :=
        mul_le_mul (hB_norm q hq) hrem' (norm_nonneg _) hCB0
    _ = (C_B * C_L / 2) * ‖q - p_star‖ ^ 2 := by ring

private lemma outerGaussNewton_iter_bounds
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {B : P → X →L[ℝ] P} {y : Y} {p_star p₀ : P}
    {C_L C_B : ℝ} (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, B p ∘L fderiv ℝ Ψ p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖B p‖ ≤ C_B)
    (hh : ‖p_star - p₀‖ * C_B * C_L / 2 < 1) :
    ∀ k : ℕ, outerGaussNewtonIter F Ψ B y p₀ k ∈ Metric.closedBall p_star ‖p_star - p₀‖ ∧
      ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ≤
        (‖p_star - p₀‖ * C_B * C_L / 2) ^ (2 ^ k - 1) * ‖p_star - p₀‖ ∧
      ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ≤
        (‖p_star - p₀‖ * C_B * C_L / 2) ^ k * ‖p_star - p₀‖ := by
  set ρ := ‖p_star - p₀‖
  set h := ρ * C_B * C_L / 2
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hCB0 : 0 ≤ C_B :=
    (norm_nonneg (B p_star)).trans (hB_norm p_star (Metric.mem_closedBall_self hρ0))
  have hh0 : 0 ≤ h := div_nonneg (mul_nonneg (mul_nonneg hρ0 hCB0) hCL) (by norm_num)
  have hC0 : 0 ≤ C_B * C_L / 2 := div_nonneg (mul_nonneg hCB0 hCL) (by norm_num)
  intro k
  induction k with
  | zero =>
    have h0 : ‖p₀ - p_star‖ = ρ := norm_sub_rev p₀ p_star
    exact ⟨Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le h0.le),
      by simp [h0], by simp [h0]⟩
  | succ k ih =>
    rcases ih with ⟨hk_mem, hk_quad, hk_lin⟩
    have hstep := norm_outerGaussNewtonStep_sub_le hF hdiff hρ0 hy hball hLip hB_left hB_norm hk_mem
    rw [← outerGaussNewtonIter_succ] at hstep
    have hk_le_ρ : ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ≤ ρ := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk_mem
    have hlin_succ :
        ‖outerGaussNewtonIter F Ψ B y p₀ (k + 1) - p_star‖ ≤ h ^ (k + 1) * ρ := by
      calc ‖outerGaussNewtonIter F Ψ B y p₀ (k + 1) - p_star‖
          ≤ (C_B * C_L / 2) * ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ^ 2 := hstep
        _ = (C_B * C_L / 2) * ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ *
              ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ := by ring
        _ ≤ (C_B * C_L / 2) * ρ * (h ^ k * ρ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk_le_ρ hC0) hk_lin (norm_nonneg _)
              (mul_nonneg hC0 hρ0)
        _ = h ^ (k + 1) * ρ := by dsimp [h]; rw [pow_succ']; ring
    have hexp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hquad_succ :
        ‖outerGaussNewtonIter F Ψ B y p₀ (k + 1) - p_star‖ ≤ h ^ (2 ^ (k + 1) - 1) * ρ := by
      calc ‖outerGaussNewtonIter F Ψ B y p₀ (k + 1) - p_star‖
          ≤ (C_B * C_L / 2) * ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ^ 2 := hstep
        _ ≤ (C_B * C_L / 2) * (h ^ (2 ^ k - 1) * ρ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_quad 2) hC0
        _ = h * (h ^ (2 * (2 ^ k - 1)) * ρ) := by dsimp [h]; rw [mul_pow, ← pow_mul]; ring
        _ = h ^ (2 ^ (k + 1) - 1) * ρ := by rw [← mul_assoc, ← pow_succ', hexp]
    have hmem_succ : outerGaussNewtonIter F Ψ B y p₀ (k + 1) ∈ Metric.closedBall p_star ρ :=
      Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le
        (hlin_succ.trans (mul_le_of_le_one_left hρ0 (pow_le_one₀ hh0 hh.le))))
    exact ⟨hmem_succ, hquad_succ, hlin_succ⟩

/-- Ball invariance for the outer-inverse Gauss–Newton iterates. -/
theorem outerGaussNewtonIter_mem_closedBall
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {B : P → X →L[ℝ] P} {y : Y} {p_star p₀ : P}
    {C_L C_B : ℝ} (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, B p ∘L fderiv ℝ Ψ p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖B p‖ ≤ C_B)
    (hh : ‖p_star - p₀‖ * C_B * C_L / 2 < 1) (k : ℕ) :
    outerGaussNewtonIter F Ψ B y p₀ k ∈ Metric.closedBall p_star ‖p_star - p₀‖ :=
  (outerGaussNewton_iter_bounds hF hdiff hCL hy hball hLip hB_left hB_norm hh k).1

/-- Quadratic one-step error bound along the outer-inverse Gauss–Newton iterates:
`‖p_{k+1} - p_star‖ ≤ (C_B * C_L / 2) * ‖p_k - p_star‖ ^ 2`. -/
theorem norm_outerGaussNewtonIter_succ_sub_le
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {B : P → X →L[ℝ] P} {y : Y} {p_star p₀ : P}
    {C_L C_B : ℝ} (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, B p ∘L fderiv ℝ Ψ p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖B p‖ ≤ C_B)
    (hh : ‖p_star - p₀‖ * C_B * C_L / 2 < 1) (k : ℕ) :
    ‖outerGaussNewtonIter F Ψ B y p₀ (k + 1) - p_star‖ ≤
      (C_B * C_L / 2) * ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ^ 2 :=
  norm_outerGaussNewtonStep_sub_le hF hdiff (norm_nonneg _) hy hball hLip hB_left hB_norm
    (outerGaussNewtonIter_mem_closedBall hF hdiff hCL hy hball hLip hB_left hB_norm hh k)

/-- Linear contraction bound
`‖p_k - p_star‖ ≤ (‖p_star - p₀‖ * C_B * C_L / 2) ^ k * ‖p_star - p₀‖`. -/
theorem norm_outerGaussNewtonIter_sub_le_linear
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {B : P → X →L[ℝ] P} {y : Y} {p_star p₀ : P}
    {C_L C_B : ℝ} (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, B p ∘L fderiv ℝ Ψ p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖B p‖ ≤ C_B)
    (hh : ‖p_star - p₀‖ * C_B * C_L / 2 < 1) (k : ℕ) :
    ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ≤
      (‖p_star - p₀‖ * C_B * C_L / 2) ^ k * ‖p_star - p₀‖ :=
  (outerGaussNewton_iter_bounds hF hdiff hCL hy hball hLip hB_left hB_norm hh k).2.2

/-- Quadratic decay bound
`‖p_k - p_star‖ ≤ (‖p_star - p₀‖ * C_B * C_L / 2) ^ (2 ^ k - 1) * ‖p_star - p₀‖`. -/
theorem norm_outerGaussNewtonIter_sub_le_quadratic
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {B : P → X →L[ℝ] P} {y : Y} {p_star p₀ : P}
    {C_L C_B : ℝ} (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, B p ∘L fderiv ℝ Ψ p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖B p‖ ≤ C_B)
    (hh : ‖p_star - p₀‖ * C_B * C_L / 2 < 1) (k : ℕ) :
    ‖outerGaussNewtonIter F Ψ B y p₀ k - p_star‖ ≤
      (‖p_star - p₀‖ * C_B * C_L / 2) ^ (2 ^ k - 1) * ‖p_star - p₀‖ :=
  (outerGaussNewton_iter_bounds hF hdiff hCL hy hball hLip hB_left hB_norm hh k).2.1

/-- **Outer-Inverse Gauss–Newton Convergence Theorem**: for `N = F ∘ Ψ` with injective `F`,
Lipschitz `fderiv ℝ Ψ`, and a bounded left-inverse family `B` on `Metric.closedBall p_star ρ ⊆ D`,
if `ρ * C_B * C_L / 2 < 1`, then `outerGaussNewtonIter F Ψ B y p₀` converges to `p_star`. -/
theorem tendsto_outerGaussNewtonIter
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {B : P → X →L[ℝ] P} {y : Y} {p_star p₀ : P}
    {C_L C_B : ℝ} (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, B p ∘L fderiv ℝ Ψ p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖B p‖ ≤ C_B)
    (hh : ‖p_star - p₀‖ * C_B * C_L / 2 < 1) :
    Tendsto (outerGaussNewtonIter F Ψ B y p₀) atTop (𝓝 p_star) := by
  have hCB0 : 0 ≤ C_B :=
    (norm_nonneg (B p_star)).trans (hB_norm p_star (Metric.mem_closedBall_self (norm_nonneg _)))
  have hh0 : 0 ≤ ‖p_star - p₀‖ * C_B * C_L / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hCB0) hCL) (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ (‖p_star - p₀‖ * C_B * C_L / 2) ^ k * ‖p_star - p₀‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hh0 hh).mul_const ‖p_star - p₀‖
  exact tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ by
      rw [dist_eq_norm]
      exact norm_outerGaussNewtonIter_sub_le_linear hF hdiff hCL hy hball hLip hB_left
        hB_norm hh k) hlim

/-- Variant of `tendsto_outerGaussNewtonIter` phrased with an explicit derivative family `Ψ'`. -/
theorem tendsto_outerGaussNewtonIter_of_hasFDerivAt
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {Ψ' : P → P →L[ℝ] X}
    {D : Set P} (hderiv : ∀ p ∈ D, HasFDerivAt Ψ (Ψ' p) p)
    {B : P → X →L[ℝ] P} {y : Y} {p_star p₀ : P} {C_L C_B : ℝ} (hCL : 0 ≤ C_L)
    (hy : F (Ψ p_star) = y) (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖Ψ' p - Ψ' q‖ ≤ C_L * ‖p - q‖)
    (hB_left : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, B p ∘L Ψ' p = 1)
    (hB_norm : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖B p‖ ≤ C_B)
    (hh : ‖p_star - p₀‖ * C_B * C_L / 2 < 1) :
    Tendsto (outerGaussNewtonIter F Ψ B y p₀) atTop (𝓝 p_star) := by
  have hfd : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, fderiv ℝ Ψ p = Ψ' p :=
    fun p hp ↦ (hderiv p (hball hp)).fderiv
  refine tendsto_outerGaussNewtonIter hF (fun p hp ↦ (hderiv p hp).differentiableAt) hCL hy
    hball (fun p hp q hq ↦ ?_) (fun p hp ↦ ?_) hB_norm hh
  · rw [hfd p hp, hfd q hq]; exact hLip p hp q hq
  · rw [hfd p hp]; exact hB_left p hp

end OuterGaussNewton

/-! ### True Moore–Penrose Gauss–Newton Convergence for `N = F ∘ Ψ` -/

section MoorePenroseGaussNewton

variable {P X Y : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The **true Moore–Penrose Gauss–Newton step** `p - (fderiv ℝ N p).moorePenrose _ (N p - y)`
on finite-dimensional real Hilbert domain `P` and complete real Hilbert codomain `Y`. -/
@[expose]
noncomputable def moorePenroseGaussNewtonStep (N : P → Y) (y : Y) (p : P) : P :=
  p - (fderiv ℝ N p).moorePenrose (Submodule.isClosed_of_finiteDimensional _) (N p - y)

/-- Defining formula of `moorePenroseGaussNewtonStep`. -/
theorem moorePenroseGaussNewtonStep_def (N : P → Y) (y : Y) (p : P) :
    moorePenroseGaussNewtonStep N y p =
      p - (fderiv ℝ N p).moorePenrose (Submodule.isClosed_of_finiteDimensional _) (N p - y) := rfl

/-- Any exact solution `N p = y` is fixed by `moorePenroseGaussNewtonStep`. -/
theorem moorePenroseGaussNewtonStep_of_eq {N : P → Y} {y : Y} {p : P} (hp : N p = y) :
    moorePenroseGaussNewtonStep N y p = p := by
  simp [moorePenroseGaussNewtonStep_def, hp]

/-- The **true Moore–Penrose Gauss–Newton iterate sequence** starting from `p₀`. -/
@[expose]
noncomputable def moorePenroseGaussNewtonIter (N : P → Y) (y : Y) (p₀ : P) : ℕ → P
  | 0 => p₀
  | k + 1 => moorePenroseGaussNewtonStep N y (moorePenroseGaussNewtonIter N y p₀ k)

/-- Defining formula of `moorePenroseGaussNewtonIter` as iterated `moorePenroseGaussNewtonStep`. -/
theorem moorePenroseGaussNewtonIter_def (N : P → Y) (y : Y) (p₀ : P) (k : ℕ) :
    moorePenroseGaussNewtonIter N y p₀ k = (moorePenroseGaussNewtonStep N y)^[k] p₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg _ ih

@[simp, grind =]
theorem moorePenroseGaussNewtonIter_zero (N : P → Y) (y : Y) (p₀ : P) :
    moorePenroseGaussNewtonIter N y p₀ 0 = p₀ := rfl

@[simp, grind =]
theorem moorePenroseGaussNewtonIter_succ (N : P → Y) (y : Y) (p₀ : P) (k : ℕ) :
    moorePenroseGaussNewtonIter N y p₀ (k + 1) =
      moorePenroseGaussNewtonStep N y (moorePenroseGaussNewtonIter N y p₀ k) := rfl

/-- Starting at a solution `N p₀ = y` produces a constant Moore–Penrose Gauss–Newton sequence. -/
theorem moorePenroseGaussNewtonIter_of_eq {N : P → Y} {y : Y} {p₀ : P} (hp₀ : N p₀ = y) (k : ℕ) :
    moorePenroseGaussNewtonIter N y p₀ k = p₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [moorePenroseGaussNewtonIter_succ, ih, moorePenroseGaussNewtonStep_of_eq hp₀]

private lemma moorePenrose_comp_eq_id_of_injective (A : P →L[ℝ] Y) (hA : Function.Injective A) :
    A.moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L A = 1 := by
  rw [ContinuousLinearMap.moorePenrose_comp_eq_starProjection_ker_orthogonal]
  ext x
  rw [one_apply_eq_self]
  refine Submodule.starProjection_eq_self_iff.mpr fun y hy ↦ ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
  rw [hA (hy.trans (map_zero A).symm), inner_zero_left]

private lemma moorePenroseGaussNewtonStep_eq_outer
    (F : X →L[ℝ] Y) (hF : Function.Injective F) (Ψ : P → X)
    {y : Y} {p_star : P} (hy : F (Ψ p_star) = y) (p : P) :
    moorePenroseGaussNewtonStep (F ∘ Ψ) y p =
      outerGaussNewtonStep F Ψ
        (fun q ↦ (fderiv ℝ (F ∘ Ψ) q).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L F)
        y p := by
  rw [moorePenroseGaussNewtonStep_def, outerGaussNewtonStep_eq_of_injective hF Ψ _ hy p,
    ContinuousLinearMap.comp_apply, Function.comp_apply, ← hy, ← F.map_sub]

private lemma moorePenroseGaussNewtonIter_eq_outer
    (F : X →L[ℝ] Y) (hF : Function.Injective F) (Ψ : P → X)
    {y : Y} {p_star : P} (hy : F (Ψ p_star) = y) (p₀ : P) (k : ℕ) :
    moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀ k =
      outerGaussNewtonIter F Ψ
        (fun q ↦ (fderiv ℝ (F ∘ Ψ) q).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L F)
        y p₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [moorePenroseGaussNewtonIter_succ, outerGaussNewtonIter_succ, ih]
    exact moorePenroseGaussNewtonStep_eq_outer F hF Ψ hy _

private lemma moorePenrose_left_inverse_comp {F : X →L[ℝ] Y} (hF : Function.Injective F)
    {Ψ : P → X} {D : Set P} (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p)
    {S : Set P} (hSD : S ⊆ D) (hinj : ∀ p ∈ S, Function.Injective (fderiv ℝ Ψ p)) :
    ∀ p ∈ S,
      ((fderiv ℝ (F ∘ Ψ) p).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L F) ∘L
        fderiv ℝ Ψ p = 1 := fun p hp ↦ by
  have hcomp : fderiv ℝ (F ∘ Ψ) p = F.comp (fderiv ℝ Ψ p) :=
    (F.hasFDerivAt.comp p (hdiff p (hSD hp)).hasFDerivAt).fderiv
  rw [ContinuousLinearMap.comp_assoc, ← hcomp]
  exact moorePenrose_comp_eq_id_of_injective (fderiv ℝ (F ∘ Ψ) p)
    (by rw [hcomp]; exact hF.comp (hinj p hp))

/-- Ball invariance for the true Moore–Penrose Gauss–Newton iterates on `N = F ∘ Ψ`. -/
theorem moorePenroseGaussNewtonIter_mem_closedBall
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {y : Y} {p_star p₀ : P} {C_L C_mp : ℝ}
    (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hinj : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, Function.Injective (fderiv ℝ Ψ p))
    (hmp : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ‖(fderiv ℝ (F ∘ Ψ) p).moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖ ≤ C_mp)
    (hh : ‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2 < 1) (k : ℕ) :
    moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀ k ∈ Metric.closedBall p_star ‖p_star - p₀‖ := by
  rw [moorePenroseGaussNewtonIter_eq_outer F hF Ψ hy p₀ k]
  exact outerGaussNewtonIter_mem_closedBall hF hdiff hCL hy hball hLip
    (moorePenrose_left_inverse_comp hF hdiff hball hinj)
    (fun p hp ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmp p hp) (norm_nonneg F)))
    (by simpa [mul_assoc] using hh) k

/-- Quadratic one-step error bound along the true Moore–Penrose Gauss–Newton iterates:
`‖p_{k+1} - p_star‖ ≤ (C_mp * ‖F‖ * C_L / 2) * ‖p_k - p_star‖ ^ 2`. -/
theorem norm_moorePenroseGaussNewtonIter_succ_sub_le
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {y : Y} {p_star p₀ : P} {C_L C_mp : ℝ}
    (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hinj : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, Function.Injective (fderiv ℝ Ψ p))
    (hmp : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ‖(fderiv ℝ (F ∘ Ψ) p).moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖ ≤ C_mp)
    (hh : ‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2 < 1) (k : ℕ) :
    ‖moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀ (k + 1) - p_star‖ ≤
      (C_mp * ‖F‖ * C_L / 2) * ‖moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀ k - p_star‖ ^ 2 := by
  simp_rw [moorePenroseGaussNewtonIter_eq_outer F hF Ψ hy p₀]
  simpa [mul_assoc] using norm_outerGaussNewtonIter_succ_sub_le hF hdiff hCL hy hball hLip
    (moorePenrose_left_inverse_comp hF hdiff hball hinj)
    (fun p hp ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmp p hp) (norm_nonneg F)))
    (by simpa [mul_assoc] using hh) k

/-- Linear contraction bound for the true Moore–Penrose Gauss–Newton iterates. -/
theorem norm_moorePenroseGaussNewtonIter_sub_le_linear
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {y : Y} {p_star p₀ : P} {C_L C_mp : ℝ}
    (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hinj : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, Function.Injective (fderiv ℝ Ψ p))
    (hmp : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ‖(fderiv ℝ (F ∘ Ψ) p).moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖ ≤ C_mp)
    (hh : ‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2 < 1) (k : ℕ) :
    ‖moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀ k - p_star‖ ≤
      (‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2) ^ k * ‖p_star - p₀‖ := by
  rw [moorePenroseGaussNewtonIter_eq_outer F hF Ψ hy p₀ k]
  simpa [mul_assoc] using norm_outerGaussNewtonIter_sub_le_linear hF hdiff hCL hy hball hLip
    (moorePenrose_left_inverse_comp hF hdiff hball hinj)
    (fun p hp ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmp p hp) (norm_nonneg F)))
    (by simpa [mul_assoc] using hh) k

/-- Quadratic decay bound `‖p_k - p_star‖ ≤ (ρ * C_mp * ‖F‖ * C_L / 2) ^ (2 ^ k - 1) * ρ`. -/
theorem norm_moorePenroseGaussNewtonIter_sub_le_quadratic
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {y : Y} {p_star p₀ : P} {C_L C_mp : ℝ}
    (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hinj : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, Function.Injective (fderiv ℝ Ψ p))
    (hmp : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ‖(fderiv ℝ (F ∘ Ψ) p).moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖ ≤ C_mp)
    (hh : ‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2 < 1) (k : ℕ) :
    ‖moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀ k - p_star‖ ≤
      (‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2) ^ (2 ^ k - 1) * ‖p_star - p₀‖ := by
  rw [moorePenroseGaussNewtonIter_eq_outer F hF Ψ hy p₀ k]
  simpa [mul_assoc] using norm_outerGaussNewtonIter_sub_le_quadratic hF hdiff hCL hy hball hLip
    (moorePenrose_left_inverse_comp hF hdiff hball hinj)
    (fun p hp ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmp p hp) (norm_nonneg F)))
    (by simpa [mul_assoc] using hh) k

/-- **True Moore–Penrose Gauss–Newton Convergence Theorem**: for complete real Hilbert spaces
`P, Y` with `[FiniteDimensional ℝ P]`, `N = F ∘ Ψ` with `F` injective and `fderiv ℝ Ψ`
`C_L`-Lipschitz and injective on `Metric.closedBall p_star ρ ⊆ D`, and
`‖(fderiv ℝ (F ∘ Ψ) p).moorePenrose _‖ ≤ C_mp` on `Metric.closedBall p_star ρ` with
`ρ * C_mp * ‖F‖ * C_L / 2 < 1`, `moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀` converges quadratically
to `p_star`. -/
theorem tendsto_moorePenroseGaussNewtonIter
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {D : Set P}
    (hdiff : ∀ p ∈ D, DifferentiableAt ℝ Ψ p) {y : Y} {p_star p₀ : P} {C_L C_mp : ℝ}
    (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ ≤ C_L * ‖p - q‖)
    (hinj : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, Function.Injective (fderiv ℝ Ψ p))
    (hmp : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ‖(fderiv ℝ (F ∘ Ψ) p).moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖ ≤ C_mp)
    (hh : ‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2 < 1) :
    Tendsto (moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀) atTop (𝓝 p_star) := by
  have heq : moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀ =
      outerGaussNewtonIter F Ψ
        (fun q ↦ (fderiv ℝ (F ∘ Ψ) q).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ∘L F)
        y p₀ := funext (moorePenroseGaussNewtonIter_eq_outer F hF Ψ hy p₀)
  rw [heq]
  exact tendsto_outerGaussNewtonIter hF hdiff hCL hy hball hLip
    (moorePenrose_left_inverse_comp hF hdiff hball hinj)
    (fun p hp ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmp p hp) (norm_nonneg F)))
    (by simpa [mul_assoc] using hh)

/-- Variant of `tendsto_moorePenroseGaussNewtonIter` phrased with an explicit derivative family
`Ψ'`. -/
theorem tendsto_moorePenroseGaussNewtonIter_of_hasFDerivAt
    {F : X →L[ℝ] Y} (hF : Function.Injective F) {Ψ : P → X} {Ψ' : P → P →L[ℝ] X}
    {D : Set P} (hderiv : ∀ p ∈ D, HasFDerivAt Ψ (Ψ' p) p)
    {y : Y} {p_star p₀ : P} {C_L C_mp : ℝ} (hCL : 0 ≤ C_L) (hy : F (Ψ p_star) = y)
    (hball : Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D)
    (hLip : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ∀ q ∈ Metric.closedBall p_star ‖p_star - p₀‖, ‖Ψ' p - Ψ' q‖ ≤ C_L * ‖p - q‖)
    (hinj : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, Function.Injective (Ψ' p))
    (hmp : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      ‖(F.comp (Ψ' p)).moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖ ≤ C_mp)
    (hh : ‖p_star - p₀‖ * C_mp * ‖F‖ * C_L / 2 < 1) :
    Tendsto (moorePenroseGaussNewtonIter (F ∘ Ψ) y p₀) atTop (𝓝 p_star) := by
  have hfd : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖, fderiv ℝ Ψ p = Ψ' p :=
    fun p hp ↦ (hderiv p (hball hp)).fderiv
  have hfdN : ∀ p ∈ Metric.closedBall p_star ‖p_star - p₀‖,
      fderiv ℝ (F ∘ Ψ) p = F.comp (Ψ' p) := fun p hp ↦
    (F.hasFDerivAt.comp p (hderiv p (hball hp))).fderiv
  refine tendsto_moorePenroseGaussNewtonIter hF (fun p hp ↦ (hderiv p hp).differentiableAt) hCL
    hy hball (fun p hp q hq ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hh
  · rw [hfd p hp, hfd q hq]; exact hLip p hp q hq
  · rw [hfd p hp]; exact hinj p hp
  · simp_rw [hfdN p hp]; exact hmp p hp

end MoorePenroseGaussNewton

/-! ### Positive Witnesses and Sharpness Counterexample -/

section Witnesses

private noncomputable def witnessPsi (p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p else p ^ 2 / 4)

private lemma witnessPsi_apply (p : ℝ) (i : Fin 2) :
    witnessPsi p i = if i = 0 then p else p ^ 2 / 4 := rfl

private noncomputable def witnessPsiDeriv (p : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.toSpanSingleton ℝ
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else p / 2))

private lemma witnessPsiDeriv_apply (p v : ℝ) (i : Fin 2) :
    witnessPsiDeriv p v i = v * (if i = 0 then (1 : ℝ) else p / 2) := rfl

private lemma hasFDerivAt_witnessPsi (p : ℝ) : HasFDerivAt witnessPsi (witnessPsiDeriv p) p := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hpi : HasFDerivAt (fun t : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then t else t ^ 2 / 4)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (if i = 0 then (1 : ℝ) else p / 2)) p := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · have hd0 : HasDerivAt (fun t : ℝ ↦ t) 1 p := hasDerivAt_id p
      simpa using hd0.hasFDerivAt
    · have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (p / 2) p := by
        convert (hasDerivAt_pow 2 p).div_const 4 using 1; simp; ring
      simpa using hd.hasFDerivAt
  have heq : (e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (if i = 0 then (1 : ℝ) else p / 2)) =
      witnessPsiDeriv p := by
    ext i
    dsimp [e]
    rw [PiLp.continuousLinearEquiv_symm_apply]
    fin_cases i <;> simp [witnessPsiDeriv_apply]
  rw [← heq]
  exact (e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp p hpi

private noncomputable def witnessF :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else x 1)
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i
        · dsimp; ring
        · dsimp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add] }

private lemma witnessF_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    witnessF x i = if i = 0 then x 0 + x 1 else x 1 := rfl

private lemma injective_witnessF : Function.Injective witnessF := by
  intro x y hxy
  have h0 : witnessF x 0 = witnessF y 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
  have h1 : witnessF x 1 = witnessF y 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
  simp only [witnessF_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one] at h0 h1
  ext i; fin_cases i <;> dsimp <;> linarith

private lemma opNorm_witnessF_le_two : ‖witnessF‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq : ‖witnessF x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mul_pow]
    change witnessF x 0 ^ 2 + witnessF x 1 ^ 2 ≤ 2 ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
    simp only [witnessF_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  nlinarith [norm_nonneg (witnessF x), norm_nonneg x]

private lemma witnessPsiDeriv_lip (p q : ℝ) :
    ‖witnessPsiDeriv p - witnessPsiDeriv q‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsq : ‖(witnessPsiDeriv p - witnessPsiDeriv q) v‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖p - q‖ * ‖v‖) ^ 2 := by
    simp only [sub_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs, mul_pow]
    change (witnessPsiDeriv p v 0 - witnessPsiDeriv q v 0) ^ 2 +
        (witnessPsiDeriv p v 1 - witnessPsiDeriv q v 1) ^ 2 ≤ (1 / 2) ^ 2 * (p - q) ^ 2 * v ^ 2
    simp only [witnessPsiDeriv_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one]
    linarith [show (v * 1 - v * 1) ^ 2 + (v * (p / 2) - v * (q / 2)) ^ 2 =
      (1 / 2 : ℝ) ^ 2 * (p - q) ^ 2 * v ^ 2 by ring]
  nlinarith [norm_nonneg ((witnessPsiDeriv p - witnessPsiDeriv q) v),
    mul_nonneg (norm_nonneg (p - q)) (norm_nonneg v)]

private lemma injective_witnessPsiDeriv (p : ℝ) : Function.Injective (witnessPsiDeriv p) := by
  intro v w hvw
  simpa [witnessPsiDeriv_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hvw

private noncomputable def witnessProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma witnessProj0_apply (x : EuclideanSpace ℝ (Fin 2)) : witnessProj0 x = x 0 := rfl

private lemma witnessProj0_opNorm_le : ‖witnessProj0‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖witnessProj0 x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_mul]
    change x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2
    linarith [sq_nonneg (x 1)]
  nlinarith [norm_nonneg (witnessProj0 x), norm_nonneg x]

private lemma moorePenrose_toSpanSingleton_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {w : H} (hw : w ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ w).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) =
      (‖w‖ ^ 2)⁻¹ • (innerSL ℝ w : H →L[ℝ] ℝ) := by
  let A : ℝ →L[ℝ] H := ContinuousLinearMap.toSpanSingleton ℝ w
  let B : H →L[ℝ] ℝ := (‖w‖ ^ 2)⁻¹ • (innerSL ℝ w : H →L[ℝ] ℝ)
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hBA : B ∘L A = 1 := by
    ext
    change (‖w‖ ^ 2)⁻¹ * ⟪w, (1 : ℝ) • w⟫_ℝ = 1
    rw [one_smul, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hw2]
  have hmp : LinearMap.IsMoorePenroseInverse (A : ℝ →ₗ[ℝ] H) (B : H →ₗ[ℝ] ℝ) :=
    { comp_comp_self := LinearMap.ext fun v ↦ by
        have hv : B (A v) = v := DFunLike.congr_fun hBA v
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hv]
      comp_comp_self' := LinearMap.ext fun z ↦ by
        have hz : B (A (B z)) = B z := DFunLike.congr_fun hBA (B z)
        simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using hz
      isSymmetric_comp := fun x y ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, B, A, smul_apply,
          innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm x w]; ring
      isSymmetric_comp' := fun x y ↦ by
        have hx : B (A x) = x := DFunLike.congr_fun hBA x
        have hy : B (A y) = y := DFunLike.congr_fun hBA y
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hx, hy] }
  exact ((A.eq_moorePenrose_iff_isMoorePenroseInverse _ B).mp hmp).symm

/-- **Positive outer-inverse Gauss–Newton witness** on `ℝ → EuclideanSpace ℝ (Fin 2)` with
`Ψ(p) = (p, p ^ 2 / 4)`, `F(x₀, x₁) = (x₀ + x₁, x₁)`, and `B(p)(x₀, x₁) = x₀`. -/
private theorem exists_outerGaussNewton_finTwo_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (B : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      Function.Injective F ∧ F (Ψ 0) = 0 ∧ (∀ p : ℝ, B p ∘L fderiv ℝ Ψ p = 1) ∧
        Tendsto (outerGaussNewtonIter F Ψ B 0 (1 / 2)) atTop (𝓝 0) := by
  refine ⟨witnessF, witnessPsi, fun _ ↦ witnessProj0, injective_witnessF, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [witnessF_apply, witnessPsi_apply]
  · intro p
    rw [(hasFDerivAt_witnessPsi p).fderiv]
    ext
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, witnessProj0_apply,
      witnessPsiDeriv_apply]
    norm_num
  · refine tendsto_outerGaussNewtonIter_of_hasFDerivAt injective_witnessF
      (fun p _ ↦ hasFDerivAt_witnessPsi p) (by norm_num)
      (by ext i; fin_cases i <;> simp [witnessF_apply, witnessPsi_apply]) (Set.subset_univ _)
      (fun p _ q _ ↦ witnessPsiDeriv_lip p q) (fun p _ ↦ ?_) (fun _ _ ↦ witnessProj0_opNorm_le)
      (by norm_num)
    ext
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, witnessProj0_apply,
      witnessPsiDeriv_apply]
    norm_num

/-- **Positive true Moore–Penrose Gauss–Newton witness** on `ℝ → EuclideanSpace ℝ (Fin 2)` with
`Ψ(p) = (p, p ^ 2 / 4)` and `F(x₀, x₁) = (x₀ + x₁, x₁)`: the first iterate satisfies
`p₁ = 3 / 52 ≠ 0` and `p_k → 0` quadratically. -/
private theorem exists_moorePenroseGaussNewton_finTwo_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ψ : ℝ → EuclideanSpace ℝ (Fin 2)),
      Function.Injective F ∧ F (Ψ 0) = 0 ∧
        moorePenroseGaussNewtonIter (F ∘ Ψ) 0 (1 / 2) 1 = 3 / 52 ∧
        (∀ k : ℕ, ‖moorePenroseGaussNewtonIter (F ∘ Ψ) 0 (1 / 2) (k + 1) - 0‖ ≤
          ‖moorePenroseGaussNewtonIter (F ∘ Ψ) 0 (1 / 2) k - 0‖ ^ 2) ∧
        Tendsto (moorePenroseGaussNewtonIter (F ∘ Ψ) 0 (1 / 2)) atTop (𝓝 0) := by
  have hy0 : witnessF (witnessPsi 0) = 0 := by
    ext i; fin_cases i <;> simp [witnessF_apply, witnessPsi_apply]
  let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 + p / 2 else p / 2)
  have hw_sq : ∀ p : ℝ, ‖w p‖ ^ 2 = (1 + p / 2) ^ 2 + (p / 2) ^ 2 := fun p ↦ by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change w p 0 ^ 2 + w p 1 ^ 2 = (1 + p / 2) ^ 2 + (p / 2) ^ 2
    simp [w]
  have hw_norm_ge : ∀ p : ℝ, (1 / 2 : ℝ) ≤ ‖w p‖ := fun p ↦ by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖w p‖ ^ 2 := by rw [hw_sq p]; nlinarith [sq_nonneg (p + 1)]
    nlinarith [norm_nonneg (w p)]
  have hw_ne : ∀ p : ℝ, w p ≠ 0 := fun p h0 ↦ by
    have := hw_norm_ge p; rw [h0, norm_zero] at this; norm_num at this
  have hcomp_eq : ∀ p : ℝ, witnessF.comp (witnessPsiDeriv p) =
      ContinuousLinearMap.toSpanSingleton ℝ (w p) := fun p ↦ by
    ext i; fin_cases i <;> simp [witnessF_apply, witnessPsiDeriv_apply, w]
  have hmp_norm : ∀ p : ℝ, ‖(witnessF.comp (witnessPsiDeriv p)).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _)‖ ≤ 2 := fun p ↦ by
    rw [hcomp_eq p, moorePenrose_toSpanSingleton_eq (hw_ne p)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (sq_nonneg ‖w p‖)]
    have hpos : 0 < ‖w p‖ := lt_of_lt_of_le (by norm_num) (hw_norm_ge p)
    calc (‖w p‖ ^ 2)⁻¹ * |⟪w p, z⟫_ℝ|
        ≤ (‖w p‖ ^ 2)⁻¹ * (‖w p‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr (sq_nonneg _))
      _ = ‖w p‖⁻¹ * ‖z‖ := by field_simp [hpos.ne']
      _ ≤ 2 * ‖z‖ := mul_le_mul_of_nonneg_right
          ((inv_le_iff_one_le_mul₀ hpos).mpr (by linarith [hw_norm_ge p])) (norm_nonneg z)
  have hh_lt : ‖(0 : ℝ) - 1 / 2‖ * (2 : ℝ) * ‖witnessF‖ * (1 / 2) / 2 < 1 := by
    have := opNorm_witnessF_le_two
    rw [show ‖(0 : ℝ) - 1 / 2‖ = 1 / 2 by norm_num]; linarith
  have hp1 : moorePenroseGaussNewtonIter (witnessF ∘ witnessPsi) 0 (1 / 2) 1 = 3 / 52 := by
    rw [moorePenroseGaussNewtonIter_succ, moorePenroseGaussNewtonIter_zero,
      moorePenroseGaussNewtonStep_def,
      (witnessF.hasFDerivAt.comp (1 / 2 : ℝ) (hasFDerivAt_witnessPsi (1 / 2))).fderiv, hcomp_eq,
      moorePenrose_toSpanSingleton_eq (hw_ne (1 / 2))]
    have hval : ‖w (1 / 2)‖ ^ 2 = 26 / 16 := by
      rw [hw_sq (1 / 2)]; norm_num
    have hin : ⟪w (1 / 2), witnessF (witnessPsi (1 / 2))⟫_ℝ = 23 / 32 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two]
      change witnessF (witnessPsi (1 / 2)) 0 * w (1 / 2) 0 +
          witnessF (witnessPsi (1 / 2)) 1 * w (1 / 2) 1 = 23 / 32
      simp only [witnessF_apply, witnessPsi_apply, w, Fin.isValue, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      norm_num
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, sub_zero, hval,
      hin]
    norm_num
  have hconv := tendsto_moorePenroseGaussNewtonIter_of_hasFDerivAt injective_witnessF
    (fun p _ ↦ hasFDerivAt_witnessPsi p) (by norm_num) hy0 (Set.subset_univ _)
    (fun p _ q _ ↦ witnessPsiDeriv_lip p q) (fun p _ ↦ injective_witnessPsiDeriv p)
    (fun p _ ↦ hmp_norm p) hh_lt
  have hquad : ∀ k : ℕ,
      ‖moorePenroseGaussNewtonIter (witnessF ∘ witnessPsi) 0 (1 / 2) (k + 1) - 0‖ ≤
        ‖moorePenroseGaussNewtonIter (witnessF ∘ witnessPsi) 0 (1 / 2) k - 0‖ ^ 2 := by
    intro k
    have hq := norm_moorePenroseGaussNewtonIter_succ_sub_le injective_witnessF
      (fun p _ ↦ (hasFDerivAt_witnessPsi p).differentiableAt) (by norm_num) hy0 (Set.subset_univ _)
      (fun p _ q _ ↦ by
        rw [(hasFDerivAt_witnessPsi p).fderiv, (hasFDerivAt_witnessPsi q).fderiv]
        exact witnessPsiDeriv_lip p q)
      (fun p _ ↦ by rw [(hasFDerivAt_witnessPsi p).fderiv]; exact injective_witnessPsiDeriv p)
      (fun p _ ↦ by
        rw [(witnessF.hasFDerivAt.comp p (hasFDerivAt_witnessPsi p)).fderiv]; exact hmp_norm p)
      hh_lt k
    have hcoeff : (2 : ℝ) * ‖witnessF‖ * (1 / 2) / 2 ≤ 1 := by
      have := opNorm_witnessF_le_two; linarith
    exact hq.trans (by simpa using mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
  exact ⟨witnessF, witnessPsi, injective_witnessF, hy0, hp1, hquad, hconv⟩

private noncomputable def sharpnessN (x : ℝ) : ℝ := (x - 1) + (x - 1) ^ 2 / 8

private lemma hasDerivAt_sharpnessN (x : ℝ) :
    HasDerivAt sharpnessN (1 + (x - 1) / 4) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 8) ((x - 1) / 4) x := by
    convert ((h1.pow 2).div_const 8) using 1; ring
  exact h1.add h2

private lemma hasMysovskii_sharpnessN :
    HasMysovskiiConditionOn (Set.Ioo (-11 / 10 : ℝ) (11 / 10)) sharpnessN (10 / 19) := by
  let D : Set ℝ := Set.Ioo (-11 / 10 : ℝ) (11 / 10)
  let N' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (1 + (x - 1) / 4) • ContinuousLinearMap.id ℝ ℝ
  have hderiv : ∀ x ∈ D, HasFDerivAt sharpnessN (N' x) x := fun x _ ↦ by
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (1 + (x - 1) / 4) = N' x := by
      ext; simp [N']
    rw [← heq]
    exact (hasDerivAt_sharpnessN x).hasFDerivAt
  have hN'_cont : Continuous N' :=
    (continuous_const.add ((continuous_id.sub continuous_const).div_const 4)).smul continuous_const
  have hlb : ∀ x ∈ D, (19 / 40 : ℝ) < 1 + (x - 1) / 4 := fun x hx ↦ by linarith [hx.1]
  refine HasMysovskiiConditionOn.of_hasFDerivAt (convex_Ioo _ _) (by norm_num) hderiv
    hN'_cont.continuousOn (fun x hx ↦ ?_) (fun p _ q hq s hs ↦ ?_)
  · rw [ContinuousLinearMap.isInvertible_smul_iff (by linarith [hlb x hx])]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℝ)
  · have hq_pos : 0 < 1 + (q - 1) / 4 := by linarith [hlb q hq]
    have hs0 : 0 ≤ s := hs.1
    have hq_inv : (N' q).inverse = (1 + (q - 1) / 4)⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
      rw [ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id]
    have hval : (N' q).inverse ((N' (p + s • (q - p)) - N' p) (q - p)) =
        (1 + (q - 1) / 4)⁻¹ * (s * (q - p) ^ 2 / 4) := by
      rw [hq_inv]
      simp only [N', smul_apply, sub_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hval, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hq_pos,
      abs_of_nonneg (by positivity)]
    have hinv_le : (1 + (q - 1) / 4)⁻¹ ≤ 40 / 19 :=
      (inv_le_comm₀ hq_pos (by norm_num)).mpr (by linarith [hlb q hq])
    calc (1 + (q - 1) / 4)⁻¹ * (s * (q - p) ^ 2 / 4)
        ≤ (40 / 19) * (s * (q - p) ^ 2 / 4) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = s * (10 / 19) * ‖p - q‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; ring

/-- **Positive scalar Newton–Mysovskii witness**: `N(x) = (x - 1) + (x - 1)^2 / 8` satisfies
`HasMysovskiiConditionOn` on `(-1.1, 1.1)` with `C_N = 10 / 19`, and starting at `p₀ = 19 / 20`
converges quadratically to `p_star = 1`. -/
private theorem exists_mysovskii_convergence_real_witness :
    ∃ (D : Set ℝ) (N : ℝ → ℝ) (C_N : ℝ),
      HasMysovskiiConditionOn D N C_N ∧ N 1 = 0 ∧
        Metric.closedBall (1 : ℝ) ‖(1 : ℝ) - 19 / 20‖ ⊆ D ∧
        ‖(1 : ℝ) - 19 / 20‖ * C_N / 2 < 1 ∧
        Tendsto (mysovskiiNewtonIter N 0 (19 / 20)) atTop (𝓝 1) := by
  have hsub : Metric.closedBall (1 : ℝ) ‖(1 : ℝ) - 19 / 20‖ ⊆
      Set.Ioo (-11 / 10 : ℝ) (11 / 10) := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, show ‖(1 : ℝ) - 19 / 20‖ = 1 / 20 by norm_num] at hx
    rcases abs_le.mp hx with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
  have hN1 : sharpnessN 1 = 0 := by simp [sharpnessN]
  have hh : ‖(1 : ℝ) - 19 / 20‖ * (10 / 19 : ℝ) / 2 < 1 := by norm_num
  exact ⟨Set.Ioo (-11 / 10 : ℝ) (11 / 10), sharpnessN, 10 / 19, hasMysovskii_sharpnessN, hN1,
    hsub, hh, tendsto_mysovskiiNewtonIter hasMysovskii_sharpnessN hN1 hsub hh⟩

/-- **Sharpness counterexample for ball centering**: on `D = (-1.1, 1.1)` with
`N(x) = (x - 1) + (x - 1)^2 / 8`, `p₀ = 0`, `p_star = 1`, `y = 0`, and `ρ = ‖p_star - p₀‖ = 1`,
every Mysovskii hypothesis holds except `closedBall p_star ρ ⊆ D`, which is replaced by
`closedBall p₀ ρ ⊆ D`; yet `p₁ = 7 / 6` leaves both `closedBall p₀ ρ` and `D`. -/
theorem exists_mysovskii_closedBall_init_leaves_domain :
    ∃ (D : Set ℝ) (N : ℝ → ℝ) (C_N p_star p₀ : ℝ),
      HasMysovskiiConditionOn D N C_N ∧ p_star ∈ D ∧ N p_star = 0 ∧ p₀ ∈ D ∧
        ‖p_star - p₀‖ = 1 ∧ ‖p_star - p₀‖ * C_N / 2 < 1 ∧
        Metric.closedBall p₀ ‖p_star - p₀‖ ⊆ D ∧
        ¬ Metric.closedBall p_star ‖p_star - p₀‖ ⊆ D ∧
        mysovskiiNewtonIter N 0 p₀ 1 = 7 / 6 ∧
        mysovskiiNewtonIter N 0 p₀ 1 ∉ Metric.closedBall p₀ ‖p_star - p₀‖ ∧
        mysovskiiNewtonIter N 0 p₀ 1 ∉ D := by
  let D : Set ℝ := Set.Ioo (-11 / 10 : ℝ) (11 / 10)
  have hsub0 : Metric.closedBall (0 : ℝ) ‖(1 : ℝ) - 0‖ ⊆ D := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, show ‖(1 : ℝ) - 0‖ = 1 by norm_num] at hx
    rcases abs_le.mp hx with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
  have hnsub : ¬ Metric.closedBall (1 : ℝ) ‖(1 : ℝ) - 0‖ ⊆ D := fun h ↦ by
    have hmem : (3 / 2 : ℝ) ∈ Metric.closedBall (1 : ℝ) ‖(1 : ℝ) - 0‖ := by
      rw [Metric.mem_closedBall, Real.dist_eq]; norm_num
    have := (h hmem).2; norm_num at this
  have hp1 : mysovskiiNewtonIter sharpnessN 0 0 1 = 7 / 6 := by
    rw [mysovskiiNewtonIter_succ, mysovskiiNewtonIter_zero, mysovskiiNewtonStep_def]
    have hd : HasDerivAt (fun z : ℝ ↦ sharpnessN z - 0) (3 / 4 : ℝ) 0 := by
      convert (hasDerivAt_sharpnessN 0).sub_const 0 using 1; norm_num
    rw [PaperLib.Optimization.HasDerivAt.newtonStep_eq hd]; norm_num [sharpnessN]
  refine ⟨D, sharpnessN, 10 / 19, 1, 0, hasMysovskii_sharpnessN, ⟨by norm_num, by norm_num⟩,
    by simp [sharpnessN], ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hsub0, hnsub, hp1,
    ?_, ?_⟩
  · rw [hp1, Metric.mem_closedBall, Real.dist_eq]; norm_num
  · rw [hp1]; intro hmem; linarith [hmem.2]

end Witnesses
end PaperLib.Optimization
