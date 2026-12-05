/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Holder.Interpolation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.Absorption

/-!
# Euclidean `C^{2,α} → C^∞` Schauder Regularity Bootstrap

Local Hölder spaces `PaperLib.Analysis.PDE.Schauder.IsLocalCkAlpha` on open subsets
`U ⊆ EuclideanSpace ℝ (Fin (m + 1))`, uniform difference-quotient Schauder compactness
`PaperLib.Analysis.PDE.Schauder.exists_holderOnWith_iteratedFDeriv_two_fderiv_single_of_diffQuot`,
and the linear higher-order Schauder bootstrap
`PaperLib.Analysis.PDE.Schauder.isLocalCkAlpha_add_two_of_linear_pde`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, Berlin, 2001. doi:10.1007/978-3-642-61798-0
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ContDiff BoundedContinuousFunction

namespace PaperLib.Analysis.PDE.Schauder

section LocalCkAlpha

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private noncomputable abbrev eVec (p : Fin (m + 1)) : E :=
  EuclideanSpace.single p (1 : ℝ)

/-- `f` is locally `C^{k,α}` on `U ⊆ ℝ^{m+1}`: `ContDiffOn ℝ k f U` and `iteratedFDeriv ℝ k f`
is `α`-Hölder on some closed ball around every point of `U`. -/
@[expose]
def IsLocalCkAlpha (k : ℕ) (α : ℝ≥0) (f : E → ℝ) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
  ∀ x₀ ∈ U, ∃ r > 0, Metric.closedBall x₀ r ⊆ U ∧
    ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ k f) (Metric.closedBall x₀ r)

private theorem norm_eVec (p : Fin (m + 1)) : ‖eVec p‖ = 1 := by
  have h := PiLp.norm_single (2 : ENNReal) (fun _ : Fin (m + 1) ↦ ℝ) p (1 : ℝ)
  simpa only [norm_one] using h

private theorem compContinuousMultilinearMap_sub {F G : Type*} {k : ℕ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (A B : E [×k]→L[ℝ] F) :
    L.compContinuousMultilinearMap (A - B) =
      L.compContinuousMultilinearMap A - L.compContinuousMultilinearMap B := by
  ext v; simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]

private theorem dist_iteratedFDeriv_zero {u : E → ℝ} (y z : E) :
    dist (iteratedFDeriv ℝ 0 u y) (iteratedFDeriv ℝ 0 u z) = dist (u y) (u z) := by
  rw [dist_eq_norm, dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

private theorem dist_iteratedFDeriv_one {u : E → ℝ} (y z : E) :
    dist (iteratedFDeriv ℝ 1 u y) (iteratedFDeriv ℝ 1 u z) =
      dist (fderiv ℝ u y) (fderiv ℝ u z) := by
  rw [dist_eq_norm, dist_eq_norm, iteratedFDeriv_succ_eq_comp_right,
    iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, Function.comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map]

private theorem abs_fderiv_fderiv_single_le (u : E → ℝ) (x : E) (i j : Fin (m + 1)) :
    |fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j)| ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j)‖
      ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖eVec i‖ * ‖eVec j‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by rw [norm_eVec, norm_eVec, mul_one, mul_one]

private theorem dist_fderiv_fderiv_single_le (u : E → ℝ) (x y : E) (i j : Fin (m + 1)) :
    dist (fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j)) (fderiv ℝ (fderiv ℝ u) y (eVec i) (eVec j)) ≤
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) := by
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  calc ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (eVec i) (eVec j)‖
      ≤ ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * ‖eVec i‖ * ‖eVec j‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) := by
        rw [norm_eVec, norm_eVec, mul_one, mul_one, TauCeti.norm_fderiv_fderiv_sub, dist_eq_norm]

private theorem holderOnWith_mul {X : Type*} [PseudoMetricSpace X] {α Hf Hg Mf Mg : ℝ≥0}
    {f g : X → ℝ} {s : Set X} (hf : HolderOnWith Hf α f s) (hg : HolderOnWith Hg α g s)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg) :
    HolderOnWith (Hf * Mg + Mf * Hg) α (fun x ↦ f x * g x) s := by
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_; rw [Real.dist_eq]
  calc |f y * g y - f z * g z| = |(f y - f z) * g z + f y * (g y - g z)| := by ring_nf
    _ ≤ dist (f y) (f z) * |g z| + |f y| * dist (g y) (g z) := by
        refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, Real.dist_eq, Real.dist_eq]
    _ ≤ (Hf * dist y z ^ (α : ℝ)) * Mg + Mf * (Hg * dist y z ^ (α : ℝ)) :=
        add_le_add (mul_le_mul (hf.dist_le hy hz) (hMg z hz) (abs_nonneg _) (by positivity))
          (mul_le_mul (hMf y hy) (hg.dist_le hy hz) (abs_nonneg _) Mf.coe_nonneg)
    _ = ((Hf * Mg + Mf * Hg : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by push_cast; ring

/-- Shrink the open domain of `IsLocalCkAlpha`. -/
theorem IsLocalCkAlpha.mono {k : ℕ} {α : ℝ≥0} {f : E → ℝ} {U V : Set E}
    (hf : IsLocalCkAlpha k α f U) (hV : IsOpen V) (hVU : V ⊆ U) : IsLocalCkAlpha k α f V := by
  refine ⟨hf.1.mono hVU, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r₁, hr₁, _, H, hH⟩ := hf.2 x₀ (hVU hx₀)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hV x₀ hx₀
  exact ⟨min r₁ (r₂ / 2), lt_min hr₁ (half_pos hr₂),
    (closedBall_subset_closedBall (min_le_right _ _)).trans
      ((closedBall_subset_ball (half_lt_self hr₂)).trans hball₂),
    H, hH.mono (closedBall_subset_closedBall (min_le_left _ _))⟩

/-- `IsLocalCkAlpha` is invariant under equality on an open set `U`. -/
theorem IsLocalCkAlpha.congr {k : ℕ} {α : ℝ≥0} {f g : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha k α f U) (hU : IsOpen U) (hfg : EqOn f g U) :
    IsLocalCkAlpha k α g U := by
  have heq (y : E) (hy : y ∈ U) : iteratedFDeriv ℝ k f y = iteratedFDeriv ℝ k g y := by
    have hev : f =ᶠ[𝓝 y] g := Filter.eventually_of_mem (hU.mem_nhds hy) fun _ hz ↦ hfg hz
    exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
  refine ⟨hf.1.congr fun _ hy ↦ (hfg hy).symm, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hsub, H, hH⟩ := hf.2 x₀ hx₀
  refine ⟨r, hr, hsub, H, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  rw [← heq y (hsub hy), ← heq z (hsub hz)]; exact hH.dist_le hy hz

private theorem exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ {j : ℕ} {α : ℝ≥0}
    (hα1 : α ≤ 1) {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ (j + 1) f U)
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hsub : closedBall x₀ r ⊆ U) :
    ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ j f) (closedBall x₀ r) := by
  have hne : (closedBall x₀ r).Nonempty := ⟨x₀, mem_closedBall_self hr.le⟩
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn hne
    (((hf.continuousOn_iteratedFDerivWithin (by norm_cast; omega) hU.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen j hU hy).symm).mono hsub |>.norm)
  obtain ⟨y₁, _, hy₁⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn hne
    (((hf.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen (j + 1) hU hy).symm).mono hsub |>.norm)
  let M₀ : ℝ≥0 := ‖iteratedFDeriv ℝ j f y₀‖₊; let M₁ : ℝ≥0 := ‖iteratedFDeriv ℝ (j + 1) f y₁‖₊
  have hlip : LipschitzOnWith M₁ (iteratedFDeriv ℝ j f) (closedBall x₀ r) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u hu ↦ (((hf.contDiffAt (hU.mem_nhds (hsub hu))).iteratedFDeriv_right (m := 1)
          (by norm_cast; omega)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        (fun u hu ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hy₁ hu) hz hy
  exact ⟨M₁ + 2 * M₀, hlip.holderOnWith_of_norm_le (fun y hy ↦ hy₀ hy) hα1⟩

/-- Monotonicity of `IsLocalCkAlpha` in the derivative order `k` (for `α ≤ 1`). -/
theorem IsLocalCkAlpha.of_le {j k : ℕ} {α : ℝ≥0} {f : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha k α f U) (hU : IsOpen U) (hα1 : α ≤ 1) (hjk : j ≤ k) :
    IsLocalCkAlpha j α f U := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact hf
  · refine ⟨hf.1.of_le (by exact_mod_cast hjk), fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    have hsub := (closedBall_subset_ball (half_lt_self hr)).trans hball
    exact ⟨r / 2, half_pos hr, hsub, exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ hα1 hU
      (hf.1.of_le (by exact_mod_cast hlt)) (half_pos hr) hsub⟩

/-- Smooth (`C^∞`) functions on an open set `U` are locally `C^{k,α}` for all `k` and `α ≤ 1`. -/
theorem IsLocalCkAlpha.of_contDiffOn_infty {α : ℝ≥0} {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hα1 : α ≤ 1) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : IsLocalCkAlpha k α f U := by
  refine ⟨hf.of_le (by simp), fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hsub := (closedBall_subset_ball (half_lt_self hr)).trans hball
  exact ⟨r / 2, half_pos hr, hsub, exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ hα1 hU
    (hf.of_le (by simp)) (half_pos hr) hsub⟩

/-- Constant functions are locally `C^{k,α}` on any open set `U`. -/
theorem IsLocalCkAlpha.const {U : Set E} (hU : IsOpen U) (k : ℕ) (α : ℝ≥0) (c : ℝ) :
    IsLocalCkAlpha k α (fun _ ↦ c) U := by
  refine ⟨contDiffOn_const, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  refine ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball, 0,
    HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
      cases k with
      | zero => simp [iteratedFDeriv_zero_eq_comp]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]⟩

/-- Negation preserves `IsLocalCkAlpha`. -/
theorem IsLocalCkAlpha.neg {k : ℕ} {α : ℝ≥0} {f : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha k α f U) : IsLocalCkAlpha k α (-f) U := by
  refine ⟨hf.1.neg, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hsub, H, hH⟩ := hf.2 x₀ hx₀
  exact ⟨r, hr, hsub, H, HolderOnWith.of_dist_le fun y hy z hz ↦ by
    simpa only [iteratedFDeriv_neg_apply, dist_neg_neg] using hH.dist_le hy hz⟩

/-- Scalar multiplication preserves `IsLocalCkAlpha`. -/
theorem IsLocalCkAlpha.smul {k : ℕ} {α : ℝ≥0} {f : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha k α f U) (hU : IsOpen U) (c : ℝ) : IsLocalCkAlpha k α (c • f) U := by
  refine ⟨contDiffOn_const.smul hf.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hsub, H, hH⟩ := hf.2 x₀ hx₀
  refine ⟨r, hr, hsub, ‖c‖₊ * H, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hf.1.contDiffAt (hU.mem_nhds (hsub hy))),
    iteratedFDeriv_const_smul_apply (hf.1.contDiffAt (hU.mem_nhds (hsub hz))),
    dist_smul₀, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hH.dist_le hy hz) (norm_nonneg c)

/-- Addition preserves `IsLocalCkAlpha`. -/
theorem IsLocalCkAlpha.add {k : ℕ} {α : ℝ≥0} {f g : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha k α f U) (hg : IsLocalCkAlpha k α g U) (hU : IsOpen U) :
    IsLocalCkAlpha k α (f + g) U := by
  refine ⟨hf.1.add hg.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r₁, hr₁, hsub₁, H₁, hH₁⟩ := hf.2 x₀ hx₀
  obtain ⟨r₂, hr₂, _, H₂, hH₂⟩ := hg.2 x₀ hx₀
  let r := min r₁ r₂
  have hsub : closedBall x₀ r ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁
  refine ⟨r, lt_min hr₁ hr₂, hsub, H₁ + H₂, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt (hU.mem_nhds (hsub hy)))
    (hg.1.contDiffAt (hU.mem_nhds (hsub hy))),
    iteratedFDeriv_add_apply (hf.1.contDiffAt (hU.mem_nhds (hsub hz)))
    (hg.1.contDiffAt (hU.mem_nhds (hsub hz)))]
  exact ((hH₁.mono (closedBall_subset_closedBall (min_le_left _ _))).add
    (hH₂.mono (closedBall_subset_closedBall (min_le_right _ _)))).dist_le hy hz

/-- Subtraction preserves `IsLocalCkAlpha`. -/
theorem IsLocalCkAlpha.sub {k : ℕ} {α : ℝ≥0} {f g : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha k α f U) (hg : IsLocalCkAlpha k α g U) (hU : IsOpen U) :
    IsLocalCkAlpha k α (f - g) U := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hU

/-- Finite sums preserve `IsLocalCkAlpha`. -/
theorem IsLocalCkAlpha.finset_sum {ι : Type*} (s : Finset ι) {k : ℕ} {α : ℝ≥0} {f : ι → E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ∀ i ∈ s, IsLocalCkAlpha k α (f i) U) :
    IsLocalCkAlpha k α (fun y ↦ ∑ i ∈ s, f i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsLocalCkAlpha.const hU k α 0
  | insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + (fun y ↦ ∑ i ∈ s, f i y) from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      hU

private theorem clm_eq_sum_proj (L : E →L[ℝ] ℝ) :
    L = ∑ p : Fin (m + 1), L (eVec p) • (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) p : E →L[ℝ] ℝ) := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hv : v = ∑ p : Fin (m + 1), v p • eVec p := by ext q; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- A coordinate partial derivative of a `C^{k+1,α}_loc` function is `C^{k,α}_loc`. -/
theorem IsLocalCkAlpha.fderiv_single {k : ℕ} {α : ℝ≥0} {f : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha (k + 1) α f U) (hU : IsOpen U) (p : Fin (m + 1)) :
    IsLocalCkAlpha k α (fun y ↦ fderiv ℝ f y (EuclideanSpace.single p 1)) U := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eVec p)
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    calc ‖T (eVec p)‖ ≤ ‖T‖ * ‖eVec p‖ := T.le_opNorm _
      _ = 1 * ‖T‖ := by rw [norm_eVec, mul_one, one_mul]
  have hfd : ContDiffOn ℝ k (fderiv ℝ f) U := hf.1.fderiv_of_isOpen hU (by norm_cast)
  refine ⟨L.contDiff.comp_contDiffOn hfd, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, hsub, H, hH⟩ := hf.2 x₀ hx₀
  refine ⟨r, hr, hsub, H, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have hcomp (x : E) (hx : x ∈ U) : iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (eVec p)) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) x) :=
    L.iteratedFDeriv_comp_left (hfd.contDiffAt (hU.mem_nhds hx)) le_rfl
  rw [hcomp y (hsub hy), hcomp z (hsub hz), dist_eq_norm, ← compContinuousMultilinearMap_sub]
  have hnorm_eq : ‖iteratedFDeriv ℝ k (fderiv ℝ f) y - iteratedFDeriv ℝ k (fderiv ℝ f) z‖ =
      ‖iteratedFDeriv ℝ (k + 1) f y - iteratedFDeriv ℝ (k + 1) f z‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      Function.comp_apply, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  calc ‖L.compContinuousMultilinearMap _‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) y - iteratedFDeriv ℝ k (fderiv ℝ f) z‖ :=
        L.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) f y - iteratedFDeriv ℝ (k + 1) f z‖ := by
        rw [hnorm_eq]; exact mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
    _ ≤ H * dist y z ^ (α : ℝ) := by rw [one_mul, ← dist_eq_norm]; exact hH.dist_le hy hz

/-- If `f` is `C^1` on open `U` and every coordinate partial derivative `∂_p f` is `C^{k,α}_loc`,
then `f` is `C^{k+1,α}_loc` on `U`. -/
theorem IsLocalCkAlpha.of_forall_fderiv_single {k : ℕ} {α : ℝ≥0} {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf1 : ContDiffOn ℝ 1 f U)
    (hfd : ∀ p : Fin (m + 1),
      IsLocalCkAlpha k α (fun y ↦ fderiv ℝ f y (EuclideanSpace.single p 1)) U) :
    IsLocalCkAlpha (k + 1) α f U := by
  let proj : Fin (m + 1) → (E →L[ℝ] ℝ) := fun p ↦ PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) p
  have hsum_fderiv : fderiv ℝ f = fun y ↦ ∑ p : Fin (m + 1), (fderiv ℝ f y (eVec p)) • proj p :=
    funext fun y ↦ clm_eq_sum_proj (fderiv ℝ f y)
  have hf_cd : ContDiffOn ℝ (k + 1) f U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hf1.differentiableOn one_ne_zero, fun h ↦ by simp at h, by
      rw [hsum_fderiv]; exact ContDiffOn.sum fun p _ ↦ (hfd p).1.smul contDiffOn_const⟩
  refine ⟨hf_cd, fun x₀ hx₀ ↦ ?_⟩
  choose rp hrp hsubp Hp hHp using fun p ↦ (hfd p).2 x₀ hx₀
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty rp
  have hr : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ hrp p
  have hr_le (p : Fin (m + 1)) : r ≤ rp p := Finset.inf'_le rp (Finset.mem_univ p)
  have hsub : closedBall x₀ r ⊆ U := (closedBall_subset_closedBall (hr_le 0)).trans (hsubp 0)
  refine ⟨r, hr, hsub, ∑ p : Fin (m + 1), Hp p, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have hnorm_eq : dist (iteratedFDeriv ℝ (k + 1) f y) (iteratedFDeriv ℝ (k + 1) f z) =
      dist (iteratedFDeriv ℝ k (fderiv ℝ f) y) (iteratedFDeriv ℝ k (fderiv ℝ f) z) := by
    rw [dist_eq_norm, dist_eq_norm, iteratedFDeriv_succ_eq_comp_right,
      iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, Function.comp_apply,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  have hiter_sum (x : E) (hx : x ∈ U) :
      iteratedFDeriv ℝ k (fderiv ℝ f) x = ∑ p : Fin (m + 1),
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (proj p)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (eVec p)) x) := by
    conv_lhs => rw [hsum_fderiv]
    suffices ∀ s : Finset (Fin (m + 1)),
        iteratedFDeriv ℝ k (fun w ↦ ∑ p ∈ s, (fderiv ℝ f w (eVec p)) • proj p) x =
        ∑ p ∈ s, ((ContinuousLinearMap.id ℝ ℝ).smulRight (proj p)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (eVec p)) x) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      cases k with
      | zero => ext; simp
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    | insert a s ha ih =>
      have hsplit : (fun w ↦ ∑ p ∈ insert a s, (fderiv ℝ f w (eVec p)) • proj p) =
          (fun w ↦ (fderiv ℝ f w (eVec a)) • proj a) +
          (fun w ↦ ∑ p ∈ s, (fderiv ℝ f w (eVec p)) • proj p) :=
        funext fun _ ↦ Finset.sum_insert ha
      have ha_cd : ContDiffAt ℝ k (fun w ↦ (fderiv ℝ f w (eVec a)) • proj a) x :=
        ((hfd a).1.contDiffAt (hU.mem_nhds hx)).smul contDiffAt_const
      have hs_cd : ContDiffAt ℝ k (fun w ↦ ∑ p ∈ s, (fderiv ℝ f w (eVec p)) • proj p) x :=
        ContDiffAt.sum fun p _ ↦ ((hfd p).1.contDiffAt (hU.mem_nhds hx)).smul contDiffAt_const
      rw [hsplit, Finset.sum_insert ha, iteratedFDeriv_add_apply ha_cd hs_cd, ih,
        iteratedFDeriv_smul_const_apply ((hfd a).1.contDiffAt (hU.mem_nhds hx))]
  rw [hnorm_eq, hiter_sum y (hsub hy), hiter_sum z (hsub hz), dist_eq_norm,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_; rw [NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_; rw [← compContinuousMultilinearMap_sub]
  let Rp : ℝ →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (proj p)
  have hRp_norm : ‖Rp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg c) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v ↦ by rw [one_mul]; exact PiLp.norm_apply_le v p)
  calc ‖Rp.compContinuousMultilinearMap _‖
      ≤ ‖Rp‖ * ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (eVec p)) y -
          iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (eVec p)) z‖ :=
        Rp.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * dist (iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (eVec p)) y)
          (iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w (eVec p)) z) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hRp_norm (norm_nonneg _)
    _ ≤ Hp p * dist y z ^ (α : ℝ) := by
        rw [one_mul]; exact ((hHp p).mono (closedBall_subset_closedBall (hr_le p))).dist_le hy hz

/-- Pointwise multiplication preserves `IsLocalCkAlpha` (for `α ≤ 1`). -/
theorem IsLocalCkAlpha.mul {k : ℕ} {α : ℝ≥0} {f g : E → ℝ} {U : Set E}
    (hf : IsLocalCkAlpha k α f U) (hg : IsLocalCkAlpha k α g U) (hU : IsOpen U) (hα1 : α ≤ 1) :
    IsLocalCkAlpha k α (f * g) U := by
  induction k generalizing f g with
  | zero =>
    refine ⟨hf.1.mul hg.1, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨r₁, hr₁, hsub₁, H₁, hH₁⟩ := hf.2 x₀ hx₀
    obtain ⟨r₂, hr₂, _, H₂, hH₂⟩ := hg.2 x₀ hx₀
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : closedBall x₀ r ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁
    obtain ⟨yf, _, hyf⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hr.le⟩ (hf.1.continuousOn.mono hsub).norm
    obtain ⟨yg, _, hyg⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hr.le⟩ (hg.1.continuousOn.mono hsub).norm
    let Mf : ℝ≥0 := ‖f yf‖₊; let Mg : ℝ≥0 := ‖g yg‖₊
    have hprod : HolderOnWith (H₁ * Mg + Mf * H₂) α (fun y ↦ f y * g y) (closedBall x₀ r) :=
      holderOnWith_mul (s := closedBall x₀ r) (Mf := Mf) (Mg := Mg)
        (HolderOnWith.of_dist_le fun y hy z hz ↦ by
          rw [← dist_iteratedFDeriv_zero]
          exact (hH₁.mono (closedBall_subset_closedBall (min_le_left _ _))).dist_le hy hz)
        (HolderOnWith.of_dist_le fun y hy z hz ↦ by
          rw [← dist_iteratedFDeriv_zero]
          exact (hH₂.mono (closedBall_subset_closedBall (min_le_right _ _))).dist_le hy hz)
        (fun y hy ↦ by
          simpa only [Mf, coe_nnNorm, Real.norm_eq_abs] using show ‖f y‖ ≤ ‖f yf‖ from hyf hy)
        (fun y hy ↦ by
          simpa only [Mg, coe_nnNorm, Real.norm_eq_abs] using show ‖g y‖ ≤ ‖g yg‖ from hyg hy)
    refine ⟨r, hr, hsub, H₁ * Mg + Mf * H₂, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    rw [dist_iteratedFDeriv_zero]; exact hprod.dist_le hy hz
  | succ k ih =>
    refine IsLocalCkAlpha.of_forall_fderiv_single hU
      ((hf.1.of_le (by norm_cast; omega)).mul (hg.1.of_le (by norm_cast; omega))) fun p ↦ ?_
    refine ((ih (hf.fderiv_single hU p) (hg.of_le hU hα1 (Nat.le_succ k))).add
      (ih (hf.of_le hU hα1 (Nat.le_succ k)) (hg.fderiv_single hU p)) hU).congr hU fun y hy ↦ ?_
    have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L (eVec p)) (fderiv_mul
      ((hf.1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by positivity))
      ((hg.1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by positivity)))
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply] at happ ⊢
    linarith

/-- If `f` is `IsLocalCkAlpha k α f U` for every `k : ℕ`, then `f` is `C^∞` on `U`. -/
theorem IsLocalCkAlpha.contDiffOn_infty_of_forall {α : ℝ≥0} {f : E → ℝ} {U : Set E}
    (h : ∀ k : ℕ, IsLocalCkAlpha k α f U) : ContDiffOn ℝ ∞ f U :=
  contDiffOn_infty.2 fun k ↦ (h k).1

/-- Smooth composition: if `F : (Fin N → ℝ) → ℝ` is `C^∞` on open `W`, and `g : Fin N → E → ℝ`
has all components in `IsLocalCkAlpha k α _ U` mapping `U` into `W`, then `y ↦ F (fun i ↦ g i y)`
is in `IsLocalCkAlpha k α _ U`. -/
theorem IsLocalCkAlpha.comp_contDiffOn {N : ℕ} {W : Set (Fin N → ℝ)} (hW : IsOpen W)
    {F : (Fin N → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F W) {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {U : Set E} (hU : IsOpen U) {g : Fin N → E → ℝ} (hg : ∀ i, IsLocalCkAlpha k α (g i) U)
    (hgW : ∀ y ∈ U, (fun i ↦ g i y) ∈ W) :
    IsLocalCkAlpha k α (fun y ↦ F (fun i ↦ g i y)) U := by
  induction k generalizing F with
  | zero =>
    have hG_cont : ContinuousOn (fun y i ↦ g i y) U :=
      continuousOn_pi.2 fun i ↦ (hg i).1.continuousOn
    refine ⟨contDiffOn_zero.2 (hF.continuousOn.comp hG_cont hgW), fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨ε, hε, hballW⟩ := Metric.isOpen_iff.1 hW (fun i ↦ g i x₀) (hgW x₀ hx₀)
    have hsubW : closedBall (fun i ↦ g i x₀) (ε / 2) ⊆ W :=
      (closedBall_subset_ball (half_lt_self hε)).trans hballW
    have hF1 : ContDiffOn ℝ 1 F W := hF.of_le (by simp)
    obtain ⟨w₁, _, hw₁⟩ := (isCompact_closedBall _ _).exists_isMaxOn
      ⟨_, mem_closedBall_self (half_pos hε).le⟩
      (((hF1.continuousOn_fderiv_of_isOpen hW le_rfl).mono hsubW).norm)
    let LF : ℝ≥0 := ‖fderiv ℝ F w₁‖₊
    have hLF : LipschitzOnWith LF F (closedBall (fun i ↦ g i x₀) (ε / 2)) :=
      LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z hz ↦ ((hF1.contDiffAt (hW.mem_nhds (hsubW hz))).differentiableAt
            one_ne_zero).hasFDerivAt.hasFDerivWithinAt) (fun z hz ↦ hw₁ hz) hw' hw
    obtain ⟨r₀, hr₀, hballU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.continuousAt_iff.1
      (hG_cont.continuousAt (hU.mem_nhds hx₀)) (ε / 2) (half_pos hε)
    choose ri hri _ Hi hHi using fun i ↦ (hg i).2 x₀ hx₀
    let r : ℝ := (insert (min (r₀ / 2) (r₁ / 2)) (Finset.univ.image ri)).inf'
      (Finset.insert_nonempty _ _) id
    have hr : 0 < r := (Finset.lt_inf'_iff _).2 fun t ht ↦ by
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact lt_min (half_pos hr₀) (half_pos hr₁)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht'; exact hri i
    have hr_min : r ≤ min (r₀ / 2) (r₁ / 2) := Finset.inf'_le id (Finset.mem_insert_self _ _)
    have hr_ri (i : Fin N) : r ≤ ri i := Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ri (Finset.mem_univ i)))
    have hsub : closedBall x₀ r ⊆ U :=
      (closedBall_subset_closedBall (hr_min.trans (min_le_left _ _))).trans
        ((closedBall_subset_ball (half_lt_self hr₀)).trans hballU)
    have hmapW : ∀ y ∈ closedBall x₀ r, (fun i ↦ g i y) ∈ closedBall (fun i ↦ g i x₀) (ε / 2) :=
      fun y hy ↦ (hr₁W (lt_of_le_of_lt (mem_closedBall.1 hy)
        (lt_of_le_of_lt (hr_min.trans (min_le_right _ _)) (half_lt_self hr₁)))).le
    refine ⟨r, hr, hsub, LF * ∑ i : Fin N, Hi i, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    rw [dist_iteratedFDeriv_zero]
    refine (hLF.dist_le_mul _ (hmapW y hy) _ (hmapW z hz)).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((dist_pi_le_iff (by positivity)).2 fun i ↦ ?_) LF.coe_nonneg
    have hi := ((hHi i).mono (closedBall_subset_closedBall (hr_ri i))).dist_le hy hz
    rw [dist_iteratedFDeriv_zero] at hi
    refine hi.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact_mod_cast Finset.single_le_sum (fun j _ ↦ (Hi j).coe_nonneg) (Finset.mem_univ i)
  | succ k ih =>
    refine IsLocalCkAlpha.of_forall_fderiv_single hU ((hF.of_le (by simp)).comp
      (contDiffOn_pi.2 fun i ↦ (hg i).1.of_le (by norm_cast; omega)) hgW) fun p ↦ ?_
    let Fi : Fin N → (Fin N → ℝ) → ℝ := fun i w ↦ fderiv ℝ F w (Pi.single i (1 : ℝ))
    have hFi_cd (i : Fin N) : ContDiffOn ℝ ∞ (Fi i) W :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen hW (by simp))
    refine (IsLocalCkAlpha.finset_sum Finset.univ hU fun i _ ↦
      (ih (hFi_cd i) fun j ↦ (hg j).of_le hU hα1 (Nat.le_succ k)).mul
        ((hg i).fderiv_single hU p) hU hα1).congr hU fun y hy ↦ ?_
    have hcomp_eq : fderiv ℝ (fun z ↦ F (fun j ↦ g j z)) y (eVec p) =
        fderiv ℝ F (fun j ↦ g j y) (fun i ↦ fderiv ℝ (g i) y (eVec p)) := by
      change fderiv ℝ (F ∘ fun z j ↦ g j z) y (eVec p) = _
      rw [((((hF.contDiffAt (hW.mem_nhds (hgW y hy))).differentiableAt (by simp)).hasFDerivAt).comp
        y (hasFDerivAt_pi.2 fun j ↦ (((hg j).1.contDiffAt (hU.mem_nhds hy)).differentiableAt
          (by positivity)).hasFDerivAt)).fderiv, ContinuousLinearMap.comp_apply]; rfl
    rw [hcomp_eq]
    have hv_pi (v : Fin N → ℝ) : v = ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_pi (fun i ↦ fderiv ℝ (g i) y (eVec p))]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl

end LocalCkAlpha

/-! ### Part 2: Scaled Interior Schauder Estimate and Difference-Quotient Compactness -/

section DiffQuotSchauder

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private theorem thickening_closedBall_sub_ball (y : E) {ρ : ℝ} :
    thickening ρ (closedBall y ρ) ⊆ ball y (2 * ρ) := fun z hz ↦ by
  obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
  rw [mem_ball]; linarith [dist_triangle z w y, mem_closedBall.1 hw]

private theorem cthickening_closedBall_sub_closedBall (y : E) {ρ : ℝ} (hρ : 0 < ρ) :
    cthickening ρ (closedBall y ρ) ⊆ closedBall y (2 * ρ) := fun z hz ↦ by
  rw [mem_closedBall]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hinf : infDist z (closedBall y ρ) ≤ ρ :=
    ENNReal.toReal_le_of_le_ofReal hρ.le (mem_cthickening_iff.1 hz)
  obtain ⟨w, hw, hzw⟩ := (infDist_lt_iff ⟨y, mem_closedBall_self hρ.le⟩).1
    (lt_of_le_of_lt hinf (lt_add_of_pos_right ρ hε))
  linarith [dist_triangle z w y, mem_closedBall.1 hw]

private theorem rpow_mul_toReal_eLpNorm_thickening_le {α : ℝ≥0} (y : E) {ρ N : ℝ}
    (hρ : 0 < ρ) (hN : 0 ≤ N) {F : E → E [×2]→L[ℝ] ℝ}
    (hFm : AEStronglyMeasurable F (volume.restrict (thickening ρ (closedBall y ρ))))
    (hF : ∀ z ∈ ball y (2 * ρ), ‖F z‖ ≤ N) :
    ρ ^ (-(((m : ℝ) + 1) / 2 + (α : ℝ))) *
      (eLpNorm F 2 (volume.restrict (thickening ρ (closedBall y ρ)))).toReal ≤
      (2 ^ (((m : ℝ) + 1) / 2) * (volume (ball (0 : E) 1)).toReal ^ (1 / 2 : ℝ)) *
        ρ ^ (-(α : ℝ)) * N := by
  let B : Set E := thickening ρ (closedBall y ρ)
  have hvol_eq : volume (closedBall y (2 * ρ)) =
      ENNReal.ofReal (2 * ρ) ^ (m + 1) * volume (ball (0 : E) 1) := by
    rw [Measure.addHaar_closedBall volume y (by linarith), finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (by linarith)]
  have hlp : eLpNorm F 2 (volume.restrict B) ≤ ENNReal.ofReal N *
      (ENNReal.ofReal (2 * ρ) ^ (m + 1) * volume (ball (0 : E) 1)) ^ (1 / 2 : ℝ) := by
    have h1 : eLpNorm F 2 (volume.restrict B) ≤ ENNReal.ofReal N * (volume B) ^ (1 / 2 : ℝ) := by
      rw [mul_comm]
      simpa [Measure.restrict_apply_univ] using
        eLpNorm_le_of_ae_bound (μ := volume.restrict B) (p := 2) (f := F) (C := N) hFm
          (by filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet] with z hz
              exact hF z (thickening_closedBall_sub_ball y hz))
    refine h1.trans ?_; rw [← hvol_eq]
    have hsub : B ⊆ closedBall y (2 * ρ) :=
      (thickening_closedBall_sub_ball y).trans ball_subset_closedBall
    gcongr
  have hne : ENNReal.ofReal N *
      (ENNReal.ofReal (2 * ρ) ^ (m + 1) * volume (ball (0 : E) 1)) ^ (1 / 2 : ℝ) ≠ (⊤ : ENNReal) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne))
  have htoReal : (eLpNorm F 2 (volume.restrict B)).toReal ≤
      N * ((2 * ρ) ^ (((m : ℝ) + 1) / 2) * (volume (ball (0 : E) 1)).toReal ^ (1 / 2 : ℝ)) := by
    refine (ENNReal.toReal_mono hne hlp).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast (2 * ρ) (m + 1), ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
  calc ρ ^ (-(((m : ℝ) + 1) / 2 + (α : ℝ))) * (eLpNorm F 2 (volume.restrict B)).toReal
      ≤ ρ ^ (-(((m : ℝ) + 1) / 2 + (α : ℝ))) *
          (N * ((2 * ρ) ^ (((m : ℝ) + 1) / 2) * (volume (ball (0 : E) 1)).toReal ^ (1 / 2 : ℝ))) :=
        by gcongr
    _ = (2 ^ (((m : ℝ) + 1) / 2) * (volume (ball (0 : E) 1)).toReal ^ (1 / 2 : ℝ)) *
          (ρ ^ (-(((m : ℝ) + 1) / 2 + (α : ℝ))) * ρ ^ (((m : ℝ) + 1) / 2)) * N := by
        rw [Real.mul_rpow (by positivity) hρ.le]; ring
    _ = _ := by rw [← Real.rpow_add hρ,
          show -(((m : ℝ) + 1) / 2 + (α : ℝ)) + ((m : ℝ) + 1) / 2 = -(α : ℝ) by ring]

private theorem frozen_coeff_holderOnWith_closedBall {α : ℝ≥0} {lam Lam CS : ℝ} (hlam : 0 < lam)
    (hCS : 0 ≤ CS)
    (hSch : ∀ {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}, 0 < lam →
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ ξ : E, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      ∀ {U S : Set E} {u : E → ℝ} {K : ℝ≥0} {R : ℝ},
      IsOpen U → ContDiffOn ℝ 2 u U → Bornology.IsBounded S → 0 < R → cthickening R S ⊆ U →
      HolderOnWith K α (fun x ↦ ∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j))
        (thickening R S) →
      HolderOnWith (CS * (Lam / lam) ^ (1 + ((m : ℝ) + 1) / 4 + α / 2) * (K / lam +
        R ^ (-(((m : ℝ) + 1) / 2 + α)) *
          (eLpNorm (iteratedFDeriv ℝ 2 u) 2 (volume.restrict (thickening R S))).toReal)).toNNReal
        α (iteratedFDeriv ℝ 2 u) S)
    {a : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {y : E} {δ : ℝ} (hδ : 0 < δ) (hyU : closedBall y δ ⊆ U)
    {Ka K H N₂ : ℝ≥0} (hA : TauCeti.PDE.UniformlyEllipticOn U a lam Lam)
    (hKa : ∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) (ball y δ))
    (hK : HolderOnWith K α
      (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j)) (ball y δ))
    (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) (ball y δ))
    (hN₂ : ∀ z ∈ ball y δ, ‖iteratedFDeriv ℝ 2 u z‖ ≤ N₂) :
    HolderOnWith (CS * (Lam / lam) ^ (1 + ((m : ℝ) + 1) / 4 + α / 2) *
      ((K + ((m : ℝ) + 1) ^ 2 * (Ka * N₂ + Ka * δ ^ (α : ℝ) * H)) / lam +
        (2 ^ (((m : ℝ) + 1) / 2) * (volume (ball (0 : E) 1)).toReal ^ (1 / 2 : ℝ)) *
          (δ / 2) ^ (-(α : ℝ)) * N₂)).toNNReal α
      (iteratedFDeriv ℝ 2 u) (closedBall y (δ / 2)) := by
  have h2δ : 2 * (δ / 2) = δ := by ring
  have hth_sub : thickening (δ / 2) (closedBall y (δ / 2)) ⊆ ball y δ := fun z hz ↦ by
    rw [← h2δ]; exact thickening_closedBall_sub_ball y hz
  have hcth_sub : cthickening (δ / 2) (closedBall y (δ / 2)) ⊆ closedBall y δ := fun z hz ↦ by
    rw [← h2δ]; exact cthickening_closedBall_sub_closedBall y (half_pos hδ) hz
  have hy_in : y ∈ U := hyU (mem_closedBall_self hδ.le)
  have hLam_nn : 0 ≤ Lam := le_trans hlam.le (by
    have h1 := (hA.lower_bound hy_in (eVec 0)).trans (hA.toQuadraticForm'_le hy_in (eVec 0))
    rw [norm_eVec, one_pow, mul_one, mul_one] at h1; exact h1)
  have hCell_nn : 0 ≤ CS * (Lam / lam) ^ (1 + ((m : ℝ) + 1) / 4 + (α : ℝ) / 2) := by positivity
  let Kfroz : ℝ≥0 := K + (((m : ℝ) + 1) ^ 2 * (Ka * N₂ + Ka * δ ^ (α : ℝ) * H)).toNNReal
  have hKf_coe : (Kfroz : ℝ) = K + ((m : ℝ) + 1) ^ 2 * (Ka * N₂ + Ka * δ ^ (α : ℝ) * H) := by
    simp only [Kfroz, NNReal.coe_add]; rw [Real.coe_toNNReal _ (by positivity)]
  have hKfroz : HolderOnWith Kfroz α
      (fun x ↦ ∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j))
      (thickening (δ / 2) (closedBall y (δ / 2))) := by
    refine (HolderOnWith.of_dist_le fun w hw z hz ↦ ?_).mono hth_sub
    have hrew (x : E) : ∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j) =
        (∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j)) -
        ∑ i, ∑ j, (a x i j - a y i j) * fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j) := by
      simp only [smul_eq_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew w, hrew z]
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    have h1 := hK.dist_le hw hz
    have hterm (i j : Fin (m + 1)) :
        dist ((a w i j - a y i j) * fderiv ℝ (fderiv ℝ u) w (eVec i) (eVec j))
          ((a z i j - a y i j) * fderiv ℝ (fderiv ℝ u) z (eVec i) (eVec j)) ≤
          (Ka * N₂ + Ka * δ ^ (α : ℝ) * H) * dist w z ^ (α : ℝ) := by
      let Kaδ : ℝ≥0 := (Ka * δ ^ (α : ℝ)).toNNReal
      have hKaδ_coe : (Kaδ : ℝ) = Ka * δ ^ (α : ℝ) := Real.coe_toNNReal _ (by positivity)
      have hm := (holderOnWith_mul (f := fun x ↦ a x i j - a y i j)
        (g := fun x ↦ fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j)) (Mf := Kaδ) (Mg := N₂)
        (HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ ↦ by
          simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using (hKa i j).dist_le hx₁ hx₂)
        (HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ ↦
          (dist_fderiv_fderiv_single_le u x₁ x₂ i j).trans (hH.dist_le hx₁ hx₂))
        (fun x hx ↦ by
          rw [hKaδ_coe, ← Real.dist_eq]; exact (hKa i j).dist_le_mul_rpow_of_mem_ball hx)
        (fun x hx ↦ (abs_fderiv_fderiv_single_le u x i j).trans (by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          exact hN₂ x hx))).dist_le hw hz
      push_cast at hm; rwa [hKaδ_coe] at hm
    have h2 : dist (∑ i, ∑ j, (a w i j - a y i j) * fderiv ℝ (fderiv ℝ u) w (eVec i) (eVec j))
        (∑ i, ∑ j, (a z i j - a y i j) * fderiv ℝ (fderiv ℝ u) z (eVec i) (eVec j)) ≤
        ((m : ℝ) + 1) ^ 2 * (Ka * N₂ + Ka * δ ^ (α : ℝ) * H) * dist w z ^ (α : ℝ) := by
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      have hrow (i : Fin (m + 1)) :
          ‖∑ j, (a w i j - a y i j) * fderiv ℝ (fderiv ℝ u) w (eVec i) (eVec j) -
            ∑ j, (a z i j - a y i j) * fderiv ℝ (fderiv ℝ u) z (eVec i) (eVec j)‖ ≤
          ∑ _j : Fin (m + 1), (Ka * N₂ + Ka * δ ^ (α : ℝ) * H) * dist w z ^ (α : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          simpa only [dist_eq_norm] using hterm i j)
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hKf_coe, add_mul]; linarith
  have hsch := hSch (A := a y) hlam (hA.lower_bound hy_in) (hA.toQuadraticForm'_le hy_in)
    hU hu isBounded_closedBall (half_pos hδ) (hcth_sub.trans hyU) hKfroz
  have hFm : AEStronglyMeasurable (iteratedFDeriv ℝ 2 u)
      (volume.restrict (thickening (δ / 2) (closedBall y (δ / 2)))) :=
    ((hu.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr
      fun _ hz ↦ (iteratedFDerivWithin_of_isOpen 2 hU hz).symm).mono
        (hth_sub.trans (ball_subset_closedBall.trans hyU)) |>.aestronglyMeasurable
      isOpen_thickening.measurableSet
  have hlp := rpow_mul_toReal_eLpNorm_thickening_le (α := α) y (half_pos hδ) N₂.coe_nonneg hFm
    (fun z hz ↦ hN₂ z (by rwa [← h2δ]))
  refine hsch.mono_const (Real.toNNReal_le_toNNReal ?_)
  rw [hKf_coe]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hlp) hCell_nn

private theorem exists_scaled_schauder_closedBall {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {x₀ : E} {r : ℝ}
      {Ka Mu K : ℝ≥0} {u : E → ℝ}, 0 < r →
      TauCeti.PDE.UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) (ball x₀ (2 * r))) →
      (Ka : ℝ) * r ^ (α : ℝ) ≤ M → ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
      (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
      (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
      HolderOnWith K α (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec j))
        (ball x₀ (2 * r)) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun _ hA ↦ absurd hA.pos (not_lt.2 hlam)⟩
  rcases lt_or_ge Lam lam with hLam_lt | hlam_le
  · refine ⟨0, le_rfl, fun {a x₀ r _ _ _ _} hr hA ↦ ?_⟩
    have hx₀ : x₀ ∈ ball x₀ (2 * r) := mem_ball_self (by linarith)
    have h1 := (hA.lower_bound hx₀ (eVec 0)).trans (hA.toQuadraticForm'_le hx₀ (eVec 0))
    rw [norm_eVec, one_pow, mul_one, mul_one] at h1; linarith
  obtain ⟨CS, hCS, hSch⟩ :=
    TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv hα hα1 (n := m)
  have hα' : (0 : ℝ) < α := hα
  let Cell : ℝ := CS * (Lam / lam) ^ (1 + ((m : ℝ) + 1) / 4 + α / 2)
  have hCell : 0 ≤ Cell := mul_nonneg hCS
    (Real.rpow_nonneg (div_nonneg (hlam.le.trans hlam_le) hlam.le) _)
  let Cvol : ℝ := 2 ^ (((m : ℝ) + 1) / 2) * (volume (ball (0 : E) 1)).toReal ^ (1 / 2 : ℝ)
  have hCvol : 0 ≤ Cvol := mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  let D2 : ℝ := ((m : ℝ) + 1) ^ 2; let Ccoeff : ℝ := Cell / lam * D2
  let CN2 : ℝ := Cell / lam * D2 + Cell * Cvol * 2 ^ (α : ℝ) + 2 * 2 ^ (α : ℝ)
  have hCN2 : 0 ≤ CN2 := add_nonneg (add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hCell hCvol) (by positivity))) (by positivity)
  let c₀ : ℝ := min 1 (4 * (Ccoeff + 1))⁻¹
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (by positivity)
  have hc₀_mul : Ccoeff * c₀ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans (by rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
                               linarith)
  obtain ⟨θ₀, hθ₀, hθ₀1, hθ₀M⟩ := Real.exists_pos_le_one_mul_rpow_le (M : ℝ) hα' hc₀_pos
  obtain ⟨κ₀, hκ₀, hκ₀1, hκ₀C⟩ :=
    Real.exists_pos_le_one_mul_rpow_le (3 * CN2) hα' (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Cabs, hCabs, habs⟩ := TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2)
    (by norm_num) (by norm_num) (2 + (α : ℝ))
  let θ : ℝ := θ₀ / 4; let κ : ℝ := κ₀ / 4
  have hθ : 0 < θ := by positivity
  have hκ : 0 < κ := by positivity
  let A₀ : ℝ := 2 * CN2 * κ⁻¹ ^ 2 * 2 ^ (2 + (α : ℝ))
  refine ⟨Cabs * (A₀ * (2 * θ) ^ (-(2 + (α : ℝ))) + Cell / lam), by positivity, ?_⟩
  intro a x₀ r Ka Mu K u hr hA hKa hKaM hu hMu hV hK
  let r₁ : ℝ := r + 2 * θ * r
  have hr₁ : r₁ < 2 * r := by simp only [r₁, θ]; nlinarith
  have hrr₁ : r < r₁ := by simp only [r₁]; nlinarith
  let ΦN : ℝ → ℝ≥0 := fun s ↦ nnHolderNorm α ((closedBall x₀ s).domRestrict (iteratedFDeriv ℝ 2 u))
  have hΦhol (s : ℝ) (hs : s < 2 * r) :
      HolderOnWith (ΦN s) α (iteratedFDeriv ℝ 2 u) (closedBall x₀ s) := by
    obtain ⟨V, hV'⟩ := hV s hs; exact HolderWith.restrict_iff.1 hV'.holderWith.memHolder.holderWith
  have hΦle (s : ℝ) (V : ℝ≥0) (h : HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ s)) :
      (ΦN s : ℝ) ≤ V := NNReal.coe_le_coe.2 h.holderWith.nnholderNorm_le
  have hstep : ∀ s t, r ≤ s → s < t → t ≤ r₁ →
      (ΦN s : ℝ) ≤ 1 / 2 * ΦN t + (A₀ * Mu) * (t - s) ^ (-(2 + (α : ℝ))) + (Cell / lam) * K := by
    intro s t hrs hst ht
    have ht2 : t < 2 * r := ht.trans_lt hr₁
    let δ : ℝ := (t - s) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    have hH := hΦhol t ht2; let H : ℝ≥0 := ΦN t
    have hscale : (Ka : ℝ) * δ ^ (α : ℝ) ≤ c₀ := by
      have hδθ : δ ≤ θ₀ * r := by simp only [δ, r₁, θ] at ht ⊢; nlinarith
      calc (Ka : ℝ) * δ ^ (α : ℝ) ≤ Ka * (θ₀ * r) ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hδθ α.coe_nonneg) Ka.coe_nonneg
        _ = θ₀ ^ (α : ℝ) * (Ka * r ^ (α : ℝ)) := by rw [Real.mul_rpow hθ₀.le hr.le]; ring
        _ ≤ θ₀ ^ (α : ℝ) * M := by gcongr
        _ ≤ c₀ := by linarith
    let N₂ : ℝ≥0 := (2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ)).toNNReal
    have hN₂_coe : (N₂ : ℝ) = 2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    have hD2_bd (z : E) (hz : dist z x₀ ≤ s + δ) : ‖iteratedFDeriv ℝ 2 u z‖ ≤ N₂ := by
      rw [hN₂_coe]
      refine hH.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu (closedBall_subset_ball ht2)
        (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hMu w (closedBall_subset_ball ht2 hw))
        (by positivity) fun w hw ↦ mem_closedBall.2 ?_
      have hκδ : 2 * (κ * δ) ≤ δ := by simp only [κ]; nlinarith
      linarith [dist_triangle w z x₀, mem_closedBall.1 hw,
        show s + 2 * δ = t by simp only [δ]; ring]
    let Kloc : ℝ := Cell * ((K + D2 * (Ka * N₂ + Ka * δ ^ (α : ℝ) * H)) / lam +
      Cvol * (δ / 2) ^ (-(α : ℝ)) * N₂)
    have hloc (y : E) (hy : y ∈ closedBall x₀ s) :
        HolderOnWith Kloc.toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall y (δ / 2)) := by
      have hy_ball : closedBall y δ ⊆ ball x₀ (2 * r) := fun w hw ↦ by
        rw [mem_ball]; linarith [dist_triangle w y x₀, mem_closedBall.1 hw, mem_closedBall.1 hy,
          show s + δ < 2 * r by simp only [δ]; linarith]
      have hy_t : ball y δ ⊆ closedBall x₀ t := fun w hw ↦ by
        rw [mem_closedBall]; linarith [dist_triangle w y x₀, mem_ball.1 hw, mem_closedBall.1 hy,
          show s + δ ≤ t by simp only [δ]; linarith]
      exact frozen_coeff_holderOnWith_closedBall hlam hCS hSch isOpen_ball hu hδ hy_ball hA
        (fun i j ↦ (hKa i j).mono (ball_subset_closedBall.trans hy_ball))
        (hK.mono (ball_subset_closedBall.trans hy_ball)) (hH.mono hy_t)
        (fun z hz ↦ hD2_bd z (by
          linarith [dist_triangle z y x₀, mem_ball.1 hz, mem_closedBall.1 hy]))
    let δ2 : ℝ≥0 := ⟨δ / 2, by positivity⟩
    have hΦ_le := hΦle s _ (HolderOnWith.of_dist_lt_of_dist_le (K := Kloc.toNNReal) (D := 2 * N₂)
      (r := α) (by rw [← NNReal.coe_pos]; exact half_pos hδ : 0 < δ2)
      (fun y hy z hz hyz ↦ (hloc y hy).dist_le (mem_closedBall_self (by positivity))
        (by rw [mem_closedBall, dist_comm]; exact_mod_cast hyz.le))
      (fun y hy z hz ↦ (dist_le_norm_add_norm _ _).trans (by
        have h1 := hD2_bd y (by linarith [mem_closedBall.1 hy])
        have h2 := hD2_bd z (by linarith [mem_closedBall.1 hz])
        push_cast; linarith)))
    push_cast at hΦ_le; rw [Real.coe_toNNReal _ (by positivity)] at hΦ_le
    have hδ_pow : (δ2 : ℝ) ^ (-(α : ℝ)) = 2 ^ (α : ℝ) * δ ^ (-(α : ℝ)) := by
      change (δ / 2) ^ (-(α : ℝ)) = _
      rw [Real.div_rpow hδ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    have hKa_le : (Ka : ℝ) ≤ δ ^ (-(α : ℝ)) := by
      rw [Real.rpow_neg hδ.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact hscale.trans (min_le_left _ _)
    have hN2_comb : Kloc + 2 * N₂ * (δ2 : ℝ) ^ (-(α : ℝ)) ≤
        (Cell / lam) * K + (Ccoeff * c₀) * H + CN2 * (δ ^ (-(α : ℝ)) * N₂) := by
      simp only [Kloc, Ccoeff, CN2]
      have h1 : Cell / lam * D2 * ((Ka : ℝ) * N₂) ≤ Cell / lam * D2 * (δ ^ (-(α : ℝ)) * N₂) := by
        gcongr
      have h2 : Cell / lam * D2 * ((Ka : ℝ) * δ ^ (α : ℝ) * H) ≤ Cell / lam * D2 * (c₀ * H) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale H.coe_nonneg) (by positivity)
      rw [hδ_pow]
      have heq1 : Cell * ((K + D2 * (Ka * N₂ + Ka * δ ^ (α : ℝ) * H)) / lam +
            Cvol * (2 ^ (α : ℝ) * δ ^ (-(α : ℝ))) * N₂) +
            2 * N₂ * (2 ^ (α : ℝ) * δ ^ (-(α : ℝ))) =
          Cell / lam * K + Cell / lam * D2 * (Ka * N₂) + Cell / lam * D2 * (Ka * δ ^ (α : ℝ) * H) +
            (Cell * Cvol * 2 ^ (α : ℝ) + 2 * 2 ^ (α : ℝ)) * (δ ^ (-(α : ℝ)) * N₂) := by ring
      have hδ2_eq : (δ / 2) ^ (-(α : ℝ)) = 2 ^ (α : ℝ) * δ ^ (-(α : ℝ)) := hδ_pow
      rw [hδ2_eq]; linarith
    have hN2_sub : δ ^ (-(α : ℝ)) * N₂ =
        2 * κ⁻¹ ^ 2 * Mu * δ ^ (-(2 + (α : ℝ))) + 3 * κ ^ (α : ℝ) * H := by
      rw [hN₂_coe, mul_add, show δ ^ (-(α : ℝ)) * (2 * Mu / (κ * δ) ^ 2) =
          2 * κ⁻¹ ^ 2 * Mu * δ ^ (-(2 + (α : ℝ))) by
        rw [Real.rpow_neg hδ.le, Real.rpow_neg hδ.le, Real.rpow_add hδ, Real.rpow_two]; field_simp,
        show δ ^ (-(α : ℝ)) * (3 * H * (κ * δ) ^ (α : ℝ)) = 3 * κ ^ (α : ℝ) * H by
          rw [Real.mul_rpow hκ.le hδ.le, Real.rpow_neg hδ.le]
          have : δ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'; field_simp]
    have hδ_ts : δ ^ (-(2 + (α : ℝ))) = 2 ^ (2 + (α : ℝ)) * (t - s) ^ (-(2 + (α : ℝ))) := by
      simp only [δ]; rw [Real.div_rpow (by linarith) (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have hκα : 3 * CN2 * κ ^ (α : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκ.le (by simp only [κ]; linarith)
        α.coe_nonneg) (by positivity)).trans hκ₀C
    have hH_comb : (Ccoeff * c₀ + 3 * CN2 * κ ^ (α : ℝ)) * H ≤ 1 / 2 * H :=
      mul_le_mul_of_nonneg_right (by linarith) H.coe_nonneg
    have hfin := hΦ_le.trans hN2_comb
    rw [hN2_sub, hδ_ts] at hfin
    have heq2 : Cell / lam * K + Ccoeff * c₀ * H +
        CN2 * (2 * κ⁻¹ ^ 2 * Mu * (2 ^ (2 + (α : ℝ)) * (t - s) ^ (-(2 + (α : ℝ)))) +
          3 * κ ^ (α : ℝ) * H) =
        (Ccoeff * c₀ + 3 * CN2 * κ ^ (α : ℝ)) * H +
          (A₀ * Mu) * (t - s) ^ (-(2 + (α : ℝ))) + Cell / lam * K := by simp only [A₀]; ring
    linarith
  have hbdd : BddAbove ((fun s ↦ (ΦN s : ℝ)) '' Icc r r₁) :=
    ⟨ΦN r₁, by rintro _ ⟨s, hs, rfl⟩
               exact hΦle s _ ((hΦhol r₁ hr₁).mono (closedBall_subset_closedBall hs.2))⟩
  have hΦr := habs (f := fun s ↦ (ΦN s : ℝ)) hrr₁ (by positivity) (by positivity) hbdd hstep
  rw [show r₁ - r = 2 * θ * r by simp only [r₁]; ring, Real.mul_rpow (by positivity) hr.le] at hΦr
  refine (hΦhol r (by linarith)).mono_const ?_
  rw [Real.le_toNNReal_iff_coe_le (by positivity)]
  have h1 : 0 ≤ Cabs * (A₀ * (2 * θ) ^ (-(2 + (α : ℝ))) * K) := by positivity
  have h2 : 0 ≤ Cabs * (Cell / lam * (r ^ (-(2 + (α : ℝ))) * Mu)) := by positivity
  linarith

private theorem shift_mem_closedBall {x₀ y : E} {R δ t : ℝ} (hy : y ∈ ball x₀ R)
    (ht : |t| < δ) (p : Fin (m + 1)) : y + t • eVec p ∈ closedBall x₀ (R + δ) := by
  rw [mem_closedBall, dist_eq_norm]
  calc ‖y + t • eVec p - x₀‖ = ‖(y - x₀) + t • eVec p‖ := by abel_nf
    _ ≤ ‖y - x₀‖ + ‖t • eVec p‖ := norm_add_le _ _
    _ = dist y x₀ + |t| := by rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
    _ ≤ R + δ := by linarith [mem_ball.1 hy]

private theorem abs_le_of_mem_segment_zero {h t : ℝ} (ht : t ∈ segment ℝ (0 : ℝ) h) :
    |t| ≤ |h| := by
  simpa only [mem_closedBall, Real.dist_eq, sub_zero, zero_sub, abs_neg] using
    segment_subset_closedBall_left (0 : ℝ) h ht

private theorem abs_diffQuot_le_of_norm_fderiv_le {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {x₀ : E} {R δ : ℝ} (hsub : closedBall x₀ (R + δ) ⊆ U) {M : ℝ}
    (hM : ∀ y ∈ closedBall x₀ (R + δ), ‖fderiv ℝ g y‖ ≤ M) (p : Fin (m + 1))
    {h : ℝ} (hh0 : 0 < |h|) (hhδ : |h| < δ) {y : E} (hy : y ∈ ball x₀ R) :
    |h⁻¹ * (g (y + h • eVec p) - g y)| ≤ M := by
  have hseg : ∀ t ∈ segment ℝ (0 : ℝ) h, y + t • eVec p ∈ closedBall x₀ (R + δ) := fun t ht ↦
    shift_mem_closedBall hy ((abs_le_of_mem_segment_zero ht).trans_lt hhδ) p
  have hmvt := (convex_segment (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ ((((hg.contDiffAt (hU.mem_nhds (hsub (hseg t ht)))).differentiableAt
      one_ne_zero).hasFDerivAt).comp_hasDerivAt t (by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (eVec p)).const_add y)
    ).hasDerivWithinAt)
    (fun t ht ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [norm_eVec, mul_one]; exact hM _ (hseg t ht)))
    (left_mem_segment ℝ 0 h) (right_mem_segment ℝ 0 h)
  simp only [Function.comp_apply, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmvt
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ hh0, mul_comm]; exact hmvt

private theorem holderOnWith_diffQuot_of_holderOnWith_fderiv {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {x₀ : E} {R δ : ℝ} (hsub : closedBall x₀ (R + δ) ⊆ U)
    {H α : ℝ≥0} (hH : HolderOnWith H α (fderiv ℝ g) (closedBall x₀ (R + δ)))
    (p : Fin (m + 1)) {h : ℝ} (hh0 : 0 < |h|) (hhδ : |h| < δ) :
    HolderOnWith H α (fun y ↦ h⁻¹ * (g (y + h • eVec p) - g y)) (ball x₀ R) := by
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  have hseg (w : E) (hw : w ∈ ball x₀ R) : ∀ t ∈ segment ℝ (0 : ℝ) h,
      w + t • eVec p ∈ closedBall x₀ (R + δ) := fun t ht ↦
    shift_mem_closedBall hw ((abs_le_of_mem_segment_zero ht).trans_lt hhδ) p
  let φ : ℝ → ℝ := fun t ↦ g (y + t • eVec p) - g (z + t • eVec p)
  have hmvt := (convex_segment (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (fun t ht ↦ by
      have hd (w : E) (hw : w ∈ ball x₀ R) : HasDerivAt (fun s : ℝ ↦ g (w + s • eVec p))
          (fderiv ℝ g (w + t • eVec p) (eVec p)) t :=
        (((hg.contDiffAt (hU.mem_nhds (hsub (hseg w hw t ht)))).differentiableAt
          one_ne_zero).hasFDerivAt).comp_hasDerivAt t (by
            simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (eVec p)).const_add w)
      exact ((hd y hy).sub (hd z hz)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [← sub_apply]
      calc ‖(fderiv ℝ g (y + t • eVec p) - fderiv ℝ g (z + t • eVec p)) (eVec p)‖
          ≤ ‖fderiv ℝ g (y + t • eVec p) - fderiv ℝ g (z + t • eVec p)‖ * ‖eVec p‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = dist (fderiv ℝ g (y + t • eVec p)) (fderiv ℝ g (z + t • eVec p)) := by
            rw [norm_eVec, mul_one, dist_eq_norm]
        _ ≤ H * dist (y + t • eVec p) (z + t • eVec p) ^ (α : ℝ) :=
            hH.dist_le (hseg y hy t ht) (hseg z hz t ht)
        _ = H * dist y z ^ (α : ℝ) := by rw [dist_add_right])
    (left_mem_segment ℝ 0 h) (right_mem_segment ℝ 0 h)
  have hdiff_eq : h⁻¹ * (g (y + h • eVec p) - g y) - h⁻¹ * (g (z + h • eVec p) - g z) =
      h⁻¹ * (φ h - φ 0) := by simp only [φ, zero_smul, add_zero]; ring
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_inv, inv_mul_le_iff₀ hh0]
  simpa only [sub_zero, Real.norm_eq_abs, mul_comm (|h|)] using hmvt

private theorem iteratedFDeriv_two_diffQuot {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 2 v U) (p : Fin (m + 1)) (h : ℝ) {u : E}
    (hu : u ∈ U) (huh : u + h • eVec p ∈ U) :
    iteratedFDeriv ℝ 2 (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)) u =
      h⁻¹ • (iteratedFDeriv ℝ 2 v (u + h • eVec p) - iteratedFDeriv ℝ 2 v u) := by
  let f1 : E → ℝ := fun t ↦ v (t + h • eVec p)
  let f2 : E → ℝ := fun t ↦ -v t
  have h1 : ContDiffAt ℝ 2 f1 u :=
    (hv.contDiffAt (hU.mem_nhds huh)).comp u (contDiffAt_id.add contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 f2 u := (hv.contDiffAt (hU.mem_nhds hu)).neg
  change iteratedFDeriv ℝ 2 (h⁻¹ • fun x ↦ f1 x + f2 x) u = _
  rw [iteratedFDeriv_const_smul_apply (h1.add h2)]
  change h⁻¹ • iteratedFDeriv ℝ 2 (f1 + f2) u = _
  rw [iteratedFDeriv_add_apply h1 h2, iteratedFDeriv_comp_add_right]
  change h⁻¹ • (iteratedFDeriv ℝ 2 v (u + h • eVec p) + iteratedFDeriv ℝ 2 (-v) u) = _
  rw [iteratedFDeriv_neg_apply, sub_eq_add_neg]

private theorem exists_subseq_unif_of_holderOnWith
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {K : Set E} (hK : IsCompact K)
    {β : ℝ≥0} (hβ : 0 < β) {M H : ℝ≥0} {f : ℕ → E → Y}
    (hM : ∀ n, ∀ x ∈ K, ‖f n x‖ ≤ M) (hH : ∀ n, HolderOnWith H β (f n) K) :
    ∃ (φ : ℕ → ℕ) (g : E → Y), StrictMono φ ∧ ContinuousOn g K ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, dist (g x) (f (φ k) x) < ε := by
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
  let F : ℕ → (↥K →ᵇ Y) := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : ↥K ↦ f n x.1, ((hH n).continuousOn hβ).comp_continuous continuous_subtype_val
      fun x ↦ x.2⟩
  have hF_in : ∀ (u : ↥K →ᵇ Y) (x : ↥K), u ∈ Set.range F → u x ∈ closedBall (0 : Y) M := by
    rintro _ x ⟨n, rfl⟩; rw [mem_closedBall, dist_zero_right]; exact hM n x.1 x.2
  have hF_equi : Equicontinuous ((↑) : Set.range F → ↥K → Y) :=
    Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (H : ℝ) * t ^ (β : ℝ))
      (by
        have hc : ContinuousAt (fun t : ℝ ↦ t ^ (β : ℝ)) 0 :=
          (Real.continuous_rpow_const (NNReal.coe_nonneg β)).continuousAt
        simpa only [Real.zero_rpow (NNReal.coe_pos.2 hβ).ne', mul_zero] using
          hc.tendsto.const_mul (H : ℝ))
      _ fun x y ⟨_, n, hn⟩ ↦ hn ▸ (hH n).dist_le x.2 y.2
  obtain ⟨G, _, φ, hφ_mono, hφ_lim⟩ :=
    (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) M) (isCompact_closedBall _ _)
      (Set.range F) hF_in hF_equi).tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  classical
  let g : E → Y := fun x ↦ if hx : x ∈ K then G ⟨x, hx⟩ else 0
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict,
      show K.domRestrict g = fun x : ↥K ↦ G x from funext fun x ↦ dite_eq_left x.2]
    exact G.continuous
  refine ⟨φ, g, hφ_mono, hg_cont, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hφ_lim) ε hε] with k hk x hx
  have hkx : dist (G ⟨x, hx⟩) (F (φ k) ⟨x, hx⟩) < ε := hk ⟨x, hx⟩
  simpa only [g, dite_eq_left hx, F, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk] using hkx

private theorem contDiffOn_two_and_holderOnWith_of_unif_limits {α H₀ : ℝ≥0} {x₀ : E} {r : ℝ}
    (hr : 0 < r) {u : E → ℝ} {w : ℕ → E → ℝ} {g₁ : E → E →L[ℝ] ℝ} {g₂ : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hw_cd2 : ∀ k, ContDiffOn ℝ 2 (w k) (ball x₀ (3 * r / 4)))
    (hw_pt : ∀ y ∈ ball x₀ (3 * r / 4), Tendsto (fun k ↦ w k y) atTop (𝓝 (u y)))
    (hg₁' : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ closedBall x₀ (3 * r / 4),
      dist (g₁ x) (fderiv ℝ (w k) x) < ε)
    (hg₂' : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ closedBall x₀ (3 * r / 4),
      dist (g₂ x) (fderiv ℝ (fderiv ℝ (w k)) x) < ε)
    (hg₂_cont : ContinuousOn g₂ (closedBall x₀ (3 * r / 4)))
    (hhol : ∀ k, HolderOnWith H₀ α (fderiv ℝ (fderiv ℝ (w k))) (closedBall x₀ (3 * r / 4))) :
    ContDiffOn ℝ 2 u (ball x₀ (r / 2)) ∧
      HolderOnWith H₀ α (iteratedFDeriv ℝ 2 u) (closedBall x₀ (r / 2)) := by
  have hg₁ : TendstoUniformlyOn (fun k ↦ fderiv ℝ (w k)) g₁ atTop (closedBall x₀ (3 * r / 4)) :=
    Metric.tendstoUniformlyOn_iff.2 hg₁'
  have hg₂ : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (w k))) g₂ atTop
      (closedBall x₀ (3 * r / 4)) := Metric.tendstoUniformlyOn_iff.2 hg₂'
  let B : Set E := ball x₀ (3 * r / 4)
  have hBK : B ⊆ closedBall x₀ (3 * r / 4) := ball_subset_closedBall
  have hfd_u (y : E) (hy : y ∈ B) : HasFDerivAt u (g₁ y) y :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hg₁.mono hBK)
      (fun k z hz ↦ (((hw_cd2 k).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by norm_num)).hasFDerivAt) hw_pt hy
  have hfd_g1 (y : E) (hy : y ∈ B) : HasFDerivAt g₁ (g₂ y) y :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hg₂.mono hBK)
      (fun k z hz ↦ ((hw_cd2 k).contDiffAt (isOpen_ball.mem_nhds hz)).hasFDerivAt_fderiv le_rfl)
      (fun z hz ↦ hg₁.tendsto_at (hBK hz)) hy
  have hg1_cd1 : ContDiffOn ℝ 1 g₁ B := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun y hy ↦ (hfd_g1 y hy).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h,
      contDiffOn_zero.2 ((hg₂_cont.mono hBK).congr fun y hy ↦ (hfd_g1 y hy).fderiv)⟩
  have hu_cd2 : ContDiffOn ℝ 2 u B := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun y hy ↦ (hfd_u y hy).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hg1_cd1.congr fun y hy ↦ (hfd_u y hy).fderiv⟩
  have hhalf_sub_B : closedBall x₀ (r / 2) ⊆ B := closedBall_subset_ball (by linarith)
  refine ⟨hu_cd2.mono (ball_subset_closedBall.trans hhalf_sub_B), ?_⟩
  rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  have hD2_eq (t : E) (ht : t ∈ B) : fderiv ℝ (fderiv ℝ u) t = g₂ t := by
    have hev : fderiv ℝ u =ᶠ[𝓝 t] g₁ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs ↦ (hfd_u s hs).fderiv
    rw [hev.fderiv_eq, (hfd_g1 t ht).fderiv]
  rw [hD2_eq y (hhalf_sub_B hy), hD2_eq z (hhalf_sub_B hz)]
  have hlim_dist : Tendsto (fun k ↦ dist (fderiv ℝ (fderiv ℝ (w k)) y)
      (fderiv ℝ (fderiv ℝ (w k)) z)) atTop (𝓝 (dist (g₂ y) (g₂ z))) :=
    (hg₂.tendsto_at (hBK (hhalf_sub_B hy))).dist (hg₂.tendsto_at (hBK (hhalf_sub_B hz)))
  exact le_of_tendsto hlim_dist (Filter.Eventually.of_forall fun k ↦
    (hhol k).dist_le (hBK (hhalf_sub_B hy)) (hBK (hhalf_sub_B hz)))

private theorem tendsto_diffQuot_fderiv {v : E → ℝ} {y : E} (hv : DifferentiableAt ℝ v y)
    (ep : E) {h : ℕ → ℝ} (hpos : ∀ k, 0 < h k) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k ↦ (h k)⁻¹ * (v (y + h k • ep) - v y)) atTop (𝓝 (fderiv ℝ v y ep)) := by
  have hv_at : HasFDerivAt v (fderiv ℝ v y) (y + (0 : ℝ) • ep) := by
    simpa only [zero_smul, add_zero] using hv.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • ep) ep 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ep).const_add y
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 (hv_at.comp_hasDerivAt 0 hline)
  have hsub : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall fun k ↦ (hpos k).ne')
  exact (hslope.comp hsub).congr fun k ↦ by
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]

private theorem deriv_bounds_of_holder_two {α Mu H₀ : ℝ≥0} {x₀ : E} {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hcd2 : ContDiffOn ℝ 2 u (ball x₀ (2 * r)))
    (hbd : ∀ z ∈ ball x₀ (2 * r), |u z| ≤ Mu)
    (hH₀ : HolderOnWith H₀ α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r)) :
    (∀ y ∈ closedBall x₀ (3 * r / 4),
        ‖fderiv ℝ u y‖ ≤ (Mu / (r / 8) + H₀ * (r / 8) ^ (1 + (α : ℝ))).toNNReal) ∧
    (∀ y ∈ closedBall x₀ (3 * r / 4),
        ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ (2 * Mu / (r / 8) ^ 2 + 3 * H₀ * (r / 8) ^ (α : ℝ)).toNNReal) ∧
    HolderOnWith (2 * Mu / (r / 8) ^ 2 + 3 * H₀ * (r / 8) ^ (α : ℝ)).toNNReal 1
      (fderiv ℝ u) (closedBall x₀ (3 * r / 4)) ∧
    HolderOnWith H₀ α (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ (3 * r / 4)) := by
  have hK_sub_r : closedBall x₀ (3 * r / 4) ⊆ closedBall x₀ r :=
    closedBall_subset_closedBall (by linarith)
  have hr_sub_2r : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hD1 (y : E) (hy : y ∈ closedBall x₀ (3 * r / 4)) :
      ‖fderiv ℝ u y‖ ≤ (Mu / (r / 8) + H₀ * (r / 8) ^ (1 + (α : ℝ))).toNNReal := by
    rw [Real.coe_toNNReal _ (by positivity)]
    refine hH₀.norm_fderiv_le_of_contDiffOn isOpen_ball hcd2 hr_sub_2r
      (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hbd z (hr_sub_2r hz)) (by positivity)
      fun z hz ↦ mem_closedBall.2 (by
        linarith [dist_triangle z y x₀, mem_closedBall.1 hz, mem_closedBall.1 hy])
  have hD2 (y : E) (hy : y ∈ closedBall x₀ (3 * r / 4)) :
      ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ (2 * Mu / (r / 8) ^ 2 + 3 * H₀ * (r / 8) ^ (α : ℝ)).toNNReal := by
    rw [Real.coe_toNNReal _ (by positivity), ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    refine hH₀.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hcd2 hr_sub_2r
      (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hbd z (hr_sub_2r hz)) (by positivity)
      fun z hz ↦ mem_closedBall.2 (by
        linarith [dist_triangle z y x₀, mem_closedBall.1 hz, mem_closedBall.1 hy])
  refine ⟨hD1, hD2, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_,
    ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2 hH₀).mono hK_sub_r⟩
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, Real.rpow_one]
  exact (convex_closedBall x₀ (3 * r / 4)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t ht ↦ ((hcd2.contDiffAt
      (isOpen_ball.mem_nhds (hr_sub_2r (hK_sub_r ht)))).hasFDerivAt_fderiv
        le_rfl).hasFDerivWithinAt) hD2 hz hy

private theorem exists_unif_holder_diffQuot {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set E} (hU : IsOpen U) {v : E → ℝ} (hv : IsLocalCkAlpha 2 α v U)
    {x₀ : E} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hball : closedBall x₀ (2 * r + δ) ⊆ U)
    (p : Fin (m + 1)) {lam Lam : ℝ} {Ka Kf : ℝ≥0}
    (hdiff : ∀ h : ℝ, 0 < |h| → |h| < δ →
      ∃ a : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        TauCeti.PDE.UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam ∧
        (∀ i j, HolderOnWith Ka α (fun y ↦ a y i j) (ball x₀ (2 * r))) ∧
        HolderOnWith Kf α (fun y ↦ ∑ i, ∑ j, a y i j •
          fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z))) y (eVec i) (eVec j))
          (ball x₀ (2 * r))) :
    ∃ Mu H₀ : ℝ≥0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      ContDiffOn ℝ 2 (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)) (ball x₀ (2 * r)) ∧
      (∀ z ∈ ball x₀ (2 * r), |h⁻¹ * (v (z + h • eVec p) - v z)| ≤ Mu) ∧
      HolderOnWith H₀ α (iteratedFDeriv ℝ 2 (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)))
        (closedBall x₀ r) := by
  have hKbig : IsCompact (closedBall x₀ (2 * r + δ)) := isCompact_closedBall _ _
  obtain ⟨y₁, _, hy₁⟩ := hKbig.exists_isMaxOn ⟨x₀, mem_closedBall_self (by positivity)⟩
    (((hv.1.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hball).norm)
  let Mu : ℝ≥0 := ‖fderiv ℝ v y₁‖₊
  obtain ⟨_, hδ', Lv, _, hLv_thick, _⟩ := hKbig.exists_holderOnWith_thickening_and_norm_le
    (α := α) (f := iteratedFDeriv ℝ 2 v) fun x hx ↦ by
      obtain ⟨rx, hrx, _, Hx, hHx⟩ := hv.2 x (hball hx)
      exact ⟨rx, hrx, Hx, hHx.mono ball_subset_closedBall⟩
  have hLv : HolderOnWith Lv α (iteratedFDeriv ℝ 2 v) (closedBall x₀ (2 * r + δ)) :=
    hLv_thick.mono (Metric.self_subset_thickening hδ' _)
  obtain ⟨C, _, hSch⟩ :=
    exists_scaled_schauder_closedBall (m := m) hα hα1 lam Lam (Ka * r.toNNReal ^ (α : ℝ))
  refine ⟨Mu, (C * (r ^ (-(2 + (α : ℝ))) * Mu + Kf)).toNNReal, fun h hh0 hhδ ↦ ?_⟩
  have hcd2 : ContDiffOn ℝ 2 (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)) (ball x₀ (2 * r)) :=
    contDiffOn_const.mul ((hv.1.comp (contDiffOn_id.add contDiffOn_const)
      (fun _ hz ↦ hball (shift_mem_closedBall hz hhδ p))).sub
      (hv.1.mono ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))).trans hball)))
  have hbd : ∀ z ∈ ball x₀ (2 * r), |h⁻¹ * (v (z + h • eVec p) - v z)| ≤ Mu := fun z hz ↦
    abs_diffQuot_le_of_norm_fderiv_le hU (hv.1.of_le (by norm_num)) hball
      (fun y hy ↦ show ‖fderiv ℝ v y‖ ≤ ‖fderiv ℝ v y₁‖ from hy₁ hy) p hh0 hhδ hz
  obtain ⟨a, ha_ell, ha_hol, hf_hol⟩ := hdiff h hh0 hhδ
  have hKa_le : (Ka : ℝ) * r ^ (α : ℝ) ≤ (Ka * r.toNNReal ^ (α : ℝ) : ℝ≥0) := by
    push_cast; rw [Real.coe_toNNReal r hr.le]
  have hqual (ρ : ℝ) (hρ : ρ < 2 * r) : ∃ V : ℝ≥0,
      HolderOnWith V α (iteratedFDeriv ℝ 2 (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)))
        (closedBall x₀ ρ) := by
    refine ⟨‖h⁻¹‖₊ * (Lv + Lv), HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    have hmem (u : E) (hu : u ∈ closedBall x₀ ρ) :
        u ∈ closedBall x₀ (2 * r + δ) ∧ u + h • eVec p ∈ closedBall x₀ (2 * r + δ) :=
      ⟨closedBall_subset_closedBall (by linarith) hu,
        shift_mem_closedBall (closedBall_subset_ball hρ hu) hhδ p⟩
    rw [iteratedFDeriv_two_diffQuot hU hv.1 p h (hball (hmem y hy).1) (hball (hmem y hy).2),
      iteratedFDeriv_two_diffQuot hU hv.1 p h (hball (hmem z hz).1) (hball (hmem z hz).2),
      dist_smul₀, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc dist (iteratedFDeriv ℝ 2 v (y + h • eVec p) - iteratedFDeriv ℝ 2 v y)
            (iteratedFDeriv ℝ 2 v (z + h • eVec p) - iteratedFDeriv ℝ 2 v z)
        ≤ dist (iteratedFDeriv ℝ 2 v (y + h • eVec p)) (iteratedFDeriv ℝ 2 v (z + h • eVec p)) +
            dist (iteratedFDeriv ℝ 2 v y) (iteratedFDeriv ℝ 2 v z) := dist_sub_sub_le _ _ _ _
      _ ≤ Lv * dist (y + h • eVec p) (z + h • eVec p) ^ (α : ℝ) + Lv * dist y z ^ (α : ℝ) :=
          add_le_add (hLv.dist_le (hmem y hy).2 (hmem z hz).2)
            (hLv.dist_le (hmem y hy).1 (hmem z hz).1)
      _ = ((Lv + Lv : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by
          rw [dist_add_right, NNReal.coe_add, add_mul]
  exact ⟨hcd2, hbd, hSch hr ha_ell ha_hol hKa_le hcd2 hbd hqual hf_hol⟩

/-- **Uniform Difference-Quotient Schauder Compactness Lemma**:
if `v` is locally `C^{2,α}` on open `U ⊇ closedBall x₀ (2r + δ)` and the difference quotients
`w_h(z) = h⁻¹ (v (z + h e_p) - v z)` (`0 < |h| < δ`) satisfy uniformly elliptic PDEs with
uniformly `α`-Hölder coefficients and uniformly `α`-Hölder right-hand sides on `ball x₀ (2r)`,
then `∂_p v` is `C²` on `ball x₀ (r / 2)` with `α`-Hölder Hessian on `closedBall x₀ (r / 2)`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_fderiv_single_of_diffQuot
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hv : IsLocalCkAlpha 2 α v U)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hball : Metric.closedBall x₀ (2 * r + δ) ⊆ U)
    (p : Fin (m + 1)) {lam Lam : ℝ} {Ka Kf : ℝ≥0}
    (hdiff : ∀ h : ℝ, 0 < |h| → |h| < δ →
      ∃ a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        TauCeti.PDE.UniformlyEllipticOn (Metric.ball x₀ (2 * r)) a lam Lam ∧
        (∀ i j, HolderOnWith Ka α (fun y ↦ a y i j) (Metric.ball x₀ (2 * r))) ∧
        HolderOnWith Kf α (fun y ↦ ∑ i, ∑ j, a y i j •
          fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (v (z + h • EuclideanSpace.single p 1) - v z))) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (Metric.ball x₀ (2 * r))) :
    ContDiffOn ℝ 2 (fun y ↦ fderiv ℝ v y (EuclideanSpace.single p 1)) (Metric.ball x₀ (r / 2)) ∧
    ∃ H : ℝ≥0, HolderOnWith H α
      (iteratedFDeriv ℝ 2 (fun y ↦ fderiv ℝ v y (EuclideanSpace.single p 1)))
      (Metric.closedBall x₀ (r / 2)) := by
  obtain ⟨Mu, H₀, hunif⟩ := exists_unif_holder_diffQuot hα hα1 hU hv hr hδ hball p hdiff
  let hseq : ℕ → ℝ := fun k ↦ (min δ (r / 4)) / (k + 2 : ℝ)
  have hhseq_pos (k : ℕ) : 0 < hseq k := div_pos (lt_min hδ (by positivity)) (by positivity)
  have hhseq_abs (k : ℕ) : 0 < |hseq k| ∧ |hseq k| < δ := by
    rw [abs_of_pos (hhseq_pos k)]
    exact ⟨hhseq_pos k, (div_lt_div_of_pos_left (lt_min hδ (by positivity)) zero_lt_one
      (by linarith)).trans_le (by rw [div_one]; exact min_le_left _ _)⟩
  have hhseq_lim : Tendsto hseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [hseq, div_eq_mul_inv, mul_zero] using h1.const_mul (min δ (r / 4))
  let wseq : ℕ → E → ℝ := fun k z ↦ (hseq k)⁻¹ * (v (z + hseq k • eVec p) - v z)
  have hdb (k : ℕ) := deriv_bounds_of_holder_two hr
    (hunif (hseq k) (hhseq_abs k).1 (hhseq_abs k).2).1
    (hunif (hseq k) (hhseq_abs k).1 (hhseq_abs k).2).2.1
    (hunif (hseq k) (hhseq_abs k).1 (hhseq_abs k).2).2.2
  obtain ⟨φ₁, g₁, hφ₁_mono, _, hg₁_unif⟩ :=
    exists_subseq_unif_of_holderOnWith (isCompact_closedBall x₀ (3 * r / 4))
      zero_lt_one (f := fun k ↦ fderiv ℝ (wseq k)) (fun k ↦ (hdb k).1) (fun k ↦ (hdb k).2.2.1)
  obtain ⟨φ₂, g₂, hφ₂_mono, hg₂_cont, hg₂_unif⟩ :=
    exists_subseq_unif_of_holderOnWith (isCompact_closedBall x₀ (3 * r / 4))
      hα (f := fun k ↦ fderiv ℝ (fderiv ℝ (wseq (φ₁ k))))
      (fun k ↦ (hdb (φ₁ k)).2.1) (fun k ↦ (hdb (φ₁ k)).2.2.2)
  have hBU : ball x₀ (3 * r / 4) ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  obtain ⟨hcd2, hhol⟩ := contDiffOn_two_and_holderOnWith_of_unif_limits hr
    (w := fun k ↦ wseq (φ₁ (φ₂ k)))
    (fun k ↦ (hunif _ (hhseq_abs (φ₁ (φ₂ k))).1 (hhseq_abs (φ₁ (φ₂ k))).2).1.mono
      (ball_subset_ball (by linarith)))
    (fun y hy ↦ tendsto_diffQuot_fderiv
      ((hv.1.contDiffAt (hU.mem_nhds (hBU hy))).differentiableAt (by norm_num)) (eVec p)
      (fun k ↦ hhseq_pos (φ₁ (φ₂ k)))
      (hhseq_lim.comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop))
    (fun ε hε ↦ hφ₂_mono.tendsto_atTop.eventually (hg₁_unif ε hε)) hg₂_unif hg₂_cont
    (fun k ↦ (hdb (φ₁ (φ₂ k))).2.2.2)
  exact ⟨hcd2, H₀, hhol⟩

end DiffQuotSchauder

/-! ### Part 3: Linear Higher-Order Schauder Bootstrap -/

section LinearBootstrap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private theorem isLocalCkAlpha_two_of_local {α : ℝ≥0} {u : E → ℝ} {U : Set E}
    (hloc : ∀ x₀ ∈ U, ∃ r > 0, closedBall x₀ r ⊆ U ∧ ContDiffOn ℝ 2 u (ball x₀ r) ∧
      ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r)) :
    IsLocalCkAlpha 2 α u U :=
  ⟨fun x₀ hx₀ ↦ let ⟨_, hr, _, hcd, _⟩ := hloc x₀ hx₀
    (hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffWithinAt,
   fun x₀ hx₀ ↦ let ⟨r, hr, hsub, _, H, hH⟩ := hloc x₀ hx₀; ⟨r, hr, hsub, H, hH⟩⟩

private theorem isLocalCkAlpha_three_of_linear_pde {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set E} (hU : IsOpen U) {a : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {f w : E → ℝ}
    (hellip : ∀ x₀ ∈ U, ∃ r > 0, ball x₀ r ⊆ U ∧
      ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (ball x₀ r) a lam Lam)
    (hw : IsLocalCkAlpha 2 α w U)
    (heq : ∀ y ∈ U, ∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ w) y (eVec i) (eVec j) = f y)
    (ha : ∀ i j, IsLocalCkAlpha 1 α (fun y ↦ a y i j) U) (hf : IsLocalCkAlpha 1 α f U) :
    IsLocalCkAlpha 3 α w U := by
  refine IsLocalCkAlpha.of_forall_fderiv_single hU (hw.1.of_le (by norm_num)) fun p ↦ ?_
  refine isLocalCkAlpha_two_of_local fun x₀ hx₀ ↦ ?_
  obtain ⟨re, hre, _, lam, Lam, ha_ell⟩ := hellip x₀ hx₀
  obtain ⟨rf, hrf, hrfU, Hf, hHf⟩ := hf.2 x₀ hx₀
  obtain ⟨rw_, hrw, _, Hw, hHw⟩ := hw.2 x₀ hx₀
  choose ra hra _ Ha hHa using fun (ij : Fin (m + 1) × Fin (m + 1)) ↦ (ha ij.1 ij.2).2 x₀ hx₀
  choose ra0 hra0 _ Ha0 hHa0 using fun (ij : Fin (m + 1) × Fin (m + 1)) ↦
    ((ha ij.1 ij.2).of_le hU hα1.le (Nat.zero_le 1)).2 x₀ hx₀
  let S : Finset ℝ :=
    insert (re / 2) (insert rf (insert rw_ (Finset.univ.image ra ∪ Finset.univ.image ra0)))
  let R : ℝ := S.inf' (Finset.insert_nonempty _ _) id
  have hR : 0 < R := (Finset.lt_inf'_iff _).2 fun t ht ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at ht
    rcases ht with rfl | rfl | rfl | ⟨ij, rfl⟩ | ⟨ij, rfl⟩
    · exact half_pos hre
    · exact hrf
    · exact hrw
    · exact hra ij
    · exact hra0 ij
  have hR_re : R ≤ re / 2 := Finset.inf'_le id (by simp [S])
  have hR_rf : R ≤ rf := Finset.inf'_le id (by simp [S])
  have hR_rw : R ≤ rw_ := Finset.inf'_le id (by simp [S])
  have hR_ra (i j : Fin (m + 1)) : R ≤ ra (i, j) := Finset.inf'_le id
    (by simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(i, j), rfl⟩))))
  have hR_ra0 (i j : Fin (m + 1)) : R ≤ ra0 (i, j) := Finset.inf'_le id
    (by simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(i, j), rfl⟩))))
  have hRU : closedBall x₀ R ⊆ U := (closedBall_subset_closedBall hR_rf).trans hrfU
  have hneR : (closedBall x₀ R).Nonempty := ⟨x₀, mem_closedBall_self hR.le⟩
  obtain ⟨yw, _, hyw⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn hneR
    ((((hw.1.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl).mono
      hRU).norm)
  let Mw : ℝ≥0 := ‖fderiv ℝ (fderiv ℝ w) yw‖₊
  choose Ma hMa using fun i j ↦ show ∃ M : ℝ≥0,
      ∀ y ∈ closedBall x₀ R, ‖fderiv ℝ (fun z ↦ a z i j) y‖ ≤ M from by
    obtain ⟨ya, _, hya⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn hneR
      ((((ha i j).1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hRU).norm)
    exact ⟨‖fderiv ℝ (fun z ↦ a z i j) ya‖₊, fun y hy ↦ hya hy⟩
  let r : ℝ := R / 4; let δ : ℝ := R / 4
  have hball_sub_R : closedBall x₀ (2 * r + δ) ⊆ closedBall x₀ R :=
    closedBall_subset_closedBall (by simp only [r, δ]; linarith)
  have h2r_sub_re : ball x₀ (2 * r) ⊆ ball x₀ re := ball_subset_ball (by simp only [r]; linarith)
  let Ka : ℝ≥0 := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Ha0 (i, j)
  let Kf : ℝ≥0 := Hf + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Ha (i, j) * Mw + Ma i j * Hw)
  have hdiff : ∀ h : ℝ, 0 < |h| → |h| < δ →
      ∃ a' : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        TauCeti.PDE.UniformlyEllipticOn (ball x₀ (2 * r)) a' lam Lam ∧
        (∀ i j, HolderOnWith Ka α (fun y ↦ a' y i j) (ball x₀ (2 * r))) ∧
        HolderOnWith Kf α (fun y ↦ ∑ i, ∑ j, a' y i j •
          fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (w (z + h • eVec p) - w z))) y (eVec i) (eVec j))
          (ball x₀ (2 * r)) := by
    intro h hh0 hhδ
    refine ⟨a, ha_ell.mono_set h2r_sub_re, fun i j ↦ ?_, ?_⟩
    · refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
      have hsub2r : ball x₀ (2 * r) ⊆ closedBall x₀ (ra0 (i, j)) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by
          simp only [r]; linarith [hR_ra0 i j]))
      have hij := (hHa0 (i, j)).dist_le (hsub2r hy) (hsub2r hz)
      rw [dist_iteratedFDeriv_zero] at hij
      refine hij.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      exact_mod_cast (Finset.single_le_sum (f := fun j' ↦ Ha0 (i, j')) (fun _ _ ↦ bot_le)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i' ↦ ∑ j', Ha0 (i', j'))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i))
    · let wh : E → ℝ := fun z ↦ h⁻¹ * (w (z + h • eVec p) - w z)
      have hshift_R (y : E) (hy : y ∈ ball x₀ (2 * r)) :
          y ∈ closedBall x₀ R ∧ y + h • eVec p ∈ closedBall x₀ R :=
        ⟨closedBall_subset_closedBall (by simp only [r]; linarith) (ball_subset_closedBall hy),
          hball_sub_R (shift_mem_closedBall hy hhδ p)⟩
      have hD2_wh (y : E) (hy : y ∈ ball x₀ (2 * r)) (i j : Fin (m + 1)) :
          fderiv ℝ (fderiv ℝ wh) y (eVec i) (eVec j) =
            h⁻¹ * (fderiv ℝ (fderiv ℝ w) (y + h • eVec p) (eVec i) (eVec j) -
              fderiv ℝ (fderiv ℝ w) y (eVec i) (eVec j)) := by
        have happ := congrArg (fun M : E [×2]→L[ℝ] ℝ ↦ M ![eVec i, eVec j])
          (iteratedFDeriv_two_diffQuot hU hw.1 p h (hRU (hshift_R y hy).1) (hRU (hshift_R y hy).2))
        simpa only [iteratedFDeriv_two_apply, smul_apply, sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] using happ
      have hpde_wh (y : E) (hy : y ∈ ball x₀ (2 * r)) :
          ∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ wh) y (eVec i) (eVec j) =
            h⁻¹ * (f (y + h • eVec p) - f y) -
              ∑ i, ∑ j, (h⁻¹ * (a (y + h • eVec p) i j - a y i j)) *
                fderiv ℝ (fderiv ℝ w) (y + h • eVec p) (eVec i) (eVec j) := by
        have hEq1 := heq (y + h • eVec p) (hRU (hshift_R y hy).2)
        have hEq0 := heq y (hRU (hshift_R y hy).1)
        simp only [smul_eq_mul] at hEq1 hEq0 ⊢
        rw [← hEq1, ← hEq0, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hD2_wh y hy i j]; ring
      have hf_dq := holderOnWith_diffQuot_of_holderOnWith_fderiv hU hf.1 (hball_sub_R.trans hRU)
        (HolderOnWith.of_dist_le fun y hy z hz ↦ by
          rw [← dist_iteratedFDeriv_one]
          exact hHf.dist_le (closedBall_subset_closedBall hR_rf (hball_sub_R hy))
            (closedBall_subset_closedBall hR_rf (hball_sub_R hz))) p hh0 hhδ
      have hterm_hol (i j : Fin (m + 1)) :
          HolderOnWith (Ha (i, j) * Mw + Ma i j * Hw) α
            (fun y ↦ (h⁻¹ * (a (y + h • eVec p) i j - a y i j)) *
              fderiv ℝ (fderiv ℝ w) (y + h • eVec p) (eVec i) (eVec j)) (ball x₀ (2 * r)) :=
        holderOnWith_mul
          (holderOnWith_diffQuot_of_holderOnWith_fderiv hU (ha i j).1 (hball_sub_R.trans hRU)
            (HolderOnWith.of_dist_le fun y hy z hz ↦ by
              rw [← dist_iteratedFDeriv_one]
              exact (hHa (i, j)).dist_le (closedBall_subset_closedBall (hR_ra i j) (hball_sub_R hy))
                (closedBall_subset_closedBall (hR_ra i j) (hball_sub_R hz))) p hh0 hhδ)
          (HolderOnWith.of_dist_le fun y hy z hz ↦
            (dist_fderiv_fderiv_single_le w _ _ i j).trans <|
              (hHw.dist_le (closedBall_subset_closedBall hR_rw (hshift_R y hy).2)
                (closedBall_subset_closedBall hR_rw (hshift_R z hz).2)).trans_eq
                (by rw [dist_add_right]))
          (fun y hy ↦ abs_diffQuot_le_of_norm_fderiv_le hU (ha i j).1 (hball_sub_R.trans hRU)
            (fun u hu ↦ hMa i j u (hball_sub_R hu)) p hh0 hhδ hy)
          (fun y hy ↦ (abs_fderiv_fderiv_single_le w _ i j).trans (hyw (hshift_R y hy).2))
      refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
      rw [hpde_wh y hy, hpde_wh z hz]
      refine (dist_sub_sub_le _ _ _ _).trans ?_
      have hsum_le :
          dist (∑ i, ∑ j, (h⁻¹ * (a (y + h • eVec p) i j - a y i j)) *
              fderiv ℝ (fderiv ℝ w) (y + h • eVec p) (eVec i) (eVec j))
            (∑ i, ∑ j, (h⁻¹ * (a (z + h • eVec p) i j - a z i j)) *
              fderiv ℝ (fderiv ℝ w) (z + h • eVec p) (eVec i) (eVec j)) ≤
          ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Ha (i, j) * Mw + Ma i j * Hw) : ℝ≥0) : ℝ) *
            dist y z ^ (α : ℝ) := by
        rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        simpa only [dist_eq_norm] using (hterm_hol i j).dist_le hy hz
      have hf_le := hf_dq.dist_le hy hz
      simp only [Kf, NNReal.coe_add, add_mul]; linarith
  obtain ⟨hcd2, H, hH⟩ := exists_holderOnWith_iteratedFDeriv_two_fderiv_single_of_diffQuot
    hα hα1 hU hw (by positivity : 0 < r) (by positivity : 0 < δ) (hball_sub_R.trans hRU) p hdiff
  exact ⟨r / 2, by positivity,
    ((closedBall_subset_closedBall (by simp only [r, δ]; linarith)).trans hball_sub_R).trans hRU,
    hcd2, H, hH⟩

/-- **Linear Higher-Order Schauder Bootstrap**:
if `w` is a `C^{2,α}_loc` solution on open `U ⊆ ℝ^{m+1}` of the uniformly elliptic linear PDE
`∑ i j, a_{ij} ∂_i ∂_j w = f` with `C^{k,α}_loc` coefficients `a_{ij}` and `C^{k,α}_loc`
right-hand side `f` (`0 < α < 1`), then `w` is `C^{k+2,α}_loc` on `U`. -/
theorem isLocalCkAlpha_add_two_of_linear_pde
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {f w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hellip : ∀ x₀ ∈ U, ∃ r > 0, Metric.ball x₀ r ⊆ U ∧
      ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (Metric.ball x₀ r) a lam Lam)
    (hw : IsLocalCkAlpha 2 α w U)
    (heq : ∀ y ∈ U, ∑ i, ∑ j, a y i j •
      fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f y)
    (k : ℕ) (ha : ∀ i j, IsLocalCkAlpha k α (fun y ↦ a y i j) U) (hf : IsLocalCkAlpha k α f U) :
    IsLocalCkAlpha (k + 2) α w U := by
  induction k generalizing f w with
  | zero => exact hw
  | succ k ih =>
    cases k with
    | zero => exact isLocalCkAlpha_three_of_linear_pde hα hα1 hU hellip hw heq ha hf
    | succ n =>
      have ha1 (i j : Fin (m + 1)) := (ha i j).of_le hU hα1.le (Nat.le_succ _)
      have hf1 := hf.of_le hU hα1.le (Nat.le_succ _)
      have hw3 : IsLocalCkAlpha (n + 3) α w U := ih hw heq ha1 hf1
      refine IsLocalCkAlpha.of_forall_fderiv_single hU (hw.1.of_le (by norm_num)) fun p ↦ ?_
      let rhs : E → ℝ := fun y ↦ fderiv ℝ f y (eVec p) -
        ∑ i, ∑ j, fderiv ℝ (fun z ↦ a z i j) y (eVec p) *
          fderiv ℝ (fderiv ℝ w) y (eVec i) (eVec j)
      have hD2w_ck (i j : Fin (m + 1)) : IsLocalCkAlpha (n + 1) α
          (fun y ↦ fderiv ℝ (fderiv ℝ w) y (eVec i) (eVec j)) U :=
        ((hw3.fderiv_single hU j).fderiv_single hU i).congr hU fun y hy ↦
          congrArg (fun L : E →L[ℝ] ℝ ↦ L (eVec i))
            (((hw3.1.contDiffAt (hU.mem_nhds hy)).of_le
              (by exact_mod_cast (by omega : 2 ≤ n + 3))).hasFDerivAt_fderiv_apply
                le_rfl (eVec j)).fderiv
      have hrhs_ck : IsLocalCkAlpha (n + 1) α rhs U :=
        (hf.fderiv_single hU p).sub (IsLocalCkAlpha.finset_sum Finset.univ hU fun i _ ↦
          IsLocalCkAlpha.finset_sum Finset.univ hU fun j _ ↦
            ((ha i j).fderiv_single hU p).mul (hD2w_ck i j) hU hα1.le) hU
      refine ih ((hw3.fderiv_single hU p).of_le hU hα1.le (by omega)) (fun y hy ↦ ?_) ha1 hrhs_ck
      have hcd3 : ContDiffAt ℝ 3 w y :=
        (hw3.1.contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast (by omega : 3 ≤ n + 3))
      have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ w)) y :=
        ((hcd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
      have hfd_lhs : HasFDerivAt (fun z ↦ ∑ i, ∑ j, a z i j *
            fderiv ℝ (fderiv ℝ w) z (eVec i) (eVec j))
          (∑ i, ∑ j, ((a y i j) • fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ w) z (eVec i) (eVec j)) y +
            (fderiv ℝ (fderiv ℝ w) y (eVec i) (eVec j)) • fderiv ℝ (fun z ↦ a z i j) y)) y :=
        HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
          (((ha i j).1.contDiffAt (hU.mem_nhds hy)).differentiableAt
            (by positivity)).hasFDerivAt.fun_mul
              ((((hcd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
                (by norm_num)).clm_apply contDiffAt_const |>.clm_apply
                  contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt
      have hev : (fun z ↦ ∑ i, ∑ j, a z i j *
          fderiv ℝ (fderiv ℝ w) z (eVec i) (eVec j)) =ᶠ[𝓝 y] f :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by
          simpa only [smul_eq_mul] using heq z hz
      have hfd_eq := congrArg (fun L : E →L[ℝ] ℝ ↦ L (eVec p))
        (hfd_lhs.fderiv.symm.trans hev.fderiv_eq)
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul] at hfd_eq
      have hD3_comm (i j : Fin (m + 1)) :
          fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ w) z (eVec i) (eVec j)) y (eVec p) =
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ w z (eVec p))) y (eVec i) (eVec j) := by
        have h1 : fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ w) z (eVec i) (eVec j)) y (eVec p) =
            fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y (eVec p) (eVec i) (eVec j) := by
          let Ai : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ _ (eVec i)
          let Aj : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eVec j)
          have hd2 := (Aj.hasFDerivAt (x := Ai (fderiv ℝ (fderiv ℝ w) y))).comp y
            ((Ai.hasFDerivAt (x := fderiv ℝ (fderiv ℝ w) y)).comp y hD2_diff.hasFDerivAt)
          change fderiv ℝ (Aj ∘ (Ai ∘ fderiv ℝ (fderiv ℝ w))) y (eVec p) = _; rw [hd2.fderiv]; rfl
        rw [h1, TauCeti.fderiv_fderiv_fderiv_apply hcd3,
          congrArg (fun L : E →L[ℝ] ℝ ↦ L (eVec j)) ((hcd3.fderiv_right (m := 2)
            (by norm_num)).isSymmSndFDerivAt (by norm_num) (eVec p) (eVec i))]
        exact TauCeti.fderiv_fderiv_fderiv_apply_comm hcd3 (by norm_num) (eVec i) (eVec p) (eVec j)
      have hsplit : ∑ i, ∑ j,
          (a y i j * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ w z (eVec p))) y (eVec i) (eVec j) +
          fderiv ℝ (fun z ↦ a z i j) y (eVec p) * fderiv ℝ (fderiv ℝ w) y (eVec i) (eVec j)) =
          fderiv ℝ f y (eVec p) := by
        rw [← hfd_eq]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hD3_comm i j, mul_comm (fderiv ℝ (fun z ↦ a z i j) y _)]
      simp only [Finset.sum_add_distrib] at hsplit; simp only [rhs, smul_eq_mul]; linarith

end LinearBootstrap

end PaperLib.Analysis.PDE.Schauder

end
