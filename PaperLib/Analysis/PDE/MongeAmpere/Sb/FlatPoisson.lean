/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlatTangential
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import PaperLib.Analysis.PDE.MongeAmpere.Sb.OddReflection
import PaperLib.Analysis.PDE.MongeAmpere.Sb.TangentialMollifier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Classical `C^{2,α}` boundary regularity for divergence-form PDEs at a flat boundary

Given a uniformly elliptic block-diagonal divergence-form equation `-div(a ∇u) = f` on the upper
half-ball `B_R⁺` with `C²` coefficients `a`, `α`-Hölder `f`, and `u = 0` on `{x 0 = 0}`,
`TauCeti.PDE.exists_contDiffOn_two_holder_of_flat_boundary` yields a classical `C²` representative
on `B_{R/4}⁺` whose value, gradient, and `α`-Hölder Hessian extend continuously to the boundary.
-/

public section

noncomputable section

open Filter InnerProductSpace LineDeriv Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE
open MongeAmpere (ballOpen reflect0 reflect0_apply_zero)
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Elementary Hölder algebra, ellipticity, and hyperplane embedding helpers -/

section HolderHelpers

/-- Product of two bounded `α`-Hölder scalar functions on `S` is `α`-Hölder on `S`. -/
private theorem exists_holderOnWith_mul {X : Type*} [PseudoMetricSpace X]
    {α Kf Kg : ℝ≥0} {Mf Mg : ℝ} {S : Set X} {f g : X → ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : HolderOnWith Kf α f S) (hg : HolderOnWith Kg α g S)
    (hfb : ∀ x ∈ S, |f x| ≤ Mf) (hgb : ∀ x ∈ S, |g x| ≤ Mg) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ f x * g x) S := by
  refine ⟨(Kf * Mg + Mf * Kg).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have hfx := hf.dist_le hx hy; have hgx := hg.dist_le hx hy
  rw [Real.dist_eq] at hfx hgx
  calc |f x * g x - f y * g y|
      = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
        simpa only [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
    _ ≤ ((Kf : ℝ) * dist x y ^ (α : ℝ)) * Mg + Mf * ((Kg : ℝ) * dist x y ^ (α : ℝ)) :=
        add_le_add (mul_le_mul hfx (hgb x hx) (abs_nonneg _) (by positivity))
          (mul_le_mul (hfb y hy) hgx (abs_nonneg _) hMf)
    _ = ((Kf : ℝ) * Mg + Mf * (Kg : ℝ)) * dist x y ^ (α : ℝ) := by ring

/-- Reciprocal of a uniformly positive `α`-Hölder scalar function on `S` is `α`-Hölder on `S`. -/
private theorem exists_holderOnWith_inv {X : Type*} [PseudoMetricSpace X]
    {α Kg : ℝ≥0} {c : ℝ} {S : Set X} {g : X → ℝ}
    (hc : 0 < c) (hg : HolderOnWith Kg α g S) (hgc : ∀ x ∈ S, c ≤ g x) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ (g x)⁻¹) S := by
  refine ⟨((Kg : ℝ) / c ^ 2).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have hgx_pos : 0 < g x := hc.trans_le (hgc x hx); have hgy_pos : 0 < g y := hc.trans_le (hgc y hy)
  have hhd := hg.dist_le hx hy; rw [Real.dist_eq] at hhd
  rw [inv_sub_inv hgx_pos.ne' hgy_pos.ne', abs_div, abs_sub_comm,
    abs_of_pos (mul_pos hgx_pos hgy_pos)]
  calc |g x - g y| / (g x * g y)
      ≤ |g x - g y| / c ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by simpa [sq] using mul_le_mul (hgc x hx) (hgc y hy) hc.le hgx_pos.le)
    _ ≤ ((Kg : ℝ) * dist x y ^ (α : ℝ)) / c ^ 2 := div_le_div_of_nonneg_right hhd (by positivity)
    _ = ((Kg : ℝ) / c ^ 2) * dist x y ^ (α : ℝ) := by ring

/-- Finite sum of `α`-Hölder functions on `S` is `α`-Hölder on `S`. -/
private theorem exists_holderOnWith_sum {ι X F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] {α : ℝ≥0} {S : Set X} (s : Finset ι) (f : ι → X → F)
    (hf : ∀ i ∈ s, ∃ K : ℝ≥0, HolderOnWith K α (f i) S) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp⟩
  | @insert a t ha ih =>
    obtain ⟨Ka, hKa⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨Kt, hKt⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨Ka + Kt, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    simpa only [Finset.sum_insert ha, Pi.add_apply] using (hKa.add hKt).dist_le hx hy

/-- Scalar multiple of a constant vector by an `α`-Hölder scalar function is `α`-Hölder. -/
private theorem exists_holderOnWith_smul_const {X F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {α Kf : ℝ≥0} {S : Set X} {f : X → ℝ}
    (hf : HolderOnWith Kf α f S) (v : F) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ f x • v) S := by
  refine ⟨((Kf : ℝ) * ‖v‖).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hd := hf.dist_le hx hy; rw [Real.dist_eq] at hd
  calc |f x - f y| * ‖v‖ ≤ ((Kf : ℝ) * dist x y ^ (α : ℝ)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = ((Kf : ℝ) * ‖v‖) * dist x y ^ (α : ℝ) := by ring

/-- A `C¹` function on `ball 0 R` is bounded and `α`-Hölder on `closedBall 0 r` (`r < R`). -/
private theorem exists_holderOnWith_bdd_of_contDiffOn_one {m : ℕ} {r R : ℝ} {α : ℝ≥0}
    (hrR : r < R) (hα1 : α ≤ 1) {h : Euc m → ℝ}
    (hh : ContDiffOn ℝ 1 h (ball (0 : Euc m) R)) :
    ∃ K : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
      HolderOnWith K α h (closedBall (0 : Euc m) r) ∧
      ∀ x ∈ closedBall (0 : Euc m) r, |h x| ≤ M := by
  have hsub : closedBall (0 : Euc m) r ⊆ ball (0 : Euc m) R := closedBall_subset_ball hrR
  have hc0 : ContinuousOn h (closedBall (0 : Euc m) r) := hh.continuousOn.mono hsub
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Euc m) r).exists_bound_of_continuousOn hc0
  have hfd_cont : ContinuousOn (fderiv ℝ h) (closedBall (0 : Euc m) r) :=
    (hh.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Euc m) r).exists_bound_of_continuousOn hfd_cont
  have hlip : LipschitzOnWith (max M1 0).toNNReal h (closedBall (0 : Euc m) r) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hh.differentiableOn one_ne_zero x (hsub hx)).differentiableAt
        (isOpen_ball.mem_nhds (hsub hx)))
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M1 0)]
        exact (hM1 x hx).trans (le_max_left M1 0))
      (convex_closedBall 0 r)
  have hhol : HolderOnWith ((max M1 0).toNNReal * (2 * r).toNNReal ^ ((1 : ℝ≥0) - α : ℝ))
      α h (closedBall (0 : Euc m) r) :=
    hlip.holderOnWith.of_le (D := (2 * r).toNNReal) (fun x hx y hy ↦ by
      have hdist : dist x y ≤ 2 * r := by
        have htri := dist_triangle x 0 y
        rw [dist_comm 0 y] at htri
        have hx' : dist x 0 ≤ r := mem_closedBall.1 hx
        have hy' : dist y 0 ≤ r := mem_closedBall.1 hy
        linarith
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hdist.trans (Real.le_coe_toNNReal _))) hα1
  refine ⟨_, max M0 0, le_max_right M0 0, hhol, fun x hx ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (hM0 x hx).trans (le_max_left M0 0)

/-- An `α`-Hölder function on a bounded set containing a point is uniformly bounded there. -/
private theorem exists_bound_of_holderOnWith_ball {X : Type*} [PseudoMetricSpace X]
    {α K : ℝ≥0} {x₀ : X} {r : ℝ} {S : Set X} {f : X → ℝ}
    (hr : 0 < r) (hx₀ : x₀ ∈ S) (hS : S ⊆ closedBall x₀ r) (hf : HolderOnWith K α f S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, |f x| ≤ M := by
  refine ⟨|f x₀| + (K : ℝ) * r ^ (α : ℝ), by positivity, fun x hx ↦ ?_⟩
  have hd := hf.dist_le hx hx₀
  rw [Real.dist_eq] at hd
  have hdx : dist x x₀ ≤ r := mem_closedBall.1 (hS hx)
  have hpow : dist x x₀ ^ (α : ℝ) ≤ r ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg hdx α.coe_nonneg
  have h1 := abs_sub_abs_le_abs_sub (f x) (f x₀)
  have h2 : (K : ℝ) * dist x x₀ ^ (α : ℝ) ≤ (K : ℝ) * r ^ (α : ℝ) :=
    mul_le_mul_of_nonneg_left hpow K.coe_nonneg
  linarith

/-- Uniform ellipticity implies `lam ≤ a x 0 0` pointwise on `s`. -/
private theorem a00_lower_bound {m : ℕ} {s : Set (Euc m)}
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn s a lam Lam) {x : Euc m} (hx : x ∈ s) :
    lam ≤ a x 0 0 := by
  have hq := ha_ue.lower_bound hx (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
  have h1 : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by simp
  have h2 : (a x).toQuadraticForm' (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      a x 0 0 := by
    simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, EuclideanSpace.single,
      Pi.single_apply]
  rw [h1, one_pow, mul_one, h2] at hq
  exact hq

/-- Coordinate expansion of `matrixBilinearForm A (∇ φ x) v` using directional derivatives. -/
private theorem matrixBilinearForm_grad_eq_sum {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {φ : Euc m → ℝ} {x : Euc m}
    (hφ : DifferentiableAt ℝ φ x) (v : Euc m) :
    matrixBilinearForm A (∇ φ x) v =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        lineDeriv ℝ φ x (EuclideanSpace.single i 1) *
          (A i j * ⟪v, EuclideanSpace.single j 1⟫_ℝ) := by
  simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (∇ φ x) i = lineDeriv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [hφ.lineDeriv_eq_fderiv, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  have h2 : v j = ⟪v, EuclideanSpace.single j 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1, h2]

/-- Isometric embedding `ℝᵐ → ℝ^{m+1}` placing `0` in coordinate `0`. -/
private def embed0 (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) : Euc m :=
  WithLp.toLp 2 (Fin.cons (0 : ℝ) (WithLp.ofLp y'))

private theorem embed0_apply_zero (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) :
    embed0 m y' 0 = 0 := rfl

private theorem embed0_apply_succ (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    embed0 m y' k.succ = y' k := rfl

private theorem norm_embed0 (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) :
    ‖embed0 m y'‖ = ‖y'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_succ]
  simp [embed0_apply_zero, embed0_apply_succ]

private theorem isometry_embed0 (m : ℕ) : Isometry (embed0 m) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : embed0 m y₁ - embed0 m y₂ = embed0 m (y₁ - y₂) := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [embed0_apply_zero]
    · simp [embed0_apply_succ]
  rw [hsub, norm_embed0]

private theorem embed0_tail_eq_self {m : ℕ} {x : Euc m} (hx0 : x 0 = 0) :
    embed0 m (WithLp.toLp 2 fun k : Fin m ↦ x k.succ) = x := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact hx0.symm
  · rfl

end HolderHelpers

/-! ## Classical divergence integration by parts and a.e. PDE extraction -/

section WeakDivPDE

/-- Classical divergence `div(a ∇w)(x) = ∑ i j (∂_i a_{ij} ∂_j w + a_{ij} ∂_{ij} w)`. -/
private def divAw {m : ℕ} (a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (w : Euc m → ℝ) (x : Euc m) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
        fderiv ℝ w x (EuclideanSpace.single j 1) +
      a x i j *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))

/-- A `C²` function `w` on an open neighborhood `U` of compact `closure Ω` lifts to `W^{1,2}(Ω)`
and satisfies `energyFormH1 a 0 0 wW v = ∫_Ω (-divAw a w) * v` for all `v ∈ H¹₀(Ω)`. -/
private theorem energyFormH1_of_contDiffOn_two {m : ℕ} {Ω : Opens (Euc m)} {U : Set (Euc m)}
    (hΩ_cpt : IsCompact (closure (Ω : Set (Euc m)))) (hU : IsOpen U)
    (hclU : closure (Ω : Set (Euc m)) ⊆ U)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U)
    {w : Euc m → ℝ} (hw_cd : ContDiffOn ℝ 2 w U) :
    ∃ wW : W1p volume Ω 2,
      W1p.value wW =ᵐ[volume.restrict Ω] w ∧
      W1p.gradient wW =ᵐ[volume.restrict Ω] ∇ w ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 a 0 0 wW (v : W1p volume Ω 2) =
          ∫ x in Ω, (-divAw a w x) * W1p.value (v : W1p volume Ω 2) x := by
  have hΩU : (Ω : Set (Euc m)) ⊆ U := subset_closure.trans hclU
  obtain ⟨wW, hwW_val, hwW_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2)
      hU (hw_cd.of_le (by norm_num)) hΩ_cpt subset_closure hclU
  have ha_cont_mat : ContinuousOn a (closure (Ω : Set (Euc m))) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn.mono hclU
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω) :=
    memLp_energyIntegrand_of_continuousOn hΩ_cpt ha_cont_mat continuousOn_const continuousOn_const
  have hw_fd1_cd : ContDiffOn ℝ 1 (fderiv ℝ w) U :=
    hw_cd.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have hdiv_term_cont : ∀ i j : Fin (m + 1), ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single j 1) +
        a x i j *
          fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (closure (Ω : Set (Euc m))) := fun i j ↦
    ((((ha_cd i j).continuousOn_fderiv_of_isOpen hU le_rfl).mono hclU).clm_apply
      continuousOn_const |>.mul ((hw_fd1_cd.continuousOn.mono hclU).clm_apply
      continuousOn_const)).add
    (((ha_cd i j).continuousOn.mono hclU).mul
      ((((hw_fd1_cd.continuousOn_fderiv_of_isOpen hU le_rfl).mono hclU).clm_apply
        continuousOn_const).clm_apply continuousOn_const))
  have hdiv_cont : ContinuousOn (fun x ↦ -divAw a w x) (closure (Ω : Set (Euc m))) :=
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      hdiv_term_cont i j).neg
  have hF_mem : MemLp (fun x ↦ -divAw a w x) 2 (volume.restrict Ω) :=
    hdiv_cont.memLp_restrict_of_subset_isCompact hΩ_cpt Ω.isOpen.measurableSet subset_closure 2
  let F_lp : Lp ℝ 2 (volume.restrict Ω) := hF_mem.toLp (fun x ↦ -divAw a w x)
  have htest : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 a 0 0 wW (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, F_lp x * (φ : Euc m → ℝ) x := by
    intro φ
    have hL : energyFormH1 a 0 0 wW (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : Euc m → ℝ) x) (∇ w x) := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [hwW_grad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hgw hgp
      rw [W1p.gradient_ofTestFunctionₗ, hgw, hgp]
    have hR : ∫ x in Ω, F_lp x * (φ : Euc m → ℝ) x = ∫ x in Ω, (-divAw a w x) * (φ : Euc m → ℝ) x :=
      integral_congr_ae (hF_mem.coeFn_toLp.mono fun x hx ↦ congrArg (· * (φ : Euc m → ℝ) x) hx)
    rw [hL, hR]
    have hexpand : ∀ x ∈ (Ω : Set (Euc m)),
        matrixBilinearForm (a x) (∇ (φ : Euc m → ℝ) x) (∇ w x) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) *
              (a x i j * fderiv ℝ w x (EuclideanSpace.single j 1)) := fun x _ ↦ by
      rw [matrixBilinearForm_grad_eq_sum _ (φ.contDiff.differentiable (by simp) x)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_gradient_left]
    rw [setIntegral_congr_fun Ω.isOpen.measurableSet hexpand]
    have hint_ij : ∀ i j : Fin (m + 1),
        IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) *
          (a x i j * fderiv ℝ w x (EuclideanSpace.single j 1))) Ω volume := fun i j ↦ by
      have hld_c : Continuous (fun x ↦
          lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1)) := by
        have heq : (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1)) =
            fun x ↦ fderiv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) :=
          funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        rw [heq]
        exact ((φ.contDiff.fderiv_right (m := 1) (by simp)).continuous).clm_apply continuous_const
      exact ((hld_c.continuousOn.mul (((ha_cd i j).continuousOn.mono hclU).mul
        ((hw_fd1_cd.continuousOn.mono hclU).clm_apply continuousOn_const))).integrableOn_compact
        hΩ_cpt).mono_set subset_closure
    have hint_rhs_ij : ∀ i j : Fin (m + 1),
        IntegrableOn (fun x ↦ (φ : Euc m → ℝ) x *
          (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
              fderiv ℝ w x (EuclideanSpace.single j 1) +
            a x i j *
              fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
          Ω volume := fun i j ↦
      ((φ.contDiff.continuous.continuousOn.mul (hdiv_term_cont i j)).integrableOn_compact
        hΩ_cpt).mono_set subset_closure
    have hibp : ∀ i j : Fin (m + 1),
        ∫ x in Ω, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) *
          (a x i j * fderiv ℝ w x (EuclideanSpace.single j 1)) =
        -∫ x in Ω, (φ : Euc m → ℝ) x *
          (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
              fderiv ℝ w x (EuclideanSpace.single j 1) +
            a x i j *
              fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      intro i j
      let h : Euc m → ℝ := fun x ↦ a x i j * fderiv ℝ w x (EuclideanSpace.single j 1)
      let h' : Euc m → ℝ := fun x ↦
        fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ w x (EuclideanSpace.single j 1) +
          a x i j *
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      have hh_cd : ContDiffOn ℝ 1 h Ω :=
        ((ha_cd i j).mono hΩU).mul ((hw_fd1_cd.mono hΩU).clm_apply contDiffOn_const)
      have hh_fd : ∀ x ∈ (Ω : Set (Euc m)),
          fderiv ℝ h x (EuclideanSpace.single i 1) = h' x := fun x hx ↦ by
        have hda : HasFDerivAt (fun y ↦ a y i j) (fderiv ℝ (fun y ↦ a y i j) x) x :=
          ((ha_cd i j).differentiableOn one_ne_zero x (hΩU hx)
            |>.differentiableAt (hU.mem_nhds (hΩU hx))).hasFDerivAt
        have hdw : HasFDerivAt (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1))
            ((fderiv ℝ (fderiv ℝ w) x).flip (EuclideanSpace.single j 1)) x := by
          have hd1 : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
            (hw_fd1_cd.differentiableOn one_ne_zero x (hΩU hx)
              |>.differentiableAt (hU.mem_nhds (hΩU hx))).hasFDerivAt
          simpa using hd1.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
        have hprod : HasFDerivAt h _ x := hda.mul hdw
        rw [hprod.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply, h']
        ring
      have hweak_h : HasWeakLineDerivOn volume Ω h h' (EuclideanSpace.single i 1) := by
        refine ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hh_cd).hasWeakLineDerivOn
          (EuclideanSpace.single i 1)).congr_ae_deriv ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        simp only [innerSL_apply_apply, inner_gradient_left]
        exact hh_fd x hx
      have hfull := hweak_h.integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hsupp_ld : ∀ x ∉ (Ω : Set (Euc m)),
          lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) * h x = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : Euc m → ℝ) := fun hmem ↦ hx (φ.tsupport_subset hmem)
        have h0 : fderiv ℝ (φ : Euc m → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ hnot
        rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, h0, zero_apply, zero_mul]
      have hsupp_φ : ∀ x ∉ (Ω : Set (Euc m)), (φ : Euc m → ℝ) x * h' x = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : Euc m → ℝ) := fun hmem ↦ hx (φ.tsupport_subset hmem)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_ld,
        setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_φ]
      simpa only [smul_eq_mul] using hfull
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint_ij _ j, hibp]
    simp_rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ ↦ hint_rhs_ij _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_rhs_ij i j,
      ← integral_neg]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [divAw, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hall := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff F_lp wW).2 htest
  refine ⟨wW, hwW_val, hwW_grad, fun v ↦ (hall v).trans ?_⟩
  exact integral_congr_ae (hF_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only [F_lp]; rw [hx])

/-- From a `W^{2,2}` weak solution of `-div(a ∇u) = f` on `Ω₂ ≤ Ω₁` with `C¹` coefficients `a` and
locally integrable `f`, deduce the strong a.e. PDE on `Ω₂`. -/
private theorem ae_pde_of_wkp_two {m : ℕ} {Ω₁ Ω₂ : Opens (Euc m)} (hle : Ω₂ ≤ Ω₁)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Ω₂)
    {W : Wkp volume Ω₁ 2 2} {f : Euc m → ℝ}
    (hf_loc : LocallyIntegrableOn f Ω₂ volume)
    (hpde : ∀ φ : 𝓓(Ω₂, ℝ),
      ∫ x in Ω₂, matrixBilinearForm (a x) (∇ (φ : Euc m → ℝ) x)
        (W1p.gradient (Wkp.lowerOrder 1 W) x) =
      ∫ x in Ω₂, f x * (φ : Euc m → ℝ) x) :
    ∀ᵐ x ∂volume.restrict Ω₂,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
            ⟪W1p.gradient (Wkp.lowerOrder 1 W) x, EuclideanSpace.single j 1⟫_ℝ +
          a x i j *
            ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ)) + f x = 0 := by
  let g : Euc m → Euc m := W1p.gradient (Wkp.lowerOrder 1 W)
  let D : Euc m → (Euc m →L[ℝ] Euc m) := Wkp.iteratedGradient 1 W
  have hW_weak : HasWeakFDerivOn volume Ω₂ g D := by
    simpa only [Wkp.iteratedGradient_zero] using
      (Wkp.hasWeakFDerivOn_iteratedGradient 0 W).mono hle
  have hweak_ij : ∀ i j : Fin (m + 1),
      HasWeakLineDerivOn volume Ω₂
        (fun x ↦ a x i j * ⟪g x, EuclideanSpace.single j 1⟫_ℝ)
        (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
            ⟪g x, EuclideanSpace.single j 1⟫_ℝ +
          a x i j * ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
        (EuclideanSpace.single i 1) := fun i j ↦ by
    have hgj : HasWeakLineDerivOn volume Ω₂
        (fun x ↦ ⟪g x, EuclideanSpace.single j 1⟫_ℝ)
        (fun x ↦ ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
        (EuclideanSpace.single i 1) := by
      have h1 := (hW_weak.clm_comp (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))).hasWeakLineDerivOn
        (EuclideanSpace.single i 1)
      have he1 : (fun x ↦ (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) (g x)) =
          fun x ↦ ⟪g x, EuclideanSpace.single j 1⟫_ℝ :=
        funext fun x ↦ by simp only [innerSL_apply_apply]; exact real_inner_comm _ _
      have he2 : (fun x ↦ ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp (D x))
            (EuclideanSpace.single i 1)) =
          fun x ↦ ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ :=
        funext fun x ↦ by
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
          exact real_inner_comm _ _
      simpa only [he1, he2] using h1
    have hsm := hgj.contDiffOn_smul_of_ne_zero (ha_cd i j) one_ne_zero
    refine (hsm.congr_ae (ae_of_all _ fun _ ↦ rfl)).congr_ae_deriv (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul]
    ring
  let S : Euc m → ℝ := fun x ↦
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
          ⟪g x, EuclideanSpace.single j 1⟫_ℝ +
        a x i j * ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
  have hS_loc : LocallyIntegrableOn S Ω₂ volume := by
    have hsum_loc : ∀ (s : Finset (Fin (m + 1))) (F : Fin (m + 1) → Euc m → ℝ),
        (∀ i ∈ s, LocallyIntegrableOn (F i) Ω₂ volume) →
        LocallyIntegrableOn (fun x ↦ ∑ i ∈ s, F i x) Ω₂ volume := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (locallyIntegrableOn_const (0 : ℝ))
      | @insert a t ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a t, F i x) = fun x ↦ F a x + ∑ i ∈ t, F i x :=
          funext fun x ↦ Finset.sum_insert ha
        rw [h1]
        exact (hF a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    exact hsum_loc Finset.univ _ fun i _ ↦
      hsum_loc Finset.univ _ fun j _ ↦ (hweak_ij i j).locallyIntegrableOn_deriv
  have hzero := Ω₂.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hS_loc.add hf_loc)
    fun φ hφ_cd hφ_cpt hφ_supp ↦ by
      let ψ : 𝓓(Ω₂, ℝ) := ⟨φ, hφ_cd, hφ_cpt, hφ_supp⟩
      have hψ_coe : (ψ : Euc m → ℝ) = φ := rfl
      have hibp : ∀ i j : Fin (m + 1),
          ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) *
              (a x i j * ⟪g x, EuclideanSpace.single j 1⟫_ℝ) =
          -∫ x, φ x *
              (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
                  ⟪g x, EuclideanSpace.single j 1⟫_ℝ +
                a x i j * ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) :=
        fun i j ↦ by
          have h := (hweak_ij i j).integral_lineDeriv_smul_eq_neg_integral_smul ψ
          rw [hψ_coe] at h
          simpa only [smul_eq_mul] using h
      have hintL : ∀ i j : Fin (m + 1),
          Integrable (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i 1) *
            (a x i j * ⟪g x, EuclideanSpace.single j 1⟫_ℝ)) volume := fun i j ↦ by
        have hld_c : Continuous (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i 1)) := by
          have heq : (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i 1)) =
              fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
            funext fun x ↦ (hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
          rw [heq]
          exact ((hφ_cd.fderiv_right (m := 1) (by simp)).continuous).clm_apply continuous_const
        have htsupp_sub :
            tsupport (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i 1)) ⊆ tsupport φ := by
          intro x hx
          by_contra hnx
          have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnx
          have h0 : (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hev.eventuallyEq_nhds] with y hy
            have hfd0 : fderiv ℝ φ y = 0 := by
              rw [hy.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) y).fderiv
            rw [(hφ_cd.differentiable (by simp) y).lineDeriv_eq_fderiv, hfd0, zero_apply]
            rfl
          exact (notMem_tsupport_iff_eventuallyEq.2 h0) hx
        have hcs : HasCompactSupport (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i 1)) :=
          HasCompactSupport.of_support_subset_isCompact hφ_cpt.isCompact
            (subset_closure.trans htsupp_sub)
        simpa only [smul_eq_mul] using
          (hweak_ij i j).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport hld_c hcs
            (htsupp_sub.trans hφ_supp)
      have hintR : ∀ i j : Fin (m + 1),
          Integrable (fun x ↦ φ x *
            (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
                ⟪g x, EuclideanSpace.single j 1⟫_ℝ +
              a x i j * ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)) volume :=
        fun i j ↦ by
          simpa only [smul_eq_mul] using
            (hweak_ij i j).locallyIntegrableOn_deriv.integrable_smul_left_of_hasCompactSupport
              hφ_cd.continuous hφ_cpt hφ_supp
      have hintF : Integrable (fun x ↦ φ x * f x) volume := by
        simpa only [smul_eq_mul] using
          hf_loc.integrable_smul_left_of_hasCompactSupport hφ_cd.continuous hφ_cpt hφ_supp
      have hsum_eq :
          ∫ x, matrixBilinearForm (a x) (∇ φ x) (g x) = -∫ x, φ x * S x := by
        have hpt : ∀ x, matrixBilinearForm (a x) (∇ φ x) (g x) =
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              lineDeriv ℝ φ x (EuclideanSpace.single i 1) *
                (a x i j * ⟪g x, EuclideanSpace.single j 1⟫_ℝ) := fun x ↦
          matrixBilinearForm_grad_eq_sum (a x) (hφ_cd.differentiable (by simp) x) (g x)
        simp_rw [hpt]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hintL i j]
        simp_rw [integral_finsetSum _ fun j _ ↦ hintL _ j, hibp, Finset.sum_neg_distrib,
          ← integral_finsetSum _ fun j _ ↦ hintR _ j]
        rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hintR i j]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [S, Finset.mul_sum]
      have hL_full : ∫ x, matrixBilinearForm (a x) (∇ φ x) (g x) = ∫ x, φ x * f x := by
        have hsupp_L : ∀ x ∉ (Ω₂ : Set (Euc m)),
            matrixBilinearForm (a x) (∇ φ x) (g x) = 0 := fun x hx ↦ by
          have hnot : x ∉ tsupport φ := fun hmem ↦ hx (hφ_supp hmem)
          have h0 : ∇ φ x = 0 := by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
          rw [h0, map_zero, zero_apply]
        have hsupp_R : ∀ x ∉ (Ω₂ : Set (Euc m)), f x * φ x = 0 := fun x hx ↦ by
          have hnot : x ∉ tsupport φ := fun hmem ↦ hx (hφ_supp hmem)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_L]
        have hpde' : ∫ x in Ω₂, matrixBilinearForm (a x) (∇ φ x) (g x) =
            ∫ x in Ω₂, f x * φ x := hpde ψ
        rw [hpde', setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_R]
        exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
      have hS_int : Integrable (fun x ↦ φ x * S x) volume := by
        have heq : (fun x ↦ φ x * S x) = fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            φ x * (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
                ⟪g x, EuclideanSpace.single j 1⟫_ℝ +
              a x i j * ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) :=
          funext fun x ↦ by simp only [S, Finset.mul_sum]
        rw [heq]
        exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hintR i j
      have hcomb : ∫ x, φ x • (S + f) x = (∫ x, φ x * S x) + ∫ x, φ x * f x := by
        have heq : (fun x ↦ φ x • (S + f) x) = fun x ↦ φ x * S x + φ x * f x :=
          funext fun x ↦ by simp only [Pi.add_apply, smul_eq_mul, mul_add]
        rw [heq, integral_add hS_int hintF]
      rw [hcomb]
      linarith
  exact (ae_restrict_iff' Ω₂.isOpen.measurableSet).2 hzero

end WeakDivPDE

/-! ## Corrector construction and flat-boundary `C^{2,α}` regularity -/

section FlatPoissonMain

/-- Step 1 (purely analytic): build a global `C^{2,α}` corrector `w₀` vanishing on `{x 0 = 0}`
such that `divAw a w₀` is `α`-Hölder on `closedBall 0 r₁` and `f + divAw a w₀ = 0` on
`ball 0 r₁ ∩ {x 0 = 0}`. -/
private theorem exists_tangential_corrector_of_flat {m : ℕ} {R r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : Euc m) R) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) (ball (0 : Euc m) R))
    {f : Euc m → ℝ} {Kf : ℝ≥0}
    (hf_hol : HolderOnWith Kf α f (ball (0 : Euc m) R ∩ {x | 0 ≤ x 0})) :
    ∃ (w₀ : Euc m → ℝ) (Kw₂ Kd : ℝ≥0),
      ContDiff ℝ 2 w₀ ∧
      (∀ x, x 0 = 0 → w₀ x = 0) ∧
      HolderWith Kw₂ α (iteratedFDeriv ℝ 2 w₀) ∧
      HolderOnWith Kd α (divAw a w₀) (closedBall (0 : Euc m) r₁) ∧
      (∀ x ∈ ball (0 : Euc m) r₁, x 0 = 0 → f x + divAw a w₀ x = 0) := by
  let Sm : Set (EuclideanSpace ℝ (Fin m)) := closedBall 0 r₁
  have hembed_maps : MapsTo (embed0 m) Sm (ball (0 : Euc m) R ∩ {x | 0 ≤ x 0}) := fun y' hy' ↦ by
    refine ⟨?_, by simp [embed0_apply_zero]⟩
    rw [mem_ball, dist_zero_right, norm_embed0]
    exact lt_of_le_of_lt (by simpa [Sm, mem_closedBall, dist_zero_right] using hy') hr₁R
  have hf_embed_hol : HolderOnWith Kf α (fun y' ↦ f (embed0 m y')) Sm :=
    HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [← (isometry_embed0 m).dist_eq]
      exact hf_hol.dist_le (hembed_maps hy₁) (hembed_maps hy₂)
  obtain ⟨Mf0, hMf0, hf_embed_bdd⟩ :=
    exists_bound_of_holderOnWith_ball hr₁ (mem_closedBall_self hr₁.le) subset_rfl hf_embed_hol
  obtain ⟨Ka00, _, _, ha00_hol, _⟩ :=
    exists_holderOnWith_bdd_of_contDiffOn_one hr₁R hα1.le ((ha_cd 0 0).of_le (by norm_num))
  have ha00_embed_hol : HolderOnWith Ka00 α (fun y' ↦ a (embed0 m y') 0 0) Sm :=
    HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [← (isometry_embed0 m).dist_eq]
      exact ha00_hol.dist_le
        (by simpa [Sm, mem_closedBall, dist_zero_right, norm_embed0] using hy₁)
        (by simpa [Sm, mem_closedBall, dist_zero_right, norm_embed0] using hy₂)
  have ha00_embed_ge : ∀ y' ∈ Sm, lam ≤ a (embed0 m y') 0 0 := fun y' hy' ↦
    a00_lower_bound ha_ue (hembed_maps hy').1
  obtain ⟨Kinv, hinv_hol⟩ := exists_holderOnWith_inv ha_ue.pos ha00_embed_hol ha00_embed_ge
  let g₀ : EuclideanSpace ℝ (Fin m) → ℝ := fun y' ↦ -f (embed0 m y') / a (embed0 m y') 0 0
  have hf_neg : HolderOnWith Kf α (fun y' ↦ -f (embed0 m y')) Sm :=
    HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [dist_neg_neg]
      exact hf_embed_hol.dist_le hy₁ hy₂
  obtain ⟨Kg, hg₀_hol⟩ := exists_holderOnWith_mul hMf0 (inv_nonneg.2 ha_ue.pos.le)
    hf_neg hinv_hol
    (fun y' hy' ↦ by simpa only [abs_neg] using hf_embed_bdd y' hy')
    (fun y' hy' ↦ by
      have hp : 0 < a (embed0 m y') 0 0 := ha_ue.pos.trans_le (ha00_embed_ge y' hy')
      rw [abs_of_pos (inv_pos.2 hp)]
      exact inv_anti₀ ha_ue.pos (ha00_embed_ge y' hy'))
  have hg₀_eq : (fun y' ↦ -f (embed0 m y') * (a (embed0 m y') 0 0)⁻¹) = g₀ :=
    funext fun y' ↦ by simp only [g₀, div_eq_mul_inv]
  rw [hg₀_eq] at hg₀_hol
  let Mg : ℝ := Mf0 / lam
  have hMg : 0 ≤ Mg := div_nonneg hMf0 ha_ue.pos.le
  have hg₀_bdd : ∀ y' ∈ Sm, |g₀ y'| ≤ Mg := fun y' hy' ↦ by
    have hp : 0 < a (embed0 m y') 0 0 := ha_ue.pos.trans_le (ha00_embed_ge y' hy')
    simp only [g₀, Mg, abs_div, abs_neg, abs_of_pos hp]
    exact div_le_div₀ hMf0 (hf_embed_bdd y' hy') ha_ue.pos (ha00_embed_ge y' hy')
  obtain ⟨g_ext, hg_hol, hg_bdd, hg_eq⟩ :=
    exists_holderWith_extension hα hα1.le hMg hg₀_hol hg₀_bdd
  obtain ⟨C₁, C₂, C₃, hcorr⟩ := exists_euclideanTangentialCorrector_bounds m
  obtain ⟨hw₀_cd, hw₀_zero, hw₀_fd1_zero, hw₀_fd2_zero, _, _, hw₀_bdd2, hw₀_hol2⟩ :=
    hcorr hα hα1.le hMg hg_bdd hg_hol
  let w₀ : Euc m → ℝ := euclideanTangentialCorrector g_ext
  have hdiv_hol : ∃ Kd : ℝ≥0, HolderOnWith Kd α (divAw a w₀) (closedBall (0 : Euc m) r₁) := by
    refine exists_holderOnWith_sum Finset.univ _ fun i _ ↦
      exists_holderOnWith_sum Finset.univ _ fun j _ ↦ ?_
    have hda_cd1 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1))
        (ball (0 : Euc m) R) :=
      ((ha_cd i j).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).clm_apply contDiffOn_const
    obtain ⟨Kda, Mda, hMda, hda_hol, hda_bdd⟩ :=
      exists_holderOnWith_bdd_of_contDiffOn_one hr₁R hα1.le hda_cd1
    have hdw_cd1 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ w₀ x (EuclideanSpace.single j 1))
        (ball (0 : Euc m) R) :=
      ((hw₀_cd.fderiv_right (m := 1) (by norm_num)).contDiffOn).clm_apply contDiffOn_const
    obtain ⟨Kdw, Mdw, hMdw, hdw_hol, hdw_bdd⟩ :=
      exists_holderOnWith_bdd_of_contDiffOn_one hr₁R hα1.le hdw_cd1
    obtain ⟨K1, hK1⟩ := exists_holderOnWith_mul hMda hMdw hda_hol hdw_hol hda_bdd hdw_bdd
    obtain ⟨Ka, Ma, hMa, ha_hol, ha_bdd⟩ :=
      exists_holderOnWith_bdd_of_contDiffOn_one hr₁R hα1.le ((ha_cd i j).of_le (by norm_num))
    let v2 : Fin 2 → Euc m := ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hv2_prod : ∏ k : Fin 2, ‖v2 k‖ = 1 := by simp [v2, Fin.prod_univ_two]
    have hddw_hol : HolderOnWith (C₃ * Kg) α
        (fun x ↦ fderiv ℝ (fderiv ℝ w₀) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) (closedBall (0 : Euc m) r₁) := by
      refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
      rw [Real.dist_eq]
      have hval : fderiv ℝ (fderiv ℝ w₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ w₀) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (iteratedFDeriv ℝ 2 w₀ x - iteratedFDeriv ℝ 2 w₀ y) v2 := by
        simp [v2, iteratedFDeriv_two_apply]
      rw [hval]
      calc ‖(iteratedFDeriv ℝ 2 w₀ x - iteratedFDeriv ℝ 2 w₀ y) v2‖
          ≤ ‖iteratedFDeriv ℝ 2 w₀ x - iteratedFDeriv ℝ 2 w₀ y‖ * ∏ k : Fin 2, ‖v2 k‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = dist (iteratedFDeriv ℝ 2 w₀ x) (iteratedFDeriv ℝ 2 w₀ y) := by
            rw [hv2_prod, mul_one, dist_eq_norm]
        _ ≤ ((C₃ * Kg : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := hw₀_hol2.dist_le x y
    have hddw_bdd : ∀ x ∈ closedBall (0 : Euc m) r₁,
        |fderiv ℝ (fderiv ℝ w₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
          (C₂ : ℝ) * Mg := fun x _ ↦ by
      have hval : fderiv ℝ (fderiv ℝ w₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          iteratedFDeriv ℝ 2 w₀ x v2 := by simp [v2, iteratedFDeriv_two_apply]
      rw [hval, ← Real.norm_eq_abs]
      calc ‖iteratedFDeriv ℝ 2 w₀ x v2‖
          ≤ ‖iteratedFDeriv ℝ 2 w₀ x‖ * ∏ k : Fin 2, ‖v2 k‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 w₀ x‖ := by rw [hv2_prod, mul_one]
        _ ≤ (C₂ : ℝ) * Mg := hw₀_bdd2 x
    obtain ⟨K2, hK2⟩ := exists_holderOnWith_mul hMa (by positivity) ha_hol hddw_hol ha_bdd hddw_bdd
    exact ⟨K1 + K2, hK1.add hK2⟩
  obtain ⟨Kd, hKd⟩ := hdiv_hol
  have hf₁_zero : ∀ x ∈ ball (0 : Euc m) r₁, x 0 = 0 → f x + divAw a w₀ x = 0 := fun x hx hx0 ↦ by
    let y' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ x k.succ
    have hy'_mem : y' ∈ Sm := by
      have hne : embed0 m y' = x := embed0_tail_eq_self hx0
      rw [mem_closedBall, dist_zero_right, ← norm_embed0, hne]
      exact le_of_lt (by simpa [mem_ball, dist_zero_right] using hx)
    have hdiv_x : divAw a w₀ x = a x 0 0 * g_ext y' := by
      simp only [divAw, w₀, hw₀_fd1_zero x hx0, zero_apply, mul_zero, zero_add,
        hw₀_fd2_zero x hx0]
      trans ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i = 0 ∧ j = 0 then a x 0 0 * g_ext y' else 0
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i = 0 ∧ j = 0
        · rcases h with ⟨rfl, rfl⟩; simp [y']
        · simp [h]
      · simp [ite_and]
    have ha00_ne : a x 0 0 ≠ 0 :=
      (ha_ue.pos.trans_le (a00_lower_bound ha_ue (ball_subset_ball hr₁R.le hx))).ne'
    have hgx : g_ext y' = -f x / a x 0 0 := by
      rw [hg_eq y' hy'_mem]
      simp only [g₀, y', embed0_tail_eq_self hx0]
    rw [hdiv_x, hgx]
    field_simp [ha00_ne]
    ring
  exact ⟨w₀, C₃ * Kg, Kd, hw₀_cd, hw₀_zero, hw₀_hol2, hKd, hf₁_zero⟩

/-- Product of a bounded continuous function and an `L¹(s)` function is integrable on `s`. -/
private theorem integrableOn_mul_of_bdd {m : ℕ} {s : Set (Euc m)} (hs : MeasurableSet s)
    {h g : Euc m → ℝ} {M : ℝ} (hhc : ContinuousOn h s) (hhb : ∀ x ∈ s, |h x| ≤ M)
    (hg : Integrable g (volume.restrict s)) :
    IntegrableOn (fun x ↦ h x * g x) s volume := by
  refine (hg.norm.const_mul M).mono'
    ((hhc.aestronglyMeasurable hs).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  calc ‖h x * g x‖ = |h x| * ‖g x‖ := by rw [norm_mul, Real.norm_eq_abs]
    _ ≤ M * ‖g x‖ := mul_le_mul_of_nonneg_right (hhb x hx) (norm_nonneg _)

/-- Subtracting a `C²` lift `w₀_W` from a weak solution `u₁` shifts the RHS by `divAw a w₀`. -/
private theorem exists_w1p_sub_pde {m : ℕ} {Ω : Opens (Euc m)} {U : Set (Euc m)}
    (hΩ_cpt : IsCompact (closure (Ω : Set (Euc m)))) (hU : IsOpen U)
    (hclU : closure (Ω : Set (Euc m)) ⊆ U)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U)
    {f w₀ : Euc m → ℝ}
    (hfin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc m))))
    (hfc : ContinuousOn f Ω) (hfb_ex : ∃ Mf, ∀ x ∈ (Ω : Set (Euc m)), |f x| ≤ Mf)
    (hgc : ContinuousOn (divAw a w₀) Ω)
    (hgb_ex : ∃ Md, ∀ x ∈ (Ω : Set (Euc m)), |divAw a w₀ x| ≤ Md)
    (hw₀_cd : ContDiffOn ℝ 2 w₀ U) {u₁ : W1p volume Ω 2}
    (h₁ : ∀ v : W1p0 volume Ω 2,
      energyFormH1 a 0 0 u₁ (v : W1p volume Ω 2) =
        ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) :
    ∃ w₀_W : W1p volume Ω 2,
      W1p.value w₀_W =ᵐ[volume.restrict Ω] w₀ ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 a 0 0 (u₁ - w₀_W) (v : W1p volume Ω 2) =
          ∫ x in Ω, (f x + divAw a w₀ x) * W1p.value (v : W1p volume Ω 2) x := by
  rcases hfb_ex with ⟨Mf, hfb⟩
  rcases hgb_ex with ⟨Md, hgb⟩
  have hcoeff := memLp_energyIntegrand_of_continuousOn (mu := volume) (Omega := Ω)
    (b := (0 : Euc m → Euc m)) (c := (0 : Euc m → ℝ)) hΩ_cpt
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn.mono hclU)
    continuousOn_const continuousOn_const
  rcases energyFormH1_of_contDiffOn_two (Ω := Ω) hΩ_cpt hU hclU ha_cd hw₀_cd with
    ⟨w₀_W, hw₀_val, -, hw₀_pde⟩
  refine ⟨w₀_W, hw₀_val, fun v ↦ ?_⟩
  have hv_i : Integrable (W1p.value (v : W1p volume Ω 2)) (volume.restrict Ω) :=
    (Lp.memLp _).integrable one_le_two
  have hf_int := integrableOn_mul_of_bdd Ω.isOpen.measurableSet hfc hfb hv_i
  have hg_int := integrableOn_mul_of_bdd Ω.isOpen.measurableSet
    (show ContinuousOn (fun x ↦ -divAw a w₀ x) Ω from hgc.neg)
    (fun x hx ↦ by rw [abs_neg]; exact hgb x hx) hv_i
  calc energyFormH1 a 0 0 (u₁ - w₀_W) (v : W1p volume Ω 2)
      = energyFormH1 a 0 0 u₁ (v : W1p volume Ω 2) -
          energyFormH1 a 0 0 w₀_W (v : W1p volume Ω 2) :=
        energyFormH1_sub_left hcoeff u₁ (v : W1p volume Ω 2) w₀_W
    _ = (∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) -
          (∫ x in Ω, (-divAw a w₀ x) * W1p.value (v : W1p volume Ω 2) x) :=
        congrArg₂ (· - ·) (h₁ v) (hw₀_pde v)
    _ = ∫ x in Ω, (f x * W1p.value (v : W1p volume Ω 2) x -
          (-divAw a w₀ x) * W1p.value (v : W1p volume Ω 2) x) := (integral_sub hf_int hg_int).symm
    _ = ∫ x in Ω, (f x + divAw a w₀ x) * W1p.value (v : W1p volume Ω 2) x :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by ring

/-- Step 2a (Sobolev PDE subtraction): lift `w₀` to `w₀_W ∈ W^{1,2}(B_{r₁}⁺)` and verify the weak
PDE for `W1p.restrictL hle u - w₀_W`. -/
private theorem exists_flat_vanish_pde {m : ℕ} {R r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) {α : ℝ≥0} (hα : 0 < α)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) (ball (0 : Euc m) R))
    {f w₀ : Euc m → ℝ} {Kf Kd : ℝ≥0}
    (hf_hol : HolderOnWith Kf α f (ball (0 : Euc m) R ∩ {x | 0 ≤ x 0}))
    (hw₀_cd : ContDiff ℝ 2 w₀)
    (hKd : HolderOnWith Kd α (divAw a w₀) (closedBall (0 : Euc m) r₁))
    {u : W1p volume (halfBallOpen m R) 2}
    (hu : ∀ v : W1p0 volume (halfBallOpen m R) 2,
      energyFormH1 a 0 0 u (v : W1p volume (halfBallOpen m R) 2) =
        ∫ x in halfBallOpen m R, f x * W1p.value (v : W1p volume (halfBallOpen m R) 2) x)
    (hle : halfBallOpen m r₁ ≤ halfBallOpen m R) :
    ∃ w₀_W : W1p volume (halfBallOpen m r₁) 2,
      W1p.value w₀_W =ᵐ[volume.restrict (halfBallOpen m r₁)] w₀ ∧
      ∀ v : W1p0 volume (halfBallOpen m r₁) 2,
        energyFormH1 a 0 0 (W1p.restrictL hle u - w₀_W) (v : W1p volume (halfBallOpen m r₁) 2) =
          ∫ x in halfBallOpen m r₁,
            (f x + divAw a w₀ x) * W1p.value (v : W1p volume (halfBallOpen m r₁) 2) x := by
  have hcl_sub : closure (halfBallOpen m r₁ : Set (Euc m)) ⊆ ball (0 : Euc m) R :=
    (closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball hr₁R)
  have hcl_cpt : IsCompact (closure (halfBallOpen m r₁ : Set (Euc m))) :=
    (isCompact_closedBall (0 : Euc m) r₁).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall)
  have hfin : IsFiniteMeasure (volume.restrict (halfBallOpen m r₁ : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : Euc m))).ne
      (measure_mono (inter_subset_left : (halfBallOpen m r₁ : Set (Euc m)) ⊆ ball 0 r₁)))
  have hfb_ex : ∃ Mf, ∀ x ∈ (halfBallOpen m r₁ : Set (Euc m)), |f x| ≤ Mf := by
    obtain ⟨Mf, -, hfb⟩ := exists_bound_of_holderOnWith_ball hr₁
      (show (0 : Euc m) ∈ ball 0 r₁ ∩ {x | 0 ≤ x 0} from ⟨mem_ball_self hr₁, by simp⟩)
      (inter_subset_left.trans ball_subset_closedBall)
      (hf_hol.mono fun _ hx ↦ ⟨ball_subset_ball hr₁R.le hx.1, hx.2⟩)
    exact ⟨Mf, fun x hx ↦ hfb x ⟨hx.1, show (0 : ℝ) ≤ _ from le_of_lt hx.2⟩⟩
  have hfc : ContinuousOn f (halfBallOpen m r₁) :=
    (hf_hol.continuousOn hα).mono fun _ (hx : _ ∈ (halfBallOpen m r₁ : Set (Euc m))) ↦
      ⟨ball_subset_ball hr₁R.le hx.1, show (0 : ℝ) ≤ _ from le_of_lt hx.2⟩
  have hgb_ex : ∃ Md, ∀ x ∈ (halfBallOpen m r₁ : Set (Euc m)), |divAw a w₀ x| ≤ Md := by
    obtain ⟨Md, -, hdb⟩ := exists_bound_of_holderOnWith_ball hr₁
      (mem_closedBall_self hr₁.le) subset_rfl hKd
    exact ⟨Md, fun x hx ↦ hdb x (ball_subset_closedBall hx.1)⟩
  have hgc : ContinuousOn (divAw a w₀) (halfBallOpen m r₁) :=
    (hKd.continuousOn hα).mono (inter_subset_left.trans ball_subset_closedBall)
  exact exists_w1p_sub_pde (Ω := halfBallOpen m r₁) hcl_cpt isOpen_ball hcl_sub ha_cd hfin hfc
    hfb_ex hgc hgb_ex hw₀_cd.contDiffOn (energyFormH1_restrictL_eq_setIntegral hle hu)

/-- Cutoff of a `C²` function vanishing on `{x 0 = 0}` lies in `W^{1,2}_0(B_{r₁}⁺)`. -/
private theorem exists_w1p0_mul_of_flat_zero {m : ℕ} {r₁ : ℝ}
    {w₀ ψ : Euc m → ℝ} (hw₀_cd : ContDiff ℝ 2 w₀) (hw₀_zero : ∀ x, x 0 = 0 → w₀ x = 0)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : tsupport ψ ⊆ ball (0 : Euc m) r₁) :
    ∃ v : W1p0 volume (halfBallOpen m r₁) 2,
      W1p.value (v : W1p volume (halfBallOpen m r₁) 2) =ᵐ[volume.restrict (halfBallOpen m r₁)]
        fun x ↦ ψ x * w₀ x := by
  have hcl_cpt : IsCompact (closure (halfBallOpen m r₁ : Set (Euc m))) :=
    (isCompact_closedBall (0 : Euc m) r₁).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall)
  rcases W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := halfBallOpen m r₁) (p := 2) isOpen_univ
    ((hψ_cd.of_le (by simp)).mul (hw₀_cd.of_le (by norm_num))).contDiffOn
    hcl_cpt subset_closure (subset_univ _) with ⟨vw, hvw_val, -⟩
  have hvw_mem : vw ∈ w1p0Submodule volume (halfBallOpen m r₁) 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (isBounded_ball.subset inter_subset_left)
      (hψ_cd.continuous.mul hw₀_cd.continuous).continuousOn (fun x hx ↦ ?_) hvw_val
    have hx0_nn : 0 ≤ x 0 :=
      (closure_minimal (inter_subset_right.trans fun _ hz ↦ le_of_lt hz)
        (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous)) hx.1
    by_cases hx0 : x 0 = 0
    · simp [hw₀_zero x hx0]
    · have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nn (Ne.symm hx0)
      have hnx_ball : x ∉ ball (0 : Euc m) r₁ := fun hb ↦
        hx.2 ((halfBallOpen m r₁).isOpen.interior_eq.symm ▸ ⟨hb, hx0_pos⟩)
      have hnx_supp : x ∉ tsupport ψ := fun hs ↦ hnx_ball (hψ_supp hs)
      simp [image_eq_zero_of_notMem_tsupport hnx_supp]
  exact ⟨⟨vw, hvw_mem⟩, hvw_val⟩

/-- Difference of two `W^{1,2}_0(Ω)` cutoff representatives matches the cutoff of `u₁ - u₂`. -/
private theorem exists_w1p0_sub {m : ℕ} {Ω : Opens (Euc m)} {u₁ u₂ : W1p volume Ω 2}
    {ψ w₀ : Euc m → ℝ}
    (h₁ : ∃ v₁ : W1p0 volume Ω 2,
      W1p.value (v₁ : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x ↦ ψ x * W1p.value u₁ x)
    (h₂ : ∃ v₂ : W1p0 volume Ω 2,
      W1p.value (v₂ : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x ↦ ψ x * w₀ x)
    (hw : W1p.value u₂ =ᵐ[volume.restrict Ω] w₀) :
    ∃ v : W1p0 volume Ω 2,
      W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
        fun x ↦ ψ x * W1p.value (u₁ - u₂) x := by
  rcases h₁ with ⟨v₁, hv₁⟩
  rcases h₂ with ⟨v₂, hv₂⟩
  refine ⟨⟨(v₁ : W1p volume Ω 2) - (v₂ : W1p volume Ω 2),
    (w1p0Submodule volume Ω 2).toSubmodule.sub_mem v₁.2 v₂.2⟩, ?_⟩
  have hsub1 := W1p.value_sub_ae (mu := volume) (Omega := Ω) (p := 2)
    (v₁ : W1p volume Ω 2) (v₂ : W1p volume Ω 2)
  have hsub2 := W1p.value_sub_ae (mu := volume) (Omega := Ω) (p := 2) u₁ u₂
  filter_upwards [hsub1, hv₁, hv₂, hsub2, hw] with x h1 h2 h3 h4 h5
  have h1' : W1p.value ((v₁ : W1p volume Ω 2) - (v₂ : W1p volume Ω 2)) x =
      W1p.value (v₁ : W1p volume Ω 2) x - W1p.value (v₂ : W1p volume Ω 2) x := h1
  have h4' : W1p.value (u₁ - u₂) x = W1p.value u₁ x - W1p.value u₂ x := h4
  calc W1p.value ((v₁ : W1p volume Ω 2) - (v₂ : W1p volume Ω 2)) x
      = W1p.value (v₁ : W1p volume Ω 2) x - W1p.value (v₂ : W1p volume Ω 2) x := h1'
    _ = ψ x * W1p.value u₁ x - ψ x * w₀ x := congrArg₂ (· - ·) h2 h3
    _ = ψ x * (W1p.value u₁ x - W1p.value u₂ x) := by rw [← h5]; ring
    _ = ψ x * W1p.value (u₁ - u₂) x := congrArg (ψ x * ·) h4'.symm

/-- Step 2b (boundary vanishing preservation): subtracting a `C²` corrector `w₀` vanishing on
`{x 0 = 0}` preserves the `hu0` boundary vanishing hypothesis on `halfBallOpen m r₁`. -/
private theorem exists_flat_vanish_hu0 {m : ℕ} {R r₁ : ℝ} (hr₁R : r₁ < R)
    {w₀ : Euc m → ℝ} (hw₀_cd : ContDiff ℝ 2 w₀) (hw₀_zero : ∀ x, x 0 = 0 → w₀ x = 0)
    {u : W1p volume (halfBallOpen m R) 2}
    (hu0 : ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Euc m) R →
      ∃ v : W1p0 volume (halfBallOpen m R) 2,
        W1p.value (v : W1p volume (halfBallOpen m R) 2) =ᵐ[volume.restrict (halfBallOpen m R)]
          fun x ↦ ψ x * W1p.value u x)
    (hle : halfBallOpen m r₁ ≤ halfBallOpen m R)
    {w₀_W : W1p volume (halfBallOpen m r₁) 2}
    (hw₀_val : W1p.value w₀_W =ᵐ[volume.restrict (halfBallOpen m r₁)] w₀) :
    ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Euc m) r₁ →
      ∃ v : W1p0 volume (halfBallOpen m r₁) 2,
        W1p.value (v : W1p volume (halfBallOpen m r₁) 2) =ᵐ[volume.restrict (halfBallOpen m r₁)]
          fun x ↦ ψ x * W1p.value (W1p.restrictL hle u - w₀_W) x :=
  fun ψ hψ_cd hψ_cpt hψ_supp ↦
    exists_w1p0_sub (restrict_hu0_halfBallOpen hr₁R.le hu0 ψ hψ_cd hψ_cpt hψ_supp)
      (exists_w1p0_mul_of_flat_zero hw₀_cd hw₀_zero hψ_cd hψ_supp) hw₀_val

private theorem oddReflectHalf_apply {m : ℕ} (r : ℝ) (v : Euc m → ℝ) (x : Euc m) :
    oddReflectHalf r v x =
      (halfBallOpen m r : Set (Euc m)).indicator v x -
        (halfBallOpen m r : Set (Euc m)).indicator v (reflect0 m x) := rfl

/-- Step 4: given the `W^{2,2}` solution `W`, its odd reflection `uT`, `α`-Hölder gradient `G`,
and `α`-Hölder tangential second derivatives `H`, solve algebraically for the full `α`-Hölder
Hessian field `M_clm` on `S₂ := closedBall 0 r₂ ∩ {x | 0 ≤ x 0}` and show
`Wkp.iteratedGradient 1 W =ᵐ M_clm` on `halfBallOpen m r₂`. -/
private theorem exists_holder_hessian_field_of_tangential {m : ℕ} {R r₁ r_mid r₂ : ℝ}
    (hr₂ : 0 < r₂) (hr₂_mid : r₂ < r_mid) (hmid_r₁ : r_mid < r₁) (hr₁R : r₁ < R)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : Euc m) R) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) (ball (0 : Euc m) R))
    {f₁ : Euc m → ℝ} {Kf₁ : ℝ≥0}
    (hf₁_hol : HolderOnWith Kf₁ α f₁ (ball (0 : Euc m) r₁ ∩ {x | 0 ≤ x 0}))
    {u₁ : W1p volume (halfBallOpen m r₁) 2}
    (hu₁ : ∀ v : W1p0 volume (halfBallOpen m r₁) 2,
      energyFormH1 a 0 0 u₁ (v : W1p volume (halfBallOpen m r₁) 2) =
        ∫ x in halfBallOpen m r₁, f₁ x * W1p.value (v : W1p volume (halfBallOpen m r₁) 2) x)
    {W : Wkp volume (halfBallOpen m r_mid) 2 2} {uT : W1p volume (ballOpen m r_mid) 2}
    {G : Euc m → Euc m} {KG : ℝ≥0}
    {H : ∀ γ : Fin (m + 1), γ ≠ 0 → Euc m → Euc m}
    {KH : ∀ γ : Fin (m + 1), γ ≠ 0 → ℝ≥0}
    (hW_low : Wkp.lowerOrder 1 W = W1p.restrictL
      (fun _ hx ↦ ⟨ball_subset_ball hmid_r₁.le hx.1, hx.2⟩ :
        halfBallOpen m r_mid ≤ halfBallOpen m r₁) u₁)
    (huT_val : W1p.value uT =ᵐ[volume.restrict (ballOpen m r_mid)]
      oddReflectHalf r_mid (W1p.value (Wkp.firstOrder 1 W)))
    (huT_grad : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r_mid)] G)
    (hG_hol : HolderOnWith KG α G (closedBall (0 : Euc m) r₂))
    (hH_hol : ∀ γ (hγ : γ ≠ 0), HolderOnWith (KH γ hγ) α (H γ hγ) (closedBall (0 : Euc m) r₂))
    (hH_ae : ∀ γ (hγ : γ ≠ 0), ∀ᵐ x ∂volume.restrict (halfBallOpen m r₂),
      ∀ i : Fin (m + 1), ⟪H γ hγ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ)),
          EuclideanSpace.single γ (1 : ℝ)⟫_ℝ) :
    let S₂ : Set (Euc m) := closedBall (0 : Euc m) r₂ ∩ {x | 0 ≤ x 0}
    ∃ (M_clm : Euc m → (Euc m →L[ℝ] Euc m)) (KM : ℝ≥0),
      W1p.value uT =ᵐ[volume.restrict (halfBallOpen m r_mid)] W1p.value (Wkp.lowerOrder 1 W) ∧
      W1p.gradient (Wkp.lowerOrder 1 W) =ᵐ[volume.restrict (halfBallOpen m r_mid)] G ∧
      HolderOnWith KM α M_clm S₂ ∧
      Wkp.iteratedGradient 1 W =ᵐ[volume.restrict (halfBallOpen m r₂)] M_clm := by
  let S₂ : Set (Euc m) := closedBall (0 : Euc m) r₂ ∩ {x | 0 ≤ x 0}
  have hr₂_r₁ : r₂ < r₁ := hr₂_mid.trans hmid_r₁
  have hr₂_R : r₂ < R := hr₂_r₁.trans hr₁R
  have hle_2_mid : halfBallOpen m r₂ ≤ halfBallOpen m r_mid :=
    fun _ hx ↦ ⟨ball_subset_ball hr₂_mid.le hx.1, hx.2⟩
  have hle_mid_1 : halfBallOpen m r_mid ≤ halfBallOpen m r₁ :=
    fun _ hx ↦ ⟨ball_subset_ball hmid_r₁.le hx.1, hx.2⟩
  have hle_2_1 : halfBallOpen m r₂ ≤ halfBallOpen m r₁ := hle_2_mid.trans hle_mid_1
  have hle_hb_b : halfBallOpen m r_mid ≤ ballOpen m r_mid := fun _ hx ↦ hx.1
  have hval_pos : W1p.value uT =ᵐ[volume.restrict (halfBallOpen m r_mid)]
      W1p.value (Wkp.lowerOrder 1 W) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_hb_b)
      huT_val, ae_restrict_mem (halfBallOpen m r_mid).isOpen.measurableSet] with x hx hxm
    have hnr : reflect0 m x ∉ (halfBallOpen m r_mid : Set (Euc m)) := fun hmem ↦ by
      have h0 : 0 < -x 0 := by
        have h2 : 0 < (reflect0 m x) 0 := hmem.2; rwa [reflect0_apply_zero] at h2
      have hx0 : 0 < x 0 := hxm.2; linarith
    rw [hx, oddReflectHalf_apply, indicator_of_mem hxm,
      indicator_of_notMem hnr, sub_zero, Wkp.firstOrder_one]
  have hgrad_pos :
      W1p.gradient (Wkp.lowerOrder 1 W) =ᵐ[volume.restrict (halfBallOpen m r_mid)] G := by
    have hdual := (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 W)).ae_eq
      (((W1p.hasWeakFDerivOn uT).mono hle_hb_b).congr_ae hval_pos)
    filter_upwards [hdual, ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_hb_b)
      huT_grad] with x h1 h2
    rw [← h2]; exact (InnerProductSpace.toDual ℝ (Euc m)).injective h1
  have hpde_test : ∀ φ : 𝓓(halfBallOpen m r₂, ℝ),
      ∫ x in halfBallOpen m r₂, matrixBilinearForm (a x) (∇ (φ : Euc m → ℝ) x)
        (W1p.gradient (Wkp.lowerOrder 1 W) x) =
      ∫ x in halfBallOpen m r₂, f₁ x * (φ : Euc m → ℝ) x := fun φ ↦ by
    have h1 := energyFormH1_restrictL_eq_setIntegral hle_2_1 hu₁
      ⟨W1p.ofTestFunctionₗ volume (halfBallOpen m r₂) 2 φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hgrad_eq : W1p.gradient (W1p.restrictL hle_2_1 u₁) =ᵐ[volume.restrict (halfBallOpen m r₂)]
        W1p.gradient (Wkp.lowerOrder 1 W) := by
      rw [hW_low]
      filter_upwards [W1p.gradient_restrictL_ae hle_2_1 u₁,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_2_mid)
          (W1p.gradient_restrictL_ae hle_mid_1 u₁)] with x hx1 hx2
      rw [hx1, hx2]
    have hL : energyFormH1 a 0 0 (W1p.restrictL hle_2_1 u₁)
        (W1p.ofTestFunctionₗ volume (halfBallOpen m r₂) 2 φ) =
        ∫ x in halfBallOpen m r₂, matrixBilinearForm (a x) (∇ (φ : Euc m → ℝ) x)
          (W1p.gradient (Wkp.lowerOrder 1 W) x) := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_eq, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hgx hgp
      rw [W1p.gradient_ofTestFunctionₗ, hgx, hgp]
    have hR : ∫ x in halfBallOpen m r₂,
        f₁ x * W1p.value (W1p.ofTestFunctionₗ volume (halfBallOpen m r₂) 2 φ) x =
        ∫ x in halfBallOpen m r₂, f₁ x * (φ : Euc m → ℝ) x :=
      integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx ↦
        congrArg (f₁ x * ·) hx)
    rw [← hL, ← hR]; exact h1
  have hf₁_loc : LocallyIntegrableOn f₁ (halfBallOpen m r₂) volume :=
    ((hf₁_hol.continuousOn hα).mono (fun _ (hx : _ ∈ (halfBallOpen m r₂ : Set (Euc m))) ↦
      ⟨ball_subset_ball hr₂_r₁.le hx.1,
        show (0 : ℝ) ≤ _ from le_of_lt (show (0 : ℝ) < _ from hx.2)⟩)).locallyIntegrableOn
      (halfBallOpen m r₂).isOpen.measurableSet
  have hae_pde := ae_pde_of_wkp_two hle_2_mid
    (fun i j ↦ ((ha_cd i j).of_le (by norm_num)).mono
      (inter_subset_left.trans (ball_subset_ball hr₂_R.le)))
    hf₁_loc hpde_test
  let M_off : Fin (m + 1) → Fin (m + 1) → Euc m → ℝ := fun i j x ↦
    if hj : j ≠ 0 then ⟪H j hj x, EuclideanSpace.single i 1⟫_ℝ
    else if hi : i ≠ 0 then ⟪H i hi x, EuclideanSpace.single 0 1⟫_ℝ
    else 0
  let M00 : Euc m → ℝ := fun x ↦
    -(f₁ x +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
          ⟪G x, EuclideanSpace.single j 1⟫_ℝ) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i = 0 ∧ j = 0 then (0 : ℝ) else a x i j * M_off i j x)) / a x 0 0
  let M_entry : Fin (m + 1) → Fin (m + 1) → Euc m → ℝ := fun i j x ↦
    if i = 0 ∧ j = 0 then M00 x else M_off i j x
  have h0_mem : (0 : Euc m) ∈ S₂ := ⟨mem_closedBall_self hr₂.le, by simp⟩
  have hM_off_hol : ∀ i j : Fin (m + 1),
      ∃ K : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
        HolderOnWith K α (M_off i j) S₂ ∧ ∀ x ∈ S₂, |M_off i j x| ≤ M := fun i j ↦ by
    have hH_comp : ∀ (γ : Fin (m + 1)) (hγ : γ ≠ 0) (k : Fin (m + 1)),
        HolderOnWith (KH γ hγ) α (fun x ↦ ⟪H γ hγ x, EuclideanSpace.single k 1⟫_ℝ) S₂ :=
      fun γ hγ k ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [Real.dist_eq, ← inner_sub_left]
        calc |⟪H γ hγ x - H γ hγ y, EuclideanSpace.single k (1 : ℝ)⟫_ℝ|
            ≤ ‖H γ hγ x - H γ hγ y‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
              abs_real_inner_le_norm _ _
          _ = dist (H γ hγ x) (H γ hγ y) := by simp [dist_eq_norm]
          _ ≤ (KH γ hγ : ℝ) * dist x y ^ (α : ℝ) := (hH_hol γ hγ).dist_le hx.1 hy.1
    by_cases hj : j ≠ 0
    · have h1 := hH_comp j hj i
      have heq : M_off i j = fun x ↦ ⟪H j hj x, EuclideanSpace.single i 1⟫_ℝ :=
        funext fun x ↦ by dsimp only [M_off]; split_ifs; rfl
      rw [heq]
      obtain ⟨M, hM, hb⟩ := exists_bound_of_holderOnWith_ball hr₂ h0_mem inter_subset_left h1
      exact ⟨KH j hj, M, hM, h1, hb⟩
    · by_cases hi : i ≠ 0
      · have h1 := hH_comp i hi 0
        have heq : M_off i j = fun x ↦ ⟪H i hi x, EuclideanSpace.single 0 1⟫_ℝ :=
          funext fun x ↦ by dsimp only [M_off]; split_ifs; rfl
        rw [heq]
        obtain ⟨M, hM, hb⟩ := exists_bound_of_holderOnWith_ball hr₂ h0_mem inter_subset_left h1
        exact ⟨KH i hi, M, hM, h1, hb⟩
      · have heq : M_off i j = fun _ ↦ 0 :=
          funext fun x ↦ by dsimp only [M_off]; split_ifs; rfl
        rw [heq]
        exact ⟨0, 0, le_rfl, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hM00_hol : ∃ K : ℝ≥0, HolderOnWith K α M00 S₂ := by
    have hf₁_S₂ : HolderOnWith Kf₁ α f₁ S₂ :=
      hf₁_hol.mono fun _ hx ↦ ⟨closedBall_subset_ball hr₂_r₁ hx.1, hx.2⟩
    have hsum1 : ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
          ⟪G x, EuclideanSpace.single j 1⟫_ℝ) S₂ :=
      exists_holderOnWith_sum Finset.univ _ fun i _ ↦
        exists_holderOnWith_sum Finset.univ _ fun j _ ↦ by
          obtain ⟨Kda, Mda, hMda, hda_hol, hda_bdd⟩ :=
            exists_holderOnWith_bdd_of_contDiffOn_one hr₂_R hα1.le
              (((ha_cd i j).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).clm_apply
                contDiffOn_const)
          have hGj_hol : HolderOnWith KG α (fun x ↦ ⟪G x, EuclideanSpace.single j 1⟫_ℝ) S₂ :=
            HolderOnWith.of_dist_le fun x hx y hy ↦ by
              rw [Real.dist_eq, ← inner_sub_left]
              calc |⟪G x - G y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ|
                  ≤ ‖G x - G y‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := abs_real_inner_le_norm _ _
                _ = dist (G x) (G y) := by simp [dist_eq_norm]
                _ ≤ (KG : ℝ) * dist x y ^ (α : ℝ) := hG_hol.dist_le hx.1 hy.1
          obtain ⟨MGj, hMGj, hGj_bdd⟩ :=
            exists_bound_of_holderOnWith_ball hr₂ h0_mem inter_subset_left hGj_hol
          exact exists_holderOnWith_mul hMda hMGj (hda_hol.mono inter_subset_left) hGj_hol
            (fun x hx ↦ hda_bdd x hx.1) hGj_bdd
    have hsum2 : ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i = 0 ∧ j = 0 then (0 : ℝ) else a x i j * M_off i j x) S₂ :=
      exists_holderOnWith_sum Finset.univ _ fun i _ ↦
        exists_holderOnWith_sum Finset.univ _ fun j _ ↦ by
          by_cases hij : i = 0 ∧ j = 0
          · simp only [hij, and_self, ↓reduceIte]
            exact ⟨0, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp⟩
          · simp only [hij, ↓reduceIte]
            obtain ⟨Ka, Ma, hMa, ha_hol, ha_bdd⟩ :=
              exists_holderOnWith_bdd_of_contDiffOn_one hr₂_R hα1.le
                ((ha_cd i j).of_le (by norm_num))
            obtain ⟨Km, Mm, hMm, hm_hol, hm_bdd⟩ := hM_off_hol i j
            exact exists_holderOnWith_mul hMa hMm (ha_hol.mono inter_subset_left) hm_hol
              (fun x hx ↦ ha_bdd x hx.1) hm_bdd
    obtain ⟨Ks1, hKs1⟩ := hsum1
    obtain ⟨Ks2, hKs2⟩ := hsum2
    have hnum_hol : HolderOnWith (Kf₁ + Ks1 + Ks2) α (fun x ↦
        -(f₁ x +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
              ⟪G x, EuclideanSpace.single j 1⟫_ℝ) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i = 0 ∧ j = 0 then (0 : ℝ) else a x i j * M_off i j x))) S₂ :=
      HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [dist_neg_neg]
        simpa only [Pi.add_apply] using ((hf₁_S₂.add hKs1).add hKs2).dist_le hx hy
    obtain ⟨Mnum, hMnum, hnum_bdd⟩ :=
      exists_bound_of_holderOnWith_ball hr₂ h0_mem inter_subset_left hnum_hol
    obtain ⟨_, _, _, ha00_hol, _⟩ :=
      exists_holderOnWith_bdd_of_contDiffOn_one hr₂_R hα1.le ((ha_cd 0 0).of_le (by norm_num))
    have ha00_ge : ∀ x ∈ S₂, lam ≤ a x 0 0 := fun x hx ↦
      a00_lower_bound ha_ue (closedBall_subset_ball hr₂_R hx.1)
    obtain ⟨_, hinv_hol⟩ :=
      exists_holderOnWith_inv ha_ue.pos (ha00_hol.mono inter_subset_left) ha00_ge
    obtain ⟨K, hK⟩ := exists_holderOnWith_mul hMnum (inv_nonneg.2 ha_ue.pos.le)
      hnum_hol hinv_hol hnum_bdd (fun x hx ↦ by
        rw [abs_of_pos (inv_pos.2 (ha_ue.pos.trans_le (ha00_ge x hx)))]
        exact inv_anti₀ ha_ue.pos (ha00_ge x hx))
    exact ⟨K, HolderOnWith.of_dist_le fun x hx y hy ↦ by
      simpa only [M00, div_eq_mul_inv] using hK.dist_le hx hy⟩
  let M_clm : Euc m → (Euc m →L[ℝ] Euc m) := fun x ↦
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      M_entry i j x •
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight (EuclideanSpace.single j (1 : ℝ))
  have hM_clm_entry : ∀ x i j,
      ⟪M_clm x (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        M_entry i j x := fun x i j ↦ by
    simp only [M_clm, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, sum_inner]
    trans ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), if k = i ∧ l = j then M_entry i j x else 0
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hki : k = i <;> by_cases hlj : l = j
      · subst hki hlj; simp
      all_goals simp [hki, hlj, EuclideanSpace.single]
    · simp [ite_and]
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ≥0, HolderOnWith KM α M_clm S₂ :=
    exists_holderOnWith_sum Finset.univ _ fun i _ ↦
      exists_holderOnWith_sum Finset.univ _ fun j _ ↦ by
        have hEntry : ∃ K : ℝ≥0, HolderOnWith K α (M_entry i j) S₂ := by
          by_cases hij : i = 0 ∧ j = 0
          · obtain ⟨K0, hK0⟩ := hM00_hol
            exact ⟨K0, by rwa [show M_entry i j = M00 from funext fun _ ↦ by
              simp only [M_entry, hij, and_self, ↓reduceIte]]⟩
          · obtain ⟨Km, _, _, hKm, _⟩ := hM_off_hol i j
            exact ⟨Km, by rwa [show M_entry i j = M_off i j from funext fun _ ↦ by
              simp only [M_entry, hij, ↓reduceIte]]⟩
        obtain ⟨K, hK⟩ := hEntry
        exact exists_holderOnWith_smul_const hK _
  have hW_hess_ae : Wkp.iteratedGradient 1 W =ᵐ[volume.restrict (halfBallOpen m r₂)] M_clm := by
    have hH_all := ae_all_iff.2 fun γ ↦ ae_all_iff.2 fun hγ ↦ hH_ae γ hγ
    have hsym_all := ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_2_mid)
        (Wkp.inner_iteratedGradient_one_apply_ae_eq W
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    filter_upwards [hae_pde, hH_all, hsym_all,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_2_mid) hgrad_pos,
      ae_restrict_mem (halfBallOpen m r₂).isOpen.measurableSet] with x hpde_x hH_x hsym_x hG_x hxm
    have hoff_eq : ∀ i j : Fin (m + 1), ¬(i = 0 ∧ j = 0) →
        ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = M_off i j x := fun i j hne ↦ by
      by_cases hj : j ≠ 0
      · dsimp only [M_off]; split_ifs; exact (hH_x j hj i).symm
      · push Not at hj
        have hi : i ≠ 0 := fun h0 ↦ hne ⟨h0, hj⟩
        subst hj
        dsimp only [M_off]
        split_ifs with h0
        · exact absurd rfl h0
        · rw [hsym_x i 0, hH_x i hi 0]
    have h00_eq : ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫_ℝ = M00 x := by
      have ha00_pos : 0 < a x 0 0 :=
        ha_ue.pos.trans_le (a00_lower_bound ha_ue (ball_subset_ball hr₂_R.le hxm.1))
      have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x i j * ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ) =
          a x 0 0 * ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single 0 1),
            EuclideanSpace.single 0 1⟫_ℝ +
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i = 0 ∧ j = 0 then (0 : ℝ) else a x i j * M_off i j x := by
        have hcongr : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a x i j * ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ) =
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i = 0 ∧ j = 0 then
                a x 0 0 * ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single 0 1),
                  EuclideanSpace.single 0 1⟫_ℝ else 0) +
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i = 0 ∧ j = 0 then (0 : ℝ) else a x i j * M_off i j x) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = 0 ∧ j = 0
          · rcases hij with ⟨rfl, rfl⟩; simp
          · simp [hij, hoff_eq i j hij]
        rw [hcongr]; congr 1; simp [ite_and]
      have hpde' : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single i 1) *
              ⟪G x, EuclideanSpace.single j 1⟫_ℝ) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a x i j * ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ) + f₁ x = 0 := by
        simpa only [Finset.sum_add_distrib, hG_x] using hpde_x
      rw [hsplit] at hpde'; simp only [M00]; field_simp [ha00_pos.ne']; linarith
    have hentry_eq : ∀ i j : Fin (m + 1),
        ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          ⟪M_clm x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := fun i j ↦ by
      rw [hM_clm_entry x i j]
      by_cases hij : i = 0 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩; simpa only [M_entry, and_self, ↓reduceIte] using h00_eq
      · simpa only [M_entry, hij, ↓reduceIte] using hoff_eq i j hij
    ext v : 1; refine ext_inner_right ℝ fun w ↦ ?_
    have hdec : ∀ z : Euc m, z = ∑ i : Fin (m + 1), z i • EuclideanSpace.single i (1 : ℝ) :=
      fun z ↦ by ext k; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hdec v, hdec w, map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, inner_sum, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_right, hentry_eq i j]
  exact ⟨M_clm, KM, hval_pos, hgrad_pos, hKM, hW_hess_ae⟩

/-- Step 5: upgrade the odd reflection `uT` to a classical `C¹` function `u₁_cl` vanishing on
`{x 0 = 0}` and combine with the `α`-Hölder Hessian field `M_clm` to get `ContDiffOn ℝ 2 u₁_cl`. -/
private theorem exists_classical_c2_of_holder_hessian {m : ℕ} {r₁ r_mid r₂ : ℝ}
    (hr₂_mid : r₂ < r_mid) (hmid_r₁ : r_mid < r₁) {α : ℝ≥0} (hα : 0 < α)
    {u₁ : W1p volume (halfBallOpen m r₁) 2}
    {W : Wkp volume (halfBallOpen m r_mid) 2 2} {uT : W1p volume (ballOpen m r_mid) 2}
    {G : Euc m → Euc m} {KG : ℝ≥0}
    {M_clm : Euc m → (Euc m →L[ℝ] Euc m)} {KM : ℝ≥0}
    (hW_low : Wkp.lowerOrder 1 W = W1p.restrictL
      (fun _ hx ↦ ⟨ball_subset_ball hmid_r₁.le hx.1, hx.2⟩ :
        halfBallOpen m r_mid ≤ halfBallOpen m r₁) u₁)
    (huT_val : W1p.value uT =ᵐ[volume.restrict (ballOpen m r_mid)]
      oddReflectHalf r_mid (W1p.value (Wkp.firstOrder 1 W)))
    (huT_grad : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r_mid)] G)
    (hval_pos : W1p.value uT =ᵐ[volume.restrict (halfBallOpen m r_mid)]
      W1p.value (Wkp.lowerOrder 1 W))
    (hgrad_pos : W1p.gradient (Wkp.lowerOrder 1 W) =ᵐ[volume.restrict (halfBallOpen m r_mid)] G)
    (hG_hol : HolderOnWith KG α G (closedBall (0 : Euc m) r₂))
    (hKM : HolderOnWith KM α M_clm (closedBall (0 : Euc m) r₂ ∩ {x | 0 ≤ x 0}))
    (hW_hess_ae : Wkp.iteratedGradient 1 W =ᵐ[volume.restrict (halfBallOpen m r₂)] M_clm) :
    let S₂ : Set (Euc m) := closedBall (0 : Euc m) r₂ ∩ {x | 0 ≤ x 0}
    ∃ (u₁_cl : Euc m → ℝ) (B₁ : Euc m → (Euc m →L[ℝ] Euc m →L[ℝ] ℝ)) (KB₁ : ℝ≥0),
      ContDiffOn ℝ 2 u₁_cl (halfBallOpen m r₂) ∧
      W1p.value u₁ =ᵐ[volume.restrict (halfBallOpen m r₂)] u₁_cl ∧
      ContinuousOn u₁_cl (ball (0 : Euc m) r₂) ∧
      (∀ x ∈ ball (0 : Euc m) r₂, x 0 = 0 → u₁_cl x = 0) ∧
      (∀ x ∈ ball (0 : Euc m) r₂, fderiv ℝ u₁_cl x = innerSL ℝ (G x)) ∧
      HolderOnWith KB₁ α B₁ S₂ ∧
      (∀ x ∈ (halfBallOpen m r₂ : Set (Euc m)), fderiv ℝ (fderiv ℝ u₁_cl) x = B₁ x) := by
  let S₂ : Set (Euc m) := closedBall (0 : Euc m) r₂ ∩ {x | 0 ≤ x 0}
  have hle_2_mid : halfBallOpen m r₂ ≤ halfBallOpen m r_mid :=
    fun _ hx ↦ ⟨ball_subset_ball hr₂_mid.le hx.1, hx.2⟩
  have hle_mid_1 : halfBallOpen m r_mid ≤ halfBallOpen m r₁ :=
    fun _ hx ↦ ⟨ball_subset_ball hmid_r₁.le hx.1, hx.2⟩
  have hle_b2_bmid : ballOpen m r₂ ≤ ballOpen m r_mid :=
    fun _ hx ↦ ball_subset_ball hr₂_mid.le hx
  have huT_weak2 : HasWeakFDerivOn volume (ballOpen m r₂) (W1p.value uT)
      (fun x ↦ innerSL ℝ (G x)) := by
    refine ((W1p.hasWeakFDerivOn uT).mono hle_b2_bmid).congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_b2_bmid)
      huT_grad] with x hx
    rw [hx]
  have hG_cont_ball : ContinuousOn (fun x ↦ innerSL ℝ (G x)) (ballOpen m r₂) :=
    (InnerProductSpace.toDual ℝ (Euc m)).continuous.comp_continuousOn
      ((hG_hol.continuousOn hα).mono ball_subset_closedBall)
  obtain ⟨u₁_cl, hu₁_c1, hu₁_ae_ball, hu₁_hasfd⟩ :=
    huT_weak2.exists_contDiffOn_one_ae_eq hG_cont_ball
  have hu₁_odd : ∀ x ∈ ball (0 : Euc m) r₂, u₁_cl (reflect0 m x) = -u₁_cl x := by
    have hodd_ae : (fun x ↦ u₁_cl (reflect0 m x)) =ᵐ[volume.restrict (ball (0 : Euc m) r₂)]
        fun x ↦ -u₁_cl x := by
      have h1 : u₁_cl =ᵐ[volume.restrict (ball (0 : Euc m) r₂)]
          oddReflectHalf r_mid (W1p.value (Wkp.firstOrder 1 W)) :=
        hu₁_ae_ball.symm.trans (ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.2 hle_b2_bmid) huT_val)
      have hmp : MeasurePreserving (reflect0 m)
          (volume.restrict (ball (0 : Euc m) r₂)) (volume.restrict (ball (0 : Euc m) r₂)) := by
        have hpre : reflect0 m ⁻¹' ball (0 : Euc m) r₂ = ball (0 : Euc m) r₂ := by
          ext x; exact reflect0_mem_ball
        have h := (measurePreserving_reflect0 m).restrict_preimage
          (s := ball (0 : Euc m) r₂) measurableSet_ball
        rwa [hpre] at h
      filter_upwards [h1, hmp.quasiMeasurePreserving.ae_eq_comp h1] with x hx1 hx2
      simp only [Function.comp_apply] at hx2
      rw [hx2, hx1, oddReflectHalf_apply, oddReflectHalf_apply, reflect0_reflect0, neg_sub]
    have hc1 : ContinuousOn (fun x ↦ u₁_cl (reflect0 m x)) (ball (0 : Euc m) r₂) :=
      hu₁_c1.continuousOn.comp (reflect0 m).continuous.continuousOn
        (fun _ hx ↦ reflect0_mem_ball.2 hx)
    exact Measure.eqOn_open_of_ae_eq hodd_ae isOpen_ball hc1 hu₁_c1.continuousOn.neg
  have hu₁_zero : ∀ x ∈ ball (0 : Euc m) r₂, x 0 = 0 → u₁_cl x = 0 := fun x hx hx0 ↦ by
    have h := hu₁_odd x hx; rw [reflect0_eq_self_of_zero hx0] at h; linarith
  have hG_weak : HasWeakFDerivOn volume (halfBallOpen m r₂) G M_clm := by
    have h0 : HasWeakFDerivOn volume (halfBallOpen m r₂)
        (W1p.gradient (Wkp.lowerOrder 1 W)) (Wkp.iteratedGradient 1 W) := by
      simpa only [Wkp.iteratedGradient_zero] using
        (Wkp.hasWeakFDerivOn_iteratedGradient 0 W).mono hle_2_mid
    exact (h0.congr_ae (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hle_2_mid) hgrad_pos)).congr_ae_deriv hW_hess_ae
  have hG_c_pos : ContinuousOn G (halfBallOpen m r₂) :=
    (hG_hol.continuousOn hα).mono (inter_subset_left.trans ball_subset_closedBall)
  have hM_c_pos : ContinuousOn M_clm (halfBallOpen m r₂) :=
    (hKM.continuousOn hα).mono fun _ (hx : _ ∈ (halfBallOpen m r₂ : Set (Euc m))) ↦
      ⟨ball_subset_closedBall hx.1, show (0 : ℝ) ≤ _ from le_of_lt (show (0 : ℝ) < _ from hx.2)⟩
  have hG_hasfd : ∀ x ∈ (halfBallOpen m r₂ : Set (Euc m)), HasFDerivAt G (M_clm x) x :=
    fun x hx ↦ hG_weak.hasFDerivAt_of_continuousOn hG_c_pos hM_c_pos hx
  let B₁ : Euc m → (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) := fun x ↦
    (InnerProductSpace.toDual ℝ (Euc m)).toContinuousLinearMap.comp (M_clm x)
  have hB₁_hol : HolderOnWith KM α B₁ S₂ := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hsub : B₁ x - B₁ y =
        (InnerProductSpace.toDual ℝ (Euc m)).toContinuousLinearMap.comp (M_clm x - M_clm y) := by
      ext v w; simp [B₁]
    rw [dist_eq_norm, hsub]
    have hle_n : ‖(InnerProductSpace.toDual ℝ (Euc m)).toContinuousLinearMap.comp
        (M_clm x - M_clm y)‖ ≤ ‖M_clm x - M_clm y‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        change ‖(InnerProductSpace.toDual ℝ (Euc m)) ((M_clm x - M_clm y) v)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map]
        exact ContinuousLinearMap.le_opNorm _ _
    exact hle_n.trans (by simpa only [dist_eq_norm] using hKM.dist_le hx hy)
  have hfd1_eq : ∀ x ∈ ball (0 : Euc m) r₂, fderiv ℝ u₁_cl x = innerSL ℝ (G x) :=
    fun x hx ↦ (hu₁_hasfd x hx).fderiv
  have hfd2_hasfd : ∀ x ∈ (halfBallOpen m r₂ : Set (Euc m)),
      HasFDerivAt (fderiv ℝ u₁_cl) (B₁ x) x := fun x hx ↦
    ((InnerProductSpace.toDual ℝ (Euc m)).toContinuousLinearMap.hasFDerivAt.comp x
      (hG_hasfd x hx)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx.1) hfd1_eq)
  have hu₁_c2 : ContDiffOn ℝ 2 u₁_cl (halfBallOpen m r₂) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen (halfBallOpen m r₂).isOpen]
    refine ⟨fun x hx ↦ (hu₁_hasfd x hx.1).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show ((1 : ℕ∞) : ℕ∞ω) = ((0 : ℕ∞) : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen (halfBallOpen m r₂).isOpen]
    refine ⟨fun x hx ↦ (hfd2_hasfd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ∞) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
    exact ((hB₁_hol.continuousOn hα).mono fun _ (hx : _ ∈ (halfBallOpen m r₂ : Set (Euc m))) ↦
      ⟨ball_subset_closedBall hx.1,
        show (0 : ℝ) ≤ _ from le_of_lt (show (0 : ℝ) < _ from hx.2)⟩).congr
      fun x hx ↦ (hfd2_hasfd x hx).fderiv
  have hu₁_ae_pos : W1p.value u₁ =ᵐ[volume.restrict (halfBallOpen m r₂)] u₁_cl := by
    have h1 : W1p.value u₁ =ᵐ[volume.restrict (halfBallOpen m r₂)]
        W1p.value (Wkp.lowerOrder 1 W) := by
      rw [hW_low]
      exact Filter.EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_2_mid)
          (W1p.value_restrictL_ae hle_mid_1 u₁))
    have h2 : W1p.value (Wkp.lowerOrder 1 W) =ᵐ[volume.restrict (halfBallOpen m r₂)]
        W1p.value uT :=
      Filter.EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle_2_mid) hval_pos)
    exact (h1.trans h2).trans (ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hu₁_ae_ball)
  exact ⟨u₁_cl, B₁, KM, hu₁_c2, hu₁_ae_pos, hu₁_c1.continuousOn, hu₁_zero, hfd1_eq,
    hB₁_hol, fun x hx ↦ (hfd2_hasfd x hx).fderiv⟩

/-- **Classical `C^{2,α}` regularity up to a flat boundary for divergence-form elliptic PDEs.**
Let `a` be uniformly elliptic, `C²` on `ball 0 R`, and block-diagonal on `halfBallOpen m R`.
Let `f` be `α`-Hölder on `ball 0 R ∩ {x | 0 ≤ x 0}` (without assuming `f = 0` on `{x 0 = 0}`).
If `u ∈ H¹(B_R⁺)` is a weak solution of `-div(a ∇u) = f` vanishing on `{x 0 = 0}` in the sense
of `hu0`, then on `S := closedBall 0 (R / 4) ∩ {x | 0 ≤ x 0}` there exist `(g, g₁, g₂, Kg₂)` such
that `g` is a classical `C²` representative of `u` on `halfBallOpen m (R / 4)`, `g` is continuous
on `S` and vanishes on `{x 0 = 0}`, `g₁` is continuous on `S` and agrees with `fderiv ℝ g` on
`halfBallOpen m (R / 4)`, and `g₂` is `α`-Hölder on `S` and agrees with `iteratedFDeriv ℝ 2 g` on
`halfBallOpen m (R / 4)`. -/
theorem exists_contDiffOn_two_holder_of_flat_boundary
    {m : ℕ} {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (ha_block : ∀ x ∈ (halfBallOpen m R : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∀ j : Fin (m + 1), j ≠ 0 → a x 0 j = 0 ∧ a x j 0 = 0)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Kf : ℝ≥0}
    (hf_hol : HolderOnWith Kf α f
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {x | 0 ≤ x 0}))
    {u : W1p volume (halfBallOpen m R) 2}
    (hu : ∀ v : W1p0 volume (halfBallOpen m R) 2,
      energyFormH1 a 0 0 u (v : W1p volume (halfBallOpen m R) 2) =
        ∫ x in halfBallOpen m R, f x * W1p.value (v : W1p volume (halfBallOpen m R) 2) x)
    (hu0 : ∀ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R →
      ∃ v : W1p0 volume (halfBallOpen m R) 2,
        W1p.value (v : W1p volume (halfBallOpen m R) 2) =ᵐ[volume.restrict (halfBallOpen m R)]
          fun x ↦ ψ x * W1p.value u x) :
    let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 4) ∩ {x | 0 ≤ x 0}
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (g₁ : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))
      (g₂ : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) [×2]→L[ℝ] ℝ))
      (Kg₂ : ℝ≥0),
      ContDiffOn ℝ 2 g (halfBallOpen m (R / 4)) ∧
      W1p.value u =ᵐ[volume.restrict (halfBallOpen m (R / 4))] g ∧
      (ContinuousOn g S ∧ ∀ x ∈ S, x 0 = 0 → g x = 0) ∧
      (ContinuousOn g₁ S ∧ ∀ x ∈ (halfBallOpen m (R / 4) : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        fderiv ℝ g x = g₁ x) ∧
      (HolderOnWith Kg₂ α g₂ S ∧
        ∀ x ∈ (halfBallOpen m (R / 4) : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          iteratedFDeriv ℝ 2 g x = g₂ x) := by
  let R₁ : ℝ := 7 * R / 8
  have hR₁_pos : 0 < R₁ := by positivity
  have hR₁_lt : R₁ < R := by dsimp only [R₁]; linarith
  -- Steps 1–2: build tangential corrector `w₀` and form `u₁ = restrictL u - w₀_W`.
  obtain ⟨w₀, Kw₂, Kd, hw₀_cd, hw₀_zero, hw₀_hol2, hKd, hf₁_zero⟩ :=
    exists_tangential_corrector_of_flat hR₁_pos hR₁_lt hα hα1 ha_ue ha_cd hf_hol
  let hle₁ : halfBallOpen m R₁ ≤ halfBallOpen m R :=
    fun _ hx ↦ ⟨ball_subset_ball hR₁_lt.le hx.1, hx.2⟩
  obtain ⟨w₀_W, hw₀_val, hu₁_pde⟩ := exists_flat_vanish_pde hR₁_pos hR₁_lt hα
    (fun i j ↦ (ha_cd i j).of_le (by norm_num)) hf_hol hw₀_cd hKd hu hle₁
  have hu₁0 := exists_flat_vanish_hu0 hR₁_lt hw₀_cd hw₀_zero hu0 hle₁ hw₀_val
  let u₁ : W1p volume (halfBallOpen m R₁) 2 := W1p.restrictL hle₁ u - w₀_W
  let f₁ : Euc m → ℝ := fun x ↦ f x + divAw a w₀ x
  have hf₁_hol : HolderOnWith (Kf + Kd) α f₁ (ball (0 : Euc m) R₁ ∩ {x | 0 ≤ x 0}) :=
    (hf_hol.mono fun _ (hx : _ ∈ ball (0 : Euc m) R₁ ∩ {x | 0 ≤ x 0}) ↦
      ⟨ball_subset_ball hR₁_lt.le hx.1, hx.2⟩).add
      (hKd.mono fun _ (hx : _ ∈ ball (0 : Euc m) R₁ ∩ {x | 0 ≤ x 0}) ↦
        ball_subset_closedBall hx.1)
  -- Step 3: apply tangential Schauder theorem on `halfBallOpen m R₁`.
  have ha_ue_R₁ : UniformlyEllipticOn (ball (0 : Euc m) R₁) a lam Lam :=
    uniformlyEllipticOn_iff.2 ⟨ha_ue.pos, ha_ue.le, fun _ hx ↦
      ⟨ha_ue.lower_bound (ball_subset_ball hR₁_lt.le hx),
        ha_ue.upper_bound (ball_subset_ball hR₁_lt.le hx)⟩⟩
  obtain ⟨W, uT, G, KG, H, KH, hW_low, huT_val, huT_grad, hG_hol, hH_hol, hH_ae⟩ :=
    exists_holderOnWith_grad_and_tangential_hessian_of_flat_vanish
      hR₁_pos hα hα1 ha_ue_R₁ (fun i j ↦ (ha_cd i j).mono (ball_subset_ball hR₁_lt.le))
      (fun x hx ↦ ha_block x (hle₁ hx)) hf₁_hol hf₁_zero hu₁_pde hu₁0
  -- Steps 4–5: recover full `α`-Hölder Hessian and classical `C²` representative `u₁_cl`.
  obtain ⟨M_clm, KM, hval_pos, hgrad_pos, hKM, hW_hess_ae⟩ :=
    exists_holder_hessian_field_of_tangential
      (r₁ := R₁) (r_mid := 3 * R₁ / 4) (r₂ := R₁ / 2)
      (by linarith) (by linarith) (by linarith) hR₁_lt
      hα hα1 ha_ue ha_cd hf₁_hol hu₁_pde hW_low huT_val huT_grad hG_hol hH_hol hH_ae
  obtain ⟨u₁_cl, B₁, KB₁, hu₁_c2, hu₁_ae, hu₁_cont, hu₁_zero, hu₁_fd1, hB₁_hol, hu₁_fd2⟩ :=
    exists_classical_c2_of_holder_hessian
      (r₁ := R₁) (r_mid := 3 * R₁ / 4) (r₂ := R₁ / 2)
      (by linarith) (by linarith) hα hW_low huT_val huT_grad
      hval_pos hgrad_pos hG_hol hKM hW_hess_ae
  -- Add `w₀` back and restrict to `R / 4 < R₁ / 2 = 7 * R / 16`.
  let S : Set (Euc m) := closedBall (0 : Euc m) (R / 4) ∩ {x | 0 ≤ x 0}
  have hr4_lt : R / 4 < R₁ / 2 := by dsimp only [R₁]; linarith
  have hS_ball : S ⊆ ball (0 : Euc m) (R₁ / 2) :=
    inter_subset_left.trans (closedBall_subset_ball hr4_lt)
  have hS_S₂ : S ⊆ closedBall (0 : Euc m) (R₁ / 2) ∩ {x | 0 ≤ x 0} :=
    fun _ hx ↦ ⟨closedBall_subset_closedBall hr4_lt.le hx.1, hx.2⟩
  have hhb_sub :
      (halfBallOpen m (R / 4) : Set (Euc m)) ⊆ (halfBallOpen m (R₁ / 2) : Set (Euc m)) :=
    fun _ hx ↦ ⟨ball_subset_ball hr4_lt.le hx.1, hx.2⟩
  let g : Euc m → ℝ := fun x ↦ u₁_cl x + w₀ x
  let g₁ : Euc m → (Euc m →L[ℝ] ℝ) := fun x ↦ innerSL ℝ (G x) + fderiv ℝ w₀ x
  let g₂ : Euc m → (Euc m [×2]→L[ℝ] ℝ) := fun x ↦
    (continuousMultilinearCurryFin2 ℝ (Euc m) ℝ).symm (B₁ x) + iteratedFDeriv ℝ 2 w₀ x
  have hfd_add : ∀ y ∈ (halfBallOpen m (R₁ / 2) : Set (Euc m)),
      fderiv ℝ g y = fderiv ℝ u₁_cl y + fderiv ℝ w₀ y := fun y hy ↦ by
    have hd1 : HasFDerivAt u₁_cl (fderiv ℝ u₁_cl y) y :=
      ((hu₁_c2.of_le (by norm_num)).differentiableOn one_ne_zero y hy
        |>.differentiableAt ((halfBallOpen m (R₁ / 2)).isOpen.mem_nhds hy)).hasFDerivAt
    exact (hd1.fun_add (hw₀_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
  refine ⟨g, g₁, g₂, KB₁ + Kw₂, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (hu₁_c2.mono hhb_sub).add hw₀_cd.contDiffOn
  · have hsub : (halfBallOpen m (R / 4) : Set (Euc m)) ⊆ (halfBallOpen m R₁ : Set (Euc m)) :=
      fun _ hx ↦ ⟨ball_subset_ball (by dsimp only [R₁]; linarith) hx.1, hx.2⟩
    have hu_r := Filter.EventuallyEq.symm
      (ae_restrict_of_ae_restrict_of_subset hsub (W1p.value_restrictL_ae hle₁ u))
    have hu₁_sub := ae_restrict_of_ae_restrict_of_subset hsub
      (W1p.value_sub_ae (mu := volume) (Omega := halfBallOpen m R₁) (p := 2)
        (W1p.restrictL hle₁ u) w₀_W)
    filter_upwards [hu_r, hu₁_sub, ae_restrict_of_ae_restrict_of_subset hhb_sub hu₁_ae,
      ae_restrict_of_ae_restrict_of_subset hsub hw₀_val] with x h1 h2 h3 h4
    simp only [Pi.sub_apply] at h2
    dsimp only [g]; rw [h1, ← h4, ← h3, h2]; ring
  · exact (hu₁_cont.mono hS_ball).add hw₀_cd.continuous.continuousOn
  · intro x hx hx0
    simp only [g, hu₁_zero x (hS_ball hx) hx0, hw₀_zero x hx0, add_zero]
  · exact ((InnerProductSpace.toDual ℝ (Euc m)).continuous.comp_continuousOn
      ((hG_hol.continuousOn hα).mono (inter_subset_left.trans
        (closedBall_subset_closedBall hr4_lt.le)))).add
      (hw₀_cd.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn
  · intro x hx; rw [hfd_add x (hhb_sub hx), hu₁_fd1 x (hhb_sub hx).1]
  · refine (HolderOnWith.of_dist_le fun x hx y hy ↦ ?_).add (hw₀_hol2.holderOnWith S)
    rw [(continuousMultilinearCurryFin2 ℝ (Euc m) ℝ).symm.dist_map]
    exact hB₁_hol.dist_le (hS_S₂ hx) (hS_S₂ hy)
  · intro x hx
    apply (continuousMultilinearCurryFin2 ℝ (Euc m) ℝ).injective
    rw [continuousMultilinearCurryFin2_iteratedFDeriv_two]
    have hfd_ev : fderiv ℝ g =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u₁_cl y + fderiv ℝ w₀ y :=
      Filter.eventually_of_mem ((halfBallOpen m (R₁ / 2)).isOpen.mem_nhds (hhb_sub hx)) hfd_add
    have hd1 : HasFDerivAt (fderiv ℝ u₁_cl) (B₁ x) x := by
      have hdiff := (hu₁_c2.fderiv_of_isOpen (halfBallOpen m (R₁ / 2)).isOpen (m := 1)
        (by norm_num)).differentiableOn one_ne_zero x (hhb_sub hx)
        |>.differentiableAt ((halfBallOpen m (R₁ / 2)).isOpen.mem_nhds (hhb_sub hx))
      simpa only [hu₁_fd2 x (hhb_sub hx)] using hdiff.hasFDerivAt
    have hd2 : HasFDerivAt (fderiv ℝ w₀) (fderiv ℝ (fderiv ℝ w₀) x) x :=
      ((hw₀_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    rw [hfd_ev.fderiv_eq, (hd1.fun_add hd2).fderiv]
    simp only [g₂, map_add, LinearIsometryEquiv.apply_symm_apply,
      continuousMultilinearCurryFin2_iteratedFDeriv_two]

end FlatPoissonMain
end TauCeti.PDE
end
end
