/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Nat.Pairing
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Ryan's Classical $c_0$ Injective and $\ell^1$ Projective Tensor Identifications

This file establishes Ryan's classical isometric identifications of completed injective tensor
products with $c_0(\mathbb{N}, F)$ and completed projective tensor products with
$\ell^1(\mathbb{N}, F)$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, together with the
induced scalar-valued sequence-space self-identifications along Szudzik's square pairing
`Nat.pairEquiv`.

## Main definitions

* `PaperLib.InjectiveTensor.c0VecIsometry`: the linear isometry
  `TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F →ₗᵢ[𝕜] C₀(ℕ, F)` sending `⟨x ⊗ₜ y⟩` to `n ↦ x n • y`.
* `PaperLib.CompletedInjectiveTensor.c0VecEquiv`: the surjective linear isometric equivalence
  `TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) F ≃ₗᵢ[𝕜] C₀(ℕ, F)` extending `c0VecIsometry` for
  complete `F`.
* `PaperLib.ZeroAtInftyContinuousMap.curryNatEquiv`: the linear isometric equivalence
  `C₀(ℕ, C₀(ℕ, F)) ≃ₗᵢ[𝕜] C₀(ℕ, F)` reindexing along `Nat.pairEquiv`.
* `PaperLib.CompletedInjectiveTensor.c0ScalarEquiv`: the canonical linear isometric equivalence
  `TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜) ≃ₗᵢ[𝕜] C₀(ℕ, 𝕜)`.
* `PaperLib.CompletedProjectiveTensor.l1VecEquiv`: the surjective linear isometric equivalence
  `TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F ≃ₗᵢ[𝕜] ℓ^1(ℕ, F)` sending `tmulL x y` to
  `n ↦ x n • y` for complete `F`.
* `PaperLib.lp.curryOneNatEquiv`: the linear isometric equivalence
  `ℓ^1(ℕ, ℓ^1(ℕ, F)) ≃ₗᵢ[𝕜] ℓ^1(ℕ, F)` reindexing along `Nat.pairEquiv`.
* `PaperLib.CompletedProjectiveTensor.l1ScalarEquiv`: the canonical linear isometric equivalence
  `TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ^1(ℕ, 𝕜)`.

## Main results

* `PaperLib.TensorProduct.projectiveSeminorm_l1_eq_tsum`: the projective seminorm of an
  algebraic tensor in `ℓ^1(ℕ, 𝕜) ⊗[𝕜] F` equals the $\ell^1$ norm series of its coordinatewise
  image.
* `PaperLib.TensorProduct.projectiveSeminorm_l1_sum_single`: the projective seminorm of a finite
  linear combination of unit pure tensors in `ℓ^1(ℕ, 𝕜) ⊗[𝕜] ℓ^1(ℕ, 𝕜)` equals the sum of the
  absolute values of its coefficients.

## References

* Raymond A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer Monographs in
  Mathematics, Springer, 2002 (DOI: `10.1007/978-1-4471-3903-4`).
* Andreas Defant and Klaus Floret, *Tensor Norms and Operator Ideals*, North-Holland
  Mathematics Studies, Elsevier, 1993 (DOI: `10.1016/s0304-0208(08)x7019-7`).
* Bernard R. Gelbaum and Jesús Gil de Lamadrid, *Bases of tensor products of Banach spaces*,
  Pacific Journal of Mathematics, 1961 (DOI: `10.2140/pjm.1961.11.1281`).
* Robert Schatten, *The Cross-Space of Linear Transformations*, Annals of Mathematics, 1946
  (DOI: `10.2307/1969036`).
-/

public section

open Filter Topology UniformSpace
open scoped ZeroAtInfty lp ENNReal TensorProduct

/-! ### Ryan's injective tensor identification for `c₀` -/

namespace PaperLib.InjectiveTensor

open TauCeti.InjectiveTensor

section C0VecIsometry

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private noncomputable def c0VecLinear : C₀(ℕ, 𝕜) ⊗[𝕜] F →ₗ[𝕜] C₀(ℕ, F) :=
  TensorProduct.lift
    { toFun x :=
        { toFun y := ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ x n • y) <| by
            simpa using x.tendsto_cofinite.smul_const y
          map_add' y₁ y₂ := by ext n; simp [smul_add]
          map_smul' c y := by ext n; simp [smul_comm (x n) c y] }
      map_add' x₁ x₂ := by ext y n; simp [add_smul]
      map_smul' c x := by ext y n; simp [mul_smul] }

private lemma c0VecLinear_tmul_apply (x : C₀(ℕ, 𝕜)) (y : F) (n : ℕ) :
    c0VecLinear (x ⊗ₜ[𝕜] y) n = x n • y := by
  simp [c0VecLinear]

private lemma c0VecLinear_apply_eq_contractStrongDual (u : C₀(ℕ, 𝕜) ⊗[𝕜] F) (n : ℕ) :
    c0VecLinear u n =
      TensorProduct.contractStrongDual 𝕜 C₀(ℕ, 𝕜) F u
        (ZeroAtInftyContinuousMap.evalCLM 𝕜 n) := by
  have heval :
      (ZeroAtInftyContinuousMap.evalCLM 𝕜 n : C₀(ℕ, F) →L[𝕜] F).toLinearMap.comp c0VecLinear =
        (ContinuousLinearMap.apply 𝕜 F (ZeroAtInftyContinuousMap.evalCLM 𝕜 n)).toLinearMap.comp
          (TensorProduct.contractStrongDual 𝕜 C₀(ℕ, 𝕜) F) := by
    ext x y
    simp [c0VecLinear_tmul_apply]
  simpa using LinearMap.congr_fun heval u

private lemma hasSum_dual_c0VecLinear (u : C₀(ℕ, 𝕜) ⊗[𝕜] F)
    (f : StrongDual 𝕜 C₀(ℕ, 𝕜)) (g : StrongDual 𝕜 F) :
    HasSum (fun n ↦ f (ZeroAtInftyContinuousMap.single n 1) * g (c0VecLinear u n))
      (g (TensorProduct.contractStrongDual 𝕜 C₀(ℕ, 𝕜) F u f)) := by
  induction u with
  | tmul x y =>
    have hx := ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul f x
    have hmul := hx.mul_right (g y)
    simpa [c0VecLinear_tmul_apply, mul_assoc] using hmul
  | add u₁ u₂ hu₁ hu₂ =>
    simpa [map_add, mul_add] using hu₁.add hu₂

private lemma norm_c0VecLinear (u : C₀(ℕ, 𝕜) ⊗[𝕜] F) :
    ‖c0VecLinear u‖ = TensorProduct.injectiveSeminorm 𝕜 C₀(ℕ, 𝕜) F u := by
  apply le_antisymm
  · refine (ZeroAtInftyContinuousMap.norm_le (apply_nonneg _ u)).2 fun n ↦ ?_
    rw [c0VecLinear_apply_eq_contractStrongDual]
    have hnorm_eval : ‖(ZeroAtInftyContinuousMap.evalCLM 𝕜 n : StrongDual 𝕜 C₀(ℕ, 𝕜))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm x n
    calc
      ‖TensorProduct.contractStrongDual 𝕜 C₀(ℕ, 𝕜) F u
          (ZeroAtInftyContinuousMap.evalCLM 𝕜 n)‖
          ≤ TensorProduct.injectiveSeminorm 𝕜 C₀(ℕ, 𝕜) F u *
              ‖(ZeroAtInftyContinuousMap.evalCLM 𝕜 n : StrongDual 𝕜 C₀(ℕ, 𝕜))‖ :=
        TensorProduct.norm_contractStrongDual_apply_le u _
      _ ≤ TensorProduct.injectiveSeminorm 𝕜 C₀(ℕ, 𝕜) F u * 1 := by gcongr
      _ = TensorProduct.injectiveSeminorm 𝕜 C₀(ℕ, 𝕜) F u := mul_one _
  · refine (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (norm_nonneg _)).2
      fun f g hf hg ↦ ?_
    set a : ℕ → ℝ :=
      fun n ↦ ‖f (ZeroAtInftyContinuousMap.single n 1)‖ * ‖c0VecLinear u‖
    have ha_sum : Summable a :=
      (ZeroAtInftyContinuousMap.summable_norm_apply_single_one f).mul_right ‖c0VecLinear u‖
    have hterm (n : ℕ) :
        ‖f (ZeroAtInftyContinuousMap.single n 1) * g (c0VecLinear u n)‖ ≤ a n := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        ‖g (c0VecLinear u n)‖ ≤ ‖g‖ * ‖c0VecLinear u n‖ := g.le_opNorm _
        _ ≤ 1 * ‖c0VecLinear u‖ := by
          gcongr
          exact ZeroAtInftyContinuousMap.norm_coe_le_norm (c0VecLinear u) n
        _ = ‖c0VecLinear u‖ := one_mul _
    calc
      ‖g (TensorProduct.contractStrongDual 𝕜 C₀(ℕ, 𝕜) F u f)‖
          ≤ ∑' n, a n :=
        (hasSum_dual_c0VecLinear u f g).norm_le_of_bounded ha_sum.hasSum hterm
      _ = (∑' n, ‖f (ZeroAtInftyContinuousMap.single n 1)‖) * ‖c0VecLinear u‖ :=
        tsum_mul_right
      _ = ‖f‖ * ‖c0VecLinear u‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one f]
      _ ≤ 1 * ‖c0VecLinear u‖ := by gcongr
      _ = ‖c0VecLinear u‖ := one_mul _

/-- The linear isometry from the algebraic injective tensor product `C₀(ℕ, 𝕜) ⊗ε F` into
`C₀(ℕ, F)` sending `⟨x ⊗ₜ y⟩` to `n ↦ x n • y`. -/
noncomputable def c0VecIsometry : TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F →ₗᵢ[𝕜] C₀(ℕ, F) where
  toLinearMap := c0VecLinear.comp (linearEquiv 𝕜 C₀(ℕ, 𝕜) F).toLinearMap
  norm_map' u := by
    simpa [norm_def] using norm_c0VecLinear u.toTensorProduct

theorem c0VecIsometry_def (u : TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) (n : ℕ) :
    c0VecIsometry u n =
      TensorProduct.contractStrongDual 𝕜 C₀(ℕ, 𝕜) F u.toTensorProduct
        (ZeroAtInftyContinuousMap.evalCLM 𝕜 n) := by
  simpa [c0VecIsometry] using c0VecLinear_apply_eq_contractStrongDual u.toTensorProduct n

@[simp, grind =]
theorem c0VecIsometry_tmul_apply (x : C₀(ℕ, 𝕜)) (y : F) (n : ℕ) :
    c0VecIsometry ⟨x ⊗ₜ[𝕜] y⟩ n = x n • y := by
  simp [c0VecIsometry, c0VecLinear_tmul_apply]

@[simp, grind =]
theorem c0VecIsometry_single_one_tmul (n : ℕ) (y : F) :
    c0VecIsometry ⟨ZeroAtInftyContinuousMap.single n (1 : 𝕜) ⊗ₜ[𝕜] y⟩ =
      ZeroAtInftyContinuousMap.single n y := by
  ext m
  by_cases h : m = n <;> simp [ZeroAtInftyContinuousMap.single_apply, h]

end C0VecIsometry

end PaperLib.InjectiveTensor

namespace PaperLib.CompletedInjectiveTensor

open TauCeti.CompletedInjectiveTensor

section C0VecEquiv

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

private lemma c0VecIsometry_fromCompletion_surjective :
    Function.Surjective
      (InjectiveTensor.c0VecIsometry (𝕜 := 𝕜) (F := F)).fromCompletion := by
  let J := (InjectiveTensor.c0VecIsometry (𝕜 := 𝕜) (F := F)).fromCompletion
  have hclosed : IsClosed (Set.range J) := J.isometry.isClosedEmbedding.isClosed_range
  intro w
  suffices w ∈ closure (Set.range J) by rwa [hclosed.closure_eq] at this
  refine mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single w)
    (Eventually.of_forall fun s ↦ ?_)
  have hsum :
      ∑ n ∈ s, ZeroAtInftyContinuousMap.single n (w n) =
        J (∑ n ∈ s,
          ((⟨ZeroAtInftyContinuousMap.single n (1 : 𝕜) ⊗ₜ[𝕜] w n⟩ :
              TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) :
            TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) F)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [LinearIsometry.fromCompletion_apply_coe, InjectiveTensor.c0VecIsometry_single_one_tmul]
  exact ⟨_, hsum.symm⟩

/-- Ryan's classical injective tensor identification `C₀(ℕ, 𝕜) ⊗̂ε F ≃ₗᵢ[𝕜] C₀(ℕ, F)` extending
`PaperLib.InjectiveTensor.c0VecIsometry` when `F` is a Banach space. -/
noncomputable def c0VecEquiv :
    TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) F ≃ₗᵢ[𝕜] C₀(ℕ, F) :=
  LinearIsometryEquiv.ofSurjective
    (InjectiveTensor.c0VecIsometry (𝕜 := 𝕜) (F := F)).fromCompletion
    c0VecIsometry_fromCompletion_surjective

theorem c0VecEquiv_def :
    (c0VecEquiv (𝕜 := 𝕜) (F := F)).toLinearIsometry =
      (InjectiveTensor.c0VecIsometry (𝕜 := 𝕜) (F := F)).fromCompletion := by
  ext u
  simp [c0VecEquiv]

@[simp, grind =]
theorem c0VecEquiv_coe (u : TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) :
    c0VecEquiv (u : TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) =
      InjectiveTensor.c0VecIsometry u := by
  simp [c0VecEquiv, LinearIsometry.fromCompletion_apply_coe]

@[grind =]
theorem c0VecEquiv_tmul_apply (x : C₀(ℕ, 𝕜)) (y : F) (n : ℕ) :
    c0VecEquiv ((⟨x ⊗ₜ[𝕜] y⟩ : TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) :
      TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) n = x n • y := by
  rw [c0VecEquiv_coe, InjectiveTensor.c0VecIsometry_tmul_apply]

@[grind =]
theorem c0VecEquiv_single_one_tmul (n : ℕ) (y : F) :
    c0VecEquiv
      ((⟨ZeroAtInftyContinuousMap.single n (1 : 𝕜) ⊗ₜ[𝕜] y⟩ :
        TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) :
          TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) =
      ZeroAtInftyContinuousMap.single n y := by
  rw [c0VecEquiv_coe, InjectiveTensor.c0VecIsometry_single_one_tmul]

@[simp, grind =]
theorem c0VecEquiv_symm_single (n : ℕ) (y : F) :
    (c0VecEquiv (𝕜 := 𝕜) (F := F)).symm (ZeroAtInftyContinuousMap.single n y) =
      ((⟨ZeroAtInftyContinuousMap.single n (1 : 𝕜) ⊗ₜ[𝕜] y⟩ :
        TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) :
          TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) F) :=
  (c0VecEquiv (𝕜 := 𝕜) (F := F)).symm_apply_eq.2 (c0VecEquiv_single_one_tmul n y).symm

end C0VecEquiv

end PaperLib.CompletedInjectiveTensor

namespace PaperLib.ZeroAtInftyContinuousMap

open _root_.ZeroAtInftyContinuousMap

section CurryNatEquiv

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The linear isometric equivalence `C₀(ℕ, C₀(ℕ, F)) ≃ₗᵢ[𝕜] C₀(ℕ, F)` induced by Szudzik's
square pairing `Nat.pairEquiv : ℕ × ℕ ≃ ℕ`. -/
noncomputable def curryNatEquiv : C₀(ℕ, C₀(ℕ, F)) ≃ₗᵢ[𝕜] C₀(ℕ, F) :=
  (curryEquiv 𝕜 F).symm.trans (congrLeft 𝕜 F Nat.pairEquiv.toHomeomorphOfDiscrete)

theorem curryNatEquiv_def :
    curryNatEquiv (𝕜 := 𝕜) (F := F) =
      (curryEquiv 𝕜 F).symm.trans (congrLeft 𝕜 F Nat.pairEquiv.toHomeomorphOfDiscrete) := by
  rw [curryNatEquiv]

@[simp, grind =]
theorem curryNatEquiv_apply (w : C₀(ℕ, C₀(ℕ, F))) (k : ℕ) :
    curryNatEquiv (𝕜 := 𝕜) w k = w (Nat.unpair k).1 (Nat.unpair k).2 := by
  simp [curryNatEquiv, Equiv.toHomeomorphOfDiscrete]

@[simp, grind =]
theorem curryNatEquiv_symm_apply (v : C₀(ℕ, F)) (m n : ℕ) :
    (curryNatEquiv (𝕜 := 𝕜)).symm v m n = v (Nat.pair m n) := by
  simp [curryNatEquiv, Equiv.toHomeomorphOfDiscrete]

@[simp, grind =]
theorem curryNatEquiv_single_single (m n : ℕ) (y : F) :
    curryNatEquiv (𝕜 := 𝕜) (single m (single n y)) = single (Nat.pair m n) y := by
  ext k
  rw [curryNatEquiv_apply]
  rcases eq_or_ne k (Nat.pair m n) with rfl | hk
  · simp [Nat.unpair_pair]
  · have hpair : (Nat.unpair k).1 ≠ m ∨ (Nat.unpair k).2 ≠ n := by
      by_contra! h
      exact hk (by rw [← Nat.pair_unpair k, h.1, h.2])
    rcases hpair with hm | hn
    · simp [single_apply, hm, hk]
    · by_cases hm : (Nat.unpair k).1 = m <;> simp [single_apply, hm, hn, hk]

end CurryNatEquiv

end PaperLib.ZeroAtInftyContinuousMap

namespace PaperLib.CompletedInjectiveTensor

open TauCeti.CompletedInjectiveTensor

section C0ScalarEquiv

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The canonical linear isometric equivalence `C₀(ℕ, 𝕜) ⊗̂ε C₀(ℕ, 𝕜) ≃ₗᵢ[𝕜] C₀(ℕ, 𝕜)` obtained
by composing `c0VecEquiv` with `PaperLib.ZeroAtInftyContinuousMap.curryNatEquiv`. -/
noncomputable def c0ScalarEquiv :
    TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜) ≃ₗᵢ[𝕜] C₀(ℕ, 𝕜) :=
  (c0VecEquiv (𝕜 := 𝕜) (F := C₀(ℕ, 𝕜))).trans
    (PaperLib.ZeroAtInftyContinuousMap.curryNatEquiv (𝕜 := 𝕜))

theorem c0ScalarEquiv_def :
    c0ScalarEquiv (𝕜 := 𝕜) =
      (c0VecEquiv (𝕜 := 𝕜) (F := C₀(ℕ, 𝕜))).trans
        (PaperLib.ZeroAtInftyContinuousMap.curryNatEquiv (𝕜 := 𝕜)) := by
  rw [c0ScalarEquiv]

@[simp, grind =]
theorem c0ScalarEquiv_tmul_apply (x y : C₀(ℕ, 𝕜)) (k : ℕ) :
    c0ScalarEquiv
      ((⟨x ⊗ₜ[𝕜] y⟩ : TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜)) :
        TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜)) k =
      x (Nat.unpair k).1 * y (Nat.unpair k).2 := by
  simp [c0ScalarEquiv]

@[simp, grind =]
theorem c0ScalarEquiv_single_tmul_single (m n : ℕ) (a b : 𝕜) :
    c0ScalarEquiv
      ((⟨_root_.ZeroAtInftyContinuousMap.single m a ⊗ₜ[𝕜]
          _root_.ZeroAtInftyContinuousMap.single n b⟩ :
        TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜)) :
          TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜)) =
      _root_.ZeroAtInftyContinuousMap.single (Nat.pair m n) (a * b) := by
  ext k
  rw [c0ScalarEquiv_tmul_apply]
  rcases eq_or_ne k (Nat.pair m n) with rfl | hk
  · simp [Nat.unpair_pair]
  · have hpair : (Nat.unpair k).1 ≠ m ∨ (Nat.unpair k).2 ≠ n := by
      by_contra! h
      exact hk (by rw [← Nat.pair_unpair k, h.1, h.2])
    rcases hpair with hm | hn
    · simp [_root_.ZeroAtInftyContinuousMap.single_apply, hm, hk]
    · simp [_root_.ZeroAtInftyContinuousMap.single_apply, hn, hk]

@[simp, grind =]
theorem c0ScalarEquiv_symm_single (k : ℕ) (c : 𝕜) :
    (c0ScalarEquiv (𝕜 := 𝕜)).symm (_root_.ZeroAtInftyContinuousMap.single k c) =
      ((⟨_root_.ZeroAtInftyContinuousMap.single (Nat.unpair k).1 c ⊗ₜ[𝕜]
          _root_.ZeroAtInftyContinuousMap.single (Nat.unpair k).2 (1 : 𝕜)⟩ :
        TauCeti.InjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜)) :
          TauCeti.CompletedInjectiveTensor 𝕜 C₀(ℕ, 𝕜) C₀(ℕ, 𝕜)) := by
  refine (c0ScalarEquiv (𝕜 := 𝕜)).symm_apply_eq.2 ?_
  rw [c0ScalarEquiv_single_tmul_single, Nat.pair_unpair, mul_one]

end C0ScalarEquiv

end PaperLib.CompletedInjectiveTensor

/-! ### Ryan's projective tensor identification for `ℓ¹` -/

namespace PaperLib.CompletedProjectiveTensor

open TauCeti.CompletedProjectiveTensor

section L1VecEquiv

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma memℓp_smul_seq (x : ℓ^1(ℕ, 𝕜)) (y : F) :
    Memℓp (fun n ↦ x n • y) 1 := by
  refine memℓp_gen ?_
  simpa [norm_smul] using ((lp.hasSum_norm_one x).summable.mul_right ‖y‖)

private lemma norm_smul_seq_le (x : ℓ^1(ℕ, 𝕜)) (y : F) :
    ‖(⟨fun n ↦ x n • y, memℓp_smul_seq x y⟩ : ℓ^1(ℕ, F))‖ ≤ ‖x‖ * ‖y‖ := by
  refine lp.norm_le_of_tsum_le (by simp) (by positivity) ?_
  have hsum :
      ∑' n : ℕ, ‖x n • y‖ ^ (1 : ℝ≥0∞).toReal = (‖x‖ * ‖y‖) ^ (1 : ℝ≥0∞).toReal := by
    calc
      ∑' n : ℕ, ‖x n • y‖ ^ (1 : ℝ≥0∞).toReal
          = ∑' n : ℕ, ‖x n‖ * ‖y‖ := by simp [norm_smul]
      _ = (∑' n : ℕ, ‖x n‖) * ‖y‖ := tsum_mul_right
      _ = (‖x‖ * ‖y‖) ^ (1 : ℝ≥0∞).toReal := by
        simp [(lp.hasSum_norm_one x).tsum_eq]
  exact hsum.le

private noncomputable def l1VecBilinear : ℓ^1(ℕ, 𝕜) →L[𝕜] F →L[𝕜] ℓ^1(ℕ, F) :=
  LinearMap.mkContinuous₂
    { toFun x :=
        { toFun y := ⟨fun n ↦ x n • y, memℓp_smul_seq x y⟩
          map_add' y₁ y₂ := by ext n; exact smul_add (x n) y₁ y₂
          map_smul' c y := by ext n; exact smul_comm (x n) c y }
      map_add' x₁ x₂ := by ext y n; exact add_smul (x₁ n) (x₂ n) y
      map_smul' c x := by ext y n; exact mul_smul c (x n) y }
    1 fun x y ↦ by simpa using norm_smul_seq_le x y

private lemma l1VecBilinear_apply_apply (x : ℓ^1(ℕ, 𝕜)) (y : F) (n : ℕ) :
    l1VecBilinear x y n = x n • y :=
  rfl

private lemma norm_l1VecBilinear_le : ‖l1VecBilinear (𝕜 := 𝕜) (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private lemma summable_norm_tmulL_single (v : ℓ^1(ℕ, F)) :
    Summable fun n : ℕ ↦
      ‖tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F) (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (lp.hasSum_norm_one v).summable
  calc
    ‖tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F) (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n)‖
        ≤ ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1‖ * ‖v n‖ := by
      simp
    _ = ‖v n‖ := by simp [lp.norm_single zero_lt_one]

private lemma summable_tmulL_single (v : ℓ^1(ℕ, F)) :
    Summable fun n : ℕ ↦
      tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F) (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n) :=
  .of_norm (summable_norm_tmulL_single (𝕜 := 𝕜) v)

private lemma norm_tsum_tmulL_single_le (v : ℓ^1(ℕ, F)) :
    ‖∑' n : ℕ,
        tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
          (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n)‖ ≤
      ‖v‖ := by
  calc
    ‖∑' n : ℕ,
        tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
          (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n)‖
        ≤ ∑' n : ℕ,
            ‖tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
              (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n)‖ :=
      norm_tsum_le_tsum_norm (summable_norm_tmulL_single (𝕜 := 𝕜) v)
    _ ≤ ∑' n : ℕ, ‖v n‖ := by
      refine (summable_norm_tmulL_single (𝕜 := 𝕜) v).tsum_le_tsum (fun n ↦ ?_)
        (lp.hasSum_norm_one v).summable
      calc
        ‖tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
            (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n)‖
            ≤ ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1‖ * ‖v n‖ := by
          simp
        _ = ‖v n‖ := by simp [lp.norm_single zero_lt_one]
    _ = ‖v‖ := (lp.hasSum_norm_one v).tsum_eq

private noncomputable def l1VecInverse :
    ℓ^1(ℕ, F) →L[𝕜] TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F :=
  LinearMap.mkContinuous
    { toFun v := ∑' n : ℕ,
        tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F) (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n)
      map_add' v₁ v₂ := by
        have hcongr :
            (fun n : ℕ ↦ tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
              (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) ((v₁ + v₂) n)) =
              fun n : ℕ ↦
                tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
                  (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v₁ n) +
                tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
                  (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v₂ n) := by
          ext n
          exact map_add _ (v₁ n) (v₂ n)
        rw [hcongr]
        exact (summable_tmulL_single (𝕜 := 𝕜) v₁).tsum_add (summable_tmulL_single (𝕜 := 𝕜) v₂)
      map_smul' c v := by
        have hcongr :
            (fun n : ℕ ↦ tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
              (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) ((c • v) n)) =
              fun n : ℕ ↦
                c • tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
                  (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n) := by
          ext n
          exact map_smul _ c (v n)
        rw [RingHom.id_apply, hcongr]
        exact (summable_tmulL_single (𝕜 := 𝕜) v).tsum_const_smul c }
    1 fun v ↦ by simpa using norm_tsum_tmulL_single_le (𝕜 := 𝕜) v

private lemma l1VecInverse_apply (v : ℓ^1(ℕ, F)) :
    l1VecInverse (𝕜 := 𝕜) v = ∑' n : ℕ,
      tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
        (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n) :=
  rfl

section Complete

variable [CompleteSpace F]

private noncomputable def l1VecForward :
    TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F →L[𝕜] ℓ^1(ℕ, F) :=
  liftIsometry 𝕜 ℓ^1(ℕ, 𝕜) F ℓ^1(ℕ, F) l1VecBilinear

private lemma norm_l1VecForward_le : ‖l1VecForward (𝕜 := 𝕜) (F := F)‖ ≤ 1 := by
  simpa [l1VecForward, (liftIsometry 𝕜 ℓ^1(ℕ, 𝕜) F ℓ^1(ℕ, F)).norm_map] using
    norm_l1VecBilinear_le (𝕜 := 𝕜) (F := F)

private lemma l1VecForward_tmul_apply (x : ℓ^1(ℕ, 𝕜)) (y : F) (n : ℕ) :
    l1VecForward (tmulL x y) n = x n • y := by
  simp [l1VecForward, l1VecBilinear_apply_apply]

private lemma l1VecForward_l1VecInverse (v : ℓ^1(ℕ, F)) :
    l1VecForward (l1VecInverse (𝕜 := 𝕜) v) = v := by
  have hmap := ((summable_tmulL_single (𝕜 := 𝕜) v).hasSum).mapL (l1VecForward (𝕜 := 𝕜) (F := F))
  have hmap' : HasSum (fun n : ℕ ↦ lp.single 1 n (v n))
      (l1VecForward (l1VecInverse (𝕜 := 𝕜) v)) := by
    rw [l1VecInverse_apply]
    refine hmap.congr_fun fun n ↦ ?_
    ext m
    rw [l1VecForward_tmul_apply]
    by_cases h : m = n <;> simp [lp.single_apply, h]
  exact hmap'.unique (lp.hasSum_single ENNReal.one_ne_top v)

private lemma l1VecInverse_l1VecForward
    (u : TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) :
    l1VecInverse (𝕜 := 𝕜) (l1VecForward u) = u := by
  have hcomp :
      l1VecInverse (𝕜 := 𝕜) ∘L l1VecForward (𝕜 := 𝕜) (F := F) =
        ContinuousLinearMap.id 𝕜 (TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← tmulL_apply]
    rw [l1VecInverse_apply]
    let ty : ℓ^1(ℕ, 𝕜) →L[𝕜] TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F :=
      (ContinuousLinearMap.apply 𝕜 (TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) y).comp
        (tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F))
    have hx : HasSum (fun n : ℕ ↦ lp.single 1 n (x n)) x :=
      lp.hasSum_single ENNReal.one_ne_top x
    have hxy : HasSum (fun n : ℕ ↦ tmulL (𝕜 := 𝕜) (lp.single 1 n (x n)) y) (tmulL x y) := by
      simpa [ty] using hx.mapL ty
    have hcongr :
        (fun n : ℕ ↦ tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
          (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (l1VecForward (tmulL x y) n)) =
          fun n : ℕ ↦ tmulL (𝕜 := 𝕜) (lp.single 1 n (x n)) y := by
      ext n
      have hsingle : lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (x n) =
          (x n) • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [l1VecForward_tmul_apply, hsingle, map_smul, map_smul, smul_apply]
    rw [hcongr]
    exact hxy.tsum_eq
  exact congr($hcomp u)

/-- Ryan's classical projective tensor identification `ℓ^1(ℕ, 𝕜) ⊗̂π F ≃ₗᵢ[𝕜] ℓ^1(ℕ, F)` sending
`tmulL x y` to `n ↦ x n • y` when `F` is a Banach space. -/
noncomputable def l1VecEquiv :
    TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F ≃ₗᵢ[𝕜] ℓ^1(ℕ, F) :=
  LinearIsometryEquiv.ofBounds
    { toLinearMap := (l1VecForward (𝕜 := 𝕜) (F := F)).toLinearMap
      invFun := l1VecInverse (𝕜 := 𝕜)
      left_inv := l1VecInverse_l1VecForward
      right_inv := l1VecForward_l1VecInverse }
    (fun u ↦ by
      calc
        ‖l1VecForward (𝕜 := 𝕜) (F := F) u‖
            ≤ ‖l1VecForward (𝕜 := 𝕜) (F := F)‖ * ‖u‖ :=
          (l1VecForward (𝕜 := 𝕜) (F := F)).le_opNorm u
        _ ≤ 1 * ‖u‖ := by gcongr; exact norm_l1VecForward_le
        _ = ‖u‖ := one_mul _)
    (fun v ↦ norm_tsum_tmulL_single_le (𝕜 := 𝕜) v)

@[grind =]
theorem l1VecEquiv_tmul_apply (x : ℓ^1(ℕ, 𝕜)) (y : F) (n : ℕ) :
    l1VecEquiv (tmulL x y) n = x n • y :=
  l1VecForward_tmul_apply x y n

@[simp, grind =]
theorem l1VecEquiv_coe_tmul_apply (x : ℓ^1(ℕ, 𝕜)) (y : F) (n : ℕ) :
    l1VecEquiv ((⟨x ⊗ₜ[𝕜] y⟩ : TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) :
      TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) n = x n • y := by
  rw [← tmulL_apply, l1VecEquiv_tmul_apply]

@[grind =]
theorem l1VecEquiv_single_one_tmul (n : ℕ) (y : F) :
    l1VecEquiv (tmulL (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) y) = lp.single 1 n y := by
  ext m
  rw [l1VecEquiv_tmul_apply]
  by_cases h : m = n <;> simp [lp.single_apply, h]

@[simp, grind =]
theorem l1VecEquiv_symm_single (n : ℕ) (y : F) :
    (l1VecEquiv (𝕜 := 𝕜) (F := F)).symm (lp.single 1 n y) =
      tmulL (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) y :=
  (l1VecEquiv (𝕜 := 𝕜) (F := F)).symm_apply_eq.2 (l1VecEquiv_single_one_tmul n y).symm

theorem l1VecEquiv_def (v : ℓ^1(ℕ, F)) :
    (l1VecEquiv (𝕜 := 𝕜) (F := F)).symm v =
      ∑' n : ℕ, tmulL (𝕜 := 𝕜) (E := ℓ^1(ℕ, 𝕜)) (F := F)
        (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) (v n) := by
  change l1VecInverse (𝕜 := 𝕜) v = _
  rw [l1VecInverse_apply]

end Complete

end L1VecEquiv

end PaperLib.CompletedProjectiveTensor

namespace PaperLib.TensorProduct

open _root_.TensorProduct

/-- The projective seminorm of any algebraic tensor `u : ℓ^1(ℕ, 𝕜) ⊗[𝕜] F` into a Banach space
`F` equals the sum of the norms of the coordinates of its image in `ℓ^1(ℕ, F)`. -/
theorem projectiveSeminorm_l1_eq_tsum {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (u : ℓ^1(ℕ, 𝕜) ⊗[𝕜] F) :
    projectiveSeminorm 𝕜 ℓ^1(ℕ, 𝕜) F u =
      ∑' n : ℕ,
        ‖PaperLib.CompletedProjectiveTensor.l1VecEquiv
          ((⟨u⟩ : TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) :
            TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) n‖ := by
  set w : TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F :=
    ((⟨u⟩ : TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F) :
      TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F)
  calc
    projectiveSeminorm 𝕜 ℓ^1(ℕ, 𝕜) F u
        = ‖(⟨u⟩ : TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) F)‖ :=
      (TauCeti.ProjectiveTensor.norm_def _).symm
    _ = ‖w‖ := (Completion.norm_coe _).symm
    _ = ‖PaperLib.CompletedProjectiveTensor.l1VecEquiv w‖ :=
      (PaperLib.CompletedProjectiveTensor.l1VecEquiv.norm_map w).symm
    _ = ∑' n : ℕ, ‖PaperLib.CompletedProjectiveTensor.l1VecEquiv w n‖ :=
      (lp.hasSum_norm_one _).tsum_eq.symm

end PaperLib.TensorProduct

namespace PaperLib.lp

open _root_.lp

section CurryOneNatEquiv

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma memℓp_curryOneNat (w : ℓ^1(ℕ, ℓ^1(ℕ, F))) :
    Memℓp (fun k : ℕ ↦ w (Nat.unpair k).1 (Nat.unpair k).2) 1 := by
  set a : ℕ × ℕ → ℝ := fun p ↦ ‖w p.1 p.2‖
  have ha_nonneg : 0 ≤ a := fun _ ↦ norm_nonneg _
  have hrow (m : ℕ) : Summable fun n : ℕ ↦ a (m, n) :=
    (_root_.lp.hasSum_norm_one (w m)).summable
  have houter : Summable fun m : ℕ ↦ ∑' n : ℕ, a (m, n) := by
    refine (_root_.lp.hasSum_norm_one w).summable.congr fun m ↦ ?_
    exact (_root_.lp.hasSum_norm_one (w m)).tsum_eq.symm
  have ha : Summable a := (summable_prod_of_nonneg ha_nonneg).2 ⟨hrow, houter⟩
  have hcomp : Summable (a ∘ Nat.pairEquiv.symm) := Nat.pairEquiv.symm.summable_iff.2 ha
  refine memℓp_gen ?_
  simpa [a, Function.comp_def] using hcomp

private lemma norm_curryOneNat (w : ℓ^1(ℕ, ℓ^1(ℕ, F))) :
    ‖(⟨fun k : ℕ ↦ w (Nat.unpair k).1 (Nat.unpair k).2, memℓp_curryOneNat w⟩ : ℓ^1(ℕ, F))‖ =
      ‖w‖ := by
  set z : ℓ^1(ℕ, F) := ⟨fun k : ℕ ↦ w (Nat.unpair k).1 (Nat.unpair k).2, memℓp_curryOneNat w⟩
  set a : ℕ × ℕ → ℝ := fun p ↦ ‖w p.1 p.2‖
  have ha_nonneg : 0 ≤ a := fun _ ↦ norm_nonneg _
  have hrow (m : ℕ) : Summable fun n : ℕ ↦ a (m, n) :=
    (_root_.lp.hasSum_norm_one (w m)).summable
  have houter : Summable fun m : ℕ ↦ ∑' n : ℕ, a (m, n) := by
    refine (_root_.lp.hasSum_norm_one w).summable.congr fun m ↦ ?_
    exact (_root_.lp.hasSum_norm_one (w m)).tsum_eq.symm
  have ha : Summable a := (summable_prod_of_nonneg ha_nonneg).2 ⟨hrow, houter⟩
  calc
    ‖z‖ = ∑' k : ℕ, ‖z k‖ := (_root_.lp.hasSum_norm_one z).tsum_eq.symm
    _ = ∑' k : ℕ, a (Nat.pairEquiv.symm k) := rfl
    _ = ∑' p : ℕ × ℕ, a p := Nat.pairEquiv.symm.tsum_eq a
    _ = ∑' (m : ℕ) (n : ℕ), a (m, n) := ha.tsum_prod' hrow
    _ = ∑' m : ℕ, ‖w m‖ := by
      congr with m
      exact (_root_.lp.hasSum_norm_one (w m)).tsum_eq
    _ = ‖w‖ := (_root_.lp.hasSum_norm_one w).tsum_eq

private lemma memℓp_uncurryOneNat_inner (v : ℓ^1(ℕ, F)) (m : ℕ) :
    Memℓp (fun n : ℕ ↦ v (Nat.pair m n)) 1 := by
  have hv : Summable fun k : ℕ ↦ ‖v k‖ := (_root_.lp.hasSum_norm_one v).summable
  have hpair : Summable ((fun k : ℕ ↦ ‖v k‖) ∘ Nat.pairEquiv) :=
    Nat.pairEquiv.summable_iff.2 hv
  have hrow : Summable fun n : ℕ ↦ ‖v (Nat.pair m n)‖ :=
    hpair.prod_factor m
  refine memℓp_gen ?_
  simpa using hrow

private lemma memℓp_uncurryOneNat (v : ℓ^1(ℕ, F)) :
    Memℓp (fun m : ℕ ↦
      (⟨fun n : ℕ ↦ v (Nat.pair m n), memℓp_uncurryOneNat_inner v m⟩ : ℓ^1(ℕ, F))) 1 := by
  have hv : Summable fun k : ℕ ↦ ‖v k‖ := (_root_.lp.hasSum_norm_one v).summable
  have hpair : Summable fun p : ℕ × ℕ ↦ ‖v (Nat.pair p.1 p.2)‖ :=
    Nat.pairEquiv.summable_iff.2 hv
  have houter := hpair.prod
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine houter.congr fun m ↦ ?_
  exact (_root_.lp.hasSum_norm_one
    (⟨fun n : ℕ ↦ v (Nat.pair m n), memℓp_uncurryOneNat_inner v m⟩ : ℓ^1(ℕ, F))).tsum_eq

/-- The linear isometric equivalence `ℓ^1(ℕ, ℓ^1(ℕ, F)) ≃ₗᵢ[𝕜] ℓ^1(ℕ, F)` induced by Szudzik's
square pairing `Nat.pairEquiv : ℕ × ℕ ≃ ℕ`. -/
noncomputable def curryOneNatEquiv : ℓ^1(ℕ, ℓ^1(ℕ, F)) ≃ₗᵢ[𝕜] ℓ^1(ℕ, F) where
  toFun w := ⟨fun k : ℕ ↦ w (Nat.unpair k).1 (Nat.unpair k).2, memℓp_curryOneNat w⟩
  invFun v :=
    ⟨fun m : ℕ ↦ ⟨fun n : ℕ ↦ v (Nat.pair m n), memℓp_uncurryOneNat_inner v m⟩,
      memℓp_uncurryOneNat v⟩
  left_inv w := by
    ext m n
    simp [Nat.unpair_pair]
  right_inv v := by
    ext k
    simp [Nat.pair_unpair]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := norm_curryOneNat

@[simp, grind =]
theorem curryOneNatEquiv_apply (w : ℓ^1(ℕ, ℓ^1(ℕ, F))) (k : ℕ) :
    curryOneNatEquiv (𝕜 := 𝕜) w k = w (Nat.unpair k).1 (Nat.unpair k).2 := by
  rw [curryOneNatEquiv]
  rfl

@[simp, grind =]
theorem curryOneNatEquiv_symm_apply (v : ℓ^1(ℕ, F)) (m n : ℕ) :
    (curryOneNatEquiv (𝕜 := 𝕜)).symm v m n = v (Nat.pair m n) := by
  rw [curryOneNatEquiv]
  rfl

@[simp, grind =]
theorem curryOneNatEquiv_single_single (m n : ℕ) (y : F) :
    curryOneNatEquiv (𝕜 := 𝕜) (_root_.lp.single 1 m (_root_.lp.single 1 n y)) =
      _root_.lp.single 1 (Nat.pair m n) y := by
  ext k
  rw [curryOneNatEquiv_apply]
  rcases eq_or_ne k (Nat.pair m n) with rfl | hk
  · simp [Nat.unpair_pair]
  · have hpair : (Nat.unpair k).1 ≠ m ∨ (Nat.unpair k).2 ≠ n := by
      by_contra! h
      exact hk (by rw [← Nat.pair_unpair k, h.1, h.2])
    rcases hpair with hm | hn
    · simp [_root_.lp.single_apply, hm, hk]
    · by_cases hm : (Nat.unpair k).1 = m <;>
        simp [_root_.lp.single_apply, hm, hn, hk]

end CurryOneNatEquiv

end PaperLib.lp

namespace PaperLib.CompletedProjectiveTensor

open TauCeti.CompletedProjectiveTensor

section L1ScalarEquiv

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The canonical linear isometric equivalence `ℓ^1(ℕ, 𝕜) ⊗̂π ℓ^1(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ^1(ℕ, 𝕜)`
obtained by composing `l1VecEquiv` with `PaperLib.lp.curryOneNatEquiv`. -/
noncomputable def l1ScalarEquiv :
    TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ^1(ℕ, 𝕜) :=
  (l1VecEquiv (𝕜 := 𝕜) (F := ℓ^1(ℕ, 𝕜))).trans (PaperLib.lp.curryOneNatEquiv (𝕜 := 𝕜))

theorem l1ScalarEquiv_def :
    l1ScalarEquiv (𝕜 := 𝕜) =
      (l1VecEquiv (𝕜 := 𝕜) (F := ℓ^1(ℕ, 𝕜))).trans (PaperLib.lp.curryOneNatEquiv (𝕜 := 𝕜)) := by
  rw [l1ScalarEquiv]

@[grind =]
theorem l1ScalarEquiv_tmul_apply (x y : ℓ^1(ℕ, 𝕜)) (k : ℕ) :
    l1ScalarEquiv (tmulL x y) k = x (Nat.unpair k).1 * y (Nat.unpair k).2 := by
  simp [l1ScalarEquiv]

@[simp, grind =]
theorem l1ScalarEquiv_coe_tmul_apply (x y : ℓ^1(ℕ, 𝕜)) (k : ℕ) :
    l1ScalarEquiv
      ((⟨x ⊗ₜ[𝕜] y⟩ : TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜)) :
        TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜)) k =
      x (Nat.unpair k).1 * y (Nat.unpair k).2 := by
  rw [← tmulL_apply, l1ScalarEquiv_tmul_apply]

@[grind =]
theorem l1ScalarEquiv_single_tmul_single (m n : ℕ) (a b : 𝕜) :
    l1ScalarEquiv
      (tmulL (_root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 m a)
        (_root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n b)) =
      _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (Nat.pair m n) (a * b) := by
  ext k
  rw [l1ScalarEquiv_tmul_apply]
  rcases eq_or_ne k (Nat.pair m n) with rfl | hk
  · simp [Nat.unpair_pair]
  · have hpair : (Nat.unpair k).1 ≠ m ∨ (Nat.unpair k).2 ≠ n := by
      by_contra! h
      exact hk (by rw [← Nat.pair_unpair k, h.1, h.2])
    rcases hpair with hm | hn
    · simp [_root_.lp.single_apply, hm, hk]
    · simp [_root_.lp.single_apply, hn, hk]

@[simp, grind =]
theorem l1ScalarEquiv_symm_single (k : ℕ) (c : 𝕜) :
    (l1ScalarEquiv (𝕜 := 𝕜)).symm (_root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k c) =
      tmulL (_root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (Nat.unpair k).1 c)
        (_root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (Nat.unpair k).2 1) := by
  refine (l1ScalarEquiv (𝕜 := 𝕜)).symm_apply_eq.2 ?_
  rw [l1ScalarEquiv_single_tmul_single, Nat.pair_unpair, mul_one]

end L1ScalarEquiv

end PaperLib.CompletedProjectiveTensor

namespace PaperLib.TensorProduct

open _root_.TensorProduct

/-- Every finite linear combination `∑ i ∈ A, ∑ j ∈ B, c i j • (e_i ⊗ₜ e_j)` of canonical unit
vectors in `ℓ^1(ℕ, 𝕜) ⊗[𝕜] ℓ^1(ℕ, 𝕜)` has projective seminorm equal to `∑ i ∈ A, ∑ j ∈ B, ‖c i j‖`.
-/
theorem projectiveSeminorm_l1_sum_single {𝕜 : Type*} [RCLike 𝕜]
    (A B : Finset ℕ) (c : ℕ → ℕ → 𝕜) :
    projectiveSeminorm 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜)
      (∑ i ∈ A, ∑ j ∈ B,
        c i j • (_root_.lp.single 1 i (1 : 𝕜) ⊗ₜ[𝕜] _root_.lp.single 1 j (1 : 𝕜))) =
      ∑ i ∈ A, ∑ j ∈ B, ‖c i j‖ := by
  set e : ℕ → ℓ^1(ℕ, 𝕜) := fun i ↦ _root_.lp.single 1 i (1 : 𝕜)
  set u : ℓ^1(ℕ, 𝕜) ⊗[𝕜] ℓ^1(ℕ, 𝕜) :=
    ∑ i ∈ A, ∑ j ∈ B, c i j • (e i ⊗ₜ[𝕜] e j)
  set w : TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜) :=
    ((⟨u⟩ : TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜)) :
      TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜))
  have hw_eq :
      PaperLib.CompletedProjectiveTensor.l1ScalarEquiv w =
        ∑ i ∈ A, ∑ j ∈ B,
          _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (Nat.pair i j) (c i j) := by
    have hcoe :
        w = ∑ i ∈ A, ∑ j ∈ B,
          c i j • TauCeti.CompletedProjectiveTensor.tmulL (e i) (e j) := by
      have hmap :
          w = (Completion.toComplL :
                TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜) →L[𝕜]
                  TauCeti.CompletedProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜))
              ((TauCeti.ProjectiveTensor.linearEquiv 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜)).symm u) := by
        simp [w]
      rw [hmap]
      simp only [u, map_sum, map_smul, TauCeti.ProjectiveTensor.linearEquiv_symm_apply,
        Completion.coe_toComplL, TauCeti.CompletedProjectiveTensor.tmulL_apply]
    rw [hcoe, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, PaperLib.CompletedProjectiveTensor.l1ScalarEquiv_single_tmul_single,
      one_mul, ← _root_.lp.single_smul, smul_eq_mul, mul_one]
  let emb : ℕ × ℕ ↪ ℕ := Nat.pairEquiv.toEmbedding
  set S : Finset ℕ := (A ×ˢ B).map emb
  have hsum_S :
      ∑ i ∈ A, ∑ j ∈ B, _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (Nat.pair i j) (c i j) =
        ∑ k ∈ S,
          _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (c (Nat.unpair k).1 (Nat.unpair k).2) := by
    rw [Finset.sum_map, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    simp [emb, Nat.unpair_pair]
  have hnorm_S :
      ‖∑ k ∈ S,
          _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (c (Nat.unpair k).1 (Nat.unpair k).2)‖ =
        ∑ i ∈ A, ∑ j ∈ B, ‖c i j‖ := by
    have h1 := _root_.lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 1) (by simp)
      (fun k : ℕ ↦ c (Nat.unpair k).1 (Nat.unpair k).2) S
    simp only [ENNReal.toReal_one, Real.rpow_one] at h1
    rw [h1, Finset.sum_map, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    simp [emb, Nat.unpair_pair]
  calc
    projectiveSeminorm 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜) u
        = ‖(⟨u⟩ : TauCeti.ProjectiveTensor 𝕜 ℓ^1(ℕ, 𝕜) ℓ^1(ℕ, 𝕜))‖ :=
      (TauCeti.ProjectiveTensor.norm_def _).symm
    _ = ‖w‖ := (Completion.norm_coe _).symm
    _ = ‖PaperLib.CompletedProjectiveTensor.l1ScalarEquiv w‖ :=
      (PaperLib.CompletedProjectiveTensor.l1ScalarEquiv.norm_map w).symm
    _ = ∑ i ∈ A, ∑ j ∈ B, ‖c i j‖ := by rw [hw_eq, hsum_S, hnorm_S]

end PaperLib.TensorProduct
