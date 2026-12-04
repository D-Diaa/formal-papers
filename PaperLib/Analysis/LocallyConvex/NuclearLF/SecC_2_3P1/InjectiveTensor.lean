/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import TauCeti.Analysis.Normed.Module.TensorProduct.Isometry

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Locally Convex Injective Tensor Products and Product Distributivity

This module develops the locally convex injective tensor product
`LocallyConvex.InjectiveTensor 𝕜 E F` ($E \otimes_\varepsilon F$), its separated uniform
completion `LocallyConvex.CompletedInjectiveTensor 𝕜 E F` ($E \widehat{\otimes}_\varepsilon F$),
permanence and comparison results, Grothendieck's $\pi = \varepsilon$ isomorphism for nuclear
spaces, and the finite and arbitrary product distributivity theorems.

## Main declarations

- `Seminorm.injectiveTensor_map_le`, `Seminorm.injectiveTensor_le_of_le_smul`,
  `Seminorm.injectiveTensor_comm`, `Seminorm.injectiveTensor_comp_eq`,
  `Seminorm.injectiveTensor_pi_finsetSup_eq`: functoriality, symmetry, embedding pullback, and
  product cross-seminorm identity for `Seminorm.injectiveTensor`.
- `LocallyConvex.InjectiveTensor`: locally convex injective tensor product (`equiv`, `tmul`,
  `seminorm`, `withSeminorms`, `instT2Space`, `map`, `commCLE`,
  `isInjectiveTopologicalHomomorphism_map`, `isInjectiveTopologicalHomomorphism_map_subtypeL`,
  `piProdCLE`), and `WithSeminorms.injectiveTensor`, `WithSeminorms.injectiveTensor_finsetSup`,
  `WithSeminorms.injectiveTensor_monotone`.
- `LocallyConvex.CompletedInjectiveTensor`: separated uniform completion (`tmul`, `seminorm`,
  `map`, `commCLE`, `isInjectiveTopologicalHomomorphism_map`,
  `isInjectiveTopologicalHomomorphism_map_subtypeL`, `piProdCLE`),
  `WithSeminorms.completedInjectiveTensor`, `WithSeminorms.completedInjectiveTensor_monotone`, and
  `IsFrechetSpace.completedInjectiveTensor`.
- `LocallyConvex.ProjectiveTensor.toInjectiveTensor`,
  `LocallyConvex.CompletedProjectiveTensor.toCompletedInjectiveTensor`,
  `LocallyConvex.ProjectiveTensor.equivInjectiveTensorOfNuclear`,
  `LocallyConvex.CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear`:
  canonical $\pi \to \varepsilon$ comparison maps and Grothendieck's $\pi = \varepsilon$
  isomorphisms for nuclear spaces.

## Source correspondence

- Trèves, *Topological Vector Spaces, Distributions and Kernels*, Proposition 43.7:
  `LocallyConvex.InjectiveTensor.isInjectiveTopologicalHomomorphism_map`,
  `LocallyConvex.CompletedInjectiveTensor.isInjectiveTopologicalHomomorphism_map`.
- Jarchow, *Locally Convex Spaces*, §16.3 Theorem 1:
  `Seminorm.injectiveTensor_pi_finsetSup_eq`, `LocallyConvex.InjectiveTensor.piProdCLE`,
  `LocallyConvex.CompletedInjectiveTensor.piProdCLE`.
- Grothendieck's $\pi = \varepsilon$ theorem:
  `LocallyConvex.ProjectiveTensor.equivInjectiveTensorOfNuclear`,
  `LocallyConvex.CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear`.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped BigOperators NNReal TensorProduct Uniformity

/-! ### Additional properties of `Seminorm.injectiveTensor` -/

namespace Seminorm

section NontriviallyNormed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Upper bound `(p.injectiveTensor q) (x ⊗ₜ y) ≤ p x * q y` on pure tensors. -/
theorem injectiveTensor_tmul_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    (p.injectiveTensor q) (x ⊗ₜ[𝕜] y) ≤ p x * q y :=
  (p.injectiveTensor_le_projectiveTensor q _).trans (p.projectiveTensor_tmul_le q x y)

/-- Functorial seminorm estimate for `TensorProduct.map` under injective cross-seminorms. -/
theorem injectiveTensor_map_le {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    {p₁ : Seminorm 𝕜 E₁} {p₂ : Seminorm 𝕜 E₂} {q₁ : Seminorm 𝕜 F₁} {q₂ : Seminorm 𝕜 F₂}
    {f : E₁ →ₗ[𝕜] E₂} {g : F₁ →ₗ[𝕜] F₂} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ x, p₂ (f x) ≤ C₁ * p₁ x) (hg : ∀ y, q₂ (g y) ≤ C₂ * q₁ y) (z : E₁ ⊗[𝕜] F₁) :
    (p₂.injectiveTensor q₂) (TensorProduct.map f g z) ≤
      (C₁ * C₂) * (p₁.injectiveTensor q₁) z := by
  let fPre : p₁.Pre →L[𝕜] p₂.Pre :=
    (p₂.toPre.toLinearMap.comp (f.comp p₁.ofPre.toLinearMap)).mkContinuous C₁ fun x ↦ by
      simpa [norm_toPre, ofPre_apply, Pre.norm_def] using hf x.toCarrier
  let gPre : q₁.Pre →L[𝕜] q₂.Pre :=
    (q₂.toPre.toLinearMap.comp (g.comp q₁.ofPre.toLinearMap)).mkContinuous C₂ fun y ↦ by
      simpa [norm_toPre, ofPre_apply, Pre.norm_def] using hg y.toCarrier
  have hfg : TensorProduct.map fPre.toLinearMap gPre.toLinearMap
      (TensorProduct.congr p₁.toPre q₁.toPre z) =
      TensorProduct.congr p₂.toPre q₂.toPre (TensorProduct.map f g z) := by
    induction z with | tmul x y => simp [fPre, gPre] | add u v hu hv => simp [hu, hv]
  have hf_norm : ‖fPre‖ ≤ C₁ := LinearMap.mkContinuous_norm_le _ hC₁ _
  have hg_norm : ‖gPre‖ ≤ C₂ := LinearMap.mkContinuous_norm_le _ hC₂ _
  calc (p₂.injectiveTensor q₂) (TensorProduct.map f g z)
      = TensorProduct.injectiveSeminorm 𝕜 p₂.Pre q₂.Pre
          (TensorProduct.map fPre.toLinearMap gPre.toLinearMap
            (TensorProduct.congr p₁.toPre q₁.toPre z)) := by rw [injectiveTensor_def, hfg]
    _ ≤ ‖fPre‖ * ‖gPre‖ * (p₁.injectiveTensor q₁) z :=
        TensorProduct.injectiveSeminorm_map_le fPre gPre (TensorProduct.congr p₁.toPre q₁.toPre z)
    _ ≤ (C₁ * C₂) * (p₁.injectiveTensor q₁) z := by gcongr

/-- Scalar-domination monotonicity of `Seminorm.injectiveTensor`. -/
theorem injectiveTensor_le_of_le_smul {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    {C₁ C₂ : ℝ≥0} (hp : p₁ ≤ C₁ • p₂) (hq : q₁ ≤ C₂ • q₂) :
    p₁.injectiveTensor q₁ ≤ (C₁ * C₂) • (p₂.injectiveTensor q₂) := fun z ↦ by
  simpa only [TensorProduct.map_id, LinearMap.id_apply, smul_apply, NNReal.smul_def,
    NNReal.coe_mul, smul_eq_mul] using
    injectiveTensor_map_le (p₁ := p₂) (p₂ := p₁) (q₁ := q₂) (q₂ := q₁) (f := LinearMap.id)
      (g := LinearMap.id) C₁.coe_nonneg C₂.coe_nonneg (fun x ↦ hp x) (fun y ↦ hq y) z

end NontriviallyNormed

section RCLikeLemmas

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Over `[RCLike 𝕜]`, `Seminorm.injectiveTensor` is symmetric under `TensorProduct.comm`. -/
@[simp] theorem injectiveTensor_comm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    (q.injectiveTensor p) (TensorProduct.comm 𝕜 E F z) = (p.injectiveTensor q) z := by
  have hcomm : TensorProduct.congr q.toPre p.toPre (TensorProduct.comm 𝕜 E F z) =
      TensorProduct.comm 𝕜 p.Pre q.Pre (TensorProduct.congr p.toPre q.toPre z) := by
    induction z with | tmul x y => simp | add u v hu hv => simp [hu, hv]
  rw [injectiveTensor_def, injectiveTensor_def, hcomm, TensorProduct.injectiveSeminorm_comm]

private def tensorPair {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] (φ : A →ₗ[𝕜] 𝕜) (ψ : B →ₗ[𝕜] 𝕜) : A ⊗[𝕜] B →ₗ[𝕜] 𝕜 :=
  TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ φ ψ)

@[simp] private theorem tensorPair_tmul {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] (φ : A →ₗ[𝕜] 𝕜) (ψ : B →ₗ[𝕜] 𝕜) (a : A) (b : B) :
    tensorPair φ ψ (a ⊗ₜ[𝕜] b) = φ a * ψ b := rfl

private theorem injectiveTensor_le_iff_forall_dual {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    {z : E ⊗[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    (p.injectiveTensor q) z ≤ C ↔
      ∀ (φ : E →ₗ[𝕜] 𝕜) (ψ : F →ₗ[𝕜] 𝕜),
        (∀ x, ‖φ x‖ ≤ p x) → (∀ y, ‖ψ y‖ ≤ q y) → ‖tensorPair φ ψ z‖ ≤ C := by
  rw [injectiveTensor_def, TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one hC]
  refine ⟨fun h φ ψ hφ hψ ↦ ?_, fun h φPre ψPre hφ hψ ↦ ?_⟩
  · let φPre : StrongDual 𝕜 p.Pre :=
      (φ.comp p.ofPre.toLinearMap).mkContinuous 1 fun x ↦ by
        simpa [Pre.norm_def] using hφ x.toCarrier
    let ψPre : StrongDual 𝕜 q.Pre :=
      (ψ.comp q.ofPre.toLinearMap).mkContinuous 1 fun y ↦ by
        simpa [Pre.norm_def] using hψ y.toCarrier
    have hval : ∀ w : E ⊗[𝕜] F, tensorPair φ ψ w =
        ψPre (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
          (TensorProduct.congr p.toPre q.toPre w) φPre) := fun w ↦ by
      induction w with | tmul x y => simp [φPre, ψPre] | add u v hu hv => simp [hu, hv]
    rw [hval z]
    exact h φPre ψPre (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  · let φ : E →ₗ[𝕜] 𝕜 := φPre.toLinearMap.comp p.toPre.toLinearMap
    let ψ : F →ₗ[𝕜] 𝕜 := ψPre.toLinearMap.comp q.toPre.toLinearMap
    have hval : ∀ w : E ⊗[𝕜] F, ψPre (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
        (TensorProduct.congr p.toPre q.toPre w) φPre) = tensorPair φ ψ w := fun w ↦ by
      induction w with | tmul x y => simp [φ, ψ] | add u v hu hv => simp [hu, hv]
    rw [hval z]
    exact h φ ψ
      (fun x ↦ (φPre.le_opNorm (p.toPre x)).trans
        (by rw [norm_toPre]; exact mul_le_of_le_one_left (apply_nonneg p x) hφ))
      (fun y ↦ (ψPre.le_opNorm (q.toPre y)).trans
        (by rw [norm_toPre]; exact mul_le_of_le_one_left (apply_nonneg q y) hψ))

private theorem exists_dual_comp_of_le_comp {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] {p₂ : Seminorm 𝕜 B} {f : A →ₗ[𝕜] B}
    {φ : A →ₗ[𝕜] 𝕜} (hφ : ∀ x, ‖φ x‖ ≤ p₂ (f x)) :
    ∃ φ₂ : B →ₗ[𝕜] 𝕜, (∀ x, φ₂ (f x) = φ x) ∧ ∀ y, ‖φ₂ y‖ ≤ p₂ y := by
  have hker : LinearMap.ker f ≤ LinearMap.ker φ := fun x hx ↦
    LinearMap.mem_ker.mpr <| norm_eq_zero.mp <| le_antisymm
      (by simpa [LinearMap.mem_ker.mp hx] using hφ x) (norm_nonneg _)
  let φ₀ : LinearMap.range f →ₗ[𝕜] 𝕜 :=
    ((LinearMap.ker f).liftQ φ hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hφ₀ : ∀ x : A, φ₀ ⟨f x, ⟨x, rfl⟩⟩ = φ x := fun x ↦ by
    have hq : f.quotKerEquivRange.symm ⟨f x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x := by
      apply f.quotKerEquivRange.injective; rw [LinearEquiv.apply_symm_apply]; rfl
    change (LinearMap.ker f).liftQ φ hker (f.quotKerEquivRange.symm ⟨f x, ⟨x, rfl⟩⟩) = φ x
    rw [hq, Submodule.liftQ_apply]
  obtain ⟨φ₂, hφ₂_ext, hφ₂_le⟩ :=
    Module.Dual.exists_extension_of_le_seminorm (LinearMap.range f) φ₀ (p := p₂)
      fun ⟨_, ⟨x, hx⟩⟩ ↦ by subst hx; rw [hφ₀ x]; exact hφ x
  exact ⟨φ₂, fun x ↦ (hφ₂_ext ⟨f x, ⟨x, rfl⟩⟩).trans (hφ₀ x), hφ₂_le⟩

/-- Over `[RCLike 𝕜]`, injective cross-seminorms are preserved under pullback along any pair of
linear maps: `((p₂.comp f).injectiveTensor (q₂.comp g)) z = (p₂.injectiveTensor q₂) (map f g z)`.
This is the seminorm core of Trèves, Proposition 43.7. -/
theorem injectiveTensor_comp_eq {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    (p₂ : Seminorm 𝕜 E₂) (q₂ : Seminorm 𝕜 F₂) (f : E₁ →ₗ[𝕜] E₂) (g : F₁ →ₗ[𝕜] F₂)
    (z : E₁ ⊗[𝕜] F₁) :
    ((p₂.comp f).injectiveTensor (q₂.comp g)) z =
      (p₂.injectiveTensor q₂) (TensorProduct.map f g z) := by
  refine le_antisymm ?_ (by
    simpa only [one_mul] using
      injectiveTensor_map_le (p₁ := p₂.comp f) (p₂ := p₂) (q₁ := q₂.comp g) (q₂ := q₂)
        (f := f) (g := g) zero_le_one zero_le_one (fun _ ↦ by simp) (fun _ ↦ by simp) z)
  rw [injectiveTensor_le_iff_forall_dual (apply_nonneg _ _)]
  intro φ ψ hφ hψ
  obtain ⟨φ₂, hφ₂_ext, hφ₂_le⟩ := exists_dual_comp_of_le_comp hφ
  obtain ⟨ψ₂, hψ₂_ext, hψ₂_le⟩ := exists_dual_comp_of_le_comp hψ
  have heq : tensorPair φ ψ z = tensorPair φ₂ ψ₂ (TensorProduct.map f g z) := by
    induction z with | tmul x y => simp [hφ₂_ext x, hψ₂_ext y] | add u v hu hv => simp [hu, hv]
  rw [heq]
  exact (injectiveTensor_le_iff_forall_dual (apply_nonneg _ _)).mp le_rfl φ₂ ψ₂ hφ₂_le hψ₂_le

end RCLikeLemmas

/-! ### Exact injective cross-seminorm identity on products -/

section ProductSeminormIdentity

variable {𝕜 ι κ : Type*} [RCLike 𝕜]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
  {F : κ → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module 𝕜 (F j)]

private theorem exists_pi_dual_decomp (s : Finset ι)
    (p : ∀ i, Seminorm 𝕜 (E i)) (φ : (∀ i, E i) →ₗ[𝕜] 𝕜)
    (hφ : ∀ x, ‖φ x‖ ≤ (s.sup fun i ↦ (p i).comp (LinearMap.proj i)) x) :
    ∃ (φc : ∀ i, E i →ₗ[𝕜] 𝕜) (c : ι → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∑ i ∈ s, c i ≤ 1) ∧
      (∀ i ∈ s, ∀ v : E i, ‖φc i v‖ ≤ c i * p i v) ∧
      (∀ x : ∀ i, E i, φ x = ∑ i ∈ s, φc i (x i)) := by
  classical
  let φc : ∀ i, E i →ₗ[𝕜] 𝕜 := fun i ↦ φ.comp (LinearMap.single 𝕜 E i)
  have hφ_eq : ∀ x : ∀ i, E i, φ x = ∑ i ∈ s, φc i (x i) := fun x ↦ by
    let y : ∀ i, E i := x - ∑ i ∈ s, LinearMap.single 𝕜 E i (x i)
    have hy : (s.sup fun i ↦ (p i).comp (LinearMap.proj i)) y = 0 :=
      le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun i hi ↦ by
        simp [y, Finset.sum_apply, hi]) (apply_nonneg _ _)
    have h0 : φ y = 0 := norm_eq_zero.mp (le_antisymm ((hφ y).trans_eq hy) (norm_nonneg _))
    rwa [map_sub, map_sum, sub_eq_zero] at h0
  let c : ι → ℝ := fun i ↦ sSup { r : ℝ | ∃ v : E i, p i v ≤ 1 ∧ r = ‖φc i v‖ }
  have hc_bdd : ∀ i ∈ s, BddAbove { r : ℝ | ∃ v : E i, p i v ≤ 1 ∧ r = ‖φc i v‖ } := by
    intro i _; refine ⟨1, ?_⟩; rintro _ ⟨v, hv, rfl⟩
    refine (hφ (LinearMap.single 𝕜 E i v)).trans
      (Seminorm.finset_sup_apply_le zero_le_one fun k _ ↦ ?_)
    by_cases hki : k = i
    · subst hki; simpa using hv
    · simp [LinearMap.single_apply, Pi.single_eq_of_ne hki]
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ by
    by_cases hi : i ∈ s
    · exact le_csSup (hc_bdd i hi) ⟨0, by simp, by simp⟩
    · exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hφc_bound : ∀ i ∈ s, ∀ v : E i, ‖φc i v‖ ≤ c i * p i v := fun i hi v ↦ by
    rcases eq_or_lt_of_le (apply_nonneg (p i) v) with hp0 | hp_pos
    · have hsup : (s.sup fun k ↦ (p k).comp (LinearMap.proj k))
          (LinearMap.single 𝕜 E i v) = 0 :=
        le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun k _ ↦ by
          by_cases hki : k = i
          · subst hki; simp [← hp0]
          · simp [LinearMap.single_apply, Pi.single_eq_of_ne hki]) (apply_nonneg _ _)
      have h0 : φc i v = 0 := norm_eq_zero.mp
        (le_antisymm ((hφ (LinearMap.single 𝕜 E i v)).trans_eq hsup) (norm_nonneg _))
      rw [h0, norm_zero, ← hp0, mul_zero]
    · set u : E i := ((p i v : ℝ) : 𝕜)⁻¹ • v
      have hpu : p i u = 1 := by
        rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp_pos,
          inv_mul_cancel₀ hp_pos.ne']
      have hu_le : (p i v)⁻¹ * ‖φc i v‖ ≤ c i := by
        have h1 : ‖φc i u‖ ≤ c i := le_csSup (hc_bdd i hi) ⟨u, hpu.le, rfl⟩
        rwa [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp_pos] at h1
      calc ‖φc i v‖ = ((p i v)⁻¹ * ‖φc i v‖) * p i v := by field_simp [hp_pos.ne']
        _ ≤ c i * p i v := mul_le_mul_of_nonneg_right hu_le hp_pos.le
  refine ⟨φc, c, hc_nonneg, le_of_forall_pos_le_add fun ε hε ↦ ?_, hφc_bound, hφ_eq⟩
  by_cases hs : s.Nonempty
  · have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hpick : ∀ i : ι, i ∈ s → ∃ v : E i, p i v ≤ 1 ∧ c i - ε / s.card < ‖φc i v‖ :=
      fun i hi ↦ by
        obtain ⟨_, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
          (⟨0, 0, by simp, by simp⟩ : { r : ℝ | ∃ v : E i, p i v ≤ 1 ∧ r = ‖φc i v‖ }.Nonempty)
          (sub_lt_self (c i) (div_pos hε hcard))
        exact ⟨v, hv, hr⟩
    let v : ∀ i, E i := fun i ↦ if hi : i ∈ s then (hpick i hi).choose else 0
    let α : ι → 𝕜 := fun i ↦
      if φc i (v i) = 0 then 0 else ((‖φc i (v i)‖ : ℝ) : 𝕜) * (φc i (v i))⁻¹
    let x : ∀ i, E i := fun i ↦ if i ∈ s then α i • v i else 0
    have hx_sup : (s.sup fun i ↦ (p i).comp (LinearMap.proj i)) x ≤ 1 :=
      Seminorm.finset_sup_apply_le zero_le_one fun i hi ↦ by
        have hα : ‖α i‖ ≤ 1 := by
          dsimp only [α]; split_ifs with h0
          · simp
          · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_inv,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0)]
        have hv_p : p i (v i) ≤ 1 := by
          simpa only [v, dite_eq_left hi] using (hpick i hi).choose_spec.1
        simp only [Seminorm.comp_apply, LinearMap.proj_apply, x, ite_eq_left hi, map_smul_eq_mul]
        exact (mul_le_mul hα hv_p (apply_nonneg (p i) _) zero_le_one).trans_eq (one_mul 1)
    have hφx : φ x = ((∑ i ∈ s, ‖φc i (v i)‖ : ℝ) : 𝕜) := by
      rw [hφ_eq x]; push_cast
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hα_mul : α i * φc i (v i) = ((‖φc i (v i)‖ : ℝ) : 𝕜) := by
        dsimp only [α]; split_ifs with h0
        · simp [h0]
        · rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
      simp only [x, ite_eq_left hi, map_smul, smul_eq_mul, hα_mul]
    have hsum_norm : ∑ i ∈ s, ‖φc i (v i)‖ ≤ 1 := by
      have h1 := (hφ x).trans hx_sup
      rwa [hφx, RCLike.norm_ofReal,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
    have hsum_sub : ∑ i ∈ s, (c i - ε / s.card) ≤ ∑ i ∈ s, ‖φc i (v i)‖ :=
      Finset.sum_le_sum fun i hi ↦
        (by simpa only [v, dite_eq_left hi] using (hpick i hi).choose_spec.2 :
          c i - ε / s.card < ‖φc i (v i)‖).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne'] at hsum_sub
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]; linarith

private theorem norm_tensorPair_le_mul {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] {p : Seminorm 𝕜 A} {q : Seminorm 𝕜 B}
    {φ : A →ₗ[𝕜] 𝕜} {ψ : B →ₗ[𝕜] 𝕜} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hφ : ∀ a, ‖φ a‖ ≤ c * p a) (hψ : ∀ b, ‖ψ b‖ ≤ d * q b) (w : A ⊗[𝕜] B) :
    ‖tensorPair φ ψ w‖ ≤ (c * d) * (p.injectiveTensor q) w := by
  by_cases hcd : c = 0 ∨ d = 0
  · have h0 : tensorPair φ ψ w = 0 := by
      rcases hcd with rfl | rfl
      · have hφ0 : φ = 0 := LinearMap.ext fun a ↦
          norm_eq_zero.mp (le_antisymm (by simpa using hφ a) (norm_nonneg _))
        rw [hφ0]; induction w with | tmul a b => simp | add u v hu hv => simp [map_add, hu, hv]
      · have hψ0 : ψ = 0 := LinearMap.ext fun b ↦
          norm_eq_zero.mp (le_antisymm (by simpa using hψ b) (norm_nonneg _))
        rw [hψ0]; induction w with | tmul a b => simp | add u v hu hv => simp [map_add, hu, hv]
    rw [h0, norm_zero]; exact mul_nonneg (mul_nonneg hc hd) (apply_nonneg _ w)
  · push Not at hcd
    have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hcd.1)
    have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hcd.2)
    let φ' : A →ₗ[𝕜] 𝕜 := ((c : ℝ) : 𝕜)⁻¹ • φ
    let ψ' : B →ₗ[𝕜] 𝕜 := ((d : ℝ) : 𝕜)⁻¹ • ψ
    have hscale : tensorPair φ ψ w = ((c * d : ℝ) : 𝕜) * tensorPair φ' ψ' w := by
      have hc_ne : ((c : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc_pos.ne'
      have hd_ne : ((d : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd_pos.ne'
      induction w with
      | tmul a b =>
        simp only [tensorPair_tmul, φ', ψ', LinearMap.smul_apply, smul_eq_mul, RCLike.ofReal_mul]
        calc φ a * ψ b = ((c : 𝕜) * (c : 𝕜)⁻¹) * φ a * (((d : 𝕜) * (d : 𝕜)⁻¹) * ψ b) := by
              rw [mul_inv_cancel₀ hc_ne, mul_inv_cancel₀ hd_ne, one_mul, one_mul]
          _ = (c : 𝕜) * (d : 𝕜) * ((c : 𝕜)⁻¹ * φ a * ((d : 𝕜)⁻¹ * ψ b)) := by ring
      | add u v hu hv => rw [map_add, map_add, mul_add, hu, hv]
    rw [hscale, norm_mul, RCLike.norm_ofReal, abs_of_pos (mul_pos hc_pos hd_pos)]
    refine mul_le_mul_of_nonneg_left
      ((injectiveTensor_le_iff_forall_dual (apply_nonneg _ _)).mp le_rfl φ' ψ' (fun a ↦ ?_)
        (fun b ↦ ?_)) (mul_pos hc_pos hd_pos).le
    · simp only [φ', LinearMap.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hc_pos]
      exact (mul_le_mul_of_nonneg_left (hφ a) (inv_pos.mpr hc_pos).le).trans_eq
        (inv_mul_cancel_left₀ hc_pos.ne' _)
    · simp only [ψ', LinearMap.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hd_pos]
      exact (mul_le_mul_of_nonneg_left (hψ b) (inv_pos.mpr hd_pos).le).trans_eq
        (inv_mul_cancel_left₀ hd_pos.ne' _)

/-- **Exact injective cross-seminorm identity on products** (Jarchow §16.3, Theorem 1):
for any `[RCLike 𝕜]`, arbitrary index types `ι, κ`, finite index sets `s : Finset ι`,
`t : Finset κ`, and arbitrary seminorms `p i` on `E i` and `q j` on `F j`,
`(s.sup (p_i ∘ proj_i)) ⊗_ε (t.sup (q_j ∘ proj_j))` equals
`(s ×ˢ t).sup ((p_i ⊗_ε q_j) ∘ (proj_i ⊗ proj_j))` with constant `1`. -/
theorem injectiveTensor_pi_finsetSup_eq (s : Finset ι) (t : Finset κ)
    (p : ∀ i, Seminorm 𝕜 (E i)) (q : ∀ j, Seminorm 𝕜 (F j))
    (z : (∀ i, E i) ⊗[𝕜] (∀ j, F j)) :
    ((s.sup fun i ↦ (p i).comp (LinearMap.proj i)).injectiveTensor
        (t.sup fun j ↦ (q j).comp (LinearMap.proj j))) z =
      ((s ×ˢ t).sup fun ij ↦
        ((p ij.1).injectiveTensor (q ij.2)).comp
          (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2))) z := by
  classical
  set P : Seminorm 𝕜 (∀ i, E i) := s.sup fun i ↦ (p i).comp (LinearMap.proj i)
  set Q : Seminorm 𝕜 (∀ j, F j) := t.sup fun j ↦ (q j).comp (LinearMap.proj j)
  set R : Seminorm 𝕜 ((∀ i, E i) ⊗[𝕜] (∀ j, F j)) :=
    (s ×ˢ t).sup fun ij ↦
      ((p ij.1).injectiveTensor (q ij.2)).comp
        (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2))
  refine le_antisymm ?_ (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun ij hij ↦ by
    simpa only [Seminorm.comp_apply, one_mul] using
      injectiveTensor_map_le (p₁ := P) (p₂ := p ij.1) (q₁ := Q) (q₂ := q ij.2)
        (f := LinearMap.proj ij.1) (g := LinearMap.proj ij.2) zero_le_one zero_le_one
        (fun x ↦ by rw [one_mul]; exact (Finset.le_sup (f := fun i ↦
          (p i).comp (LinearMap.proj i)) (Finset.mem_product.mp hij).1) x)
        (fun y ↦ by rw [one_mul]; exact (Finset.le_sup (f := fun j ↦
          (q j).comp (LinearMap.proj j)) (Finset.mem_product.mp hij).2) y) z)
  rw [injectiveTensor_le_iff_forall_dual (apply_nonneg R z)]
  intro φ ψ hφ hψ
  obtain ⟨φc, c, hc_nonneg, hc_sum, hφc_bound, hφ_eq⟩ := exists_pi_dual_decomp s p φ hφ
  obtain ⟨ψd, d, hd_nonneg, hd_sum, hψd_bound, hψ_eq⟩ := exists_pi_dual_decomp t q ψ hψ
  have hsplit : tensorPair φ ψ z =
      ∑ ij ∈ s ×ˢ t, tensorPair (φc ij.1) (ψd ij.2)
        (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2) z) := by
    induction z with
    | tmul x y =>
      simp only [tensorPair_tmul, TensorProduct.map_tmul, LinearMap.proj_apply, hφ_eq x, hψ_eq y,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
      exact Finset.sum_comm
    | add u v hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]
  rw [hsplit]
  calc ‖∑ ij ∈ s ×ˢ t, tensorPair (φc ij.1) (ψd ij.2)
          (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2) z)‖
      ≤ ∑ ij ∈ s ×ˢ t, ‖tensorPair (φc ij.1) (ψd ij.2)
          (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2) z)‖ := norm_sum_le _ _
    _ ≤ ∑ ij ∈ s ×ˢ t, (c ij.1 * d ij.2) * R z := Finset.sum_le_sum fun ij hij ↦
        (norm_tensorPair_le_mul (hc_nonneg _) (hd_nonneg _)
          (hφc_bound ij.1 (Finset.mem_product.mp hij).1)
          (hψd_bound ij.2 (Finset.mem_product.mp hij).2) _).trans
          (mul_le_mul_of_nonneg_left
            ((Finset.le_sup (f := fun ij : ι × κ ↦
              ((p ij.1).injectiveTensor (q ij.2)).comp
                (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2))) hij) z)
            (mul_nonneg (hc_nonneg _) (hd_nonneg _)))
    _ = ((∑ i ∈ s, c i) * (∑ j ∈ t, d j)) * R z := by
        rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (1 * 1) * R z := mul_le_mul_of_nonneg_right
        (mul_le_mul hc_sum hd_sum (Finset.sum_nonneg fun _ _ ↦ hd_nonneg _) zero_le_one)
        (apply_nonneg R z)
    _ = R z := by ring

end ProductSeminormIdentity

end Seminorm

/-! ### Locally convex injective tensor product -/

namespace LocallyConvex

/-- The algebraic tensor product `E ⊗[𝕜] F` equipped with the locally convex injective tensor
topology generated by all continuous injective cross-seminorms `p ⊗_ε q`. -/
structure InjectiveTensor (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace InjectiveTensor

section Algebra

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Forget the injective tensor topology wrapper. -/
def toEquiv : InjectiveTensor 𝕜 E F ≃ E ⊗[𝕜] F := ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Additive commutative group structure on `InjectiveTensor 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (InjectiveTensor 𝕜 E F) := (toEquiv 𝕜 E F).addCommGroup
/-- Additive equivalence forgetting the injective tensor topology wrapper. -/
def toAddEquiv : InjectiveTensor 𝕜 E F ≃+ E ⊗[𝕜] F :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }
/-- `𝕜`-module structure on `InjectiveTensor 𝕜 E F`. -/
instance instModule : Module 𝕜 (InjectiveTensor 𝕜 E F) := (toAddEquiv 𝕜 E F).module 𝕜
/-- Linear equivalence `InjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F` forgetting topology. -/
def equiv : InjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }
/-- `ℝ`-module structure on `InjectiveTensor 𝕜 E F` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (InjectiveTensor 𝕜 E F) :=
  Module.compHom (InjectiveTensor 𝕜 E F) (algebraMap ℝ 𝕜)
/-- Scalar tower `ℝ → 𝕜 → InjectiveTensor 𝕜 E F`. -/
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] :
    IsScalarTower ℝ 𝕜 (InjectiveTensor 𝕜 E F) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `InjectiveTensor 𝕜 E F` are equal when their underlying tensors coincide. -/
@[ext] theorem ext {u v : InjectiveTensor 𝕜 E F} (h : u.toTensorProduct = v.toTensorProduct) :
    u = v := (toEquiv 𝕜 E F).injective h
@[simp] theorem equiv_apply (u : InjectiveTensor 𝕜 E F) : equiv 𝕜 E F u = u.toTensorProduct := rfl
@[simp] theorem equiv_symm_apply (z : E ⊗[𝕜] F) : (equiv 𝕜 E F).symm z = ⟨z⟩ := rfl
@[simp] theorem toTensorProduct_zero : (0 : InjectiveTensor 𝕜 E F).toTensorProduct = 0 := rfl
@[simp] theorem toTensorProduct_add (u v : InjectiveTensor 𝕜 E F) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl
@[simp] theorem toTensorProduct_neg (u : InjectiveTensor 𝕜 E F) :
    (-u).toTensorProduct = -u.toTensorProduct := rfl
@[simp] theorem toTensorProduct_sub (u v : InjectiveTensor 𝕜 E F) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct := rfl
@[simp] theorem toTensorProduct_smul (c : 𝕜) (u : InjectiveTensor 𝕜 E F) :
    (c • u).toTensorProduct = c • u.toTensorProduct := rfl
@[simp] theorem mk_zero : (mk 0 : InjectiveTensor 𝕜 E F) = 0 := rfl
@[simp] theorem mk_add (u v : E ⊗[𝕜] F) : (mk (u + v) : InjectiveTensor 𝕜 E F) = mk u + mk v := rfl
@[simp] theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : InjectiveTensor 𝕜 E F) = -mk u := rfl
@[simp] theorem mk_sub (u v : E ⊗[𝕜] F) : (mk (u - v) : InjectiveTensor 𝕜 E F) = mk u - mk v := rfl
@[simp] theorem mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) :
    (mk (c • u) : InjectiveTensor 𝕜 E F) = c • mk u := rfl

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensor 𝕜 E F`. -/
def tmul : E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensor 𝕜 E F :=
  (TensorProduct.mk 𝕜 E F).compr₂ (equiv 𝕜 E F).symm.toLinearMap
@[simp] theorem tmul_apply (x : E) (y : F) : tmul 𝕜 E F x y = ⟨x ⊗ₜ[𝕜] y⟩ := rfl

/-- Injective cross-seminorm on `InjectiveTensor 𝕜 E F` associated to seminorms `p` and `q`. -/
noncomputable def seminorm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    Seminorm 𝕜 (InjectiveTensor 𝕜 E F) := (p.injectiveTensor q).comp (equiv 𝕜 E F).toLinearMap
@[simp] theorem seminorm_apply (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (u : InjectiveTensor 𝕜 E F) : seminorm p q u = (p.injectiveTensor q) u.toTensorProduct := rfl

/-- Two linear maps out of `InjectiveTensor 𝕜 E F` agree when they agree on pure tensors. -/
@[ext] theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {f g : InjectiveTensor 𝕜 E F →ₗ[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with | tmul x y => exact h x y | add u v hu hv => simp only [mk_add, map_add, hu, hv]

variable [TopologicalSpace E] [TopologicalSpace F]

variable (𝕜 E F) in
/-- The family of all continuous injective cross-seminorms on `InjectiveTensor 𝕜 E F`. -/
noncomputable def seminormFamily :
    SeminormFamily 𝕜 (InjectiveTensor 𝕜 E F)
      ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
  fun pq ↦ seminorm pq.1.1 pq.2.1
@[simp] theorem seminormFamily_apply
    (pq : {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q})
    (u : InjectiveTensor 𝕜 E F) :
    seminormFamily 𝕜 E F pq u = (pq.1.1.injectiveTensor pq.2.1) u.toTensorProduct := rfl

/-- The locally convex injective topology on `InjectiveTensor 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InjectiveTensor 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology
/-- `InjectiveTensor 𝕜 E F` carries the `WithSeminorms` topology of `seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩
/-- `InjectiveTensor 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup
/-- Translation-invariant uniformity on `InjectiveTensor 𝕜 E F`. -/
noncomputable instance instUniformSpace : UniformSpace (InjectiveTensor 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace (InjectiveTensor 𝕜 E F)
/-- `InjectiveTensor 𝕜 E F` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (InjectiveTensor 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup
/-- Scalar multiplication on `InjectiveTensor 𝕜 E F` is jointly continuous. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul
/-- Constant scalar multiplication on `InjectiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (InjectiveTensor 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (InjectiveTensor 𝕜 E F)
/-- Constant real scalar multiplication on `InjectiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMulReal [NormedAlgebra ℝ 𝕜] :
    UniformContinuousConstSMul ℝ (InjectiveTensor 𝕜 E F) :=
  ⟨fun r ↦ by simpa only [← algebraMap_smul 𝕜 r] using
    uniformContinuous_const_smul (algebraMap ℝ 𝕜 r) (X := InjectiveTensor 𝕜 E F)⟩
/-- `InjectiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace
/-- `InjectiveTensor 𝕜 E F` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

/-- For continuous `p` and `q`, `InjectiveTensor.seminorm p q` is continuous. -/
@[fun_prop] theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm p q) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuous_seminorm (⟨p, hp⟩, ⟨q, hq⟩)

/-- Two continuous linear maps out of `InjectiveTensor 𝕜 E F` agree when they agree on pure
tensors. -/
@[ext] theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] {f g : InjectiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (linearMap_ext h)

/-- Joint continuity of the canonical bilinear map `(x, y) ↦ tmul 𝕜 E F x y`. -/
@[fun_prop] theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) :=
  (WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms withSeminorms
    ((equiv 𝕜 E F).symm.toLinearMap.comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap) fun pq ↦
      ⟨{pq}, 1, fun u ↦ by
        rw [Finset.sup_singleton, one_smul]
        exact pq.1.1.injectiveTensor_le_projectiveTensor pq.2.1 u.toTensorProduct⟩).comp
    ProjectiveTensor.continuous_tmul

/-- Separate continuity of `y ↦ tmul 𝕜 E F x y` for fixed `x`. -/
@[fun_prop] theorem continuous_tmul_right [ContinuousSub E] [ContinuousSub F] (x : E) :
    Continuous (tmul 𝕜 E F x) := continuous_tmul.comp (continuous_const.prodMk continuous_id)
/-- Separate continuity of `x ↦ tmul 𝕜 E F x y` for fixed `y`. -/
@[fun_prop] theorem continuous_tmul_left [ContinuousSub E] [ContinuousSub F] (y : F) :
    Continuous (fun x ↦ tmul 𝕜 E F x y) :=
  continuous_tmul.comp (continuous_id.prodMk continuous_const)

end Algebra

/-- Over `[RCLike 𝕜]`, the injective tensor product of two Hausdorff polynormable spaces is
Hausdorff (`T2Space`). -/
noncomputable instance instT2Space {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F] :
    T2Space (InjectiveTensor 𝕜 E F) := by
  have : T1Space (InjectiveTensor 𝕜 E F) := by
    refine (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).T1_of_separating fun u hu ↦ ?_
    have hz : u.toTensorProduct ≠ 0 := fun h0 ↦ hu (ext h0)
    obtain ⟨E₀, _, hE₀⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
      {u.toTensorProduct} (Set.finite_singleton u.toTensorProduct)
    obtain ⟨u₀, hu₀⟩ := hE₀ rfl
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hz (by rw [← hu₀, h0, map_zero])
    let b := Module.finBasis 𝕜 E₀
    obtain ⟨i, hi⟩ : ∃ i, TensorProduct.equivFinsuppOfBasisLeft b u₀ i ≠ 0 := by
      by_contra! hall
      exact hu₀_ne ((TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff.mp (Finsupp.ext hall))
    have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
    obtain ⟨φ, hφ_ext⟩ := StrongDual.exists_extension E₀
      ⟨b.coord i, LinearMap.continuous_of_finiteDimensional (b.coord i)⟩
    obtain ⟨⟨q, hq_cont⟩, hq_ne⟩ := (PolynormableSpace.withSeminorms 𝕜 F).separating_of_T1
      (TensorProduct.equivFinsuppOfBasisLeft b u₀ i) hi
    let p : Seminorm 𝕜 E := φ.toSeminorm
    refine ⟨(⟨p, φ.continuous.norm⟩, ⟨q, hq_cont⟩), fun h0 ↦ ?_⟩
    let φPre : StrongDual 𝕜 p.Pre :=
      (φ.toLinearMap.comp p.ofPre.toLinearMap).mkContinuous 1 fun x ↦ by
        simp [p, Seminorm.Pre.norm_def]
    have hcoord : b.coord i = φ.toLinearMap.comp E₀.subtype := by ext x; exact (hφ_ext x).symm
    have hval_all : ∀ w : E ⊗[𝕜] F, TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
        (TensorProduct.congr p.toPre q.toPre w) φPre =
        q.toPre (TensorProduct.lid 𝕜 F (LinearMap.rTensor F φ.toLinearMap w)) := fun w ↦ by
      induction w with
      | tmul x y =>
        simp only [TensorProduct.congr_tmul, TensorProduct.contractStrongDual_tmul,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]; rfl
      | add a b ha hb => simp [ha, hb]
    have hval : TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
        (TensorProduct.congr p.toPre q.toPre u.toTensorProduct) φPre =
        q.toPre (TensorProduct.equivFinsuppOfBasisLeft b u₀ i) := by
      rw [hval_all, TensorProduct.equivFinsuppOfBasisLeft_apply, hcoord,
        LinearMap.rTensor_comp_apply, hu₀]
    have hle : ‖q.toPre (TensorProduct.equivFinsuppOfBasisLeft b u₀ i)‖ ≤ 0 := by
      rw [← hval]
      have hu0' : TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre
          (TensorProduct.congr p.toPre q.toPre u.toTensorProduct) = 0 := h0
      exact (TensorProduct.norm_contractStrongDual_apply_le _ φPre).trans_eq
        (by rw [hu0', zero_mul])
    rw [Seminorm.norm_toPre] at hle
    exact hq_ne (le_antisymm hle (apply_nonneg q _))
  exact IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton

end InjectiveTensor

/-- The separated uniform completion `E ⊗̂_ε F` of `LocallyConvex.InjectiveTensor 𝕜 E F`. -/
abbrev CompletedInjectiveTensor (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  UniformSpace.Completion (InjectiveTensor 𝕜 E F)

section MapsAndCompletion

variable {𝕜 E F E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

variable (𝕜 E F) in
/-- Canonical continuous linear identity map `ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E F`
induced by `p ⊗_ε q ≤ p ⊗_π q`. -/
noncomputable def ProjectiveTensor.toInjectiveTensor :
    ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E F where
  toLinearMap := (InjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
    (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  cont := WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
    InjectiveTensor.withSeminorms _ fun pq ↦ ⟨{pq}, 1, fun u ↦ by
      rw [Finset.sup_singleton, one_smul]
      exact pq.1.1.injectiveTensor_le_projectiveTensor pq.2.1 u.toTensorProduct⟩
@[simp] theorem ProjectiveTensor.toInjectiveTensor_apply (u : ProjectiveTensor 𝕜 E F) :
    ProjectiveTensor.toInjectiveTensor 𝕜 E F u = ⟨u.toTensorProduct⟩ := rfl
@[simp] theorem ProjectiveTensor.toInjectiveTensor_tmul (x : E) (y : F) :
    ProjectiveTensor.toInjectiveTensor 𝕜 E F (ProjectiveTensor.tmul 𝕜 E F x y) =
      InjectiveTensor.tmul 𝕜 E F x y := rfl

variable (𝕜 E F) in
/-- Canonical continuous linear comparison map
`CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensor 𝕜 E F`. -/
noncomputable def CompletedProjectiveTensor.toCompletedInjectiveTensor :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  (ProjectiveTensor.toInjectiveTensor 𝕜 E F).completion
@[simp] theorem CompletedProjectiveTensor.toCompletedInjectiveTensor_coe
    (u : ProjectiveTensor 𝕜 E F) :
    CompletedProjectiveTensor.toCompletedInjectiveTensor 𝕜 E F
        (u : CompletedProjectiveTensor 𝕜 E F) =
      ((ProjectiveTensor.toInjectiveTensor 𝕜 E F u : InjectiveTensor 𝕜 E F) :
        CompletedInjectiveTensor 𝕜 E F) := ContinuousLinearMap.completion_apply_coe _ u

namespace InjectiveTensor

/-- Functorial continuous linear map `f ⊗ g` between locally convex injective tensor products. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    InjectiveTensor 𝕜 E₁ F₁ →L[𝕜] InjectiveTensor 𝕜 E₂ F₂ where
  toLinearMap :=
    (equiv 𝕜 E₂ F₂).symm.toLinearMap.comp
      ((TensorProduct.map f.toLinearMap g.toLinearMap).comp (equiv 𝕜 E₁ F₁).toLinearMap)
  cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ ↦
      ⟨{(⟨p₂.comp f.toLinearMap, hp₂.comp f.continuous⟩,
        ⟨q₂.comp g.toLinearMap, hq₂.comp g.continuous⟩)}, 1, fun u ↦ by
        rw [Finset.sup_singleton, one_smul]
        change (p₂.injectiveTensor q₂)
            (TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct) ≤
          ((p₂.comp f.toLinearMap).injectiveTensor (q₂.comp g.toLinearMap)) u.toTensorProduct
        simpa only [one_mul] using
          Seminorm.injectiveTensor_map_le (p₁ := p₂.comp f.toLinearMap) (p₂ := p₂)
            (q₁ := q₂.comp g.toLinearMap) (q₂ := q₂) (f := f.toLinearMap) (g := g.toLinearMap)
            zero_le_one zero_le_one (fun _ ↦ by simp) (fun _ ↦ by simp) u.toTensorProduct⟩

@[simp] theorem map_apply (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InjectiveTensor 𝕜 E₁ F₁) :
    map f g u = ⟨TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := rfl
@[simp] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by apply ext; simp
@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (InjectiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp
@[simp] theorem map_zero_left (g : F₁ →L[𝕜] F₂) : map (0 : E₁ →L[𝕜] E₂) g = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp
@[simp] theorem map_zero_right (f : E₁ →L[𝕜] E₂) : map f (0 : F₁ →L[𝕜] F₂) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp
@[simp] theorem map_add_left [ContinuousAdd E₂] (f₁ f₂ : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.add_tmul]
@[simp] theorem map_add_right [ContinuousAdd F₂] (f : E₁ →L[𝕜] E₂) (g₁ g₂ : F₁ →L[𝕜] F₂) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.tmul_add]
@[simp] theorem map_smul_left [ContinuousConstSMul 𝕜 E₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map (c • f) g = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.smul_tmul']
@[simp] theorem map_smul_right [ContinuousConstSMul 𝕜 F₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map f (c • g) = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp

end InjectiveTensor

namespace CompletedInjectiveTensor

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] CompletedInjectiveTensor 𝕜 E F`. -/
noncomputable def tmul : E →ₗ[𝕜] F →ₗ[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  (InjectiveTensor.tmul 𝕜 E F).compr₂
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := InjectiveTensor 𝕜 E F)).toLinearMap
@[simp] theorem tmul_apply (x : E) (y : F) :
    tmul 𝕜 E F x y = ((InjectiveTensor.tmul 𝕜 E F x y : InjectiveTensor 𝕜 E F) :
      CompletedInjectiveTensor 𝕜 E F) := rfl
/-- Joint continuity of `(x, y) ↦ CompletedInjectiveTensor.tmul 𝕜 E F x y`. -/
@[fun_prop] theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) :=
  (UniformSpace.Completion.continuous_coe _).comp InjectiveTensor.continuous_tmul

/-- Continuous extension of `InjectiveTensor.seminorm p q` to `CompletedInjectiveTensor 𝕜 E F`. -/
noncomputable def seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Seminorm 𝕜 (CompletedInjectiveTensor 𝕜 E F) :=
  (InjectiveTensor.seminorm p q).completion (InjectiveTensor.continuous_seminorm hp hq)
@[simp] theorem seminorm_coe {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (u : InjectiveTensor 𝕜 E F) :
    seminorm hp hq (u : CompletedInjectiveTensor 𝕜 E F) =
      (p.injectiveTensor q) u.toTensorProduct := Seminorm.completion_coe _ _ u
@[fun_prop] theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm hp hq) :=
  Seminorm.continuous_completion _ _

/-- Two continuous linear maps from `CompletedInjectiveTensor 𝕜 E F` into a Hausdorff space agree
when they agree on pure tensors. -/
@[ext] theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] [T2Space G] {f g : CompletedInjectiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  have hz : f.comp (UniformSpace.Completion.toComplL (S := 𝕜)) =
      g.comp (UniformSpace.Completion.toComplL (S := 𝕜)) :=
    InjectiveTensor.continuousLinearMap_ext fun x y ↦ by simpa using h x y
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a =>
    simpa only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL] using
      DFunLike.congr_fun hz a

/-- `CompletedInjectiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace :
    PolynormableSpace 𝕜 (CompletedInjectiveTensor 𝕜 E F) :=
  InjectiveTensor.withSeminorms.polynormableSpace_completion
/-- `CompletedInjectiveTensor 𝕜 E F` is locally convex over `ℝ` for a normed `ℝ`-algebra `𝕜`. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (CompletedInjectiveTensor 𝕜 E F) :=
  (InjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion.toLocallyConvexSpace

/-- Functorial continuous linear extension
`f ⊗̂_ε g : CompletedInjectiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedInjectiveTensor 𝕜 E₂ F₂`. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    CompletedInjectiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedInjectiveTensor 𝕜 E₂ F₂ :=
  (InjectiveTensor.map f g).completion
@[simp] theorem map_coe (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InjectiveTensor 𝕜 E₁ F₁) :
    map f g (u : CompletedInjectiveTensor 𝕜 E₁ F₁) =
      ((InjectiveTensor.map f g u : InjectiveTensor 𝕜 E₂ F₂) :
        CompletedInjectiveTensor 𝕜 E₂ F₂) := ContinuousLinearMap.completion_apply_coe _ u
@[grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by simp [tmul_apply]
@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (CompletedInjectiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp
@[simp] theorem map_zero_left (g : F₁ →L[𝕜] F₂) : map (0 : E₁ →L[𝕜] E₂) g = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp
@[simp] theorem map_zero_right (f : E₁ →L[𝕜] E₂) : map f (0 : F₁ →L[𝕜] F₂) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp
@[simp] theorem map_add_left [ContinuousAdd E₂] (f₁ f₂ : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [UniformSpace.Completion.coe_add]
@[simp] theorem map_add_right [ContinuousAdd F₂] (f : E₁ →L[𝕜] E₂) (g₁ g₂ : F₁ →L[𝕜] F₂) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by simp [UniformSpace.Completion.coe_add]
@[simp] theorem map_smul_left [ContinuousConstSMul 𝕜 E₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map (c • f) g = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp
@[simp] theorem map_smul_right [ContinuousConstSMul 𝕜 F₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map f (c • g) = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end CompletedInjectiveTensor

end MapsAndCompletion

section RCLikeCommAndEmbedding

variable {𝕜 E F E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

namespace InjectiveTensor

variable (𝕜 E F) in
/-- Symmetry topological linear isomorphism `InjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 F E`. -/
noncomputable def commCLE : InjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 F E :=
  let toLM : InjectiveTensor 𝕜 E F ≃ₗ[𝕜] InjectiveTensor 𝕜 F E :=
    (equiv 𝕜 E F).trans ((TensorProduct.comm 𝕜 E F).trans (equiv 𝕜 F E).symm)
  { toLM with
    continuous_toFun := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms
      toLM.toLinearMap fun ⟨q, p⟩ ↦ ⟨{(p, q)}, 1, fun u ↦ by
        rw [Finset.sup_singleton, one_smul]
        exact (Seminorm.injectiveTensor_comm p.1 q.1 u.toTensorProduct).le⟩
    continuous_invFun := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms
      toLM.symm.toLinearMap fun ⟨p, q⟩ ↦ ⟨{(q, p)}, 1, fun v ↦ by
        rw [Finset.sup_singleton, one_smul]
        exact (Seminorm.injectiveTensor_comm q.1 p.1 v.toTensorProduct).le⟩ }
@[simp] theorem commCLE_apply (u : InjectiveTensor 𝕜 E F) :
    commCLE 𝕜 E F u = ⟨TensorProduct.comm 𝕜 E F u.toTensorProduct⟩ := rfl
@[simp] theorem commCLE_tmul (x : E) (y : F) :
    commCLE 𝕜 E F (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := rfl
@[simp] theorem commCLE_symm : (commCLE 𝕜 E F).symm = commCLE 𝕜 F E := by ext u; rfl

/-- **Subspace / embedding permanence for `InjectiveTensor`** (Trèves, Proposition 43.7):
if `f : E₁ →L[𝕜] E₂` and `g : F₁ →L[𝕜] F₂` are injective topological homomorphisms into
polynormable spaces over `[RCLike 𝕜]`, then `InjectiveTensor.map f g` is an injective topological
homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map
    [PolynormableSpace 𝕜 E₂] [PolynormableSpace 𝕜 F₂]
    {f : E₁ →L[𝕜] E₂} {g : F₁ →L[𝕜] F₂}
    (hf : f.toLinearMap.IsInjectiveTopologicalHomomorphism)
    (hg : g.toLinearMap.IsInjectiveTopologicalHomomorphism) :
    (map f g).toLinearMap.IsInjectiveTopologicalHomomorphism := by
  have hind : Topology.IsInducing (map f g).toLinearMap := by
    rw [LinearMap.isInducing_iff_withSeminorms_comp
      (InjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E₂) (F := F₂))]
    refine (InjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E₁) (F := F₁)).congr ?_ ?_
    · rintro ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩
      exact ⟨{(⟨p₂.comp f.toLinearMap, hp₂.comp f.continuous⟩,
        ⟨q₂.comp g.toLinearMap, hq₂.comp g.continuous⟩)}, 1, fun u ↦ by
        rw [Finset.sup_singleton, one_smul]
        exact (Seminorm.injectiveTensor_comp_eq p₂ q₂ f.toLinearMap g.toLinearMap
          u.toTensorProduct).symm.le⟩
    · rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩
      obtain ⟨p₂, hp₂, hp_le⟩ := Seminorm.exists_le_comp_of_isInducing hp₁ hf.isEmbedding.isInducing
      obtain ⟨q₂, hq₂, hq_le⟩ := Seminorm.exists_le_comp_of_isInducing hq₁ hg.isEmbedding.isInducing
      refine ⟨{(⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩)}, 1, fun u ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change (p₁.injectiveTensor q₁) u.toTensorProduct ≤
        (p₂.injectiveTensor q₂) (TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct)
      rw [← Seminorm.injectiveTensor_comp_eq p₂ q₂ f.toLinearMap g.toLinearMap u.toTensorProduct]
      exact Seminorm.injectiveTensor_mono hp_le hq_le u.toTensorProduct
  have hinj : Function.Injective (map f g).toLinearMap := by
    obtain ⟨f', hf'⟩ := f.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hf.injective)
    obtain ⟨g', hg'⟩ := g.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hg.injective)
    intro u v huv; apply ext
    have hcomp : TensorProduct.map f' g'
        (TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct) =
        TensorProduct.map f' g'
        (TensorProduct.map f.toLinearMap g.toLinearMap v.toTensorProduct) :=
      congrArg (TensorProduct.map f' g') (congrArg toTensorProduct huv)
    simpa only [TensorProduct.map_map, hf', hg', TensorProduct.map_id, LinearMap.id_apply]
      using hcomp
  exact ⟨(map f g).continuous, ⟨hind, hinj⟩⟩

/-- Specialization of `isInjectiveTopologicalHomomorphism_map` to subspace inclusions
`S.subtypeL` and `T.subtypeL`. -/
theorem isInjectiveTopologicalHomomorphism_map_subtypeL
    [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    (S : Submodule 𝕜 E) (T : Submodule 𝕜 F) :
    (map S.subtypeL T.subtypeL).toLinearMap.IsInjectiveTopologicalHomomorphism :=
  isInjectiveTopologicalHomomorphism_map
    ⟨S.subtypeL.continuous, Topology.IsEmbedding.subtypeVal⟩
    ⟨T.subtypeL.continuous, Topology.IsEmbedding.subtypeVal⟩

end InjectiveTensor

namespace CompletedInjectiveTensor

/-- Over `[RCLike 𝕜]`, `CompletedInjectiveTensor.seminorm` satisfies the cross-norm equality. -/
@[grind =] theorem seminorm_tmul {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (x : E) (y : F) :
    seminorm hp hq (tmul 𝕜 E F x y) = p x * q y := by
  rw [tmul_apply, seminorm_coe, InjectiveTensor.tmul_apply]; exact p.injectiveTensor_tmul q x y

variable (𝕜 E F) in
/-- Symmetry topological linear isomorphism
`CompletedInjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensor 𝕜 F E`. -/
noncomputable def commCLE :
    CompletedInjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensor 𝕜 F E where
  toLinearMap := (InjectiveTensor.commCLE 𝕜 E F).toContinuousLinearMap.completion.toLinearMap
  invFun := (InjectiveTensor.commCLE 𝕜 F E).toContinuousLinearMap.completion
  left_inv := fun z ↦ DFunLike.congr_fun
    (continuousLinearMap_ext fun x y ↦ by simp [tmul_apply] :
      ((InjectiveTensor.commCLE 𝕜 F E).toContinuousLinearMap.completion).comp
        ((InjectiveTensor.commCLE 𝕜 E F).toContinuousLinearMap.completion) =
          ContinuousLinearMap.id 𝕜 (CompletedInjectiveTensor 𝕜 E F)) z
  right_inv := fun z ↦ DFunLike.congr_fun
    (continuousLinearMap_ext fun y x ↦ by simp [tmul_apply] :
      ((InjectiveTensor.commCLE 𝕜 E F).toContinuousLinearMap.completion).comp
        ((InjectiveTensor.commCLE 𝕜 F E).toContinuousLinearMap.completion) =
          ContinuousLinearMap.id 𝕜 (CompletedInjectiveTensor 𝕜 F E)) z
  continuous_toFun := (InjectiveTensor.commCLE 𝕜 E F).toContinuousLinearMap.completion.continuous
  continuous_invFun := (InjectiveTensor.commCLE 𝕜 F E).toContinuousLinearMap.completion.continuous
@[simp] theorem commCLE_coe (u : InjectiveTensor 𝕜 E F) :
    commCLE 𝕜 E F (u : CompletedInjectiveTensor 𝕜 E F) =
      ((InjectiveTensor.commCLE 𝕜 E F u : InjectiveTensor 𝕜 F E) :
        CompletedInjectiveTensor 𝕜 F E) := ContinuousLinearMap.completion_apply_coe _ u
@[grind =] theorem commCLE_tmul (x : E) (y : F) :
    commCLE 𝕜 E F (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := by simp [tmul_apply]

/-- **Subspace / embedding permanence for `CompletedInjectiveTensor`** (Trèves, Proposition 43.7):
if `f : E₁ →L[𝕜] E₂` and `g : F₁ →L[𝕜] F₂` are injective topological homomorphisms into
polynormable spaces over `[RCLike 𝕜]`, then `CompletedInjectiveTensor.map f g` is an injective
topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map
    [PolynormableSpace 𝕜 E₂] [PolynormableSpace 𝕜 F₂]
    {f : E₁ →L[𝕜] E₂} {g : F₁ →L[𝕜] F₂}
    (hf : f.toLinearMap.IsInjectiveTopologicalHomomorphism)
    (hg : g.toLinearMap.IsInjectiveTopologicalHomomorphism) :
    (map f g).toLinearMap.IsInjectiveTopologicalHomomorphism := by
  have hmap := InjectiveTensor.isInjectiveTopologicalHomomorphism_map hf hg
  have hunif : IsUniformInducing
      ((UniformSpace.Completion.toComplL (S := 𝕜) (α := InjectiveTensor 𝕜 E₂ F₂)).comp
        (InjectiveTensor.map f g)) :=
    (UniformSpace.Completion.isUniformInducing_coe _).comp
      (AddMonoidHom.isUniformInducing_of_isInducing hmap.isEmbedding.isInducing)
  have hcomp_unif : IsUniformInducing (map f g) := by
    let g' : InjectiveTensor 𝕜 E₁ F₁ → CompletedInjectiveTensor 𝕜 E₂ F₂ :=
      (UniformSpace.Completion.toComplL (S := 𝕜) (α := InjectiveTensor 𝕜 E₂ F₂)).comp
        (InjectiveTensor.map f g)
    have heq : (map f g : CompletedInjectiveTensor 𝕜 E₁ F₁ → CompletedInjectiveTensor 𝕜 E₂ F₂) =
        UniformSpace.Completion.extension g' := rfl
    rw [heq]; exact UniformSpace.Completion.isUniformInducing_extension hunif
  exact ⟨(map f g).continuous, ⟨hcomp_unif.isInducing, hcomp_unif.injective⟩⟩

/-- Specialization of `CompletedInjectiveTensor.isInjectiveTopologicalHomomorphism_map` to subspace
inclusions `S.subtypeL` and `T.subtypeL`. -/
theorem isInjectiveTopologicalHomomorphism_map_subtypeL
    [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    (S : Submodule 𝕜 E) (T : Submodule 𝕜 F) :
    (map S.subtypeL T.subtypeL).toLinearMap.IsInjectiveTopologicalHomomorphism :=
  isInjectiveTopologicalHomomorphism_map
    ⟨S.subtypeL.continuous, Topology.IsEmbedding.subtypeVal⟩
    ⟨T.subtypeL.continuous, Topology.IsEmbedding.subtypeVal⟩

end CompletedInjectiveTensor

end RCLikeCommAndEmbedding

end LocallyConvex

/-! ### `WithSeminorms` and Fréchet permanence -/

section WithSeminormsInjectiveTensor

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- If `E` and `F` carry directed generating seminorm families `p` and `q`, then the injective
tensor topology is generated by `(i, j) ↦ InjectiveTensor.seminorm (p i) (q j)`. -/
theorem WithSeminorms.injectiveTensor {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_dir : ∀ s : Finset ι, ∃ i : ι, ∃ C : ℝ≥0, s.sup p ≤ C • p i)
    (hq_dir : ∀ t : Finset κ, ∃ j : κ, ∃ C : ℝ≥0, t.sup q ≤ C • q j) :
    WithSeminorms (fun ij : ι × κ ↦
      LocallyConvex.InjectiveTensor.seminorm (p ij.1) (q ij.2)) := by
  refine LocallyConvex.InjectiveTensor.withSeminorms.congr ?_ ?_
  · exact fun ij ↦
      ⟨{(⟨p ij.1, hp.continuous_seminorm ij.1⟩, ⟨q ij.2, hq.continuous_seminorm ij.2⟩)}, 1,
        fun u ↦ by simp [LocallyConvex.InjectiveTensor.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    obtain ⟨i, D₁, hi⟩ := hp_dir s; obtain ⟨j, D₂, hj⟩ := hq_dir t
    have hp_le : p' ≤ (C₁ * D₁) • p i := hs.trans (by
      rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hi C₁)
    have hq_le : q' ≤ (C₂ * D₂) • q j := ht.trans (by
      rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hj C₂)
    exact ⟨{(i, j)}, (C₁ * D₁) * (C₂ * D₂), fun u ↦ by
      rw [Finset.sup_singleton]; exact Seminorm.injectiveTensor_le_of_le_smul hp_le hq_le _⟩

/-- For any generating seminorm families `p` and `q` (without directedness), the injective tensor
topology is generated by `(s, t) ↦ InjectiveTensor.seminorm (s.sup p) (t.sup q)`. -/
theorem WithSeminorms.injectiveTensor_finsetSup
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) :
    WithSeminorms (fun st : Finset ι × Finset κ ↦
      LocallyConvex.InjectiveTensor.seminorm (st.1.sup p) (st.2.sup q)) := by
  refine LocallyConvex.InjectiveTensor.withSeminorms.congr ?_ ?_
  · exact fun ⟨s, t⟩ ↦ ⟨{(⟨s.sup p, hp.continuous_finsetSup_seminorm s⟩,
      ⟨t.sup q, hq.continuous_finsetSup_seminorm t⟩)}, 1,
      fun u ↦ by simp [LocallyConvex.InjectiveTensor.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    exact ⟨{(s, t)}, C₁ * C₂, fun u ↦ by
      rw [Finset.sup_singleton]; exact Seminorm.injectiveTensor_le_of_le_smul hs ht _⟩

/-- For monotone `ℕ`-indexed generating seminorm families `p` and `q`, the diagonal sequence
`k ↦ InjectiveTensor.seminorm (p k) (q k)` generates the injective tensor topology. -/
theorem WithSeminorms.injectiveTensor_monotone
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_mono : Monotone p) (hq_mono : Monotone q) :
    WithSeminorms (fun k : ℕ ↦ LocallyConvex.InjectiveTensor.seminorm (p k) (q k)) := by
  have hp_dir : ∀ s : Finset ℕ, ∃ i : ℕ, ∃ C : ℝ≥0, s.sup p ≤ C • p i := fun s ↦
    ⟨s.sup id, 1, by
      rw [one_smul]; exact Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)⟩
  have hq_dir : ∀ t : Finset ℕ, ∃ j : ℕ, ∃ C : ℝ≥0, t.sup q ≤ C • q j := fun t ↦
    ⟨t.sup id, 1, by
      rw [one_smul]; exact Finset.sup_le fun j hj ↦ hq_mono (Finset.le_sup (f := id) hj)⟩
  refine (hp.injectiveTensor hq hp_dir hq_dir).congr (fun k ↦ ⟨{(k, k)}, 1, by simp⟩) fun ⟨i, j⟩ ↦
    ⟨{max i j}, 1, fun u ↦ by
      rw [Finset.sup_singleton, one_smul]
      exact Seminorm.injectiveTensor_mono (hp_mono (le_max_left i j))
        (hq_mono (le_max_right i j)) _⟩

/-- Directed generating seminorm families on `E` and `F` induce a generating family of extended
injective cross-seminorms on `CompletedInjectiveTensor 𝕜 E F`. -/
theorem WithSeminorms.completedInjectiveTensor
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_dir : ∀ s : Finset ι, ∃ i : ι, ∃ C : ℝ≥0, s.sup p ≤ C • p i)
    (hq_dir : ∀ t : Finset κ, ∃ j : κ, ∃ C : ℝ≥0, t.sup q ≤ C • q j) :
    WithSeminorms (fun ij : ι × κ ↦
      LocallyConvex.CompletedInjectiveTensor.seminorm
        (hp.continuous_seminorm ij.1) (hq.continuous_seminorm ij.2)) :=
  (hp.injectiveTensor hq hp_dir hq_dir).completion

/-- Monotone `ℕ`-indexed generating seminorm families induce a diagonal generating sequence of
extended injective cross-seminorms on `CompletedInjectiveTensor 𝕜 E F`. -/
theorem WithSeminorms.completedInjectiveTensor_monotone
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_mono : Monotone p) (hq_mono : Monotone q) :
    WithSeminorms (fun k : ℕ ↦
      LocallyConvex.CompletedInjectiveTensor.seminorm
        (hp.continuous_seminorm k) (hq.continuous_seminorm k)) :=
  (hp.injectiveTensor_monotone hq hp_mono hq_mono).completion

end WithSeminormsInjectiveTensor

/-- The completed injective tensor product of two Fréchet spaces is a Fréchet space. -/
theorem IsFrechetSpace.completedInjectiveTensor {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [IsFrechetSpace 𝕜 E] [IsFrechetSpace 𝕜 F] :
    IsFrechetSpace 𝕜 (LocallyConvex.CompletedInjectiveTensor 𝕜 E F) := by
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  obtain ⟨q, hq_mono, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F)
  exact IsFrechetSpace.of_withSeminorms (hp.completedInjectiveTensor_monotone hq hp_mono hq_mono)

/-! ### Product distributivity for `InjectiveTensor` and `CompletedInjectiveTensor` -/

namespace LocallyConvex

section ProductDistributivity

variable (𝕜 : Type*) [RCLike 𝕜]
  {ι κ : Type*} (E : ι → Type*) (F : κ → Type*)
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ j, AddCommGroup (F j)] [∀ j, Module 𝕜 (F j)] [∀ j, TopologicalSpace (F j)]

/-- Canonical continuous linear map from `InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j)` to
`∀ ij : ι × κ, InjectiveTensor 𝕜 (E ij.1) (F ij.2)`. -/
noncomputable def InjectiveTensor.piProdCLM :
    InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) →L[𝕜]
      ∀ ij : ι × κ, InjectiveTensor 𝕜 (E ij.1) (F ij.2) :=
  ContinuousLinearMap.pi fun ij ↦
    InjectiveTensor.map (ContinuousLinearMap.proj (R := 𝕜) ij.1)
      (ContinuousLinearMap.proj (R := 𝕜) ij.2)

private theorem map_proj_single_eq [DecidableEq ι] [DecidableEq κ]
    (ij ab : ι × κ) (u : InjectiveTensor 𝕜 (E ab.1) (F ab.2)) :
    InjectiveTensor.map (ContinuousLinearMap.proj (R := 𝕜) ij.1)
        (ContinuousLinearMap.proj (R := 𝕜) ij.2)
        (InjectiveTensor.map (ContinuousLinearMap.single 𝕜 E ab.1)
          (ContinuousLinearMap.single 𝕜 F ab.2) u) =
      if h : ab = ij then (h ▸ u) else 0 := by
  rw [← ContinuousLinearMap.comp_apply, ← InjectiveTensor.map_comp]
  by_cases hab : ab = ij
  · subst hab
    have h1 : (ContinuousLinearMap.proj (R := 𝕜) ab.1).comp
        (ContinuousLinearMap.single 𝕜 E ab.1) = ContinuousLinearMap.id 𝕜 (E ab.1) := by ext v; simp
    have h2 : (ContinuousLinearMap.proj (R := 𝕜) ab.2).comp
        (ContinuousLinearMap.single 𝕜 F ab.2) = ContinuousLinearMap.id 𝕜 (F ab.2) := by ext w; simp
    rw [h1, h2, InjectiveTensor.map_id, ContinuousLinearMap.id_apply, dite_eq_left rfl]
  · rw [dite_eq_right hab]
    by_cases h1 : ab.1 = ij.1
    · have h2 : ab.2 ≠ ij.2 := fun h2 ↦ hab (Prod.ext h1 h2)
      have hzero : (ContinuousLinearMap.proj (R := 𝕜) ij.2).comp
          (ContinuousLinearMap.single 𝕜 F ab.2) = 0 := by
        ext w; simp [Pi.single_eq_of_ne (Ne.symm h2)]
      rw [hzero, InjectiveTensor.map_zero_right, zero_apply]
    · have hzero : (ContinuousLinearMap.proj (R := 𝕜) ij.1).comp
          (ContinuousLinearMap.single 𝕜 E ab.1) = 0 := by
        ext v; simp [Pi.single_eq_of_ne (Ne.symm h1)]
      rw [hzero, InjectiveTensor.map_zero_left, zero_apply]

private theorem sigma_finsetSup_le_image_sup {α : Type*} {G : α → Type*}
    [∀ a, AddCommGroup (G a)] [∀ a, Module 𝕜 (G a)] [∀ a, TopologicalSpace (G a)]
    [∀ a, PolynormableSpace 𝕜 (G a)]
    (s : Finset ((a : α) × { p : Seminorm 𝕜 (G a) // Continuous p })) :
    ∃ (sA : Finset α) (pSup : ∀ a, Seminorm 𝕜 (G a)),
      (∀ a, Continuous (pSup a)) ∧
      s.sup (SeminormFamily.sigma fun a ↦
        (SeminormFamily.comp (fun p : { p : Seminorm 𝕜 (G a) // Continuous p } ↦ p.1)
          (LinearMap.proj a))) ≤
        sA.sup fun a ↦ (pSup a).comp (LinearMap.proj a) := by
  classical
  let sA : Finset α := s.image Sigma.fst
  let pSup : ∀ a, Seminorm 𝕜 (G a) := fun a ↦
    (s.filter fun x ↦ x.1 = a).sup fun x ↦
      if h : x.1 = a then (h ▸ x.2.1 : Seminorm 𝕜 (G a)) else 0
  refine ⟨sA, pSup, fun a ↦ ?_, Finset.sup_le fun x hx ↦ ?_⟩
  · have := PolynormableSpace.isTopologicalAddGroup 𝕜 (G a)
    refine Seminorm.continuous_finsetSup fun x _ ↦ ?_
    split_ifs with h
    · cases h; exact x.2.2
    · exact continuous_const
  · refine le_trans ?_ (Finset.le_sup (f := fun a ↦ (pSup a).comp (LinearMap.proj a))
      (Finset.mem_image_of_mem Sigma.fst hx))
    let f : (a : α) × { p : Seminorm 𝕜 (G a) // Continuous p } → Seminorm 𝕜 (G x.1) :=
      fun z ↦ if h : z.1 = x.1 then (h ▸ z.2.1 : Seminorm 𝕜 (G x.1)) else 0
    have hfx : f x = x.2.1 := by simp only [f, dite_eq_left rfl]
    intro v
    have hmem : x ∈ s.filter fun z ↦ z.1 = x.1 := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hle : f x (v x.1) ≤ ((s.filter fun z ↦ z.1 = x.1).sup f) (v x.1) :=
      (Finset.le_sup (f := f) hmem) (v x.1)
    rwa [hfx] at hle

/-- The canonical product map `InjectiveTensor.piProdCLM` is topology-inducing when every factor
is polynormable over `[RCLike 𝕜]`. -/
theorem InjectiveTensor.isInducing_piProdCLM
    [∀ i, PolynormableSpace 𝕜 (E i)] [∀ j, PolynormableSpace 𝕜 (F j)] :
    Topology.IsInducing (InjectiveTensor.piProdCLM 𝕜 E F).toLinearMap := by
  let pFam : (i : ι) → SeminormFamily 𝕜 (E i) { p : Seminorm 𝕜 (E i) // Continuous p } :=
    fun _ p ↦ p.1
  let qFam : (j : κ) → SeminormFamily 𝕜 (F j) { q : Seminorm 𝕜 (F j) // Continuous q } :=
    fun _ q ↦ q.1
  have hdom : WithSeminorms (fun st :
      Finset ((i : ι) × { p : Seminorm 𝕜 (E i) // Continuous p }) ×
        Finset ((j : κ) × { q : Seminorm 𝕜 (F j) // Continuous q }) ↦
      InjectiveTensor.seminorm
        (st.1.sup (SeminormFamily.sigma fun i ↦ (pFam i).comp (LinearMap.proj i)))
        (st.2.sup (SeminormFamily.sigma fun j ↦ (qFam j).comp (LinearMap.proj j)))) :=
    (withSeminorms_pi fun i ↦ PolynormableSpace.withSeminorms 𝕜 (E i)).injectiveTensor_finsetSup
      (withSeminorms_pi fun j ↦ PolynormableSpace.withSeminorms 𝕜 (F j))
  have hcod : WithSeminorms
      (SeminormFamily.sigma fun ij : ι × κ ↦
        (InjectiveTensor.seminormFamily 𝕜 (E ij.1) (F ij.2)).comp (LinearMap.proj ij)) :=
    withSeminorms_pi fun ij ↦ InjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E ij.1) (F := F ij.2)
  rw [LinearMap.isInducing_iff_withSeminorms_comp hcod]
  refine hdom.congr ?_ ?_
  · rintro ⟨ij, ⟨p, q⟩⟩
    refine ⟨{({⟨ij.1, p⟩}, {⟨ij.2, q⟩})}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change (p.1.injectiveTensor q.1)
        (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2) u.toTensorProduct) ≤
      (((({⟨ij.1, p⟩} : Finset _).sup
            (SeminormFamily.sigma fun i ↦ (pFam i).comp (LinearMap.proj i))).injectiveTensor
          (({⟨ij.2, q⟩} : Finset _).sup
            (SeminormFamily.sigma fun j ↦ (qFam j).comp (LinearMap.proj j))))) u.toTensorProduct
    simp only [Finset.sup_singleton, SeminormFamily.sigma, SeminormFamily.comp_apply, pFam, qFam]
    rw [Seminorm.injectiveTensor_comp_eq]
  · classical
    rintro ⟨s, t⟩
    obtain ⟨sI, pSup, hpSup_cont, hs_le⟩ := sigma_finsetSup_le_image_sup 𝕜 s
    obtain ⟨tJ, qSup, hqSup_cont, ht_le⟩ := sigma_finsetSup_le_image_sup 𝕜 t
    let fIdx : ι × κ → (ij : ι × κ) ×
        ({ p : Seminorm 𝕜 (E ij.1) // Continuous p } ×
          { q : Seminorm 𝕜 (F ij.2) // Continuous q }) :=
      fun ij ↦ ⟨ij, (⟨pSup ij.1, hpSup_cont ij.1⟩, ⟨qSup ij.2, hqSup_cont ij.2⟩)⟩
    refine ⟨(sI ×ˢ tJ).image fIdx, 1, fun u ↦ ?_⟩
    rw [one_smul]
    calc ((s.sup (SeminormFamily.sigma fun i ↦ (pFam i).comp (LinearMap.proj i))).injectiveTensor
            (t.sup (SeminormFamily.sigma fun j ↦ (qFam j).comp (LinearMap.proj j))))
            u.toTensorProduct
        ≤ ((sI.sup fun i ↦ (pSup i).comp (LinearMap.proj i)).injectiveTensor
            (tJ.sup fun j ↦ (qSup j).comp (LinearMap.proj j))) u.toTensorProduct :=
          Seminorm.injectiveTensor_mono hs_le ht_le u.toTensorProduct
      _ = ((sI ×ˢ tJ).sup fun ij ↦
            ((pSup ij.1).injectiveTensor (qSup ij.2)).comp
              (TensorProduct.map (LinearMap.proj ij.1) (LinearMap.proj ij.2))) u.toTensorProduct :=
          Seminorm.injectiveTensor_pi_finsetSup_eq sI tJ pSup qSup u.toTensorProduct
      _ ≤ (((sI ×ˢ tJ).image fIdx).sup ((SeminormFamily.sigma fun ij : ι × κ ↦
            (InjectiveTensor.seminormFamily 𝕜 (E ij.1) (F ij.2)).comp (LinearMap.proj ij)).comp
              (InjectiveTensor.piProdCLM 𝕜 E F).toLinearMap)) u :=
          Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun ij hij ↦
            Finset.le_sup (f := (SeminormFamily.sigma fun ij : ι × κ ↦
              (InjectiveTensor.seminormFamily 𝕜 (E ij.1) (F ij.2)).comp (LinearMap.proj ij)).comp
                (InjectiveTensor.piProdCLM 𝕜 E F).toLinearMap)
              (Finset.mem_image_of_mem fIdx hij) u

private theorem piProdCLM_rightInv [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (InjectiveTensor.piProdCLM 𝕜 E F).comp
        (∑ ij : ι × κ,
          (InjectiveTensor.map (ContinuousLinearMap.single 𝕜 E ij.1)
            (ContinuousLinearMap.single 𝕜 F ij.2)).comp (ContinuousLinearMap.proj (R := 𝕜) ij)) =
      ContinuousLinearMap.id 𝕜 (∀ ij : ι × κ, InjectiveTensor 𝕜 (E ij.1) (F ij.2)) := by
  ext z ij
  exact congrArg InjectiveTensor.toTensorProduct (by
    simp only [InjectiveTensor.piProdCLM, ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_sum,
      map_proj_single_eq, Finset.sum_dite_eq', Finset.mem_univ, ↓reduceIte] :
    (InjectiveTensor.piProdCLM 𝕜 E F
      ((∑ ab : ι × κ,
          (InjectiveTensor.map (ContinuousLinearMap.single 𝕜 E ab.1)
            (ContinuousLinearMap.single 𝕜 F ab.2)).comp (ContinuousLinearMap.proj (R := 𝕜) ab)) z))
      ij = z ij)

private theorem piProdCLM_leftInv [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (∑ ij : ι × κ,
        (InjectiveTensor.map (ContinuousLinearMap.single 𝕜 E ij.1)
          (ContinuousLinearMap.single 𝕜 F ij.2)).comp (ContinuousLinearMap.proj (R := 𝕜) ij)).comp
        (InjectiveTensor.piProdCLM 𝕜 E F) =
      ContinuousLinearMap.id 𝕜 (InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j)) := by
  refine InjectiveTensor.continuousLinearMap_ext fun x y ↦ InjectiveTensor.ext ?_
  have hL : (∑ ij : ι × κ, (InjectiveTensor.tmul 𝕜 (∀ i, E i) (∀ j, F j)
      (Pi.single ij.1 (x ij.1)) (Pi.single ij.2 (y ij.2)))).toTensorProduct =
      ∑ ij : ι × κ, Pi.single ij.1 (x ij.1) ⊗ₜ[𝕜] Pi.single ij.2 (y ij.2) :=
    map_sum (InjectiveTensor.equiv 𝕜 (∀ i, E i) (∀ j, F j)) _ _
  simp only [InjectiveTensor.piProdCLM, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, InjectiveTensor.map_tmul,
    ContinuousLinearMap.single_apply, ContinuousLinearMap.id_apply]
  rw [hL, InjectiveTensor.tmul_apply]
  conv_rhs => rw [← LinearMap.sum_single_apply E x, ← LinearMap.sum_single_apply F y]
  rw [TensorProduct.sum_tmul]; simp only [TensorProduct.tmul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]

/-- **Finite product distributivity for `InjectiveTensor`** (Jarchow §16.3, Theorem 1 (1)):
for finite index types `ι` and `κ` over `[RCLike 𝕜]`,
`InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) ≃L[𝕜] ∀ ij : ι × κ, InjectiveTensor 𝕜 (E ij.1) (F ij.2)`.
-/
noncomputable def InjectiveTensor.piProdCLE [Fintype ι] [Fintype κ] :
    InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) ≃L[𝕜]
      ∀ ij : ι × κ, InjectiveTensor 𝕜 (E ij.1) (F ij.2) :=
  let _ := Classical.decEq ι; let _ := Classical.decEq κ
  let invMap : (∀ ij : ι × κ, InjectiveTensor 𝕜 (E ij.1) (F ij.2)) →L[𝕜]
      InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) :=
    ∑ ij : ι × κ,
      (InjectiveTensor.map (ContinuousLinearMap.single 𝕜 E ij.1)
        (ContinuousLinearMap.single 𝕜 F ij.2)).comp (ContinuousLinearMap.proj (R := 𝕜) ij)
  { toLinearMap := (InjectiveTensor.piProdCLM 𝕜 E F).toLinearMap, invFun := invMap
    left_inv := fun u ↦ by exact DFunLike.congr_fun (piProdCLM_leftInv 𝕜 E F) u
    right_inv := fun z ↦ by exact DFunLike.congr_fun (piProdCLM_rightInv 𝕜 E F) z
    continuous_toFun := (InjectiveTensor.piProdCLM 𝕜 E F).continuous
    continuous_invFun := invMap.continuous }

@[simp] theorem InjectiveTensor.piProdCLE_apply [Fintype ι] [Fintype κ]
    (u : InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j)) (ij : ι × κ) :
    InjectiveTensor.piProdCLE 𝕜 E F u ij =
      InjectiveTensor.map (ContinuousLinearMap.proj (R := 𝕜) ij.1)
        (ContinuousLinearMap.proj (R := 𝕜) ij.2) u := rfl

/-- Evaluation of `InjectiveTensor.piProdCLE` on a pure tensor. -/
theorem InjectiveTensor.piProdCLE_tmul [Fintype ι] [Fintype κ]
    (x : ∀ i, E i) (y : ∀ j, F j) (ij : ι × κ) :
    InjectiveTensor.piProdCLE 𝕜 E F (InjectiveTensor.tmul 𝕜 _ _ x y) ij =
      InjectiveTensor.tmul 𝕜 (E ij.1) (F ij.2) (x ij.1) (y ij.2) := by
  simp

/-- Canonical continuous linear map from `InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j)` into the
product of completed injective tensor products. -/
noncomputable def CompletedInjectiveTensor.piProdPreCLM :
    InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) →L[𝕜]
      ∀ ij : ι × κ, CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2) :=
  ContinuousLinearMap.pi fun ij ↦
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := InjectiveTensor 𝕜 (E ij.1) (F ij.2))).comp
      (InjectiveTensor.map (ContinuousLinearMap.proj (R := 𝕜) ij.1)
        (ContinuousLinearMap.proj (R := 𝕜) ij.2))

private theorem denseRange_completedPiProd
    (Φ : CompletedInjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) →L[𝕜]
      ∀ ij : ι × κ, CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2))
    (hcoe : ∀ u : InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j),
      Φ u = CompletedInjectiveTensor.piProdPreCLM 𝕜 E F u) : DenseRange Φ := by
  classical
  rw [DenseRange, dense_iff_inter_open]; intro U hU ⟨w, hw⟩; rw [isOpen_pi_iff] at hU
  obtain ⟨F₀, V, hV, hsub⟩ := hU w hw
  have hpick : ∀ ij : ι × κ, ∃ u : InjectiveTensor 𝕜 (E ij.1) (F ij.2),
      ij ∈ F₀ → (u : CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)) ∈ V ij := fun ij ↦ by
    by_cases hij : ij ∈ F₀
    · obtain ⟨u, hu⟩ := (UniformSpace.Completion.denseRange_coe
          (α := InjectiveTensor 𝕜 (E ij.1) (F ij.2))).mem_nhds
          ((hV ij hij).1.mem_nhds (hV ij hij).2)
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨0, fun h ↦ absurd h hij⟩
  choose u hu using hpick
  let z : InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) :=
    ∑ ab ∈ F₀, InjectiveTensor.map (ContinuousLinearMap.single 𝕜 E ab.1)
      (ContinuousLinearMap.single 𝕜 F ab.2) (u ab)
  refine ⟨Φ (z : CompletedInjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j)), hsub fun ij hij ↦ ?_, ⟨z, rfl⟩⟩
  have hij' : ij ∈ F₀ := hij
  have hterm : ∀ ab : ι × κ,
      ((InjectiveTensor.map (ContinuousLinearMap.proj (R := 𝕜) ij.1)
          (ContinuousLinearMap.proj (R := 𝕜) ij.2)
          (InjectiveTensor.map (ContinuousLinearMap.single 𝕜 E ab.1)
            (ContinuousLinearMap.single 𝕜 F ab.2) (u ab)) :
          InjectiveTensor 𝕜 (E ij.1) (F ij.2)) :
        CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)) =
        if h : ab = ij then ((h ▸ u ab : InjectiveTensor 𝕜 (E ij.1) (F ij.2)) :
          CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)) else 0 := fun ab ↦ by
    rw [map_proj_single_eq]; split_ifs <;> rfl
  have hcoord : Φ (z : CompletedInjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j)) ij =
      (u ij : CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)) := by
    rw [hcoe z]
    simp only [CompletedInjectiveTensor.piProdPreCLM, z, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL, map_sum, hterm,
      Finset.sum_dite_eq', hij', ↓reduceIte]
  rw [hcoord]; exact hu ij hij'

private theorem isUniformInducing_completedPiProdPre
    [∀ i, PolynormableSpace 𝕜 (E i)] [∀ j, PolynormableSpace 𝕜 (F j)] :
    IsUniformInducing (CompletedInjectiveTensor.piProdPreCLM 𝕜 E F) := by
  have hpi_coe : IsUniformInducing
      (fun f : ∀ ij : ι × κ, InjectiveTensor 𝕜 (E ij.1) (F ij.2) ↦
        fun ij : ι × κ ↦ (f ij : CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2))) := by
    rw [isUniformInducing_iff, Pi.uniformity, Pi.uniformity, Filter.comap_iInf]
    refine iInf_congr fun ij ↦ ?_
    have hcoe := (UniformSpace.Completion.isUniformInducing_coe
      (InjectiveTensor 𝕜 (E ij.1) (F ij.2))).comap_uniformity
    simp only [Filter.comap_comap, Function.comp_def, ← hcoe]
  exact hpi_coe.comp (AddMonoidHom.isUniformInducing_of_isInducing
    (InjectiveTensor.isInducing_piProdCLM 𝕜 E F))

/-- **Arbitrary product distributivity for `CompletedInjectiveTensor`** (Jarchow §16.3, Theorem 1):
for arbitrary index types `ι` and `κ` and polynormable spaces `E i`, `F j` over `[RCLike 𝕜]`,
`CompletedInjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) ≃L[𝕜]
  ∀ ij : ι × κ, CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)`. -/
noncomputable def CompletedInjectiveTensor.piProdCLE
    [∀ i, PolynormableSpace 𝕜 (E i)] [∀ j, PolynormableSpace 𝕜 (F j)] :
    CompletedInjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j) ≃L[𝕜]
      ∀ ij : ι × κ, CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2) :=
  let _ : UniformContinuousConstSMul 𝕜
      (∀ ij : ι × κ, CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)) :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 _
  let Φ := (CompletedInjectiveTensor.piProdPreCLM 𝕜 E F).fromCompletion
  have hΦ_unif : IsUniformInducing Φ := by
    exact UniformSpace.Completion.isUniformInducing_extension
      (isUniformInducing_completedPiProdPre 𝕜 E F)
  have hΦ_surj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← hΦ_unif.isComplete_range.isClosed.closure_eq]
    exact (denseRange_completedPiProd 𝕜 E F Φ
      (ContinuousLinearMap.fromCompletion_apply_coe _)).closure_eq
  let e := LinearEquiv.ofBijective Φ.toLinearMap ⟨hΦ_unif.injective, hΦ_surj⟩
  have hhomeo : IsHomeomorph e :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨⟨hΦ_unif.isInducing, hΦ_unif.injective⟩, hΦ_surj⟩
  { e with
    continuous_toFun := (e.isHomeomorph_iff.mp hhomeo).1
    continuous_invFun := (e.isHomeomorph_iff.mp hhomeo).2 }

@[simp] theorem CompletedInjectiveTensor.piProdCLE_coe
    [∀ i, PolynormableSpace 𝕜 (E i)] [∀ j, PolynormableSpace 𝕜 (F j)]
    (u : InjectiveTensor 𝕜 (∀ i, E i) (∀ j, F j)) (ij : ι × κ) :
    CompletedInjectiveTensor.piProdCLE 𝕜 E F (u : CompletedInjectiveTensor 𝕜 _ _) ij =
      ((InjectiveTensor.map (ContinuousLinearMap.proj (R := 𝕜) ij.1)
          (ContinuousLinearMap.proj (R := 𝕜) ij.2) u : InjectiveTensor 𝕜 (E ij.1) (F ij.2)) :
        CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)) := by
  let : UniformContinuousConstSMul 𝕜
      (∀ ij : ι × κ, CompletedInjectiveTensor 𝕜 (E ij.1) (F ij.2)) :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 _
  have h1 : CompletedInjectiveTensor.piProdCLE 𝕜 E F (u : CompletedInjectiveTensor 𝕜 _ _) =
      (CompletedInjectiveTensor.piProdPreCLM 𝕜 E F).fromCompletion u := rfl
  rw [h1, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- Evaluation of `CompletedInjectiveTensor.piProdCLE` on a pure tensor. -/
theorem CompletedInjectiveTensor.piProdCLE_tmul
    [∀ i, PolynormableSpace 𝕜 (E i)] [∀ j, PolynormableSpace 𝕜 (F j)]
    (x : ∀ i, E i) (y : ∀ j, F j) (ij : ι × κ) :
    CompletedInjectiveTensor.piProdCLE 𝕜 E F (CompletedInjectiveTensor.tmul 𝕜 _ _ x y) ij =
      CompletedInjectiveTensor.tmul 𝕜 (E ij.1) (F ij.2) (x ij.1) (y ij.2) := by
  simp [CompletedInjectiveTensor.tmul_apply]

end ProductDistributivity

/-! ### Grothendieck's $\pi = \varepsilon$ isomorphism for nuclear spaces -/

section NuclearCoincidence

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- **Grothendieck's $\pi = \varepsilon$ topological linear isomorphism**: when `E` is a nuclear
space over `[RCLike 𝕜]`, the projective and injective locally convex tensor products
`ProjectiveTensor 𝕜 E F` and `InjectiveTensor 𝕜 E F` are topologically linearly isomorphic via the
identity on underlying tensors. -/
noncomputable def ProjectiveTensor.equivInjectiveTensorOfNuclear :
    ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 E F :=
  let toLM := (ProjectiveTensor.equiv 𝕜 E F).trans (InjectiveTensor.equiv 𝕜 E F).symm
  { toLM with
    continuous_toFun := (ProjectiveTensor.toInjectiveTensor 𝕜 E F).continuous
    continuous_invFun := WithSeminorms.continuous_of_isBounded InjectiveTensor.withSeminorms
      ProjectiveTensor.withSeminorms toLM.symm.toLinearMap fun ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ ↦ by
        obtain ⟨q, hq_cont, -, C, hC_nonneg, hle⟩ :=
          IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor (𝕜 := 𝕜) (E := E) (F := F) hp r
        exact ⟨{(⟨q, hq_cont⟩, ⟨r, hr⟩)}, ⟨C, hC_nonneg⟩, fun u ↦ by
          rw [Finset.sup_singleton]; exact hle u.toTensorProduct⟩ }
@[simp] theorem ProjectiveTensor.equivInjectiveTensorOfNuclear_apply
    (u : ProjectiveTensor 𝕜 E F) :
    ProjectiveTensor.equivInjectiveTensorOfNuclear 𝕜 E F u = ⟨u.toTensorProduct⟩ := rfl
@[simp] theorem ProjectiveTensor.equivInjectiveTensorOfNuclear_symm_apply
    (u : InjectiveTensor 𝕜 E F) :
    (ProjectiveTensor.equivInjectiveTensorOfNuclear 𝕜 E F).symm u = ⟨u.toTensorProduct⟩ := rfl

/-- **Grothendieck's $\pi = \varepsilon$ isomorphism on completions**: when `E` is a nuclear space
over `[RCLike 𝕜]`, the completed projective and completed injective tensor products
`CompletedProjectiveTensor 𝕜 E F` and `CompletedInjectiveTensor 𝕜 E F` are topologically linearly
isomorphic. -/
noncomputable def CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear :
    CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  let e := ProjectiveTensor.equivInjectiveTensorOfNuclear 𝕜 E F
  { toLinearMap := e.toContinuousLinearMap.completion.toLinearMap
    invFun := e.symm.toContinuousLinearMap.completion
    left_inv := fun z ↦ DFunLike.congr_fun
      (CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
        simp [CompletedProjectiveTensor.tmul_apply, e] :
        (e.symm.toContinuousLinearMap.completion).comp e.toContinuousLinearMap.completion =
          ContinuousLinearMap.id 𝕜 (CompletedProjectiveTensor 𝕜 E F)) z
    right_inv := fun z ↦ DFunLike.congr_fun
      (CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by
        simp [CompletedInjectiveTensor.tmul_apply, e] :
        e.toContinuousLinearMap.completion.comp (e.symm.toContinuousLinearMap.completion) =
          ContinuousLinearMap.id 𝕜 (CompletedInjectiveTensor 𝕜 E F)) z
    continuous_toFun := e.toContinuousLinearMap.completion.continuous
    continuous_invFun := e.symm.toContinuousLinearMap.completion.continuous }
@[simp] theorem CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear_coe
    (u : ProjectiveTensor 𝕜 E F) :
    CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear 𝕜 E F
        (u : CompletedProjectiveTensor 𝕜 E F) =
      ((ProjectiveTensor.toInjectiveTensor 𝕜 E F u : InjectiveTensor 𝕜 E F) :
        CompletedInjectiveTensor 𝕜 E F) := ContinuousLinearMap.completion_apply_coe _ u
/-- Evaluation of `equivCompletedInjectiveTensorOfNuclear` on a pure tensor. -/
theorem CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear_tmul
    (x : E) (y : F) :
    CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear 𝕜 E F
        (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      CompletedInjectiveTensor.tmul 𝕜 E F x y := by
  simp [CompletedProjectiveTensor.tmul_apply, CompletedInjectiveTensor.tmul_apply]

end NuclearCoincidence
end LocallyConvex
