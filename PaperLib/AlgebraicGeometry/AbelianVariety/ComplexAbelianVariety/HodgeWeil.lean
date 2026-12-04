/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.WeilType
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Algebraic Hodge–Weil Subspaces and Galois Descent

Theory of the `±α`-eigenspace decomposition `K ⊗[ℚ] U = W ⊕ W̄`, semilinear conjugation
`σ ⊗ id`, the `2`-dimensional algebraic Hodge–Weil exterior-power subspace
`(⋀^{2n} W) ⊔ (⋀^{2n} W̄) ⊆ ⋀[K]^(2 * n) (K ⊗[ℚ] U)`, and Galois descent to a `2`-dimensional
`ℚ`-subspace `HW ⊆ ⋀[ℚ]^(2 * n) U`, built on
`PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.WeilType`.

## Main definitions

* `PaperLib.AlgebraicGeometry.weilEigenspacePlus`,
  `PaperLib.AlgebraicGeometry.weilEigenspaceMinus`: the `±α`-eigenspaces `W` and `W̄` of
  `(η α).baseChange K` inside `K ⊗[ℚ] U`.
* `PaperLib.AlgebraicGeometry.tensorConj`: semilinear conjugation `σ ⊗ id` on `K ⊗[ℚ] U`.
* `PaperLib.AlgebraicGeometry.hodgeWeilSubspaceK`, `PaperLib.AlgebraicGeometry.extBaseChangeMap`,
  `PaperLib.AlgebraicGeometry.hodgeWeilSubspaceQ`: the `2`-dimensional `K`-linear Hodge–Weil
  subspace, exterior-power base-change map `⋀[ℚ]^m U →ₗ[ℚ] ⋀[K]^m (K ⊗[ℚ] U)`, and Galois
  descent `ℚ`-subspace `HW ⊆ ⋀[ℚ]^(2 * n) U`.

## Main results

* `PaperLib.AlgebraicGeometry.isCompl_weilEigenspacePlus_minus`: direct-sum decomposition
  `K ⊗[ℚ] U = W ⊕ W̄`.
* `PaperLib.AlgebraicGeometry.tensorConj_smul`, `PaperLib.AlgebraicGeometry.tensorConj_involutive`,
  `PaperLib.AlgebraicGeometry.tensorConj_baseChange`,
  `PaperLib.AlgebraicGeometry.tensorConj_mem_weilEigenspaceMinus_iff`,
  `PaperLib.AlgebraicGeometry.tensorConj_mem_weilEigenspacePlus_iff`,
  `PaperLib.AlgebraicGeometry.finrank_weilEigenspaceMinus_eq_plus`: eigenspace swapping and
  equality of `K`-dimensions `dim_K W̄ = dim_K W`.
* `PaperLib.AlgebraicGeometry.finrank_hodgeWeilSubspaceK`,
  `PaperLib.AlgebraicGeometry.finrank_hodgeWeilSubspaceQ`: `dim_K HW_K = 2` and Galois descent
  `dim_ℚ HW = 2` for `1 ≤ n`.

## References

Standalone algebraic Hodge–Weil and Galois-descent foundation for `PaperLib`, paired 1-to-1
(`sec:hw-hodge-weil`, `subsec:hw-eigenspaces`, `def:hw-weil-eigenspace-plus`,
`def:hw-weil-eigenspace-minus`, `thm:hw-is-compl`, `subsec:hw-conjugation`, `def:hw-tensor-conj`,
`thm:hw-tensor-conj-smul`, `thm:hw-tensor-conj-involutive`, `thm:hw-tensor-conj-base-change`,
`thm:hw-tensor-conj-swap`, `thm:hw-finrank-eigenspaces`, `subsec:hw-subspaces`,
`def:hw-subspace-k`, `thm:hw-finrank-subspace-k`, `def:hw-ext-base-change`,
`def:hw-subspace-q`, `thm:hw-finrank-subspace-q`); see:
* A. Weil, *Abelian varieties and the Hodge ring*, Collected Papers, Vol. III, Springer, 1980,
  pp. 421–429.
* B. van Geemen, *An introduction to the Hodge conjecture for abelian varieties*, in *Algebraic
  Cycles and Hodge Theory*, Lecture Notes in Math. 1594, Springer, 1994, pp. 233–252.
-/

public section

open Function Set
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry

noncomputable section

section HodgeWeil

variable {K U : Type*} [Field K] [Algebra ℚ K] [AddCommGroup U] [Module ℚ U]

/-- The `+α`-eigenspace `W = ker(η_K(α) - α · id)` inside `K ⊗[ℚ] U`. -/
def weilEigenspacePlus (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) :
    Submodule K (K ⊗[ℚ] U) :=
  Module.End.eigenspace ((η α).baseChange K) α

theorem weilEigenspacePlus_def (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) :
    weilEigenspacePlus η α = Module.End.eigenspace ((η α).baseChange K) α := by rfl

@[simp, grind =] theorem mem_weilEigenspacePlus_iff {η : K →ₐ[ℚ] Module.End ℚ U} {α : K}
    {x : K ⊗[ℚ] U} :
    x ∈ weilEigenspacePlus η α ↔ (η α).baseChange K x = α • x :=
  Module.End.mem_eigenspace_iff

/-- The `-α`-eigenspace `W̄ = ker(η_K(α) + α · id)` inside `K ⊗[ℚ] U`. -/
def weilEigenspaceMinus (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) :
    Submodule K (K ⊗[ℚ] U) :=
  Module.End.eigenspace ((η α).baseChange K) (-α)

theorem weilEigenspaceMinus_def (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) :
    weilEigenspaceMinus η α = Module.End.eigenspace ((η α).baseChange K) (-α) := by rfl

@[simp, grind =] theorem mem_weilEigenspaceMinus_iff {η : K →ₐ[ℚ] Module.End ℚ U} {α : K}
    {x : K ⊗[ℚ] U} :
    x ∈ weilEigenspaceMinus η α ↔ (η α).baseChange K x = (-α) • x :=
  Module.End.mem_eigenspace_iff

/-- The `±α`-eigenspaces `W` and `W̄` form a direct-sum decomposition `K ⊗[ℚ] U = W ⊕ W̄`. -/
theorem isCompl_weilEigenspacePlus_minus {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U) :
    IsCompl (weilEigenspacePlus η α) (weilEigenspaceMinus η α) := by
  have h2 : (2 : K) ≠ 0 := fun h0 ↦ by
    have hq : (2 : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using h0)
    norm_num at hq
  have h2α : (2 : K) * α ≠ 0 := mul_ne_zero h2 hgen.gen_ne_zero
  have hTsq : ∀ x : K ⊗[ℚ] U, (η α).baseChange K ((η α).baseChange K x) = (α ^ 2) • x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul k u =>
      simp only [LinearMap.baseChange_tmul]
      have hsq : η α (η α u) = (-d) • u := by
        change (η α * η α) u = (-d) • u
        rw [← map_mul, ← sq, hgen.sq, AlgHom.commutes]; rfl
      rw [hsq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hgen.sq,
        TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
    | add x y hx hy => simp [map_add, smul_add, hx, hy]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    rw [mem_weilEigenspacePlus_iff] at hx₁
    rw [mem_weilEigenspaceMinus_iff] at hx₂
    have h0 : ((2 : K) * α) • x = 0 := by
      have hsub : α • x - (-α) • x = 0 := by rw [← hx₁, ← hx₂, sub_self]
      simpa [two_mul, add_smul, sub_eq_add_neg] using hsub
    exact (smul_eq_zero.mp h0).resolve_left h2α
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let xp : K ⊗[ℚ] U := (2 * α)⁻¹ • ((η α).baseChange K x + α • x)
    let xm : K ⊗[ℚ] U := (2 * α)⁻¹ • (α • x - (η α).baseChange K x)
    have hsc : ∀ y : K ⊗[ℚ] U, (2 * α)⁻¹ • (α • y) = α • ((2 * α)⁻¹ • y) := fun y ↦ by
      rw [smul_smul, mul_comm, ← smul_smul]
    have hxp : xp ∈ weilEigenspacePlus η α := by
      rw [mem_weilEigenspacePlus_iff]
      simp only [xp, map_smul, map_add, hTsq x]
      rw [sq, ← smul_smul, add_comm (α • (α • x)), ← smul_add, hsc]
    have hxm : xm ∈ weilEigenspaceMinus η α := by
      rw [mem_weilEigenspaceMinus_iff]
      simp only [xm, map_smul, map_sub, hTsq x]
      rw [sq, ← smul_smul, ← smul_sub, hsc, ← neg_neg ((η α).baseChange K x - α • x),
        neg_sub, smul_neg, smul_neg, ← neg_smul]
    have hsum : xp + xm = x := by
      dsimp only [xp, xm]
      rw [← smul_add]
      have hadd : ((η α).baseChange K x + α • x) + (α • x - (η α).baseChange K x) =
          ((2 : K) * α) • x := by
        rw [two_mul, add_smul]
        abel
      rw [hadd, smul_smul, inv_mul_cancel₀ h2α, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hxp hxm

end HodgeWeil

section TensorConj

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Semilinear conjugation `σ ⊗ id` on `K ⊗[ℚ] U`, packaged as a `ℚ`-linear equivalence. -/
def tensorConj (σ : K ≃ₐ[ℚ] K) (U : Type*) [AddCommGroup U] [Module ℚ U] :
    (K ⊗[ℚ] U) ≃ₗ[ℚ] (K ⊗[ℚ] U) :=
  TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl ℚ U)

theorem tensorConj_def (σ : K ≃ₐ[ℚ] K) (U : Type*) [AddCommGroup U] [Module ℚ U] :
    tensorConj σ U = TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl ℚ U) := by rfl

end TensorConj

section HodgeWeil

variable {K U : Type*} [Field K] [Algebra ℚ K] [AddCommGroup U] [Module ℚ U]

@[simp, grind =] theorem tensorConj_tmul (σ : K ≃ₐ[ℚ] K) (k : K) (u : U) :
    tensorConj σ U (k ⊗ₜ[ℚ] u) = σ k ⊗ₜ[ℚ] u := by rfl

/-- `tensorConj σ U` is `σ`-semilinear over `K`. -/
theorem tensorConj_smul (σ : K ≃ₐ[ℚ] K) (k : K) (x : K ⊗[ℚ] U) :
    tensorConj σ U (k • x) = σ k • tensorConj σ U x := by
  induction x using TensorProduct.inductionOn with
  | tmul c u => simp [TensorProduct.smul_tmul', map_mul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- `tensorConj σ U` is an involution whenever `σ` is an involution. -/
theorem tensorConj_involutive {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (x : K ⊗[ℚ] U) :
    tensorConj σ U (tensorConj σ U x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul k u => simp [hgen.involutive]
  | add x y hx hy => simp [map_add, hx, hy]

/-- `tensorConj σ U` commutes with the base change `(η α).baseChange K`. -/
theorem tensorConj_baseChange (σ : K ≃ₐ[ℚ] K) (η : K →ₐ[ℚ] Module.End ℚ U)
    (α : K) (x : K ⊗[ℚ] U) :
    tensorConj σ U ((η α).baseChange K x) = (η α).baseChange K (tensorConj σ U x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k u => simp [LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Conjugation `tensorConj σ U` swaps `weilEigenspacePlus` into `weilEigenspaceMinus`. -/
theorem tensorConj_mem_weilEigenspaceMinus_iff {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U) (x : K ⊗[ℚ] U) :
    tensorConj σ U x ∈ weilEigenspaceMinus η α ↔ x ∈ weilEigenspacePlus η α := by
  rw [mem_weilEigenspaceMinus_iff, mem_weilEigenspacePlus_iff,
    ← tensorConj_baseChange σ η α x, ← hgen.map_gen, ← tensorConj_smul]
  exact (tensorConj σ U).injective.eq_iff

/-- Conjugation `tensorConj σ U` swaps `weilEigenspaceMinus` into `weilEigenspacePlus`. -/
theorem tensorConj_mem_weilEigenspacePlus_iff {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U) (x : K ⊗[ℚ] U) :
    tensorConj σ U x ∈ weilEigenspacePlus η α ↔ x ∈ weilEigenspaceMinus η α := by
  have h := tensorConj_mem_weilEigenspaceMinus_iff hgen η (tensorConj σ U x)
  rw [tensorConj_involutive hgen] at h
  exact h.symm

/-- `weilEigenspacePlus` and `weilEigenspaceMinus` have equal `K`-dimension. -/
theorem finrank_weilEigenspaceMinus_eq_plus {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U) :
    Module.finrank K (weilEigenspaceMinus η α) = Module.finrank K (weilEigenspacePlus η α) := by
  let W := weilEigenspacePlus η α
  let Wbar := weilEigenspaceMinus η α
  let e : W → Wbar := fun x ↦ ⟨tensorConj σ U x.1,
    (tensorConj_mem_weilEigenspaceMinus_iff hgen η x.1).mpr x.2⟩
  let eInv : Wbar → W := fun y ↦ ⟨tensorConj σ U y.1,
    (tensorConj_mem_weilEigenspacePlus_iff hgen η y.1).mpr y.2⟩
  have he_add : ∀ x₁ x₂ : W, e (x₁ + x₂) = e x₁ + e x₂ := fun x₁ x₂ ↦
    Subtype.ext (map_add (tensorConj σ U) x₁.1 x₂.1)
  have he_smul : ∀ (k : K) (x : W), e (k • x) = σ k • e x := fun k x ↦
    Subtype.ext (tensorConj_smul σ k x.1)
  have he_left : ∀ x : W, eInv (e x) = x := fun x ↦
    Subtype.ext (tensorConj_involutive hgen x.1)
  have he_right : ∀ y : Wbar, e (eInv y) = y := fun y ↦
    Subtype.ext (tensorConj_involutive hgen y.1)
  let ι := Module.Basis.ofVectorSpaceIndex K W
  let b : Module.Basis ι K W := Module.Basis.ofVectorSpace K W
  have he_sum : ∀ (s : Finset ι) (g : ι → K),
      e (∑ j ∈ s, g j • b j) = ∑ j ∈ s, σ (g j) • e (b j) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [e]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, he_add, he_smul, ih, Finset.sum_insert ha]
  have hli : LinearIndependent K (e ∘ b) := by
    rw [linearIndependent_iff]
    intro l hl
    ext i
    have hsum : Finsupp.linearCombination K (e ∘ b) l =
        e (Finsupp.linearCombination K b (l.mapRange σ (map_zero σ))) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [he_sum]
      symm
      calc ∑ j ∈ (l.mapRange σ (map_zero σ)).support,
            σ ((l.mapRange σ (map_zero σ)) j) • e (b j)
          = ∑ j ∈ l.support, σ ((l.mapRange σ (map_zero σ)) j) • e (b j) :=
            Finset.sum_subset Finsupp.support_mapRange fun j _ hj ↦ by
              rw [Finsupp.notMem_support_iff.mp hj, map_zero, zero_smul]
        _ = ∑ j ∈ l.support, l j • (e ∘ b) j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finsupp.mapRange_apply, hgen.involutive]; rfl
    have he0 : e (Finsupp.linearCombination K b (l.mapRange σ (map_zero σ))) = 0 :=
      hsum.symm.trans hl
    have h0 : Finsupp.linearCombination K b (l.mapRange σ (map_zero σ)) = 0 := by
      calc Finsupp.linearCombination K b (l.mapRange σ (map_zero σ))
          = eInv (e (Finsupp.linearCombination K b (l.mapRange σ (map_zero σ)))) :=
            (he_left _).symm
        _ = eInv 0 := by rw [he0]
        _ = 0 := Subtype.ext (map_zero (tensorConj σ U))
    have hl' := congrArg (fun f : ι →₀ K ↦ f i)
      (linearIndependent_iff.mp b.linearIndependent _ h0)
    simp only [Finsupp.mapRange_apply, Finsupp.zero_apply] at hl'
    calc l i = σ (σ (l i)) := (hgen.involutive (l i)).symm
      _ = σ 0 := by rw [hl']
      _ = 0 := map_zero σ
  have hsp : ⊤ ≤ Submodule.span K (Set.range (e ∘ b)) := by
    intro y _
    have hmem : eInv y ∈ Submodule.span K (Set.range b) := b.mem_span (eInv y)
    have himg : ∀ z ∈ Submodule.span K (Set.range b),
        e z ∈ Submodule.span K (Set.range (e ∘ b)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero =>
        have hz0 : e 0 = 0 := Subtype.ext (map_zero (tensorConj σ U))
        rw [hz0]
        exact Submodule.zero_mem _
      | add z₁ z₂ _ _ hz₁ hz₂ =>
        rw [he_add]
        exact Submodule.add_mem _ hz₁ hz₂
      | smul k z _ hz =>
        rw [he_smul]
        exact Submodule.smul_mem _ _ hz
    simpa [he_right y] using himg (eInv y) hmem
  let b' : Module.Basis ι K Wbar := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_nat_card_basis b', Module.finrank_eq_nat_card_basis b]

/-- The `K`-linear **Hodge–Weil subspace** `(⋀^{2n} W) ⊔ (⋀^{2n} W̄)` inside
`⋀[K]^(2 * n) (K ⊗[ℚ] U)`. -/
def hodgeWeilSubspaceK (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (n : ℕ) :
    Submodule K (⋀[K]^(2 * n) (K ⊗[ℚ] U)) :=
  LinearMap.range (exteriorPower.map (2 * n) (weilEigenspacePlus η α).subtype) ⊔
    LinearMap.range (exteriorPower.map (2 * n) (weilEigenspaceMinus η α).subtype)

theorem hodgeWeilSubspaceK_def (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (n : ℕ) :
    hodgeWeilSubspaceK η α n =
      LinearMap.range (exteriorPower.map (2 * n) (weilEigenspacePlus η α).subtype) ⊔
        LinearMap.range (exteriorPower.map (2 * n) (weilEigenspaceMinus η α).subtype) := by rfl

/-- When `dim_K W = 2 * n` and `1 ≤ n`, the Hodge–Weil subspace over `K` has dimension `2`. -/
theorem finrank_hodgeWeilSubspaceK {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    {n : ℕ} (hn : 1 ≤ n) [FiniteDimensional ℚ U]
    (hW : Module.finrank K (weilEigenspacePlus η α) = 2 * n) :
    Module.finrank K (hodgeWeilSubspaceK η α n) = 2 := by
  let W := weilEigenspacePlus η α
  let Wbar := weilEigenspaceMinus η α
  let L₁ := LinearMap.range (exteriorPower.map (2 * n) W.subtype)
  let L₂ := LinearMap.range (exteriorPower.map (2 * n) Wbar.subtype)
  have hcompl : IsCompl W Wbar := isCompl_weilEigenspacePlus_minus hgen η
  have hWbar : Module.finrank K Wbar = 2 * n :=
    (finrank_weilEigenspaceMinus_eq_plus hgen η).trans hW
  have h1 : Module.finrank K L₁ = 1 := by
    rw [TauCeti.exteriorPower.finrank_range_map Subtype.val_injective (2 * n), hW,
      Nat.choose_self]
  have h2 : Module.finrank K L₂ = 1 := by
    rw [TauCeti.exteriorPower.finrank_range_map Subtype.val_injective (2 * n), hWbar,
      Nat.choose_self]
  have hdisj : Disjoint L₁ L₂ := by
    rw [Submodule.disjoint_def]
    intro z hz₁ hz₂
    obtain ⟨w, rfl⟩ := hz₁
    obtain ⟨w', hw'⟩ := hz₂
    let p : (K ⊗[ℚ] U) →ₗ[K] W := W.projectionOnto Wbar hcompl
    have hp1 : p ∘ₗ W.subtype = LinearMap.id := by
      ext x
      simp [p, Submodule.projectionOnto_apply_left]
    have hp2 : p ∘ₗ Wbar.subtype = 0 := by
      ext x
      simp [p, Submodule.projectionOnto_apply_right]
    have hzero : exteriorPower.map (2 * n) (0 : Wbar →ₗ[K] W) = 0 := by
      apply exteriorPower.linearMap_ext
      refine AlternatingMap.ext fun v ↦ ?_
      simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
        LinearMap.zero_apply]
      have h0 : ((0 : Wbar →ₗ[K] W) ∘ v) ⟨0, by omega⟩ = 0 := rfl
      exact (exteriorPower.ιMulti K (2 * n)).map_coord_zero ⟨0, by omega⟩ h0
    have hw0 : w = 0 := by
      have hmap := congrArg (exteriorPower.map (2 * n) p) hw'
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← exteriorPower.map_comp, ← exteriorPower.map_comp,
        hp1, hp2, exteriorPower.map_id, hzero, LinearMap.id_apply, LinearMap.zero_apply] at hmap
      exact hmap.symm
    rw [hw0, map_zero]
  have : FiniteDimensional K (K ⊗[ℚ] U) := inferInstance
  have : FiniteDimensional K (⋀[K]^(2 * n) (K ⊗[ℚ] U)) := inferInstance
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [hdisj.eq_bot, finrank_bot, add_zero, h1, h2] at hsum
  exact hsum

end HodgeWeil

section ExtBaseChange

/-- Canonical `ℚ`-linear base-change map `⋀[ℚ]^m U →ₗ[ℚ] ⋀[K]^m (K ⊗[ℚ] U)` sending
`u₁ ∧ ⋯ ∧ uₘ` to `(1 ⊗ u₁) ∧ ⋯ ∧ (1 ⊗ uₘ)`. -/
def extBaseChangeMap (K : Type*) [Field K] [Algebra ℚ K]
    (U : Type*) [AddCommGroup U] [Module ℚ U] (m : ℕ) :
    ⋀[ℚ]^m U →ₗ[ℚ] ⋀[K]^m (K ⊗[ℚ] U) :=
  exteriorPower.alternatingMapLinearEquiv
    { ((exteriorPower.ιMulti K m (M := K ⊗[ℚ] U)).toMultilinearMap.restrictScalars ℚ).compLinearMap
        (fun _ ↦ TensorProduct.mk ℚ K U 1) with
      map_eq_zero_of_eq' := fun v _ _ hij hne ↦
        (exteriorPower.ιMulti K m).map_eq_zero_of_eq
          (fun l ↦ (1 : K) ⊗ₜ[ℚ] v l) (congrArg (TensorProduct.mk ℚ K U 1) hij) hne }

theorem extBaseChangeMap_def (K : Type*) [Field K] [Algebra ℚ K]
    (U : Type*) [AddCommGroup U] [Module ℚ U] (m : ℕ) :
    extBaseChangeMap K U m =
      exteriorPower.alternatingMapLinearEquiv
        { ((exteriorPower.ιMulti K m (M := K ⊗[ℚ] U)).toMultilinearMap.restrictScalars
            ℚ).compLinearMap (fun _ ↦ TensorProduct.mk ℚ K U 1) with
          map_eq_zero_of_eq' := fun v _ _ hij hne ↦
            (exteriorPower.ιMulti K m).map_eq_zero_of_eq
              (fun l ↦ (1 : K) ⊗ₜ[ℚ] v l) (congrArg (TensorProduct.mk ℚ K U 1) hij) hne } := by
  rfl

end ExtBaseChange

section HodgeWeil

variable {K U : Type*} [Field K] [Algebra ℚ K] [AddCommGroup U] [Module ℚ U]

@[simp, grind =] theorem extBaseChangeMap_ιMulti (m : ℕ) (v : Fin m → U) :
    extBaseChangeMap K U m (exteriorPower.ιMulti ℚ m v) =
      exteriorPower.ιMulti K m (fun i ↦ (1 : K) ⊗ₜ[ℚ] v i) := by
  rw [extBaseChangeMap_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The rational **Hodge–Weil subspace** `HW ⊆ ⋀[ℚ]^(2 * n) U`, consisting of rational `2n`-forms
whose base change to `K` lies in `hodgeWeilSubspaceK η α n`. -/
def hodgeWeilSubspaceQ (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (n : ℕ) :
    Submodule ℚ (⋀[ℚ]^(2 * n) U) :=
  ((hodgeWeilSubspaceK η α n).restrictScalars ℚ).comap (extBaseChangeMap K U (2 * n))

theorem hodgeWeilSubspaceQ_def (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (n : ℕ) :
    hodgeWeilSubspaceQ η α n =
      ((hodgeWeilSubspaceK η α n).restrictScalars ℚ).comap (extBaseChangeMap K U (2 * n)) := by
  rfl

@[simp, grind =] theorem mem_hodgeWeilSubspaceQ_iff {η : K →ₐ[ℚ] Module.End ℚ U} {α : K}
    {n : ℕ} {ω : ⋀[ℚ]^(2 * n) U} :
    ω ∈ hodgeWeilSubspaceQ η α n ↔ extBaseChangeMap K U (2 * n) ω ∈ hodgeWeilSubspaceK η α n := by
  rfl

private def ratProjRe {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) : K →ₗ[ℚ] ℚ where
  toFun k := (hgen.exists_rat_decomp k).choose
  map_add' k₁ k₂ := by
    obtain ⟨b₁, h₁⟩ := (hgen.exists_rat_decomp k₁).choose_spec
    obtain ⟨b₂, h₂⟩ := (hgen.exists_rat_decomp k₂).choose_spec
    obtain ⟨b₃, h₃⟩ := (hgen.exists_rat_decomp (k₁ + k₂)).choose_spec
    have heq : algebraMap ℚ K ((hgen.exists_rat_decomp (k₁ + k₂)).choose -
        ((hgen.exists_rat_decomp k₁).choose + (hgen.exists_rat_decomp k₂).choose)) +
        algebraMap ℚ K (b₃ - (b₁ + b₂)) * α = 0 := by
      simp only [map_sub, map_add]
      linear_combination -h₃ + h₁ + h₂
    linarith [(hgen.rat_linear_indep heq).1]
  map_smul' q k := by
    obtain ⟨b₁, h₁⟩ := (hgen.exists_rat_decomp k).choose_spec
    obtain ⟨b₂, h₂⟩ := (hgen.exists_rat_decomp (q • k)).choose_spec
    have heq : algebraMap ℚ K ((hgen.exists_rat_decomp (q • k)).choose -
        q * (hgen.exists_rat_decomp k).choose) +
        algebraMap ℚ K (b₂ - q * b₁) * α = 0 := by
      simp only [map_sub, map_mul]
      conv_lhs at h₂ => rw [Algebra.smul_def]
      linear_combination -h₂ + algebraMap ℚ K q * h₁
    simpa [smul_eq_mul] using sub_eq_zero.mp (hgen.rat_linear_indep heq).1

private lemma ratProjRe_spec {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (a b : ℚ) :
    ratProjRe hgen (algebraMap ℚ K a + algebraMap ℚ K b * α) = a := by
  obtain ⟨b', h'⟩ := (hgen.exists_rat_decomp (algebraMap ℚ K a + algebraMap ℚ K b * α)).choose_spec
  have heq : algebraMap ℚ K ((hgen.exists_rat_decomp
      (algebraMap ℚ K a + algebraMap ℚ K b * α)).choose - a) +
      algebraMap ℚ K (b' - b) * α = 0 := by
    simp only [map_sub]
    linear_combination -h'
  exact sub_eq_zero.mp (hgen.rat_linear_indep heq).1

private lemma ratProjRe_one {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) : ratProjRe hgen 1 = 1 := by
  simpa using ratProjRe_spec hgen 1 0

private lemma ratProjRe_gen {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) : ratProjRe hgen α = 0 := by
  simpa using ratProjRe_spec hgen 0 1

private def ratProjIm {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) : K →ₗ[ℚ] ℚ where
  toFun k := (hgen.exists_rat_decomp k).choose_spec.choose
  map_add' k₁ k₂ := by
    have h₁ := (hgen.exists_rat_decomp k₁).choose_spec.choose_spec
    have h₂ := (hgen.exists_rat_decomp k₂).choose_spec.choose_spec
    have h₃ := (hgen.exists_rat_decomp (k₁ + k₂)).choose_spec.choose_spec
    have heq : algebraMap ℚ K ((hgen.exists_rat_decomp (k₁ + k₂)).choose -
        ((hgen.exists_rat_decomp k₁).choose + (hgen.exists_rat_decomp k₂).choose)) +
        algebraMap ℚ K ((hgen.exists_rat_decomp (k₁ + k₂)).choose_spec.choose -
          ((hgen.exists_rat_decomp k₁).choose_spec.choose +
            (hgen.exists_rat_decomp k₂).choose_spec.choose)) * α = 0 := by
      simp only [map_sub, map_add]
      linear_combination -h₃ + h₁ + h₂
    linarith [(hgen.rat_linear_indep heq).2]
  map_smul' q k := by
    have h₁ := (hgen.exists_rat_decomp k).choose_spec.choose_spec
    have h₂ := (hgen.exists_rat_decomp (q • k)).choose_spec.choose_spec
    have heq : algebraMap ℚ K ((hgen.exists_rat_decomp (q • k)).choose -
        q * (hgen.exists_rat_decomp k).choose) +
        algebraMap ℚ K ((hgen.exists_rat_decomp (q • k)).choose_spec.choose -
          q * (hgen.exists_rat_decomp k).choose_spec.choose) * α = 0 := by
      simp only [map_sub, map_mul]
      conv_lhs at h₂ => rw [Algebra.smul_def]
      linear_combination -h₂ + algebraMap ℚ K q * h₁
    simpa [smul_eq_mul] using sub_eq_zero.mp (hgen.rat_linear_indep heq).2

private lemma ratProjIm_spec {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (a b : ℚ) :
    ratProjIm hgen (algebraMap ℚ K a + algebraMap ℚ K b * α) = b := by
  have h' := (hgen.exists_rat_decomp
    (algebraMap ℚ K a + algebraMap ℚ K b * α)).choose_spec.choose_spec
  have heq : algebraMap ℚ K ((hgen.exists_rat_decomp
      (algebraMap ℚ K a + algebraMap ℚ K b * α)).choose - a) +
      algebraMap ℚ K ((hgen.exists_rat_decomp
        (algebraMap ℚ K a + algebraMap ℚ K b * α)).choose_spec.choose - b) * α = 0 := by
    simp only [map_sub]
    linear_combination -h'
  exact sub_eq_zero.mp (hgen.rat_linear_indep heq).2

private lemma ratProjIm_one {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) : ratProjIm hgen 1 = 0 := by
  simpa using ratProjIm_spec hgen 1 0

private lemma ratProjIm_gen {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) : ratProjIm hgen α = 1 := by
  simpa using ratProjIm_spec hgen 0 1

private lemma tensor_fixed_iff_exists_one_tmul {M : Type*} [AddCommGroup M] [Module ℚ M]
    {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K} (hgen : IsImaginaryQuadraticGen d σ α) (x : K ⊗[ℚ] M) :
    tensorConj σ M x = x ↔ ∃ m : M, (1 : K) ⊗ₜ[ℚ] m = x := by
  let p₁ : (K ⊗[ℚ] M) →ₗ[ℚ] M := (TensorProduct.lid ℚ M).toLinearMap ∘ₗ (ratProjRe hgen).rTensor M
  let p₂ : (K ⊗[ℚ] M) →ₗ[ℚ] M := (TensorProduct.lid ℚ M).toLinearMap ∘ₗ (ratProjIm hgen).rTensor M
  have hdecomp : ∀ z : K ⊗[ℚ] M, z = (1 : K) ⊗ₜ[ℚ] (p₁ z) + α ⊗ₜ[ℚ] (p₂ z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k m =>
      obtain ⟨a, b, rfl⟩ := hgen.exists_rat_decomp k
      have hp1 : p₁ ((algebraMap ℚ K a + algebraMap ℚ K b * α) ⊗ₜ[ℚ] m) = a • m := by
        dsimp [p₁]
        rw [ratProjRe_spec hgen a b]
      have hp2 : p₂ ((algebraMap ℚ K a + algebraMap ℚ K b * α) ⊗ₜ[ℚ] m) = b • m := by
        dsimp [p₂]
        rw [ratProjIm_spec hgen a b]
      rw [hp1, hp2, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      simp [Algebra.smul_def]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, TensorProduct.tmul_add]
      conv_lhs => rw [h₁, h₂]
      abel
  have hp2_alpha : ∀ m : M, p₂ (α ⊗ₜ[ℚ] m) = m := fun m ↦ by
    dsimp [p₂]
    rw [ratProjIm_gen hgen, one_smul]
  constructor
  · intro hx
    have h1 := hdecomp x
    have hconj : tensorConj σ M x = (1 : K) ⊗ₜ[ℚ] (p₁ x) - α ⊗ₜ[ℚ] (p₂ x) := by
      conv_lhs => rw [h1]
      simp [map_add, hgen.map_gen, TensorProduct.neg_tmul, sub_eq_add_neg]
    have hdiff : (2 : ℚ) • (α ⊗ₜ[ℚ] p₂ x) = 0 := by
      have h0 : x - tensorConj σ M x = 0 := by rw [hx, sub_self]
      rw [hconj] at h0
      conv_lhs at h0 => arg 1; rw [h1]
      have h2 : ((1 : K) ⊗ₜ[ℚ] p₁ x + α ⊗ₜ[ℚ] p₂ x) -
          ((1 : K) ⊗ₜ[ℚ] p₁ x - α ⊗ₜ[ℚ] p₂ x) = (2 : ℚ) • (α ⊗ₜ[ℚ] p₂ x) := by
        rw [two_smul]; abel
      rwa [h2] at h0
    have hα0 : α ⊗ₜ[ℚ] p₂ x = 0 := (smul_eq_zero.mp hdiff).resolve_left two_ne_zero
    have hp20 : p₂ x = 0 := by
      have := congrArg p₂ hα0
      rwa [hp2_alpha, map_zero] at this
    exact ⟨p₁ x, by conv_rhs => rw [h1]; rw [hp20, TensorProduct.tmul_zero, add_zero]⟩
  · rintro ⟨m, rfl⟩
    simp

private lemma finrank_descent_of_tensorConj_stable {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (S : Submodule K (K ⊗[ℚ] M))
    (hS : ∀ x ∈ S, tensorConj σ M x ∈ S) :
    Module.finrank ℚ ((S.restrictScalars ℚ).comap (TensorProduct.mk ℚ K M 1)) =
      Module.finrank K S := by
  let SQ : Submodule ℚ M := (S.restrictScalars ℚ).comap (TensorProduct.mk ℚ K M 1)
  let f : SQ →ₗ[ℚ] S :=
    { toFun := fun s ↦ ⟨(1 : K) ⊗ₜ[ℚ] s.1, s.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' := fun q s ↦ Subtype.ext (by
        change (1 : K) ⊗ₜ[ℚ] (q • s.1) = q • ((1 : K) ⊗ₜ[ℚ] s.1)
        rw [TensorProduct.tmul_smul]) }
  let ψ : (K ⊗[ℚ] SQ) →ₗ[K] S := LinearMap.liftBaseChange K f
  have hψ_tmul : ∀ (k : K) (s : SQ), (ψ (k ⊗ₜ[ℚ] s) : K ⊗[ℚ] M) = k ⊗ₜ[ℚ] s.1 := fun k s ↦ by
    simp [ψ, f, TensorProduct.smul_tmul']
  have hsurj : Function.Surjective ψ := by
    intro ⟨x, hx⟩
    have h2 : (2 : K) ≠ 0 := fun h0 ↦ by
      have hq : (2 : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using h0)
      norm_num at hq
    have h2α : (2 : K) * α ≠ 0 := mul_ne_zero h2 hgen.gen_ne_zero
    let x₁ : K ⊗[ℚ] M := (2 : K)⁻¹ • (x + tensorConj σ M x)
    let x₂ : K ⊗[ℚ] M := (2 * α)⁻¹ • (x - tensorConj σ M x)
    have hx₁S : x₁ ∈ S := S.smul_mem _ (S.add_mem hx (hS x hx))
    have hx₂S : x₂ ∈ S := S.smul_mem _ (S.sub_mem hx (hS x hx))
    have hfix₁ : tensorConj σ M x₁ = x₁ := by
      simp only [x₁, tensorConj_smul, map_inv₀, map_ofNat, map_add, tensorConj_involutive hgen,
        add_comm]
    have hfix₂ : tensorConj σ M x₂ = x₂ := by
      simp only [x₂, tensorConj_smul, map_inv₀, map_mul, map_ofNat, hgen.map_gen, map_sub,
        tensorConj_involutive hgen]
      rw [mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]
    obtain ⟨m₁, hm₁⟩ := (tensor_fixed_iff_exists_one_tmul hgen x₁).mp hfix₁
    obtain ⟨m₂, hm₂⟩ := (tensor_fixed_iff_exists_one_tmul hgen x₂).mp hfix₂
    have hm₁Q : m₁ ∈ SQ := by
      change (1 : K) ⊗ₜ[ℚ] m₁ ∈ S
      rw [hm₁]
      exact hx₁S
    have hm₂Q : m₂ ∈ SQ := by
      change (1 : K) ⊗ₜ[ℚ] m₂ ∈ S
      rw [hm₂]
      exact hx₂S
    refine ⟨(1 : K) ⊗ₜ[ℚ] ⟨m₁, hm₁Q⟩ + α ⊗ₜ[ℚ] ⟨m₂, hm₂Q⟩, Subtype.ext ?_⟩
    have hα2 : α ⊗ₜ[ℚ] m₂ = α • x₂ := by
      rw [← hm₂, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [map_add, Submodule.coe_add, hψ_tmul, hψ_tmul]
    change (1 : K) ⊗ₜ[ℚ] m₁ + α ⊗ₜ[ℚ] m₂ = x
    rw [hm₁, hα2]
    dsimp only [x₁, x₂]
    rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul]
    have hc1 : α * (2 * α)⁻¹ = (2 : K)⁻¹ := by
      field_simp [h2, hgen.gen_ne_zero]
    have hhalf : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by field_simp [h2]; ring
    have hcancel : ((2 : K)⁻¹ • x + (2 : K)⁻¹ • tensorConj σ M x) +
        ((2 : K)⁻¹ • x - (2 : K)⁻¹ • tensorConj σ M x) = ((2 : K)⁻¹ + (2 : K)⁻¹) • x := by
      rw [add_smul]; abel
    rw [hc1, hcancel, hhalf, one_smul]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let p₁ : (K ⊗[ℚ] M) →ₗ[ℚ] M := (TensorProduct.lid ℚ M).toLinearMap ∘ₗ (ratProjRe hgen).rTensor M
    let p₂ : (K ⊗[ℚ] M) →ₗ[ℚ] M := (TensorProduct.lid ℚ M).toLinearMap ∘ₗ (ratProjIm hgen).rTensor M
    let q₁ : (K ⊗[ℚ] SQ) →ₗ[ℚ] SQ :=
      (TensorProduct.lid ℚ SQ).toLinearMap ∘ₗ (ratProjRe hgen).rTensor SQ
    let q₂ : (K ⊗[ℚ] SQ) →ₗ[ℚ] SQ :=
      (TensorProduct.lid ℚ SQ).toLinearMap ∘ₗ (ratProjIm hgen).rTensor SQ
    have hz_all : ∀ w : K ⊗[ℚ] SQ, w = (1 : K) ⊗ₜ[ℚ] (q₁ w) + α ⊗ₜ[ℚ] (q₂ w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul k s =>
        obtain ⟨a, b, rfl⟩ := hgen.exists_rat_decomp k
        have h1 : q₁ ((algebraMap ℚ K a + algebraMap ℚ K b * α) ⊗ₜ[ℚ] s) = a • s := by
          dsimp [q₁]
          rw [ratProjRe_spec hgen a b]
        have h2 : q₂ ((algebraMap ℚ K a + algebraMap ℚ K b * α) ⊗ₜ[ℚ] s) = b • s := by
          dsimp [q₂]
          rw [ratProjIm_spec hgen a b]
        rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
        simp [Algebra.smul_def]
      | add w₁ w₂ h₁ h₂ =>
        simp only [map_add, TensorProduct.tmul_add]
        conv_lhs => rw [h₁, h₂]
        abel
    have hz_decomp : z = (1 : K) ⊗ₜ[ℚ] (q₁ z) + α ⊗ₜ[ℚ] (q₂ z) := hz_all z
    have hval : (1 : K) ⊗ₜ[ℚ] (q₁ z).1 + α ⊗ₜ[ℚ] (q₂ z).1 = 0 := by
      have h0 : (ψ z : K ⊗[ℚ] M) = 0 := by rw [hz]; rfl
      rw [hz_decomp, map_add, Submodule.coe_add, hψ_tmul, hψ_tmul] at h0
      exact h0
    have hp1_1 : p₁ ((1 : K) ⊗ₜ[ℚ] (q₁ z).1) = (q₁ z).1 := by
      dsimp [p₁]
      rw [ratProjRe_one hgen, one_smul]
    have hp1_α : p₁ (α ⊗ₜ[ℚ] (q₂ z).1) = 0 := by
      dsimp [p₁]
      rw [ratProjRe_gen hgen, zero_smul]
    have hp2_1 : p₂ ((1 : K) ⊗ₜ[ℚ] (q₁ z).1) = 0 := by
      dsimp [p₂]
      rw [ratProjIm_one hgen, zero_smul]
    have hp2_α : p₂ (α ⊗ₜ[ℚ] (q₂ z).1) = (q₂ z).1 := by
      dsimp [p₂]
      rw [ratProjIm_gen hgen, one_smul]
    have hq10 : (q₁ z).1 = 0 := by
      have h := congrArg p₁ hval
      rw [map_add, map_zero, hp1_1, hp1_α, add_zero] at h
      exact h
    have hq20 : (q₂ z).1 = 0 := by
      have h := congrArg p₂ hval
      rw [map_add, map_zero, hp2_1, hp2_α, zero_add] at h
      exact h
    have hq1z : q₁ z = 0 := Subtype.ext hq10
    have hq2z : q₂ z = 0 := Subtype.ext hq20
    rw [hz_decomp, hq1z, hq2z, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  let e : (K ⊗[ℚ] SQ) ≃ₗ[K] S := LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  have hb := (Module.finBasis ℚ SQ).baseChange K
  rw [← e.finrank_eq, Module.finrank_eq_card_basis hb, Fintype.card_fin]

private lemma extBaseChange_lift_bijective [FiniteDimensional ℚ U] (m : ℕ) :
    Function.Bijective (LinearMap.liftBaseChange K (extBaseChangeMap K U m)) := by
  let b : Module.Basis (Fin (Module.finrank ℚ U)) ℚ U := Module.finBasis ℚ U
  let bL := (b.exteriorPower m).baseChange K
  let bR := (b.baseChange K).exteriorPower m
  have hmap : ∀ s : Set.powersetCard (Fin (Module.finrank ℚ U)) m,
      LinearMap.liftBaseChange K (extBaseChangeMap K U m) (bL s) = bR s := fun s ↦ by
    simp only [bL, bR, Module.Basis.baseChange_apply, LinearMap.liftBaseChange_tmul, one_smul,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rw [extBaseChangeMap_ιMulti]
    exact congrArg (exteriorPower.ιMulti K m)
      (funext fun i ↦ (Module.Basis.baseChange_apply K b _).symm)
  let e : (K ⊗[ℚ] ⋀[ℚ]^m U) ≃ₗ[K] ⋀[K]^m (K ⊗[ℚ] U) := bL.equiv bR (Equiv.refl _)
  have heq : LinearMap.liftBaseChange K (extBaseChangeMap K U m) = e.toLinearMap := by
    apply bL.ext
    intro s
    simpa [e] using hmap s
  rw [heq]
  exact e.bijective

private lemma tensor_multilinear_ext {m : ℕ} {N : Type*} [AddCommGroup N] [Module ℚ N]
    (F G : (Fin m → K ⊗[ℚ] U) →ₘₗ[ℚ] N)
    (h : ∀ (k : Fin m → K) (u : Fin m → U),
      F (fun i ↦ k i ⊗ₜ[ℚ] u i) = G (fun i ↦ k i ⊗ₜ[ℚ] u i)) :
    F = G := by
  have hind : ∀ j : ℕ, j ≤ m → ∀ v : Fin m → K ⊗[ℚ] U,
      (∀ i : Fin m, j ≤ i.1 → ∃ k u, v i = k ⊗ₜ[ℚ] u) → F v = G v := by
    intro j
    induction j with
    | zero =>
      intro _ v hv
      choose k u hku using fun i : Fin m ↦ hv i (Nat.zero_le i.1)
      have hv' : v = fun i ↦ k i ⊗ₜ[ℚ] u i := funext hku
      rw [hv']
      exact h k u
    | succ j ih =>
      intro hj v hv
      let idx : Fin m := ⟨j, by omega⟩
      have hupd : ∀ w : K ⊗[ℚ] U, F (Function.update v idx w) = G (Function.update v idx w) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul k u =>
          refine ih (by omega) (Function.update v idx (k ⊗ₜ[ℚ] u)) fun i hi ↦ ?_
          by_cases hEq : i = idx
          · subst hEq; exact ⟨k, u, by simp⟩
          · have hi' : j + 1 ≤ i.1 := by
              have hne : i.1 ≠ j := fun h0 ↦ hEq (Fin.ext h0)
              omega
            simpa [Function.update_of_ne hEq] using hv i hi'
        | add w₁ w₂ hw₁ hw₂ =>
          rw [F.map_update_add, G.map_update_add, hw₁, hw₂]
      simpa using hupd (v idx)
  ext v
  exact hind m le_rfl v fun i hi ↦ absurd hi (by omega)

/-- **Galois descent of the Hodge–Weil subspace**: when `dim_K W = 2 * n` and `1 ≤ n`, the
rational Hodge–Weil subspace `hodgeWeilSubspaceQ η α n ⊆ ⋀[ℚ]^(2 * n) U` has `ℚ`-dimension `2`. -/
theorem finrank_hodgeWeilSubspaceQ {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    {n : ℕ} (hn : 1 ≤ n) [FiniteDimensional ℚ U]
    (hW : Module.finrank K (weilEigenspacePlus η α) = 2 * n) :
    Module.finrank ℚ (hodgeWeilSubspaceQ η α n) = 2 := by
  let Φ : (K ⊗[ℚ] ⋀[ℚ]^(2 * n) U) ≃ₗ[K] ⋀[K]^(2 * n) (K ⊗[ℚ] U) :=
    LinearEquiv.ofBijective (LinearMap.liftBaseChange K (extBaseChangeMap K U (2 * n)))
      (extBaseChange_lift_bijective (2 * n))
  have hΦ_tmul : ∀ (k : K) (ω : ⋀[ℚ]^(2 * n) U),
      Φ (k ⊗ₜ[ℚ] ω) = k • extBaseChangeMap K U (2 * n) ω := fun k ω ↦ by
    change LinearMap.liftBaseChange K (extBaseChangeMap K U (2 * n)) (k ⊗ₜ[ℚ] ω) = _
    simp
  let extConj : ⋀[K]^(2 * n) (K ⊗[ℚ] U) →ₗ[ℚ] ⋀[K]^(2 * n) (K ⊗[ℚ] U) :=
    (Φ.toLinearMap.restrictScalars ℚ) ∘ₗ (tensorConj σ (⋀[ℚ]^(2 * n) U)).toLinearMap ∘ₗ
      (Φ.symm.toLinearMap.restrictScalars ℚ)
  have hextConj_smul : ∀ (k : K) (z : ⋀[K]^(2 * n) (K ⊗[ℚ] U)),
      extConj (k • z) = σ k • extConj z := fun k z ↦ by
    change Φ (tensorConj σ _ (Φ.symm (k • z))) = σ k • Φ (tensorConj σ _ (Φ.symm z))
    rw [map_smul, tensorConj_smul, map_smul]
  have hextConj_base : ∀ ω : ⋀[ℚ]^(2 * n) U,
      extConj (extBaseChangeMap K U (2 * n) ω) = extBaseChangeMap K U (2 * n) ω := fun ω ↦ by
    have h1 : Φ ((1 : K) ⊗ₜ[ℚ] ω) = extBaseChangeMap K U (2 * n) ω := by
      rw [hΦ_tmul, one_smul]
    change Φ (tensorConj σ _ (Φ.symm (extBaseChangeMap K U (2 * n) ω))) = _
    rw [← h1, Φ.symm_apply_apply, tensorConj_tmul, map_one]
  have hextConj_ιMulti : ∀ v : Fin (2 * n) → K ⊗[ℚ] U,
      extConj (exteriorPower.ιMulti K (2 * n) v) =
        exteriorPower.ιMulti K (2 * n) (tensorConj σ U ∘ v) := by
    let F : (Fin (2 * n) → K ⊗[ℚ] U) →ₘₗ[ℚ] ⋀[K]^(2 * n) (K ⊗[ℚ] U) :=
      extConj.compMultilinearMap
        ((exteriorPower.ιMulti K (2 * n)).toMultilinearMap.restrictScalars ℚ)
    let G : (Fin (2 * n) → K ⊗[ℚ] U) →ₘₗ[ℚ] ⋀[K]^(2 * n) (K ⊗[ℚ] U) :=
      ((exteriorPower.ιMulti K (2 * n)).toMultilinearMap.restrictScalars ℚ).compLinearMap
        (fun _ ↦ (tensorConj σ U).toLinearMap)
    have hFG : F = G := by
      refine tensor_multilinear_ext F G fun k u ↦ ?_
      have hk1 : (fun i ↦ k i ⊗ₜ[ℚ] u i) = (fun i ↦ k i • ((1 : K) ⊗ₜ[ℚ] u i)) :=
        funext fun i ↦ by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hk2 : (tensorConj σ U ∘ fun i ↦ k i ⊗ₜ[ℚ] u i) =
          (fun i ↦ σ (k i) • ((1 : K) ⊗ₜ[ℚ] u i)) :=
        funext fun i ↦ by simp [TensorProduct.smul_tmul']
      change extConj (exteriorPower.ιMulti K (2 * n) (fun i ↦ k i ⊗ₜ[ℚ] u i)) =
        exteriorPower.ιMulti K (2 * n) (tensorConj σ U ∘ fun i ↦ k i ⊗ₜ[ℚ] u i)
      conv_lhs => rw [hk1]
      conv_rhs => rw [hk2]
      rw [AlternatingMap.map_smul_univ, AlternatingMap.map_smul_univ, hextConj_smul,
        map_prod, ← extBaseChangeMap_ιMulti, hextConj_base, extBaseChangeMap_ιMulti]
    intro v
    exact MultilinearMap.congr_fun hFG v
  have hstable : ∀ z ∈ hodgeWeilSubspaceK η α n, extConj z ∈ hodgeWeilSubspaceK η α n := by
    intro z hz
    rw [hodgeWeilSubspaceK_def, Submodule.mem_sup] at hz
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
    rw [map_add, hodgeWeilSubspaceK_def]
    have hmap_sub : ∀ {A B : Submodule K (K ⊗[ℚ] U)},
        (∀ x ∈ A, tensorConj σ U x ∈ B) →
        ∀ y ∈ LinearMap.range (exteriorPower.map (2 * n) A.subtype),
          extConj y ∈ LinearMap.range (exteriorPower.map (2 * n) B.subtype) := by
      intro A B hAB y hy
      obtain ⟨w, rfl⟩ := hy
      have hw : w ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K (2 * n) (M := A))) := by
        rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
      refine Submodule.span_induction (p := fun w _ ↦
          extConj (exteriorPower.map (2 * n) A.subtype w) ∈
            LinearMap.range (exteriorPower.map (2 * n) B.subtype))
        (fun w hw ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by
          simpa [map_add] using Submodule.add_mem _ ha hb)
        (fun k _ _ ha ↦ by
          rw [map_smul, hextConj_smul]; exact Submodule.smul_mem _ _ ha) hw
      obtain ⟨v, rfl⟩ := hw
      rw [exteriorPower.map_apply_ιMulti, hextConj_ιMulti]
      refine ⟨exteriorPower.ιMulti K (2 * n) (fun i ↦ ⟨tensorConj σ U (v i).1, hAB _ (v i).2⟩), ?_⟩
      rw [exteriorPower.map_apply_ιMulti]
      simp only [Submodule.coe_subtype]
      rfl
    have hz₁' : extConj z₁ ∈
        LinearMap.range (exteriorPower.map (2 * n) (weilEigenspaceMinus η α).subtype) :=
      hmap_sub (fun x hx ↦ (tensorConj_mem_weilEigenspaceMinus_iff hgen η x).mpr hx) z₁ hz₁
    have hz₂' : extConj z₂ ∈
        LinearMap.range (exteriorPower.map (2 * n) (weilEigenspacePlus η α).subtype) :=
      hmap_sub (fun x hx ↦ (tensorConj_mem_weilEigenspacePlus_iff hgen η x).mpr hx) z₂ hz₂
    exact Submodule.add_mem_sup hz₂' hz₁' |> fun h ↦ by rwa [add_comm] at h
  let S : Submodule K (K ⊗[ℚ] ⋀[ℚ]^(2 * n) U) := (hodgeWeilSubspaceK η α n).comap Φ.toLinearMap
  have hS_stable : ∀ x ∈ S, tensorConj σ (⋀[ℚ]^(2 * n) U) x ∈ S := fun x hx ↦ by
    change Φ (tensorConj σ (⋀[ℚ]^(2 * n) U) x) ∈ hodgeWeilSubspaceK η α n
    have hΦx : Φ x ∈ hodgeWeilSubspaceK η α n := hx
    simpa [extConj] using hstable (Φ x) hΦx
  have hcomap : hodgeWeilSubspaceQ η α n =
      (S.restrictScalars ℚ).comap (TensorProduct.mk ℚ K (⋀[ℚ]^(2 * n) U) 1) := by
    ext ω
    simp [hodgeWeilSubspaceQ, S, hΦ_tmul]
  have hS_finrank : Module.finrank K S = 2 := by
    let eS : S ≃ₗ[K] hodgeWeilSubspaceK η α n :=
      { toFun := fun x ↦ ⟨Φ x.1, x.2⟩
        invFun := fun y ↦ ⟨Φ.symm y.1,
          show Φ (Φ.symm y.1) ∈ hodgeWeilSubspaceK η α n by rw [Φ.apply_symm_apply]; exact y.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add Φ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul Φ _ _)
        left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1) }
    rw [eS.finrank_eq]
    exact finrank_hodgeWeilSubspaceK hgen η hn hW
  rw [hcomap, finrank_descent_of_tensorConj_stable hgen S hS_stable, hS_finrank]

end HodgeWeil

end
end PaperLib.AlgebraicGeometry
