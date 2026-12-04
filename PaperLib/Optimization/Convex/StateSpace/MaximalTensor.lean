module

public import PaperLib.Optimization.Convex.StateSpace.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Maximal Tensor Products, Duality, Tensor Powers, and Reordering Isomorphisms

Foundational theory for maximal tensor products of compact convex state spaces:
1. Canonical dual pairings `piTensorDualPairing` and `binaryTensorDualPairing`.
2. Maximal tensor products `maxTensorPi` and `maxTensor`, product evaluation states
   `tprodEvalState` and `tmulEvalState`, nonemptiness, convexity, compactness (`maxTensorPiSpace`,
   `maxTensorSpace`), and canonical duality (`restrictMaxTensorPiEquiv`,
   `restrictMaxTensorPiEquiv_mem_posEffectCone_iff`).
3. $n$-fold maximal tensor powers `maxTensorPow` and `maxTensorPowSpace`.
4. Multipartite and bipartite reordering linear equivalences `multipartiteReorderEquiv` and
   `bipartiteReorderEquiv`.

## Main definitions

* `PaperLib.Optimization.StateSpace.piTensorDualPairing` and
  `PaperLib.Optimization.StateSpace.binaryTensorDualPairing`: canonical dual pairings on tensor
  products of strong duals and affine function spaces.
* `PaperLib.Optimization.StateSpace.maxTensorPi`, `PaperLib.Optimization.StateSpace.maxTensor`,
  `PaperLib.Optimization.StateSpace.tprodEvalState`,
  `PaperLib.Optimization.StateSpace.tmulEvalState`,
  `PaperLib.Optimization.StateSpace.maxTensorPiSpace`, and
  `PaperLib.Optimization.StateSpace.maxTensorSpace`: multipartite and binary maximal tensor
  products and product evaluation states.
* `PaperLib.Optimization.StateSpace.restrictMaxTensorPiEquiv` and
  `PaperLib.Optimization.StateSpace.maxTensorPiDualEquiv`: canonical affine-functional and dual
  identifications for maximal tensor products.
* `PaperLib.Optimization.StateSpace.maxTensorPow` and
  `PaperLib.Optimization.StateSpace.maxTensorPowSpace`: $n$-fold maximal tensor powers.
* `PaperLib.Optimization.StateSpace.multipartiteReorderEquiv` and
  `PaperLib.Optimization.StateSpace.bipartiteReorderEquiv`: multipartite and bipartite reordering
  linear equivalences.

## Main results

* `PaperLib.Optimization.StateSpace.isCompact_maxTensorPi`,
  `PaperLib.Optimization.StateSpace.isCompact_maxTensor`, and
  `PaperLib.Optimization.StateSpace.isCompact_maxTensorPow`: compactness of maximal tensor
  products and tensor powers in finite-dimensional Hausdorff ambient spaces.
* `PaperLib.Optimization.StateSpace.restrictMaxTensorPiEquiv_mem_posEffectCone_iff`:
  characterization of the positive effect cone of a maximal tensor product as the conic hull of
  product positive effects.
* `PaperLib.Optimization.StateSpace.multipartiteReorderEquiv_mem_maxTensorPow_iff`:
  characterization of membership in `maxTensorPow (maxTensorPiSpace K) n` under multipartite
  reordering.

## References

* E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Vol. 57, Springer, 1971. DOI: `10.1007/978-3-642-65009-3`.
* R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Lecture Notes in Mathematics, Vol. 1757,
  Springer, 2001. DOI: `10.1007/b76887`.
* I. Namioka and R. R. Phelps, *Tensor products of compact convex sets*, Pacific J. Math. **31**
  (1969), 469–480. DOI: `10.2140/pjm.1969.31.469`.
* J. Barrett and M. Leifer, *The de Finetti theorem for test spaces*, New J. Phys. **11** (2009),
  033024. DOI: `10.1088/1367-2630/11/3/033024`.
-/

public section

namespace PaperLib.Optimization.StateSpace

open scoped TensorProduct

/-! ### Canonical dual pairings -/

section DualPairings

variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]

/-- Canonical bilinear pairing between `⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))` and
`⨂[ℝ] (i : Fin m), AffineFun (K i)`. -/
@[expose] noncomputable def piTensorDualPairing (K : ∀ i : Fin m, StateSpace (X i)) :
    (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) →ₗ[ℝ]
      (⨂[ℝ] (i : Fin m), AffineFun (K i)) →ₗ[ℝ] ℝ :=
  (PiTensorProduct.dualDistrib).comp (PiTensorProduct.map fun _ ↦ ContinuousLinearMap.coeLM ℝ)

@[simp]
theorem piTensorDualPairing_tprod_tprod (K : ∀ i : Fin m, StateSpace (X i))
    (φ : ∀ i : Fin m, StrongDual ℝ (AffineFun (K i))) (f : ∀ i : Fin m, AffineFun (K i)) :
    piTensorDualPairing K (⨂ₜ[ℝ] i, φ i) (⨂ₜ[ℝ] i, f i) = ∏ i : Fin m, φ i (f i) := by
  simp [piTensorDualPairing]

/-- Canonical bilinear pairing between
`(StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))` and
`(AffineFun K_A) ⊗[ℝ] (AffineFun K_B)`. -/
@[expose] noncomputable def binaryTensorDualPairing (K_A : StateSpace X_A) (K_B : StateSpace X_B) :
    ((StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))) →ₗ[ℝ]
      ((AffineFun K_A) ⊗[ℝ] (AffineFun K_B)) →ₗ[ℝ] ℝ :=
  (TensorProduct.dualDistrib ℝ (AffineFun K_A) (AffineFun K_B)).comp
    (TensorProduct.map (ContinuousLinearMap.coeLM ℝ) (ContinuousLinearMap.coeLM ℝ))

@[simp]
theorem binaryTensorDualPairing_tmul_tmul (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    (φ : StrongDual ℝ (AffineFun K_A)) (ψ : StrongDual ℝ (AffineFun K_B))
    (f : AffineFun K_A) (g : AffineFun K_B) :
    binaryTensorDualPairing K_A K_B (φ ⊗ₜ[ℝ] ψ) (f ⊗ₜ[ℝ] g) = φ f * ψ g := by
  simp [binaryTensorDualPairing]

/-- Continuous dual of a finite-dimensional real normed space equals its algebraic dual. -/
@[expose] noncomputable def strongDualLinearEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : StrongDual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E :=
  LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℝ)
    ⟨ContinuousLinearMap.coe_injective,
      fun l ↦ ⟨⟨l, l.continuous_of_finiteDimensional⟩, rfl⟩⟩

/-- Linear equivalence identifying tensor products of strong duals with the algebraic dual of the
tensor product of affine function spaces. -/
@[expose] noncomputable def piTensorDualLinearEquiv
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i)) :
    (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) ≃ₗ[ℝ]
      Module.Dual ℝ (⨂[ℝ] (i : Fin m), AffineFun (K i)) :=
  have _ : ∀ i : Fin m, Module.Free ℝ (AffineFun (K i)) :=
    fun i ↦ Module.Free.of_divisionRing ℝ (AffineFun (K i))
  (PiTensorProduct.congr fun i ↦ strongDualLinearEquiv (AffineFun (K i))).trans
    PiTensorProduct.dualDistribEquiv

private lemma piTensorDualLinearEquiv_apply
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i))
    (z : ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) :
    piTensorDualLinearEquiv K z = piTensorDualPairing K z := by
  refine LinearMap.ext fun f ↦ ?_
  refine z.induction_on (fun c φ ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy])
  refine f.induction_on (fun r g ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  congr 2

private lemma piTensorDualPairing_flip_surjective
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i)) :
    Function.Surjective (piTensorDualPairing K).flip := by
  intro L
  let b : ∀ i : Fin m, Module.Basis (Fin (Module.finrank ℝ (AffineFun (K i)))) ℝ
      (AffineFun (K i)) := fun i ↦ Module.finBasis ℝ (AffineFun (K i))
  let B := Basis.piTensorProduct b
  let e := piTensorDualLinearEquiv K
  let h : ⨂[ℝ] (i : Fin m), AffineFun (K i) := ∑ p, L (e.symm (B.dualBasis p)) • B p
  refine ⟨h, ?_⟩
  have hdual : ∀ q,
      (piTensorDualPairing K).flip h (e.symm (B.dualBasis q)) = L (e.symm (B.dualBasis q)) := by
    intro q
    simp only [h, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Finset.sum_eq_single q]
    · have h1 : (piTensorDualPairing K).flip (B q) (e.symm (B.dualBasis q)) = 1 := by
        rw [LinearMap.flip_apply, ← piTensorDualLinearEquiv_apply, LinearEquiv.apply_symm_apply,
          Module.Basis.dualBasis_apply_self]
        simp
      rw [h1, smul_eq_mul, mul_one]
    · intro p _ hpq
      have h0 : (piTensorDualPairing K).flip (B p) (e.symm (B.dualBasis q)) = 0 := by
        rw [LinearMap.flip_apply, ← piTensorDualLinearEquiv_apply, LinearEquiv.apply_symm_apply,
          Module.Basis.dualBasis_apply_self, ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      rw [h0, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ q) hmem
  have hbasis_eq : (piTensorDualPairing K).flip h ∘ₗ e.symm.toLinearMap =
      L ∘ₗ e.symm.toLinearMap :=
    B.dualBasis.ext fun q ↦ hdual q
  refine LinearMap.ext fun z ↦ ?_
  have hz := LinearMap.congr_fun hbasis_eq (e z)
  simpa using hz

end DualPairings

/-! ### Maximal tensor products and product states -/

section MaximalTensorDefs

variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]

/-- Multipartite maximal tensor product `⨂̂_{i=1}^m K_i` in
`⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))`. -/
@[expose] noncomputable def maxTensorPi (K : ∀ i : Fin m, StateSpace (X i)) :
    Set (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) :=
  {z | piTensorDualPairing K z (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)) = 1 ∧
    ∀ f : ∀ i : Fin m, AffineFun (K i), (∀ i, f i ∈ AffineFun.posEffectCone (K i)) →
      0 ≤ piTensorDualPairing K z (⨂ₜ[ℝ] i, f i)}

lemma maxTensorPi_def (K : ∀ i : Fin m, StateSpace (X i)) :
    maxTensorPi K =
      {z | piTensorDualPairing K z (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)) = 1 ∧
        ∀ f : ∀ i : Fin m, AffineFun (K i), (∀ i, f i ∈ AffineFun.posEffectCone (K i)) →
          0 ≤ piTensorDualPairing K z (⨂ₜ[ℝ] i, f i)} := rfl

@[grind =]
lemma mem_maxTensorPi_iff {K : ∀ i : Fin m, StateSpace (X i)}
    {z : ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))} :
    z ∈ maxTensorPi K ↔
      piTensorDualPairing K z (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)) = 1 ∧
        ∀ f : ∀ i : Fin m, AffineFun (K i), (∀ i, f i ∈ AffineFun.posEffectCone (K i)) →
          0 ≤ piTensorDualPairing K z (⨂ₜ[ℝ] i, f i) := .rfl

/-- Binary maximal tensor product `K_A ⊗̂ K_B` in
`(StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))`. -/
@[expose] noncomputable def maxTensor (K_A : StateSpace X_A) (K_B : StateSpace X_B) :
    Set ((StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))) :=
  {z | binaryTensorDualPairing K_A K_B z
      ((AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (AffineFun.unitEffect K_B)) = 1 ∧
    ∀ (f : AffineFun K_A) (g : AffineFun K_B),
      f ∈ AffineFun.posEffectCone K_A → g ∈ AffineFun.posEffectCone K_B →
        0 ≤ binaryTensorDualPairing K_A K_B z (f ⊗ₜ[ℝ] g)}

lemma maxTensor_def (K_A : StateSpace X_A) (K_B : StateSpace X_B) :
    maxTensor K_A K_B =
      {z | binaryTensorDualPairing K_A K_B z
          ((AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (AffineFun.unitEffect K_B)) = 1 ∧
        ∀ (f : AffineFun K_A) (g : AffineFun K_B),
          f ∈ AffineFun.posEffectCone K_A → g ∈ AffineFun.posEffectCone K_B →
            0 ≤ binaryTensorDualPairing K_A K_B z (f ⊗ₜ[ℝ] g)} := rfl

@[grind =]
lemma mem_maxTensor_iff {K_A : StateSpace X_A} {K_B : StateSpace X_B}
    {z : (StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))} :
    z ∈ maxTensor K_A K_B ↔
      binaryTensorDualPairing K_A K_B z
        ((AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (AffineFun.unitEffect K_B)) = 1 ∧
      ∀ (f : AffineFun K_A) (g : AffineFun K_B),
        f ∈ AffineFun.posEffectCone K_A → g ∈ AffineFun.posEffectCone K_B →
          0 ≤ binaryTensorDualPairing K_A K_B z (f ⊗ₜ[ℝ] g) := .rfl

/-- Multipartite product evaluation state `⨂_{i=1}^m ι_{K_i}(x_i)`. -/
@[expose] noncomputable def tprodEvalState (K : ∀ i : Fin m, StateSpace (X i))
    (x : ∀ i : Fin m, K i) :
    ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i)) :=
  ⨂ₜ[ℝ] i, evalState (K i) (x i)

lemma tprodEvalState_def (K : ∀ i : Fin m, StateSpace (X i)) (x : ∀ i : Fin m, K i) :
    tprodEvalState K x = ⨂ₜ[ℝ] i, evalState (K i) (x i) := rfl

@[simp]
theorem piTensorDualPairing_tprodEvalState_tprod (K : ∀ i : Fin m, StateSpace (X i))
    (x : ∀ i : Fin m, K i) (f : ∀ i : Fin m, AffineFun (K i)) :
    piTensorDualPairing K (tprodEvalState K x) (⨂ₜ[ℝ] i, f i) = ∏ i : Fin m, f i (x i) := by
  simp [tprodEvalState]

/-- Every product state `tprodEvalState K x` belongs to `maxTensorPi K`. -/
theorem tprodEvalState_mem_maxTensorPi (K : ∀ i : Fin m, StateSpace (X i))
    (x : ∀ i : Fin m, K i) : tprodEvalState K x ∈ maxTensorPi K :=
  ⟨by simp, fun f hf ↦ by
    rw [piTensorDualPairing_tprodEvalState_tprod]
    exact Finset.prod_nonneg fun i _ ↦ hf i (x i)⟩

/-- Binary product evaluation state `ι_{K_A}(a) ⊗ ι_{K_B}(b)`. -/
@[expose] noncomputable def tmulEvalState (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    (a : K_A) (b : K_B) : (StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B)) :=
  (evalState K_A a) ⊗ₜ[ℝ] (evalState K_B b)

lemma tmulEvalState_def (K_A : StateSpace X_A) (K_B : StateSpace X_B) (a : K_A) (b : K_B) :
    tmulEvalState K_A K_B a b = (evalState K_A a) ⊗ₜ[ℝ] (evalState K_B b) := rfl

@[simp]
theorem binaryTensorDualPairing_tmulEvalState_tmul (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    (a : K_A) (b : K_B) (f : AffineFun K_A) (g : AffineFun K_B) :
    binaryTensorDualPairing K_A K_B (tmulEvalState K_A K_B a b) (f ⊗ₜ[ℝ] g) = f a * g b := by
  simp [tmulEvalState]

/-- Every binary product state `tmulEvalState K_A K_B a b` belongs to `maxTensor K_A K_B`. -/
theorem tmulEvalState_mem_maxTensor (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    (a : K_A) (b : K_B) : tmulEvalState K_A K_B a b ∈ maxTensor K_A K_B :=
  ⟨by simp, fun f g hf hg ↦ by
    rw [binaryTensorDualPairing_tmulEvalState_tmul]; exact mul_nonneg (hf a) (hg b)⟩

/-- `maxTensorPi K` is nonempty. -/
theorem nonempty_maxTensorPi (K : ∀ i : Fin m, StateSpace (X i)) : (maxTensorPi K).Nonempty := by
  have hx : ∀ i : Fin m, (K i : Set (X i)).Nonempty := fun i ↦ (K i).nonempty
  choose x hx using hx
  exact ⟨tprodEvalState K fun i ↦ ⟨x i, hx i⟩, tprodEvalState_mem_maxTensorPi K _⟩

/-- `maxTensorPi K` is convex over `ℝ`. -/
theorem convex_maxTensorPi (K : ∀ i : Fin m, StateSpace (X i)) : Convex ℝ (maxTensorPi K) := by
  rintro z₁ ⟨h1_u, h1_p⟩ z₂ ⟨h2_u, h2_p⟩ a b ha hb hab
  refine ⟨?_, fun f hf ↦ ?_⟩
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h1_u, h2_u, mul_one, hab]
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h1_p f hf)) (mul_nonneg hb (h2_p f hf))

/-- `maxTensor K_A K_B` is nonempty. -/
theorem nonempty_maxTensor (K_A : StateSpace X_A) (K_B : StateSpace X_B) :
    (maxTensor K_A K_B).Nonempty := by
  obtain ⟨a, ha⟩ := K_A.nonempty; obtain ⟨b, hb⟩ := K_B.nonempty
  exact ⟨tmulEvalState K_A K_B ⟨a, ha⟩ ⟨b, hb⟩, tmulEvalState_mem_maxTensor K_A K_B _ _⟩

/-- `maxTensor K_A K_B` is convex over `ℝ`. -/
theorem convex_maxTensor (K_A : StateSpace X_A) (K_B : StateSpace X_B) :
    Convex ℝ (maxTensor K_A K_B) := by
  rintro z₁ ⟨h1_u, h1_p⟩ z₂ ⟨h2_u, h2_p⟩ a b ha hb hab
  refine ⟨?_, fun f g hf hg ↦ ?_⟩
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h1_u, h2_u, mul_one, hab]
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h1_p f g hf hg)) (mul_nonneg hb (h2_p f g hf hg))

end MaximalTensorDefs

/-! ### Compactness, duality, and cone characterization -/

section MaximalTensorCompact

private noncomputable def dualBasisStrongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) : Module.Basis ι ℝ (StrongDual ℝ E) :=
  b.dualBasis.map (strongDualLinearEquiv E).symm

private lemma dualBasisStrongDual_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (j k : ι) :
    dualBasisStrongDual b j (b k) = if j = k then 1 else 0 := by
  have h1 : dualBasisStrongDual b j (b k) = b.dualBasis j (b k) :=
    LinearMap.congr_fun
      (LinearEquiv.apply_symm_apply (strongDualLinearEquiv E) (b.dualBasis j)) (b k)
  rw [h1, Module.Basis.dualBasis_apply_self]
  simp [eq_comm]

private lemma isClosed_dualSlice {W α : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    [FiniteDimensional ℝ W] (L₀ : W →ₗ[ℝ] ℝ) (P : α → Prop) (L : α → W →ₗ[ℝ] ℝ) :
    IsClosed {z : W | L₀ z = 1 ∧ ∀ a, P a → 0 ≤ L a z} := by
  rw [show {z : W | L₀ z = 1 ∧ ∀ a, P a → 0 ≤ L a z} =
      {z | L₀ z = 1} ∩ ⋂ (a : α) (_ : P a), {z | 0 ≤ L a z} by ext; simp]
  exact (isClosed_eq L₀.continuous_of_finiteDimensional continuous_const).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (L a).continuous_of_finiteDimensional)

private lemma isClosed_ray_cone_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (h0 : (0 : E) ∉ C) :
    IsClosed {y : E | ∃ (t : ℝ), 0 ≤ t ∧ ∃ u ∈ C, y = t • u} := by
  rw [← isSeqClosed_iff_isClosed]
  intro y_seq y hy_mem hy_lim
  choose t ht u hu hy_eq using hy_mem
  obtain ⟨u₀, hu₀C, φ, hφ_mono, hu_lim⟩ := hC.tendsto_subseq hu
  have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr fun h ↦ h0 (h ▸ hu₀C)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_lim.norm (‖u₀‖ / 2) (half_pos hnorm_pos)
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp ((hy_lim.comp hφ_mono.tendsto_atTop).norm) 1 zero_lt_one
  let B : ℝ := 2 * (‖y‖ + 1) / ‖u₀‖
  have ht_bdd : ∀ k, N₁ + N₂ ≤ k → t (φ k) ∈ Set.Icc (0 : ℝ) B := fun k hk ↦ by
    refine ⟨ht (φ k), ?_⟩
    have hu_ge : ‖u₀‖ / 2 ≤ ‖u (φ k)‖ := by
      have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hN₁ k (Nat.le_of_add_right_le hk))
      dsimp only [Function.comp_apply] at h1
      linarith
    have hy_le : ‖y_seq (φ k)‖ ≤ ‖y‖ + 1 := by
      have h2 := abs_lt.mp (Real.dist_eq _ _ ▸ hN₂ k (Nat.le_of_add_left_le hk))
      dsimp only [Function.comp_apply] at h2
      linarith
    have hprod : t (φ k) * (‖u₀‖ / 2) ≤ ‖y‖ + 1 := by
      calc t (φ k) * (‖u₀‖ / 2) ≤ t (φ k) * ‖u (φ k)‖ :=
            mul_le_mul_of_nonneg_left hu_ge (ht (φ k))
        _ = ‖y_seq (φ k)‖ := by
            rw [hy_eq (φ k), norm_smul, Real.norm_of_nonneg (ht (φ k))]
        _ ≤ ‖y‖ + 1 := hy_le
    rw [le_div_iff₀ hnorm_pos]; linarith
  obtain ⟨t₀, ht₀, ψ, hψ_mono, ht_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ ht_bdd (k + (N₁ + N₂)) (Nat.le_add_left _ _))
  refine ⟨t₀, ht₀.1, u₀, hu₀C, tendsto_nhds_unique
    ((hy_lim.comp hφ_mono.tendsto_atTop).comp ((Filter.tendsto_add_atTop_nat (N₁ + N₂)).comp
      hψ_mono.tendsto_atTop)) ?_⟩
  have h_eq : ((y_seq ∘ φ) ∘ (fun a ↦ a + (N₁ + N₂)) ∘ ψ) =
      fun k ↦ t (φ (ψ k + (N₁ + N₂))) • u (φ (ψ k + (N₁ + N₂))) :=
    funext fun k ↦ hy_eq (φ (ψ k + (N₁ + N₂)))
  rw [h_eq]
  exact ht_lim.smul
    (hu_lim.comp ((Filter.tendsto_add_atTop_nat (N₁ + N₂)).comp hψ_mono.tendsto_atTop))

private lemma isCompact_dual_basis_slice {W F ι : Type*}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    [AddCommGroup F] [Module ℝ F] [Fintype ι] [DecidableEq ι]
    (pair : W →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (S : Set W) (hS_cl : IsClosed S)
    (B : Module.Basis ι ℝ W) (e : ι → F)
    (he_dual : ∀ p q, pair (B p) (e q) = if p = q then 1 else 0)
    (hc_nn : ∀ z ∈ S, ∀ p, 0 ≤ pair z (e p))
    (hc_sum : ∀ z ∈ S, ∑ p, pair z (e p) = 1) : IsCompact S := by
  have _ : FiniteDimensional ℝ W := Module.Finite.of_basis B
  let Simplex : Set (ι → ℝ) := {c : ι → ℝ | (∀ p, 0 ≤ c p) ∧ ∑ p, c p = 1}
  have hSimplex_sub : Simplex ⊆ Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := fun c hc p _ ↦
    ⟨hc.1 p, hc.2 ▸ Finset.single_le_sum (fun q _ ↦ hc.1 q) (Finset.mem_univ p)⟩
  have hSimplex_cl : IsClosed Simplex := by
    rw [show Simplex = (⋂ p : ι, {c : ι → ℝ | 0 ≤ c p}) ∩ {c : ι → ℝ | ∑ p, c p = 1} by
      ext c; simp [Simplex]]
    exact (isClosed_iInter fun p ↦ isClosed_Ici.preimage (continuous_apply p)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  let Φ : (ι → ℝ) →ₗ[ℝ] W :=
    { toFun := fun c ↦ ∑ p : ι, c p • B p
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [smul_smul, Finset.smul_sum] }
  have hImg : IsCompact (Φ '' Simplex) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hSimplex_cl hSimplex_sub).image
      Φ.continuous_of_finiteDimensional
  refine hImg.of_isClosed_subset hS_cl fun z hz ↦
    ⟨fun p ↦ pair z (e p), ⟨hc_nn z hz, hc_sum z hz⟩, ?_⟩
  dsimp [Φ]
  calc ∑ p : ι, pair z (e p) • B p
      = ∑ q : ι, B.repr z q • B q := Finset.sum_congr rfl fun q _ ↦ by
          congr 1
          conv_lhs => rw [← B.sum_repr z, map_sum, LinearMap.sum_apply]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he_dual, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = z := B.sum_repr z

section MultipartiteCompact

variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
  [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
  [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
  (K : ∀ i : Fin m, StateSpace (X i))
  [TopologicalSpace (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
  [T2Space (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
  [IsTopologicalAddGroup (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
  [ContinuousSMul ℝ (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]

/-- In finite-dimensional Hausdorff ambient spaces, `maxTensorPi K` is compact. -/
theorem isCompact_maxTensorPi : IsCompact (maxTensorPi K) := by
  classical
  have hpos := fun i : Fin m ↦ exists_posEffect_basis_sum_eq_unitEffect (K i)
  let d : Fin m → ℕ := fun i ↦ Module.finrank ℝ (AffineFun (K i))
  let b : ∀ i : Fin m, Module.Basis (Fin (d i)) ℝ (AffineFun (K i)) := fun i ↦ (hpos i).2.choose
  let ι := ∀ i : Fin m, Fin (d i)
  let B := Basis.piTensorProduct fun i ↦ dualBasisStrongDual (b i)
  have _ : FiniteDimensional ℝ (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) :=
    Module.Finite.of_basis B
  refine isCompact_dual_basis_slice (piTensorDualPairing K) (maxTensorPi K)
    (isClosed_dualSlice ((piTensorDualPairing K).flip (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)))
      (fun f : ∀ i : Fin m, AffineFun (K i) ↦ ∀ i, f i ∈ AffineFun.posEffectCone (K i))
      (fun f ↦ (piTensorDualPairing K).flip (⨂ₜ[ℝ] i, f i)))
    B (fun p : ι ↦ ⨂ₜ[ℝ] i, b i (p i)) ?_
    (fun z hz p ↦ hz.2 _ fun i ↦ (hpos i).2.choose_spec.2.1 (p i)) fun z hz ↦ ?_
  · intro p q
    simp only [B, Basis.piTensorProduct_apply, piTensorDualPairing_tprod_tprod,
      dualBasisStrongDual_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hpq
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
  · have hsum_tprod : ∑ p : ι, (⨂ₜ[ℝ] i, b i (p i)) = ⨂ₜ[ℝ] i, AffineFun.unitEffect (K i) := by
      have hms := (PiTensorProduct.tprod ℝ :
        (∀ i : Fin m, AffineFun (K i)) →ₘₗ[ℝ] ⨂[ℝ] (i : Fin m), AffineFun (K i)).map_sum_finset
          (fun i j ↦ b i j) (fun _ ↦ Finset.univ)
      have hsum_b : (fun i ↦ ∑ j, b i j) = fun i ↦ AffineFun.unitEffect (K i) :=
        funext fun i ↦ (hpos i).2.choose_spec.2.2
      rw [hsum_b] at hms
      simpa [Fintype.piFinset_univ] using hms.symm
    rw [← map_sum, hsum_tprod, hz.1]

/-- Multipartite maximal tensor product bundled as a `StateSpace`. -/
@[expose] noncomputable def maxTensorPiSpace :
    StateSpace (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) where
  carrier := maxTensorPi K
  nonempty' := nonempty_maxTensorPi K
  isCompact' := isCompact_maxTensorPi K
  convex' := convex_maxTensorPi K

@[simp, grind =]
lemma mem_maxTensorPiSpace_iff {z : ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))} :
    z ∈ maxTensorPiSpace K ↔ z ∈ maxTensorPi K := .rfl

/-- Canonical restriction map sending `h : ⨂[ℝ] (i : Fin m), AffineFun (K i)` to an affine
functional on `maxTensorPiSpace K`. -/
@[expose] noncomputable def restrictMaxTensorPi :
    (⨂[ℝ] (i : Fin m), AffineFun (K i)) →ₗ[ℝ] AffineFun (maxTensorPiSpace K) where
  toFun h := AffineFun.ofAffineMap (maxTensorPiSpace K) ((piTensorDualPairing K).flip h).toAffineMap
    (by
      let B := Basis.piTensorProduct fun i : Fin m ↦
        Module.finBasis ℝ (StrongDual ℝ (AffineFun (K i)))
      have _ : FiniteDimensional ℝ (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) :=
        Module.Finite.of_basis B
      exact ((piTensorDualPairing K).flip h).continuous_of_finiteDimensional.comp
        continuous_subtype_val)
  map_add' _ _ := AffineFun.ext_apply fun _ ↦ by simp
  map_smul' _ _ := AffineFun.ext_apply fun _ ↦ by simp

@[simp]
theorem restrictMaxTensorPi_apply (h : ⨂[ℝ] (i : Fin m), AffineFun (K i))
    (z : maxTensorPiSpace K) : restrictMaxTensorPi K h z = piTensorDualPairing K z.1 h := by
  simp [restrictMaxTensorPi]

/-- Canonical linear isomorphism
`⨂[ℝ] (i : Fin m), AffineFun (K i) ≃ₗ[ℝ] AffineFun (maxTensorPiSpace K)`. -/
@[expose] noncomputable def restrictMaxTensorPiEquiv :
    (⨂[ℝ] (i : Fin m), AffineFun (K i)) ≃ₗ[ℝ] AffineFun (maxTensorPiSpace K) :=
  LinearEquiv.ofBijective (restrictMaxTensorPi K)
    ⟨fun h₁ h₂ heq ↦ by
      have h0 : ∀ x : ∀ i : Fin m, K i,
          piTensorDualPairing K (tprodEvalState K x) (h₁ - h₂) = 0 := fun x ↦ by
        have hx := congrArg (fun a : AffineFun (maxTensorPiSpace K) ↦
          a ⟨tprodEvalState K x, tprodEvalState_mem_maxTensorPi K x⟩) heq
        simp only [restrictMaxTensorPi_apply] at hx; rw [map_sub, sub_eq_zero]; exact hx
      have hspan : ∀ z : ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i)),
          piTensorDualPairing K z (h₁ - h₂) = 0 := by
        intro z; refine z.induction_on (fun r φ ↦ ?_) (fun x y hx hy ↦ ?_)
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          suffices piTensorDualPairing K (⨂ₜ[ℝ] i, φ i) (h₁ - h₂) = 0 by rw [this, mul_zero]
          have hex : ∀ i : Fin m, ∃ c : Finset (K i), ∃ w : K i → ℝ,
              φ i = ∑ x ∈ c, w x • evalState (K i) x := fun i ↦ by
            have hmem : φ i ∈ Submodule.span ℝ (Set.range (evalState (K i))) := by
              rw [span_range_evalState_eq_top (K i)]; trivial
            obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
            exact ⟨c.support, fun x ↦ c x, hc.symm⟩
          choose c w hw using hex
          have ht : (⨂ₜ[ℝ] i, φ i) =
              ∑ p ∈ Fintype.piFinset c, (∏ i : Fin m, w i (p i)) • tprodEvalState K p := by
            conv_lhs => rw [show φ = fun i ↦ ∑ x ∈ c i, w i x • evalState (K i) x from funext hw]
            rw [(PiTensorProduct.tprod ℝ).map_sum_finset (fun i x ↦ w i x • evalState (K i) x) c]
            exact Finset.sum_congr rfl fun p _ ↦
              (PiTensorProduct.tprod ℝ).map_smul_univ (fun i ↦ w i (p i)) _
          rw [ht, map_sum, LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun p _ ↦ by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h0 p, mul_zero]
        · rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      have hdiff : h₁ - h₂ = 0 := by
        have hlin : (piTensorDualPairing K).flip (h₁ - h₂) = 0 :=
          LinearMap.ext fun z ↦ hspan z
        let e := piTensorDualLinearEquiv K
        let b : ∀ i : Fin m, Module.Basis (Fin (Module.finrank ℝ (AffineFun (K i)))) ℝ
            (AffineFun (K i)) := fun i ↦ Module.finBasis ℝ (AffineFun (K i))
        let B := Basis.piTensorProduct b
        refine B.ext_elem fun p ↦ ?_
        have hq := LinearMap.congr_fun hlin (e.symm (B.dualBasis p))
        simp only [LinearMap.flip_apply, LinearMap.zero_apply] at hq
        rw [← B.sum_repr (h₁ - h₂), map_sum] at hq
        rw [Finset.sum_eq_single p] at hq
        · have hp1 : (piTensorDualPairing K (e.symm (B.dualBasis p))) (B p) = 1 := by
            rw [← piTensorDualLinearEquiv_apply, LinearEquiv.apply_symm_apply,
              Module.Basis.dualBasis_apply_self]
            simp
          rw [map_smul, smul_eq_mul, hp1, mul_one] at hq
          simpa using hq
        · intro q _ hqp
          have hp0 : (piTensorDualPairing K (e.symm (B.dualBasis p))) (B q) = 0 := by
            rw [← piTensorDualLinearEquiv_apply, LinearEquiv.apply_symm_apply,
              Module.Basis.dualBasis_apply_self, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
          rw [map_smul, smul_eq_mul, hp0, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ p) hmem
      exact sub_eq_zero.mp hdiff,
    fun a ↦ by
      obtain ⟨F, hF⟩ := a.exists_affine
      let L : (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) →ₗ[ℝ] ℝ :=
        F.linear + (F 0) • (piTensorDualPairing K).flip (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i))
      obtain ⟨h, hh⟩ := piTensorDualPairing_flip_surjective K L
      refine ⟨h, AffineFun.ext_apply fun z ↦ ?_⟩
      change (piTensorDualPairing K).flip h z.1 = a z
      rw [LinearMap.congr_fun hh z.1]
      have hF0 : F z.1 = F.linear z.1 + F 0 := by simpa [vadd_eq_add] using F.map_vadd 0 z.1
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply, z.2.1,
        smul_eq_mul, mul_one, ← hF0, ← hF z, AffineFun.toContinuousMap_apply]⟩

@[simp]
theorem restrictMaxTensorPiEquiv_apply (h : ⨂[ℝ] (i : Fin m), AffineFun (K i))
    (z : maxTensorPiSpace K) :
    restrictMaxTensorPiEquiv K h z = piTensorDualPairing K z.1 h := rfl

@[simp]
theorem restrictMaxTensorPiEquiv_unitEffect :
    restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)) =
      AffineFun.unitEffect (maxTensorPiSpace K) :=
  AffineFun.ext_apply fun z ↦ z.2.1

/-- Characterization of `AffineFun.posEffectCone (maxTensorPiSpace K)` as the conic hull of
product positive effects `⨂ₜ[ℝ] i, f i` (`f i ∈ AffineFun.posEffectCone (K i)`). -/
theorem restrictMaxTensorPiEquiv_mem_posEffectCone_iff
    (h : ⨂[ℝ] (i : Fin m), AffineFun (K i)) :
    restrictMaxTensorPiEquiv K h ∈ AffineFun.posEffectCone (maxTensorPiSpace K) ↔
      h ∈ PointedCone.hull ℝ
        {g : ⨂[ℝ] (i : Fin m), AffineFun (K i) |
          ∃ (f : ∀ i : Fin m, AffineFun (K i)),
            (∀ i, f i ∈ AffineFun.posEffectCone (K i)) ∧ g = ⨂ₜ[ℝ] i, f i} := by
  classical
  let Gen : Set (⨂[ℝ] (i : Fin m), AffineFun (K i)) :=
    {g | ∃ f : ∀ i : Fin m, AffineFun (K i),
      (∀ i, f i ∈ AffineFun.posEffectCone (K i)) ∧ g = ⨂ₜ[ℝ] i, f i}
  let P : PointedCone ℝ (⨂[ℝ] (i : Fin m), AffineFun (K i)) := PointedCone.hull ℝ Gen
  refine ⟨?_, fun hp z ↦ ?_⟩
  · intro hpos; by_contra hnotP
    have hspan_i : ∀ i : Fin m, ∃ (N : ℕ) (x : Fin N → K i),
        ∀ f : AffineFun (K i), (∀ r, f (x r) = 0) → f = 0 := fun i ↦ by
      obtain ⟨M, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
        (Module.Finite.fg_top (R := ℝ) (M := StrongDual ℝ (AffineFun (K i))))
      have hv_ex : ∀ r : Fin M, ∃ c : K i →₀ ℝ,
          Finsupp.linearCombination ℝ (evalState (K i)) c = v r := fun r ↦ by
        have hmem : v r ∈ Submodule.span ℝ (Set.range (evalState (K i))) := by
          rw [span_range_evalState_eq_top (K i)]; trivial
        exact Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
      choose c hc using hv_ex
      let S : Finset (K i) := Finset.univ.biUnion fun r ↦ (c r).support
      let eqS : Fin S.card ≃ S := S.equivFin.symm
      refine ⟨S.card, fun k ↦ (eqS k).1, fun f hf ↦ ?_⟩
      have h0_v : ∀ r : Fin M, v r f = 0 := fun r ↦ by
        rw [← hc r, Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hyS : y ∈ S := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hy⟩
        have hy0 : f y = 0 := by simpa using hf (eqS.symm ⟨y, hyS⟩)
        rw [smul_apply, evalState_apply, hy0, smul_zero]
      refine AffineFun.ext_apply fun y ↦ ?_
      have hmem : evalState (K i) y ∈ Submodule.span ℝ (Set.range v) := by rw [hv]; trivial
      obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
      have hy_eq : f y = (evalState (K i) y) f := rfl
      rw [hy_eq, ← ha, Finsupp.sum, sum_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [smul_apply, h0_v r, smul_zero]
    choose N x hx_inj using hspan_i
    let ψ : ∀ i : Fin m, StrongDual ℝ (AffineFun (K i)) :=
      fun i ↦ ∑ r : Fin (N i), evalState (K i) (x i r)
    have hψ_pos : ∀ (i : Fin m) (f : AffineFun (K i)),
        f ∈ AffineFun.posEffectCone (K i) → 0 ≤ ψ i f ∧ (ψ i f = 0 → f = 0) := fun i f hf ↦ by
      have hsum : ψ i f = ∑ r : Fin (N i), f (x i r) := by simp [ψ, sum_apply]
      refine ⟨hsum ▸ Finset.sum_nonneg fun r _ ↦ hf (x i r), fun h0 ↦ hx_inj i f fun r ↦ ?_⟩
      rw [hsum, Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ hf (x i r))] at h0
      exact h0 r (Finset.mem_univ r)
    let B_i : ∀ i : Fin m, Set (AffineFun (K i)) :=
      fun i ↦ {f | f ∈ AffineFun.posEffectCone (K i) ∧ ψ i f = 1}
    have hB_comp : ∀ i : Fin m, IsCompact (B_i i) := fun i ↦ by
      have hcl : IsClosed (B_i i) := (AffineFun.posEffectCone (K i)).isClosed.inter
        (isClosed_eq (ψ i).continuous continuous_const)
      let ev : AffineFun (K i) →ₗ[ℝ] (Fin (N i) → ℝ) :=
        { toFun := fun f r ↦ f (x i r), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun f hf ↦
        hx_inj i f fun r ↦ congrFun hf r
      obtain ⟨g_inv, hg_inv⟩ :=
        LinearMap.exists_leftInverse_of_injective ev (LinearMap.ker_eq_bot.mpr hev_inj)
      let C : ℝ := ‖g_inv.toContinuousLinearMap‖
      refine Metric.isCompact_of_isClosed_isBounded hcl
        ((Metric.isBounded_closedBall (x := (0 : AffineFun (K i))) (r := C)).subset fun f hf ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hf_eq : g_inv (ev f) = f := LinearMap.congr_fun hg_inv f
      have hev_norm : ‖ev f‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro r
        have hsum : ∑ s : Fin (N i), f (x i s) = 1 := by simpa [ψ, sum_apply] using hf.2
        change ‖f (x i r)‖ ≤ 1
        rw [Real.norm_of_nonneg (hf.1 (x i r)), ← hsum]
        exact Finset.single_le_sum (fun s _ ↦ hf.1 (x i s)) (Finset.mem_univ r)
      calc ‖f‖ = ‖g_inv (ev f)‖ := by rw [hf_eq]
        _ = ‖g_inv.toContinuousLinearMap (ev f)‖ := rfl
        _ ≤ C * ‖ev f‖ := g_inv.toContinuousLinearMap.le_opNorm (ev f)
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hev_norm (norm_nonneg _)
        _ = C := mul_one C
    let d : Fin m → ℕ := fun i ↦ Module.finrank ℝ (AffineFun (K i))
    let b : ∀ i : Fin m, Module.Basis (Fin (d i)) ℝ (AffineFun (K i)) :=
      fun i ↦ Module.finBasis ℝ (AffineFun (K i))
    let ι := ∀ i : Fin m, Fin (d i)
    let B_basis := Basis.piTensorProduct b
    let e : (⨂[ℝ] (i : Fin m), AffineFun (K i)) ≃ₗ[ℝ] (ι → ℝ) := B_basis.equivFun
    have he_tprod : ∀ f : ∀ i : Fin m, AffineFun (K i),
        e (⨂ₜ[ℝ] i, f i) = fun p : ι ↦ ∏ i : Fin m, (b i).repr (f i) (p i) := fun f ↦ by
      have ht : (⨂ₜ[ℝ] i, f i) =
          ∑ p : ι, (∏ i : Fin m, (b i).repr (f i) (p i)) • B_basis p := by
        conv_lhs => rw [show f = fun i ↦ ∑ j : Fin (d i), (b i).repr (f i) j • b i j from
          funext fun i ↦ ((b i).sum_repr (f i)).symm]
        rw [(PiTensorProduct.tprod ℝ).map_sum_finset
          (fun i j ↦ (b i).repr (f i) j • b i j) (fun _ ↦ Finset.univ)]
        simp only [Fintype.piFinset_univ]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [Basis.piTensorProduct_apply]
          exact (PiTensorProduct.tprod ℝ).map_smul_univ (fun i ↦ (b i).repr (f i) (p i)) _
      rw [ht, map_sum]
      ext p
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, e,
        Module.Basis.equivFun_self]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    let B : Set (⨂[ℝ] (i : Fin m), AffineFun (K i)) :=
      (fun f : ∀ i : Fin m, AffineFun (K i) ↦ ⨂ₜ[ℝ] i, f i) '' Set.pi Set.univ B_i
    have hC_comp : IsCompact (convexHull ℝ (e '' B)) := by
      have himg_eq : e '' B =
          (fun f : ∀ i : Fin m, AffineFun (K i) ↦
            fun p : ι ↦ ∏ i : Fin m, (b i).repr (f i) (p i)) ''
            Set.pi Set.univ B_i := by
        ext y; simp [B, he_tprod]
      rw [himg_eq]
      have hcont : Continuous
          (fun f : ∀ i : Fin m, AffineFun (K i) ↦
            fun p : ι ↦ ∏ i : Fin m, (b i).repr (f i) (p i)) := by
        rw [continuous_pi_iff]
        intro p
        have hprod : ∀ s : Finset (Fin m),
            Continuous (fun f : ∀ i : Fin m, AffineFun (K i) ↦
              ∏ i ∈ s, (b i).repr (f i) (p i)) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact ((((b a).coord (p a)).continuous_of_finiteDimensional).comp
              (continuous_apply a)).mul ih
        exact hprod Finset.univ
      exact ((isCompact_univ_pi hB_comp).image hcont).convexHull
    have hC_zero : (0 : ι → ℝ) ∉ convexHull ℝ (e '' B) := by
      intro h0C
      let Lψ : (ι → ℝ) →ₗ[ℝ] ℝ := (piTensorDualPairing K (⨂ₜ[ℝ] i, ψ i)).comp e.symm.toLinearMap
      have h1 := convexHull_min
        (by
          rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
          simp [Lψ, LinearEquiv.symm_apply_apply, fun i ↦ (hf i trivial).2])
        ((convex_singleton (1 : ℝ)).linear_preimage Lψ) h0C
      simp at h1
    have hC_ne : (convexHull ℝ B).Nonempty := by
      have hneB : ∀ i : Fin m, (B_i i).Nonempty := fun i ↦ by
        have hpos_u :=
          hψ_pos i (AffineFun.unitEffect (K i)) (AffineFun.unitEffect_mem_posEffectCone (K i))
        have hgt : 0 < ψ i (AffineFun.unitEffect (K i)) :=
          lt_of_le_of_ne hpos_u.1
            (Ne.symm fun h0u ↦ AffineFun.unitEffect_ne_zero (K i) (hpos_u.2 h0u))
        exact ⟨(ψ i (AffineFun.unitEffect (K i)))⁻¹ • AffineFun.unitEffect (K i),
          (AffineFun.posEffectCone (K i)).smul_mem
            (AffineFun.unitEffect_mem_posEffectCone (K i)) (inv_nonneg.mpr hgt.le),
          by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hgt.ne']⟩
      choose fB hfB using hneB
      exact ⟨⨂ₜ[ℝ] i, fB i, subset_convexHull ℝ B ⟨fB, fun i _ ↦ hfB i, rfl⟩⟩
    let Ray : Set (⨂[ℝ] (i : Fin m), AffineFun (K i)) :=
      {y | ∃ (t : ℝ), 0 ≤ t ∧ ∃ u ∈ convexHull ℝ B, y = t • u}
    have hP_eq_Ray : (P : Set (⨂[ℝ] (i : Fin m), AffineFun (K i))) = Ray := by
      let hRay_cone : PointedCone ℝ (⨂[ℝ] (i : Fin m), AffineFun (K i)) :=
        PointedCone.ofConeComb Ray
          (let ⟨u₀, hu₀⟩ := hC_ne; ⟨0, 0, le_rfl, u₀, hu₀, (zero_smul ℝ u₀).symm⟩)
          (by
            rintro _ ⟨t₁, ht₁, u₁, hu₁, rfl⟩ _ ⟨t₂, ht₂, u₂, hu₂, rfl⟩ a ha b hb
            rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)) with
              h0 | hpos
            · obtain ⟨u₀, hu₀⟩ := hC_ne
              have ha0 : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
              have hb0 : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
              exact ⟨0, le_rfl, u₀, hu₀, by simp [smul_smul, ha0, hb0]⟩
            · exact ⟨a * t₁ + b * t₂, hpos.le,
                ((a * t₁) / (a * t₁ + b * t₂)) • u₁ + ((b * t₂) / (a * t₁ + b * t₂)) • u₂,
                convex_convexHull ℝ B hu₁ hu₂
                  (div_nonneg (mul_nonneg ha ht₁) hpos.le)
                  (div_nonneg (mul_nonneg hb ht₂) hpos.le)
                  (by rw [← add_div, div_self hpos.ne']),
                by simp [smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']⟩)
      have hsub_ray : (P : Set (⨂[ℝ] (i : Fin m), AffineFun (K i))) ⊆ Ray := by
        refine (SetLike.coe_subset_coe (p := P) (q := hRay_cone)).mpr (Submodule.span_le.mpr ?_)
        rintro x ⟨f, hf, h_eq⟩
        subst h_eq
        by_cases hex0 : ∃ i : Fin m, f i = 0
        · obtain ⟨i₀, hi₀⟩ := hex0; obtain ⟨u₀, hu₀⟩ := hC_ne
          exact ⟨0, le_rfl, u₀, hu₀, by simp [(PiTensorProduct.tprod ℝ).map_coord_zero i₀ hi₀]⟩
        · push Not at hex0
          have hgt : ∀ i : Fin m, 0 < ψ i (f i) := fun i ↦
            lt_of_le_of_ne (hψ_pos i (f i) (hf i)).1
              (Ne.symm fun h0i ↦ hex0 i ((hψ_pos i (f i) (hf i)).2 h0i))
          refine ⟨∏ i : Fin m, ψ i (f i), Finset.prod_nonneg fun i _ ↦ (hgt i).le,
            ⨂ₜ[ℝ] i, ((ψ i (f i))⁻¹ • f i), subset_convexHull ℝ B ⟨_, fun i _ ↦
              ⟨(AffineFun.posEffectCone (K i)).smul_mem (hf i) (inv_nonneg.mpr (hgt i).le),
                by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hgt i).ne']⟩, rfl⟩, ?_⟩
          rw [(PiTensorProduct.tprod ℝ).map_smul_univ (fun i ↦ (ψ i (f i))⁻¹) f, smul_smul,
            ← Finset.prod_mul_distrib,
            Finset.prod_eq_one fun i _ ↦ by simp [mul_inv_cancel₀ (hgt i).ne'], one_smul]
      refine Set.Subset.antisymm hsub_ray ?_
      · rintro _ ⟨t, ht, u, hu, rfl⟩
        have hBP : B ⊆ (P : Set _) := by
          rintro _ ⟨f, hf, rfl⟩
          exact PointedCone.subset_hull ⟨f, fun i ↦ (hf i trivial).1, rfl⟩
        exact P.smul_mem ht ((convexHull_min hBP P.convex) hu)
    let Pe : PointedCone ℝ (ι → ℝ) := P.map e.toLinearMap
    have hconv_img : (e : _ → _) '' convexHull ℝ B = convexHull ℝ ((e : _ → _) '' B) :=
      LinearMap.image_convexHull e.toLinearMap B
    have hPe_eq : (Pe : Set (ι → ℝ)) =
        {y : ι → ℝ | ∃ (t : ℝ), 0 ≤ t ∧ ∃ u ∈ convexHull ℝ ((e : _ → _) '' B), y = t • u} := by
      ext y
      simp only [Pe, PointedCone.coe_map, LinearEquiv.coe_coe, Set.mem_image, hP_eq_Ray, Ray,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨t, ht, u, hu, rfl⟩, rfl⟩
        exact ⟨t, ht, e u, hconv_img ▸ Set.mem_image_of_mem e hu, map_smul e t u⟩
      · rintro ⟨t, ht, u, hu, rfl⟩
        rw [← hconv_img] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        exact ⟨t • v, ⟨t, ht, v, hv, rfl⟩, map_smul e t v⟩
    obtain ⟨Φ₀, α, hΦh, hΦP⟩ := geometric_hahn_banach_point_closed (x := e h) Pe.convex
      (hPe_eq ▸ isClosed_ray_cone_of_compact hC_comp hC_zero)
      (fun hmem ↦ hnotP (by
        obtain ⟨x, hxP, hx_eq⟩ := hmem
        exact e.injective hx_eq ▸ hxP))
    let Φ : (⨂[ℝ] (i : Fin m), AffineFun (K i)) →ₗ[ℝ] ℝ := Φ₀.toLinearMap.comp e.toLinearMap
    have h0P : (0 : ⨂[ℝ] (i : Fin m), AffineFun (K i)) ∈ (P : Set _) := P.zero_mem
    have hΦh_neg : Φ h < 0 := by
      have hα0 : α < 0 := by
        have h0 := hΦP 0 ⟨0, h0P, map_zero e⟩
        simpa using h0
      exact lt_trans hΦh hα0
    have hΦ_nonneg : ∀ p ∈ P, 0 ≤ Φ p := fun p hp ↦ by
      by_contra hlt; push Not at hlt
      by_cases hα : α ≤ 0
      · let t : ℝ := (α - 1) / Φ p
        have htp := hΦP (t • e p)
          (Pe.smul_mem (div_pos_of_neg_of_neg (by linarith) hlt).le ⟨p, hp, rfl⟩)
        change α < Φ₀ (t • e p) at htp
        rw [map_smul, smul_eq_mul] at htp
        have hΦp_eq : Φ₀ (e p) = Φ p := rfl
        rw [hΦp_eq, div_mul_cancel₀ _ hlt.ne] at htp; linarith
      · push Not at hα
        have htp := hΦP ((1 : ℝ) • e p) (Pe.smul_mem zero_le_one ⟨p, hp, rfl⟩)
        change α < Φ₀ ((1 : ℝ) • e p) at htp
        rw [one_smul] at htp
        have hΦp_eq : Φ₀ (e p) = Φ p := rfl
        linarith
    let w : ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i)) :=
      (piTensorDualLinearEquiv K).symm Φ
    have hw_apply : ∀ g, piTensorDualPairing K w g = Φ g := fun g ↦ by
      rw [← piTensorDualLinearEquiv_apply, LinearEquiv.apply_symm_apply]
    have hw_gen : ∀ f : ∀ i : Fin m, AffineFun (K i),
        (∀ i, f i ∈ AffineFun.posEffectCone (K i)) →
          0 ≤ piTensorDualPairing K w (⨂ₜ[ℝ] i, f i) := fun f hf ↦ by
      rw [hw_apply]; exact hΦ_nonneg _ (PointedCone.subset_hull ⟨f, hf, rfl⟩)
    let c : ℝ := piTensorDualPairing K w (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i))
    rcases eq_or_lt_of_le (hw_gen _ fun _ ↦ AffineFun.unitEffect_mem_posEffectCone (K _)) with
      hc0 | hcpos
    · obtain ⟨z₀, hz₀⟩ := nonempty_maxTensorPi K
      let t : ℝ := (|piTensorDualPairing K z₀ h| + 1) / (-Φ h)
      have htpos : 0 < t := div_pos (by positivity) (by linarith)
      have hneg := hpos ⟨z₀ + t • w, ⟨by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hz₀.1, show piTensorDualPairing K w (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)) = c from rfl,
          show c = 0 from hc0.symm, mul_zero, add_zero],
        fun f hf ↦ by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          exact add_nonneg (hz₀.2 f hf) (mul_nonneg htpos.le (hw_gen f hf))⟩⟩
      rw [restrictMaxTensorPiEquiv_apply] at hneg
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hw_apply] at hneg
      have hmul : t * Φ h = -(|piTensorDualPairing K z₀ h| + 1) := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hΦh_neg.ne]
      have habs := le_abs_self (piTensorDualPairing K z₀ h)
      linarith
    · have hneg := hpos ⟨c⁻¹ • w, ⟨by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hcpos.ne',
        fun f hf ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hcpos.le) (hw_gen f hf)⟩⟩
      rw [restrictMaxTensorPiEquiv_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hw_apply] at hneg
      linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hcpos) hΦh_neg]
  · let Q : PointedCone ℝ (⨂[ℝ] (i : Fin m), AffineFun (K i)) :=
      PointedCone.ofConeComb
        {g | restrictMaxTensorPiEquiv K g ∈ AffineFun.posEffectCone (maxTensorPiSpace K)}
        ⟨0, by simp⟩
        (fun x hx y hy a ha b hb z ↦ by
          rw [map_add, map_smul, map_smul]
          exact add_nonneg (mul_nonneg ha (hx z)) (mul_nonneg hb (hy z)))
    have hsub : P ≤ Q := Submodule.span_le.mpr fun g ⟨f, hf, h_eq⟩ z ↦ h_eq ▸ z.2.2 f hf
    exact hsub hp z

end MultipartiteCompact

section BinaryCompact

variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
  [FiniteDimensional ℝ X_A] [T2Space X_A] [IsTopologicalAddGroup X_A] [ContinuousSMul ℝ X_A]
  [FiniteDimensional ℝ X_B] [T2Space X_B] [IsTopologicalAddGroup X_B] [ContinuousSMul ℝ X_B]
  (K_A : StateSpace X_A) (K_B : StateSpace X_B)
  [TopologicalSpace (TensorProduct ℝ (StrongDual ℝ (AffineFun K_A)) (StrongDual ℝ (AffineFun K_B)))]
  [T2Space (TensorProduct ℝ (StrongDual ℝ (AffineFun K_A)) (StrongDual ℝ (AffineFun K_B)))]
  [IsTopologicalAddGroup
    (TensorProduct ℝ (StrongDual ℝ (AffineFun K_A)) (StrongDual ℝ (AffineFun K_B)))]
  [ContinuousSMul ℝ (TensorProduct ℝ (StrongDual ℝ (AffineFun K_A)) (StrongDual ℝ (AffineFun K_B)))]

/-- In finite-dimensional Hausdorff ambient spaces, `maxTensor K_A K_B` is compact. -/
theorem isCompact_maxTensor : IsCompact (maxTensor K_A K_B) := by
  classical
  have hposA := exists_posEffect_basis_sum_eq_unitEffect K_A
  have hposB := exists_posEffect_basis_sum_eq_unitEffect K_B
  let bA : Module.Basis (Fin (Module.finrank ℝ (AffineFun K_A))) ℝ (AffineFun K_A) :=
    hposA.2.choose
  let bB : Module.Basis (Fin (Module.finrank ℝ (AffineFun K_B))) ℝ (AffineFun K_B) :=
    hposB.2.choose
  let B := (dualBasisStrongDual bA).tensorProduct (dualBasisStrongDual bB)
  have _ : FiniteDimensional ℝ
      ((StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))) :=
    Module.Finite.of_basis B
  have hcl : IsClosed (maxTensor K_A K_B) := by
    convert isClosed_dualSlice ((binaryTensorDualPairing K_A K_B).flip
        (AffineFun.unitEffect K_A ⊗ₜ[ℝ] AffineFun.unitEffect K_B))
      (fun fg : AffineFun K_A × AffineFun K_B ↦
        fg.1 ∈ AffineFun.posEffectCone K_A ∧ fg.2 ∈ AffineFun.posEffectCone K_B)
      (fun fg ↦ (binaryTensorDualPairing K_A K_B).flip (fg.1 ⊗ₜ[ℝ] fg.2)) using 1
    ext z
    simp [maxTensor]
  refine isCompact_dual_basis_slice (binaryTensorDualPairing K_A K_B) (maxTensor K_A K_B)
    hcl B (fun p ↦ (bA p.1) ⊗ₜ[ℝ] (bB p.2)) ?_
    (fun z hz p ↦ hz.2 _ _ (hposA.2.choose_spec.2.1 p.1) (hposB.2.choose_spec.2.1 p.2))
    fun z hz ↦ ?_
  · intro p q
    dsimp [B]
    rw [Module.Basis.tensorProduct_apply, binaryTensorDualPairing_tmul_tmul,
      dualBasisStrongDual_apply, dualBasisStrongDual_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        simp [h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      · simp [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  · have hsum_tmul : ∑ p : Fin (Module.finrank ℝ (AffineFun K_A)) ×
        Fin (Module.finrank ℝ (AffineFun K_B)), (bA p.1) ⊗ₜ[ℝ] (bB p.2) =
        (AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (AffineFun.unitEffect K_B) := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : Fin (Module.finrank ℝ (AffineFun K_A)),
          (∑ y : Fin (Module.finrank ℝ (AffineFun K_B)), (bA x) ⊗ₜ[ℝ] (bB y)) =
            (bA x) ⊗ₜ[ℝ] AffineFun.unitEffect K_B := fun x ↦ by
        rw [← TensorProduct.tmul_sum, hposB.2.choose_spec.2.2]
      simp_rw [h1]
      rw [← TensorProduct.sum_tmul, hposA.2.choose_spec.2.2]
    rw [← map_sum, hsum_tmul, hz.1]

/-- Binary maximal tensor product bundled as a `StateSpace`. -/
@[expose] noncomputable def maxTensorSpace :
    StateSpace ((StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))) where
  carrier := maxTensor K_A K_B
  nonempty' := nonempty_maxTensor K_A K_B
  isCompact' := isCompact_maxTensor K_A K_B
  convex' := convex_maxTensor K_A K_B

@[simp, grind =]
lemma mem_maxTensorSpace_iff
    {z : (StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))} :
    z ∈ maxTensorSpace K_A K_B ↔ z ∈ maxTensor K_A K_B := .rfl

end BinaryCompact

end MaximalTensorCompact

/-! ### $n$-fold maximal tensor powers -/

section TensorPowers

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- $n$-fold maximal tensor power `K^{⊗̂ n}` in `⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)`. -/
@[expose] noncomputable def maxTensorPow (K : StateSpace X) (n : ℕ) :
    Set (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) :=
  maxTensorPi (fun _ : Fin n ↦ K)

lemma maxTensorPow_def (K : StateSpace X) (n : ℕ) :
    maxTensorPow K n = maxTensorPi (fun _ : Fin n ↦ K) := rfl

@[grind =]
lemma mem_maxTensorPow_iff {K : StateSpace X} {n : ℕ}
    {z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)} :
    z ∈ maxTensorPow K n ↔
      piTensorDualPairing (fun _ : Fin n ↦ K) z (⨂ₜ[ℝ] _, AffineFun.unitEffect K) = 1 ∧
        ∀ f : Fin n → AffineFun K, (∀ r, f r ∈ AffineFun.posEffectCone K) →
          0 ≤ piTensorDualPairing (fun _ : Fin n ↦ K) z (⨂ₜ[ℝ] r, f r) := .rfl

/-- `maxTensorPow K n` is nonempty. -/
theorem nonempty_maxTensorPow (K : StateSpace X) (n : ℕ) : (maxTensorPow K n).Nonempty :=
  nonempty_maxTensorPi (fun _ : Fin n ↦ K)

/-- `maxTensorPow K n` is convex over `ℝ`. -/
theorem convex_maxTensorPow (K : StateSpace X) (n : ℕ) : Convex ℝ (maxTensorPow K n) :=
  convex_maxTensorPi (fun _ : Fin n ↦ K)

section PowCompact

variable [FiniteDimensional ℝ X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  (K : StateSpace X) (n : ℕ)
  [instTop : TopologicalSpace (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K))]
  [instT2 : T2Space (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K))]
  [instTopAdd : IsTopologicalAddGroup
    (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K))]
  [instContSMul : ContinuousSMul ℝ
    (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K))]

/-- In finite-dimensional Hausdorff ambient spaces, `maxTensorPow K n` is compact. -/
theorem isCompact_maxTensorPow : IsCompact (maxTensorPow K n) :=
  isCompact_maxTensorPi (fun _ : Fin n ↦ K)

/-- $n$-fold maximal tensor power bundled as a `StateSpace`. -/
@[expose] noncomputable def maxTensorPowSpace :
    StateSpace (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) :=
  maxTensorPiSpace (fun _ : Fin n ↦ K)

@[simp, grind =]
lemma mem_maxTensorPowSpace_iff {z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)} :
    z ∈ maxTensorPowSpace K n ↔ z ∈ maxTensorPow K n := .rfl

end PowCompact

end TensorPowers

/-! ### Reordering linear equivalences -/

section Reordering

private def finSuccUnitSumEquiv (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv r := Fin.cases rfl (fun _ ↦ rfl) r
  right_inv s := by rcases s with ⟨⟩ | r <;> rfl

private noncomputable def finSuccDepSplit (n : ℕ) (E : Fin (n + 1) → Type*)
    [∀ r, AddCommGroup (E r)] [∀ r, Module ℝ (E r)] :
    (⨂[ℝ] (r : Fin (n + 1)), E r) ≃ₗ[ℝ] E 0 ⊗[ℝ] (⨂[ℝ] (r : Fin n), E r.succ) :=
  ((PiTensorProduct.reindex ℝ _ (finSuccUnitSumEquiv n)).trans
    (PiTensorProduct.tmulEquivDep ℝ _).symm).trans
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv ()) (LinearEquiv.refl ℝ _))

private lemma finSuccDepSplit_tprod (n : ℕ) (E : Fin (n + 1) → Type*)
    [∀ r, AddCommGroup (E r)] [∀ r, Module ℝ (E r)] (u : ∀ r : Fin (n + 1), E r) :
    finSuccDepSplit n E (⨂ₜ[ℝ] (r : Fin (n + 1)), u r) =
      u 0 ⊗ₜ[ℝ] (⨂ₜ[ℝ] (r : Fin n), u r.succ) := by
  dsimp [finSuccDepSplit]
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquivDep_symm_apply]
  change (TensorProduct.congr (PiTensorProduct.subsingletonEquiv ())
    (LinearEquiv.refl ℝ (⨂[ℝ] (i₂ : Fin n), E ((finSuccUnitSumEquiv n).symm (Sum.inr i₂)))))
    ((⨂ₜ[ℝ] (i₁ : Unit), u ((finSuccUnitSumEquiv n).symm (Sum.inl i₁))) ⊗ₜ[ℝ]
      (⨂ₜ[ℝ] (i₂ : Fin n), u ((finSuccUnitSumEquiv n).symm (Sum.inr i₂)))) = _
  rw [TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

private noncomputable def piTensorBaseRingEquiv :
    ∀ (m : ℕ), (⨂[ℝ] (_ : Fin m), ℝ) ≃ₗ[ℝ] ℝ
  | 0 => PiTensorProduct.isEmptyEquiv (Fin 0)
  | m + 1 =>
    (finSuccDepSplit m (fun _ ↦ ℝ)).trans
      ((TensorProduct.congr (LinearEquiv.refl ℝ ℝ) (piTensorBaseRingEquiv m)).trans
        (TensorProduct.lid ℝ ℝ))

private lemma piTensorBaseRingEquiv_tprod_one :
    ∀ (m : ℕ), piTensorBaseRingEquiv m (⨂ₜ[ℝ] _, (1 : ℝ)) = 1
  | 0 => PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) _
  | m + 1 => by
    simp only [piTensorBaseRingEquiv, LinearEquiv.trans_apply, finSuccDepSplit_tprod,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, piTensorBaseRingEquiv_tprod_one m,
      TensorProduct.lid_tmul, one_smul]

private noncomputable def piTensorDistribTmuls :
    ∀ (m : ℕ) (A B : Fin m → Type*)
      [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
      [∀ i, AddCommGroup (B i)] [∀ i, Module ℝ (B i)],
      (⨂[ℝ] (i : Fin m), A i ⊗[ℝ] B i) ≃ₗ[ℝ]
        (⨂[ℝ] (i : Fin m), A i) ⊗[ℝ] (⨂[ℝ] (i : Fin m), B i)
  | 0, _, _, _, _, _, _ =>
    (PiTensorProduct.isEmptyEquiv (Fin 0)).trans
      ((TensorProduct.lid ℝ ℝ).symm.trans
        (TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
          (PiTensorProduct.isEmptyEquiv (Fin 0)).symm))
  | m + 1, A, B, _, _, _, _ =>
    ((finSuccDepSplit m (fun i ↦ A i ⊗[ℝ] B i)).trans
      (TensorProduct.congr (LinearEquiv.refl ℝ _)
        (piTensorDistribTmuls m (fun i ↦ A i.succ) (fun i ↦ B i.succ)))).trans
      ((TensorProduct.tensorTensorTensorComm ℝ (A 0) (B 0) _ _).trans
        (TensorProduct.congr (finSuccDepSplit m A).symm (finSuccDepSplit m B).symm))

private lemma piTensorDistribTmuls_tprod :
    ∀ (m : ℕ) (A B : Fin m → Type*)
      [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
      [∀ i, AddCommGroup (B i)] [∀ i, Module ℝ (B i)]
      (a : ∀ i : Fin m, A i) (b : ∀ i : Fin m, B i),
      piTensorDistribTmuls m A B (⨂ₜ[ℝ] i, (a i ⊗ₜ[ℝ] b i)) =
        (⨂ₜ[ℝ] i, a i) ⊗ₜ[ℝ] (⨂ₜ[ℝ] i, b i)
  | 0, _, _, _, _, _, _, a, b => by
    simp only [piTensorDistribTmuls, LinearEquiv.trans_apply,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.lid_symm_apply,
      TensorProduct.congr_tmul]
    congr 1
    · rw [LinearEquiv.symm_apply_eq]
      exact (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) a).symm
    · rw [LinearEquiv.symm_apply_eq]
      exact (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) b).symm
  | m + 1, A, B, _, _, _, _, a, b => by
    simp only [piTensorDistribTmuls, LinearEquiv.trans_apply, finSuccDepSplit_tprod,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      piTensorDistribTmuls_tprod m (fun i ↦ A i.succ) (fun i ↦ B i.succ),
      TensorProduct.tensorTensorTensorComm_tmul]
    congr 1
    · rw [LinearEquiv.symm_apply_eq, finSuccDepSplit_tprod]
    · rw [LinearEquiv.symm_apply_eq, finSuccDepSplit_tprod]

private noncomputable def piTensorSwap (m : ℕ) :
    ∀ (n : ℕ) (M : Fin m → Type*)
      [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)],
      (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), M i) ≃ₗ[ℝ]
        (⨂[ℝ] (_ : Fin n), ⨂[ℝ] (i : Fin m), M i)
  | 0, _, _, _ =>
    ((PiTensorProduct.congr fun _ ↦ PiTensorProduct.isEmptyEquiv (Fin 0)).trans
      (piTensorBaseRingEquiv m)).trans
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1, M, _, _ =>
    ((PiTensorProduct.congr fun i ↦ finSuccDepSplit n (fun _ ↦ M i)).trans
      (piTensorDistribTmuls m M (fun i ↦ ⨂[ℝ] (_ : Fin n), M i))).trans
      ((TensorProduct.congr (LinearEquiv.refl ℝ _) (piTensorSwap m n M)).trans
        (finSuccDepSplit n (fun _ ↦ ⨂[ℝ] (i : Fin m), M i)).symm)

private lemma piTensorSwap_tprod_tprod (m : ℕ) :
    ∀ (n : ℕ) (M : Fin m → Type*)
      [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)]
      (u : ∀ (i : Fin m) (_ : Fin n), M i),
      piTensorSwap m n M (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r) = ⨂ₜ[ℝ] r, ⨂ₜ[ℝ] i, u i r
  | 0, M, _, _, _u => by
    simp only [piTensorSwap, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
      PiTensorProduct.isEmptyEquiv_apply_tprod, piTensorBaseRingEquiv_tprod_one,
      LinearEquiv.symm_apply_eq]
  | n + 1, M, _, _, u => by
    simp only [piTensorSwap, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
      finSuccDepSplit_tprod, piTensorDistribTmuls_tprod, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, piTensorSwap_tprod_tprod m n M, LinearEquiv.symm_apply_eq]

private noncomputable def finSuccTensorSplit (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    (⨂[ℝ] (_ : Fin (n + 1)), E) ≃ₗ[ℝ] E ⊗[ℝ] (⨂[ℝ] (_ : Fin n), E) :=
  finSuccDepSplit n (fun _ ↦ E)

private lemma finSuccTensorSplit_tprod (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (u : Fin (n + 1) → E) :
    finSuccTensorSplit n E (⨂ₜ[ℝ] r, u r) = u 0 ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, u r.succ) :=
  finSuccDepSplit_tprod n (fun _ ↦ E) u

private noncomputable def bipartiteReorderAux :
    ∀ (n : ℕ) (E_A E_B : Type*) [AddCommGroup E_A] [Module ℝ E_A]
      [AddCommGroup E_B] [Module ℝ E_B],
      ((⨂[ℝ] (_ : Fin n), E_A) ⊗[ℝ] (⨂[ℝ] (_ : Fin n), E_B)) ≃ₗ[ℝ]
        (⨂[ℝ] (_ : Fin n), E_A ⊗[ℝ] E_B)
  | 0, _, _, _, _, _, _ =>
    (TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
      (PiTensorProduct.isEmptyEquiv (Fin 0))).trans
      ((TensorProduct.lid ℝ ℝ).trans (PiTensorProduct.isEmptyEquiv (Fin 0)).symm)
  | n + 1, E_A, E_B, _, _, _, _ =>
    ((TensorProduct.congr (finSuccTensorSplit n E_A) (finSuccTensorSplit n E_B)).trans
      (TensorProduct.tensorTensorTensorComm ℝ E_A _ E_B _)).trans
      ((TensorProduct.congr (LinearEquiv.refl ℝ _) (bipartiteReorderAux n E_A E_B)).trans
        (finSuccTensorSplit n (E_A ⊗[ℝ] E_B)).symm)

private lemma bipartiteReorderAux_tmul_tprod :
    ∀ (n : ℕ) (E_A E_B : Type*) [AddCommGroup E_A] [Module ℝ E_A]
      [AddCommGroup E_B] [Module ℝ E_B] (u : Fin n → E_A) (v : Fin n → E_B),
      bipartiteReorderAux n E_A E_B ((⨂ₜ[ℝ] r, u r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, v r)) =
        ⨂ₜ[ℝ] r, (u r ⊗ₜ[ℝ] v r)
  | 0, _, _, _, _, _, _, _, _ => by
    simp only [bipartiteReorderAux, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.lid_tmul, one_smul,
      LinearEquiv.symm_apply_eq]
  | n + 1, E_A, E_B, _, _, _, _, u, v => by
    simp only [bipartiteReorderAux, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      finSuccTensorSplit_tprod, TensorProduct.tensorTensorTensorComm_tmul,
      LinearEquiv.refl_apply,
      bipartiteReorderAux_tmul_tprod n E_A E_B (fun r ↦ u r.succ) (fun r ↦ v r.succ),
      LinearEquiv.symm_apply_eq]

variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]

/-- Multipartite reordering isomorphism `𝒮_n^{(m)} :
(⨂_{i=1}^m ⨂^n A(K_i)^*) ≃ₗ[ℝ] ⨂^n (⨂_{i=1}^m A(K_i)^*)`. -/
noncomputable def multipartiteReorderEquiv (K : ∀ i : Fin m, StateSpace (X i)) (n : ℕ) :
    (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) ≃ₗ[ℝ]
      (⨂[ℝ] (_ : Fin n), ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) :=
  piTensorSwap m n (fun i ↦ StrongDual ℝ (AffineFun (K i)))

@[simp]
theorem multipartiteReorderEquiv_tprod_tprod (K : ∀ i : Fin m, StateSpace (X i)) (n : ℕ)
    (u : ∀ i : Fin m, Fin n → StrongDual ℝ (AffineFun (K i))) :
    multipartiteReorderEquiv K n (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r) = ⨂ₜ[ℝ] r, ⨂ₜ[ℝ] i, u i r :=
  piTensorSwap_tprod_tprod m n (fun i ↦ StrongDual ℝ (AffineFun (K i))) u

@[simp]
theorem multipartiteReorderEquiv_symm_tprod_tprod (K : ∀ i : Fin m, StateSpace (X i)) (n : ℕ)
    (u : ∀ i : Fin m, Fin n → StrongDual ℝ (AffineFun (K i))) :
    (multipartiteReorderEquiv K n).symm (⨂ₜ[ℝ] r, ⨂ₜ[ℝ] i, u i r) =
      ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r := by
  rw [LinearEquiv.symm_apply_eq, multipartiteReorderEquiv_tprod_tprod]

/-- Canonical dual identification
`(⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) ≃ₗ[ℝ]
StrongDual ℝ (AffineFun (maxTensorPiSpace K))`. -/
@[expose] noncomputable def maxTensorPiDualEquiv
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i))
    [TopologicalSpace (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [T2Space (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [IsTopologicalAddGroup (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [ContinuousSMul ℝ (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))] :
    (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) ≃ₗ[ℝ]
      StrongDual ℝ (AffineFun (maxTensorPiSpace K)) :=
  have _ : FiniteDimensional ℝ (⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i))) :=
    Module.Finite.of_basis
      (Basis.piTensorProduct fun i ↦ Module.finBasis ℝ (StrongDual ℝ (AffineFun (K i))))
  (piTensorDualLinearEquiv K).trans
    (((restrictMaxTensorPiEquiv K).dualMap.symm).trans
      (strongDualLinearEquiv (AffineFun (maxTensorPiSpace K))).symm)

@[simp]
theorem maxTensorPiDualEquiv_apply
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i))
    [TopologicalSpace (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [T2Space (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [IsTopologicalAddGroup (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [ContinuousSMul ℝ (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    (w : ⨂[ℝ] (i : Fin m), StrongDual ℝ (AffineFun (K i)))
    (g : ⨂[ℝ] (i : Fin m), AffineFun (K i)) :
    maxTensorPiDualEquiv K w (restrictMaxTensorPiEquiv K g) = piTensorDualPairing K w g := by
  have _ : FiniteDimensional ℝ (⨂[ℝ] (i : Fin m), AffineFun (K i)) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun i ↦ Module.finBasis ℝ (AffineFun (K i)))
  have _ : FiniteDimensional ℝ (AffineFun (maxTensorPiSpace K)) :=
    Module.Finite.equiv (restrictMaxTensorPiEquiv K)
  dsimp only [maxTensorPiDualEquiv, LinearEquiv.trans_apply]
  have h1 := DFunLike.congr_fun
    (LinearEquiv.apply_symm_apply (strongDualLinearEquiv (AffineFun (maxTensorPiSpace K)))
      ((restrictMaxTensorPiEquiv K).dualMap.symm ((piTensorDualLinearEquiv K) w)))
    (restrictMaxTensorPiEquiv K g)
  change ((strongDualLinearEquiv (AffineFun (maxTensorPiSpace K))).symm _) _ = _ at h1
  rw [h1]
  change (piTensorDualLinearEquiv K w)
    ((restrictMaxTensorPiEquiv K).symm ((restrictMaxTensorPiEquiv K) g)) =
    piTensorDualPairing K w g
  rw [LinearEquiv.symm_apply_apply, piTensorDualLinearEquiv_apply]

/-- Characterization of when `multipartiteReorderEquiv K n z` (transported along
`maxTensorPiDualEquiv K`) lies in `maxTensorPow (maxTensorPiSpace K) n`. -/
theorem multipartiteReorderEquiv_mem_maxTensorPow_iff
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i)) (n : ℕ)
    [TopologicalSpace (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [T2Space (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [IsTopologicalAddGroup (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [ContinuousSMul ℝ (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    (z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) :
    (PiTensorProduct.congr fun _ : Fin n ↦ maxTensorPiDualEquiv K)
        (multipartiteReorderEquiv K n z) ∈ maxTensorPow (maxTensorPiSpace K) n ↔
      ((PiTensorProduct.dualDistrib).comp
        (PiTensorProduct.map fun i ↦ piTensorDualPairing (fun _ : Fin n ↦ K i))) z
          (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] _, AffineFun.unitEffect (K i)) = 1 ∧
      ∀ f : ∀ i : Fin m, Fin n → AffineFun (K i),
        (∀ i r, f i r ∈ AffineFun.posEffectCone (K i)) →
          0 ≤ ((PiTensorProduct.dualDistrib).comp
            (PiTensorProduct.map fun i ↦ piTensorDualPairing (fun _ : Fin n ↦ K i))) z
              (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) := by
  let pair := (PiTensorProduct.dualDistrib).comp
    (PiTensorProduct.map fun i ↦ piTensorDualPairing (fun _ : Fin n ↦ K i))
  have hadj_pure : ∀ (u : ∀ i : Fin m, Fin n → StrongDual ℝ (AffineFun (K i)))
      (f : ∀ i : Fin m, Fin n → AffineFun (K i)),
      piTensorDualPairing (fun _ : Fin n ↦ maxTensorPiSpace K)
        ((PiTensorProduct.congr fun _ : Fin n ↦ maxTensorPiDualEquiv K)
          (multipartiteReorderEquiv K n (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r)))
        (⨂ₜ[ℝ] r, restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, f i r)) =
        pair (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) := by
    intro u f
    simp only [pair, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply]
    rw [multipartiteReorderEquiv_tprod_tprod, PiTensorProduct.congr_tprod,
      piTensorDualPairing_tprod_tprod]
    simp only [maxTensorPiDualEquiv_apply, piTensorDualPairing_tprod_tprod]
    exact Finset.prod_comm (f := fun (r : Fin n) (i : Fin m) ↦ u i r (f i r))
  have hadj_aux : ∀ (k : ℕ) (hk : k ≤ m)
      (u : ∀ i : Fin m, ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
      (φ : ∀ i : Fin m, Fin n → StrongDual ℝ (AffineFun (K i))),
      (∀ i : Fin m, k ≤ i.val → u i = ⨂ₜ[ℝ] r, φ i r) →
      ∀ f : ∀ i : Fin m, Fin n → AffineFun (K i),
        piTensorDualPairing (fun _ : Fin n ↦ maxTensorPiSpace K)
          ((PiTensorProduct.congr fun _ : Fin n ↦ maxTensorPiDualEquiv K)
            (multipartiteReorderEquiv K n (⨂ₜ[ℝ] i, u i)))
          (⨂ₜ[ℝ] r, restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, f i r)) =
          pair (⨂ₜ[ℝ] i, u i) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) := by
    intro k
    induction k with
    | zero =>
      intro _ u φ hu f
      have hu_eq : u = fun i ↦ ⨂ₜ[ℝ] r, φ i r := funext fun i ↦ hu i (Nat.zero_le i.val)
      rw [hu_eq]
      exact hadj_pure φ f
    | succ k ih =>
      intro hk u φ hu f
      let i₀ : Fin m := ⟨k, hk⟩
      have hupd : u = Function.update u i₀ (u i₀) := (Function.update_eq_self i₀ u).symm
      rw [hupd]
      refine (u i₀).induction_on (fun c ψ ↦ ?_)
        (fun x y hx hy ↦ ?_)
      · rw [(PiTensorProduct.tprod ℝ).map_update_smul, map_smul, map_smul,
          map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, LinearMap.smul_apply,
          smul_eq_mul]
        congr 1
        refine ih (Nat.le_of_succ_le hk)
          (Function.update u i₀ (⨂ₜ[ℝ] r, ψ r)) (Function.update φ i₀ ψ)
          (fun i hi ↦ ?_) f
        by_cases h_eq : i = i₀
        · subst h_eq; simp
        · rw [Function.update_of_ne h_eq, Function.update_of_ne h_eq]
          refine hu i (Nat.lt_of_le_of_ne hi fun hval ↦ h_eq (Fin.ext hval.symm))
      · rw [(PiTensorProduct.tprod ℝ).map_update_add, map_add, map_add,
          map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply]
  have hadj : ∀ (w : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
      (f : ∀ i : Fin m, Fin n → AffineFun (K i)),
      piTensorDualPairing (fun _ : Fin n ↦ maxTensorPiSpace K)
        ((PiTensorProduct.congr fun _ : Fin n ↦ maxTensorPiDualEquiv K)
          (multipartiteReorderEquiv K n w))
        (⨂ₜ[ℝ] r, restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, f i r)) =
        pair w (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) := by
    intro w f
    refine w.induction_on (fun c u ↦ ?_)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    exact hadj_aux m le_rfl u (fun _ _ ↦ 0) (fun i hi ↦ absurd hi (not_le.mpr i.isLt)) f
  refine ⟨fun hz ↦ ⟨?_, fun f hf ↦ ?_⟩, fun hz ↦ ⟨?_, fun F hF ↦ ?_⟩⟩
  · have h1 := hz.1
    rw [show (⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (maxTensorPiSpace K)) =
      ⨂ₜ[ℝ] (_ : Fin n), restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)) by
        simp, hadj] at h1
    exact h1
  · rw [← hadj]
    exact hz.2 _ fun r x ↦ x.2.2 (fun i ↦ f i r) (fun i ↦ hf i r)
  · rw [show (⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (maxTensorPiSpace K)) =
      ⨂ₜ[ℝ] (_ : Fin n), restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, AffineFun.unitEffect (K i)) by
        simp, hadj]
    exact hz.1
  · have hmem_cone : ∀ r : Fin n,
        (restrictMaxTensorPiEquiv K).symm (F r) ∈ PointedCone.hull ℝ
          {g : ⨂[ℝ] (i : Fin m), AffineFun (K i) |
            ∃ (f : ∀ i : Fin m, AffineFun (K i)),
              (∀ i, f i ∈ AffineFun.posEffectCone (K i)) ∧ g = ⨂ₜ[ℝ] i, f i} := fun r ↦
      (restrictMaxTensorPiEquiv_mem_posEffectCone_iff K _).mp (by
        rw [LinearEquiv.apply_symm_apply]; exact hF r)
    have hexp : ∀ r : Fin n, ∃ (S : Finset (⨂[ℝ] (i : Fin m), AffineFun (K i)))
        (c : (⨂[ℝ] (i : Fin m), AffineFun (K i)) → ℝ)
        (f : (⨂[ℝ] (i : Fin m), AffineFun (K i)) → ∀ i : Fin m, AffineFun (K i)),
        (∀ g ∈ S, 0 ≤ c g) ∧
        (∀ g ∈ S, ∀ i, f g i ∈ AffineFun.posEffectCone (K i)) ∧
        F r = ∑ g ∈ S, c g • restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, f g i) := fun r ↦ by
      obtain ⟨c, hS, hc, hsum⟩ := PointedCone.mem_hull_set.mp (hmem_cone r)
      have hf_ex : ∀ g : ⨂[ℝ] (i : Fin m), AffineFun (K i),
          g ∈ c.support → ∃ f : ∀ i : Fin m, AffineFun (K i),
            (∀ i, f i ∈ AffineFun.posEffectCone (K i)) ∧ g = ⨂ₜ[ℝ] i, f i :=
        fun g hg ↦ hS hg
      classical
      let f : (⨂[ℝ] (i : Fin m), AffineFun (K i)) → ∀ i : Fin m, AffineFun (K i) :=
        fun g ↦ if hg : g ∈ c.support then (hf_ex g hg).choose
          else fun i ↦ AffineFun.unitEffect (K i)
      refine ⟨c.support, fun g ↦ c g, f, fun g _ ↦ hc g, fun g hg i ↦ ?_, ?_⟩
      · dsimp [f]; rw [dite_eq_left hg]; exact (hf_ex g hg).choose_spec.1 i
      · have hFr : F r = restrictMaxTensorPiEquiv K (∑ g ∈ c.support, c g • g) := by
          change ∑ g ∈ c.support, c g • g = _ at hsum
          rw [hsum, LinearEquiv.apply_symm_apply]
        rw [hFr, map_sum]
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        rw [map_smul]; congr 2; dsimp [f]; rw [dite_eq_left hg]; exact (hf_ex g hg).choose_spec.2
    choose S c f hc_nn hf_pos hF_eq using hexp
    have htF : (⨂ₜ[ℝ] r, F r) =
        ∑ p ∈ Fintype.piFinset S,
          (∏ r : Fin n, c r (p r)) •
            ⨂ₜ[ℝ] r, restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, f r (p r) i) := by
      conv_lhs => rw [show F = fun r ↦ ∑ g ∈ S r,
        c r g • restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, f r g i) from funext hF_eq]
      rw [(PiTensorProduct.tprod ℝ).map_sum_finset
        (fun r g ↦ c r g • restrictMaxTensorPiEquiv K (⨂ₜ[ℝ] i, f r g i)) S]
      exact Finset.sum_congr rfl fun p _ ↦
        (PiTensorProduct.tprod ℝ).map_smul_univ (fun r ↦ c r (p r)) _
    rw [htF, map_sum]
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hpS : ∀ r : Fin n, p r ∈ S r := Fintype.mem_piFinset.mp hp
    rw [map_smul, smul_eq_mul, hadj]
    exact mul_nonneg (Finset.prod_nonneg fun r _ ↦ hc_nn r (p r) (hpS r))
      (hz.2 (fun i r ↦ f r (p r) i) (fun i r ↦ hf_pos r (p r) (hpS r) i))

/-- Bipartite reordering isomorphism `𝒮_n :
(⨂^n A(K_A)^*) ⊗ (⨂^n A(K_B)^*) ≃ₗ[ℝ] ⨂^n (A(K_A)^* ⊗ A(K_B)^*)`. -/
noncomputable def bipartiteReorderEquiv (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ) :
    ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) ≃ₗ[ℝ]
      (⨂[ℝ] (_ : Fin n), (StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))) :=
  bipartiteReorderAux n (StrongDual ℝ (AffineFun K_A)) (StrongDual ℝ (AffineFun K_B))

@[simp]
theorem bipartiteReorderEquiv_tmul_tprod (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (u : Fin n → StrongDual ℝ (AffineFun K_A)) (v : Fin n → StrongDual ℝ (AffineFun K_B)) :
    bipartiteReorderEquiv K_A K_B n ((⨂ₜ[ℝ] r, u r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, v r)) =
      ⨂ₜ[ℝ] r, (u r ⊗ₜ[ℝ] v r) :=
  bipartiteReorderAux_tmul_tprod n (StrongDual ℝ (AffineFun K_A))
    (StrongDual ℝ (AffineFun K_B)) u v

@[simp]
theorem bipartiteReorderEquiv_symm_tprod (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (u : Fin n → StrongDual ℝ (AffineFun K_A)) (v : Fin n → StrongDual ℝ (AffineFun K_B)) :
    (bipartiteReorderEquiv K_A K_B n).symm (⨂ₜ[ℝ] r, (u r ⊗ₜ[ℝ] v r)) =
      (⨂ₜ[ℝ] r, u r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, v r) := by
  rw [LinearEquiv.symm_apply_eq, bipartiteReorderEquiv_tmul_tprod]

end Reordering

end PaperLib.Optimization.StateSpace
