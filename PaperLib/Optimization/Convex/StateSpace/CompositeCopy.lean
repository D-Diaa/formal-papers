module

public import PaperLib.Optimization.Convex.StateSpace.MaximalTensor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# Composite $n$-Copy State Spaces, Symmetries, Marginalization, and Polynomial Lifts

Foundational theory for composite multi-copy state spaces, permutation symmetries, partial-trace
marginalization, bi-affine and multipartite polynomial tensor lifts, and simplex-distribution
isomorphisms.

## Main definitions

* `PaperLib.Optimization.StateSpace.bipartiteCopyPairing`,
  `PaperLib.Optimization.StateSpace.bipartiteCopySet`,
  `PaperLib.Optimization.StateSpace.bipartiteCopySpace`,
  `PaperLib.Optimization.StateSpace.multipartiteCopyPairing`,
  `PaperLib.Optimization.StateSpace.multipartiteCopySet`,
  `PaperLib.Optimization.StateSpace.multipartiteCopySpace`: bipartite and multipartite $n$-copy
  maximal tensor products and pairings.
* `PaperLib.Optimization.StateSpace.permAction`,
  `PaperLib.Optimization.StateSpace.bipartitePermAction`,
  `PaperLib.Optimization.StateSpace.multipartitePermAction`: permutation actions on tensor copies.
* `PaperLib.Optimization.StateSpace.marginalMap`,
  `PaperLib.Optimization.StateSpace.bipartiteMarginal`,
  `PaperLib.Optimization.StateSpace.multipartiteMarginal`: marginalization (partial trace) maps.
* `PaperLib.Optimization.StateSpace.IsBiaffineOn`,
  `PaperLib.Optimization.StateSpace.biaffineTensorLift`,
  `PaperLib.Optimization.StateSpace.IsMultipartitePolyOn`,
  `PaperLib.Optimization.StateSpace.polyTensorLift`: bi-affine and polynomial tensor lifts.
* `PaperLib.Optimization.StateSpace.simplexPiTensorEquiv`,
  `PaperLib.Optimization.StateSpace.simplexMaxTensorEquiv`: simplex-distribution isomorphisms.

## Main results

* `PaperLib.Optimization.StateSpace.isCompact_bipartiteCopySet`,
  `PaperLib.Optimization.StateSpace.isCompact_multipartiteCopySet`,
  `PaperLib.Optimization.StateSpace.multipartiteReorderEquiv_mem_iff`: compactness and reordering.
* `PaperLib.Optimization.StateSpace.bipartiteMarginal_perm_invariant`,
  `PaperLib.Optimization.StateSpace.multipartiteMarginal_perm_invariant`: symmetry preservation.
* `PaperLib.Optimization.StateSpace.mem_maxTensorPow_stdSimplex_iff`,
  `PaperLib.Optimization.StateSpace.permAction_stdSimplex_basis`,
  `PaperLib.Optimization.StateSpace.marginalMap_stdSimplex_basis`,
  `PaperLib.Optimization.StateSpace.neg_tprodEvalState_notMem_maxTensorPi_stdSimplex`: simplex
  characterizations and basis formulas.

## References

* E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Springer, 1971.
  DOI: `10.1007/978-3-642-65009-3`.
* R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Springer, 2001. DOI: `10.1007/b76887`.
* I. Namioka and R. R. Phelps, *Tensor products of compact convex sets*, Pacific J. Math. **31**
  (1969), 469–480. DOI: `10.2140/pjm.1969.31.469`.
* C. M. Caves, C. A. Fuchs, and R. Schack, *Unknown quantum states: the quantum de Finetti
  representation*, J. Math. Phys. **43** (2002), 4537–4559. DOI: `10.1063/1.1494475`.
* J. Barrett and M. Leifer, *The de Finetti theorem for test spaces*, New J. Phys. **11** (2009),
  033024. DOI: `10.1088/1367-2630/11/3/033024`.
-/

public section

namespace PaperLib.Optimization.StateSpace

open scoped TensorProduct

/-! ### Composite $n$-copy state spaces -/

section CompositeCopySpaces

variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
variable {m : ℕ} {Y : Fin m → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)] [∀ i, TopologicalSpace (Y i)]

/-- Canonical pairing on `(⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
(⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))`. -/
@[expose] noncomputable def bipartiteCopyPairing (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    (n : ℕ) :
    ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) →ₗ[ℝ]
      ((⨂[ℝ] (_ : Fin n), AffineFun K_A) ⊗[ℝ] (⨂[ℝ] (_ : Fin n), AffineFun K_B)) →ₗ[ℝ] ℝ :=
  (TensorProduct.dualDistrib ℝ
      (⨂[ℝ] (_ : Fin n), AffineFun K_A) (⨂[ℝ] (_ : Fin n), AffineFun K_B)).comp
    (TensorProduct.map
      (piTensorDualPairing (fun _ : Fin n ↦ K_A))
      (piTensorDualPairing (fun _ : Fin n ↦ K_B)))

@[simp]
theorem bipartiteCopyPairing_tmul_tmul (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (zA : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A))
    (zB : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))
    (f : ⨂[ℝ] (_ : Fin n), AffineFun K_A) (g : ⨂[ℝ] (_ : Fin n), AffineFun K_B) :
    bipartiteCopyPairing K_A K_B n (zA ⊗ₜ[ℝ] zB) (f ⊗ₜ[ℝ] g) =
      piTensorDualPairing (fun _ : Fin n ↦ K_A) zA f *
        piTensorDualPairing (fun _ : Fin n ↦ K_B) zB g := by
  simp [bipartiteCopyPairing]

/-- Bipartite $n$-copy maximal tensor product `K_A^{⊗̂ n} ⊗̂ K_B^{⊗̂ n}`. -/
@[expose] noncomputable def bipartiteCopySet (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ) :
    Set ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) :=
  {z | bipartiteCopyPairing K_A K_B n z
      ((⨂ₜ[ℝ] _, AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (⨂ₜ[ℝ] _, AffineFun.unitEffect K_B)) = 1 ∧
    ∀ (f : Fin n → AffineFun K_A) (g : Fin n → AffineFun K_B),
      (∀ r, f r ∈ AffineFun.posEffectCone K_A) → (∀ r, g r ∈ AffineFun.posEffectCone K_B) →
        0 ≤ bipartiteCopyPairing K_A K_B n z ((⨂ₜ[ℝ] r, f r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, g r))}

lemma bipartiteCopySet_def (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ) :
    bipartiteCopySet K_A K_B n =
      {z | bipartiteCopyPairing K_A K_B n z
          ((⨂ₜ[ℝ] _, AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (⨂ₜ[ℝ] _, AffineFun.unitEffect K_B)) = 1 ∧
        ∀ (f : Fin n → AffineFun K_A) (g : Fin n → AffineFun K_B),
          (∀ r, f r ∈ AffineFun.posEffectCone K_A) → (∀ r, g r ∈ AffineFun.posEffectCone K_B) →
            0 ≤ bipartiteCopyPairing K_A K_B n z ((⨂ₜ[ℝ] r, f r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, g r))} := rfl

@[grind =]
lemma mem_bipartiteCopySet_iff {K_A : StateSpace X_A} {K_B : StateSpace X_B} {n : ℕ}
    {z : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))} :
    z ∈ bipartiteCopySet K_A K_B n ↔
      bipartiteCopyPairing K_A K_B n z
        ((⨂ₜ[ℝ] _, AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (⨂ₜ[ℝ] _, AffineFun.unitEffect K_B)) = 1 ∧
      ∀ (f : Fin n → AffineFun K_A) (g : Fin n → AffineFun K_B),
        (∀ r, f r ∈ AffineFun.posEffectCone K_A) → (∀ r, g r ∈ AffineFun.posEffectCone K_B) →
          0 ≤ bipartiteCopyPairing K_A K_B n z ((⨂ₜ[ℝ] r, f r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, g r)) := .rfl

/-- `bipartiteCopySet K_A K_B n` is nonempty. -/
theorem nonempty_bipartiteCopySet (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ) :
    (bipartiteCopySet K_A K_B n).Nonempty := by
  obtain ⟨zA, hzA⟩ := nonempty_maxTensorPow K_A n; obtain ⟨zB, hzB⟩ := nonempty_maxTensorPow K_B n
  exact ⟨zA ⊗ₜ[ℝ] zB, ⟨by simp [hzA.1, hzB.1], fun f g hf hg ↦ by
    rw [bipartiteCopyPairing_tmul_tmul]; exact mul_nonneg (hzA.2 f hf) (hzB.2 g hg)⟩⟩

/-- `bipartiteCopySet K_A K_B n` is convex over `ℝ`. -/
theorem convex_bipartiteCopySet (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ) :
    Convex ℝ (bipartiteCopySet K_A K_B n) := by
  rintro z₁ ⟨h1_u, h1_p⟩ z₂ ⟨h2_u, h2_p⟩ a b ha hb hab
  refine ⟨?_, fun f g hf hg ↦ ?_⟩
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h1_u, h2_u, mul_one, hab]
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h1_p f g hf hg)) (mul_nonneg hb (h2_p f g hf hg))

/-- Canonical pairing on
`⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))`. -/
@[expose] noncomputable def multipartiteCopyPairing (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ) :
    (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) →ₗ[ℝ]
      (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), AffineFun (K i)) →ₗ[ℝ] ℝ :=
  (PiTensorProduct.dualDistrib).comp
    (PiTensorProduct.map fun i ↦ piTensorDualPairing (fun _ : Fin n ↦ K i))

/-- Evaluation of `multipartiteCopyPairing` on pure nested tensor products. -/
theorem multipartiteCopyPairing_tprod_tprod (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    (u : ∀ i : Fin m, Fin n → StrongDual ℝ (AffineFun (K i)))
    (f : ∀ i : Fin m, Fin n → AffineFun (K i)) :
    multipartiteCopyPairing K n (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
      ∏ i : Fin m, ∏ r : Fin n, u i r (f i r) := by
  simp [multipartiteCopyPairing]

@[simp]
theorem multipartiteCopyPairing_tprod (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    (z : ∀ i : Fin m, ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
    (f : ∀ i : Fin m, ⨂[ℝ] (_ : Fin n), AffineFun (K i)) :
    multipartiteCopyPairing K n (⨂ₜ[ℝ] i, z i) (⨂ₜ[ℝ] i, f i) =
      ∏ i : Fin m, piTensorDualPairing (fun _ : Fin n ↦ K i) (z i) (f i) := by
  simp [multipartiteCopyPairing]

/-- Multipartite $n$-copy maximal tensor product `⨂̂_{i=1}^m K_i^{⊗̂ n}`. -/
@[expose] noncomputable def multipartiteCopySet (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ) :
    Set (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) :=
  {z | multipartiteCopyPairing K n z
      (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] _, AffineFun.unitEffect (K i)) = 1 ∧
    ∀ f : ∀ i : Fin m, Fin n → AffineFun (K i),
      (∀ i r, f i r ∈ AffineFun.posEffectCone (K i)) →
        0 ≤ multipartiteCopyPairing K n z (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r)}

lemma multipartiteCopySet_def (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ) :
    multipartiteCopySet K n =
      {z | multipartiteCopyPairing K n z
          (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] _, AffineFun.unitEffect (K i)) = 1 ∧
        ∀ f : ∀ i : Fin m, Fin n → AffineFun (K i),
          (∀ i r, f i r ∈ AffineFun.posEffectCone (K i)) →
            0 ≤ multipartiteCopyPairing K n z (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r)} := rfl

@[grind =]
lemma mem_multipartiteCopySet_iff {K : ∀ i : Fin m, StateSpace (Y i)} {n : ℕ}
    {z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))} :
    z ∈ multipartiteCopySet K n ↔
      multipartiteCopyPairing K n z
        (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] _, AffineFun.unitEffect (K i)) = 1 ∧
      ∀ f : ∀ i : Fin m, Fin n → AffineFun (K i),
        (∀ i r, f i r ∈ AffineFun.posEffectCone (K i)) →
          0 ≤ multipartiteCopyPairing K n z (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) := .rfl

/-- `multipartiteCopySet K n` is nonempty. -/
theorem nonempty_multipartiteCopySet (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ) :
    (multipartiteCopySet K n).Nonempty := by
  have hz : ∀ i : Fin m, (maxTensorPow (K i) n).Nonempty := fun i ↦ nonempty_maxTensorPow (K i) n
  choose z hz using hz
  refine ⟨⨂ₜ[ℝ] i, z i, ⟨?_, fun f hf ↦ ?_⟩⟩
  · simp only [multipartiteCopyPairing, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.dualDistrib_apply]
    exact Finset.prod_eq_one fun i _ ↦ (hz i).1
  · simp only [multipartiteCopyPairing, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.dualDistrib_apply]
    exact Finset.prod_nonneg fun i _ ↦ (hz i).2 (f i) (hf i)

/-- `multipartiteCopySet K n` is convex over `ℝ`. -/
theorem convex_multipartiteCopySet (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ) :
    Convex ℝ (multipartiteCopySet K n) := by
  rintro z₁ ⟨h1_u, h1_p⟩ z₂ ⟨h2_u, h2_p⟩ a b ha hb hab
  refine ⟨?_, fun f hf ↦ ?_⟩
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h1_u, h2_u, mul_one, hab]
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h1_p f hf)) (mul_nonneg hb (h2_p f hf))

section CompositeCopyCompact

private noncomputable def dualBasisStrongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) : Module.Basis ι ℝ (StrongDual ℝ E) :=
  b.dualBasis.map (strongDualLinearEquiv E).symm

private lemma dualBasisStrongDual_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (j k : ι) :
    dualBasisStrongDual b j (b k) = if j = k then 1 else 0 := by
  have h1 : (strongDualLinearEquiv E) (dualBasisStrongDual b j) = b.dualBasis j := by
    dsimp [dualBasisStrongDual]
    rw [LinearEquiv.apply_symm_apply]
  have h2 : (dualBasisStrongDual b j) (b k) = b.dualBasis j (b k) :=
    congrFun (congrArg DFunLike.coe h1) (b k)
  rw [h2, Module.Basis.dualBasis_apply_self]
  by_cases h : j = k <;> simp [h, eq_comm]

private lemma isClosed_dualSlice {W α : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    [FiniteDimensional ℝ W] (L₀ : W →ₗ[ℝ] ℝ) (P : α → Prop) (L : α → W →ₗ[ℝ] ℝ) :
    IsClosed {z : W | L₀ z = 1 ∧ ∀ a, P a → 0 ≤ L a z} := by
  rw [show {z : W | L₀ z = 1 ∧ ∀ a, P a → 0 ≤ L a z} =
      {z | L₀ z = 1} ∩ ⋂ (a : α) (_ : P a), {z | 0 ≤ L a z} by ext; simp]
  exact (isClosed_eq L₀.continuous_of_finiteDimensional continuous_const).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (L a).continuous_of_finiteDimensional)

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
          conv_lhs => rw [← B.sum_repr z, map_sum]
          simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            he_dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = z := B.sum_repr z

variable [FiniteDimensional ℝ X_A] [T2Space X_A] [IsTopologicalAddGroup X_A] [ContinuousSMul ℝ X_A]
  [FiniteDimensional ℝ X_B] [T2Space X_B] [IsTopologicalAddGroup X_B] [ContinuousSMul ℝ X_B]
  [∀ i, FiniteDimensional ℝ (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, IsTopologicalAddGroup (Y i)] [∀ i, ContinuousSMul ℝ (Y i)]

/-- Compactness of `bipartiteCopySet K_A K_B n`. -/
theorem isCompact_bipartiteCopySet
    (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    [instTop : TopologicalSpace (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))]
    [instT2 : T2Space (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))]
    [instTopAdd : IsTopologicalAddGroup (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))]
    [instContSMul : ContinuousSMul ℝ (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))] :
    IsCompact (bipartiteCopySet K_A K_B n) := by
  classical
  have hposA := exists_posEffect_basis_sum_eq_unitEffect K_A
  have hposB := exists_posEffect_basis_sum_eq_unitEffect K_B
  let bA : Module.Basis (Fin (Module.finrank ℝ (AffineFun K_A))) ℝ (AffineFun K_A) :=
    hposA.2.choose
  let bB : Module.Basis (Fin (Module.finrank ℝ (AffineFun K_B))) ℝ (AffineFun K_B) :=
    hposB.2.choose
  let B := (Basis.piTensorProduct fun _ : Fin n ↦ dualBasisStrongDual bA).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ dualBasisStrongDual bB)
  have _ : FiniteDimensional ℝ ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) :=
    Module.Finite.of_basis B
  have hcl : IsClosed (bipartiteCopySet K_A K_B n) := by
    convert isClosed_dualSlice ((bipartiteCopyPairing K_A K_B n).flip
        ((⨂ₜ[ℝ] _, AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (⨂ₜ[ℝ] _, AffineFun.unitEffect K_B)))
      (fun fg : (Fin n → AffineFun K_A) × (Fin n → AffineFun K_B) ↦
        (∀ r, fg.1 r ∈ AffineFun.posEffectCone K_A) ∧ (∀ r, fg.2 r ∈ AffineFun.posEffectCone K_B))
      (fun fg ↦ (bipartiteCopyPairing K_A K_B n).flip
        ((⨂ₜ[ℝ] r, fg.1 r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, fg.2 r))) using 1
    ext z
    simp [bipartiteCopySet]
  refine isCompact_dual_basis_slice (bipartiteCopyPairing K_A K_B n) (bipartiteCopySet K_A K_B n)
    hcl B (fun p ↦ (⨂ₜ[ℝ] r, bA (p.1 r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, bB (p.2 r))) ?_
    (fun z hz p ↦ hz.2 (fun r ↦ bA (p.1 r)) (fun r ↦ bB (p.2 r))
      (fun r ↦ hposA.2.choose_spec.2.1 (p.1 r)) (fun r ↦ hposB.2.choose_spec.2.1 (p.2 r)))
    fun z hz ↦ ?_
  · intro p q
    dsimp [B]
    rw [Module.Basis.tensorProduct_apply, bipartiteCopyPairing_tmul_tmul,
      Basis.piTensorProduct_apply, Basis.piTensorProduct_apply,
      piTensorDualPairing_tprod_tprod, piTensorDualPairing_tprod_tprod]
    simp only [dualBasisStrongDual_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        obtain ⟨r₀, hr₀⟩ : ∃ r, p.2 r ≠ q.2 r := by
          by_contra hall; push Not at hall; exact h2 (funext hall)
        rw [mul_comm, Finset.prod_eq_zero (M₀ := ℝ) (Finset.mem_univ r₀) (by simp [hr₀]),
          zero_mul]
      · obtain ⟨r₀, hr₀⟩ : ∃ r, p.1 r ≠ q.1 r := by
          by_contra hall; push Not at hall; exact h1 (funext hall)
        rw [Finset.prod_eq_zero (M₀ := ℝ) (Finset.mem_univ r₀) (by simp [hr₀]), zero_mul]
  · have hsumA : ∑ p : Fin n → Fin (Module.finrank ℝ (AffineFun K_A)),
        (⨂ₜ[ℝ] r, bA (p r)) = ⨂ₜ[ℝ] _, AffineFun.unitEffect K_A := by
      have hbA : ∑ j, bA j = AffineFun.unitEffect K_A := hposA.2.choose_spec.2.2
      have hms := (PiTensorProduct.tprod ℝ : (Fin n → AffineFun K_A) →ₘₗ[ℝ]
        ⨂[ℝ] (_ : Fin n), AffineFun K_A).map_sum_finset (fun _ j ↦ bA j) (fun _ ↦ Finset.univ)
      simpa [hbA, Fintype.piFinset_univ] using hms.symm
    have hsumB : ∑ q : Fin n → Fin (Module.finrank ℝ (AffineFun K_B)),
        (⨂ₜ[ℝ] r, bB (q r)) = ⨂ₜ[ℝ] _, AffineFun.unitEffect K_B := by
      have hbB : ∑ k, bB k = AffineFun.unitEffect K_B := hposB.2.choose_spec.2.2
      have hms := (PiTensorProduct.tprod ℝ : (Fin n → AffineFun K_B) →ₘₗ[ℝ]
        ⨂[ℝ] (_ : Fin n), AffineFun K_B).map_sum_finset (fun _ k ↦ bB k) (fun _ ↦ Finset.univ)
      simpa [hbB, Fintype.piFinset_univ] using hms.symm
    have hsum_tmul : ∑ p : (Fin n → Fin (Module.finrank ℝ (AffineFun K_A))) ×
        (Fin n → Fin (Module.finrank ℝ (AffineFun K_B))),
        (⨂ₜ[ℝ] r, bA (p.1 r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, bB (p.2 r)) =
        (⨂ₜ[ℝ] _, AffineFun.unitEffect K_A) ⊗ₜ[ℝ] (⨂ₜ[ℝ] _, AffineFun.unitEffect K_B) := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : Fin n → Fin (Module.finrank ℝ (AffineFun K_A)),
          (∑ y : Fin n → Fin (Module.finrank ℝ (AffineFun K_B)),
            (⨂ₜ[ℝ] r, bA (x r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, bB (y r))) =
            (⨂ₜ[ℝ] r, bA (x r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] _, AffineFun.unitEffect K_B) := fun x ↦ by
        rw [← TensorProduct.tmul_sum, hsumB]
      simp_rw [h1]
      rw [← TensorProduct.sum_tmul, hsumA]
    rw [← map_sum, hsum_tmul, hz.1]

/-- Bipartite $n$-copy maximal tensor product bundled as a `StateSpace`. -/
@[expose] noncomputable def bipartiteCopySpace
    (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    [instTop : TopologicalSpace (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))]
    [instT2 : T2Space (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))]
    [instTopAdd : IsTopologicalAddGroup (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))]
    [instContSMul : ContinuousSMul ℝ (TensorProduct ℝ
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_A))
      (PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun K_B)))] :
    StateSpace ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) where
  carrier := bipartiteCopySet K_A K_B n
  nonempty' := nonempty_bipartiteCopySet K_A K_B n
  isCompact' := isCompact_bipartiteCopySet K_A K_B n
  convex' := convex_bipartiteCopySet K_A K_B n

/-- Compactness of `multipartiteCopySet K n`. -/
theorem isCompact_multipartiteCopySet
    (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    [instTop : TopologicalSpace (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))]
    [instT2 : T2Space (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))]
    [instTopAdd : IsTopologicalAddGroup (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))]
    [instContSMul : ContinuousSMul ℝ (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))] :
    IsCompact (multipartiteCopySet K n) := by
  classical
  have hpos := fun i : Fin m ↦ exists_posEffect_basis_sum_eq_unitEffect (K i)
  let d : Fin m → ℕ := fun i ↦ Module.finrank ℝ (AffineFun (K i))
  let b : ∀ i : Fin m, Module.Basis (Fin (d i)) ℝ (AffineFun (K i)) := fun i ↦ (hpos i).2.choose
  let ι := ∀ i : Fin m, Fin n → Fin (d i)
  let B := Basis.piTensorProduct fun i ↦
    Basis.piTensorProduct fun _ : Fin n ↦ dualBasisStrongDual (b i)
  have _ : FiniteDimensional ℝ
      (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) :=
    Module.Finite.of_basis B
  refine isCompact_dual_basis_slice (multipartiteCopyPairing K n) (multipartiteCopySet K n)
    (isClosed_dualSlice ((multipartiteCopyPairing K n).flip
        (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] _, AffineFun.unitEffect (K i)))
      (fun f : ∀ i : Fin m, Fin n → AffineFun (K i) ↦
        ∀ i r, f i r ∈ AffineFun.posEffectCone (K i))
      (fun f ↦ (multipartiteCopyPairing K n).flip (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r)))
    B (fun p : ι ↦ ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (p i r)) ?_
    (fun z hz p ↦ hz.2 (fun i r ↦ b i (p i r)) fun i r ↦ (hpos i).2.choose_spec.2.1 (p i r))
    fun z hz ↦ ?_
  · intro p q
    simp only [B, Basis.piTensorProduct_apply, multipartiteCopyPairing_tprod_tprod,
      dualBasisStrongDual_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      obtain ⟨i₀, r₀, hir⟩ : ∃ (i : Fin m) (r : Fin n), p i r ≠ q i r := by
        by_contra hall; push Not at hall; exact hpq (funext fun i ↦ funext fun r ↦ hall i r)
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hir))
  · have hsum_i : ∀ i : Fin m,
        ∑ q : Fin n → Fin (d i), (⨂ₜ[ℝ] r, b i (q r)) =
          ⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (K i) := fun i ↦ by
      have hbi : ∑ j, b i j = AffineFun.unitEffect (K i) := (hpos i).2.choose_spec.2.2
      have hms := (PiTensorProduct.tprod ℝ : (Fin n → AffineFun (K i)) →ₘₗ[ℝ]
        ⨂[ℝ] (_ : Fin n), AffineFun (K i)).map_sum_finset (fun _ j ↦ b i j) (fun _ ↦ Finset.univ)
      simpa [hbi, Fintype.piFinset_univ] using hms.symm
    have hsum_all : ∑ p : ι, (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (p i r)) =
        ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (K i) := by
      have hms := (PiTensorProduct.tprod ℝ :
        (∀ i : Fin m, ⨂[ℝ] (_ : Fin n), AffineFun (K i)) →ₘₗ[ℝ]
          ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), AffineFun (K i)).map_sum_finset
            (fun i (q : Fin n → Fin (d i)) ↦ ⨂ₜ[ℝ] r, b i (q r)) (fun _ ↦ Finset.univ)
      have hsum_i_eq : (fun i ↦ ∑ q : Fin n → Fin (d i), ⨂ₜ[ℝ] r, b i (q r)) =
          fun i ↦ ⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (K i) := funext hsum_i
      rw [hsum_i_eq] at hms
      simpa [Fintype.piFinset_univ] using hms.symm
    rw [← map_sum, hsum_all, hz.1]

/-- Multipartite $n$-copy maximal tensor product bundled as a `StateSpace`. -/
@[expose] noncomputable def multipartiteCopySpace
    (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    [instTop : TopologicalSpace (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))]
    [instT2 : T2Space (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))]
    [instTopAdd : IsTopologicalAddGroup (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))]
    [instContSMul : ContinuousSMul ℝ (PiTensorProduct ℝ fun i ↦
      PiTensorProduct ℝ fun _ : Fin n ↦ StrongDual ℝ (AffineFun (K i)))] :
    StateSpace (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) where
  carrier := multipartiteCopySet K n
  nonempty' := nonempty_multipartiteCopySet K n
  isCompact' := isCompact_multipartiteCopySet K n
  convex' := convex_multipartiteCopySet K n

/-- `multipartiteReorderEquiv K n` (transported along `maxTensorPiDualEquiv K`) identifies
`multipartiteCopySet K n` with `maxTensorPow (maxTensorPiSpace K) n`. -/
theorem multipartiteReorderEquiv_mem_iff
    (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    [instTop : TopologicalSpace (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [instT2 : T2Space (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [instTopAdd : IsTopologicalAddGroup
      (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    [instContSMul : ContinuousSMul ℝ
      (PiTensorProduct ℝ fun i ↦ StrongDual ℝ (AffineFun (K i)))]
    (z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) :
    (PiTensorProduct.congr fun _ : Fin n ↦ maxTensorPiDualEquiv K)
        (multipartiteReorderEquiv K n z) ∈ maxTensorPow (maxTensorPiSpace K) n ↔
      z ∈ multipartiteCopySet K n :=
  multipartiteReorderEquiv_mem_maxTensorPow_iff K n z

end CompositeCopyCompact

end CompositeCopySpaces

/-! ### Independent permutation operators -/

section Permutations

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
variable {m : ℕ} {Y : Fin m → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)] [∀ i, TopologicalSpace (Y i)]

/-- Permutation action `S_σ^K` on `⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)`, sending
`⨂ₜ[ℝ] r, u r` to `⨂ₜ[ℝ] r, u (σ⁻¹ r)`. -/
noncomputable def permAction (K : StateSpace X) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) ≃ₗ[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) :=
  PiTensorProduct.reindex ℝ (fun _ : Fin n ↦ StrongDual ℝ (AffineFun K)) σ

@[simp]
theorem permAction_tprod (K : StateSpace X) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (u : Fin n → StrongDual ℝ (AffineFun K)) :
    permAction K n σ (⨂ₜ[ℝ] r, u r) = ⨂ₜ[ℝ] r, u (σ⁻¹ r) := by
  simp [permAction]

/-- Group multiplication law for `permAction`. -/
theorem permAction_mul (K : StateSpace X) (n : ℕ) (σ τ : Equiv.Perm (Fin n))
    (z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) :
    permAction K n (σ * τ) z = permAction K n σ (permAction K n τ z) := by
  dsimp [permAction]; rw [Equiv.Perm.mul_def, ← PiTensorProduct.reindex_reindex]

@[simp]
theorem permAction_one (K : StateSpace X) (n : ℕ) : permAction K n 1 = LinearEquiv.refl ℝ _ := by
  refine LinearEquiv.ext fun z ↦ z.induction_on (fun c u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp [permAction, Equiv.Perm.one_def]

/-- Adjointness of `permAction` under `piTensorDualPairing`. -/
theorem piTensorDualPairing_permAction (K : StateSpace X) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) (f : Fin n → AffineFun K) :
    piTensorDualPairing (fun _ : Fin n ↦ K) (permAction K n σ z) (⨂ₜ[ℝ] r, f r) =
      piTensorDualPairing (fun _ : Fin n ↦ K) z (⨂ₜ[ℝ] r, f (σ r)) := by
  refine z.induction_on (fun r u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, permAction_tprod,
    piTensorDualPairing_tprod_tprod]
  congr 1
  refine (Equiv.prod_comp σ fun i ↦ u (σ⁻¹ i) (f i)).symm.trans ?_
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Equiv.Perm.inv_def]

/-- `permAction K n σ` preserves `maxTensorPow K n`. -/
theorem permAction_mem (K : StateSpace X) (n : ℕ) (σ : Equiv.Perm (Fin n))
    {z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)} (hz : z ∈ maxTensorPow K n) :
    permAction K n σ z ∈ maxTensorPow K n :=
  ⟨by rw [piTensorDualPairing_permAction]; exact hz.1,
    fun f hf ↦ by rw [piTensorDualPairing_permAction]; exact hz.2 _ fun r ↦ hf (σ r)⟩

/-- Bipartite independent permutation action `S_σ^{K_A} ⊗ S_τ^{K_B}`. -/
noncomputable def bipartitePermAction (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (σ τ : Equiv.Perm (Fin n)) :
    ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) ≃ₗ[ℝ]
      ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
        (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) :=
  TensorProduct.congr (permAction K_A n σ) (permAction K_B n τ)

@[simp]
theorem bipartitePermAction_tmul (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (σ τ : Equiv.Perm (Fin n))
    (zA : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A))
    (zB : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B)) :
    bipartitePermAction K_A K_B n σ τ (zA ⊗ₜ[ℝ] zB) =
      (permAction K_A n σ zA) ⊗ₜ[ℝ] (permAction K_B n τ zB) := by
  simp [bipartitePermAction]

/-- Action of `bipartitePermAction` on pure nested tensor products. -/
theorem bipartitePermAction_tmul_tprod (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (σ τ : Equiv.Perm (Fin n))
    (u : Fin n → StrongDual ℝ (AffineFun K_A)) (v : Fin n → StrongDual ℝ (AffineFun K_B)) :
    bipartitePermAction K_A K_B n σ τ ((⨂ₜ[ℝ] r, u r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, v r)) =
      (⨂ₜ[ℝ] r, u (σ⁻¹ r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, v (τ⁻¹ r)) := by
  simp [bipartitePermAction]

/-- Group multiplication law for `bipartitePermAction`. -/
theorem bipartitePermAction_mul (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n))
    (z : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) :
    bipartitePermAction K_A K_B n (σ₁ * σ₂) (τ₁ * τ₂) z =
      bipartitePermAction K_A K_B n σ₁ τ₁ (bipartitePermAction K_A K_B n σ₂ τ₂ z) := by
  refine TensorProduct.inductionOn z (fun a b ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp [bipartitePermAction, permAction_mul]

@[simp]
theorem bipartitePermAction_one (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ) :
    bipartitePermAction K_A K_B n 1 1 = LinearEquiv.refl ℝ _ := by
  ext z
  refine TensorProduct.inductionOn z (fun a b ↦ by simp [bipartitePermAction])
    (fun x y hx hy ↦ by simp [hx, hy])

/-- `bipartitePermAction K_A K_B n σ τ` preserves `bipartiteCopySet K_A K_B n`. -/
theorem bipartitePermAction_mem (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ)
    (σ τ : Equiv.Perm (Fin n))
    {z : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))}
    (hz : z ∈ bipartiteCopySet K_A K_B n) :
    bipartitePermAction K_A K_B n σ τ z ∈ bipartiteCopySet K_A K_B n := by
  have hadj : ∀ (w : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B)))
      (f : Fin n → AffineFun K_A) (g : Fin n → AffineFun K_B),
      bipartiteCopyPairing K_A K_B n (bipartitePermAction K_A K_B n σ τ w)
        ((⨂ₜ[ℝ] r, f r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, g r)) =
        bipartiteCopyPairing K_A K_B n w ((⨂ₜ[ℝ] r, f (σ r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, g (τ r))) := by
    intro w f g
    refine TensorProduct.inductionOn w (fun a b ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
    simp [bipartitePermAction, piTensorDualPairing_permAction]
  refine ⟨by rw [hadj]; exact hz.1, fun f g hf hg ↦ ?_⟩
  rw [hadj]; exact hz.2 _ _ (fun r ↦ hf (σ r)) (fun r ↦ hg (τ r))

/-- Multipartite independent permutation action `⨂_{i=1}^m S_{σ_i}^{K_i}`. -/
noncomputable def multipartitePermAction (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    (σ : Fin m → Equiv.Perm (Fin n)) :
    (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) ≃ₗ[ℝ]
      (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) :=
  PiTensorProduct.congr fun i ↦ permAction (K i) n (σ i)

@[simp]
theorem multipartitePermAction_tprod (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    (σ : Fin m → Equiv.Perm (Fin n))
    (z : ∀ i : Fin m, ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) :
    multipartitePermAction K n σ (⨂ₜ[ℝ] i, z i) =
      ⨂ₜ[ℝ] i, permAction (K i) n (σ i) (z i) := by
  simp [multipartitePermAction]

/-- Action of `multipartitePermAction` on pure nested tensor products. -/
theorem multipartitePermAction_tprod_tprod (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    (σ : Fin m → Equiv.Perm (Fin n)) (u : ∀ i : Fin m, Fin n → StrongDual ℝ (AffineFun (K i))) :
    multipartitePermAction K n σ (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r) =
      ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i ((σ i)⁻¹ r) := by
  simp [multipartitePermAction]

/-- Group multiplication law for `multipartitePermAction`. -/
theorem multipartitePermAction_mul (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    (σ τ : Fin m → Equiv.Perm (Fin n))
    (z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) :
    multipartitePermAction K n (σ * τ) z =
      multipartitePermAction K n σ (multipartitePermAction K n τ z) := by
  refine z.induction_on (fun r u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp only [map_smul, multipartitePermAction, PiTensorProduct.congr_tprod, Pi.mul_apply,
    permAction_mul]

@[simp]
theorem multipartitePermAction_one (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ) :
    multipartitePermAction K n 1 = LinearEquiv.refl ℝ _ := by
  refine LinearEquiv.ext fun z ↦ z.induction_on (fun c u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp [multipartitePermAction, PiTensorProduct.congr_tprod]

/-- `multipartitePermAction K n σ` preserves `multipartiteCopySet K n`. -/
theorem multipartitePermAction_mem (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ)
    (σ : Fin m → Equiv.Perm (Fin n))
    {z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hz : z ∈ multipartiteCopySet K n) :
    multipartitePermAction K n σ z ∈ multipartiteCopySet K n := by
  have hadj : ∀ (w : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
      (f : ∀ i : Fin m, Fin n → AffineFun (K i)),
      multipartiteCopyPairing K n (multipartitePermAction K n σ w) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
        multipartiteCopyPairing K n w (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i (σ i r)) := by
    intro w f
    refine w.induction_on (fun r u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, multipartitePermAction,
      PiTensorProduct.congr_tprod, multipartiteCopyPairing, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ piTensorDualPairing_permAction (K i) n (σ i) _ _
  refine ⟨by rw [hadj]; exact hz.1, fun f hf ↦ ?_⟩
  rw [hadj]; exact hz.2 _ fun i r ↦ hf i (σ i r)

end Permutations

/-! ### Marginalization and partial trace maps -/

section Marginalization

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
variable {m : ℕ} {Y : Fin m → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)] [∀ i, TopologicalSpace (Y i)]

private lemma prod_filter_ge_update {n k : ℕ} [DecidableEq (Fin n)]
    [DecidablePred fun r : Fin n ↦ k ≤ r.1]
    (u : Fin n → ℝ) (r₀ : Fin n) (x : ℝ) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), Function.update u r₀ x r) =
      if k ≤ r₀.1 then
        x * ∏ r ∈ (Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1)).erase r₀, u r
      else
        ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), u r := by
  let S := Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1)
  by_cases hr₀ : k ≤ r₀.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr₀ h,
      ← Finset.mul_prod_erase S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr₀]
    exact Finset.prod_congr rfl fun r hr ↦ by
      have hne : r ≠ r₀ := fun h ↦ hr₀ (h ▸ (Finset.mem_filter.mp hr).2)
      rw [Function.update_of_ne hne]

private lemma tprod_lt_update {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k n : ℕ} [DecidableEq (Fin n)] (hkn : k ≤ n) (u : Fin n → E) (r₀ : Fin n) (x : E) :
    (⨂ₜ[ℝ] (r : Fin k), Function.update u r₀ x ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) =
      if hr₀ : r₀.1 < k then
        (PiTensorProduct.tprod ℝ) (Function.update
          (fun r : Fin k ↦ u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) ⟨r₀.1, hr₀⟩ x)
      else
        ⨂ₜ[ℝ] (r : Fin k), u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ := by
  split_ifs with hr₀
  · congr 1; ext r; by_cases hr : r = ⟨r₀.1, hr₀⟩
    · subst hr; simp
    · have hne : (⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ : Fin n) ≠ r₀ := fun h ↦
        hr (Fin.ext (Fin.mk.inj h))
      rw [Function.update_of_ne hne, Function.update_of_ne hr]
  · congr 1; ext r
    have hne : (⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ : Fin n) ≠ r₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]

private noncomputable def marginalMultilinear (K : StateSpace X) {k n : ℕ} (hkn : k ≤ n) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ StrongDual ℝ (AffineFun K))
      (⨂[ℝ] (_ : Fin k), StrongDual ℝ (AffineFun K)) where
  toFun u :=
    (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), u r (AffineFun.unitEffect K)) •
      ⨂ₜ[ℝ] (r : Fin k), u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩
  map_update_add' u r₀ v w := by
    have hupd : ∀ x : StrongDual ℝ (AffineFun K),
        (fun r ↦ Function.update u r₀ x r (AffineFun.unitEffect K)) =
          Function.update (fun r ↦ u r (AffineFun.unitEffect K)) r₀ (x (AffineFun.unitEffect K)) :=
      fun x ↦ by ext r; by_cases h : r = r₀ <;> simp [h]
    have hpf : ∀ (u' : Fin n → ℝ) (x : ℝ),
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), Function.update u' r₀ x r) =
          if k ≤ r₀.1 then
            x * ∏ r ∈ (Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1)).erase r₀, u' r
          else
            ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), u' r :=
      fun u' x ↦ prod_filter_ge_update u' r₀ x
    have htp : ∀ x : StrongDual ℝ (AffineFun K),
        (⨂ₜ[ℝ] (r : Fin k), Function.update u r₀ x ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) =
          if hr₀ : r₀.1 < k then
            (PiTensorProduct.tprod ℝ) (Function.update
              (fun r : Fin k ↦ u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) ⟨r₀.1, hr₀⟩ x)
          else
            ⨂ₜ[ℝ] (r : Fin k), u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ :=
      fun x ↦ tprod_lt_update hkn u r₀ x
    rw [hupd, hupd, hupd, hpf, hpf, hpf, htp, htp, htp]
    by_cases hr₀ : k ≤ r₀.1
    · have hnot : ¬ r₀.1 < k := Nat.not_lt.mpr hr₀
      simp [hr₀, hnot, add_apply, add_mul, add_smul]
    · have hlt : r₀.1 < k := Nat.lt_of_not_ge hr₀
      simp [hr₀, hlt, (PiTensorProduct.tprod ℝ).map_update_add, smul_add]
  map_update_smul' u r₀ c v := by
    have hupd : ∀ x : StrongDual ℝ (AffineFun K),
        (fun r ↦ Function.update u r₀ x r (AffineFun.unitEffect K)) =
          Function.update (fun r ↦ u r (AffineFun.unitEffect K)) r₀ (x (AffineFun.unitEffect K)) :=
      fun x ↦ by ext r; by_cases h : r = r₀ <;> simp [h]
    have hpf : ∀ (u' : Fin n → ℝ) (x : ℝ),
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), Function.update u' r₀ x r) =
          if k ≤ r₀.1 then
            x * ∏ r ∈ (Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1)).erase r₀, u' r
          else
            ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), u' r :=
      fun u' x ↦ prod_filter_ge_update u' r₀ x
    have htp : ∀ x : StrongDual ℝ (AffineFun K),
        (⨂ₜ[ℝ] (r : Fin k), Function.update u r₀ x ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) =
          if hr₀ : r₀.1 < k then
            (PiTensorProduct.tprod ℝ) (Function.update
              (fun r : Fin k ↦ u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) ⟨r₀.1, hr₀⟩ x)
          else
            ⨂ₜ[ℝ] (r : Fin k), u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ :=
      fun x ↦ tprod_lt_update hkn u r₀ x
    rw [hupd, hupd, hpf, hpf, htp, htp]
    by_cases hr₀ : k ≤ r₀.1
    · have hnot : ¬ r₀.1 < k := Nat.not_lt.mpr hr₀
      simp [hr₀, hnot, smul_apply, smul_eq_mul, mul_assoc, smul_smul]
    · have hlt : r₀.1 < k := Nat.lt_of_not_ge hr₀
      simp only [hr₀, hlt, ite_false, ↓reduceDIte, (PiTensorProduct.tprod ℝ).map_update_smul,
        smul_smul, mul_comm]

/-- Single-party marginalization (partial trace) `R_{n, k}^K`, evaluating `AffineFun.unitEffect K`
on tensor factors at indices `≥ k`. -/
noncomputable def marginalMap (K : StateSpace X) {k n : ℕ} (hkn : k ≤ n) :
    (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) →ₗ[ℝ]
      (⨂[ℝ] (_ : Fin k), StrongDual ℝ (AffineFun K)) :=
  PiTensorProduct.lift (marginalMultilinear K hkn)

@[simp]
theorem marginalMap_tprod (K : StateSpace X) {k n : ℕ} (hkn : k ≤ n)
    (u : Fin n → StrongDual ℝ (AffineFun K)) :
    marginalMap K hkn (⨂ₜ[ℝ] r, u r) =
      (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), u r (AffineFun.unitEffect K)) •
        ⨂ₜ[ℝ] (r : Fin k), u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ := by
  simp [marginalMap, marginalMultilinear]

private def padUnitEffect (K : StateSpace X) (k n : ℕ)
    (f : Fin k → AffineFun K) (r : Fin n) : AffineFun K :=
  if hr : r.1 < k then f ⟨r.1, hr⟩ else AffineFun.unitEffect K

private lemma padUnitEffect_mem_posEffectCone {K : StateSpace X} (k n : ℕ)
    {f : Fin k → AffineFun K} (hf : ∀ r, f r ∈ AffineFun.posEffectCone K) (r : Fin n) :
    padUnitEffect K k n f r ∈ AffineFun.posEffectCone K := by
  dsimp [padUnitEffect]; split_ifs with hr
  · exact hf _
  · exact AffineFun.unitEffect_mem_posEffectCone K

/-- Adjointness of `marginalMap` under `piTensorDualPairing`. -/
theorem piTensorDualPairing_marginalMap (K : StateSpace X) {k n : ℕ} (hkn : k ≤ n)
    (z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) (f : Fin k → AffineFun K) :
    piTensorDualPairing (fun _ : Fin k ↦ K) (marginalMap K hkn z) (⨂ₜ[ℝ] r, f r) =
      piTensorDualPairing (fun _ : Fin n ↦ K) z
        (⨂ₜ[ℝ] r, if hr : r.1 < k then f ⟨r.1, hr⟩ else AffineFun.unitEffect K) := by
  refine z.induction_on (fun c u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, marginalMap_tprod,
    piTensorDualPairing_tprod_tprod]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n ↦ k ≤ r.1)]; congr 1
  · exact Finset.prod_congr rfl fun r hr ↦ by
      simp [Nat.not_lt.mpr (Finset.mem_filter.mp hr).2]
  · refine (Finset.prod_nbij (M := ℝ)
      (f := fun r : Fin k ↦ u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ (f r))
      (g := fun r : Fin n ↦
        u r (if hr : r.1 < k then f ⟨r.1, hr⟩ else AffineFun.unitEffect K))
      (fun r : Fin k ↦ (⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ : Fin n))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_le.mpr r.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r hr ↦ ⟨⟨r.1, Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ ↦ by dsimp only; rw [dite_eq_left r.2]))

/-- `marginalMap K hkn` maps `maxTensorPow K n` into `maxTensorPow K k`. -/
theorem marginalMap_mem (K : StateSpace X) {k n : ℕ} (hkn : k ≤ n)
    {z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)} (hz : z ∈ maxTensorPow K n) :
    marginalMap K hkn z ∈ maxTensorPow K k := by
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [piTensorDualPairing_marginalMap]
    have hpad : (fun r : Fin n ↦
        if hr : r.1 < k then (AffineFun.unitEffect K) else AffineFun.unitEffect K) =
        fun _ : Fin n ↦ AffineFun.unitEffect K := by ext r; split_ifs <;> rfl
    rw [hpad]; exact hz.1
  · rw [piTensorDualPairing_marginalMap]
    exact hz.2 _ fun r ↦ padUnitEffect_mem_posEffectCone k n hf r

/-- Marginalizing `n` copies to `n` copies is the identity map. -/
theorem marginalMap_self (K : StateSpace X) (n : ℕ) :
    marginalMap K (le_refl n) = LinearMap.id := by
  ext u; simp only [LinearMap.compMultilinearMap_apply, marginalMap_tprod, LinearMap.id_apply]
  have hemp : Finset.univ.filter (fun r : Fin n ↦ n ≤ r.1) = ∅ := by
    ext r; simp [Nat.not_le.mpr r.2]
  rw [hemp, Finset.prod_empty, one_smul]

/-- Functorial composition of `marginalMap`. -/
theorem marginalMap_comp (K : StateSpace X) {ℓ k n : ℕ} (hℓk : ℓ ≤ k) (hkn : k ≤ n) :
    (marginalMap K hℓk).comp (marginalMap K hkn) = marginalMap K (hℓk.trans hkn) := by
  ext u; simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, marginalMap_tprod,
    map_smul, smul_smul]; congr 1
  rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun r : Fin n ↦ ℓ ≤ r.1) (fun r : Fin n ↦ r.1 < k)]
  congr 1
  · refine Finset.prod_nbij (fun r : Fin k ↦ (⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ : Fin n))
      (fun r hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, r.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r hr ↦ by
        have hm := Finset.mem_filter.mp hr
        have hℓr : ℓ ≤ r.1 := (Finset.mem_filter.mp hm.1).2
        have hrk : r.1 < k := hm.2
        exact ⟨⟨r.1, hrk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓr⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.prod_congr
      (by ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) fun _ _ ↦ rfl

private def extendPerm {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) where
  toFun r :=
    if hr : r.1 < k then ⟨(σ ⟨r.1, hr⟩).1, Nat.lt_of_lt_of_le (σ ⟨r.1, hr⟩).2 hkn⟩ else r
  invFun r :=
    if hr : r.1 < k then ⟨(σ⁻¹ ⟨r.1, hr⟩).1, Nat.lt_of_lt_of_le (σ⁻¹ ⟨r.1, hr⟩).2 hkn⟩ else r
  left_inv r := by by_cases hr : r.1 < k <;> simp [hr]
  right_inv r := by by_cases hr : r.1 < k <;> simp [hr]

private lemma marginalMap_comp_permAction (K : StateSpace X) {k n : ℕ} (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin k)) (z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) :
    marginalMap K hkn (permAction K n (extendPerm hkn σ) z) =
      permAction K k σ (marginalMap K hkn z) := by
  refine z.induction_on (fun c u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp only [map_smul, permAction_tprod, marginalMap_tprod]
  have hc : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1),
      u ((extendPerm hkn σ)⁻¹ r) (AffineFun.unitEffect K)) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), u r (AffineFun.unitEffect K) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hk : ¬ r.1 < k := Nat.not_lt.mpr (Finset.mem_filter.mp hr).2
    have hinv : (extendPerm hkn σ)⁻¹ r = r := by
      simp only [Equiv.Perm.inv_def, extendPerm, Equiv.coe_fn_symm_mk, hk, ↓reduceDIte]
    rw [hinv]
  have ht : (⨂ₜ[ℝ] (r : Fin k), u ((extendPerm hkn σ)⁻¹ ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩)) =
      ⨂ₜ[ℝ] (r : Fin k), u ⟨(σ⁻¹ r).1, Nat.lt_of_lt_of_le (σ⁻¹ r).2 hkn⟩ := by
    congr 1; ext r
    have hinv : (extendPerm hkn σ)⁻¹ ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩ =
        ⟨(σ⁻¹ r).1, Nat.lt_of_lt_of_le (σ⁻¹ r).2 hkn⟩ := by
      simp only [Equiv.Perm.inv_def, extendPerm, Equiv.coe_fn_symm_mk, r.2, ↓reduceDIte]
    rw [hinv]
  rw [hc, ht]

/-- `marginalMap` preserves permutation invariance. -/
theorem marginalMap_perm_invariant (K : StateSpace X) {k n : ℕ} (hkn : k ≤ n)
    {z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)}
    (hz : ∀ σ : Equiv.Perm (Fin n), permAction K n σ z = z) (τ : Equiv.Perm (Fin k)) :
    permAction K k τ (marginalMap K hkn z) = marginalMap K hkn z := by
  rw [← marginalMap_comp_permAction, hz (extendPerm hkn τ)]

/-- Bipartite marginalization map `R_{n, k} := R_{n, k}^{K_A} ⊗ R_{n, k}^{K_B}`. -/
noncomputable def bipartiteMarginal (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {k n : ℕ} (hkn : k ≤ n) :
    ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) →ₗ[ℝ]
      ((⨂[ℝ] (_ : Fin k), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
        (⨂[ℝ] (_ : Fin k), StrongDual ℝ (AffineFun K_B))) :=
  TensorProduct.map (marginalMap K_A hkn) (marginalMap K_B hkn)

@[simp]
theorem bipartiteMarginal_tmul_tprod (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {k n : ℕ} (hkn : k ≤ n)
    (u : Fin n → StrongDual ℝ (AffineFun K_A)) (v : Fin n → StrongDual ℝ (AffineFun K_B)) :
    bipartiteMarginal K_A K_B hkn ((⨂ₜ[ℝ] r, u r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, v r)) =
      ((∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), u r (AffineFun.unitEffect K_A)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1), v r (AffineFun.unitEffect K_B))) •
        ((⨂ₜ[ℝ] (r : Fin k), u ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) ⊗ₜ[ℝ]
          (⨂ₜ[ℝ] (r : Fin k), v ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩)) := by
  simp [bipartiteMarginal, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, mul_comm]

/-- Bipartite marginalizing `n` copies to `n` copies is the identity map. -/
theorem bipartiteMarginal_self (K_A : StateSpace X_A) (K_B : StateSpace X_B) (n : ℕ) :
    bipartiteMarginal K_A K_B (le_refl n) = LinearMap.id := by
  simp [bipartiteMarginal, marginalMap_self, TensorProduct.map_id]

/-- Functorial composition of `bipartiteMarginal`. -/
theorem bipartiteMarginal_comp (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {ℓ k n : ℕ} (hℓk : ℓ ≤ k) (hkn : k ≤ n) :
    (bipartiteMarginal K_A K_B hℓk).comp (bipartiteMarginal K_A K_B hkn) =
      bipartiteMarginal K_A K_B (hℓk.trans hkn) := by
  simp [bipartiteMarginal, ← TensorProduct.map_comp, marginalMap_comp]

/-- `bipartiteMarginal K_A K_B hkn` maps `bipartiteCopySet K_A K_B n` into
`bipartiteCopySet K_A K_B k`. -/
theorem bipartiteMarginal_mem (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {k n : ℕ} (hkn : k ≤ n)
    {z : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))}
    (hz : z ∈ bipartiteCopySet K_A K_B n) :
    bipartiteMarginal K_A K_B hkn z ∈ bipartiteCopySet K_A K_B k := by
  have hadj : ∀ (w : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B)))
      (f : Fin k → AffineFun K_A) (g : Fin k → AffineFun K_B),
      bipartiteCopyPairing K_A K_B k (bipartiteMarginal K_A K_B hkn w)
        ((⨂ₜ[ℝ] r, f r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, g r)) =
        bipartiteCopyPairing K_A K_B n w
          ((⨂ₜ[ℝ] r, padUnitEffect K_A k n f r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, padUnitEffect K_B k n g r)) := by
    intro w f g
    refine TensorProduct.inductionOn w (fun a b ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
    simp [bipartiteMarginal, piTensorDualPairing_marginalMap, padUnitEffect]
  refine ⟨?_, fun f g hf hg ↦ ?_⟩
  · rw [hadj]
    have hpadA : (fun r : Fin n ↦
        padUnitEffect K_A k n (fun _ : Fin k ↦ AffineFun.unitEffect K_A) r) =
        fun _ : Fin n ↦ AffineFun.unitEffect K_A := by
      ext r; dsimp [padUnitEffect]; split_ifs <;> rfl
    have hpadB : (fun r : Fin n ↦
        padUnitEffect K_B k n (fun _ : Fin k ↦ AffineFun.unitEffect K_B) r) =
        fun _ : Fin n ↦ AffineFun.unitEffect K_B := by
      ext r; dsimp [padUnitEffect]; split_ifs <;> rfl
    rw [hpadA, hpadB]; exact hz.1
  · rw [hadj]; exact hz.2 _ _ (padUnitEffect_mem_posEffectCone k n hf)
      (padUnitEffect_mem_posEffectCone k n hg)

/-- `bipartiteMarginal` preserves independent bipartite permutation invariance. -/
theorem bipartiteMarginal_perm_invariant (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {k n : ℕ} (hkn : k ≤ n)
    {z : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))}
    (hz : ∀ σ τ : Equiv.Perm (Fin n), bipartitePermAction K_A K_B n σ τ z = z)
    (σ' τ' : Equiv.Perm (Fin k)) :
    bipartitePermAction K_A K_B k σ' τ' (bipartiteMarginal K_A K_B hkn z) =
      bipartiteMarginal K_A K_B hkn z := by
  have hcomm : ∀ w, bipartitePermAction K_A K_B k σ' τ' (bipartiteMarginal K_A K_B hkn w) =
      bipartiteMarginal K_A K_B hkn
        (bipartitePermAction K_A K_B n (extendPerm hkn σ') (extendPerm hkn τ') w) := fun w ↦ by
    refine TensorProduct.inductionOn w (fun a b ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
    simp [bipartitePermAction, bipartiteMarginal, marginalMap_comp_permAction]
  rw [hcomm, hz (extendPerm hkn σ') (extendPerm hkn τ')]

/-- Multipartite marginalization map `R_{n, k}^{(m)} := ⨂_{i=1}^m R_{n, k}^{K_i}`. -/
noncomputable def multipartiteMarginal (K : ∀ i : Fin m, StateSpace (Y i))
    {k n : ℕ} (hkn : k ≤ n) :
    (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) →ₗ[ℝ]
      (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin k), StrongDual ℝ (AffineFun (K i))) :=
  PiTensorProduct.map fun i ↦ marginalMap (K i) hkn

@[simp]
theorem multipartiteMarginal_tprod_tprod (K : ∀ i : Fin m, StateSpace (Y i))
    {k n : ℕ} (hkn : k ≤ n) (u : ∀ i : Fin m, Fin n → StrongDual ℝ (AffineFun (K i))) :
    multipartiteMarginal K hkn (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r) =
      ⨂ₜ[ℝ] i, marginalMap (K i) hkn (⨂ₜ[ℝ] r, u i r) := by
  simp [multipartiteMarginal]

/-- Multipartite marginalizing `n` copies to `n` copies is the identity map. -/
theorem multipartiteMarginal_self (K : ∀ i : Fin m, StateSpace (Y i)) (n : ℕ) :
    multipartiteMarginal K (le_refl n) = LinearMap.id := by
  ext u; simp [multipartiteMarginal, marginalMap_self]

/-- Functorial composition of `multipartiteMarginal`. -/
theorem multipartiteMarginal_comp (K : ∀ i : Fin m, StateSpace (Y i))
    {ℓ k n : ℕ} (hℓk : ℓ ≤ k) (hkn : k ≤ n) :
    (multipartiteMarginal K hℓk).comp (multipartiteMarginal K hkn) =
      multipartiteMarginal K (hℓk.trans hkn) := by
  ext u; simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    multipartiteMarginal, PiTensorProduct.map_tprod]
  congr 1; ext i; exact LinearMap.congr_fun (marginalMap_comp (K i) hℓk hkn) (u i)

/-- `multipartiteMarginal K hkn` maps `multipartiteCopySet K n` into `multipartiteCopySet K k`. -/
theorem multipartiteMarginal_mem (K : ∀ i : Fin m, StateSpace (Y i))
    {k n : ℕ} (hkn : k ≤ n)
    {z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hz : z ∈ multipartiteCopySet K n) :
    multipartiteMarginal K hkn z ∈ multipartiteCopySet K k := by
  have hadj : ∀ (w : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
      (f : ∀ i : Fin m, Fin k → AffineFun (K i)),
      multipartiteCopyPairing K k (multipartiteMarginal K hkn w) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
        multipartiteCopyPairing K n w (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, padUnitEffect (K i) k n (f i) r) := by
    intro w f
    refine w.induction_on (fun r u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, multipartiteMarginal,
      PiTensorProduct.map_tprod, multipartiteCopyPairing, LinearMap.comp_apply,
      PiTensorProduct.dualDistrib_apply]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ piTensorDualPairing_marginalMap (K i) hkn _ _
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [hadj]
    convert hz.1 using 3
    ext i; congr 1; ext r; simp [padUnitEffect]
  · rw [hadj]; exact hz.2 _ fun i r ↦ padUnitEffect_mem_posEffectCone k n (hf i) r

/-- `multipartiteMarginal` preserves independent multipartite permutation invariance. -/
theorem multipartiteMarginal_perm_invariant (K : ∀ i : Fin m, StateSpace (Y i))
    {k n : ℕ} (hkn : k ≤ n)
    {z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hz : ∀ σ : Fin m → Equiv.Perm (Fin n), multipartitePermAction K n σ z = z)
    (τ : Fin m → Equiv.Perm (Fin k)) :
    multipartitePermAction K k τ (multipartiteMarginal K hkn z) =
      multipartiteMarginal K hkn z := by
  have hcomm : ∀ w, multipartitePermAction K k τ (multipartiteMarginal K hkn w) =
      multipartiteMarginal K hkn
        (multipartitePermAction K n (fun i ↦ extendPerm hkn (τ i)) w) := fun w ↦ by
    refine w.induction_on (fun r u ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
    simp only [map_smul, multipartitePermAction, multipartiteMarginal,
      PiTensorProduct.congr_tprod, PiTensorProduct.map_tprod]
    congr 2; ext i; exact (marginalMap_comp_permAction (K i) hkn (τ i) (u i)).symm
  rw [hcomm, hz (fun i ↦ extendPerm hkn (τ i))]

end Marginalization

/-! ### Bi-affine and multipartite polynomial tensor lifts -/

section PolynomialLifts

variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]

/-- Predicate stating that `f : K_A → K_B → V` is affine in each argument separately. -/
@[expose] def IsBiaffineOn (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f : K_A → K_B → V) : Prop :=
  (∀ b : K_B, IsAffineOn K_A (fun a ↦ f a b)) ∧ (∀ a : K_A, IsAffineOn K_B (fun b ↦ f a b))

lemma isBiaffineOn_def (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f : K_A → K_B → V) :
    IsBiaffineOn K_A K_B f =
      ((∀ b : K_B, IsAffineOn K_A (fun a ↦ f a b)) ∧
        (∀ a : K_A, IsAffineOn K_B (fun b ↦ f a b))) := rfl

@[grind =]
lemma isBiaffineOn_iff {K_A : StateSpace X_A} {K_B : StateSpace X_B}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {f : K_A → K_B → V} :
    IsBiaffineOn K_A K_B f ↔
      (∀ b : K_B, IsAffineOn K_A (fun a ↦ f a b)) ∧
        (∀ a : K_A, IsAffineOn K_B (fun b ↦ f a b)) := .rfl

section Biaffine

variable [FiniteDimensional ℝ X_A] [T2Space X_A] [IsTopologicalAddGroup X_A] [ContinuousSMul ℝ X_A]
  [FiniteDimensional ℝ X_B] [T2Space X_B] [IsTopologicalAddGroup X_B] [ContinuousSMul ℝ X_B]

omit [FiniteDimensional ℝ X_B] [T2Space X_B] [IsTopologicalAddGroup X_B] [ContinuousSMul ℝ X_B] in
private lemma isAffineOn_affineLift_left
    (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : K_A → K_B → V) (hf : IsBiaffineOn K_A K_B f) :
    IsAffineOn K_B (fun b : K_B ↦ affineLift K_A (fun a ↦ f a b) (hf.1 b)) := by
  intro b₁ b₂ t ht
  let b_t : K_B := ⟨AffineMap.lineMap b₁.1 b₂.1 t, K_B.convex.lineMap_mem b₁.2 b₂.2 ht⟩
  refine (affineLift_unique K_A (fun a ↦ f a b_t) (hf.1 b_t) fun a ↦ ?_).symm
  simp only [AffineMap.lineMap_apply_module, LinearMap.add_apply, LinearMap.smul_apply,
    affineLift_evalState]
  dsimp [b_t]; simpa [AffineMap.lineMap_apply_module] using (hf.2 a b₁ b₂ ht).symm

/-- Canonical linear lift of a bi-affine map `f : K_A → K_B → V` to
`(StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B)) →ₗ[ℝ] V`. -/
noncomputable def biaffineTensorLift
    (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : K_A → K_B → V) (hf : IsBiaffineOn K_A K_B f) :
    ((StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))) →ₗ[ℝ] V :=
  TensorProduct.lift
    (affineLift K_B (fun b ↦ affineLift K_A (fun a ↦ f a b) (hf.1 b))
      (isAffineOn_affineLift_left K_A K_B f hf)).flip

@[simp]
theorem biaffineTensorLift_tmul_evalState
    (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : K_A → K_B → V) (hf : IsBiaffineOn K_A K_B f) (a : K_A) (b : K_B) :
    biaffineTensorLift K_A K_B f hf (tmulEvalState K_A K_B a b) = f a b := by
  rw [tmulEvalState_def]
  simp [biaffineTensorLift, affineLift_evalState]

/-- Uniqueness of the linear lift `biaffineTensorLift` determined on product evaluation states. -/
theorem biaffineTensorLift_unique
    (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : K_A → K_B → V) (hf : IsBiaffineOn K_A K_B f)
    {g : ((StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B))) →ₗ[ℝ] V}
    (hg : ∀ (a : K_A) (b : K_B), g (tmulEvalState K_A K_B a b) = f a b) :
    g = biaffineTensorLift K_A K_B f hf := by
  let mkFlip : StrongDual ℝ (AffineFun K_B) →ₗ[ℝ] StrongDual ℝ (AffineFun K_A) →ₗ[ℝ]
      (StrongDual ℝ (AffineFun K_A)) ⊗[ℝ] (StrongDual ℝ (AffineFun K_B)) :=
    (TensorProduct.mk ℝ _ _).flip
  apply TensorProduct.ext; ext φ ψ
  have hB : ∀ b : K_B,
      g.comp (mkFlip (evalState K_B b)) =
        (biaffineTensorLift K_A K_B f hf).comp (mkFlip (evalState K_B b)) := fun b ↦
    LinearMap.ext_on (span_range_evalState_eq_top K_A) fun _ ⟨a, ha⟩ ↦ by
      rw [← ha]
      change g (tmulEvalState K_A K_B a b) =
        biaffineTensorLift K_A K_B f hf (tmulEvalState K_A K_B a b)
      rw [hg a b, biaffineTensorLift_tmul_evalState]
  let F1 : StrongDual ℝ (AffineFun K_B) →ₗ[ℝ] StrongDual ℝ (AffineFun K_A) →ₗ[ℝ] V :=
    { toFun := fun ψ ↦ g.comp (mkFlip ψ)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let F2 : StrongDual ℝ (AffineFun K_B) →ₗ[ℝ] StrongDual ℝ (AffineFun K_A) →ₗ[ℝ] V :=
    { toFun := fun ψ ↦ (biaffineTensorLift K_A K_B f hf).comp (mkFlip ψ)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hspanB : F1 = F2 :=
    LinearMap.ext_on (span_range_evalState_eq_top K_B) fun _ ⟨b, hb⟩ ↦ by
      rw [← hb]; exact hB b
  exact congrArg (fun l : StrongDual ℝ (AffineFun K_A) →ₗ[ℝ] V ↦ l φ) (LinearMap.congr_fun hspanB ψ)

end Biaffine

/-- Multipartite polynomial map of local degree at most `ℓ` on `∏_{i=1}^m K_i`. -/
@[expose] def IsMultipartitePolyOn (K : ∀ i : Fin m, StateSpace (X i)) (ℓ : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f : (∀ i : Fin m, K i) → V) : Prop :=
  ∃ (N : ℕ) (d : Fin N → Fin m → ℕ) (_ : ∀ s i, d s i ≤ ℓ)
    (g : ∀ (s : Fin N) (i : Fin m), Fin (d s i) → AffineFun (K i))
    (v : Fin N → V),
    ∀ a : ∀ i : Fin m, K i,
      f a = ∑ s : Fin N, (∏ i : Fin m, ∏ r : Fin (d s i), g s i r (a i)) • v s

lemma isMultipartitePolyOn_def (K : ∀ i : Fin m, StateSpace (X i)) (ℓ : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f : (∀ i : Fin m, K i) → V) :
    IsMultipartitePolyOn K ℓ f =
      ∃ (N : ℕ) (d : Fin N → Fin m → ℕ) (_ : ∀ s i, d s i ≤ ℓ)
        (g : ∀ (s : Fin N) (i : Fin m), Fin (d s i) → AffineFun (K i))
        (v : Fin N → V),
        ∀ a : ∀ i : Fin m, K i,
          f a = ∑ s : Fin N, (∏ i : Fin m, ∏ r : Fin (d s i), g s i r (a i)) • v s := rfl

@[grind =]
lemma isMultipartitePolyOn_iff {K : ∀ i : Fin m, StateSpace (X i)} {ℓ : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {f : (∀ i : Fin m, K i) → V} :
    IsMultipartitePolyOn K ℓ f ↔
      ∃ (N : ℕ) (d : Fin N → Fin m → ℕ) (_ : ∀ s i, d s i ≤ ℓ)
        (g : ∀ (s : Fin N) (i : Fin m), Fin (d s i) → AffineFun (K i))
        (v : Fin N → V),
        ∀ a : ∀ i : Fin m, K i,
          f a = ∑ s : Fin N, (∏ i : Fin m, ∏ r : Fin (d s i), g s i r (a i)) • v s := .rfl

/-- Canonical linear lift of a multipartite polynomial map `f : (∀ i, K i) → V` of local degree
at most `ℓ` to `⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin ℓ), StrongDual ℝ (AffineFun (K i)) →ₗ[ℝ] V`. -/
noncomputable def polyTensorLift (K : ∀ i : Fin m, StateSpace (X i)) (ℓ : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : (∀ i : Fin m, K i) → V) (hf : IsMultipartitePolyOn K ℓ f) :
    (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin ℓ), StrongDual ℝ (AffineFun (K i))) →ₗ[ℝ] V :=
  let N := hf.choose; let d := hf.choose_spec.choose
  let g := hf.choose_spec.choose_spec.choose_spec.choose
  let v := hf.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let gPad : Fin N → ∀ i : Fin m, Fin ℓ → AffineFun (K i) := fun s i r ↦
    if hr : r.1 < d s i then g s i ⟨r.1, hr⟩ else AffineFun.unitEffect (K i)
  ∑ s : Fin N,
    ((multipartiteCopyPairing K ℓ).flip (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, gPad s i r)).smulRight (v s)

/-- `polyTensorLift` recovers `f` on diagonal product evaluation states. -/
theorem polyTensorLift_tprod_evalState (K : ∀ i : Fin m, StateSpace (X i)) (ℓ : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : (∀ i : Fin m, K i) → V) (hf : IsMultipartitePolyOn K ℓ f) (a : ∀ i : Fin m, K i) :
    polyTensorLift K ℓ f hf
      (⨂ₜ[ℝ] i, tprodEvalState (fun _ : Fin ℓ ↦ K i) (fun _ ↦ a i)) = f a := by
  let d := hf.choose_spec.choose; let hd := hf.choose_spec.choose_spec.choose
  let g := hf.choose_spec.choose_spec.choose_spec.choose
  have hf_eq := hf.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  dsimp [polyTensorLift]
  rw [hf_eq a, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [LinearMap.smulRight_apply, LinearMap.flip_apply, tprodEvalState_def,
    multipartiteCopyPairing_tprod_tprod, evalState_apply]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin ℓ ↦ r.1 < d s i)]
  have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < d s i),
      (if hr : r.1 < d s i then g s i ⟨r.1, hr⟩ else AffineFun.unitEffect (K i)) (a i)) =
      ∏ r : Fin (d s i), g s i r (a i) :=
    (Finset.prod_nbij (fun r : Fin (d s i) ↦ (⟨r.1, Nat.lt_of_lt_of_le r.2 (hd s i)⟩ : Fin ℓ))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ ↦ by rw [dite_eq_left r.2])).symm
  have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ ¬ r.1 < d s i),
      (if hr : r.1 < d s i then g s i ⟨r.1, hr⟩ else AffineFun.unitEffect (K i)) (a i)) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by rw [dite_eq_right (Finset.mem_filter.mp hr).2]; rfl
  rw [h1, h2, mul_one]

end PolynomialLifts

/-! ### Simplex-distribution isomorphism -/

section SimplexIsomorphism

/-- Evaluation at the `d` standard basis vertices identifies `AffineFun (stdSimplex d)` linearly
with `Fin d → ℝ`. -/
noncomputable def stdSimplexAffineEquiv (d : ℕ) [NeZero d] :
    AffineFun (stdSimplex d) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun f α := f ⟨Pi.single α 1, pi_single_mem_stdSimplex d α⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ∑ α : Fin d, c α • stdSimplexCoord d α
  left_inv f := by
    classical
    refine AffineFun.ext_apply fun x ↦ ?_
    rw [AffineFun.sum_apply]; obtain ⟨F, hF⟩ := f.exists_affine
    have hx_comb : Finset.univ.affineCombination ℝ (fun α : Fin d ↦ Pi.single α (1 : ℝ)) x.1 =
        x.1 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ x.2.2]; ext β
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← AffineFun.toContinuousMap_apply, hF x, ← hx_comb,
      Finset.map_affineCombination _ _ _ x.2.2,
      Finset.affineCombination_eq_linear_combination _ _ _ x.2.2]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [AffineFun.smul_apply, stdSimplexCoord_apply, Function.comp_apply, smul_eq_mul]
    rw [← AffineFun.toContinuousMap_apply, hF ⟨Pi.single α 1, pi_single_mem_stdSimplex d α⟩,
      mul_comm]
  right_inv c := by classical ext β; simp [stdSimplexCoord_apply, Pi.single_apply]

@[simp]
theorem stdSimplexAffineEquiv_apply (d : ℕ) [NeZero d] (f : AffineFun (stdSimplex d)) (α : Fin d) :
    stdSimplexAffineEquiv d f α = f ⟨Pi.single α 1, pi_single_mem_stdSimplex d α⟩ := by
  dsimp [stdSimplexAffineEquiv]

@[simp]
theorem stdSimplexAffineEquiv_symm_apply (d : ℕ) [NeZero d] (c : Fin d → ℝ) :
    (stdSimplexAffineEquiv d).symm c = ∑ α : Fin d, c α • stdSimplexCoord d α := by
  dsimp [stdSimplexAffineEquiv]

/-- Characterization of positive effects on `stdSimplex d` by nonnegativity at vertices. -/
theorem mem_posEffectCone_stdSimplex_iff {d : ℕ} [NeZero d] {f : AffineFun (stdSimplex d)} :
    f ∈ AffineFun.posEffectCone (stdSimplex d) ↔ ∀ α : Fin d, 0 ≤ stdSimplexAffineEquiv d f α := by
  refine ⟨fun hf α ↦ hf _, fun hα x ↦ ?_⟩
  rw [← (stdSimplexAffineEquiv d).symm_apply_apply f, stdSimplexAffineEquiv_symm_apply,
    AffineFun.sum_apply]
  exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (hα α) (x.2.1 α)

/-- Dual identification `StrongDual ℝ (AffineFun (stdSimplex d)) ≃ₗ[ℝ] (Fin d → ℝ)`. -/
noncomputable def stdSimplexDualEquiv (d : ℕ) [NeZero d] :
    StrongDual ℝ (AffineFun (stdSimplex d)) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun φ α := φ (stdSimplexCoord d α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ∑ α : Fin d, p α •
    evalState (stdSimplex d) ⟨Pi.single α 1, pi_single_mem_stdSimplex d α⟩
  left_inv φ := by
    ext f
    conv_rhs => rw [← (stdSimplexAffineEquiv d).symm_apply_apply f]
    simp only [stdSimplexAffineEquiv_symm_apply, sum_apply, smul_apply, evalState_apply,
      smul_eq_mul, map_sum, map_smul]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  right_inv p := by classical ext β; simp [stdSimplexCoord_apply, Pi.single_apply]

@[simp]
theorem stdSimplexDualEquiv_apply (d : ℕ) [NeZero d]
    (φ : StrongDual ℝ (AffineFun (stdSimplex d))) (α : Fin d) :
    stdSimplexDualEquiv d φ α = φ (stdSimplexCoord d α) := by
  dsimp [stdSimplexDualEquiv]

@[simp]
theorem stdSimplexDualEquiv_symm_apply (d : ℕ) [NeZero d] (p : Fin d → ℝ) :
    (stdSimplexDualEquiv d).symm p =
      ∑ α : Fin d, p α •
        evalState (stdSimplex d) ⟨Pi.single α 1, pi_single_mem_stdSimplex d α⟩ := by
  dsimp [stdSimplexDualEquiv]

private noncomputable def simplexProdMultilinear (n d : ℕ) [NeZero d] :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ StrongDual ℝ (AffineFun (stdSimplex d)))
      ((Fin n → Fin d) → ℝ) where
  toFun φ α := ∏ r : Fin n, φ r (stdSimplexCoord d (α r))
  map_update_add' φ r₀ u v := by
    ext α; simp only [Pi.add_apply, Function.update_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    simp only [↓reduceIte, add_apply, add_mul]; congr 1
    · congr 1; exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
    · congr 1; exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
  map_update_smul' φ r₀ c u := by
    ext α; simp only [Pi.smul_apply, smul_eq_mul, Function.update_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    simp only [↓reduceIte, smul_apply, smul_eq_mul, mul_assoc]; congr 1; congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]

/-- Canonical linear isomorphism identifying
`⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (stdSimplex d))` with `(Fin n → Fin d) → ℝ`. -/
noncomputable def simplexPiTensorEquiv (n d : ℕ) [NeZero d] :
    (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (stdSimplex d))) ≃ₗ[ℝ]
      ((Fin n → Fin d) → ℝ) where
  toFun := PiTensorProduct.lift (simplexProdMultilinear n d)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun p := ∑ α : Fin n → Fin d, p α •
    ⨂ₜ[ℝ] (r : Fin n),
      evalState (stdSimplex d) ⟨Pi.single (α r) 1, pi_single_mem_stdSimplex d (α r)⟩
  left_inv z := by
    refine z.induction_on (fun c φ ↦ ?_)
      (fun x y hx hy ↦ by simp [map_add, add_smul, Finset.sum_add_distrib, hx, hy])
    simp only [map_smul, PiTensorProduct.lift.tprod, simplexProdMultilinear, MultilinearMap.coe_mk,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_smul]; rw [← Finset.smul_sum]; congr 1
    have hφ : ∀ r : Fin n, φ r = ∑ j : Fin d, φ r (stdSimplexCoord d j) •
        evalState (stdSimplex d) ⟨Pi.single j 1, pi_single_mem_stdSimplex d j⟩ :=
      fun r ↦ ((stdSimplexDualEquiv d).symm_apply_apply (φ r)).symm
    conv_rhs =>
      rw [show φ = fun r ↦ ∑ j : Fin d, φ r (stdSimplexCoord d j) •
        evalState (stdSimplex d) ⟨Pi.single j 1, pi_single_mem_stdSimplex d j⟩ from funext hφ]
    rw [(PiTensorProduct.tprod ℝ).map_sum_finset
      (fun r j ↦ φ r (stdSimplexCoord d j) •
        evalState (stdSimplex d) ⟨Pi.single j 1, pi_single_mem_stdSimplex d j⟩)
      (fun _ ↦ Finset.univ)]
    simp only [Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun α _ ↦ ((PiTensorProduct.tprod ℝ).map_smul_univ
      (fun r : Fin n ↦ φ r (stdSimplexCoord d (α r))) _).symm
  right_inv p := by
    classical
    ext β
    simp only [map_sum, map_smul, PiTensorProduct.lift.tprod, simplexProdMultilinear,
      MultilinearMap.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalState_apply,
      stdSimplexCoord_apply, Pi.single_apply]
    rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hα
      obtain ⟨r₀, hr₀⟩ : ∃ r, α r ≠ β r := by
        by_contra hall; push Not at hall; exact hα (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ β) hmem

@[simp]
theorem simplexPiTensorEquiv_tprod_apply (n d : ℕ) [NeZero d]
    (φ : Fin n → StrongDual ℝ (AffineFun (stdSimplex d))) (α : Fin n → Fin d) :
    simplexPiTensorEquiv n d (⨂ₜ[ℝ] r, φ r) α = ∏ r : Fin n, φ r (stdSimplexCoord d (α r)) := by
  change PiTensorProduct.lift (simplexProdMultilinear n d) (⨂ₜ[ℝ] r, φ r) α = _
  rw [PiTensorProduct.lift.tprod]; rfl

@[simp]
theorem simplexPiTensorEquiv_symm_apply (n d : ℕ) [NeZero d] (p : (Fin n → Fin d) → ℝ) :
    (simplexPiTensorEquiv n d).symm p =
      ∑ α : Fin n → Fin d, p α •
        ⨂ₜ[ℝ] (r : Fin n),
          evalState (stdSimplex d) ⟨Pi.single (α r) 1, pi_single_mem_stdSimplex d (α r)⟩ := by
  dsimp [simplexPiTensorEquiv]

/-- Characterization of `maxTensorPow (stdSimplex d) n` via probability distributions on
`Fin n → Fin d`. -/
theorem mem_maxTensorPow_stdSimplex_iff (n d : ℕ) [NeZero d]
    {z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (stdSimplex d))} :
    z ∈ maxTensorPow (stdSimplex d) n ↔
      (∀ α : Fin n → Fin d, 0 ≤ simplexPiTensorEquiv n d z α) ∧
        ∑ α : Fin n → Fin d, simplexPiTensorEquiv n d z α = 1 := by
  have hcoord : ∀ α : Fin n → Fin d,
      simplexPiTensorEquiv n d z α =
        piTensorDualPairing (fun _ : Fin n ↦ stdSimplex d) z
          (⨂ₜ[ℝ] r, stdSimplexCoord d (α r)) := fun α ↦
    z.induction_on (fun c φ ↦ by simp) (fun x y hx hy ↦ by simp [hx, hy])
  have hsum_coord :
      ∑ α : Fin n → Fin d, (⨂ₜ[ℝ] r, stdSimplexCoord d (α r)) =
        ⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (stdSimplex d) := by
    have hms := (PiTensorProduct.tprod ℝ :
      (Fin n → AffineFun (stdSimplex d)) →ₘₗ[ℝ]
        ⨂[ℝ] (_ : Fin n), AffineFun (stdSimplex d)).map_sum_finset
          (fun _ α ↦ stdSimplexCoord d α) (fun _ ↦ Finset.univ)
    simpa [sum_stdSimplexCoord_eq_unitEffect, Fintype.piFinset_univ] using hms.symm
  refine ⟨fun hz ↦ ⟨fun α ↦ ?_, ?_⟩, fun ⟨hnonneg, hsum⟩ ↦ ⟨?_, fun f hf ↦ ?_⟩⟩
  · rw [hcoord α]; exact hz.2 _ fun r ↦ stdSimplexCoord_mem_posEffectCone d (α r)
  · simp only [hcoord, ← map_sum, hsum_coord, hz.1]
  · simpa only [hcoord, ← map_sum, hsum_coord] using hsum
  · rw [← (simplexPiTensorEquiv n d).symm_apply_apply z, simplexPiTensorEquiv_symm_apply,
      map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonneg fun α _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, piTensorDualPairing_tprod_tprod]
    exact mul_nonneg (hnonneg α) (Finset.prod_nonneg fun r _ ↦ hf r _)

private def finFunFinEquiv (n d : ℕ) : (Fin n → Fin d) ≃ Fin (d ^ n) :=
  finPiFinEquiv.trans (finCongr (by simp))

/-- Equivalence identifying `maxTensorPow (stdSimplex d) n` with `stdSimplex (d ^ n)` via
`finPiFinEquiv`. -/
noncomputable def simplexMaxTensorEquiv (n d : ℕ) [NeZero d] :
    maxTensorPow (stdSimplex d) n ≃ stdSimplex (d ^ n) where
  toFun z :=
    ⟨fun k ↦ simplexPiTensorEquiv n d z.1 ((finFunFinEquiv n d).symm k),
      ⟨fun k ↦ ((mem_maxTensorPow_stdSimplex_iff n d).mp z.2).1 _, by
        rw [Equiv.sum_comp (finFunFinEquiv n d).symm]
        exact ((mem_maxTensorPow_stdSimplex_iff n d).mp z.2).2⟩⟩
  invFun p :=
    ⟨(simplexPiTensorEquiv n d).symm (fun α ↦ p.1 (finFunFinEquiv n d α)),
      (mem_maxTensorPow_stdSimplex_iff n d).mpr
        ⟨fun α ↦ by simp only [LinearEquiv.apply_symm_apply]; exact p.2.1 _, by
          simp only [LinearEquiv.apply_symm_apply]
          rw [Equiv.sum_comp (finFunFinEquiv n d)]; exact p.2.2⟩⟩
  left_inv z := by ext; simp
  right_inv p := by
    classical
    ext k
    simp only [simplexPiTensorEquiv_symm_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, simplexPiTensorEquiv_tprod_apply, evalState_apply,
      stdSimplexCoord_apply, Pi.single_apply]
    rw [Finset.sum_eq_single ((finFunFinEquiv n d).symm k)]
    · simp
    · intro α _ hα
      obtain ⟨r₀, hr₀⟩ : ∃ r, α r ≠ (finFunFinEquiv n d).symm k r := by
        by_contra hall; push Not at hall; exact hα (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Action of `permAction` on standard simplex product basis tensors. -/
theorem permAction_stdSimplex_basis (n d : ℕ) [NeZero d] (σ : Equiv.Perm (Fin n))
    (α : Fin n → Fin d) :
    permAction (stdSimplex d) n σ
      (⨂ₜ[ℝ] (r : Fin n),
        evalState (stdSimplex d) ⟨Pi.single (α r) 1, pi_single_mem_stdSimplex d (α r)⟩) =
      ⨂ₜ[ℝ] (r : Fin n),
        evalState (stdSimplex d)
          ⟨Pi.single (α (σ⁻¹ r)) 1, pi_single_mem_stdSimplex d (α (σ⁻¹ r))⟩ := by simp

/-- Action of `marginalMap` on standard simplex product basis tensors. -/
theorem marginalMap_stdSimplex_basis (d : ℕ) [NeZero d] {k n : ℕ} (hkn : k ≤ n)
    (α : Fin n → Fin d) :
    marginalMap (stdSimplex d) hkn
      (⨂ₜ[ℝ] (r : Fin n),
        evalState (stdSimplex d) ⟨Pi.single (α r) 1, pi_single_mem_stdSimplex d (α r)⟩) =
      ⨂ₜ[ℝ] (r : Fin k),
        evalState (stdSimplex d)
          ⟨Pi.single (α ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩) 1,
            pi_single_mem_stdSimplex d (α ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩)⟩ := by simp

/-! ### Non-degenerate benchmark witnesses -/

/-- Negative benchmark: negating a product evaluation state exits `maxTensorPi`. -/
theorem neg_tprodEvalState_notMem_maxTensorPi_stdSimplex (n d : ℕ) [NeZero d]
    (x : Fin n → stdSimplex d) :
    -(tprodEvalState (fun _ : Fin n ↦ stdSimplex d) x) ∉
      maxTensorPi (fun _ : Fin n ↦ stdSimplex d) := by
  intro hmem; have h1 := hmem.1
  simp only [map_neg, LinearMap.neg_apply, piTensorDualPairing_tprodEvalState_tprod,
    AffineFun.unitEffect_apply, Finset.prod_const_one] at h1
  norm_num at h1

end SimplexIsomorphism

end PaperLib.Optimization.StateSpace
