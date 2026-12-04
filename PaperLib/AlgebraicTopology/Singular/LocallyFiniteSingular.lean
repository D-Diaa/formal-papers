/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Locally Finite Singular Chains and Homology

This module develops locally finite singular chains and locally finite singular homology
$H_n^{\mathrm{LF}}(X; R)$ on arbitrary topological spaces over arbitrary rings, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Locally finite singular chains** (`AlgebraicTopology.LocallyFiniteSingularChain`): unrestricted
   coefficient functions `C(StdSimplex ℝ (Fin (n + 1)), X) → R` whose support meets every compact
   subset $K \subseteq X$ in only finitely many singular simplices, equipped with `AddCommGroup` and
   `Module R` structures.
2. **Alternating boundary and homology** (`AlgebraicTopology.locallyFiniteSingularBoundary`,
   `AlgebraicTopology.LocallyFiniteSingularHomology`): well-defined alternating face boundary
   satisfying $\partial_n \circ \partial_{n+1} = 0$, vanishing on empty spaces, and explicit
   degree-$0$ identification $H_0^{\mathrm{LF}}(\mathrm{PUnit}; R) \simeq_R R$.

## Main definitions

* `AlgebraicTopology.SingularSimplex`, `AlgebraicTopology.singularFaceMap`: continuous singular
  $n$-simplices and their codimension-one face maps.
* `AlgebraicTopology.LocallyFiniteSingularChain`: the $R$-module $C_n^{\mathrm{LF}}(X; R)$ of
  locally finite singular $n$-chains.
* `AlgebraicTopology.locallyFiniteSingularBoundary`: the alternating face boundary operator
  $\partial_n \colon C_{n+1}^{\mathrm{LF}}(X; R) \to C_n^{\mathrm{LF}}(X; R)$.
* `AlgebraicTopology.locallyFiniteSingularCycles`,
  `AlgebraicTopology.locallyFiniteSingularBoundaries`,
  `AlgebraicTopology.LocallyFiniteSingularHomology`: locally finite cycles, boundaries, and
  homology $H_n^{\mathrm{LF}}(X; R)$.
* `AlgebraicTopology.locallyFiniteSingularHomologyZeroLinearEquivPUnit`: the canonical $R$-linear
  isomorphism $H_0^{\mathrm{LF}}(\mathrm{PUnit}; R) \simeq_R R$.

## Main results

* `AlgebraicTopology.locallyFiniteSingularBoundary_comp_locallyFiniteSingularBoundary`: the chain
  complex identity $\partial_n \circ \partial_{n+1} = 0$.
* `AlgebraicTopology.subsingleton_locallyFiniteSingularHomology_of_isEmpty`: vanishing of locally
  finite singular homology on empty spaces in all degrees.

## References

* Glen E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics **139**, Springer-Verlag,
  New York, 1993, doi:10.1007/978-1-4757-6848-0.
-/

public section

open CategoryTheory Convexity

namespace AlgebraicTopology

universe u v

/-- Continuous singular `n`-simplices in `X`, modeled as `C(StdSimplex ℝ (Fin (n + 1)), X)`. -/
abbrev SingularSimplex (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  C(StdSimplex ℝ (Fin (n + 1)), X)

/-- The `i`-th codimension-one face of a singular `(n + 1)`-simplex. -/
@[expose]
noncomputable def singularFaceMap {X : Type u} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : SingularSimplex X (n + 1)) : SingularSimplex X n :=
  σ.comp ⟨_, StdSimplex.continuous_map ℝ (SimplexCategory.δ i)⟩

/-- Definitional unfolding of `singularFaceMap`. -/
theorem singularFaceMap_def {X : Type u} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : SingularSimplex X (n + 1)) :
    singularFaceMap i σ = σ.comp ⟨_, StdSimplex.continuous_map ℝ (SimplexCategory.δ i)⟩ := rfl

@[simp, grind =]
theorem singularFaceMap_apply {X : Type u} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : SingularSimplex X (n + 1)) (x : StdSimplex ℝ (Fin (n + 1))) :
    singularFaceMap i σ x = σ (StdSimplex.map (SimplexCategory.δ i) x) := rfl

private theorem range_singularFaceMap_subset {X : Type u} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 2)) (σ : SingularSimplex X (n + 1)) :
    Set.range (singularFaceMap i σ) ⊆ Set.range σ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

private theorem singularFaceMap_singularFaceMap_of_le {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : SingularSimplex X (n + 2)) {i j : Fin (n + 2)} (hij : i ≤ j) :
    singularFaceMap j (singularFaceMap i.castSucc σ) =
      singularFaceMap i (singularFaceMap j.succ σ) := by
  ext x
  simp only [singularFaceMap_apply, ← StdSimplex.map_comp]
  exact congrArg (fun f ↦ σ (StdSimplex.map f x))
    (congrArg (fun f ↦ (ConcreteCategory.hom f : _ → _))
      (SimplexCategory.δ_comp_δ (n := n) hij).symm)

/-- A **locally finite singular `n`-chain** on a topological space `X` with coefficients in `R`:
an unrestricted coefficient function `SingularSimplex X n → R` such that every compact subset
`K ⊆ X` meets the image of only finitely many simplices in its support. -/
structure LocallyFiniteSingularChain (X : Type u) [TopologicalSpace X]
    (R : Type v) [Zero R] (n : ℕ) : Type (max u v) where
  /-- Coefficient of each continuous singular `n`-simplex. -/
  toFun : SingularSimplex X n → R
  /-- Every compact subset of `X` meets only finitely many simplices with nonzero coefficient. -/
  locally_finite' : ∀ ⦃K : Set X⦄, IsCompact K →
    {σ : SingularSimplex X n | toFun σ ≠ 0 ∧ (Set.range σ ∩ K).Nonempty}.Finite

namespace LocallyFiniteSingularChain

section Zero

variable {X : Type u} [TopologicalSpace X] {R : Type v} [Zero R] {n : ℕ}

/-- Coercion from a locally finite singular chain to its coefficient function. -/
instance instFunLike : FunLike (LocallyFiniteSingularChain X R n) (SingularSimplex X n) R where
  coe c := c.toFun
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

/-- Two locally finite singular chains are equal if and only if their coefficients agree on every
singular simplex. -/
@[ext]
theorem ext {c₁ c₂ : LocallyFiniteSingularChain X R n} (h : ∀ σ, c₁ σ = c₂ σ) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

@[simp, grind =]
theorem coe_mk (f : SingularSimplex X n → R)
    (hf : ∀ ⦃K : Set X⦄, IsCompact K →
      {σ : SingularSimplex X n | f σ ≠ 0 ∧ (Set.range σ ∩ K).Nonempty}.Finite)
    (σ : SingularSimplex X n) :
    (⟨f, hf⟩ : LocallyFiniteSingularChain X R n) σ = f σ := rfl

/-- Every compact subset meets only finitely many simplices in the support of `c`. -/
theorem locally_finite (c : LocallyFiniteSingularChain X R n) {K : Set X} (hK : IsCompact K) :
    {σ : SingularSimplex X n | c σ ≠ 0 ∧ (Set.range σ ∩ K).Nonempty}.Finite :=
  c.locally_finite' hK

/-- The zero locally finite singular chain. -/
instance instZero : Zero (LocallyFiniteSingularChain X R n) where
  zero := ⟨0, fun _ _ ↦ by simp⟩

@[simp, grind =]
theorem zero_apply (σ : SingularSimplex X n) :
    (0 : LocallyFiniteSingularChain X R n) σ = 0 := rfl

end Zero

section Ring

variable {X : Type u} [TopologicalSpace X] {R : Type v} [Ring R] {n : ℕ}

/-- Pointwise addition of locally finite singular chains. -/
instance instAdd : Add (LocallyFiniteSingularChain X R n) where
  add c₁ c₂ := ⟨fun σ ↦ c₁ σ + c₂ σ, fun _ hK ↦
    ((c₁.locally_finite hK).union (c₂.locally_finite hK)).subset fun σ ⟨hne, hmeet⟩ ↦ by
      by_cases h1 : c₁ σ = 0
      · exact Or.inr ⟨by simpa [h1] using hne, hmeet⟩
      · exact Or.inl ⟨h1, hmeet⟩⟩

/-- Pointwise negation of locally finite singular chains. -/
instance instNeg : Neg (LocallyFiniteSingularChain X R n) where
  neg c := ⟨fun σ ↦ -c σ, fun _ hK ↦
    (c.locally_finite hK).subset fun _ ⟨hne, hmeet⟩ ↦ ⟨neg_ne_zero.mp hne, hmeet⟩⟩

/-- Pointwise subtraction of locally finite singular chains. -/
instance instSub : Sub (LocallyFiniteSingularChain X R n) where
  sub c₁ c₂ := ⟨fun σ ↦ c₁ σ - c₂ σ, fun _ hK ↦
    ((c₁.locally_finite hK).union (c₂.locally_finite hK)).subset fun σ ⟨hne, hmeet⟩ ↦ by
      by_cases h1 : c₁ σ = 0
      · exact Or.inr ⟨by simpa [h1] using hne, hmeet⟩
      · exact Or.inl ⟨h1, hmeet⟩⟩

/-- Natural-number scalar multiplication on locally finite singular chains. -/
instance instSMulNat : SMul ℕ (LocallyFiniteSingularChain X R n) where
  smul m c := ⟨fun σ ↦ m • c σ, fun _ hK ↦
    (c.locally_finite hK).subset fun _ ⟨hne, hmeet⟩ ↦
      ⟨fun h0 ↦ hne (by rw [h0, smul_zero]), hmeet⟩⟩

/-- Integer scalar multiplication on locally finite singular chains. -/
instance instSMulInt : SMul ℤ (LocallyFiniteSingularChain X R n) where
  smul z c := ⟨fun σ ↦ z • c σ, fun _ hK ↦
    (c.locally_finite hK).subset fun _ ⟨hne, hmeet⟩ ↦
      ⟨fun h0 ↦ hne (by rw [h0, smul_zero]), hmeet⟩⟩

/-- Left `R`-scalar multiplication on locally finite singular chains. -/
instance instSMul : SMul R (LocallyFiniteSingularChain X R n) where
  smul r c := ⟨fun σ ↦ r * c σ, fun _ hK ↦
    (c.locally_finite hK).subset fun _ ⟨hne, hmeet⟩ ↦
      ⟨fun h0 ↦ hne (by rw [h0, mul_zero]), hmeet⟩⟩

/-- Additive commutative group structure on locally finite singular chains. -/
instance instAddCommGroup : AddCommGroup (LocallyFiniteSingularChain X R n) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Left `R`-module structure on locally finite singular chains. -/
instance instModule : Module R (LocallyFiniteSingularChain X R n) :=
  Function.Injective.module R
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective fun _ _ ↦ rfl

@[simp, grind =]
theorem add_apply (c₁ c₂ : LocallyFiniteSingularChain X R n) (σ : SingularSimplex X n) :
    (c₁ + c₂) σ = c₁ σ + c₂ σ := rfl

@[simp, grind =]
theorem neg_apply (c : LocallyFiniteSingularChain X R n) (σ : SingularSimplex X n) :
    (-c) σ = -c σ := rfl

@[simp, grind =]
theorem sub_apply (c₁ c₂ : LocallyFiniteSingularChain X R n) (σ : SingularSimplex X n) :
    (c₁ - c₂) σ = c₁ σ - c₂ σ := rfl

@[simp, grind =]
theorem smul_apply (r : R) (c : LocallyFiniteSingularChain X R n) (σ : SingularSimplex X n) :
    (r • c) σ = r * c σ := rfl

@[simp]
theorem zsmul_apply (z : ℤ) (c : LocallyFiniteSingularChain X R n) (σ : SingularSimplex X n) :
    (z • c) σ = z • c σ := rfl

end Ring

end LocallyFiniteSingularChain

section SingularBoundary

private theorem finite_facePreimage {X : Type u} [TopologicalSpace X] {R : Type v} [Ring R] {n : ℕ}
    (c : LocallyFiniteSingularChain X R (n + 1))
    (i : Fin (n + 2)) (τ : SingularSimplex X n) :
    {σ : SingularSimplex X (n + 1) | c σ ≠ 0 ∧ singularFaceMap i σ = τ}.Finite := by
  refine (c.locally_finite (isCompact_range τ.continuous)).subset fun σ ⟨hc, hface⟩ ↦ ⟨hc, ?_⟩
  obtain ⟨y, hy⟩ := Set.range_nonempty τ
  exact ⟨y, range_singularFaceMap_subset i σ (hface ▸ hy), hy⟩

private noncomputable def facePreimageCoeff {X : Type u} [TopologicalSpace X] {R : Type v}
    [Ring R] {n : ℕ} (c : LocallyFiniteSingularChain X R (n + 1))
    (i : Fin (n + 2)) (τ : SingularSimplex X n) : R :=
  ∑ σ ∈ (finite_facePreimage c i τ).toFinset, c σ

private theorem facePreimageCoeff_eq_sum_ite {X : Type u} [TopologicalSpace X] {R : Type v}
    [Ring R] {n : ℕ} [DecidableEq (SingularSimplex X n)]
    (c : LocallyFiniteSingularChain X R (n + 1)) (i : Fin (n + 2)) (τ : SingularSimplex X n)
    {S : Finset (SingularSimplex X (n + 1))}
    (hS : (finite_facePreimage c i τ).toFinset ⊆ S) :
    facePreimageCoeff c i τ = ∑ σ ∈ S, if singularFaceMap i σ = τ then c σ else 0 := by
  rw [facePreimageCoeff]
  trans ∑ σ ∈ (finite_facePreimage c i τ).toFinset, if singularFaceMap i σ = τ then c σ else 0
  · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [ite_eq_left ((finite_facePreimage c i τ).mem_toFinset.mp hσ).2]
  · refine Finset.sum_subset hS fun σ _ hnot ↦ ?_
    by_cases hf : singularFaceMap i σ = τ
    · rw [ite_eq_left hf]
      by_contra hnz
      exact hnot ((finite_facePreimage c i τ).mem_toFinset.mpr ⟨hnz, hf⟩)
    · rw [ite_eq_right hf]

private theorem facePreimageCoeff_add {X : Type u} [TopologicalSpace X] {R : Type v} [Ring R]
    {n : ℕ} (c₁ c₂ : LocallyFiniteSingularChain X R (n + 1))
    (i : Fin (n + 2)) (τ : SingularSimplex X n) :
    facePreimageCoeff (c₁ + c₂) i τ = facePreimageCoeff c₁ i τ + facePreimageCoeff c₂ i τ := by
  classical
  let S := (finite_facePreimage (c₁ + c₂) i τ).toFinset ∪
    ((finite_facePreimage c₁ i τ).toFinset ∪ (finite_facePreimage c₂ i τ).toFinset)
  rw [facePreimageCoeff_eq_sum_ite (c₁ + c₂) i τ (S := S) Finset.subset_union_left,
    facePreimageCoeff_eq_sum_ite c₁ i τ (S := S)
      (Finset.subset_union_left.trans Finset.subset_union_right),
    facePreimageCoeff_eq_sum_ite c₂ i τ (S := S)
      (Finset.subset_union_right.trans Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hf : singularFaceMap i σ = τ <;> simp [hf]

private theorem facePreimageCoeff_smul {X : Type u} [TopologicalSpace X] {R : Type v} [Ring R]
    {n : ℕ} (r : R) (c : LocallyFiniteSingularChain X R (n + 1))
    (i : Fin (n + 2)) (τ : SingularSimplex X n) :
    facePreimageCoeff (r • c) i τ = r * facePreimageCoeff c i τ := by
  classical
  let S := (finite_facePreimage c i τ).toFinset
  have hsub : (finite_facePreimage (r • c) i τ).toFinset ⊆ S := fun σ hσ ↦ by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      LocallyFiniteSingularChain.smul_apply] at hσ ⊢
    exact ⟨fun h0 ↦ hσ.1 (by rw [h0, mul_zero]), hσ.2⟩
  rw [facePreimageCoeff_eq_sum_ite (r • c) i τ hsub,
    facePreimageCoeff_eq_sum_ite c i τ (Finset.Subset.refl _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hf : singularFaceMap i σ = τ <;> simp [hf]

/-- The alternating boundary map `∂_n : C_{n+1}^{LF}(X; R) →ₗ[R] C_n^{LF}(X; R)` on locally finite
singular chains. -/
noncomputable def locallyFiniteSingularBoundary (X : Type u) [TopologicalSpace X]
    (R : Type v) [Ring R] (n : ℕ) :
    LocallyFiniteSingularChain X R (n + 1) →ₗ[R] LocallyFiniteSingularChain X R n where
  toFun c :=
    { toFun := fun τ ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • facePreimageCoeff c i τ
      locally_finite' := fun K hK ↦ by
        classical
        let F := c.locally_finite hK
        let faces : Set (SingularSimplex X n) :=
          ⋃ i : Fin (n + 2), (singularFaceMap i) '' {σ | c σ ≠ 0 ∧ (Set.range σ ∩ K).Nonempty}
        have hfin : faces.Finite := Set.finite_iUnion fun i ↦ F.image (singularFaceMap i)
        refine hfin.subset fun τ ⟨hne, hmeet⟩ ↦ ?_
        have hex : ∃ i : Fin (n + 2), facePreimageCoeff c i τ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (by simp [hall])
        obtain ⟨i, hi⟩ := hex
        obtain ⟨σ, hσmem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        obtain ⟨hcσ, rfl⟩ := (finite_facePreimage c i τ).mem_toFinset.mp hσmem
        refine Set.mem_iUnion.mpr ⟨i, σ, ⟨hcσ, ?_⟩, rfl⟩
        obtain ⟨y, hyτ, hyK⟩ := hmeet
        exact ⟨y, range_singularFaceMap_subset i σ hyτ, hyK⟩ }
  map_add' c₁ c₂ := by
    ext τ
    simp only [LocallyFiniteSingularChain.coe_mk, LocallyFiniteSingularChain.add_apply,
      facePreimageCoeff_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    ext τ
    simp only [LocallyFiniteSingularChain.coe_mk, RingHom.id_apply,
      LocallyFiniteSingularChain.smul_apply, facePreimageCoeff_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((-1 : ℤ) ^ (i : ℕ)) • (r • facePreimageCoeff c i τ) =
      r • (((-1 : ℤ) ^ (i : ℕ)) • facePreimageCoeff c i τ)
    exact smul_comm ((-1 : ℤ) ^ (i : ℕ)) r (facePreimageCoeff c i τ)

private theorem facePreimageCoeff_boundary_eq_sum {X : Type u} [TopologicalSpace X] {R : Type v}
    [Ring R] {n : ℕ} [DecidableEq (SingularSimplex X n)]
    (c : LocallyFiniteSingularChain X R (n + 2)) (i : Fin (n + 2)) (ρ : SingularSimplex X n) :
    facePreimageCoeff (locallyFiniteSingularBoundary X R (n + 1) c) i ρ =
      ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) •
        ∑ σ ∈ (c.locally_finite (isCompact_range ρ.continuous)).toFinset,
          if singularFaceMap i (singularFaceMap j σ) = ρ then c σ else 0 := by
  classical
  have hcomp : IsCompact (Set.range ρ) := isCompact_range ρ.continuous
  let S := (c.locally_finite hcomp).toFinset
  let d₁ := locallyFiniteSingularBoundary X R (n + 1) c
  let U_i : Finset (SingularSimplex X (n + 1)) :=
    (finite_facePreimage d₁ i ρ).toFinset ∪
      Finset.biUnion Finset.univ fun j : Fin (n + 3) ↦ S.image (singularFaceMap j)
  -- Step 1: Expand `facePreimageCoeff d₁ i ρ` over `U_i` and commute the outer `j`-sum.
  rw [facePreimageCoeff_eq_sum_ite d₁ i ρ (S := U_i) Finset.subset_union_left]
  have hswap : (∑ τ ∈ U_i, if singularFaceMap i τ = ρ then d₁ τ else 0) =
      ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ ∈ U_i, if singularFaceMap i τ = ρ then facePreimageCoeff c j τ else 0 := by
    trans ∑ τ ∈ U_i, ∑ j : Fin (n + 3),
      (-1 : ℤ) ^ (j : ℕ) • (if singularFaceMap i τ = ρ then facePreimageCoeff c j τ else 0)
    · refine Finset.sum_congr rfl fun τ _ ↦ ?_
      change (if singularFaceMap i τ = ρ then
        ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) • facePreimageCoeff c j τ else 0) = _
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.smul_sum.symm
  rw [hswap]
  -- Step 2: Expand each inner `facePreimageCoeff c j τ` over `S` and collapse the `τ`-sum.
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  have hinner : ∀ τ ∈ U_i,
      (if singularFaceMap i τ = ρ then facePreimageCoeff c j τ else 0) =
        ∑ σ ∈ S, if singularFaceMap j σ = τ ∧ singularFaceMap i τ = ρ then c σ else 0 := by
    intro τ _
    by_cases hf : singularFaceMap i τ = ρ
    · have hsubS : (finite_facePreimage c j τ).toFinset ⊆ S := fun σ hσ ↦ by
        obtain ⟨hcσ, hfj⟩ := (finite_facePreimage c j τ).mem_toFinset.mp hσ
        refine (c.locally_finite hcomp).mem_toFinset.mpr ⟨hcσ, ?_⟩
        obtain ⟨y, hy⟩ := Set.range_nonempty ρ
        have hyτ : y ∈ Set.range τ := range_singularFaceMap_subset i τ (hf.symm ▸ hy)
        exact ⟨y, range_singularFaceMap_subset j σ (hfj.symm ▸ hyτ), hy⟩
      rw [ite_eq_left hf, facePreimageCoeff_eq_sum_ite c j τ hsubS]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hfj : singularFaceMap j σ = τ <;> simp [hfj, hf]
    · rw [ite_eq_right hf]
      exact (Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun h ↦ hf h.2).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσS ↦ ?_
  by_cases hcomp_eq : singularFaceMap i (singularFaceMap j σ) = ρ
  · have hmemU : singularFaceMap j σ ∈ U_i :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hσS⟩)
    rw [ite_eq_left hcomp_eq, Finset.sum_eq_single (singularFaceMap j σ)]
    · rw [ite_eq_left ⟨rfl, hcomp_eq⟩]
    · intro τ _ hneτ; exact ite_eq_right fun h ↦ hneτ h.1.symm
    · intro habs; exact False.elim (habs hmemU)
  · rw [ite_eq_right hcomp_eq]
    exact Finset.sum_eq_zero fun τ _ ↦
      ite_eq_right fun (h : singularFaceMap j σ = τ ∧ singularFaceMap i τ = ρ) ↦
        hcomp_eq (h.1 ▸ h.2)

/-- The locally finite singular boundary operator satisfies `∂_n ∘ ∂_{n+1} = 0`. -/
theorem locallyFiniteSingularBoundary_comp_locallyFiniteSingularBoundary
    (X : Type u) [TopologicalSpace X] (R : Type v) [Ring R] (n : ℕ) :
    (locallyFiniteSingularBoundary X R n).comp
      (locallyFiniteSingularBoundary X R (n + 1)) = 0 := by
  classical
  ext c ρ
  let S := (c.locally_finite (isCompact_range ρ.continuous)).toFinset
  -- Step 1: Expand `(∂_n (∂_{n+1} c)) ρ` into a double alternating sum over `j` and `i`.
  have hsum_eq :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        facePreimageCoeff (locallyFiniteSingularBoundary X R (n + 1) c) i ρ) =
      ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) •
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ∑ σ ∈ S, if singularFaceMap i (singularFaceMap j σ) = ρ then c σ else 0 := by
    trans ∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
      (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (j : ℕ) •
        ∑ σ ∈ S, if singularFaceMap i (singularFaceMap j σ) = ρ then c σ else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [facePreimageCoeff_boundary_eq_sum c i ρ, Finset.smul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  -- Step 2: Cancel opposite-sign face pairs using `δ_i ∘ δ_j = δ_{j+1} ∘ δ_i`.
  change ∑ i : Fin (n + 2),
    (-1 : ℤ) ^ (i : ℕ) • facePreimageCoeff (locallyFiniteSingularBoundary X R (n + 1) c) i ρ = 0
  rw [hsum_eq]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun j i ↦ ∑ σ ∈ S, if singularFaceMap i (singularFaceMap j σ) = ρ then c σ else 0)
    (fun i j hij ↦ Finset.sum_congr rfl fun σ _ ↦ by
      rw [singularFaceMap_singularFaceMap_of_le σ hij])

/-- Locally finite singular `n`-cycles: all chains for `n = 0`, and `ker ∂_{n-1}` for `n ≥ 1`. -/
@[expose]
noncomputable def locallyFiniteSingularCycles (X : Type u) [TopologicalSpace X]
    (R : Type v) [Ring R] : (n : ℕ) → Submodule R (LocallyFiniteSingularChain X R n)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (locallyFiniteSingularBoundary X R m)

/-- Locally finite singular `n`-boundaries: `range ∂_n ≤ Z_n^{LF}(X; R)`. -/
@[expose]
noncomputable def locallyFiniteSingularBoundaries (X : Type u) [TopologicalSpace X]
    (R : Type v) [Ring R] (n : ℕ) : Submodule R (locallyFiniteSingularCycles X R n) :=
  (LinearMap.range (locallyFiniteSingularBoundary X R n)).comap
    (locallyFiniteSingularCycles X R n).subtype

/-- The `n`-th **locally finite singular homology** module `H_n^{LF}(X; R)`. -/
@[expose]
def LocallyFiniteSingularHomology (X : Type u) [TopologicalSpace X]
    (R : Type v) [Ring R] (n : ℕ) : Type (max u v) :=
  (locallyFiniteSingularCycles X R n) ⧸ (locallyFiniteSingularBoundaries X R n)

/-- Additive commutative group structure on `LocallyFiniteSingularHomology X R n`. -/
noncomputable instance instAddCommGroupLocallyFiniteSingularHomology (X : Type u)
    [TopologicalSpace X] (R : Type v) [Ring R] (n : ℕ) :
    AddCommGroup (LocallyFiniteSingularHomology X R n) :=
  Submodule.Quotient.addCommGroup _

/-- Left `R`-module structure on `LocallyFiniteSingularHomology X R n`. -/
noncomputable instance instModuleLocallyFiniteSingularHomology (X : Type u)
    [TopologicalSpace X] (R : Type v) [Ring R] (n : ℕ) :
    Module R (LocallyFiniteSingularHomology X R n) :=
  Submodule.Quotient.module _

/-- Every empty space has trivial locally finite singular homology in all degrees. -/
theorem subsingleton_locallyFiniteSingularHomology_of_isEmpty (X : Type u) [TopologicalSpace X]
    [IsEmpty X] (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton (LocallyFiniteSingularHomology X R n) := by
  have hempty : IsEmpty (SingularSimplex X n) :=
    ⟨fun σ ↦ isEmptyElim (σ (Classical.arbitrary _))⟩
  have hchain : Subsingleton (LocallyFiniteSingularChain X R n) :=
    ⟨fun c₁ c₂ ↦ LocallyFiniteSingularChain.ext fun σ ↦ hempty.elim σ⟩
  have hcyc : Subsingleton (locallyFiniteSingularCycles X R n) :=
    ⟨fun a b ↦ Subtype.ext (hchain.elim a.1 b.1)⟩
  exact ⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ by rw [hcyc.elim a b]⟩

/-- For the one-point space `PUnit`, `H_0^{LF}(PUnit; R) ≃ₗ[R] R`. -/
noncomputable def locallyFiniteSingularHomologyZeroLinearEquivPUnit (R : Type v) [Ring R] :
    LocallyFiniteSingularHomology PUnit.{u + 1} R 0 ≃ₗ[R] R := by
  classical
  let pt0 : SingularSimplex PUnit.{u + 1} 0 := ContinuousMap.const _ PUnit.unit
  let pt1 : SingularSimplex PUnit.{u + 1} 1 := ContinuousMap.const _ PUnit.unit
  have huniq0 : ∀ σ : SingularSimplex PUnit.{u + 1} 0, σ = pt0 := fun _ ↦ by ext
  have huniq1 : ∀ σ : SingularSimplex PUnit.{u + 1} 1, σ = pt1 := fun _ ↦ by ext
  have hb0 : locallyFiniteSingularBoundary PUnit.{u + 1} R 0 = 0 := by
    ext c τ
    rw [LinearMap.zero_apply, LocallyFiniteSingularChain.zero_apply]
    change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • facePreimageCoeff c i τ = 0
    have hcoeff : ∀ i : Fin 2, facePreimageCoeff c i τ = c pt1 := fun i ↦ by
      rw [facePreimageCoeff_eq_sum_ite c i τ
        (fun σ _ ↦ Finset.mem_singleton.mpr (huniq1 σ)), Finset.sum_singleton,
        ite_eq_left (by rw [huniq0 (singularFaceMap i pt1), huniq0 τ])]
    simp [Fin.sum_univ_two, hcoeff]
  have hbot : locallyFiniteSingularBoundaries PUnit.{u + 1} R 0 = ⊥ := by
    rw [locallyFiniteSingularBoundaries, hb0, LinearMap.range_zero, Submodule.comap_bot,
      Submodule.ker_subtype]
  let evalMap : LocallyFiniteSingularChain PUnit.{u + 1} R 0 ≃ₗ[R] R :=
    { toFun := fun c ↦ c pt0
      invFun := fun r ↦ ⟨fun _ ↦ r, fun _ _ ↦
        (Set.finite_singleton pt0).subset fun σ _ ↦ huniq0 σ⟩
      left_inv := fun c ↦ by ext σ; rw [huniq0 σ]; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (Submodule.quotEquivOfEqBot _ hbot).trans
    ((Submodule.topEquiv : locallyFiniteSingularCycles PUnit.{u + 1} R 0 ≃ₗ[R] _).trans evalMap)

end SingularBoundary

end AlgebraicTopology
