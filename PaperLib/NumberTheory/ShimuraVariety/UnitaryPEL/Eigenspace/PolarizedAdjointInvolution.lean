module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Polarized Adjoint Involution, Trace-Zero Decomposition, and Orthogonal/Symplectic Dimensions

Canonical textbook algebraic theory of the adjoint conjugation representation `ad(ρ)` on square
matrices and its trace-zero subrepresentation `sl(ι, R) = ad⁰(ρ)`, the polarized conjugate-duality
involution `θ_J(X) = -J⁻¹ Xᵀ J` attached to an invertible pairing `J ∈ GL ι R` (`Jᵀ = ε • J`,
`ε ∈ {±1}`), its intertwining law `θ_J (ad(ρ)(g)(X)) = ad(ρ)(τ g)(θ_J(X))` under
`IsConjugateSelfDual τ χ ρ J`, the Clozel--Harris--Taylor `c`-twisted adjoint representation of
an index-`2` supergroup, and the `+1 / -1` direct-sum parity splitting of `Matrix ι ι K` and
`sl(ι, K)` in odd characteristic (`2 ≠ 0`) with exact orthogonal and symplectic dimension formulas,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `traceZeroMatrices`, `adjointRep`, `traceZeroAdjointRep`: trace-zero matrices `sl(ι, R)` and the
  adjoint representation `ad(ρ)` together with its `G`-invariant trace-zero subrepresentation.
* `polarizedAdjointInvolution`, `polarizedAdjointPlus`, `polarizedAdjointMinus`: the canonical
  conjugate-duality involution `θ_J(X) = -J⁻¹ Xᵀ J` and its `+1` / `-1` eigenspaces.
* `polarizedAdjointPlusRep`, `polarizedAdjointMinusRep`: `G`-invariant `+1` and `-1` adjoint
  subrepresentations for a self-dual polarized representation.
* `subgroupConjEquiv`, `polarizedAdjointFullRep`: index-`2` conjugation automorphism and the
  Clozel--Harris--Taylor `c`-twisted adjoint extension to an index-`2` supergroup.

## Main results

* `finrank_traceZeroMatrices`: `dim sl(ι, K) + 1 = (card ι)²` for nonempty finite `ι`.
* `polarizedAdjointInvolution_involutive`, `polarizedAdjointInvolution_intertwines_adjointRep`,
  `polarizedAdjointInvolution_comm_adjointRep`, `polarizedAdjointFullRep_apply_mem`,
  `polarizedAdjointFullRep_apply_c`: involutivity, conjugate-self-dual intertwining, and
  supergroup extension laws.
* `mem_polarizedAdjointPlus_iff_pairing`, `polarizedAdjointPlus_le_traceZeroMatrices`,
  `isCompl_polarizedAdjointPlus_minus`, `finrank_polarizedAdjointPlus_add_minus`,
  `finrank_polarizedAdjoint_traceZero_add`, `finrank_polarizedAdjointPlus_orthogonal`,
  `finrank_polarizedAdjointPlus_symplectic`: Lie-algebra pairing characterization, automatic trace
  vanishing, direct-sum parity decompositions, and exact dimension formulas
  `dim ad⁺ + dim ad⁻ = n²`, `2 * dim ad⁺ = n(n ∓ 1)`.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968,
  Chapter I.
-/

public section

noncomputable section

namespace PaperLib.PolarizedAdjointInvolution

open Matrix Module Submodule
open PaperLib.GaloisLatticeReduction

/-! ### Section 1: Trace-Zero Subspace & Adjoint Representation -/

section TraceZero

/-- Trace-zero matrix submodule `sl(ι, R) = ker(trace)`. -/
def traceZeroMatrices (ι R : Type*) [Fintype ι] [CommRing R] : Submodule R (Matrix ι ι R) :=
  LinearMap.ker (Matrix.traceLinearMap ι R R)

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Membership criterion for `traceZeroMatrices ι R`. -/
@[simp]
lemma mem_traceZeroMatrices_iff (X : Matrix ι ι R) :
    X ∈ traceZeroMatrices ι R ↔ X.trace = 0 := by rfl

/-- Over any field `K` and nonempty finite index `ι`, `dim sl(ι, K) + 1 = (card ι)²`. -/
theorem finrank_traceZeroMatrices {K : Type*} [Field K] [Nonempty ι] :
    Module.finrank K (traceZeroMatrices ι K) + 1 = Fintype.card ι * Fintype.card ι := by
  classical
  have hsurj : LinearMap.range (Matrix.traceLinearMap ι K K) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨Matrix.single i₀ i₀ c, ?_⟩
    simp [Matrix.traceLinearMap, Matrix.trace, Matrix.diag, Matrix.single_apply]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap ι K K)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self,
    mul_one, add_comm] at hrn
  exact hrn

end TraceZero

section PolarizedAdjoint

variable {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]

private lemma rho_mul_inv (ρ : G →* GL ι R) (g : G) :
    (ρ g : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R) = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

private lemma rho_inv_mul (ρ : G →* GL ι R) (g : G) :
    (ρ g⁻¹ : Matrix ι ι R) * (ρ g : Matrix ι ι R) = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

/-- The adjoint conjugation representation `ad(ρ)(g)(X) = ρ(g) * X * ρ(g)⁻¹` of `ρ : G →* GL ι R`
on `Matrix ι ι R`. -/
def adjointRep (ρ : G →* GL ι R) : Representation R G (Matrix ι ι R) where
  toFun g :=
    { toFun := fun X ↦ (ρ g : Matrix ι ι R) * X * (ρ g⁻¹ : Matrix ι ι R)
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp }
  map_one' := by ext X i j; simp
  map_mul' g₁ g₂ := by
    ext X i j
    change ((ρ (g₁ * g₂) : Matrix ι ι R) * X * (ρ (g₁ * g₂)⁻¹ : Matrix ι ι R)) i j =
      ((ρ g₁ : Matrix ι ι R) * ((ρ g₂ : Matrix ι ι R) * X * (ρ g₂⁻¹ : Matrix ι ι R)) *
        (ρ g₁⁻¹ : Matrix ι ι R)) i j
    rw [map_mul, _root_.mul_inv_rev, map_mul, Units.val_mul, Units.val_mul]
    simp [Matrix.mul_assoc]

/-- Explicit matrix formula for `adjointRep ρ g X`. -/
@[simp]
lemma adjointRep_apply (ρ : G →* GL ι R) (g : G) (X : Matrix ι ι R) :
    adjointRep ρ g X = (ρ g : Matrix ι ι R) * X * (ρ g⁻¹ : Matrix ι ι R) := by rfl

/-- Adjoint conjugation preserves matrix trace. -/
lemma trace_adjointRep (ρ : G →* GL ι R) (g : G) (X : Matrix ι ι R) :
    (adjointRep ρ g X).trace = X.trace := by
  rw [adjointRep_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, rho_inv_mul, Matrix.one_mul]

/-- `traceZeroMatrices ι R` is `G`-invariant under `adjointRep ρ`. -/
lemma adjointRep_mem_traceZeroMatrices (ρ : G →* GL ι R) (g : G) {X : Matrix ι ι R}
    (hX : X ∈ traceZeroMatrices ι R) :
    adjointRep ρ g X ∈ traceZeroMatrices ι R := by
  rw [mem_traceZeroMatrices_iff, trace_adjointRep]; exact hX

/-- The trace-zero adjoint representation `ad⁰(ρ)` on `traceZeroMatrices ι R`. -/
def traceZeroAdjointRep (ρ : G →* GL ι R) : Representation R G (traceZeroMatrices ι R) where
  toFun g :=
    { toFun := fun X ↦ ⟨adjointRep ρ g X.1, adjointRep_mem_traceZeroMatrices ρ g X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (adjointRep ρ g) X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul (adjointRep ρ g) c X.1) }
  map_one' := by ext X i j; change (adjointRep ρ 1 X.1) i j = X.1 i j; simp
  map_mul' g₁ g₂ := by
    ext X i j
    change (adjointRep ρ (g₁ * g₂) X.1) i j = (adjointRep ρ g₁ (adjointRep ρ g₂ X.1)) i j
    rw [map_mul]; rfl

/-- Explicit matrix coercion for `traceZeroAdjointRep ρ g X`. -/
@[simp]
lemma traceZeroAdjointRep_apply (ρ : G →* GL ι R) (g : G) (X : traceZeroMatrices ι R) :
    (traceZeroAdjointRep ρ g X : Matrix ι ι R) = adjointRep ρ g X.1 := by rfl

/-! ### Section 2: Polarized Adjoint Involution & `c`-Twisted Supergroup Action -/

/-- The canonical polarized conjugate-duality involution `θ_J(X) = -J⁻¹ * Xᵀ * J` on
`Matrix ι ι R`. -/
def polarizedAdjointInvolution (J : GL ι R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun X := -(((J⁻¹ : GL ι R) : Matrix ι ι R) * Xᵀ * (J : Matrix ι ι R))
  map_add' X Y := by simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, neg_add]
  map_smul' c X := by simp

/-- Explicit matrix formula for `polarizedAdjointInvolution J X`. -/
@[simp]
lemma polarizedAdjointInvolution_apply (J : GL ι R) (X : Matrix ι ι R) :
    polarizedAdjointInvolution J X =
      -(((J⁻¹ : GL ι R) : Matrix ι ι R) * Xᵀ * (J : Matrix ι ι R)) := by rfl

/-- `θ_J` negates matrix trace (`tr(θ_J(X)) = -tr(X)`). -/
lemma trace_polarizedAdjointInvolution (J : GL ι R) (X : Matrix ι ι R) :
    (polarizedAdjointInvolution J X).trace = -X.trace := by
  rw [polarizedAdjointInvolution_apply, Matrix.trace_neg, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.trace_transpose]

/-- `θ_J` preserves the trace-zero matrix subspace `sl(ι, R)`. -/
lemma polarizedAdjointInvolution_mem_traceZero (J : GL ι R) {X : Matrix ι ι R}
    (hX : X ∈ traceZeroMatrices ι R) :
    polarizedAdjointInvolution J X ∈ traceZeroMatrices ι R := by
  rw [mem_traceZeroMatrices_iff, trace_polarizedAdjointInvolution,
    (mem_traceZeroMatrices_iff X).mp hX, neg_zero]

/-- For an `ε`-symmetric pairing (`Jᵀ = ε • J`, `ε² = 1`), `(J⁻¹)ᵀ = ε • J⁻¹`. -/
lemma inv_transpose_of_transpose_eq_smul {J : GL ι R} {ε : R} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R)) :
    ((J⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = ε • ((J⁻¹ : GL ι R) : Matrix ι ι R) := by
  have h1 : (J : Matrix ι ι R)ᵀ * ((J⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  rw [hJ, Matrix.smul_mul] at h1
  have h2 := congrArg (fun M ↦ ε • (((J⁻¹ : GL ι R) : Matrix ι ι R) * M)) h1
  simp only [Matrix.mul_smul, smul_smul, hε2, one_smul, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul, Matrix.mul_one] at h2
  exact h2

/-- **Involutivity of `θ_J`**: whenever `Jᵀ = ε • J` with `ε² = 1` (covering both orthogonal
`ε = 1` and symplectic `ε = -1` pairings), `θ_J (θ_J X) = X`. -/
lemma polarizedAdjointInvolution_involutive {J : GL ι R} {ε : R} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R)) (X : Matrix ι ι R) :
    polarizedAdjointInvolution J (polarizedAdjointInvolution J X) = X := by
  have hJinvT := inv_transpose_of_transpose_eq_smul hε2 hJ
  simp only [polarizedAdjointInvolution_apply, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hJ, hJinvT,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, hε2, one_smul]
  calc ((J⁻¹ : GL ι R) : Matrix ι ι R) *
          ((J : Matrix ι ι R) * (X * ((J⁻¹ : GL ι R) : Matrix ι ι R))) * (J : Matrix ι ι R)
      = (((J⁻¹ : GL ι R) : Matrix ι ι R) * (J : Matrix ι ι R)) * X *
          (((J⁻¹ : GL ι R) : Matrix ι ι R) * (J : Matrix ι ι R)) := by simp [Matrix.mul_assoc]
    _ = X := by rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Intertwining of `θ_J` with `ad(ρ)` under Conjugate-Self-Duality**: if
`IsConjugateSelfDual τ χ ρ J`, then `θ_J (ad(ρ)(g)(X)) = ad(ρ)(τ g)(θ_J(X))` for every `g : G`
and `X : Matrix ι ι R` (the multiplier character `χ` cancels identically). -/
theorem polarizedAdjointInvolution_intertwines_adjointRep {τ : G ≃* G} {χ : G →* Rˣ}
    {ρ : G →* GL ι R} {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J)
    (g : G) (X : Matrix ι ι R) :
    polarizedAdjointInvolution J (adjointRep ρ g X) =
      adjointRep (conjRep τ ρ) g (polarizedAdjointInvolution J X) := by
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd g
  have hright : (ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) =
      (χ g : R) • ((J : Matrix ι ι R) * (ρ (τ g)⁻¹ : Matrix ι ι R)) := by
    have h1 := congrArg (· * (ρ (τ g)⁻¹ : Matrix ι ι R)) hpair
    rw [Matrix.mul_assoc, rho_mul_inv ρ (τ g), Matrix.mul_one, Matrix.smul_mul] at h1
    exact h1
  have hleft : ((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ =
      (((χ g)⁻¹ : Rˣ) : R) • ((ρ (τ g) : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R)) := by
    have h1 := congrArg (fun M ↦ (((χ g)⁻¹ : Rˣ) : R) •
      ((ρ (τ g) : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) *
        (ρ g⁻¹ : Matrix ι ι R)ᵀ * M)) hpair
    have hρT : (ρ g⁻¹ : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, rho_mul_inv, Matrix.transpose_one]
    have hL : (ρ (τ g) : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) *
        (ρ g⁻¹ : Matrix ι ι R)ᵀ *
        ((ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R)) =
        (ρ (τ g) : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R) := by
      calc _ = (ρ (τ g) : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) *
            ((ρ g⁻¹ : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ) * (J : Matrix ι ι R) *
            (ρ (τ g) : Matrix ι ι R) := by simp [Matrix.mul_assoc]
        _ = (ρ (τ g) : Matrix ι ι R) * (((J⁻¹ : GL ι R) : Matrix ι ι R) * (J : Matrix ι ι R)) *
            (ρ (τ g) : Matrix ι ι R) := by rw [hρT, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (ρ (τ g) : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R) := by
            rw [Units.inv_mul, Matrix.mul_one]
    rw [hL, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul] at h1
    have h2 := congrArg (fun M ↦ (ρ (τ g)⁻¹ : Matrix ι ι R) * M * ((J⁻¹ : GL ι R) : Matrix ι ι R))
      h1
    simp only [Matrix.mul_smul, Matrix.smul_mul] at h2
    have hR : (ρ (τ g)⁻¹ : Matrix ι ι R) * ((ρ (τ g) : Matrix ι ι R) *
        ((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ * (J : Matrix ι ι R)) *
        ((J⁻¹ : GL ι R) : Matrix ι ι R) =
        ((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ := by
      calc _ = ((ρ (τ g)⁻¹ : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R)) *
            ((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ *
            ((J : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R)) := by simp [Matrix.mul_assoc]
        _ = ((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ := by
            rw [rho_inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
    have hL' : (ρ (τ g)⁻¹ : Matrix ι ι R) * ((ρ (τ g) : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R)) *
        ((J⁻¹ : GL ι R) : Matrix ι ι R) =
        (ρ (τ g) : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) := by
      rw [← Matrix.mul_assoc (ρ (τ g)⁻¹ : Matrix ι ι R), rho_inv_mul, Matrix.one_mul]
    rw [hL', hR] at h2
    exact h2.symm
  simp only [polarizedAdjointInvolution_apply, adjointRep_apply, conjRep_apply,
    Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  have hτinv : (τ g⁻¹ : G) = (τ g)⁻¹ := map_inv τ g
  rw [hτinv]
  calc ((J⁻¹ : GL ι R) : Matrix ι ι R) *
          ((ρ g⁻¹ : Matrix ι ι R)ᵀ * (Xᵀ * (ρ g : Matrix ι ι R)ᵀ)) * (J : Matrix ι ι R)
      = (((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ) * Xᵀ *
          ((ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R)) := by simp [Matrix.mul_assoc]
    _ = ((((χ g)⁻¹ : Rˣ) : R) • ((ρ (τ g) : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R))) *
          Xᵀ * ((χ g : R) • ((J : Matrix ι ι R) * (ρ (τ g)⁻¹ : Matrix ι ι R))) := by
        rw [hleft, hright]
    _ = (ρ (τ g) : Matrix ι ι R) *
          (((J⁻¹ : GL ι R) : Matrix ι ι R) * Xᵀ * (J : Matrix ι ι R)) *
          (ρ (τ g)⁻¹ : Matrix ι ι R) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
          Matrix.mul_assoc]

/-- Under a self-dual polarized pairing `IsConjugateSelfDual (MulEquiv.refl G) χ ρ J`, `θ_J`
commutes strictly with `adjointRep ρ g` for every `g : G`. -/
theorem polarizedAdjointInvolution_comm_adjointRep {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (g : G) (X : Matrix ι ι R) :
    polarizedAdjointInvolution J (adjointRep ρ g X) =
      adjointRep ρ g (polarizedAdjointInvolution J X) := by
  have h := polarizedAdjointInvolution_intertwines_adjointRep hsd g X
  simpa [adjointRep_apply, conjRep_apply] using h

/-- Conjugation automorphism `h ↦ c * h * c` of a `c`-normalized subgroup `H ≤ G` (`c² = 1`). -/
def subgroupConjEquiv (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) : H ≃* H where
  toFun h := ⟨c * h.1 * c, hcH h.1 h.2⟩
  invFun h := ⟨c * h.1 * c, hcH h.1 h.2⟩
  left_inv h := Subtype.ext <| by
    calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
      _ = h.1 := by rw [hc, one_mul, mul_one]
  right_inv h := Subtype.ext <| by
    calc c * (c * h.1 * c) * c = (c * c) * h.1 * (c * c) := by group
      _ = h.1 := by rw [hc, one_mul, mul_one]
  map_mul' h₁ h₂ := Subtype.ext <| by
    calc c * (h₁.1 * h₂.1) * c = c * h₁.1 * 1 * h₂.1 * c := by simp [mul_assoc]
      _ = c * h₁.1 * (c * c) * h₂.1 * c := by rw [hc]
      _ = (c * h₁.1 * c) * (c * h₂.1 * c) := by group

/-- Explicit value of `subgroupConjEquiv`. -/
@[simp]
lemma subgroupConjEquiv_apply (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (h : H) :
    (subgroupConjEquiv H c hc hcH h : G) = c * h.1 * c := by rfl

/-- **Clozel--Harris--Taylor `c`-Twisted Adjoint Extension to an Index-2 Supergroup**: given an
index-2 subgroup `H ≤ G`, an involution `c ∈ G \ H` (`c² = 1`, `c H c ⊆ H`), a representation
`ρ : H →* GL ι R` conjugate-self-dual for `subgroupConjEquiv H c hc hcH` and an `ε`-symmetric
pairing `J` (`Jᵀ = ε • J`, `ε² = 1`), the `c`-twisted adjoint representation of `G` on
`Matrix ι ι R` restricts to `adjointRep ρ` on `H` and acts by `θ_J` on `c`. -/
def polarizedAdjointFullRep (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    {χ : H →* Rˣ} {ρ : H →* GL ι R} {J : GL ι R} {ε : R} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R))
    (hcsd : IsConjugateSelfDual (subgroupConjEquiv H c hc hcH) χ ρ J) :
    Representation R G (Matrix ι ι R) := by
  classical
  let τH := subgroupConjEquiv H c hc hcH
  have hτ2 : ∀ x : H, τH (τH x) = x := fun x ↦ Subtype.ext <| by
    change c * (c * x.1 * c) * c = x.1
    calc c * (c * x.1 * c) * c = (c * c) * x.1 * (c * c) := by group
      _ = x.1 := by rw [hc, one_mul, mul_one]
  have hθ_comm' : ∀ (h : H) (X : Matrix ι ι R),
      adjointRep ρ h (polarizedAdjointInvolution J X) =
        polarizedAdjointInvolution J (adjointRep ρ (τH h) X) := fun h X ↦ by
    have h1 := polarizedAdjointInvolution_intertwines_adjointRep hcsd (τH h) X
    have h3 : adjointRep (conjRep τH ρ) (τH h) = adjointRep ρ h := by
      ext Y i j
      simp only [adjointRep_apply, conjRep_apply, map_inv, hτ2 h]
    rw [h3] at h1
    exact h1.symm
  let act : G → (Matrix ι ι R →ₗ[R] Matrix ι ι R) := fun g ↦
    if hg : g ∈ H then adjointRep ρ ⟨g, hg⟩
    else (polarizedAdjointInvolution J).comp (adjointRep ρ ⟨c * g, (hcov g).resolve_left hg⟩)
  refine
    { toFun := act
      map_one' := by simp only [act, H.one_mem, ↓reduceDIte]; exact map_one (adjointRep ρ)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun X ↦ ?_ }
  by_cases h1 : g₁ ∈ H <;> by_cases h2 : g₂ ∈ H
  · have h12 : g₁ * g₂ ∈ H := H.mul_mem h1 h2
    simp only [act, h1, h2, h12, ↓reduceDIte, mul_apply_eq_comp]
    have hmul : (⟨g₁ * g₂, h12⟩ : H) = ⟨g₁, h1⟩ * ⟨g₂, h2⟩ := rfl
    rw [hmul, map_mul]; rfl
  · have h2c : c * g₂ ∈ H := (hcov g₂).resolve_left h2
    have h12 : g₁ * g₂ ∉ H := fun hmem ↦ h2 (by
      have := H.mul_mem (H.inv_mem h1) hmem; simpa [mul_assoc] using this)
    have hc12 : c * (g₁ * g₂) ∈ H := (hcov (g₁ * g₂)).resolve_left h12
    simp only [act, h1, h2, h12, ↓reduceDIte, mul_apply_eq_comp, LinearMap.comp_apply]
    rw [hθ_comm' ⟨g₁, h1⟩]
    congr 1
    have hmul : (⟨c * (g₁ * g₂), hc12⟩ : H) = τH ⟨g₁, h1⟩ * ⟨c * g₂, h2c⟩ := Subtype.ext <| by
      change c * (g₁ * g₂) = (c * g₁ * c) * (c * g₂)
      calc c * (g₁ * g₂) = c * g₁ * 1 * g₂ := by simp [mul_assoc]
        _ = c * g₁ * (c * c) * g₂ := by rw [hc]
        _ = (c * g₁ * c) * (c * g₂) := by group
    rw [hmul, map_mul]; rfl
  · have h1c : c * g₁ ∈ H := (hcov g₁).resolve_left h1
    have h12 : g₁ * g₂ ∉ H := fun hmem ↦ h1 (by
      have := H.mul_mem hmem (H.inv_mem h2); simpa [mul_assoc] using this)
    have hc12 : c * (g₁ * g₂) ∈ H := (hcov (g₁ * g₂)).resolve_left h12
    simp only [act, h1, h2, h12, ↓reduceDIte, mul_apply_eq_comp, LinearMap.comp_apply]
    congr 1
    have hmul : (⟨c * (g₁ * g₂), hc12⟩ : H) = ⟨c * g₁, h1c⟩ * ⟨g₂, h2⟩ :=
      Subtype.ext (mul_assoc c g₁ g₂).symm
    rw [hmul, map_mul]; rfl
  · have h1c : c * g₁ ∈ H := (hcov g₁).resolve_left h1
    have h2c : c * g₂ ∈ H := (hcov g₂).resolve_left h2
    have heq : g₁ * g₂ = (c * (c * g₁) * c) * (c * g₂) := by
      calc g₁ * g₂ = 1 * g₁ * 1 * g₂ := by simp
        _ = (c * c) * g₁ * (c * c) * g₂ := by rw [hc]
        _ = (c * (c * g₁) * c) * (c * g₂) := by group
    have h12 : g₁ * g₂ ∈ H := heq ▸ H.mul_mem (hcH (c * g₁) h1c) h2c
    simp only [act, h1, h2, h12, ↓reduceDIte, mul_apply_eq_comp, LinearMap.comp_apply]
    rw [hθ_comm' ⟨c * g₁, h1c⟩, polarizedAdjointInvolution_involutive hε2 hJ]
    have hmul : (⟨g₁ * g₂, h12⟩ : H) = τH ⟨c * g₁, h1c⟩ * ⟨c * g₂, h2c⟩ := Subtype.ext heq
    rw [hmul, map_mul]; rfl

/-- On `h ∈ H`, `polarizedAdjointFullRep` agrees with `adjointRep ρ`. -/
lemma polarizedAdjointFullRep_apply_mem (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    {χ : H →* Rˣ} {ρ : H →* GL ι R} {J : GL ι R} {ε : R} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R))
    (hcsd : IsConjugateSelfDual (subgroupConjEquiv H c hc hcH) χ ρ J)
    (h : H) (X : Matrix ι ι R) :
    polarizedAdjointFullRep H c hc hcH hcov hε2 hJ hcsd h.1 X = adjointRep ρ h X := by
  classical
  change (if hg : h.1 ∈ H then adjointRep ρ ⟨h.1, hg⟩ else _) X = adjointRep ρ h X
  simp [h.2]

/-- On `c ∈ G \ H`, `polarizedAdjointFullRep` acts by `polarizedAdjointInvolution J`. -/
lemma polarizedAdjointFullRep_apply_c (H : Subgroup G) (c : G) (hc : c * c = 1) (hcnotH : c ∉ H)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H)
    {χ : H →* Rˣ} {ρ : H →* GL ι R} {J : GL ι R} {ε : R} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R))
    (hcsd : IsConjugateSelfDual (subgroupConjEquiv H c hc hcH) χ ρ J) (X : Matrix ι ι R) :
    polarizedAdjointFullRep H c hc hcH hcov hε2 hJ hcsd c X =
      polarizedAdjointInvolution J X := by
  classical
  change (if hg : c ∈ H then _
    else (polarizedAdjointInvolution J).comp (adjointRep ρ ⟨c * c, (hcov c).resolve_left hg⟩)) X = _
  simp only [hcnotH, ↓reduceDIte, LinearMap.comp_apply]
  have h1 : (⟨c * c, (hcov c).resolve_left hcnotH⟩ : H) = 1 := Subtype.ext hc
  rw [h1, map_one]; rfl

/-! ### Section 3: `+1 / -1` Eigenspace Subrepresentations & Exact Dimension Formulas -/

/-- The `+1` eigenspace `ad⁺(J) = {X | θ_J(X) = X}` (orthogonal/symplectic Lie algebra). -/
def polarizedAdjointPlus (J : GL ι R) : Submodule R (Matrix ι ι R) :=
  LinearMap.ker (polarizedAdjointInvolution J - LinearMap.id)

/-- The `-1` eigenspace `ad⁻(J) = {X | θ_J(X) = -X}` of `θ_J`. -/
def polarizedAdjointMinus (J : GL ι R) : Submodule R (Matrix ι ι R) :=
  LinearMap.ker (polarizedAdjointInvolution J + LinearMap.id)

/-- Membership criterion for `polarizedAdjointPlus J`. -/
@[simp]
lemma mem_polarizedAdjointPlus_iff (J : GL ι R) (X : Matrix ι ι R) :
    X ∈ polarizedAdjointPlus J ↔ polarizedAdjointInvolution J X = X := by
  rw [polarizedAdjointPlus, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]

/-- Membership criterion for `polarizedAdjointMinus J`. -/
@[simp]
lemma mem_polarizedAdjointMinus_iff (J : GL ι R) (X : Matrix ι ι R) :
    X ∈ polarizedAdjointMinus J ↔ polarizedAdjointInvolution J X = -X := by
  rw [polarizedAdjointMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Bilinear Lie-algebra characterization of `ad⁺(J)`: `X ∈ ad⁺(J) ↔ Xᵀ * J + J * X = 0`. -/
theorem mem_polarizedAdjointPlus_iff_pairing (J : GL ι R) (X : Matrix ι ι R) :
    X ∈ polarizedAdjointPlus J ↔ Xᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * X = 0 := by
  rw [mem_polarizedAdjointPlus_iff, polarizedAdjointInvolution_apply]
  constructor
  · intro h
    have h1 := congrArg ((J : Matrix ι ι R) * ·) h
    simp only [Matrix.mul_neg] at h1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at h1
    rw [← h1, add_neg_cancel]
  · intro h
    have h1 : Xᵀ * (J : Matrix ι ι R) = -((J : Matrix ι ι R) * X) := eq_neg_of_add_eq_zero_left h
    have h2 := congrArg (fun M ↦ -(((J⁻¹ : GL ι R) : Matrix ι ι R) * M)) h1
    simp only [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h2
    exact h2

/-- Under `IsConjugateSelfDual (MulEquiv.refl G) χ ρ J`, `polarizedAdjointPlus J` is `G`-invariant
under `adjointRep ρ`. -/
lemma adjointRep_mem_polarizedAdjointPlus {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (g : G) {X : Matrix ι ι R}
    (hX : X ∈ polarizedAdjointPlus J) :
    adjointRep ρ g X ∈ polarizedAdjointPlus J := by
  rw [mem_polarizedAdjointPlus_iff, polarizedAdjointInvolution_comm_adjointRep hsd,
    (mem_polarizedAdjointPlus_iff J X).mp hX]

/-- Under `IsConjugateSelfDual (MulEquiv.refl G) χ ρ J`, `polarizedAdjointMinus J` is `G`-invariant
under `adjointRep ρ`. -/
lemma adjointRep_mem_polarizedAdjointMinus {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (g : G) {X : Matrix ι ι R}
    (hX : X ∈ polarizedAdjointMinus J) :
    adjointRep ρ g X ∈ polarizedAdjointMinus J := by
  rw [mem_polarizedAdjointMinus_iff, polarizedAdjointInvolution_comm_adjointRep hsd,
    (mem_polarizedAdjointMinus_iff J X).mp hX, map_neg]

/-- The polarized adjoint `+1` subrepresentation `ad⁺(ρ)` on `polarizedAdjointPlus J`. -/
def polarizedAdjointPlusRep (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Representation R G (polarizedAdjointPlus J) where
  toFun g :=
    { toFun := fun X ↦ ⟨adjointRep ρ g X.1, adjointRep_mem_polarizedAdjointPlus hsd g X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (adjointRep ρ g) X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul (adjointRep ρ g) c X.1) }
  map_one' := by ext X i j; change (adjointRep ρ 1 X.1) i j = X.1 i j; simp
  map_mul' g₁ g₂ := by
    ext X i j
    change (adjointRep ρ (g₁ * g₂) X.1) i j = (adjointRep ρ g₁ (adjointRep ρ g₂ X.1)) i j
    rw [map_mul]; rfl

/-- The polarized adjoint `-1` subrepresentation `ad⁻(ρ)` on `polarizedAdjointMinus J`. -/
def polarizedAdjointMinusRep (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Representation R G (polarizedAdjointMinus J) where
  toFun g :=
    { toFun := fun X ↦ ⟨adjointRep ρ g X.1, adjointRep_mem_polarizedAdjointMinus hsd g X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (adjointRep ρ g) X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul (adjointRep ρ g) c X.1) }
  map_one' := by ext X i j; change (adjointRep ρ 1 X.1) i j = X.1 i j; simp
  map_mul' g₁ g₂ := by
    ext X i j
    change (adjointRep ρ (g₁ * g₂) X.1) i j = (adjointRep ρ g₁ (adjointRep ρ g₂ X.1)) i j
    rw [map_mul]; rfl

/-- Explicit matrix coercion for `polarizedAdjointPlusRep ρ χ J hsd g X`. -/
@[simp]
lemma polarizedAdjointPlusRep_apply (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (g : G) (X : polarizedAdjointPlus J) :
    (polarizedAdjointPlusRep ρ χ J hsd g X : Matrix ι ι R) = adjointRep ρ g X.1 := by rfl

/-- Explicit matrix coercion for `polarizedAdjointMinusRep ρ χ J hsd g X`. -/
@[simp]
lemma polarizedAdjointMinusRep_apply (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (g : G) (X : polarizedAdjointMinus J) :
    (polarizedAdjointMinusRep ρ χ J hsd g X : Matrix ι ι R) = adjointRep ρ g X.1 := by rfl

end PolarizedAdjoint

section PolarizedAdjointDimensions

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- In odd characteristic (`2 ≠ 0`), every element of `polarizedAdjointPlus J` has trace `0`. -/
theorem polarizedAdjointPlus_le_traceZeroMatrices (h2 : (2 : K) ≠ 0) (J : GL ι K) :
    polarizedAdjointPlus J ≤ traceZeroMatrices ι K := by
  intro X hX
  rw [mem_traceZeroMatrices_iff]
  have htr : X.trace = -X.trace := by
    calc X.trace = (polarizedAdjointInvolution J X).trace := by
          rw [(mem_polarizedAdjointPlus_iff J X).mp hX]
      _ = -X.trace := trace_polarizedAdjointInvolution J X
  exact (mul_eq_zero.mp (by linear_combination htr : (2 : K) * X.trace = 0)).resolve_left h2

/-- **Direct-Sum Parity Splitting of `Matrix ι ι K` (`2 ≠ 0`)**: for any `ε`-symmetric pairing
`J` (`Jᵀ = ε • J`, `ε² = 1`), `Matrix ι ι K = ad⁺(J) ⊕ ad⁻(J)`. -/
theorem isCompl_polarizedAdjointPlus_minus (h2 : (2 : K) ≠ 0) {J : GL ι K} {ε : K}
    (hε2 : ε * ε = 1) (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) :
    IsCompl (polarizedAdjointPlus J) (polarizedAdjointMinus J) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X hP hM
    rw [mem_polarizedAdjointPlus_iff] at hP
    rw [mem_polarizedAdjointMinus_iff] at hM
    have h2X : (2 : K) • X = 0 := by
      rw [two_smul]
      have hneg : X = -X := hP.symm.trans hM
      nth_rw 1 [hneg]
      exact neg_add_cancel X
    exact (smul_eq_zero.mp h2X).resolve_left h2
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let Xp : Matrix ι ι K := (2 : K)⁻¹ • (X + polarizedAdjointInvolution J X)
    let Xm : Matrix ι ι K := (2 : K)⁻¹ • (X - polarizedAdjointInvolution J X)
    have hXp : Xp ∈ polarizedAdjointPlus J := by
      rw [mem_polarizedAdjointPlus_iff]
      simp only [Xp, map_smul, map_add, polarizedAdjointInvolution_involutive hε2 hJ, add_comm]
    have hXm : Xm ∈ polarizedAdjointMinus J := by
      rw [mem_polarizedAdjointMinus_iff]
      simp only [Xm, map_smul, map_sub, polarizedAdjointInvolution_involutive hε2 hJ, ← smul_neg,
        neg_sub]
    have hsum : Xp + Xm = X := by
      simp only [Xp, Xm, ← smul_add, add_add_sub_cancel, ← two_smul K X, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hXp hXm

/-- **Dimension Identity `dim ad⁺(J) + dim ad⁻(J) = n²`** in odd characteristic (`2 ≠ 0`). -/
theorem finrank_polarizedAdjointPlus_add_minus (h2 : (2 : K) ≠ 0) {J : GL ι K} {ε : K}
    (hε2 : ε * ε = 1) (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) :
    Module.finrank K (polarizedAdjointPlus J) + Module.finrank K (polarizedAdjointMinus J) =
      Fintype.card ι * Fintype.card ι := by
  have hc := isCompl_polarizedAdjointPlus_minus h2 hε2 hJ
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (polarizedAdjointPlus J) (polarizedAdjointMinus J)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_matrix, Module.finrank_self, mul_one] at hsum
  exact hsum.symm

/-- **Trace-Zero (`sl`) Parity Splitting & Dimension Identity (`2 ≠ 0`)**: `traceZeroMatrices ι K`
splits as the internal direct sum of `polarizedAdjointPlus J` and
`polarizedAdjointMinus J ⊓ traceZeroMatrices ι K`, with
`dim ad⁺ + dim (ad⁻ ∩ sl) + 1 = n²` when `ι` is nonempty. -/
theorem finrank_polarizedAdjoint_traceZero_add (h2 : (2 : K) ≠ 0) [Nonempty ι]
    {J : GL ι K} {ε : K} (hε2 : ε * ε = 1) (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) :
    polarizedAdjointPlus J ⊔ (polarizedAdjointMinus J ⊓ traceZeroMatrices ι K) =
        traceZeroMatrices ι K ∧
      Disjoint (polarizedAdjointPlus J) (polarizedAdjointMinus J ⊓ traceZeroMatrices ι K) ∧
      Module.finrank K (polarizedAdjointPlus J) +
        Module.finrank K ↥(polarizedAdjointMinus J ⊓ traceZeroMatrices ι K) + 1 =
        Fintype.card ι * Fintype.card ι := by
  have hc := isCompl_polarizedAdjointPlus_minus h2 hε2 hJ
  have hle : polarizedAdjointPlus J ≤ traceZeroMatrices ι K :=
    polarizedAdjointPlus_le_traceZeroMatrices h2 J
  have hsup : polarizedAdjointPlus J ⊔ (polarizedAdjointMinus J ⊓ traceZeroMatrices ι K) =
      traceZeroMatrices ι K := by
    apply le_antisymm (sup_le hle inf_le_right)
    intro X hX
    have hmem_top : X ∈ polarizedAdjointPlus J ⊔ polarizedAdjointMinus J := by
      rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨Xp, hXp, Xm, hXm, rfl⟩ := Submodule.mem_sup.mp hmem_top
    have hXm_tr : Xm ∈ traceZeroMatrices ι K := by
      simpa [add_sub_cancel_left] using (traceZeroMatrices ι K).sub_mem hX (hle hXp)
    exact Submodule.add_mem_sup hXp ⟨hXm, hXm_tr⟩
  have hdisj : Disjoint (polarizedAdjointPlus J)
      (polarizedAdjointMinus J ⊓ traceZeroMatrices ι K) :=
    hc.disjoint.mono_right inf_le_left
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (polarizedAdjointPlus J) (polarizedAdjointMinus J ⊓ traceZeroMatrices ι K)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hsl := finrank_traceZeroMatrices (K := K) (ι := ι)
  exact ⟨hsup, hdisj, by omega⟩

private lemma polarizedAdjoint_mul_left_eq {J : GL ι K} {ε : K} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) (X : Matrix ι ι K) :
    (J : Matrix ι ι K) * polarizedAdjointInvolution J X =
      -(ε • ((J : Matrix ι ι K) * X)ᵀ) := by
  rw [polarizedAdjointInvolution_apply, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, Matrix.transpose_mul, hJ, Matrix.mul_smul, smul_smul, hε2,
    one_smul]

private lemma finrank_polarizedAdjoint_id_split (h2 : (2 : K) ≠ 0) :
    2 * Module.finrank K (polarizedAdjointPlus (1 : GL ι K)) =
        Fintype.card ι * (Fintype.card ι - 1) ∧
      2 * Module.finrank K (polarizedAdjointMinus (1 : GL ι K)) =
        Fintype.card ι * (Fintype.card ι + 1) := by
  have hJ1 : ((1 : GL ι K) : Matrix ι ι K)ᵀ = (1 : K) • ((1 : GL ι K) : Matrix ι ι K) := by simp
  have htot := finrank_polarizedAdjointPlus_add_minus (K := K) (ι := ι) h2 (one_mul 1) hJ1
  have hmemP : ∀ X : Matrix ι ι K, X ∈ polarizedAdjointPlus (1 : GL ι K) ↔ Xᵀ = -X := fun X ↦ by
    rw [mem_polarizedAdjointPlus_iff, polarizedAdjointInvolution_apply]
    simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨fun h ↦ neg_eq_iff_eq_neg.mp h, fun h ↦ by rw [h, neg_neg]⟩
  have hmemM : ∀ X : Matrix ι ι K, X ∈ polarizedAdjointMinus (1 : GL ι K) ↔ Xᵀ = X := fun X ↦ by
    rw [mem_polarizedAdjointMinus_iff, polarizedAdjointInvolution_apply]
    simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, neg_inj]
  let eι := Fintype.equivFin ι
  let toProd : polarizedAdjointMinus (1 : GL ι K) →ₗ[K]
      polarizedAdjointPlus (1 : GL ι K) × (ι → K) :=
    { toFun := fun Y ↦
        (⟨Matrix.of fun i j ↦
            if eι i < eι j then Y.1 i j else if eι j < eι i then -Y.1 i j else 0, by
          rw [hmemP]; ext i j
          simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
          have hYT : Y.1 j i = Y.1 i j := congrFun (congrFun ((hmemM Y.1).mp Y.2) i) j
          rcases lt_trichotomy (eι i) (eι j) with hlt | heq | hgt
          · simp [hlt, not_lt.mpr (le_of_lt hlt), hYT]
          · simp [heq]
          · simp [hgt, not_lt.mpr (le_of_lt hgt), hYT]⟩, Matrix.diag Y.1)
      map_add' := fun Y₁ Y₂ ↦ Prod.ext (Subtype.ext <| by
        ext i j; simp only [Matrix.of_apply]
        change (if eι i < eι j then Y₁.1 i j + Y₂.1 i j
          else if eι j < eι i then -(Y₁.1 i j + Y₂.1 i j) else 0) =
          (if eι i < eι j then Y₁.1 i j else if eι j < eι i then -Y₁.1 i j else 0) +
          (if eι i < eι j then Y₂.1 i j else if eι j < eι i then -Y₂.1 i j else 0)
        by_cases h1 : eι i < eι j
        · simp [h1]
        · by_cases h2' : eι j < eι i
          · simp only [h1, h2', ↓reduceIte]; ring
          · simp [h1, h2']) rfl
      map_smul' := fun c Y ↦ Prod.ext (Subtype.ext <| by
        ext i j; simp only [Matrix.of_apply, RingHom.id_apply]
        change (if eι i < eι j then c * Y.1 i j
          else if eι j < eι i then -(c * Y.1 i j) else 0) =
          c * (if eι i < eι j then Y.1 i j else if eι j < eι i then -Y.1 i j else 0)
        by_cases h1 : eι i < eι j
        · simp [h1]
        · by_cases h2' : eι j < eι i
          · simp only [h1, h2', ↓reduceIte]; ring
          · simp [h1, h2']) rfl }
  have hbij : Function.Bijective toProd := by
    constructor
    · intro Y₁ Y₂ hY
      apply Subtype.ext; ext i j
      have h1 := congrArg (fun p ↦ p.1.1 i j) hY
      have h2' := congrFun (congrArg Prod.snd hY) i
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.diag_apply]
        at h1 h2'
      rcases lt_trichotomy (eι i) (eι j) with hlt | heq | hgt
      · simpa [hlt] using h1
      · have hij : i = j := eι.injective heq; subst hij; exact h2'
      · exact neg_inj.mp (by simpa [not_lt.mpr (le_of_lt hgt), hgt] using h1)
    · rintro ⟨Z, d⟩
      let Y : Matrix ι ι K := Matrix.of fun i j ↦
        if eι i < eι j then Z.1 i j else if eι j < eι i then -Z.1 i j else d i
      have hYM : Y ∈ polarizedAdjointMinus (1 : GL ι K) := by
        rw [hmemM]; ext i j
        have hZT : Z.1 j i = -Z.1 i j := congrFun (congrFun ((hmemP Z.1).mp Z.2) i) j
        simp only [Y, Matrix.transpose_apply, Matrix.of_apply]
        rcases lt_trichotomy (eι i) (eι j) with hlt | heq | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt), hZT]
        · have hij : i = j := eι.injective heq; subst hij; simp
        · simp [hgt, not_lt.mpr (le_of_lt hgt), hZT]
      refine ⟨⟨Y, hYM⟩, Prod.ext (Subtype.ext ?_) (funext fun i ↦ by simp [toProd, Y])⟩
      ext i j
      simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk, Y, Matrix.of_apply]
      rcases lt_trichotomy (eι i) (eι j) with hlt | heq | hgt
      · simp [hlt]
      · have hij : i = j := eι.injective heq; subst hij
        have hdiag : Z.1 i i = -Z.1 i i := congrFun (congrFun ((hmemP Z.1).mp Z.2) i) i
        have h0 : Z.1 i i = 0 :=
          (mul_eq_zero.mp (by linear_combination hdiag : (2 : K) * Z.1 i i = 0)).resolve_left h2
        simp [h0]
      · simp [not_lt.mpr (le_of_lt hgt), hgt]
  have hdiff : Module.finrank K (polarizedAdjointMinus (1 : GL ι K)) =
      Module.finrank K (polarizedAdjointPlus (1 : GL ι K)) + Fintype.card ι := by
    rw [(LinearEquiv.ofBijective toProd hbij).finrank_eq, Module.finrank_prod, Module.finrank_pi]
  constructor
  · cases hc : Fintype.card ι with
    | zero => rw [hc] at htot hdiff; omega
    | succ m =>
      rw [hc] at htot hdiff
      have hsq : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      have : (m + 1) * (m + 1 - 1) = (m + 1) * m := rfl
      omega
  · have h1 : 2 * Module.finrank K (polarizedAdjointMinus (1 : GL ι K)) =
        Fintype.card ι * Fintype.card ι + Fintype.card ι := by omega
    rw [h1]; ring

/-- **Exact Orthogonal Adjoint Dimensions (`Jᵀ = J`, `2 ≠ 0`)**:
`2 * dim ad⁺(J) = n(n - 1)` and `2 * dim ad⁻(J) = n(n + 1)`. -/
theorem finrank_polarizedAdjointPlus_orthogonal (h2 : (2 : K) ≠ 0) {J : GL ι K}
    (hJ : (J : Matrix ι ι K)ᵀ = (J : Matrix ι ι K)) :
    2 * Module.finrank K (polarizedAdjointPlus J) = Fintype.card ι * (Fintype.card ι - 1) ∧
    2 * Module.finrank K (polarizedAdjointMinus J) = Fintype.card ι * (Fintype.card ι + 1) := by
  have hJ' : (J : Matrix ι ι K)ᵀ = (1 : K) • (J : Matrix ι ι K) := by simpa using hJ
  have hε2 : (1 : K) * 1 = 1 := one_mul 1
  let ePlus : polarizedAdjointPlus J ≃ₗ[K] polarizedAdjointPlus (1 : GL ι K) :=
    LinearEquiv.ofBijective
      { toFun := fun X ↦ ⟨(J : Matrix ι ι K) * X.1, by
          rw [mem_polarizedAdjointPlus_iff, polarizedAdjointInvolution_apply]
          simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
          have h := polarizedAdjoint_mul_left_eq hε2 hJ' X.1
          rw [(mem_polarizedAdjointPlus_iff J X.1).mp X.2, one_smul] at h; exact h.symm⟩
        map_add' := fun X Y ↦ Subtype.ext (Matrix.mul_add _ _ _)
        map_smul' := fun c X ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
      ⟨fun X Y hXY ↦ Subtype.ext <| by
        have h := congrArg (((J⁻¹ : GL ι K) : Matrix ι ι K) * ·) (congrArg Subtype.val hXY)
        simpa [← Matrix.mul_assoc] using h,
       fun Y ↦ ⟨⟨((J⁻¹ : GL ι K) : Matrix ι ι K) * Y.1, by
        rw [mem_polarizedAdjointPlus_iff]
        have h := polarizedAdjoint_mul_left_eq hε2 hJ' (((J⁻¹ : GL ι K) : Matrix ι ι K) * Y.1)
        have hY := (mem_polarizedAdjointPlus_iff (1 : GL ι K) Y.1).mp Y.2
        simp only [polarizedAdjointInvolution_apply, inv_one, Units.val_one, Matrix.one_mul,
          Matrix.mul_one] at hY
        simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, one_smul, hY] at h
        have h2' := congrArg (((J⁻¹ : GL ι K) : Matrix ι ι K) * ·) h
        simpa [← Matrix.mul_assoc] using h2'⟩, Subtype.ext <| by
          change (J : Matrix ι ι K) * (((J⁻¹ : GL ι K) : Matrix ι ι K) * Y.1) = Y.1
          rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩⟩
  have hid := finrank_polarizedAdjoint_id_split (K := K) (ι := ι) h2
  have htot := finrank_polarizedAdjointPlus_add_minus h2 hε2 hJ'
  have htot1 := finrank_polarizedAdjointPlus_add_minus (K := K) (ι := ι) h2 hε2
    (by simp : ((1 : GL ι K) : Matrix ι ι K)ᵀ = (1 : K) • ((1 : GL ι K) : Matrix ι ι K))
  rw [ePlus.finrank_eq] at htot ⊢
  exact ⟨hid.1, by omega⟩

/-- **Exact Symplectic Adjoint Dimensions (`Jᵀ = -J`, `2 ≠ 0`)**:
`2 * dim ad⁺(J) = n(n + 1)` and `2 * dim ad⁻(J) = n(n - 1)`. -/
theorem finrank_polarizedAdjointPlus_symplectic (h2 : (2 : K) ≠ 0) {J : GL ι K}
    (hJ : (J : Matrix ι ι K)ᵀ = -(J : Matrix ι ι K)) :
    2 * Module.finrank K (polarizedAdjointPlus J) = Fintype.card ι * (Fintype.card ι + 1) ∧
    2 * Module.finrank K (polarizedAdjointMinus J) = Fintype.card ι * (Fintype.card ι - 1) := by
  have hJ' : (J : Matrix ι ι K)ᵀ = (-1 : K) • (J : Matrix ι ι K) := by simpa using hJ
  have hε2 : (-1 : K) * (-1) = 1 := by ring
  let ePlus : polarizedAdjointPlus J ≃ₗ[K] polarizedAdjointMinus (1 : GL ι K) :=
    LinearEquiv.ofBijective
      { toFun := fun X ↦ ⟨(J : Matrix ι ι K) * X.1, by
          rw [mem_polarizedAdjointMinus_iff, polarizedAdjointInvolution_apply]
          simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, neg_inj]
          have h := polarizedAdjoint_mul_left_eq hε2 hJ' X.1
          rw [(mem_polarizedAdjointPlus_iff J X.1).mp X.2, neg_one_smul, neg_neg] at h
          exact h.symm⟩
        map_add' := fun X Y ↦ Subtype.ext (Matrix.mul_add _ _ _)
        map_smul' := fun c X ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
      ⟨fun X Y hXY ↦ Subtype.ext <| by
        have h := congrArg (((J⁻¹ : GL ι K) : Matrix ι ι K) * ·) (congrArg Subtype.val hXY)
        simpa [← Matrix.mul_assoc] using h,
       fun Y ↦ ⟨⟨((J⁻¹ : GL ι K) : Matrix ι ι K) * Y.1, by
        rw [mem_polarizedAdjointPlus_iff]
        have h := polarizedAdjoint_mul_left_eq hε2 hJ' (((J⁻¹ : GL ι K) : Matrix ι ι K) * Y.1)
        have hY := (mem_polarizedAdjointMinus_iff (1 : GL ι K) Y.1).mp Y.2
        simp only [polarizedAdjointInvolution_apply, inv_one, Units.val_one, Matrix.one_mul,
          Matrix.mul_one, neg_inj] at hY
        simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, neg_one_smul, neg_neg,
          hY] at h
        have h2' := congrArg (((J⁻¹ : GL ι K) : Matrix ι ι K) * ·) h
        simpa [← Matrix.mul_assoc] using h2'⟩, Subtype.ext <| by
          change (J : Matrix ι ι K) * (((J⁻¹ : GL ι K) : Matrix ι ι K) * Y.1) = Y.1
          rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩⟩
  have hid := finrank_polarizedAdjoint_id_split (K := K) (ι := ι) h2
  have htot := finrank_polarizedAdjointPlus_add_minus h2 hε2 hJ'
  have htot1 := finrank_polarizedAdjointPlus_add_minus (K := K) (ι := ι) h2 (one_mul 1)
    (by simp : ((1 : GL ι K) : Matrix ι ι K)ᵀ = (1 : K) • ((1 : GL ι K) : Matrix ι ι K))
  rw [ePlus.finrank_eq] at htot ⊢
  exact ⟨hid.2, by omega⟩

end PolarizedAdjointDimensions

end PaperLib.PolarizedAdjointInvolution

end
