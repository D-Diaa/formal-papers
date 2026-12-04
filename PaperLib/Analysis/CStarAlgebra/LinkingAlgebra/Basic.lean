/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.LinkingAlgebra.CompactMap
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.CStarAlgebra.LinkingAlgebra.SpectralRadiusBound

/-!
# Block Adjointable Operators and the Brown–Green–Rieffel Linking `C*`-Algebra

This module develops the `2 × 2` block `⋆`-algebra calculus on orthogonal direct sums
`C⋆ᵐᵒᵈ(A, E₁ × E₂)` of Hilbert `C*`-modules, establishes exact corner, off-diagonal, diagonal, and
anti-diagonal operator norm formulas together with the blockwise characterization of the compact
ideal `𝓚_A(E₁ ⊕ E₂)`, constructs the Brown–Green–Rieffel linking `C*`-algebra
`LinkingAlgebra B E := 𝓚_B(B ⊕ E)` of a right Hilbert `B`-module `E` with its four-corner
calculus, isometric corner `⋆`-embeddings, and canonical decomposition, and deduces the
self-adjoint anti-diagonal `2 × 2` matrix norm bounds and Cotlar bi-orthogonality equality for
rectangular adjointable operators and Hilbert `C*`-module vectors. All results are proved sorry-free
under standard Lean axioms.

## Main definitions

* `PaperLib.CStarModule.AdjointableMap.ofBlocks`,
  `PaperLib.CStarModule.AdjointableMap.block₁₁`,
  `PaperLib.CStarModule.AdjointableMap.block₁₂`,
  `PaperLib.CStarModule.AdjointableMap.block₂₁`, and
  `PaperLib.CStarModule.AdjointableMap.block₂₂`: `2 × 2` block adjointable operators and entry
  projections on `C⋆ᵐᵒᵈ(A, E₁ × E₂)`.
* `PaperLib.CStarModule.rightCreationCompact`, `PaperLib.CStarModule.leftInnerCompact`, and
  `PaperLib.CStarModule.LinkingAlgebra`: compact-submodule creation/annihilation wrappers and the
  Brown–Green–Rieffel linking `C*`-algebra `𝓚_B(B ⊕ E)` of a right Hilbert `B`-module `E`.
* `PaperLib.CStarModule.LinkingAlgebra.ofCompactBlocks`,
  `PaperLib.CStarModule.LinkingAlgebra.mkBlock`,
  `PaperLib.CStarModule.LinkingAlgebra.inlCornerHom`,
  `PaperLib.CStarModule.LinkingAlgebra.inrCornerHom`,
  `PaperLib.CStarModule.LinkingAlgebra.ofCompactBlocksLinearEquiv`, and
  `PaperLib.CStarModule.LinkingAlgebra.blockLinearEquiv`: four-corner constructors, isometric
  corner `⋆`-homomorphisms, and canonical decompositions.

## Main results

* `PaperLib.CStarModule.AdjointableMap.ofBlocks_blocks`,
  `PaperLib.CStarModule.AdjointableMap.star_ofBlocks`,
  `PaperLib.CStarModule.AdjointableMap.ofBlocks_mul_ofBlocks`,
  `PaperLib.CStarModule.AdjointableMap.norm_prodMap`,
  `PaperLib.CStarModule.AdjointableMap.norm_ofBlocks_diag`,
  `PaperLib.CStarModule.AdjointableMap.norm_ofBlocks_antiDiag`, and
  `PaperLib.CStarModule.AdjointableMap.ofBlocks_mem_compactIdeal_iff`: full `⋆`-algebra API, exact
  corner/off-diagonal/diagonal/anti-diagonal norms, and blockwise compactness characterization.
* `PaperLib.CStarModule.LinkingAlgebra.star_mkBlock`,
  `PaperLib.CStarModule.LinkingAlgebra.mkBlock_mul_mkBlock`,
  `PaperLib.CStarModule.LinkingAlgebra.norm_ofCompactBlocks_antiDiag_of_norm_eq_one`, and
  `PaperLib.CStarModule.LinkingAlgebra.existsUnique_mkBlock`: four-corner `⋆`-algebra calculus,
  unit-scalar anti-diagonal self-adjointness and exact norm `‖[0, c̄ l_x; c r_x, 0]‖ = ‖x‖`, and
  unique quadruple representation on complete right Hilbert `B`-modules.
* `PaperLib.CStarModule.AdjointableMap.norm_add_le_l2_opNorm_fin_two`,
  `PaperLib.CStarModule.AdjointableMap.norm_add_eq_max_of_comp_eq_zero`,
  `PaperLib.CStarModule.norm_add_le_l2_opNorm_fin_two`, and
  `PaperLib.CStarModule.max_norm_inner_rankOne_eq_mul_of_norm_add_eq`: self-adjoint anti-diagonal
  `2 × 2` matrix operator-norm sum bounds and bi-orthogonal / norm-additivity characterizations.

## References

* L. G. Brown, P. Green, and M. A. Rieffel, *Stable isomorphism and strong Morita equivalence of
  C*-algebras*, Pacific J. Math. 71 (1977), 349–363, doi:10.2140/pjm.1977.71.349.
* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/cbo9780511526206.
* I. Raeburn and D. P. Williams, *Morita Equivalence and Continuous-Trace C*-Algebras*,
  Math. Surveys Monogr. 60, Amer. Math. Soc., 1998, doi:10.1090/surv/060.
* R. Bhatia and F. Kittaneh, *Norm inequalities for partitioned operators and an application*,
  Math. Ann. 287 (1990), 719–726, doi:10.1007/bf01446925.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra Matrix.Norms.L2Operator
open scoped _root_.CStarModule
open MulOpposite

namespace PaperLib.CStarModule

open _root_.CStarModule

namespace AdjointableMap

open _root_.CStarModule.AdjointableMap

/-! ### Rectangular `C*`-Identity and Coordinate Norm Helpers on `C⋆ᵐᵒᵈ(A, E₁ × E₂)` -/

section RectangularCStar
variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Rectangular `C*`-identity `‖T* ∘ T‖ = ‖T‖ ^ 2` for bundled adjointable operators between
Hilbert `C*`-modules. -/
@[grind =] theorem norm_symm_comp_self (T : _root_.CStarModule.AdjointableMap A E F) :
    ‖T.symm.comp T‖ = ‖T‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · calc ‖T.symm.comp T‖ ≤ ‖T.symm‖ * ‖T‖ := norm_comp_le _ _
      _ = ‖T‖ ^ 2 := by rw [norm_symm, sq]
  · rw [← Real.sqrt_le_sqrt_iff (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine opNorm_le_bound T (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (√‖T.symm.comp T‖ * ‖x‖) ^ 2 := by
      calc ‖T x‖ ^ 2 = ‖⟪T x, T x⟫_A‖ := norm_sq_eq A
        _ = ‖⟪x, (T.symm.comp T) x⟫_A‖ := by rw [T.inner_map_left]; rfl
        _ ≤ ‖x‖ * ‖(T.symm.comp T) x‖ := norm_inner_le E
        _ ≤ ‖x‖ * (‖T.symm.comp T‖ * ‖x‖) := by gcongr; exact (T.symm.comp T).le_opNorm x
        _ = ‖T.symm.comp T‖ * ‖x‖ ^ 2 := by ring
        _ = (√‖T.symm.comp T‖ * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Dual rectangular `C*`-identity `‖T ∘ T*‖ = ‖T‖ ^ 2` for bundled adjointable operators. -/
@[grind =] theorem norm_comp_symm_self (T : _root_.CStarModule.AdjointableMap A E F) :
    ‖T.comp T.symm‖ = ‖T‖ ^ 2 := by
  have h := norm_symm_comp_self T.symm
  rwa [symm_symm, norm_symm] at h

end RectangularCStar

section BlockOperators
open WithCStarModule

variable {A E₁ E₂ : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul A E₁] [CStarModule A E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul A E₂] [CStarModule A E₂]

@[simp, grind =] lemma symm_inl : (inl A E₁ E₂).symm = fst A E₁ E₂ := rfl
@[simp, grind =] lemma symm_inr : (inr A E₁ E₂).symm = snd A E₁ E₂ := rfl
@[simp, grind =] lemma symm_fst : (fst A E₁ E₂).symm = inl A E₁ E₂ := symm_symm _
@[simp, grind =] lemma symm_snd : (snd A E₁ E₂).symm = inr A E₁ E₂ := symm_symm _

@[simp, grind =] lemma fst_comp_inl :
    (fst A E₁ E₂).comp (inl A E₁ E₂) = _root_.CStarModule.AdjointableMap.id := ext fun _ ↦ rfl
@[simp, grind =] lemma fst_comp_inr : (fst A E₁ E₂).comp (inr A E₁ E₂) = 0 := ext fun _ ↦ rfl
@[simp, grind =] lemma snd_comp_inl : (snd A E₁ E₂).comp (inl A E₁ E₂) = 0 := ext fun _ ↦ rfl
@[simp, grind =] lemma snd_comp_inr :
    (snd A E₁ E₂).comp (inr A E₁ E₂) = _root_.CStarModule.AdjointableMap.id := ext fun _ ↦ rfl

/-- First coordinate inclusion `inl A E₁ E₂` into `C⋆ᵐᵒᵈ(A, E₁ × E₂)` is norm-preserving. -/
@[simp, grind =] theorem norm_inl_apply (x₁ : E₁) : ‖inl A E₁ E₂ x₁‖ = ‖x₁‖ := by
  rw [WithCStarModule.prod_norm, inl_fst, inl_snd, _root_.CStarModule.inner_zero_right, add_zero,
    ← _root_.CStarModule.norm_eq_sqrt_norm_inner_self (A := A) (x := x₁)]

/-- Second coordinate inclusion `inr A E₁ E₂` into `C⋆ᵐᵒᵈ(A, E₁ × E₂)` is norm-preserving. -/
@[simp, grind =] theorem norm_inr_apply (x₂ : E₂) : ‖inr A E₁ E₂ x₂‖ = ‖x₂‖ := by
  rw [WithCStarModule.prod_norm, inr_fst, inr_snd, _root_.CStarModule.inner_zero_right, zero_add,
    ← _root_.CStarModule.norm_eq_sqrt_norm_inner_self (A := A) (x := x₂)]

/-- First coordinate projection `fst A E₁ E₂` out of `C⋆ᵐᵒᵈ(A, E₁ × E₂)` is contractive. -/
theorem norm_fst_apply_le (z : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : ‖fst A E₁ E₂ z‖ ≤ ‖z‖ := by
  rw [fst_apply]
  exact (le_max_left _ _).trans (WithCStarModule.max_le_prod_norm z)

/-- Second coordinate projection `snd A E₁ E₂` out of `C⋆ᵐᵒᵈ(A, E₁ × E₂)` is contractive. -/
theorem norm_snd_apply_le (z : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : ‖snd A E₁ E₂ z‖ ≤ ‖z‖ := by
  rw [snd_apply]
  exact (le_max_right _ _).trans (WithCStarModule.max_le_prod_norm z)

/-! ### `2 × 2` Block Adjointable Operators on `C⋆ᵐᵒᵈ(A, E₁ × E₂)` -/

/-- The `2 × 2` block adjointable endomorphism `[T₁₁, T₁₂; T₂₁, T₂₂]` on `C⋆ᵐᵒᵈ(A, E₁ × E₂)`
mapping `(x₁, x₂)` to `(T₁₁ x₁ + T₁₂ x₂, T₂₁ x₁ + T₂₂ x₂)`. -/
@[expose] noncomputable def ofBlocks
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂) :=
  ((inl A E₁ E₂).comp T₁₁).comp (fst A E₁ E₂) +
    ((inl A E₁ E₂).comp T₁₂).comp (snd A E₁ E₂) +
    ((inr A E₁ E₂).comp T₂₁).comp (fst A E₁ E₂) +
    ((inr A E₁ E₂).comp T₂₂).comp (snd A E₁ E₂)

lemma ofBlocks_def
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ =
      ((inl A E₁ E₂).comp T₁₁).comp (fst A E₁ E₂) +
        ((inl A E₁ E₂).comp T₁₂).comp (snd A E₁ E₂) +
        ((inr A E₁ E₂).comp T₂₁).comp (fst A E₁ E₂) +
        ((inr A E₁ E₂).comp T₂₂).comp (snd A E₁ E₂) := rfl

@[simp, grind =] lemma ofBlocks_fst
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂)
    (z : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ z).fst = T₁₁ z.fst + T₁₂ z.snd := by
  simp [ofBlocks_def]

@[simp, grind =] lemma ofBlocks_snd
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂)
    (z : C⋆ᵐᵒᵈ(A, E₁ × E₂)) : (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ z).snd = T₂₁ z.fst + T₂₂ z.snd := by
  simp [ofBlocks_def]

/-- Upper-left `(1, 1)`-entry `π₁ ∘ S ∘ ι₁` of `S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
@[expose] noncomputable def block₁₁ (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    AdjointableEnd A E₁ :=
  ((fst A E₁ E₂).comp S).comp (inl A E₁ E₂)

/-- Upper-right `(1, 2)`-entry `π₁ ∘ S ∘ ι₂` of `S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
@[expose] noncomputable def block₁₂ (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    _root_.CStarModule.AdjointableMap A E₂ E₁ :=
  ((fst A E₁ E₂).comp S).comp (inr A E₁ E₂)

/-- Lower-left `(2, 1)`-entry `π₂ ∘ S ∘ ι₁` of `S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
@[expose] noncomputable def block₂₁ (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    _root_.CStarModule.AdjointableMap A E₁ E₂ :=
  ((snd A E₁ E₂).comp S).comp (inl A E₁ E₂)

/-- Lower-right `(2, 2)`-entry `π₂ ∘ S ∘ ι₂` of `S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)`. -/
@[expose] noncomputable def block₂₂ (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    AdjointableEnd A E₂ :=
  ((snd A E₁ E₂).comp S).comp (inr A E₁ E₂)

lemma block₁₁_def (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    block₁₁ S = ((fst A E₁ E₂).comp S).comp (inl A E₁ E₂) := rfl
lemma block₁₂_def (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    block₁₂ S = ((fst A E₁ E₂).comp S).comp (inr A E₁ E₂) := rfl
lemma block₂₁_def (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    block₂₁ S = ((snd A E₁ E₂).comp S).comp (inl A E₁ E₂) := rfl
lemma block₂₂_def (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    block₂₂ S = ((snd A E₁ E₂).comp S).comp (inr A E₁ E₂) := rfl

@[simp, grind =] lemma block₁₁_apply (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) (x₁ : E₁) :
    block₁₁ S x₁ = (S (inl A E₁ E₂ x₁)).fst := rfl
@[simp, grind =] lemma block₁₂_apply (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) (x₂ : E₂) :
    block₁₂ S x₂ = (S (inr A E₁ E₂ x₂)).fst := rfl
@[simp, grind =] lemma block₂₁_apply (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) (x₁ : E₁) :
    block₂₁ S x₁ = (S (inl A E₁ E₂ x₁)).snd := rfl
@[simp, grind =] lemma block₂₂_apply (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) (x₂ : E₂) :
    block₂₂ S x₂ = (S (inr A E₁ E₂ x₂)).snd := rfl

@[simp, grind =] lemma block₁₁_ofBlocks (T₁₁ : AdjointableEnd A E₁)
    (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    block₁₁ (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂) = T₁₁ := ext fun _ ↦ by simp

@[simp, grind =] lemma block₁₂_ofBlocks (T₁₁ : AdjointableEnd A E₁)
    (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    block₁₂ (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂) = T₁₂ := ext fun _ ↦ by simp

@[simp, grind =] lemma block₂₁_ofBlocks (T₁₁ : AdjointableEnd A E₁)
    (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    block₂₁ (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂) = T₂₁ := ext fun _ ↦ by simp

@[simp, grind =] lemma block₂₂_ofBlocks (T₁₁ : AdjointableEnd A E₁)
    (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    block₂₂ (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂) = T₂₂ := ext fun _ ↦ by simp

/-- Every adjointable endomorphism `S` on `C⋆ᵐᵒᵈ(A, E₁ × E₂)` is reconstructed from its four
block entries `block₁₁ S`, `block₁₂ S`, `block₂₁ S`, and `block₂₂ S`. -/
@[simp, grind =] theorem ofBlocks_blocks (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) :
    ofBlocks (block₁₁ S) (block₁₂ S) (block₂₁ S) (block₂₂ S) = S := by
  ext z
  have hz : inl A E₁ E₂ z.fst + inr A E₁ E₂ z.snd = z := by
    apply (equiv A (E₁ × E₂)).injective; ext <;> simp
  have hSz : S z = S (inl A E₁ E₂ z.fst) + S (inr A E₁ E₂ z.snd) := by
    rw [← map_add, hz]
  apply (equiv A (E₁ × E₂)).injective
  ext <;> simp [hSz]

/-- Injectivity of `ofBlocks` in all four block entries. -/
@[grind =] theorem ofBlocks_inj
    {S₁₁ T₁₁ : AdjointableEnd A E₁} {S₁₂ T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁}
    {S₂₁ T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂} {S₂₂ T₂₂ : AdjointableEnd A E₂} :
    ofBlocks S₁₁ S₁₂ S₂₁ S₂₂ = ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ ↔
      S₁₁ = T₁₁ ∧ S₁₂ = T₁₂ ∧ S₂₁ = T₂₁ ∧ S₂₂ = T₂₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg block₁₁ h, by simpa using congrArg block₁₂ h,
      by simpa using congrArg block₂₁ h, by simpa using congrArg block₂₂ h⟩,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

/-- A diagonal `2 × 2` block operator `ofBlocks T₁ 0 0 T₂` coincides with `prodMap T₁ T₂`. -/
theorem ofBlocks_diag_eq_prodMap (T₁ : AdjointableEnd A E₁) (T₂ : AdjointableEnd A E₂) :
    ofBlocks T₁ 0 0 T₂ = prodMap T₁ T₂ := by
  ext z; apply (equiv A (E₁ × E₂)).injective; ext <;> simp

@[simp, grind =] lemma ofBlocks_zero :
    ofBlocks (0 : AdjointableEnd A E₁) 0 0 (0 : AdjointableEnd A E₂) = 0 := by
  ext z; apply (equiv A (E₁ × E₂)).injective; ext <;> simp

@[simp, grind =] lemma ofBlocks_one :
    ofBlocks (1 : AdjointableEnd A E₁) 0 0 (1 : AdjointableEnd A E₂) = 1 := by
  ext z; apply (equiv A (E₁ × E₂)).injective; ext <;> simp

@[simp, grind =] lemma ofBlocks_add
    (S₁₁ T₁₁ : AdjointableEnd A E₁) (S₁₂ T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (S₂₁ T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (S₂₂ T₂₂ : AdjointableEnd A E₂) :
    ofBlocks S₁₁ S₁₂ S₂₁ S₂₂ + ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ =
      ofBlocks (S₁₁ + T₁₁) (S₁₂ + T₁₂) (S₂₁ + T₂₁) (S₂₂ + T₂₂) := by
  ext z; apply (equiv A (E₁ × E₂)).injective; ext <;> simp [add_add_add_comm]

@[simp, grind =] lemma ofBlocks_neg
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    -ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ = ofBlocks (-T₁₁) (-T₁₂) (-T₂₁) (-T₂₂) := by
  ext z; apply (equiv A (E₁ × E₂)).injective; ext <;> simp [add_comm]

@[simp, grind =] lemma ofBlocks_sub
    (S₁₁ T₁₁ : AdjointableEnd A E₁) (S₁₂ T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (S₂₁ T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (S₂₂ T₂₂ : AdjointableEnd A E₂) :
    ofBlocks S₁₁ S₁₂ S₂₁ S₂₂ - ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ =
      ofBlocks (S₁₁ - T₁₁) (S₁₂ - T₁₂) (S₂₁ - T₂₁) (S₂₂ - T₂₂) := by
  rw [sub_eq_add_neg (ofBlocks S₁₁ S₁₂ S₂₁ S₂₂), ofBlocks_neg, ofBlocks_add]
  simp only [sub_eq_add_neg]

@[simp, grind =] lemma ofBlocks_smul (c : ℂ)
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    c • ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ = ofBlocks (c • T₁₁) (c • T₁₂) (c • T₂₁) (c • T₂₂) := by
  ext z; apply (equiv A (E₁ × E₂)).injective; ext <;> simp [smul_add]

/-- Conjugate-transpose adjoint formula for `2 × 2` block adjointable operators. -/
@[simp, grind =] theorem star_ofBlocks
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    star (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂) = ofBlocks (star T₁₁) T₂₁.symm T₁₂.symm (star T₂₂) := by
  change (ofBlocks T₁₁ T₁₂ T₂₁ T₂₂).symm = ofBlocks T₁₁.symm T₂₁.symm T₁₂.symm T₂₂.symm
  rw [ofBlocks_def, ofBlocks_def]
  simp only [symm_add, symm_comp, symm_inl, symm_inr, symm_fst, symm_snd, comp_assoc]
  abel

/-- Matrix multiplication law for `2 × 2` block adjointable operators. -/
@[simp, grind =] theorem ofBlocks_mul_ofBlocks
    (S₁₁ : AdjointableEnd A E₁) (S₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (S₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (S₂₂ : AdjointableEnd A E₂)
    (T₁₁ : AdjointableEnd A E₁) (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) (T₂₂ : AdjointableEnd A E₂) :
    ofBlocks S₁₁ S₁₂ S₂₁ S₂₂ * ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ =
      ofBlocks (S₁₁ * T₁₁ + S₁₂.comp T₂₁) (S₁₁.comp T₁₂ + S₁₂.comp T₂₂)
        (S₂₁.comp T₁₁ + S₂₂.comp T₂₁) (S₂₁.comp T₁₂ + S₂₂ * T₂₂) := by
  ext z
  apply (equiv A (E₁ × E₂)).injective
  ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]

/-! ### Exact Block Operator Norms and Block Compactness -/

/-- Each `(1, 1)`-entry projection `block₁₁` is contractive in operator norm. -/
theorem norm_block₁₁_le (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) : ‖block₁₁ S‖ ≤ ‖S‖ :=
  opNorm_le_bound _ (norm_nonneg S) fun x₁ ↦ by
    calc ‖block₁₁ S x₁‖ = ‖fst A E₁ E₂ (S (inl A E₁ E₂ x₁))‖ := rfl
      _ ≤ ‖S (inl A E₁ E₂ x₁)‖ := norm_fst_apply_le _
      _ ≤ ‖S‖ * ‖inl A E₁ E₂ x₁‖ := S.le_opNorm _
      _ = ‖S‖ * ‖x₁‖ := by rw [norm_inl_apply]

/-- Each `(1, 2)`-entry projection `block₁₂` is contractive in operator norm. -/
theorem norm_block₁₂_le (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) : ‖block₁₂ S‖ ≤ ‖S‖ :=
  opNorm_le_bound _ (norm_nonneg S) fun x₂ ↦ by
    calc ‖block₁₂ S x₂‖ = ‖fst A E₁ E₂ (S (inr A E₁ E₂ x₂))‖ := rfl
      _ ≤ ‖S (inr A E₁ E₂ x₂)‖ := norm_fst_apply_le _
      _ ≤ ‖S‖ * ‖inr A E₁ E₂ x₂‖ := S.le_opNorm _
      _ = ‖S‖ * ‖x₂‖ := by rw [norm_inr_apply]

/-- Each `(2, 1)`-entry projection `block₂₁` is contractive in operator norm. -/
theorem norm_block₂₁_le (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) : ‖block₂₁ S‖ ≤ ‖S‖ :=
  opNorm_le_bound _ (norm_nonneg S) fun x₁ ↦ by
    calc ‖block₂₁ S x₁‖ = ‖snd A E₁ E₂ (S (inl A E₁ E₂ x₁))‖ := rfl
      _ ≤ ‖S (inl A E₁ E₂ x₁)‖ := norm_snd_apply_le _
      _ ≤ ‖S‖ * ‖inl A E₁ E₂ x₁‖ := S.le_opNorm _
      _ = ‖S‖ * ‖x₁‖ := by rw [norm_inl_apply]

/-- Each `(2, 2)`-entry projection `block₂₂` is contractive in operator norm. -/
theorem norm_block₂₂_le (S : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂)) : ‖block₂₂ S‖ ≤ ‖S‖ :=
  opNorm_le_bound _ (norm_nonneg S) fun x₂ ↦ by
    calc ‖block₂₂ S x₂‖ = ‖snd A E₁ E₂ (S (inr A E₁ E₂ x₂))‖ := rfl
      _ ≤ ‖S (inr A E₁ E₂ x₂)‖ := norm_snd_apply_le _
      _ ≤ ‖S‖ * ‖inr A E₁ E₂ x₂‖ := S.le_opNorm _
      _ = ‖S‖ * ‖x₂‖ := by rw [norm_inr_apply]

/-- Exact operator norm of an upper-left corner block `[T₁₁, 0; 0, 0]`. -/
@[simp, grind =] theorem norm_ofBlocks_upperLeft (T₁₁ : AdjointableEnd A E₁) :
    ‖ofBlocks T₁₁ (0 : _root_.CStarModule.AdjointableMap A E₂ E₁) 0 0‖ = ‖T₁₁‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg T₁₁) fun z ↦ ?_) ?_
  · have hz : ofBlocks T₁₁ (0 : _root_.CStarModule.AdjointableMap A E₂ E₁) 0 0 z =
        inl A E₁ E₂ (T₁₁ z.fst) := by
      apply (equiv A (E₁ × E₂)).injective; ext <;> simp
    rw [hz, norm_inl_apply]
    exact (T₁₁.le_opNorm z.fst).trans
      (mul_le_mul_of_nonneg_left (norm_fst_apply_le z) (norm_nonneg T₁₁))
  · simpa using
      norm_block₁₁_le (ofBlocks T₁₁ (0 : _root_.CStarModule.AdjointableMap A E₂ E₁) 0 0)

/-- Exact operator norm of an upper-right off-diagonal block `[0, T₁₂; 0, 0]`. -/
@[simp, grind =] theorem norm_ofBlocks_upperRight
    (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁) :
    ‖ofBlocks 0 T₁₂ 0 0‖ = ‖T₁₂‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg T₁₂) fun z ↦ ?_) ?_
  · have hz : ofBlocks 0 T₁₂ 0 0 z = inl A E₁ E₂ (T₁₂ z.snd) := by
      apply (equiv A (E₁ × E₂)).injective; ext <;> simp
    rw [hz, norm_inl_apply]
    exact (T₁₂.le_opNorm z.snd).trans
      (mul_le_mul_of_nonneg_left (norm_snd_apply_le z) (norm_nonneg T₁₂))
  · simpa using norm_block₁₂_le (ofBlocks 0 T₁₂ 0 0)

/-- Exact operator norm of a lower-left off-diagonal block `[0, 0; T₂₁, 0]`. -/
@[simp, grind =] theorem norm_ofBlocks_lowerLeft (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) :
    ‖ofBlocks 0 0 T₂₁ 0‖ = ‖T₂₁‖ := by
  rw [← norm_symm]; change ‖star (ofBlocks 0 0 T₂₁ 0)‖ = ‖T₂₁‖; rw [star_ofBlocks]; simp

/-- Exact operator norm of a lower-right corner block `[0, 0; 0, T₂₂]`. -/
@[simp, grind =] theorem norm_ofBlocks_lowerRight (T₂₂ : AdjointableEnd A E₂) :
    ‖ofBlocks (0 : AdjointableEnd A E₁) 0 0 T₂₂‖ = ‖T₂₂‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg T₂₂) fun z ↦ ?_) ?_
  · have hz : ofBlocks (0 : AdjointableEnd A E₁) 0 0 T₂₂ z = inr A E₁ E₂ (T₂₂ z.snd) := by
      apply (equiv A (E₁ × E₂)).injective; ext <;> simp
    rw [hz, norm_inr_apply]
    exact (T₂₂.le_opNorm z.snd).trans
      (mul_le_mul_of_nonneg_left (norm_snd_apply_le z) (norm_nonneg T₂₂))
  · simpa using norm_block₂₂_le (ofBlocks (0 : AdjointableEnd A E₁) 0 0 T₂₂)

/-- Exact operator norm `‖prodMap T₁ T₂‖ = max ‖T₁‖ ‖T₂‖` on complete Hilbert `C*`-modules. -/
@[simp, grind =] theorem norm_prodMap [CompleteSpace E₁] [CompleteSpace E₂]
    (T₁ : AdjointableEnd A E₁) (T₂ : AdjointableEnd A E₂) :
    ‖prodMap T₁ T₂‖ = max ‖T₁‖ ‖T₂‖ := by
  let M : ℝ := max ‖T₁‖ ‖T₂‖
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg T₁)
  refine le_antisymm (opNorm_le_bound _ hM0 fun z ↦ ?_) (max_le ?_ ?_)
  · have hsq : ‖prodMap T₁ T₂ z‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := by
      have h1 : ⟪T₁ z.fst, T₁ z.fst⟫_A ≤ M ^ 2 • ⟪z.fst, z.fst⟫_A :=
        (T₁.inner_map_self_le z.fst).trans <|
          smul_le_smul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg T₁) (le_max_left _ _) 2) inner_self_nonneg
      have h2 : ⟪T₂ z.snd, T₂ z.snd⟫_A ≤ M ^ 2 • ⟪z.snd, z.snd⟫_A :=
        (T₂.inner_map_self_le z.snd).trans <|
          smul_le_smul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg T₂) (le_max_right _ _) 2) inner_self_nonneg
      have hsum : ⟪T₁ z.fst, T₁ z.fst⟫_A + ⟪T₂ z.snd, T₂ z.snd⟫_A ≤ M ^ 2 • ⟪z, z⟫_A := by
        rw [WithCStarModule.prod_inner, smul_add]
        exact add_le_add h1 h2
      calc ‖prodMap T₁ T₂ z‖ ^ 2
          = ‖⟪T₁ z.fst, T₁ z.fst⟫_A + ⟪T₂ z.snd, T₂ z.snd⟫_A‖ := by
              rw [WithCStarModule.prod_norm_sq, prodMap_fst, prodMap_snd]
        _ ≤ ‖M ^ 2 • ⟪z, z⟫_A‖ :=
              CStarAlgebra.norm_le_norm_of_le_of_nonneg hsum
                (add_nonneg inner_self_nonneg inner_self_nonneg)
        _ = M ^ 2 * ‖⟪z, z⟫_A‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg M)]
        _ = (M * ‖z‖) ^ 2 := by rw [← norm_sq_eq A, mul_pow]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg z)) two_ne_zero).mp hsq
  · rw [← ofBlocks_diag_eq_prodMap]
    simpa using norm_block₁₁_le (ofBlocks T₁ 0 0 T₂)
  · rw [← ofBlocks_diag_eq_prodMap]
    simpa using norm_block₂₂_le (ofBlocks T₁ 0 0 T₂)

/-- Exact operator norm `‖ofBlocks T₁ 0 0 T₂‖ = max ‖T₁‖ ‖T₂‖` of a block-diagonal operator on
complete Hilbert `C*`-modules. -/
theorem norm_ofBlocks_diag [CompleteSpace E₁] [CompleteSpace E₂]
    (T₁ : AdjointableEnd A E₁) (T₂ : AdjointableEnd A E₂) :
    ‖ofBlocks T₁ 0 0 T₂‖ = max ‖T₁‖ ‖T₂‖ := by
  rw [ofBlocks_diag_eq_prodMap, norm_prodMap]

/-- Exact operator norm `‖ofBlocks 0 T₁₂ T₂₁ 0‖ = max ‖T₁₂‖ ‖T₂₁‖` of an anti-diagonal block
operator on complete Hilbert `C*`-modules. -/
theorem norm_ofBlocks_antiDiag [CompleteSpace E₁] [CompleteSpace E₂]
    (T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁)
    (T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂) :
    ‖ofBlocks 0 T₁₂ T₂₁ 0‖ = max ‖T₁₂‖ ‖T₂₁‖ := by
  let M : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂) := ofBlocks 0 T₁₂ T₂₁ 0
  have hM : ‖M‖ ^ 2 = (max ‖T₁₂‖ ‖T₂₁‖) ^ 2 := by
    calc ‖M‖ ^ 2 = ‖star M * M‖ := by rw [CStarRing.norm_star_mul_self (x := M), sq]
      _ = ‖ofBlocks (T₂₁.symm.comp T₂₁) 0 0 (T₁₂.symm.comp T₁₂)‖ := by simp [M]
      _ = max ‖T₂₁.symm.comp T₂₁‖ ‖T₁₂.symm.comp T₁₂‖ := norm_ofBlocks_diag _ _
      _ = max (‖T₂₁‖ ^ 2) (‖T₁₂‖ ^ 2) := by rw [norm_symm_comp_self, norm_symm_comp_self]
      _ = max (‖T₁₂‖ ^ 2) (‖T₂₁‖ ^ 2) := max_comm _ _
      _ = (max ‖T₁₂‖ ‖T₂₁‖) ^ 2 := by
          rcases le_total ‖T₁₂‖ ‖T₂₁‖ with h | h
          · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
          · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  exact (sq_eq_sq₀ (norm_nonneg M) (le_max_of_le_left (norm_nonneg T₁₂))).mp hM

/-- Entrywise characterization of compact operators on `C⋆ᵐᵒᵈ(A, E₁ × E₂)`: a `2 × 2` block
operator belongs to `AdjointableEnd.compactIdeal A C⋆ᵐᵒᵈ(A, E₁ × E₂)` if and only if each of its
four entries is compact on the corresponding domain and codomain. -/
@[grind =] theorem ofBlocks_mem_compactIdeal_iff
    {T₁₁ : AdjointableEnd A E₁} {T₁₂ : _root_.CStarModule.AdjointableMap A E₂ E₁}
    {T₂₁ : _root_.CStarModule.AdjointableMap A E₁ E₂} {T₂₂ : AdjointableEnd A E₂} :
    ofBlocks T₁₁ T₁₂ T₂₁ T₂₂ ∈ AdjointableEnd.compactIdeal A C⋆ᵐᵒᵈ(A, E₁ × E₂) ↔
      T₁₁ ∈ AdjointableEnd.compactIdeal A E₁ ∧
        T₁₂ ∈ compactSubmodule A E₂ E₁ ∧
        T₂₁ ∈ compactSubmodule A E₁ E₂ ∧
        T₂₂ ∈ AdjointableEnd.compactIdeal A E₂ := by
  rw [← mem_compactSubmodule_self_iff]
  constructor
  · intro hS
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← mem_compactSubmodule_self_iff, ← block₁₁_ofBlocks T₁₁ T₁₂ T₂₁ T₂₂, block₁₁_def]
      exact comp_mem_compactSubmodule_right (comp_mem_compactSubmodule_left _ hS) _
    · rw [← block₁₂_ofBlocks T₁₁ T₁₂ T₂₁ T₂₂, block₁₂_def]
      exact comp_mem_compactSubmodule_right (comp_mem_compactSubmodule_left _ hS) _
    · rw [← block₂₁_ofBlocks T₁₁ T₁₂ T₂₁ T₂₂, block₂₁_def]
      exact comp_mem_compactSubmodule_right (comp_mem_compactSubmodule_left _ hS) _
    · rw [← mem_compactSubmodule_self_iff, ← block₂₂_ofBlocks T₁₁ T₁₂ T₂₁ T₂₂, block₂₂_def]
      exact comp_mem_compactSubmodule_right (comp_mem_compactSubmodule_left _ hS) _
  · rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    rw [ofBlocks_def]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact comp_mem_compactSubmodule_right
        (comp_mem_compactSubmodule_left _ (mem_compactSubmodule_self_iff.mpr h₁₁)) _
    · exact comp_mem_compactSubmodule_right (comp_mem_compactSubmodule_left _ h₁₂) _
    · exact comp_mem_compactSubmodule_right (comp_mem_compactSubmodule_left _ h₂₁) _
    · exact comp_mem_compactSubmodule_right
        (comp_mem_compactSubmodule_left _ (mem_compactSubmodule_self_iff.mpr h₂₂)) _

/-! ### Rectangular Anti-Diagonal Sum Bounds and Cotlar Bi-Orthogonality -/

/-- Self-adjoint anti-diagonal `2 × 2` matrix norm bound for the sum `S + T` of two rectangular
adjointable operators between complete Hilbert `C*`-modules. -/
theorem norm_add_le_l2_opNorm_fin_two [CompleteSpace E₁] [CompleteSpace E₂]
    (S T : _root_.CStarModule.AdjointableMap A E₁ E₂) :
    ‖S + T‖ ≤ ‖Matrix.of ![![(‖S‖ : ℂ), (√(max ‖S.symm.comp T‖ ‖S.comp T.symm‖) : ℂ)],
      ![(√(max ‖S.symm.comp T‖ ‖S.comp T.symm‖) : ℂ), (‖T‖ : ℂ)]]‖ := by
  let S' : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂) := ofBlocks 0 S.symm S 0
  let T' : AdjointableEnd A C⋆ᵐᵒᵈ(A, E₁ × E₂) := ofBlocks 0 T.symm T 0
  have hsum_sa : IsSelfAdjoint (S' + T') := by
    change star (S' + T') = S' + T'
    simp [S', T']
  have hS'_norm : ‖S'‖ = ‖S‖ := by
    rw [norm_ofBlocks_antiDiag, norm_symm, max_self]
  have hT'_norm : ‖T'‖ = ‖T‖ := by
    rw [norm_ofBlocks_antiDiag, norm_symm, max_self]
  have hsum_norm : ‖S' + T'‖ = ‖S + T‖ := by
    have hST : S' + T' = ofBlocks 0 (S + T).symm (S + T) 0 := by simp [S', T']
    rw [hST, norm_ofBlocks_antiDiag, norm_symm, max_self]
  have hmul_norm : ‖S' * T'‖ = max ‖S.symm.comp T‖ ‖S.comp T.symm‖ := by
    have hmul : S' * T' = ofBlocks (S.symm.comp T) 0 0 (S.comp T.symm) := by
      simp [S', T']
    rw [hmul, norm_ofBlocks_diag]
  calc ‖S + T‖ = ‖S' + T'‖ := hsum_norm.symm
    _ = (spectralRadius ℂ (S' + T')).toReal :=
        (PaperLib.IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm_of_nonUnital
          (a := S' + T') hsum_sa).symm
    _ ≤ ‖Matrix.of ![![(‖S'‖ : ℂ), (√‖S' * T'‖ : ℂ)], ![(√‖S' * T'‖ : ℂ), (‖T'‖ : ℂ)]]‖ :=
        PaperLib.CStarAlgebra.toReal_spectralRadius_add_le_l2_opNorm_fin_two S' T'
    _ = ‖Matrix.of ![![(‖S‖ : ℂ), (√(max ‖S.symm.comp T‖ ‖S.comp T.symm‖) : ℂ)],
          ![(√(max ‖S.symm.comp T‖ ‖S.comp T.symm‖) : ℂ), (‖T‖ : ℂ)]]‖ := by
        rw [hS'_norm, hT'_norm, hmul_norm]

/-- Closed-form self-adjoint anti-diagonal upper bound on `‖S + T‖` for rectangular adjointable
operators between complete Hilbert `C*`-modules. -/
theorem norm_add_le_half_add_sqrt [CompleteSpace E₁] [CompleteSpace E₂]
    (S T : _root_.CStarModule.AdjointableMap A E₁ E₂) :
    ‖S + T‖ ≤
      (‖S‖ + ‖T‖ + √((‖S‖ - ‖T‖) ^ 2 + 4 * max ‖S.symm.comp T‖ ‖S.comp T.symm‖)) / 2 := by
  have hδ : 0 ≤ max ‖S.symm.comp T‖ ‖S.comp T.symm‖ := le_max_of_le_left (norm_nonneg _)
  refine (norm_add_le_l2_opNorm_fin_two S T).trans_eq ?_
  rw [PaperLib.Matrix.l2_opNorm_fin_two_symm_of_nonneg (norm_nonneg S) (norm_nonneg T),
    Real.sq_sqrt hδ]

private lemma norm_left_le_norm_add_of_symm_comp_eq_zero
    {S T : _root_.CStarModule.AdjointableMap A E₁ E₂} (h : S.symm.comp T = 0) :
    ‖S‖ ≤ ‖S + T‖ := by
  refine opNorm_le_bound S (norm_nonneg (S + T)) fun x ↦ ?_
  have hTS : T.symm.comp S = 0 := by
    rw [← symm_symm (T.symm.comp S), symm_comp, symm_symm, h, symm_zero]
  have hST0 : ⟪S x, T x⟫_A = 0 := by
    rw [S.inner_map_left, ← symm_apply, ← comp_apply, h,
      _root_.CStarModule.AdjointableMap.zero_apply, _root_.CStarModule.inner_zero_right]
  have hTS0 : ⟪T x, S x⟫_A = 0 := by
    rw [T.inner_map_left, ← symm_apply, ← comp_apply, hTS,
      _root_.CStarModule.AdjointableMap.zero_apply, _root_.CStarModule.inner_zero_right]
  have hle : ⟪S x, S x⟫_A ≤ ⟪(S + T) x, (S + T) x⟫_A := by
    rw [_root_.CStarModule.AdjointableMap.add_apply, _root_.CStarModule.inner_add_left,
      _root_.CStarModule.inner_add_right, _root_.CStarModule.inner_add_right, hST0, hTS0, add_zero,
      zero_add]
    exact le_add_of_nonneg_right inner_self_nonneg
  have hsq : ‖S x‖ ^ 2 ≤ (‖S + T‖ * ‖x‖) ^ 2 := by
    calc ‖S x‖ ^ 2 = ‖⟪S x, S x⟫_A‖ := norm_sq_eq A
      _ ≤ ‖⟪(S + T) x, (S + T) x⟫_A‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hle inner_self_nonneg
      _ = ‖(S + T) x‖ ^ 2 := (norm_sq_eq A).symm
      _ ≤ (‖S + T‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((S + T).le_opNorm x) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg x))
    two_ne_zero).mp hsq

/-- Two-operator Cotlar bi-orthogonality identity: if `S* ∘ T = 0` and `S ∘ T* = 0` on complete
Hilbert `C*`-modules, then `‖S + T‖ = max ‖S‖ ‖T‖`. -/
theorem norm_add_eq_max_of_comp_eq_zero [CompleteSpace E₁] [CompleteSpace E₂]
    {S T : _root_.CStarModule.AdjointableMap A E₁ E₂}
    (h₁ : S.symm.comp T = 0) (h₂ : S.comp T.symm = 0) :
    ‖S + T‖ = max ‖S‖ ‖T‖ := by
  refine le_antisymm ?_ (max_le (norm_left_le_norm_add_of_symm_comp_eq_zero h₁) ?_)
  · have hub := norm_add_le_half_add_sqrt S T
    rw [h₁, h₂, norm_zero, norm_zero, max_self, mul_zero, add_zero, Real.sqrt_sq_eq_abs] at hub
    rcases le_total ‖S‖ ‖T‖ with hle | hle
    · rw [max_eq_right hle]
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hub
      linarith
    · rw [max_eq_left hle]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hub
      linarith
  · have hTS : T.symm.comp S = 0 := by
      rw [← symm_symm (T.symm.comp S), symm_comp, symm_symm, h₁, symm_zero]
    rw [add_comm]
    exact norm_left_le_norm_add_of_symm_comp_eq_zero hTS

end BlockOperators

end AdjointableMap

/-! ### Compact Creation/Annihilation Wrappers and the Linking `C*`-Algebra -/

section CompactCreationWrappers
variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

/-- The right creation map `rightCreation B x` bundled as an element of the rectangular compact
submodule `AdjointableMap.compactSubmodule Bᵐᵒᵖ B E`. -/
@[expose] noncomputable def rightCreationCompact (x : E) :
    AdjointableMap.compactSubmodule Bᵐᵒᵖ B E :=
  ⟨rightCreation B x, rightCreation_mem_compactSubmodule x⟩

/-- The annihilation (left inner product) map `leftInnerMap B x` bundled as an element of the
rectangular compact submodule `AdjointableMap.compactSubmodule Bᵐᵒᵖ E B`. -/
@[expose] noncomputable def leftInnerCompact (x : E) : AdjointableMap.compactSubmodule Bᵐᵒᵖ E B :=
  ⟨leftInnerMap B x, leftInnerMap_mem_compactSubmodule x⟩

variable {B}

lemma rightCreationCompact_def (x : E) :
    rightCreationCompact B x = ⟨rightCreation B x, rightCreation_mem_compactSubmodule x⟩ := rfl
lemma leftInnerCompact_def (x : E) :
    leftInnerCompact B x = ⟨leftInnerMap B x, leftInnerMap_mem_compactSubmodule x⟩ := rfl

@[simp, grind =] lemma coe_rightCreationCompact (x : E) :
    (rightCreationCompact B x : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) =
      rightCreation B x := rfl
@[simp, grind =] lemma coe_leftInnerCompact (x : E) :
    (leftInnerCompact B x : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) =
      leftInnerMap B x := rfl

@[simp, grind =] lemma rightCreationCompact_zero : rightCreationCompact B (0 : E) = 0 :=
  Subtype.ext rightCreation_zero
@[simp, grind =] lemma rightCreationCompact_add (x y : E) :
    rightCreationCompact B (x + y) = rightCreationCompact B x + rightCreationCompact B y :=
  Subtype.ext (rightCreation_add x y)
@[simp, grind =] lemma rightCreationCompact_neg (x : E) :
    rightCreationCompact B (-x) = -rightCreationCompact B x :=
  Subtype.ext (rightCreation_neg x)
@[simp, grind =] lemma rightCreationCompact_sub (x y : E) :
    rightCreationCompact B (x - y) = rightCreationCompact B x - rightCreationCompact B y :=
  Subtype.ext (rightCreation_sub x y)
@[simp, grind =] lemma rightCreationCompact_smul (c : ℂ) (x : E) :
    rightCreationCompact B (c • x) = c • rightCreationCompact B x :=
  Subtype.ext (rightCreation_smul c x)

@[simp, grind =] lemma leftInnerCompact_zero : leftInnerCompact B (0 : E) = 0 :=
  Subtype.ext leftInnerMap_zero
@[simp, grind =] lemma leftInnerCompact_add (x y : E) :
    leftInnerCompact B (x + y) = leftInnerCompact B x + leftInnerCompact B y :=
  Subtype.ext (leftInnerMap_add x y)
@[simp, grind =] lemma leftInnerCompact_neg (x : E) :
    leftInnerCompact B (-x) = -leftInnerCompact B x :=
  Subtype.ext (leftInnerMap_neg x)
@[simp, grind =] lemma leftInnerCompact_sub (x y : E) :
    leftInnerCompact B (x - y) = leftInnerCompact B x - leftInnerCompact B y :=
  Subtype.ext (leftInnerMap_sub x y)
@[simp, grind =] lemma leftInnerCompact_smul (c : ℂ) (x : E) :
    leftInnerCompact B (c • x) = star c • leftInnerCompact B x :=
  Subtype.ext (leftInnerMap_smul c x)

@[grind =] theorem norm_rightCreationCompact (x : E) :
    ‖rightCreationCompact B x‖ = ‖x‖ := norm_rightCreation x
@[grind =] theorem norm_leftInnerCompact (x : E) :
    ‖leftInnerCompact B x‖ = ‖x‖ := norm_leftInnerMap x

end CompactCreationWrappers

namespace AdjointableEnd
section CompactSubalgebraInstances
open _root_.CStarModule.AdjointableEnd

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Every generalized rank-one endomorphism belongs to `compactSubalgebra A E`. -/
theorem rankOne_mem_compactSubalgebra (ξ η : E) :
    _root_.CStarModule.AdjointableMap.rankOne A ξ η ∈ compactSubalgebra A E :=
  mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)

@[simp, grind =] lemma mk_zero_compactSubalgebra
    (h : (0 : _root_.CStarModule.AdjointableEnd A E) ∈ compactSubalgebra A E) :
    (⟨0, h⟩ : compactSubalgebra A E) = 0 := rfl

/-- Direct shortcut `NonUnitalNormedRing` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instNonUnitalNormedRingCompactSubalgebra :
    NonUnitalNormedRing (compactSubalgebra A E) := inferInstance
/-- Direct shortcut `NonUnitalRing` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instNonUnitalRingCompactSubalgebra :
    NonUnitalRing (compactSubalgebra A E) :=
  instNonUnitalNormedRingCompactSubalgebra.toNonUnitalRing
/-- Direct shortcut `NonUnitalNonAssocSemiring` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instNonUnitalNonAssocSemiringCompactSubalgebra :
    NonUnitalNonAssocSemiring (compactSubalgebra A E) :=
  instNonUnitalRingCompactSubalgebra.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring
/-- Direct shortcut `NormedAddCommGroup` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instNormedAddCommGroupCompactSubalgebra :
    NormedAddCommGroup (compactSubalgebra A E) :=
  instNonUnitalNormedRingCompactSubalgebra.toNormedAddCommGroup
/-- Direct shortcut `AddCommGroup` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instAddCommGroupCompactSubalgebra :
    AddCommGroup (compactSubalgebra A E) :=
  instNormedAddCommGroupCompactSubalgebra.toAddCommGroup

/-- Direct shortcut `StarRing` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instStarRingCompactSubalgebra : StarRing (compactSubalgebra A E) :=
  inferInstance

/-- Direct shortcut `CStarRing` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instCStarRingCompactSubalgebra :
    CStarRing (compactSubalgebra A E) where
  norm_mul_self_le x :=
    CStarRing.norm_mul_self_le (x := (x : _root_.CStarModule.AdjointableEnd A E))

/-- Direct shortcut `NormedSpace ℂ` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instNormedSpaceComplexCompactSubalgebra :
    NormedSpace ℂ (compactSubalgebra A E) := inferInstance

/-- Direct shortcut `IsScalarTower` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instIsScalarTowerCompactSubalgebra :
    IsScalarTower ℂ (compactSubalgebra A E) (compactSubalgebra A E) := inferInstance

/-- Direct shortcut `SMulCommClass` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instSMulCommClassCompactSubalgebra :
    SMulCommClass ℂ (compactSubalgebra A E) (compactSubalgebra A E) := inferInstance

/-- Direct shortcut `StarModule ℂ` instance on `compactSubalgebra A E`. -/
noncomputable scoped instance instStarModuleComplexCompactSubalgebra :
    StarModule ℂ (compactSubalgebra A E) := inferInstance

/-- Direct shortcut `NonUnitalCStarAlgebra` instance on `compactSubalgebra A E` when `E` is
complete. -/
noncomputable scoped instance instNonUnitalCStarAlgebraCompactSubalgebra [CompleteSpace E] :
    NonUnitalCStarAlgebra (compactSubalgebra A E) := inferInstance

end CompactSubalgebraInstances
end AdjointableEnd

open WithCStarModule in
/-- The Brown–Green–Rieffel linking `C*`-algebra `𝓚_B(B ⊕ E)` of a right Hilbert `B`-module `E`,
defined as the closed nonunital `⋆`-subalgebra of compact module endomorphisms on the orthogonal
direct sum `C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)` (automatically inheriting `NonUnitalCStarAlgebra` when `E` is
complete). -/
noncomputable abbrev LinkingAlgebra (B E : Type*) [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :=
  _root_.CStarModule.AdjointableEnd.compactSubalgebra Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)

namespace LinkingAlgebra
open WithCStarModule
open scoped AdjointableEnd
open _root_.CStarModule.AdjointableEnd (compactSubalgebra mem_compactSubalgebra_iff
  compactSelfEquiv leftMulHom isometry_leftMulHom norm_leftMulHom compactIdeal)
open PaperLib.CStarModule.AdjointableMap (compactSubmodule)

section Basic
variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

/-- Direct shortcut `NonUnitalNormedRing` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instNonUnitalNormedRing : NonUnitalNormedRing (LinkingAlgebra B E) :=
  AdjointableEnd.instNonUnitalNormedRingCompactSubalgebra

/-- Direct shortcut `NonUnitalRing` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instNonUnitalRing : NonUnitalRing (LinkingAlgebra B E) :=
  instNonUnitalNormedRing.toNonUnitalRing

/-- Direct shortcut `NonUnitalNonAssocSemiring` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (LinkingAlgebra B E) :=
  instNonUnitalRing.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring

/-- Direct shortcut `NormedAddCommGroup` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instNormedAddCommGroup : NormedAddCommGroup (LinkingAlgebra B E) :=
  instNonUnitalNormedRing.toNormedAddCommGroup

/-- Direct shortcut `AddCommGroup` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instAddCommGroup : AddCommGroup (LinkingAlgebra B E) :=
  instNormedAddCommGroup.toAddCommGroup

/-- Direct shortcut `StarRing` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instStarRing : StarRing (LinkingAlgebra B E) :=
  AdjointableEnd.instStarRingCompactSubalgebra

/-- Direct shortcut `CStarRing` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instCStarRing : CStarRing (LinkingAlgebra B E) :=
  AdjointableEnd.instCStarRingCompactSubalgebra

/-- Direct shortcut `NormedSpace ℂ` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instNormedSpaceComplex : NormedSpace ℂ (LinkingAlgebra B E) :=
  AdjointableEnd.instNormedSpaceComplexCompactSubalgebra

/-- Direct shortcut `Module ℂ` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instModuleComplex : Module ℂ (LinkingAlgebra B E) :=
  instNormedSpaceComplex.toModule

/-- Direct shortcut `IsScalarTower` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instIsScalarTower :
    IsScalarTower ℂ (LinkingAlgebra B E) (LinkingAlgebra B E) :=
  AdjointableEnd.instIsScalarTowerCompactSubalgebra

/-- Direct shortcut `SMulCommClass` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instSMulCommClass :
    SMulCommClass ℂ (LinkingAlgebra B E) (LinkingAlgebra B E) :=
  AdjointableEnd.instSMulCommClassCompactSubalgebra

/-- Direct shortcut `StarModule ℂ` instance on `LinkingAlgebra B E`. -/
noncomputable scoped instance instStarModuleComplex : StarModule ℂ (LinkingAlgebra B E) :=
  AdjointableEnd.instStarModuleComplexCompactSubalgebra

/-- Direct shortcut `NonUnitalCStarAlgebra` instance on `LinkingAlgebra B E` when `E` is
complete. -/
noncomputable scoped instance instNonUnitalCStarAlgebra [CompleteSpace E] :
    NonUnitalCStarAlgebra (LinkingAlgebra B E) :=
  AdjointableEnd.instNonUnitalCStarAlgebraCompactSubalgebra

private lemma compactSelfEquiv_zero :
    (compactSelfEquiv (0 : B) : compactSubalgebra Bᵐᵒᵖ B) = 0 :=
  Subtype.ext leftMulHom.map_zero'
private lemma compactSelfEquiv_add (a₁ a₂ : B) :
    (compactSelfEquiv (a₁ + a₂) : compactSubalgebra Bᵐᵒᵖ B) =
      compactSelfEquiv a₁ + compactSelfEquiv a₂ :=
  Subtype.ext (leftMulHom.map_add' a₁ a₂)
private lemma compactSelfEquiv_neg (a : B) :
    (compactSelfEquiv (-a) : compactSubalgebra Bᵐᵒᵖ B) = -compactSelfEquiv a :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← compactSelfEquiv_add, neg_add_cancel, compactSelfEquiv_zero]
private lemma compactSelfEquiv_sub (a₁ a₂ : B) :
    (compactSelfEquiv (a₁ - a₂) : compactSubalgebra Bᵐᵒᵖ B) =
      compactSelfEquiv a₁ - compactSelfEquiv a₂ := by
  rw [sub_eq_add_neg, compactSelfEquiv_add, compactSelfEquiv_neg, sub_eq_add_neg]
private lemma compactSelfEquiv_smul (c : ℂ) (a : B) :
    (compactSelfEquiv (c • a) : compactSubalgebra Bᵐᵒᵖ B) = c • compactSelfEquiv a :=
  Subtype.ext (leftMulHom.map_smul' c a)
private lemma compactSelfEquiv_star (a : B) :
    (compactSelfEquiv (star a) : compactSubalgebra Bᵐᵒᵖ B) = star (compactSelfEquiv a) :=
  Subtype.ext (leftMulHom.map_star' a)
private lemma compactSelfEquiv_mul (a₁ a₂ : B) :
    (compactSelfEquiv (a₁ * a₂) : compactSubalgebra Bᵐᵒᵖ B) =
      compactSelfEquiv a₁ * compactSelfEquiv a₂ :=
  Subtype.ext (leftMulHom.map_mul' a₁ a₂)

/-- Assemble four compact corner operators `S₁₁ ∈ 𝓚_B(B)`, `S₁₂ ∈ 𝓚_B(E, B)`, `S₂₁ ∈ 𝓚_B(B, E)`,
and `S₂₂ ∈ 𝓚_B(E)` into an element of `LinkingAlgebra B E`. -/
@[expose] noncomputable def ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    LinkingAlgebra B E :=
  ⟨AdjointableMap.ofBlocks S₁₁.1 S₁₂.1 S₂₁.1 S₂₂.1, by
    rw [mem_compactSubalgebra_iff, AdjointableMap.ofBlocks_mem_compactIdeal_iff]
    exact ⟨mem_compactSubalgebra_iff.mp S₁₁.2, S₁₂.2, S₂₁.2,
      mem_compactSubalgebra_iff.mp S₂₂.2⟩⟩

lemma ofCompactBlocks_def
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ =
      ⟨AdjointableMap.ofBlocks S₁₁.1 S₁₂.1 S₂₁.1 S₂₂.1, by
        rw [mem_compactSubalgebra_iff, AdjointableMap.ofBlocks_mem_compactIdeal_iff]
        exact ⟨mem_compactSubalgebra_iff.mp S₁₁.2, S₁₂.2, S₂₁.2,
          mem_compactSubalgebra_iff.mp S₂₂.2⟩⟩ := rfl

@[simp, grind =] lemma coe_ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    ((ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ : LinkingAlgebra B E) :
      _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) =
      AdjointableMap.ofBlocks (S₁₁ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ B)
        (S₁₂ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B)
        (S₂₁ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E)
        (S₂₂ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) := rfl

/-- Injectivity of `ofCompactBlocks` in all four compact entries. -/
@[grind =] theorem ofCompactBlocks_inj
    {S₁₁ T₁₁ : compactSubalgebra Bᵐᵒᵖ B} {S₁₂ T₁₂ : compactSubmodule Bᵐᵒᵖ E B}
    {S₂₁ T₂₁ : compactSubmodule Bᵐᵒᵖ B E} {S₂₂ T₂₂ : compactSubalgebra Bᵐᵒᵖ E} :
    ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ = ofCompactBlocks T₁₁ T₁₂ T₂₁ T₂₂ ↔
      S₁₁ = T₁₁ ∧ S₁₂ = T₁₂ ∧ S₂₁ = T₂₁ ∧ S₂₂ = T₂₂ := by
  rw [Subtype.ext_iff, coe_ofCompactBlocks, coe_ofCompactBlocks, AdjointableMap.ofBlocks_inj]
  simp only [Subtype.ext_iff]

@[simp, grind =] lemma ofCompactBlocks_zero :
    ofCompactBlocks (0 : compactSubalgebra Bᵐᵒᵖ B) (0 : compactSubmodule Bᵐᵒᵖ E B) 0 0 = 0 :=
  Subtype.ext <| by simp

@[simp, grind =] lemma ofCompactBlocks_add
    (S₁₁ T₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ T₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ T₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ T₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ + ofCompactBlocks T₁₁ T₁₂ T₂₁ T₂₂ =
      ofCompactBlocks (S₁₁ + T₁₁) (S₁₂ + T₁₂) (S₂₁ + T₂₁) (S₂₂ + T₂₂) :=
  Subtype.ext <| by simp

@[simp, grind =] lemma ofCompactBlocks_neg
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    -ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ = ofCompactBlocks (-S₁₁) (-S₁₂) (-S₂₁) (-S₂₂) := by
  apply Subtype.ext
  change -(ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ :
      _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) =
    AdjointableMap.ofBlocks
      ((-S₁₁ : compactSubalgebra Bᵐᵒᵖ B) : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ B)
      ((-S₁₂ : compactSubmodule Bᵐᵒᵖ E B) : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B)
      ((-S₂₁ : compactSubmodule Bᵐᵒᵖ B E) : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E)
      ((-S₂₂ : compactSubalgebra Bᵐᵒᵖ E) : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E)
  rw [coe_ofCompactBlocks, AdjointableMap.ofBlocks_neg]; rfl

@[simp, grind =] lemma ofCompactBlocks_sub
    (S₁₁ T₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ T₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ T₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ T₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ - ofCompactBlocks T₁₁ T₁₂ T₂₁ T₂₂ =
      ofCompactBlocks (S₁₁ - T₁₁) (S₁₂ - T₁₂) (S₂₁ - T₂₁) (S₂₂ - T₂₂) :=
  Subtype.ext <| by simp

@[simp, grind =] lemma ofCompactBlocks_smul (c : ℂ)
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    c • ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ =
      ofCompactBlocks (c • S₁₁) (c • S₁₂) (c • S₂₁) (c • S₂₂) :=
  Subtype.ext <| by simp

/-- Adjoint involution formula on `ofCompactBlocks` in `LinkingAlgebra B E`. -/
@[simp, grind =] theorem star_ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    star (ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂) =
      ofCompactBlocks (star S₁₁)
        ⟨(S₂₁ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E).symm,
          AdjointableMap.symm_mem_compactSubmodule_iff.mpr S₂₁.2⟩
        ⟨(S₁₂ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B).symm,
          AdjointableMap.symm_mem_compactSubmodule_iff.mpr S₁₂.2⟩
        (star S₂₂) :=
  Subtype.ext <| by simp

/-- Block multiplication formula on `ofCompactBlocks` in `LinkingAlgebra B E`. -/
@[simp, grind =] theorem ofCompactBlocks_mul_ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E)
    (T₁₁ : compactSubalgebra Bᵐᵒᵖ B) (T₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (T₂₁ : compactSubmodule Bᵐᵒᵖ B E) (T₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂ * ofCompactBlocks T₁₁ T₁₂ T₂₁ T₂₂ =
      ofCompactBlocks
        (S₁₁ * T₁₁ +
          ⟨(S₁₂ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B).comp
              (T₂₁ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E),
            mem_compactSubalgebra_iff.mpr
              (AdjointableMap.mem_compactSubmodule_self_iff.mp
                (AdjointableMap.comp_mem_compactSubmodule_left _ T₂₁.2))⟩)
        (⟨(S₁₁ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ B).comp
              (T₁₂ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B),
            AdjointableMap.comp_mem_compactSubmodule_left _ T₁₂.2⟩ +
          ⟨(S₁₂ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B).comp
              (T₂₂ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E),
            AdjointableMap.comp_mem_compactSubmodule_right S₁₂.2 _⟩)
        (⟨(S₂₁ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E).comp
              (T₁₁ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ B),
            AdjointableMap.comp_mem_compactSubmodule_right S₂₁.2 _⟩ +
          ⟨(S₂₂ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E).comp
              (T₂₁ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E),
            AdjointableMap.comp_mem_compactSubmodule_left _ T₂₁.2⟩)
        (⟨(S₂₁ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E).comp
              (T₁₂ : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B),
            mem_compactSubalgebra_iff.mpr
              (AdjointableMap.mem_compactSubmodule_self_iff.mp
                (AdjointableMap.comp_mem_compactSubmodule_left _ T₁₂.2))⟩ +
          S₂₂ * T₂₂) :=
  Subtype.ext <| by simp

@[grind =] theorem norm_ofCompactBlocks_upperLeft (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) :
    ‖ofCompactBlocks S₁₁ (0 : compactSubmodule Bᵐᵒᵖ E B) 0 0‖ = ‖S₁₁‖ :=
  AdjointableMap.norm_ofBlocks_upperLeft S₁₁.1

@[grind =] theorem norm_ofCompactBlocks_upperRight (S₁₂ : compactSubmodule Bᵐᵒᵖ E B) :
    ‖ofCompactBlocks 0 S₁₂ 0 0‖ = ‖S₁₂‖ :=
  AdjointableMap.norm_ofBlocks_upperRight S₁₂.1

@[grind =] theorem norm_ofCompactBlocks_lowerLeft (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) :
    ‖ofCompactBlocks 0 0 S₂₁ 0‖ = ‖S₂₁‖ :=
  AdjointableMap.norm_ofBlocks_lowerLeft S₂₁.1

@[grind =] theorem norm_ofCompactBlocks_lowerRight (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    ‖ofCompactBlocks (0 : compactSubalgebra Bᵐᵒᵖ B) 0 0 S₂₂‖ = ‖S₂₂‖ :=
  AdjointableMap.norm_ofBlocks_lowerRight S₂₂.1

/-- Exact norm of a diagonal compact block `ofCompactBlocks S₁₁ 0 0 S₂₂` when `E` is complete. -/
theorem norm_ofCompactBlocks_diag [CompleteSpace E]
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    ‖ofCompactBlocks S₁₁ 0 0 S₂₂‖ = max ‖S₁₁‖ ‖S₂₂‖ :=
  AdjointableMap.norm_ofBlocks_diag S₁₁.1 S₂₂.1

/-! ### Four-Corner Quadruple Constructor `mkBlock` -/

/-- Construct the linking algebra element `[T_a, l_y; r_x, T] ∈ LinkingAlgebra B E` from
`a : B`, `y x : E`, and `T : AdjointableEnd.compactSubalgebra Bᵐᵒᵖ E`. -/
@[expose] noncomputable def mkBlock (a : B) (y x : E) (T : compactSubalgebra Bᵐᵒᵖ E) :
    LinkingAlgebra B E :=
  ofCompactBlocks (compactSelfEquiv a) (leftInnerCompact B y) (rightCreationCompact B x) T

lemma mkBlock_def (a : B) (y x : E) (T : compactSubalgebra Bᵐᵒᵖ E) :
    mkBlock a y x T =
      ofCompactBlocks (compactSelfEquiv a) (leftInnerCompact B y) (rightCreationCompact B x) T :=
  rfl

@[simp, grind =] lemma coe_mkBlock (a : B) (y x : E) (T : compactSubalgebra Bᵐᵒᵖ E) :
    ((mkBlock a y x T : LinkingAlgebra B E) :
      _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) =
      AdjointableMap.ofBlocks (leftMulHom a) (leftInnerMap B y) (rightCreation B x)
        (T : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) := by
  rw [mkBlock_def, coe_ofCompactBlocks]
  rw [_root_.CStarModule.AdjointableEnd.coe_compactSelfEquiv_apply,
    coe_leftInnerCompact, coe_rightCreationCompact]

/-- Injectivity of `mkBlock` in all four coordinates `(a, y, x, T)`. -/
@[grind =] theorem mkBlock_inj {a₁ a₂ : B} {y₁ y₂ x₁ x₂ : E}
    {T₁ T₂ : compactSubalgebra Bᵐᵒᵖ E} :
    mkBlock a₁ y₁ x₁ T₁ = mkBlock a₂ y₂ x₂ T₂ ↔
      a₁ = a₂ ∧ y₁ = y₂ ∧ x₁ = x₂ ∧ T₁ = T₂ := by
  rw [Subtype.ext_iff, coe_mkBlock, coe_mkBlock, AdjointableMap.ofBlocks_inj]
  exact ⟨fun ⟨ha, hy, hx, hT⟩ ↦
      ⟨(isometry_leftMulHom B).injective ha, (isometry_leftInnerMap B E).injective hy,
       (isometry_rightCreation B E).injective hx, Subtype.ext hT⟩,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩⟩

@[simp, grind =] lemma mkBlock_zero : mkBlock (0 : B) (0 : E) 0 0 = 0 := by
  rw [mkBlock_def, compactSelfEquiv_zero, leftInnerCompact_zero, rightCreationCompact_zero,
    ofCompactBlocks_zero]

@[simp, grind =] lemma mkBlock_add (a₁ a₂ : B) (y₁ y₂ x₁ x₂ : E)
    (T₁ T₂ : compactSubalgebra Bᵐᵒᵖ E) :
    mkBlock a₁ y₁ x₁ T₁ + mkBlock a₂ y₂ x₂ T₂ =
      mkBlock (a₁ + a₂) (y₁ + y₂) (x₁ + x₂) (T₁ + T₂) := by
  rw [mkBlock_def, mkBlock_def, mkBlock_def, ofCompactBlocks_add, ← compactSelfEquiv_add,
    ← leftInnerCompact_add, ← rightCreationCompact_add]

@[simp, grind =] lemma mkBlock_neg (a : B) (y x : E) (T : compactSubalgebra Bᵐᵒᵖ E) :
    -mkBlock a y x T = mkBlock (-a) (-y) (-x) (-T) := by
  rw [mkBlock_def, mkBlock_def, ofCompactBlocks_neg, ← compactSelfEquiv_neg,
    ← leftInnerCompact_neg, ← rightCreationCompact_neg]

@[simp, grind =] lemma mkBlock_sub (a₁ a₂ : B) (y₁ y₂ x₁ x₂ : E)
    (T₁ T₂ : compactSubalgebra Bᵐᵒᵖ E) :
    mkBlock a₁ y₁ x₁ T₁ - mkBlock a₂ y₂ x₂ T₂ =
      mkBlock (a₁ - a₂) (y₁ - y₂) (x₁ - x₂) (T₁ - T₂) := by
  rw [mkBlock_def, mkBlock_def, mkBlock_def, ofCompactBlocks_sub, ← compactSelfEquiv_sub,
    ← leftInnerCompact_sub, ← rightCreationCompact_sub]

@[simp, grind =] lemma mkBlock_smul (c : ℂ) (a : B) (y x : E) (T : compactSubalgebra Bᵐᵒᵖ E) :
    c • mkBlock a y x T = mkBlock (c • a) (star c • y) (c • x) (c • T) := by
  rw [mkBlock_def, mkBlock_def, ofCompactBlocks_smul, ← compactSelfEquiv_smul,
    ← rightCreationCompact_smul]
  congr 1; exact Subtype.ext (by rw [coe_leftInnerCompact, leftInnerMap_smul, star_star]; rfl)

/-- Involution law `[T_a, l_y; r_x, T]* = [T_{a*}, l_x; r_y, T*]` in `LinkingAlgebra B E`. -/
@[simp, grind =] theorem star_mkBlock (a : B) (y x : E) (T : compactSubalgebra Bᵐᵒᵖ E) :
    star (mkBlock a y x T) = mkBlock (star a) x y (star T) := by
  rw [mkBlock_def, mkBlock_def, star_ofCompactBlocks, ← compactSelfEquiv_star]
  congr 1
  · exact Subtype.ext (symm_rightCreation x)
  · exact Subtype.ext (symm_leftInnerMap y)

/-- Explicit four-corner multiplication law in `LinkingAlgebra B E`, simplifying
`l_y r_{x'} = T_{⟨y, x'⟩_B}` and `r_x l_{y'} = θ_{x, y'}`. -/
@[simp, grind =] theorem mkBlock_mul_mkBlock (a₁ a₂ : B) (y₁ y₂ x₁ x₂ : E)
    (T₁ T₂ : compactSubalgebra Bᵐᵒᵖ E) :
    mkBlock a₁ y₁ x₁ T₁ * mkBlock a₂ y₂ x₂ T₂ =
      mkBlock (a₁ * a₂ + unop (inner Bᵐᵒᵖ y₁ x₂))
        (op (star a₁) • y₂ + (T₂ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E).adjoint y₁)
        (op a₂ • x₁ + (T₁ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) x₂)
        (⟨_root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x₁ y₂,
            AdjointableEnd.rankOne_mem_compactSubalgebra x₁ y₂⟩ + T₁ * T₂) := by
  rw [mkBlock_def, mkBlock_def, mkBlock_def, ofCompactBlocks_mul_ofCompactBlocks]
  congr 1
  · rw [compactSelfEquiv_add, compactSelfEquiv_mul]
    congr 1; exact Subtype.ext (leftInnerMap_comp_rightCreation y₁ x₂)
  · rw [leftInnerCompact_add]
    congr 1 <;> apply Subtype.ext
    · change (leftMulHom a₁).comp (leftInnerMap B y₂) = leftInnerMap B (op (star a₁) • y₂)
      rw [leftInnerMap_op_smul, star_star]
    · change (leftInnerMap B y₁).comp (T₂ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) =
        leftInnerMap B ((T₂ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E).adjoint y₁)
      rw [leftInnerMap_comp, _root_.CStarModule.AdjointableMap.symm_apply]
  · rw [rightCreationCompact_add]
    congr 1 <;> apply Subtype.ext
    · change (rightCreation B x₁).comp (leftMulHom a₂) = rightCreation B (op a₂ • x₁)
      rw [rightCreation_op_smul]
    · change (T₁ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E).comp (rightCreation B x₂) =
        rightCreation B ((T₁ : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) x₂)
      rw [comp_rightCreation]
  · congr 1; exact Subtype.ext (rightCreation_comp_leftInnerMap x₁ y₂)

@[grind =] theorem norm_mkBlock_upperLeft (a : B) : ‖mkBlock a (0 : E) 0 0‖ = ‖a‖ := by
  rw [mkBlock_def, leftInnerCompact_zero, rightCreationCompact_zero, norm_ofCompactBlocks_upperLeft]
  exact norm_leftMulHom a

@[grind =] theorem norm_mkBlock_upperRight (y : E) : ‖mkBlock (0 : B) y 0 0‖ = ‖y‖ := by
  rw [mkBlock_def, compactSelfEquiv_zero, rightCreationCompact_zero,
    norm_ofCompactBlocks_upperRight, norm_leftInnerCompact]

@[grind =] theorem norm_mkBlock_lowerLeft (x : E) : ‖mkBlock (0 : B) 0 x 0‖ = ‖x‖ := by
  rw [mkBlock_def, compactSelfEquiv_zero, leftInnerCompact_zero,
    norm_ofCompactBlocks_lowerLeft, norm_rightCreationCompact]

@[grind =] theorem norm_mkBlock_lowerRight (T : compactSubalgebra Bᵐᵒᵖ E) :
    ‖mkBlock (0 : B) 0 0 T‖ = ‖T‖ := by
  rw [mkBlock_def, compactSelfEquiv_zero, leftInnerCompact_zero, rightCreationCompact_zero,
    norm_ofCompactBlocks_lowerRight]

/-- Exact norm `‖mkBlock a 0 0 T‖ = max ‖a‖ ‖T‖` of a diagonal quadruple in `LinkingAlgebra B E`
when `E` is complete. -/
theorem norm_mkBlock_diag [CompleteSpace E] (a : B) (T : compactSubalgebra Bᵐᵒᵖ E) :
    ‖mkBlock a (0 : E) 0 T‖ = max ‖a‖ ‖T‖ := by
  rw [mkBlock_def, leftInnerCompact_zero, rightCreationCompact_zero, norm_ofCompactBlocks_diag]
  have ha : ‖compactSelfEquiv a‖ = ‖a‖ := norm_leftMulHom a
  rw [ha]

/-! ### Anti-Diagonal Self-Adjointness, Products, and Exact Unit-Scalar Norm -/

/-- Bridge identity rewriting `[0, c̄ l_x; c r_x, 0]` as `mkBlock 0 (c • x) (c • x) 0`. -/
theorem ofCompactBlocks_smul_leftInner_rightCreation (c : ℂ) (x : E) :
    ofCompactBlocks (0 : compactSubalgebra Bᵐᵒᵖ B)
        (star c • leftInnerCompact B x) (c • rightCreationCompact B x) 0 =
      mkBlock 0 (c • x) (c • x) 0 := by
  rw [mkBlock_def, compactSelfEquiv_zero, leftInnerCompact_smul, rightCreationCompact_smul]

/-- For every scalar `c : ℂ` and vector `x : E`, the anti-diagonal linking algebra element
`[0, c̄ l_x; c r_x, 0]` is self-adjoint. -/
theorem isSelfAdjoint_ofCompactBlocks_antiDiag (c : ℂ) (x : E) :
    IsSelfAdjoint (ofCompactBlocks (0 : compactSubalgebra Bᵐᵒᵖ B)
      (star c • leftInnerCompact B x) (c • rightCreationCompact B x) 0) := by
  rw [ofCompactBlocks_smul_leftInner_rightCreation]
  change star (mkBlock (0 : B) (c • x) (c • x) 0) = mkBlock 0 (c • x) (c • x) 0
  rw [star_mkBlock, star_zero]
  exact congrArg (fun T ↦ mkBlock (0 : B) (c • x) (c • x) T)
    (Subtype.ext (star_zero (_root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E)))

/-- Product of two anti-diagonal linking algebra elements with the same unit-modulus phase
`c : ℂ` (`‖c‖ = 1`):
`[0, c̄ l_x; c r_x, 0] * [0, c̄ l_y; c r_y, 0] = diag(T_{⟨x, y⟩_B}, θ_{x, y})`. -/
theorem ofCompactBlocks_antiDiag_mul (c : ℂ) (hc : ‖c‖ = 1) (x y : E) :
    ofCompactBlocks (0 : compactSubalgebra Bᵐᵒᵖ B)
        (star c • leftInnerCompact B x) (c • rightCreationCompact B x) 0 *
      ofCompactBlocks 0 (star c • leftInnerCompact B y) (c • rightCreationCompact B y) 0 =
      mkBlock (unop (inner Bᵐᵒᵖ x y)) 0 0
        ⟨_root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x y,
          AdjointableEnd.rankOne_mem_compactSubalgebra x y⟩ := by
  have hcc : star c * c = 1 := by rw [RCLike.star_def, RCLike.conj_mul, hc]; norm_num
  rw [ofCompactBlocks_smul_leftInner_rightCreation,
    ofCompactBlocks_smul_leftInner_rightCreation, mkBlock_mul_mkBlock]
  congr 1
  · rw [zero_mul, zero_add, inner_smul_left_complex, inner_smul_right_complex, unop_smul,
      unop_smul, smul_smul, hcc, one_smul]
  · simp
  · simp
  · rw [mul_zero, add_zero]; apply Subtype.ext
    change _root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ (c • x) (c • y) =
      _root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x y
    rw [_root_.CStarModule.AdjointableMap.rankOne_smul_left,
      _root_.CStarModule.AdjointableMap.rankOne_smul_right, smul_smul, mul_comm, hcc, one_smul]

/-- For every unit-modulus scalar `c : ℂ` (`‖c‖ = 1`) and vector `x` in a complete right Hilbert
`B`-module `E`, the anti-diagonal linking algebra element `[0, c̄ l_x; c r_x, 0]` has norm equal
to `‖x‖`. -/
theorem norm_ofCompactBlocks_antiDiag_of_norm_eq_one [CompleteSpace E] {c : ℂ} (hc : ‖c‖ = 1)
    (x : E) :
    ‖ofCompactBlocks (0 : compactSubalgebra Bᵐᵒᵖ B)
      (star c • leftInnerCompact B x) (c • rightCreationCompact B x) 0‖ = ‖x‖ := by
  change ‖AdjointableMap.ofBlocks (0 : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ B)
      (star c • leftInnerMap B x) (c • rightCreation B x)
      (0 : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E)‖ = ‖x‖
  rw [AdjointableMap.norm_ofBlocks_antiDiag, norm_smul, norm_smul, norm_star, hc, one_mul, one_mul,
    norm_leftInnerMap, norm_rightCreation, max_self]

/-! ### Isometric Corner `⋆`-Homomorphisms and Canonical Decomposition -/

private lemma apply_zero_E (T : compactSubalgebra Bᵐᵒᵖ E) :
    (T : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) (0 : E) = 0 :=
  map_zero (T : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E)

private lemma adjoint_apply_zero_E (T : compactSubalgebra Bᵐᵒᵖ E) :
    (T : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E).adjoint (0 : E) = 0 :=
  map_zero (T : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E).adjoint

private lemma zero_apply_E (y : E) :
    ((0 : compactSubalgebra Bᵐᵒᵖ E) : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) y = 0 :=
  _root_.CStarModule.AdjointableMap.zero_apply y

private lemma rankOne_zero_compactSubalgebra :
    (⟨_root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ (0 : E) 0,
        AdjointableEnd.rankOne_mem_compactSubalgebra 0 0⟩ : compactSubalgebra Bᵐᵒᵖ E) = 0 :=
  Subtype.ext (_root_.CStarModule.AdjointableMap.rankOne_zero_left 0)

variable (B E) in
/-- Upper-left corner isometric `⋆`-algebra homomorphism `a ↦ mkBlock a 0 0 0` embedding `B` into
`LinkingAlgebra B E`. -/
@[expose] noncomputable def inlCornerHom : B →⋆ₙₐ[ℂ] LinkingAlgebra B E where
  toFun a := mkBlock a (0 : E) 0 0
  map_smul' c a := by
    rw [mkBlock_smul, smul_zero, smul_zero]
    exact congrArg (fun T ↦ mkBlock (c • a) 0 0 T) (Subtype.ext (smul_zero c)).symm
  map_zero' := mkBlock_zero
  map_add' a₁ a₂ := by
    rw [mkBlock_add, add_zero]
    exact congrArg (fun T ↦ mkBlock (a₁ + a₂) 0 0 T) (add_zero _).symm
  map_mul' a₁ a₂ := by
    rw [mkBlock_mul_mkBlock, _root_.CStarModule.inner_zero_right, unop_zero, add_zero,
      op_smul_zero, adjoint_apply_zero_E, add_zero,
      op_smul_zero, zero_apply_E, add_zero, rankOne_zero_compactSubalgebra, zero_mul, add_zero]
  map_star' a := by
    rw [star_mkBlock]
    exact congrArg (fun T ↦ mkBlock (star a) 0 0 T)
      (Subtype.ext (star_zero (_root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E)))

lemma inlCornerHom_def (a : B) : inlCornerHom B E a = mkBlock a (0 : E) 0 0 := rfl

@[grind =] theorem norm_inlCornerHom (a : B) : ‖inlCornerHom B E a‖ = ‖a‖ :=
  norm_mkBlock_upperLeft a

variable (B E) in
/-- `inlCornerHom B E : B →⋆ₙₐ[ℂ] LinkingAlgebra B E` is an isometry. -/
theorem isometry_inlCornerHom : Isometry (inlCornerHom B E) :=
  AddMonoidHomClass.isometry_of_norm (inlCornerHom B E) norm_inlCornerHom

variable (B E) in
/-- Lower-right corner isometric `⋆`-algebra homomorphism `T ↦ mkBlock 0 0 0 T` embedding
`AdjointableEnd.compactSubalgebra Bᵐᵒᵖ E` into `LinkingAlgebra B E`. -/
@[expose] noncomputable def inrCornerHom : compactSubalgebra Bᵐᵒᵖ E →⋆ₙₐ[ℂ] LinkingAlgebra B E where
  toFun T := mkBlock (0 : B) 0 0 T
  map_smul' c T := by
    change mkBlock (0 : B) 0 0 (c • T) = c • mkBlock (0 : B) 0 0 T
    rw [mkBlock_smul, smul_zero, smul_zero, smul_zero]
  map_zero' := mkBlock_zero
  map_add' T₁ T₂ := by rw [mkBlock_add, add_zero, add_zero]
  map_mul' T₁ T₂ := by
    rw [mkBlock_mul_mkBlock, zero_mul, _root_.CStarModule.inner_zero_right, unop_zero, add_zero,
      star_zero, op_zero, zero_op_smul, adjoint_apply_zero_E, add_zero, apply_zero_E,
      add_zero, rankOne_zero_compactSubalgebra, zero_add]
  map_star' T := by rw [star_mkBlock, star_zero]

lemma inrCornerHom_def (T : compactSubalgebra Bᵐᵒᵖ E) :
    inrCornerHom B E T = mkBlock (0 : B) 0 0 T := rfl

@[grind =] theorem norm_inrCornerHom (T : compactSubalgebra Bᵐᵒᵖ E) :
    ‖inrCornerHom B E T‖ = ‖T‖ := norm_mkBlock_lowerRight T

variable (B E) in
/-- `inrCornerHom B E` is an isometry. -/
theorem isometry_inrCornerHom : Isometry (inrCornerHom B E) :=
  AddMonoidHomClass.isometry_of_norm (inrCornerHom B E) norm_inrCornerHom

@[simp, grind =] theorem inlCornerHom_mul_inrCornerHom (a : B) (T : compactSubalgebra Bᵐᵒᵖ E) :
    inlCornerHom B E a * inrCornerHom B E T = 0 := by
  rw [inlCornerHom_def, inrCornerHom_def, mkBlock_mul_mkBlock, mul_zero,
    _root_.CStarModule.inner_zero_right, unop_zero, add_zero, op_smul_zero,
    adjoint_apply_zero_E, add_zero, op_zero, zero_op_smul, zero_apply_E, add_zero,
    rankOne_zero_compactSubalgebra, zero_mul, add_zero, mkBlock_zero]

@[simp, grind =] theorem inrCornerHom_mul_inlCornerHom (T : compactSubalgebra Bᵐᵒᵖ E) (a : B) :
    inrCornerHom B E T * inlCornerHom B E a = 0 := by
  rw [inlCornerHom_def, inrCornerHom_def, mkBlock_mul_mkBlock, zero_mul,
    _root_.CStarModule.inner_zero_right, unop_zero, add_zero, star_zero, op_zero, zero_op_smul,
    adjoint_apply_zero_E, add_zero, op_smul_zero,
    apply_zero_E, add_zero, rankOne_zero_compactSubalgebra, mul_zero, add_zero, mkBlock_zero]

/-- Every element `L : LinkingAlgebra B E` has compact entries in all four `2 × 2` blocks. -/
theorem block_mem_compact (L : LinkingAlgebra B E) :
    AdjointableMap.block₁₁ L.1 ∈ compactIdeal Bᵐᵒᵖ B ∧
      AdjointableMap.block₁₂ L.1 ∈ compactSubmodule Bᵐᵒᵖ E B ∧
      AdjointableMap.block₂₁ L.1 ∈ compactSubmodule Bᵐᵒᵖ B E ∧
      AdjointableMap.block₂₂ L.1 ∈ compactIdeal Bᵐᵒᵖ E := by
  rw [← AdjointableMap.ofBlocks_mem_compactIdeal_iff, AdjointableMap.ofBlocks_blocks]
  exact mem_compactSubalgebra_iff.mp L.2

/-- Upper-left `(1, 1)` compact block of `L : LinkingAlgebra B E`. -/
@[expose] noncomputable def block₁₁ (L : LinkingAlgebra B E) : compactSubalgebra Bᵐᵒᵖ B :=
  ⟨AdjointableMap.block₁₁ L.1, mem_compactSubalgebra_iff.mpr (block_mem_compact L).1⟩

/-- Upper-right `(1, 2)` compact block of `L : LinkingAlgebra B E`. -/
@[expose] noncomputable def block₁₂ (L : LinkingAlgebra B E) : compactSubmodule Bᵐᵒᵖ E B :=
  ⟨AdjointableMap.block₁₂ L.1, (block_mem_compact L).2.1⟩

/-- Lower-left `(2, 1)` compact block of `L : LinkingAlgebra B E`. -/
@[expose] noncomputable def block₂₁ (L : LinkingAlgebra B E) : compactSubmodule Bᵐᵒᵖ B E :=
  ⟨AdjointableMap.block₂₁ L.1, (block_mem_compact L).2.2.1⟩

/-- Lower-right `(2, 2)` compact block of `L : LinkingAlgebra B E`. -/
@[expose] noncomputable def block₂₂ (L : LinkingAlgebra B E) : compactSubalgebra Bᵐᵒᵖ E :=
  ⟨AdjointableMap.block₂₂ L.1, mem_compactSubalgebra_iff.mpr (block_mem_compact L).2.2.2⟩

@[simp, grind =] lemma coe_block₁₁ (L : LinkingAlgebra B E) :
    (block₁₁ L : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ B) =
      AdjointableMap.block₁₁ (L : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) := rfl
@[simp, grind =] lemma coe_block₁₂ (L : LinkingAlgebra B E) :
    (block₁₂ L : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ E B) =
      AdjointableMap.block₁₂ (L : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) := rfl
@[simp, grind =] lemma coe_block₂₁ (L : LinkingAlgebra B E) :
    (block₂₁ L : _root_.CStarModule.AdjointableMap Bᵐᵒᵖ B E) =
      AdjointableMap.block₂₁ (L : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) := rfl
@[simp, grind =] lemma coe_block₂₂ (L : LinkingAlgebra B E) :
    (block₂₂ L : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ E) =
      AdjointableMap.block₂₂ (L : _root_.CStarModule.AdjointableEnd Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E)) := rfl

@[simp, grind =] lemma block₁₁_ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    block₁₁ (ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂) = S₁₁ :=
  Subtype.ext <| AdjointableMap.block₁₁_ofBlocks S₁₁.1 S₁₂.1 S₂₁.1 S₂₂.1
@[simp, grind =] lemma block₁₂_ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    block₁₂ (ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂) = S₁₂ :=
  Subtype.ext <| AdjointableMap.block₁₂_ofBlocks S₁₁.1 S₁₂.1 S₂₁.1 S₂₂.1
@[simp, grind =] lemma block₂₁_ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    block₂₁ (ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂) = S₂₁ :=
  Subtype.ext <| AdjointableMap.block₂₁_ofBlocks S₁₁.1 S₁₂.1 S₂₁.1 S₂₂.1
@[simp, grind =] lemma block₂₂_ofCompactBlocks
    (S₁₁ : compactSubalgebra Bᵐᵒᵖ B) (S₁₂ : compactSubmodule Bᵐᵒᵖ E B)
    (S₂₁ : compactSubmodule Bᵐᵒᵖ B E) (S₂₂ : compactSubalgebra Bᵐᵒᵖ E) :
    block₂₂ (ofCompactBlocks S₁₁ S₁₂ S₂₁ S₂₂) = S₂₂ :=
  Subtype.ext <| AdjointableMap.block₂₂_ofBlocks S₁₁.1 S₁₂.1 S₂₁.1 S₂₂.1

@[simp, grind =] lemma ofCompactBlocks_blocks (L : LinkingAlgebra B E) :
    ofCompactBlocks (block₁₁ L) (block₁₂ L) (block₂₁ L) (block₂₂ L) = L :=
  Subtype.ext <| AdjointableMap.ofBlocks_blocks L.1

variable (B E) in
/-- Canonical `ℂ`-linear isomorphism between the four compact corner spaces
`𝓚_B(B) × 𝓚_B(E, B) × 𝓚_B(B, E) × 𝓚_B(E)` and `LinkingAlgebra B E`. -/
@[expose] noncomputable def ofCompactBlocksLinearEquiv :
    (compactSubalgebra Bᵐᵒᵖ B × compactSubmodule Bᵐᵒᵖ E B ×
      compactSubmodule Bᵐᵒᵖ B E × compactSubalgebra Bᵐᵒᵖ E) ≃ₗ[ℂ] LinkingAlgebra B E where
  toFun q := ofCompactBlocks q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun L := (block₁₁ L, block₁₂ L, block₂₁ L, block₂₂ L)
  left_inv q := by ext <;> simp
  right_inv := ofCompactBlocks_blocks
  map_add' p q := (ofCompactBlocks_add p.1 q.1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).symm
  map_smul' c q := (ofCompactBlocks_smul c q.1 q.2.1 q.2.2.1 q.2.2.2).symm

@[simp, grind =] lemma ofCompactBlocksLinearEquiv_apply
    (q : compactSubalgebra Bᵐᵒᵖ B × compactSubmodule Bᵐᵒᵖ E B ×
      compactSubmodule Bᵐᵒᵖ B E × compactSubalgebra Bᵐᵒᵖ E) :
    ofCompactBlocksLinearEquiv B E q = ofCompactBlocks q.1 q.2.1 q.2.2.1 q.2.2.2 := rfl

section CompleteSpace
variable [CompleteSpace E]

variable (B E) in
/-- Canonical `ℝ`-linear isomorphism `(B × E × E × 𝓚_B(E)) ≃ₗ[ℝ] LinkingAlgebra B E` sending
`(a, y, x, T)` to `mkBlock a y x T` for any complete right Hilbert `B`-module `E` (`ℝ`-linear
because `y ↦ leftInnerCompact B y` is `ℂ`-conjugate-linear). -/
noncomputable def blockLinearEquiv :
    (B × E × E × compactSubalgebra Bᵐᵒᵖ E) ≃ₗ[ℝ] LinkingAlgebra B E where
  toFun q := mkBlock q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun L :=
    (compactSelfEquiv.symm (block₁₁ L),
     (leftInnerMapLinearIsometryEquiv B E).symm (block₁₂ L),
     (rightCreationLinearIsometryEquiv B E).symm (block₂₁ L),
     block₂₂ L)
  left_inv q := by
    ext1
    · simp [mkBlock_def]
    · ext1
      · simp [mkBlock_def, leftInnerCompact_def]
      · ext1
        · simp [mkBlock_def, rightCreationCompact_def]
        · simp [mkBlock_def]
  right_inv L := by
    dsimp only
    have h1 : compactSelfEquiv (compactSelfEquiv.symm (block₁₁ L)) = block₁₁ L :=
      compactSelfEquiv.apply_symm_apply (block₁₁ L)
    have h2 : leftInnerCompact B
        ((leftInnerMapLinearIsometryEquiv B E).symm (block₁₂ L)) = block₁₂ L :=
      Subtype.ext (leftInnerMap_leftInnerMapLinearIsometryEquiv_symm (block₁₂ L))
    have h3 : rightCreationCompact B
        ((rightCreationLinearIsometryEquiv B E).symm (block₂₁ L)) = block₂₁ L :=
      Subtype.ext (rightCreation_rightCreationLinearIsometryEquiv_symm (block₂₁ L))
    rw [mkBlock_def, h1, h2, h3, ofCompactBlocks_blocks]
  map_add' p q := (mkBlock_add p.1 q.1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).symm
  map_smul' r q := by
    dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
    rw [← Complex.coe_smul r q.1, ← Complex.coe_smul r q.2.1, ← Complex.coe_smul r q.2.2.1,
      ← Complex.coe_smul r q.2.2.2, ← Complex.coe_smul r (mkBlock q.1 q.2.1 q.2.2.1 q.2.2.2),
      mkBlock_smul, RCLike.star_def, Complex.conj_ofReal]

@[simp, grind =] lemma blockLinearEquiv_apply
    (q : B × E × E × compactSubalgebra Bᵐᵒᵖ E) :
    blockLinearEquiv B E q = mkBlock q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rfl

/-- Canonical unique four-corner decomposition of `LinkingAlgebra B E` when `E` is complete: every
`L : LinkingAlgebra B E` is uniquely of the form `mkBlock a y x T`. -/
theorem existsUnique_mkBlock (L : LinkingAlgebra B E) :
    ∃! q : B × E × E × compactSubalgebra Bᵐᵒᵖ E, mkBlock q.1 q.2.1 q.2.2.1 q.2.2.2 = L :=
  (blockLinearEquiv B E).toEquiv.bijective.existsUnique L

end CompleteSpace

end Basic
end LinkingAlgebra

/-! ### Vector Sum Norm Refinement on Complete Right Hilbert `B`-Modules -/

section VectorSumBound
variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]

/-- Self-adjoint linking-algebra `2 × 2` matrix norm bound for the norm `‖x + y‖` of two vectors
in a complete right Hilbert `B`-module `E`, refining `‖x + y‖ ≤ ‖x‖ + ‖y‖` via
`μ(x, y) := max ‖⟨x, y⟩_B‖ ‖θ_{x, y}‖`. -/
theorem norm_add_le_l2_opNorm_fin_two (x y : E) :
    ‖x + y‖ ≤
      ‖Matrix.of ![![(‖x‖ : ℂ),
        (√(max ‖unop (inner Bᵐᵒᵖ x y)‖ ‖_root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x y‖) : ℂ)],
        ![(√(max ‖unop (inner Bᵐᵒᵖ x y)‖
            ‖_root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x y‖) : ℂ), (‖y‖ : ℂ)]]‖ := by
  have h := AdjointableMap.norm_add_le_l2_opNorm_fin_two (rightCreation B x) (rightCreation B y)
  rwa [← rightCreation_add, norm_rightCreation, norm_rightCreation, norm_rightCreation,
    symm_rightCreation, symm_rightCreation, leftInnerMap_comp_rightCreation,
    _root_.CStarModule.AdjointableEnd.norm_leftMulHom, rightCreation_comp_leftInnerMap] at h

/-- If `‖x + y‖ = ‖x‖ + ‖y‖` in a complete right Hilbert `B`-module `E`, then
`max ‖⟨x, y⟩_B‖ ‖θ_{x, y}‖ = ‖x‖ * ‖y‖`. -/
theorem max_norm_inner_rankOne_eq_mul_of_norm_add_eq {x y : E} (hxy : ‖x + y‖ = ‖x‖ + ‖y‖) :
    max ‖unop (inner Bᵐᵒᵖ x y)‖ ‖_root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x y‖ =
      ‖x‖ * ‖y‖ := by
  let μ : ℝ := max ‖unop (inner Bᵐᵒᵖ x y)‖ ‖_root_.CStarModule.AdjointableMap.rankOne Bᵐᵒᵖ x y‖
  have hμ_le : μ ≤ ‖x‖ * ‖y‖ := max_le
    ((MulOpposite.norm_unop (inner Bᵐᵒᵖ x y)).trans_le (norm_inner_le E))
    (_root_.CStarModule.AdjointableMap.norm_rankOne_le x y)
  have hd₀ : 0 ≤ 4 * μ := by positivity
  have hd_le : 4 * μ ≤ 4 * ‖x‖ * ‖y‖ := by linarith
  have hhalf : (1 / 2 : ℝ) * √(4 * μ) = √μ := by
    rw [show (4 * μ : ℝ) = 2 ^ 2 * μ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have hmat_le : ‖x‖ + ‖y‖ ≤
      ‖Matrix.of ![![(‖x‖ : ℂ), (((1 / 2 : ℝ) * √(4 * μ) : ℝ) : ℂ)],
        ![(((1 / 2 : ℝ) * √(4 * μ) : ℝ) : ℂ), (‖y‖ : ℂ)]]‖ := by
    rw [hhalf, ← hxy]
    exact norm_add_le_l2_opNorm_fin_two x y
  have hmat_ge := PaperLib.Matrix.l2_opNorm_fin_two_symm_half_sqrt_le_add
    (norm_nonneg x) (norm_nonneg y) hd₀ hd_le
  have h4 := (PaperLib.Matrix.l2_opNorm_fin_two_symm_half_sqrt_eq_add_iff
    (norm_nonneg x) (norm_nonneg y) hd₀ hd_le).mp (le_antisymm hmat_ge hmat_le)
  linarith

end VectorSumBound

/-! ### Concrete Infinite-Dimensional Benchmarks on `ℓ²(ℕ, ℂ)` -/

section LpBenchmark

open scoped PaperLib.CStarModule _root_.CStarModule AdjointableEnd LinkingAlgebra

/-- Benchmark on `ℓ²(ℕ, ℂ)`: the upper-left corner unit `[1, 0; 0, 0]` in
`LinkingAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` has norm `1`. -/
theorem norm_mkBlock_one_lpNat :
    ‖LinkingAlgebra.mkBlock (1 : ℂ) (0 : lp (fun _ : ℕ ↦ ℂ) 2) 0 0‖ = 1 := by
  rw [LinkingAlgebra.norm_mkBlock_upperLeft, norm_one]

/-- Benchmark on `ℓ²(ℕ, ℂ)`: the self-adjoint anti-diagonal operator associated to the unit basis
vector `e₀` in `LinkingAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` has norm `1`. -/
theorem norm_ofCompactBlocks_antiDiag_lpNatBasisZero :
    ‖LinkingAlgebra.ofCompactBlocks
      (0 : _root_.CStarModule.AdjointableEnd.compactSubalgebra ℂᵐᵒᵖ ℂ)
      (leftInnerCompact ℂ _root_.CStarModule.AdjointableEnd.lpNatBasisZero)
      (rightCreationCompact ℂ _root_.CStarModule.AdjointableEnd.lpNatBasisZero) 0‖ = 1 := by
  have h := LinkingAlgebra.norm_ofCompactBlocks_antiDiag_of_norm_eq_one
    (B := ℂ) (c := (1 : ℂ)) norm_one _root_.CStarModule.AdjointableEnd.lpNatBasisZero
  simpa using h

open WithCStarModule in
/-- Non-tautology benchmark on `ℂ ⊕ ℓ²(ℕ, ℂ)`: the identity endomorphism does not belong to
`AdjointableEnd.compactIdeal ℂ C⋆ᵐᵒᵈ(ℂ, ℂ × lp (fun _ : ℕ ↦ ℂ) 2)`. -/
theorem one_notMem_compactIdeal_prod_lp_nat :
    (1 : _root_.CStarModule.AdjointableEnd ℂ C⋆ᵐᵒᵈ(ℂ, ℂ × lp (fun _ : ℕ ↦ ℂ) 2)) ∉
      _root_.CStarModule.AdjointableEnd.compactIdeal ℂ C⋆ᵐᵒᵈ(ℂ, ℂ × lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [← AdjointableMap.ofBlocks_one, AdjointableMap.ofBlocks_mem_compactIdeal_iff]
  exact fun h ↦ _root_.CStarModule.AdjointableEnd.one_notMem_compactIdeal_lp_nat h.2.2.2

end LpBenchmark

end PaperLib.CStarModule
