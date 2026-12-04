/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength

import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# Flatness-Free Scalar Extension for Internal Gradings and `SignedSym`

This module complements `TauCeti.LinearAlgebra.SignedSymmetricAlgebra.BaseChange` and
`TauCeti.Algebra.Module.GradedModule.BaseChange` by upgrading `TauCeti.SignedSym.baseChangeEquiv`
to graded `S`-algebra homomorphisms (`GradedAlgHom`), establishing word-length piece and
augmentation compatibility for `SignedSym` under arbitrary commutative scalar extensions `R → S`
without flatness hypotheses, and providing `ofDecomposition` and pure-tensor membership lemmas for
`TauCeti.InternalGrading.baseChange`.

## Main definitions

* `PaperLib.SignedSym.baseChangeGradedAlgHom`: graded `S`-algebra homomorphism
  `(fun p ↦ (signedSymPiece G p).baseChange S) →ₐᵍ[S] signedSymPiece (G.baseChange S)`
  upgrading `TauCeti.SignedSym.baseChangeEquiv G S`.
* `PaperLib.SignedSym.baseChangeGradedAlgHomSymm`: inverse graded `S`-algebra homomorphism
  `signedSymPiece (G.baseChange S) →ₐᵍ[S] (fun p ↦ (signedSymPiece G p).baseChange S)`.

## Main results

* `PaperLib.InternalGrading.baseChange_eq_ofDecomposition`,
  `PaperLib.InternalGrading.tmul_mem_baseChange_piece`: `ofDecomposition` characterization and
  pure-tensor membership for `TauCeti.InternalGrading.baseChange`.
* `PaperLib.SignedSym.baseChangeGradedAlgHom_toAlgHom`,
  `PaperLib.SignedSym.baseChangeGradedAlgHomSymm_toAlgHom`,
  `PaperLib.SignedSym.baseChangeGradedAlgHom_comp_symm`,
  `PaperLib.SignedSym.baseChangeGradedAlgHomSymm_comp`: underlying `S`-algebra homomorphisms and
  mutual inverses of `baseChangeGradedAlgHom` and `baseChangeGradedAlgHomSymm`.
* `PaperLib.SignedSym.baseChangeEquiv_symm_generator_tmul`,
  `PaperLib.SignedSym.map_baseChangeEquiv_signedSymPiece`,
  `PaperLib.SignedSym.map_baseChangeEquiv_symm_signedSymPiece`: pure-tensor inverse generator
  action and submodule image identities on input-degree pieces.
* `PaperLib.SignedSym.map_baseChangeEquiv_lengthPiece`,
  `PaperLib.SignedSym.map_baseChangeEquiv_symm_lengthPiece`,
  `PaperLib.SignedSym.baseChangeEquiv_mem_lengthPiece_iff`,
  `PaperLib.SignedSym.baseChangeEquiv_symm_mem_baseChange_lengthPiece_iff`,
  `PaperLib.SignedSym.isHomogeneous_baseChangeEquiv_length`,
  `PaperLib.SignedSym.isHomogeneous_baseChangeEquiv_symm_length`: flatness-free preservation and
  reflection of word-length pieces under `baseChangeEquiv`.
* `PaperLib.SignedSym.baseChangeEquiv_map`,
  `PaperLib.SignedSym.augmentation_comp_baseChangeEquiv`,
  `PaperLib.SignedSym.augmentation_baseChangeEquiv`: pointwise functoriality along degree-`0`
  linear maps and compatibility with `SignedSym.augmentation`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  §§4–7, ISBN 3-540-64243-9.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Springer, New York,
  doi:10.1007/978-1-4612-5350-1.

## Tags

signed symmetric algebra, base change, scalar extension, internal grading, word length
-/

public section

open TauCeti
open scoped DirectSum TensorProduct

/-! ### Flatness-free base change of internal gradings -/

namespace PaperLib.InternalGrading

section BaseChange

variable {R V ι : Type*} [DecidableEq ι]
  [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Explicit characterization of `TauCeti.InternalGrading.baseChange` via
`TauCeti.InternalGrading.ofDecomposition`. -/
theorem baseChange_eq_ofDecomposition (S : Type*) [CommSemiring S] [Algebra R S]
    (G : TauCeti.InternalGrading R V ι) :
    G.baseChange S =
      TauCeti.InternalGrading.ofDecomposition (fun i ↦ (G.piece i).baseChange S) := by
  ext i
  simp

/-- A pure tensor `s ⊗ₜ[R] v` with `v ∈ G.piece i` lies in `(G.baseChange S).piece i`. -/
theorem tmul_mem_baseChange_piece (S : Type*) [CommSemiring S] [Algebra R S]
    (G : TauCeti.InternalGrading R V ι) {i : ι} (s : S) {v : V} (hv : v ∈ G.piece i) :
    s ⊗ₜ[R] v ∈ (G.baseChange S).piece i := by
  rw [TauCeti.InternalGrading.baseChange_piece]
  exact Submodule.tmul_mem_baseChange_of_mem s hv

end BaseChange

end PaperLib.InternalGrading

/-! ### Flatness-free graded and word-length base change of `SignedSym` -/

namespace PaperLib.SignedSym

open TauCeti.SignedSym

section BaseChange

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The canonical forward graded `S`-algebra homomorphism
`S ⊗[R] SignedSym G →ₐᵍ[S] SignedSym (G.baseChange S)` upgrading
`TauCeti.SignedSym.baseChangeEquiv G S`. -/
noncomputable def baseChangeGradedAlgHom (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    (fun p ↦ (signedSymPiece G p).baseChange S) →ₐᵍ[S] signedSymPiece (G.baseChange S) :=
  GradedAlgHom.mk (baseChangeEquiv G S).toAlgHom fun hx ↦
    (baseChangeEquiv_mem_signedSymPiece_iff G S _).2 hx

/-- The underlying `S`-algebra homomorphism of `baseChangeGradedAlgHom S G` is
`(baseChangeEquiv G S).toAlgHom`. -/
@[simp]
theorem baseChangeGradedAlgHom_toAlgHom (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    (baseChangeGradedAlgHom S G).toAlgHom = (baseChangeEquiv G S).toAlgHom := (rfl)

/-- Evaluating `baseChangeGradedAlgHom S G` agrees with `baseChangeEquiv G S`. -/
@[simp]
theorem baseChangeGradedAlgHom_apply (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (x : S ⊗[R] SignedSym G) :
    baseChangeGradedAlgHom S G x = baseChangeEquiv G S x := (rfl)

/-- `baseChangeGradedAlgHom S G` sends `s ⊗ₜ[R] generator G v` to
`generator (G.baseChange S) (s ⊗ₜ[R] v)`. -/
theorem baseChangeGradedAlgHom_tmul_generator (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (s : S) (v : V) :
    baseChangeGradedAlgHom S G (s ⊗ₜ[R] generator G v) =
      generator (G.baseChange S) (s ⊗ₜ[R] v) :=
  baseChangeEquiv_tmul_generator G S s v

/-- The canonical inverse graded `S`-algebra homomorphism
`SignedSym (G.baseChange S) →ₐᵍ[S] S ⊗[R] SignedSym G` upgrading
`(TauCeti.SignedSym.baseChangeEquiv G S).symm`. -/
noncomputable def baseChangeGradedAlgHomSymm (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    signedSymPiece (G.baseChange S) →ₐᵍ[S] (fun p ↦ (signedSymPiece G p).baseChange S) :=
  GradedAlgHom.mk (baseChangeEquiv G S).symm.toAlgHom fun hx ↦
    (baseChangeEquiv_symm_mem_baseChange_signedSymPiece_iff G S _).2 hx

/-- The underlying `S`-algebra homomorphism of `baseChangeGradedAlgHomSymm S G` is
`(baseChangeEquiv G S).symm.toAlgHom`. -/
@[simp]
theorem baseChangeGradedAlgHomSymm_toAlgHom (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    (baseChangeGradedAlgHomSymm S G).toAlgHom = (baseChangeEquiv G S).symm.toAlgHom := (rfl)

/-- Evaluating `baseChangeGradedAlgHomSymm S G` agrees with `(baseChangeEquiv G S).symm`. -/
@[simp]
theorem baseChangeGradedAlgHomSymm_apply (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (y : SignedSym (G.baseChange S)) :
    baseChangeGradedAlgHomSymm S G y = (baseChangeEquiv G S).symm y := (rfl)

/-- `baseChangeGradedAlgHomSymm S G` sends `generator (G.baseChange S) x` to
`(generator G).baseChange S x`. -/
theorem baseChangeGradedAlgHomSymm_generator (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (x : S ⊗[R] V) :
    baseChangeGradedAlgHomSymm S G (generator (G.baseChange S) x) =
      (generator G).baseChange S x :=
  baseChangeEquiv_symm_generator G S x

/-- Composing `baseChangeGradedAlgHom S G` with `baseChangeGradedAlgHomSymm S G` gives the
identity graded `S`-algebra homomorphism. -/
@[simp]
theorem baseChangeGradedAlgHom_comp_symm (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    (baseChangeGradedAlgHom S G).comp (baseChangeGradedAlgHomSymm S G) =
      GradedAlgHom.id S (signedSymPiece (G.baseChange S)) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  exact AlgHom.ext fun x ↦ (baseChangeEquiv G S).apply_symm_apply x

/-- Composing `baseChangeGradedAlgHomSymm S G` with `baseChangeGradedAlgHom S G` gives the
identity graded `S`-algebra homomorphism. -/
@[simp]
theorem baseChangeGradedAlgHomSymm_comp (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    (baseChangeGradedAlgHomSymm S G).comp (baseChangeGradedAlgHom S G) =
      GradedAlgHom.id S (fun p ↦ (signedSymPiece G p).baseChange S) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  exact AlgHom.ext fun x ↦ (baseChangeEquiv G S).symm_apply_apply x

/-- `(baseChangeEquiv G S).symm` sends `generator (G.baseChange S) (s ⊗ₜ[R] v)` to
`s ⊗ₜ[R] generator G v`. -/
@[scoped grind =]
theorem baseChangeEquiv_symm_generator_tmul (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (s : S) (v : V) :
    (baseChangeEquiv G S).symm (generator (G.baseChange S) (s ⊗ₜ[R] v)) =
      s ⊗ₜ[R] generator G v := by
  simp

/-- Scalar extension of the input-degree-`p` piece of `SignedSym G` maps isomorphically onto the
input-degree-`p` piece of `SignedSym (G.baseChange S)` under `baseChangeEquiv G S`. -/
theorem map_baseChangeEquiv_signedSymPiece (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (p : ℤ) :
    ((signedSymPiece G p).baseChange S).map (baseChangeEquiv G S).toLinearMap =
      signedSymPiece (G.baseChange S) p := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (baseChangeEquiv_mem_signedSymPiece_iff G S x).2 hx
  · intro hy
    refine ⟨(baseChangeEquiv G S).symm y,
      (baseChangeEquiv_symm_mem_baseChange_signedSymPiece_iff G S y).2 hy,
      (baseChangeEquiv G S).apply_symm_apply y⟩

/-- The input-degree-`p` piece of `SignedSym (G.baseChange S)` maps isomorphically onto the
scalar extension of the input-degree-`p` piece of `SignedSym G` under
`(baseChangeEquiv G S).symm`. -/
theorem map_baseChangeEquiv_symm_signedSymPiece (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (p : ℤ) :
    (signedSymPiece (G.baseChange S) p).map (baseChangeEquiv G S).symm.toLinearMap =
      (signedSymPiece G p).baseChange S := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact (baseChangeEquiv_symm_mem_baseChange_signedSymPiece_iff G S y).2 hy
  · intro hx
    refine ⟨baseChangeEquiv G S x, (baseChangeEquiv_mem_signedSymPiece_iff G S x).2 hx,
      (baseChangeEquiv G S).symm_apply_apply x⟩

/-- Scalar extension of the word-length-`n` piece of `SignedSym G` maps isomorphically onto the
word-length-`n` piece of `SignedSym (G.baseChange S)` under `baseChangeEquiv G S`. -/
theorem map_baseChangeEquiv_lengthPiece (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (n : ℕ) :
    ((lengthPiece G n).baseChange S).map (baseChangeEquiv G S).toLinearMap =
      lengthPiece (G.baseChange S) n := by
  rw [lengthPiece_def, lengthPiece_def, Submodule.baseChange_pow,
    ← AlgEquiv.toLinearEquiv_toLinearMap, ← AlgEquiv.toAlgHom_toLinearMap, Submodule.map_pow]
  congr 1
  rw [LinearMap.baseChange_range, ← LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `baseChangeEquiv G S` preserves and reflects membership in every word-length piece. -/
@[scoped simp, scoped grind =]
theorem baseChangeEquiv_mem_lengthPiece_iff (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (n : ℕ) (x : S ⊗[R] SignedSym G) :
    baseChangeEquiv G S x ∈ lengthPiece (G.baseChange S) n ↔
      x ∈ (lengthPiece G n).baseChange S := by
  constructor
  · intro hx
    rw [← map_baseChangeEquiv_lengthPiece S G n] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact (baseChangeEquiv G S).injective hyx ▸ hy
  · intro hx
    rw [← map_baseChangeEquiv_lengthPiece S G n]
    exact Submodule.mem_map_of_mem hx

/-- `(baseChangeEquiv G S).symm` preserves and reflects membership in every word-length piece. -/
@[scoped simp, scoped grind =]
theorem baseChangeEquiv_symm_mem_baseChange_lengthPiece_iff (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (n : ℕ) (y : SignedSym (G.baseChange S)) :
    (baseChangeEquiv G S).symm y ∈ (lengthPiece G n).baseChange S ↔
      y ∈ lengthPiece (G.baseChange S) n := by
  simpa using (baseChangeEquiv_mem_lengthPiece_iff S G n ((baseChangeEquiv G S).symm y)).symm

/-- The word-length-`n` piece of `SignedSym (G.baseChange S)` maps isomorphically onto the scalar
extension of the word-length-`n` piece of `SignedSym G` under `(baseChangeEquiv G S).symm`. -/
theorem map_baseChangeEquiv_symm_lengthPiece (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (n : ℕ) :
    (lengthPiece (G.baseChange S) n).map (baseChangeEquiv G S).symm.toLinearMap =
      (lengthPiece G n).baseChange S := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact (baseChangeEquiv_symm_mem_baseChange_lengthPiece_iff S G n y).2 hy
  · intro hx
    refine ⟨baseChangeEquiv G S x, (baseChangeEquiv_mem_lengthPiece_iff S G n x).2 hx,
      (baseChangeEquiv G S).symm_apply_apply x⟩

/-- `baseChangeEquiv G S` is degree-`0` homogeneous with respect to the word-length gradings. -/
theorem isHomogeneous_baseChangeEquiv_length (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    LinearMap.IsHomogeneous (baseChangeEquiv G S).toLinearMap
      (fun n ↦ (lengthPiece G n).baseChange S) (lengthPiece (G.baseChange S)) 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
    rw [add_zero]
    exact (baseChangeEquiv_mem_lengthPiece_iff S G _ _).2 hx

/-- `(baseChangeEquiv G S).symm` is degree-`0` homogeneous with respect to the word-length
gradings. -/
theorem isHomogeneous_baseChangeEquiv_symm_length (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    LinearMap.IsHomogeneous (baseChangeEquiv G S).symm.toLinearMap
      (lengthPiece (G.baseChange S)) (fun n ↦ (lengthPiece G n).baseChange S) 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
    rw [add_zero]
    exact (baseChangeEquiv_symm_mem_baseChange_lengthPiece_iff S G _ _).2 hy

/-- Naturality of `baseChangeEquiv` with respect to `SignedSym.map` along degree-`0` homogeneous
`R`-linear maps. -/
theorem baseChangeEquiv_map {W : Type*} [AddCommGroup W] [Module R W]
    (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ)
    (f : V →ₗ[R] W) (hf : LinearMap.IsHomogeneous f G.piece H.piece 0)
    (x : S ⊗[R] SignedSym G) :
    baseChangeEquiv H S (Algebra.TensorProduct.map (AlgHom.id S S) (map G H f hf) x) =
      map (G.baseChange S) (H.baseChange S) (f.baseChange S)
        (LinearMap.IsHomogeneous.baseChange_internalGrading hf S) (baseChangeEquiv G S x) :=
  (AlgHom.congr_fun (baseChangeEquiv_naturality G S H f hf) x).symm

/-- Compatibility of `baseChangeEquiv` with `SignedSym.augmentation` as an `S`-algebra
homomorphism identity. -/
theorem augmentation_comp_baseChangeEquiv (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) :
    (augmentation (G.baseChange S)).comp (baseChangeEquiv G S).toAlgHom =
      (Algebra.TensorProduct.rid R S S).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S) (augmentation G)) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply hom_ext G
    intro v
    change augmentation (G.baseChange S) (baseChangeEquiv G S (1 ⊗ₜ[R] generator G v)) =
      Algebra.TensorProduct.rid R S S (1 ⊗ₜ[R] augmentation G (generator G v))
    simp

/-- Compatibility of `baseChangeEquiv` with `SignedSym.augmentation` and scalar multiplication
in `S`. -/
@[scoped simp]
theorem augmentation_baseChangeEquiv (S : Type*) [CommRing S] [Algebra R S]
    (G : InternalGrading R V ℤ) (x : S ⊗[R] SignedSym G) :
    augmentation (G.baseChange S) (baseChangeEquiv G S x) =
      Algebra.TensorProduct.rid R S S
        (Algebra.TensorProduct.map (AlgHom.id S S) (augmentation G) x) :=
  AlgHom.congr_fun (augmentation_comp_baseChangeEquiv S G) x

end BaseChange

/-! ### Nontriviality example for flatness-free scalar extension -/

section Examples

example (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Nontrivial S] :
    ∃ G : InternalGrading R R ℤ,
      Nontrivial (SignedSym (G.baseChange S)) ∧
        baseChangeEquiv G S (1 ⊗ₜ[R] generator G 1) ≠ 0 := by
  let G : InternalGrading R R ℤ := InternalGrading.ofDecomposition (trivialGrading R R)
  refine ⟨G, inferInstance, fun h0 ↦ ?_⟩
  rw [baseChangeEquiv_tmul_generator] at h0
  let f : (S ⊗[R] R) →ₗ[S] S := (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap
  have hf : ∀ (p q : ℤ) (x y : S ⊗[R] R),
      x ∈ (G.baseChange S).piece p → y ∈ (G.baseChange S).piece q →
        f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x) := by
    intro p q x _ hx _
    by_cases hp : p = 0
    · subst hp
      simp [mul_comm]
    · have hbot : (G.baseChange S).piece p = ⊥ := by
        rw [InternalGrading.baseChange_piece, InternalGrading.ofDecomposition_piece,
          trivialGrading_eq_bot R R hp]
        exact Submodule.baseChange_bot S
      rw [hbot, Submodule.mem_bot] at hx
      simp [hx]
  have h1 := congrArg (lift (G.baseChange S) f hf) h0
  rw [lift_generator, map_zero] at h1
  have hf1 : f (1 ⊗ₜ[R] (1 : R)) = (1 : S) := by
    change TensorProduct.AlgebraTensorModule.rid R S S (1 ⊗ₜ[R] (1 : R)) = 1
    simp
  rw [hf1] at h1
  exact one_ne_zero h1

end Examples

end PaperLib.SignedSym
