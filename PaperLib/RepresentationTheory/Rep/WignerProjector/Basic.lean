module

public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
public import Mathlib.Basic.Complex.Basic

import PaperLib.RepresentationTheory.Character.GroupFourier

/-!
# Wigner Matrix-Entry Projection and Transfer Operators

General Wigner matrix-entry projection and transfer operators for finite-group representations
over a field `k` admitting a ring embedding `φ : k →+* ℂ`, together with Schur matrix-unit
orthogonality, completeness, Wigner subspaces, isotypic subrepresentations, transfer isomorphisms,
internal direct-sum decompositions, and multiplicity formulas including the left regular
representation.

## Main declarations

* `PaperLib.Representation.ofMatrixHom`, `PaperLib.Representation.complexifyMatrixRep`:
  coordinate-space linear representation attached to a matrix homomorphism
  `G →* Matrix (Fin d) (Fin d) k` and its scalar extension along `φ : k →+* ℂ`.
* `PaperLib.Representation.wignerAlgElem`, `PaperLib.Representation.wignerOp`: Wigner matrix-entry
  group-algebra elements `(|G|⁻¹ * d) • ∑ g, r g⁻¹ j i • g` and their operator realizations
  `σ.asAlgebraHom`.
* `PaperLib.Representation.wignerAlgElem_mul_wignerAlgElem`,
  `PaperLib.Representation.wignerOp_comp_wignerOp`,
  `PaperLib.Representation.sum_wignerAlgElem_diag_eq_one`,
  `PaperLib.Representation.sum_wignerOp_diag_eq_id`:
  matrix-unit orthogonality and completeness via complex Schur matrix-entry orthogonality.
* `PaperLib.Representation.apply_wignerOp`, `PaperLib.Representation.wignerSubspace`,
  `PaperLib.Representation.wignerIsotypic`, `PaperLib.Representation.wignerTransferEquiv`:
  equivariance, Wigner subspaces, isotypic subrepresentations, and transfer isomorphisms.
* `PaperLib.Representation.iSupIndep_wignerSubspace_sigma`,
  `PaperLib.Representation.iSup_wignerSubspace_sigma_eq_top`,
  `PaperLib.Representation.isInternal_wignerSubspace_sigma`,
  `PaperLib.Representation.finrank_wignerSubspace_eq`,
  `PaperLib.Representation.wignerIsotypicEquivPi`,
  `PaperLib.Representation.equivDirectSumPiOfMatrixHom`,
  `PaperLib.Representation.finrank_wignerSubspace_leftRegular`: internal direct-sum decompositions,
  equal multiplicity dimensions, isotypic multiplicity equivalences, and regular multiplicity.
-/

public section

open DirectSum Representation
open scoped BigOperators Matrix MonoidAlgebra

namespace PaperLib.Representation

/-! ### 1. Matrix Homomorphism Representations and Complexification -/

section MatrixHom

variable {k G : Type*} [CommSemiring k] [Monoid G] {d : ℕ}

/-- The `k`-linear representation of `G` on `Fin d → k` attached to a matrix homomorphism
`r : G →* Matrix (Fin d) (Fin d) k` via `Matrix.toLin'`. -/
def ofMatrixHom (r : G →* Matrix (Fin d) (Fin d) k) : Representation k G (Fin d → k) where
  toFun g := Matrix.toLin' (r g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul]; rfl

/-- Definitional expansion of `PaperLib.Representation.ofMatrixHom`. -/
theorem ofMatrixHom_def (r : G →* Matrix (Fin d) (Fin d) k) (g : G) :
    ofMatrixHom r g = Matrix.toLin' (r g) := (rfl)

/-- Pointwise evaluation of `PaperLib.Representation.ofMatrixHom`. -/
@[simp, grind =]
theorem ofMatrixHom_apply (r : G →* Matrix (Fin d) (Fin d) k) (g : G) (v : Fin d → k) :
    ofMatrixHom r g v = r g *ᵥ v := (rfl)

/-- Matrix-entry recovery formula for `PaperLib.Representation.ofMatrixHom` on standard basis
vectors. -/
theorem ofMatrixHom_single (r : G →* Matrix (Fin d) (Fin d) k) (g : G) (i j : Fin d) :
    ofMatrixHom r g (Pi.single j 1) i = r g i j := by simp

/-- Matrix representation of `PaperLib.Representation.ofMatrixHom r g` via `LinearMap.toMatrix'`. -/
@[simp]
theorem toMatrix'_ofMatrixHom (r : G →* Matrix (Fin d) (Fin d) k) (g : G) :
    LinearMap.toMatrix' (ofMatrixHom r g) = r g := by
  rw [ofMatrixHom_def, LinearMap.toMatrix'_toLin']

/-- Matrix representation of `PaperLib.Representation.ofMatrixHom r g` in
`Pi.basisFun k (Fin d)`. -/
theorem toMatrix_ofMatrixHom (r : G →* Matrix (Fin d) (Fin d) k) (g : G) :
    LinearMap.toMatrix (Pi.basisFun k (Fin d)) (Pi.basisFun k (Fin d)) (ofMatrixHom r g) =
      r g := by
  rw [LinearMap.toMatrix_eq_toMatrix', toMatrix'_ofMatrixHom]

/-- Scalar extension of a matrix homomorphism `r : G →* Matrix (Fin d) (Fin d) k` along
`φ : k →+* ℂ`. -/
def complexifyMatrixRep (φ : k →+* ℂ) (r : G →* Matrix (Fin d) (Fin d) k) :
    G →* Matrix (Fin d) (Fin d) ℂ :=
  (RingHom.mapMatrix φ).toMonoidHom.comp r

/-- Definitional expansion of `PaperLib.Representation.complexifyMatrixRep`. -/
theorem complexifyMatrixRep_def (φ : k →+* ℂ) (r : G →* Matrix (Fin d) (Fin d) k) :
    complexifyMatrixRep φ r = (RingHom.mapMatrix φ).toMonoidHom.comp r := (rfl)

/-- Entrywise evaluation of `PaperLib.Representation.complexifyMatrixRep`. -/
@[simp, grind =]
theorem complexifyMatrixRep_apply (φ : k →+* ℂ) (r : G →* Matrix (Fin d) (Fin d) k)
    (g : G) (i j : Fin d) :
    complexifyMatrixRep φ r g i j = φ (r g i j) := (rfl)

end MatrixHom

section MatrixHomField

variable {k G : Type*} [Field k] [Monoid G] {d : ℕ}

/-- Over a field `k`, the character of `PaperLib.Representation.ofMatrixHom r` equals the matrix
trace. -/
@[simp, grind =]
theorem character_ofMatrixHom (r : G →* Matrix (Fin d) (Fin d) k) (g : G) :
    (ofMatrixHom r).character g = Matrix.trace (r g) := by
  rw [Representation.character, ofMatrixHom_def, Matrix.trace_toLin'_eq]

end MatrixHomField

/-! ### 2. Wigner Group-Algebra Elements and Operators -/

section WignerDefs

variable {k G V : Type*} [Field k] [Group G] [Fintype G]

/-- The `(i, j)` Wigner matrix-entry group-algebra element attached to `r : G →* Matrix (Fin d)
(Fin d) k`, namely
`((d : k) / (Fintype.card G : k)) • ∑ g : G, MonoidAlgebra.single g (r g⁻¹ j i)`. -/
noncomputable def wignerAlgElem {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    (i j : Fin d) : k[G] :=
  ((d : k) / (Fintype.card G : k)) • ∑ g : G, MonoidAlgebra.single g (r g⁻¹ j i)

/-- Definitional expansion of `PaperLib.Representation.wignerAlgElem`. -/
theorem wignerAlgElem_def {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) :
    wignerAlgElem r i j =
      ((d : k) / (Fintype.card G : k)) • ∑ g : G, MonoidAlgebra.single g (r g⁻¹ j i) := (rfl)

/-- Group-element coefficient of `PaperLib.Representation.wignerAlgElem`. -/
@[simp, grind =]
theorem wignerAlgElem_coeff {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    (i j : Fin d) (g : G) :
    (wignerAlgElem r i j).coeff g = ((d : k) / (Fintype.card G : k)) * r g⁻¹ j i := by
  classical
  simp [wignerAlgElem_def, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

variable [AddCommMonoid V] [Module k V]

/-- The `(i, j)` Wigner projection/transfer operator `σ.asAlgebraHom (wignerAlgElem r i j)` on `V`.
-/
noncomputable def wignerOp (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) : V →ₗ[k] V :=
  σ.asAlgebraHom (wignerAlgElem r i j)

/-- Definitional expansion of `PaperLib.Representation.wignerOp`. -/
theorem wignerOp_def (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) :
    wignerOp σ r i j = σ.asAlgebraHom (wignerAlgElem r i j) := (rfl)

/-- Pointwise action of `PaperLib.Representation.wignerOp`. -/
@[simp, grind =]
theorem wignerOp_apply (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) (v : V) :
    wignerOp σ r i j v = ((d : k) / (Fintype.card G : k)) • ∑ g : G, r g⁻¹ j i • σ g v := by
  simp [wignerOp_def, wignerAlgElem_def, map_sum, Representation.asAlgebraHom_single]

end WignerDefs

/-! ### 3. Schur Matrix-Unit Orthogonality and Completeness -/

section MatrixUnitOrthogonality

private lemma charZero_of_ringHom_complex {k : Type*} [Field k] (φ : k →+* ℂ) : CharZero k :=
  ⟨fun m n h ↦ Nat.cast_injective (R := ℂ) (by simpa using congrArg φ h)⟩

private lemma mapRingHom_injective_of_field {k G : Type*} [Field k] [Monoid G] (φ : k →+* ℂ) :
    Function.Injective (MonoidAlgebra.mapRingHom G φ) := fun x y hxy ↦
  MonoidAlgebra.ext (Finsupp.ext fun g ↦ φ.injective <| by
    simpa [MonoidAlgebra.coeff_mapRingHom] using congrArg (fun z : ℂ[G] ↦ z.coeff g) hxy)

private lemma mapRingHom_wignerAlgElem {k G : Type*} [Field k] [Group G] [Fintype G]
    {d : ℕ} (φ : k →+* ℂ) (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) :
    MonoidAlgebra.mapRingHom G φ (wignerAlgElem r i j) =
      wignerAlgElem (complexifyMatrixRep φ r) i j := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  rw [MonoidAlgebra.coeff_mapRingHom, wignerAlgElem_coeff, wignerAlgElem_coeff,
    map_mul, map_div₀, map_natCast, map_natCast, complexifyMatrixRep_apply]

/-- A matrix homomorphism whose complexification along `φ : k →+* ℂ` is irreducible has positive
degree `0 < d`. -/
theorem pos_of_isIrreducible_ofMatrixHom {k G : Type*} [Field k] [Monoid G] {d : ℕ}
    {r : G →* Matrix (Fin d) (Fin d) k} {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) : 0 < d := by
  have hnt : Nontrivial (Fin d → ℂ) := hirr.nontrivial
  by_contra! hd
  have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
  subst hd0
  exact not_subsingleton (Fin 0 → ℂ) inferInstance

private lemma wignerAlgElem_mul_complex {G : Type*} [Group G] [Fintype G] {ι : Type*}
    [DecidableEq ι] {d : ι → ℕ} {R : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) ℂ}
    (hirr : ∀ α, (ofMatrixHom (R α)).IsIrreducible)
    (hpair : Pairwise fun α β ↦ IsEmpty ((ofMatrixHom (R α)).Equiv (ofMatrixHom (R β))))
    (α β : ι) (i j : Fin (d α)) (i' j' : Fin (d β)) :
    wignerAlgElem (R α) i j * wignerAlgElem (R β) i' j' =
      if h : α = β then (if h ▸ j = i' then wignerAlgElem (R α) i (h ▸ j') else 0) else 0 := by
  classical
  have hcoeff_mul : ∀ x : G,
      (wignerAlgElem (R α) i j * wignerAlgElem (R β) i' j').coeff x =
        ((d α : ℂ) / (Fintype.card G : ℂ)) * ((d β : ℂ) / (Fintype.card G : ℂ)) *
          ∑ l : Fin (d β), R β x⁻¹ j' l * ∑ g : G, R β g l i' * R α g⁻¹ j i := by
    intro x
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp]
    have hterm : ∀ g : G,
        (wignerAlgElem (R α) i j).coeff g * (wignerAlgElem (R β) i' j').coeff (g⁻¹ * x) =
          ∑ l : Fin (d β),
            ((d α : ℂ) / (Fintype.card G : ℂ)) * ((d β : ℂ) / (Fintype.card G : ℂ)) *
              (R β x⁻¹ j' l * (R β g l i' * R α g⁻¹ j i)) := fun g ↦ by
      rw [wignerAlgElem_coeff, wignerAlgElem_coeff, show (g⁻¹ * x)⁻¹ = x⁻¹ * g by group,
        map_mul, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  by_cases hαβ : α = β
  · subst hαβ; rw [dite_eq_left rfl]
    have hpos : 0 < d α := pos_of_isIrreducible_ofMatrixHom (φ := RingHom.id ℂ) (hirr α)
    have hdne : (d α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hirrα : (ofMatrixHom (R α)).IsIrreducible := hirr α
    have hschur : ∀ l : Fin (d α), ∑ g : G, R α g l i' * R α g⁻¹ j i =
        (Fintype.card G : ℂ) * (if l = i ∧ i' = j then (d α : ℂ)⁻¹ else 0) := fun l ↦ by
      have hs := TauCeti.schur_orthogonality_matrix_entry_self
        (ofMatrixHom (R α)) (Pi.basisFun ℂ (Fin (d α))) l i' j i
      simp only [toMatrix_ofMatrixHom, Module.finrank_fin_fun] at hs
      rw [← hs, ← mul_assoc, mul_inv_cancel₀ hGne, one_mul]
    by_cases hji' : j = i'
    · subst hji'; rw [ite_eq_left rfl]
      refine MonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)
      rw [hcoeff_mul x, wignerAlgElem_coeff]; simp_rw [hschur]
      rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte]; field_simp [hdne, hGne]
      · intro l _ hli; simp [hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hji']
      refine MonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)
      rw [hcoeff_mul x, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hzero : ∀ l : Fin (d α), ∑ g : G, R α g l i' * R α g⁻¹ j i = 0 := fun l ↦ by
        rw [hschur l, ite_eq_right (fun h ↦ hji' h.2.symm), mul_zero]
      simp [hzero]
  · rw [dite_eq_right hαβ]
    refine MonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)
    rw [hcoeff_mul x, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hirrα : (ofMatrixHom (R α)).IsIrreducible := hirr α
    have hirrβ : (ofMatrixHom (R β)).IsIrreducible := hirr β
    have hzero : ∀ l : Fin (d β), ∑ g : G, R β g l i' * R α g⁻¹ j i = 0 := fun l ↦ by
      simpa using TauCeti.schur_orthogonality_matrix_entry_of_isEmpty_equiv
        (ofMatrixHom (R α)) (ofMatrixHom (R β)) (hpair hαβ)
        (Pi.basisFun ℂ (Fin (d α))) (Pi.basisFun ℂ (Fin (d β))) l i' j i
    simp [hzero]

section Orthogonality

variable {k G : Type*} [Field k] [Group G] [Fintype G]

/-- **Wigner matrix-unit multiplication in `k[G]`**: for matrix representations `r α` whose
complexifications along `φ : k →+* ℂ` are irreducible and pairwise inequivalent, the Wigner
group-algebra elements satisfy matrix-unit multiplication. -/
theorem wignerAlgElem_mul_wignerAlgElem {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    (α β : ι) (i j : Fin (d α)) (i' j' : Fin (d β)) :
    wignerAlgElem (r α) i j * wignerAlgElem (r β) i' j' =
      if h : α = β then (if h ▸ j = i' then wignerAlgElem (r α) i (h ▸ j') else 0) else 0 := by
  apply mapRingHom_injective_of_field (G := G) φ
  rw [map_mul, mapRingHom_wignerAlgElem, mapRingHom_wignerAlgElem,
    wignerAlgElem_mul_complex hirr hpair α β i j i' j']
  split_ifs with hαβ
  · subst hαβ; exact (mapRingHom_wignerAlgElem φ (r α) i j').symm
  · exact (map_zero _).symm
  · exact (map_zero _).symm

/-- Single-representation matrix-unit multiplication in `k[G]`. -/
theorem wignerAlgElem_mul_wignerAlgElem_same {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (i j i' j' : Fin d) :
    wignerAlgElem r i j * wignerAlgElem r i' j' =
      if j = i' then wignerAlgElem r i j' else 0 := by
  let r' : Unit → G →* Matrix (Fin d) (Fin d) k := fun _ ↦ r
  have hirr' : ∀ α : Unit, (ofMatrixHom (complexifyMatrixRep φ (r' α))).IsIrreducible :=
    fun _ ↦ hirr
  have hpair : Pairwise fun α β : Unit ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r' α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r' β)))) :=
    fun α β h ↦ absurd (Subsingleton.elim α β) h
  simpa using wignerAlgElem_mul_wignerAlgElem r' hirr' hpair () () i j i' j'

/-- Matching-index matrix-unit multiplication in `k[G]`. -/
theorem wignerAlgElem_mul_wignerAlgElem_same_eq {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (i j j' : Fin d) :
    wignerAlgElem r i j * wignerAlgElem r j j' = wignerAlgElem r i j' := by
  rw [wignerAlgElem_mul_wignerAlgElem_same r hirr, ite_eq_left rfl]

/-- Mismatched-index annihilation in `k[G]` for a single irreducible matrix representation. -/
theorem wignerAlgElem_mul_wignerAlgElem_same_of_ne {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    {i j i' j' : Fin d} (hne : j ≠ i') :
    wignerAlgElem r i j * wignerAlgElem r i' j' = 0 := by
  rw [wignerAlgElem_mul_wignerAlgElem_same r hirr, ite_eq_right hne]

/-- Orthogonality in `k[G]` between distinct inequivalent irreducible matrix representations. -/
theorem wignerAlgElem_mul_wignerAlgElem_of_ne {ι : Type*} {d : ι → ℕ}
    (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    {α β : ι} (hne : α ≠ β) (i j : Fin (d α)) (i' j' : Fin (d β)) :
    wignerAlgElem (r α) i j * wignerAlgElem (r β) i' j' = 0 := by
  classical
  rw [wignerAlgElem_mul_wignerAlgElem r hirr hpair, dite_eq_right hne]

/-- Diagonal Wigner elements `wignerAlgElem r i i` are idempotent in `k[G]`. -/
theorem isIdempotentElem_wignerAlgElem {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i : Fin d) :
    IsIdempotentElem (wignerAlgElem r i i) :=
  wignerAlgElem_mul_wignerAlgElem_same_eq r hirr i i i

/-- **Wigner matrix-unit operator composition** on an arbitrary representation `σ`. -/
theorem wignerOp_comp_wignerOp {V : Type*} [AddCommMonoid V] [Module k V]
    (σ : Representation k G V) {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    (α β : ι) (i j : Fin (d α)) (i' j' : Fin (d β)) :
    wignerOp σ (r α) i j ∘ₗ wignerOp σ (r β) i' j' =
      if h : α = β then (if h ▸ j = i' then wignerOp σ (r α) i (h ▸ j') else 0) else 0 := by
  rw [wignerOp_def, wignerOp_def, ← Module.End.mul_eq_comp, ← map_mul,
    wignerAlgElem_mul_wignerAlgElem r hirr hpair]
  split_ifs <;> simp [wignerOp_def]

/-- Single-representation Wigner operator composition. -/
theorem wignerOp_comp_wignerOp_same {V : Type*} [AddCommMonoid V] [Module k V]
    (σ : Representation k G V) {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (i j i' j' : Fin d) :
    wignerOp σ r i j ∘ₗ wignerOp σ r i' j' = if j = i' then wignerOp σ r i j' else 0 := by
  rw [wignerOp_def, wignerOp_def, ← Module.End.mul_eq_comp, ← map_mul,
    wignerAlgElem_mul_wignerAlgElem_same r hirr]
  split_ifs <;> simp [wignerOp_def]

/-- Matching-index Wigner operator composition `wignerOp σ r i j ∘ₗ wignerOp σ r j j'`. -/
theorem wignerOp_comp_wignerOp_same_eq {V : Type*} [AddCommMonoid V] [Module k V]
    (σ : Representation k G V) {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (i j j' : Fin d) :
    wignerOp σ r i j ∘ₗ wignerOp σ r j j' = wignerOp σ r i j' := by
  rw [wignerOp_comp_wignerOp_same σ r hirr, ite_eq_left rfl]

/-- Mismatched-index Wigner operator annihilation for a single irreducible matrix rep. -/
theorem wignerOp_comp_wignerOp_same_of_ne {V : Type*} [AddCommMonoid V] [Module k V]
    (σ : Representation k G V) {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    {i j i' j' : Fin d} (hne : j ≠ i') :
    wignerOp σ r i j ∘ₗ wignerOp σ r i' j' = 0 := by
  rw [wignerOp_comp_wignerOp_same σ r hirr, ite_eq_right hne]

/-- Orthogonality of Wigner operators from distinct inequivalent irreducible matrix reps. -/
theorem wignerOp_comp_wignerOp_of_ne {V : Type*} [AddCommMonoid V] [Module k V]
    (σ : Representation k G V) {ι : Type*} {d : ι → ℕ}
    (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    {α β : ι} (hne : α ≠ β) (i j : Fin (d α)) (i' j' : Fin (d β)) :
    wignerOp σ (r α) i j ∘ₗ wignerOp σ (r β) i' j' = 0 := by
  classical
  rw [wignerOp_comp_wignerOp σ r hirr hpair, dite_eq_right hne]

/-- Diagonal Wigner operators `wignerOp σ r i i` are idempotent linear endomorphisms. -/
theorem isIdempotentElem_wignerOp {V : Type*} [AddCommMonoid V] [Module k V]
    (σ : Representation k G V) {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i : Fin d) :
    IsIdempotentElem (wignerOp σ r i i) :=
  wignerOp_comp_wignerOp_same_eq σ r hirr i i i

private lemma sum_wignerAlgElem_diag_eq_primitiveCentralIdempotent {d : ℕ}
    (R : G →* Matrix (Fin d) (Fin d) ℂ) [hirr : (ofMatrixHom R).IsIrreducible]
    [Invertible (Nat.card G : ℂ)] :
    ∑ i : Fin d, wignerAlgElem R i i =
      TauCeti.Representation.primitiveCentralIdempotent (ofMatrixHom R) := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    TauCeti.Representation.primitiveCentralIdempotent_coeff, character_ofMatrixHom,
    character_ofMatrixHom, map_one, Matrix.trace_one, Fintype.card_fin, Nat.card_eq_fintype_card]
  have htr : ∑ i : Fin d, R g⁻¹ i i = Matrix.trace (R g⁻¹) := rfl
  simp only [wignerAlgElem_coeff, ← Finset.mul_sum, htr]
  ring

/-- **Completeness of Wigner diagonal projectors in `k[G]`**: when a finite family of matrix
representations complexifies along `φ : k →+* ℂ` to pairwise inequivalent irreducibles whose
squared degrees sum to `|G|`, the diagonal Wigner elements sum to `1 : k[G]`. -/
theorem sum_wignerAlgElem_diag_eq_one {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) :
    ∑ α : ι, ∑ i : Fin (d α), wignerAlgElem (r α) i i = 1 := by
  classical
  let R : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) ℂ := fun α ↦ complexifyMatrixRep φ (r α)
  let hneNat : NeZero (Nat.card G : ℂ) :=
    ⟨by rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  let hinv : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨d', ρ', hirr', hpair', hsum'⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  have hmatch : ∀ α : ι, ∃ C : ConjClasses G, Nonempty ((ofMatrixHom (R α)).Equiv (ρ' C)) :=
    fun α ↦ by
      have : (ofMatrixHom (R α)).IsIrreducible := hirr α
      exact TauCeti.ClassFunction.exists_nonempty_equiv ρ' hpair' rfl (ofMatrixHom (R α))
  choose f hf using hmatch
  have hf_inj : Function.Injective f := fun α β hab ↦ by
    by_contra hne
    exact (hpair hne).elim ((hf α).some.trans ((hab ▸ (hf β).some).symm))
  have hd_eq : ∀ α : ι, d α = d' (f α) := fun α ↦ by
    simpa [Module.finrank_fin_fun] using (hf α).some.toLinearEquiv.finrank_eq
  have hsum_d' : ∑ C : ConjClasses G, d' C ^ 2 = Fintype.card G := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hsum'
    exact hsum'
  have hpos_d' : ∀ C : ConjClasses G, 0 < d' C ^ 2 := fun C ↦ by
    have hnt : Nontrivial (Fin (d' C) → ℂ) := (hirr' C).nontrivial
    have hdpos : 0 < d' C := by
      by_contra! hle
      have h0 : d' C = 0 := Nat.eq_zero_of_le_zero hle
      rw [h0] at hnt
      exact not_subsingleton (Fin 0 → ℂ) inferInstance
    exact sq_pos_of_pos hdpos
  have hf_surj : Function.Surjective f := fun C ↦ by
    by_contra hnot
    have hmem : C ∉ Finset.univ.image f := fun h ↦
      let ⟨α, _, hα⟩ := Finset.mem_image.mp h
      hnot ⟨α, hα⟩
    have hlt : ∑ D ∈ Finset.univ.image f, d' D ^ 2 < ∑ D : ConjClasses G, d' D ^ 2 :=
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ C) hmem
        (hpos_d' C) fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_image (fun α _ β _ h ↦ hf_inj h)] at hlt
    have heq : ∑ α : ι, d' (f α) ^ 2 = ∑ D : ConjClasses G, d' D ^ 2 := by
      rw [hsum_d', ← hsum]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [hd_eq α]
    exact hlt.ne heq
  have hcard : Nat.card ι = Nat.card (ConjClasses G) :=
    Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  apply mapRingHom_injective_of_field (G := G) φ
  rw [map_sum, map_one]
  simp_rw [map_sum, mapRingHom_wignerAlgElem]
  have hidem : ∀ α : ι,
      ∑ i : Fin (d α), wignerAlgElem (R α) i i =
        TauCeti.Representation.primitiveCentralIdempotent (ofMatrixHom (R α)) := fun α ↦ by
    have : (ofMatrixHom (R α)).IsIrreducible := hirr α
    exact sum_wignerAlgElem_diag_eq_primitiveCentralIdempotent (R α)
  rw [Finset.sum_congr rfl fun α _ ↦ hidem α]
  exact TauCeti.Representation.sum_primitiveCentralIdempotent
    (fun α ↦ ofMatrixHom (R α)) hpair hcard

/-- **Completeness of Wigner diagonal projectors as operators**: under the hypotheses of
`PaperLib.Representation.sum_wignerAlgElem_diag_eq_one`, the diagonal Wigner operators on any
representation `σ` sum to `LinearMap.id`. -/
theorem sum_wignerOp_diag_eq_id {V : Type*} [AddCommMonoid V] [Module k V]
    (σ : Representation k G V) {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) :
    ∑ α : ι, ∑ i : Fin (d α), wignerOp σ (r α) i i = LinearMap.id := by
  simp_rw [wignerOp_def, ← map_sum]
  rw [sum_wignerAlgElem_diag_eq_one r hirr hpair hsum, map_one]
  rfl

end Orthogonality

end MatrixUnitOrthogonality

/-! ### 4. Isotypic Decomposition, Transfer Isomorphisms, and Multiplicity -/

section EquivarianceAndSubspaces

variable {k G V : Type*} [Field k] [Group G] [Fintype G]

/-- Left multiplication of `wignerAlgElem r i j` by `MonoidAlgebra.single g 1` transforms the row
index via `r g`. -/
theorem single_one_mul_wignerAlgElem {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    (g : G) (i j : Fin d) :
    MonoidAlgebra.single g (1 : k) * wignerAlgElem r i j =
      ∑ l : Fin d, r g l i • wignerAlgElem r l j := by
  refine MonoidAlgebra.ext (Finsupp.ext fun s ↦ ?_)
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hlhs : (MonoidAlgebra.single g (1 : k) * wignerAlgElem r i j).coeff s =
      ((d : k) / (Fintype.card G : k)) * r (s⁻¹ * g) j i := by
    classical
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp,
      Finset.sum_eq_single g]
    · simp [wignerAlgElem_coeff, mul_inv_rev]
    · intro h _ hhg; simp [hhg]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  rw [hlhs, map_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, wignerAlgElem_coeff]
  ring

/-- Right multiplication of `wignerAlgElem r i j` by `MonoidAlgebra.single g 1` transforms the
column index via `r g`. -/
theorem wignerAlgElem_mul_single_one {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    (g : G) (i j : Fin d) :
    wignerAlgElem r i j * MonoidAlgebra.single g (1 : k) =
      ∑ l : Fin d, r g j l • wignerAlgElem r i l := by
  refine MonoidAlgebra.ext (Finsupp.ext fun s ↦ ?_)
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hlhs : (wignerAlgElem r i j * MonoidAlgebra.single g (1 : k)).coeff s =
      ((d : k) / (Fintype.card G : k)) * r (g * s⁻¹) j i := by
    classical
    rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ fun _ ↦ by simp,
      Finset.sum_eq_single g]
    · simp [wignerAlgElem_coeff, mul_inv_rev]
    · intro h _ hhg; simp [hhg]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  rw [hlhs, map_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, wignerAlgElem_coeff]
  ring

variable [AddCommMonoid V] [Module k V]

/-- **Left equivariance formula for Wigner operators**:
`σ g (wignerOp σ r i j v) = ∑ l, r g l i • wignerOp σ r l j v`. -/
theorem apply_wignerOp (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) (g : G) (v : V) :
    σ g (wignerOp σ r i j v) = ∑ l : Fin d, r g l i • wignerOp σ r l j v := by
  calc σ g (wignerOp σ r i j v)
      = (σ.asAlgebraHom (MonoidAlgebra.single g 1) * σ.asAlgebraHom (wignerAlgElem r i j)) v := by
          rw [Representation.asAlgebraHom_single_one, wignerOp_def, mul_apply_eq_comp]
    _ = σ.asAlgebraHom (MonoidAlgebra.single g 1 * wignerAlgElem r i j) v := by rw [← map_mul]
    _ = ∑ l : Fin d, r g l i • wignerOp σ r l j v := by
          rw [single_one_mul_wignerAlgElem, map_sum]
          simp [wignerOp_def]

/-- **Right equivariance formula for Wigner operators**:
`wignerOp σ r i j (σ g v) = ∑ l, r g j l • wignerOp σ r i l v`. -/
theorem wignerOp_apply_rep (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) (g : G) (v : V) :
    wignerOp σ r i j (σ g v) = ∑ l : Fin d, r g j l • wignerOp σ r i l v := by
  calc wignerOp σ r i j (σ g v)
      = (σ.asAlgebraHom (wignerAlgElem r i j) * σ.asAlgebraHom (MonoidAlgebra.single g 1)) v := by
          rw [Representation.asAlgebraHom_single_one, wignerOp_def, mul_apply_eq_comp]
    _ = σ.asAlgebraHom (wignerAlgElem r i j * MonoidAlgebra.single g 1) v := by rw [← map_mul]
    _ = ∑ l : Fin d, r g j l • wignerOp σ r i l v := by
          rw [wignerAlgElem_mul_single_one, map_sum]
          simp [wignerOp_def]

/-- The `i`-th Wigner subspace `LinearMap.range (wignerOp σ r i i)` inside `V`. -/
noncomputable def wignerSubspace (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i : Fin d) : Submodule k V :=
  LinearMap.range (wignerOp σ r i i)

/-- Definitional expansion of `PaperLib.Representation.wignerSubspace`. -/
theorem wignerSubspace_def (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i : Fin d) :
    wignerSubspace σ r i = LinearMap.range (wignerOp σ r i i) := (rfl)

/-- Membership in `PaperLib.Representation.wignerSubspace` is fixedness under `wignerOp σ r i i`. -/
theorem mem_wignerSubspace_iff (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (i : Fin d) {v : V} :
    v ∈ wignerSubspace σ r i ↔ wignerOp σ r i i v = v :=
  LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem_wignerOp σ r hirr i)

/-- Every value `wignerOp σ r i j v` lies in `wignerSubspace σ r i`. -/
theorem wignerOp_mem_wignerSubspace (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (i j : Fin d) (v : V) :
    wignerOp σ r i j v ∈ wignerSubspace σ r i := by
  rw [mem_wignerSubspace_iff σ r hirr, ← LinearMap.comp_apply,
    wignerOp_comp_wignerOp_same_eq σ r hirr i i j]

/-- For a single irreducible matrix representation, `wignerOp σ r i j` vanishes on
`wignerSubspace σ r j'` whenever `j ≠ j'`. -/
theorem wignerOp_apply_eq_zero_of_mem_wignerSubspace (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    {i j j' : Fin d} (hne : j ≠ j') {v : V} (hv : v ∈ wignerSubspace σ r j') :
    wignerOp σ r i j v = 0 := by
  rw [← (mem_wignerSubspace_iff σ r hirr j').mp hv, ← LinearMap.comp_apply,
    wignerOp_comp_wignerOp_same_of_ne σ r hirr hne, LinearMap.zero_apply]

/-- For pairwise inequivalent irreducible matrix representations, `wignerOp σ (r α) i j` vanishes
on `wignerSubspace σ (r β) j'` whenever `⟨α, j⟩ ≠ ⟨β, j'⟩`. -/
theorem wignerOp_apply_eq_zero_of_mem_wignerSubspace_ne (σ : Representation k G V) {ι : Type*}
    {d : ι → ℕ} (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    {α β : ι} {i j : Fin (d α)} {j' : Fin (d β)}
    (hne : (⟨α, j⟩ : Σ γ, Fin (d γ)) ≠ ⟨β, j'⟩) {v : V} (hv : v ∈ wignerSubspace σ (r β) j') :
    wignerOp σ (r α) i j v = 0 := by
  rw [← (mem_wignerSubspace_iff σ (r β) (hirr β) j').mp hv, ← LinearMap.comp_apply]
  by_cases hαβ : α = β
  · subst hαβ
    have hjj' : j ≠ j' := fun h ↦ hne (by subst h; rfl)
    rw [wignerOp_comp_wignerOp_same_of_ne σ (r α) (hirr α) hjj', LinearMap.zero_apply]
  · rw [wignerOp_comp_wignerOp_of_ne σ r hirr hpair hαβ, LinearMap.zero_apply]

/-- The `r`-isotypic subrepresentation `⨆ i, wignerSubspace σ r i` of `σ`. -/
noncomputable def wignerIsotypic (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) :
    Subrepresentation σ where
  toSubmodule := ⨆ i : Fin d, wignerSubspace σ r i
  apply_mem_toSubmodule g v hv := by
    refine Submodule.iSup_induction (fun i : Fin d ↦ wignerSubspace σ r i)
      (motive := fun x ↦ σ g x ∈ ⨆ m : Fin d, wignerSubspace σ r m) hv
      (fun i x hx ↦ ?_) (by simp)
      (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    rw [← (mem_wignerSubspace_iff σ r hirr i).mp hx, apply_wignerOp]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ <|
      Submodule.mem_iSup_of_mem l (wignerOp_mem_wignerSubspace σ r hirr l i x)

/-- Underlying submodule of `PaperLib.Representation.wignerIsotypic`. -/
@[simp]
theorem toSubmodule_wignerIsotypic (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) :
    (wignerIsotypic σ r hirr).toSubmodule = ⨆ i : Fin d, wignerSubspace σ r i := (rfl)

/-- Every Wigner subspace `wignerSubspace σ r i` is contained in `wignerIsotypic σ r hirr`. -/
theorem wignerSubspace_le_wignerIsotypic (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i : Fin d) :
    wignerSubspace σ r i ≤ (wignerIsotypic σ r hirr).toSubmodule :=
  le_iSup (fun j : Fin d ↦ wignerSubspace σ r j) i

/-- The sum `∑ i : Fin d, wignerOp σ r i i` acts as the identity on `wignerIsotypic σ r hirr`. -/
theorem sum_wignerOp_diag_eq_self_of_mem_wignerIsotypic (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    {v : V} (hv : v ∈ wignerIsotypic σ r hirr) :
    ∑ i : Fin d, wignerOp σ r i i v = v := by
  have hv' : v ∈ ⨆ i : Fin d, wignerSubspace σ r i := hv
  refine Submodule.iSup_induction (fun i : Fin d ↦ wignerSubspace σ r i)
    (motive := fun x ↦ ∑ i : Fin d, wignerOp σ r i i x = x) hv'
    (fun j x hx ↦ ?_) (by simp) (fun _ _ hx hy ↦ by
      simp only [map_add, Finset.sum_add_distrib, hx, hy])
  rw [Finset.sum_eq_single j]
  · exact (mem_wignerSubspace_iff σ r hirr j).mp hx
  · intro i _ hij; exact wignerOp_apply_eq_zero_of_mem_wignerSubspace σ r hirr hij hx
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Wigner transfer isomorphism**: `wignerOp σ r i j` restricts to a `k`-linear isomorphism
`wignerSubspace σ r j ≃ₗ[k] wignerSubspace σ r i` with inverse `wignerOp σ r j i`. -/
noncomputable def wignerTransferEquiv (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d) :
    wignerSubspace σ r j ≃ₗ[k] wignerSubspace σ r i where
  toFun x := ⟨wignerOp σ r i j x.1, wignerOp_mem_wignerSubspace σ r hirr i j x.1⟩
  invFun y := ⟨wignerOp σ r j i y.1, wignerOp_mem_wignerSubspace σ r hirr j i y.1⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [← LinearMap.comp_apply, wignerOp_comp_wignerOp_same_eq σ r hirr j i j]
    exact (mem_wignerSubspace_iff σ r hirr j).mp x.2
  right_inv y := Subtype.ext <| by
    dsimp only
    rw [← LinearMap.comp_apply, wignerOp_comp_wignerOp_same_eq σ r hirr i j i]
    exact (mem_wignerSubspace_iff σ r hirr i).mp y.2

/-- Definitional expansion of `PaperLib.Representation.wignerTransferEquiv`. -/
theorem wignerTransferEquiv_def (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d)
    (x : wignerSubspace σ r j) :
    (wignerTransferEquiv σ r hirr i j x : V) = wignerOp σ r i j x.1 := (rfl)

/-- Forward evaluation of `PaperLib.Representation.wignerTransferEquiv`. -/
@[simp, grind =]
theorem coe_wignerTransferEquiv_apply (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d)
    (x : wignerSubspace σ r j) :
    (wignerTransferEquiv σ r hirr i j x : V) = wignerOp σ r i j x.1 := (rfl)

/-- Inverse evaluation of `PaperLib.Representation.wignerTransferEquiv`. -/
@[grind =]
theorem coe_wignerTransferEquiv_symm_apply (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d)
    (y : wignerSubspace σ r i) :
    ((wignerTransferEquiv σ r hirr i j).symm y : V) = wignerOp σ r j i y.1 := (rfl)

/-- Diagonal `wignerTransferEquiv` is the identity equivalence. -/
@[simp]
theorem wignerTransferEquiv_refl (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i : Fin d) :
    wignerTransferEquiv σ r hirr i i = LinearEquiv.refl k (wignerSubspace σ r i) := by
  ext x; exact (mem_wignerSubspace_iff σ r hirr i).mp x.2

/-- Inversion reverses the indices of `PaperLib.Representation.wignerTransferEquiv`. -/
@[simp]
theorem wignerTransferEquiv_symm (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d) :
    (wignerTransferEquiv σ r hirr i j).symm = wignerTransferEquiv σ r hirr j i := by
  ext x; rfl

/-- Composition of `PaperLib.Representation.wignerTransferEquiv` obeys matrix-unit index
contraction. -/
theorem wignerTransferEquiv_trans (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i l j : Fin d) :
    (wignerTransferEquiv σ r hirr l j).trans (wignerTransferEquiv σ r hirr i l) =
      wignerTransferEquiv σ r hirr i j := by
  ext x; change wignerOp σ r i l (wignerOp σ r l j x.1) = wignerOp σ r i j x.1
  rw [← LinearMap.comp_apply, wignerOp_comp_wignerOp_same_eq σ r hirr i l j]

end EquivarianceAndSubspaces

section DirectSumAndMultiplicity

variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]

section MultiRepDirectSum

variable (σ : Representation k G V) {ι : Type*} {d : ι → ℕ}
  (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
  (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
  (hpair : Pairwise fun α β ↦
    IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
      (ofMatrixHom (complexifyMatrixRep φ (r β)))))

include hirr hpair in
/-- **Independence of all Wigner subspaces**: for pairwise inequivalent irreducible matrix
representations `r α`, the family `(α, i) ↦ wignerSubspace σ (r α) i` is `iSupIndep`. -/
theorem iSupIndep_wignerSubspace_sigma :
    iSupIndep (fun p : Σ α, Fin (d α) ↦ wignerSubspace σ (r p.1) p.2) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum p hp
  have h0 : wignerOp σ (r p.1) p.2 p.2 (∑ q ∈ s, f q) = 0 := by rw [hsum, map_zero]
  rw [map_sum, Finset.sum_eq_single p] at h0
  · exact ((mem_wignerSubspace_iff σ (r p.1) (hirr p.1) p.2).mp (hf p hp)).symm.trans h0
  · intro q hqs hqp
    exact wignerOp_apply_eq_zero_of_mem_wignerSubspace_ne σ r hirr hpair hqp.symm (hf q hqs)
  · intro hnp; exact absurd hp hnp

include hirr hpair in
/-- Independence of the Wigner isotypic components `α ↦ (wignerIsotypic σ (r α) (hirr α))`. -/
theorem iSupIndep_wignerIsotypic :
    iSupIndep (fun α : ι ↦ (wignerIsotypic σ (r α) (hirr α)).toSubmodule) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum α hα
  have h0 : ∑ i : Fin (d α), wignerOp σ (r α) i i (∑ β ∈ s, f β) = 0 := by rw [hsum]; simp
  have hfix := sum_wignerOp_diag_eq_self_of_mem_wignerIsotypic σ (r α) (hirr α) (hf α hα)
  have hkill : ∀ β ∈ s, β ≠ α → ∑ i : Fin (d α), wignerOp σ (r α) i i (f β) = 0 :=
    fun β hβs hβα ↦ Finset.sum_eq_zero fun i _ ↦ by
      have hmem : f β ∈ ⨆ j : Fin (d β), wignerSubspace σ (r β) j := hf β hβs
      refine Submodule.iSup_induction (fun j : Fin (d β) ↦ wignerSubspace σ (r β) j)
        (motive := fun x ↦ wignerOp σ (r α) i i x = 0) hmem
        (fun j x hx ↦ ?_) (map_zero _) (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      exact wignerOp_apply_eq_zero_of_mem_wignerSubspace_ne σ r hirr hpair
        (fun heq ↦ hβα (congrArg Sigma.fst heq).symm) hx
  simp_rw [map_sum] at h0
  rw [Finset.sum_comm, Finset.sum_eq_single α] at h0
  · exact hfix.symm.trans h0
  · intro β hβs hβα; exact hkill β hβs hβα
  · intro hna; exact absurd hα hna

include hirr hpair in
/-- **Spanning of all Wigner subspaces**: under completeness (`∑ α, d α ^ 2 = |G|`), the Wigner
subspaces span `V`. -/
theorem iSup_wignerSubspace_sigma_eq_top [Fintype ι] (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) :
    ⨆ p : Σ α, Fin (d α), wignerSubspace σ (r p.1) p.2 = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hid := congrArg (fun L : V →ₗ[k] V ↦ L v) (sum_wignerOp_diag_eq_id σ r hirr hpair hsum)
  simp only [LinearMap.sum_apply, LinearMap.id_apply] at hid
  rw [← hid]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem ⟨α, i⟩ (wignerOp_mem_wignerSubspace σ (r α) (hirr α) i i v)

include hirr hpair in
/-- **Spanning of Wigner isotypic components**: under completeness, the isotypic components span
`V`. -/
theorem iSup_wignerIsotypic_eq_top [Fintype ι] (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) :
    ⨆ α : ι, (wignerIsotypic σ (r α) (hirr α)).toSubmodule = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have htop := iSup_wignerSubspace_sigma_eq_top σ r hirr hpair hsum
  have hv : v ∈ ⨆ p : Σ α, Fin (d α), wignerSubspace σ (r p.1) p.2 := by rw [htop]; trivial
  refine Submodule.iSup_induction (fun p : Σ α, Fin (d α) ↦ wignerSubspace σ (r p.1) p.2)
    (motive := fun x ↦ x ∈ ⨆ α : ι, (wignerIsotypic σ (r α) (hirr α)).toSubmodule) hv
    (fun p x hx ↦ ?_) (Submodule.zero_mem _) (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  exact Submodule.mem_iSup_of_mem p.1
    (wignerSubspace_le_wignerIsotypic σ (r p.1) (hirr p.1) p.2 hx)

include hirr hpair in
/-- **Internal direct sum decomposition into Wigner subspaces** under completeness. -/
theorem isInternal_wignerSubspace_sigma [Fintype ι] [DecidableEq ι]
    (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) :
    DirectSum.IsInternal (fun p : Σ α, Fin (d α) ↦ wignerSubspace σ (r p.1) p.2) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_wignerSubspace_sigma σ r hirr hpair)
    (iSup_wignerSubspace_sigma_eq_top σ r hirr hpair hsum)

include hirr hpair in
/-- **Internal direct sum decomposition into Wigner isotypic components** under completeness. -/
theorem isInternal_wignerIsotypic [Fintype ι] [DecidableEq ι]
    (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) :
    DirectSum.IsInternal (fun α : ι ↦ (wignerIsotypic σ (r α) (hirr α)).toSubmodule) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_wignerIsotypic σ r hirr hpair)
    (iSup_wignerIsotypic_eq_top σ r hirr hpair hsum)

end MultiRepDirectSum

/-- Independence of the Wigner subspaces `i ↦ wignerSubspace σ r i` for a single irreducible
matrix representation. -/
theorem iSupIndep_wignerSubspace (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) :
    iSupIndep (fun i : Fin d ↦ wignerSubspace σ r i) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum i hi
  have h0 : wignerOp σ r i i (∑ j ∈ s, f j) = 0 := by rw [hsum, map_zero]
  rw [map_sum, Finset.sum_eq_single i] at h0
  · exact ((mem_wignerSubspace_iff σ r hirr i).mp (hf i hi)).symm.trans h0
  · intro j hjs hji
    exact wignerOp_apply_eq_zero_of_mem_wignerSubspace σ r hirr hji.symm (hf j hjs)
  · intro hni; exact absurd hi hni

/-- All Wigner subspaces `wignerSubspace σ r i` of a given irreducible matrix representation have
equal dimension. -/
theorem finrank_wignerSubspace_eq (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d) :
    Module.finrank k (wignerSubspace σ r i) = Module.finrank k (wignerSubspace σ r j) :=
  (wignerTransferEquiv σ r hirr j i).finrank_eq

/-- **Explicit equivariant isomorphism of `wignerIsotypic σ r hirr` with `μ` copies of
`ofMatrixHom r`**, where `μ = Module.finrank k (wignerSubspace σ r i₀)`. -/
noncomputable def wignerIsotypicEquivPi (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    [FiniteDimensional k V] (i₀ : Fin d) :
    (wignerIsotypic σ r hirr).toRepresentation.Equiv
      (Representation.pi fun _ : Fin (Module.finrank k (wignerSubspace σ r i₀)) ↦
        ofMatrixHom r) := by
  let μ := Module.finrank k (wignerSubspace σ r i₀)
  let b := Module.finBasis k (wignerSubspace σ r i₀)
  let hmem (y : (wignerIsotypic σ r hirr).toSubmodule) (i : Fin d) :=
    wignerOp_mem_wignerSubspace σ r hirr i₀ i y.1
  let fwd : (wignerIsotypic σ r hirr).toSubmodule →ₗ[k] (Fin μ → Fin d → k) :=
    { toFun := fun y m i ↦ b.repr ⟨wignerOp σ r i₀ i y.1, hmem y i⟩ m
      map_add' := fun y₁ y₂ ↦ by
        ext m i
        have hadd : (⟨wignerOp σ r i₀ i (y₁ + y₂).1, hmem (y₁ + y₂) i⟩ : wignerSubspace σ r i₀) =
            ⟨wignerOp σ r i₀ i y₁.1, hmem y₁ i⟩ + ⟨wignerOp σ r i₀ i y₂.1, hmem y₂ i⟩ :=
          Subtype.ext (map_add _ y₁.1 y₂.1)
        simp only [hadd, map_add, Finsupp.add_apply]; rfl
      map_smul' := fun c y ↦ by
        ext m i
        have hsmul : (⟨wignerOp σ r i₀ i (c • y).1, hmem (c • y) i⟩ : wignerSubspace σ r i₀) =
            c • ⟨wignerOp σ r i₀ i y.1, hmem y i⟩ := Subtype.ext (map_smul _ c y.1)
        simp only [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]; rfl }
  let bwd : (Fin μ → Fin d → k) →ₗ[k] (wignerIsotypic σ r hirr).toSubmodule :=
    { toFun := fun x ↦ ⟨∑ m : Fin μ, ∑ i : Fin d, x m i • wignerOp σ r i i₀ (b m).1,
        Submodule.sum_mem _ fun m _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ <|
          wignerSubspace_le_wignerIsotypic σ r hirr i
            (wignerOp_mem_wignerSubspace σ r hirr i i₀ (b m).1)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ← smul_smul, RingHom.id_apply,
          Finset.smul_sum] }
  have hleft : ∀ y : (wignerIsotypic σ r hirr).toSubmodule, bwd (fwd y) = y := fun y ↦ by
    apply Subtype.ext
    change (∑ m : Fin μ, ∑ i : Fin d,
      b.repr ⟨wignerOp σ r i₀ i y.1, hmem y i⟩ m • wignerOp σ r i i₀ (b m).1) = y.1
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin d, (∑ m : Fin μ,
        b.repr ⟨wignerOp σ r i₀ i y.1, hmem y i⟩ m • wignerOp σ r i i₀ (b m).1) =
        wignerOp σ r i i y.1 := fun i ↦ by
      have hrep : (∑ m : Fin μ, b.repr ⟨wignerOp σ r i₀ i y.1, hmem y i⟩ m • (b m : V)) =
          wignerOp σ r i₀ i y.1 := by
        have h := congrArg Subtype.val (b.sum_repr ⟨wignerOp σ r i₀ i y.1, hmem y i⟩)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h; exact h
      have hl : (∑ m : Fin μ, b.repr ⟨wignerOp σ r i₀ i y.1, hmem y i⟩ m •
            wignerOp σ r i i₀ (b m).1) = wignerOp σ r i i₀
            (∑ m : Fin μ, b.repr ⟨wignerOp σ r i₀ i y.1, hmem y i⟩ m • (b m : V)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_smul]
      rw [hl, hrep]
      exact LinearMap.congr_fun (wignerOp_comp_wignerOp_same_eq σ r hirr i i₀ i) y.1
    simp_rw [hinner]
    exact sum_wignerOp_diag_eq_self_of_mem_wignerIsotypic σ r hirr y.2
  have hright : ∀ x : Fin μ → Fin d → k, fwd (bwd x) = x := fun x ↦ by
    ext m₀ i'
    change b.repr ⟨wignerOp σ r i₀ i' (∑ m : Fin μ, ∑ i : Fin d,
        x m i • wignerOp σ r i i₀ (b m).1), _⟩ m₀ = x m₀ i'
    have hcomp : wignerOp σ r i₀ i' (∑ m : Fin μ, ∑ i : Fin d,
          x m i • wignerOp σ r i i₀ (b m).1) = ∑ m : Fin μ, x m i' • (b m : V) := by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single i']
      · rw [← LinearMap.comp_apply, wignerOp_comp_wignerOp_same_eq σ r hirr,
          (mem_wignerSubspace_iff σ r hirr i₀).mp (b m).2]
      · intro i _ hii'
        rw [← LinearMap.comp_apply, wignerOp_comp_wignerOp_same_of_ne σ r hirr hii'.symm,
          LinearMap.zero_apply, smul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i') hi'
    have hsub : (⟨wignerOp σ r i₀ i' (∑ m : Fin μ, ∑ i : Fin d,
        x m i • wignerOp σ r i i₀ (b m).1),
        wignerOp_mem_wignerSubspace σ r hirr i₀ i' _⟩ : wignerSubspace σ r i₀) =
        ∑ m : Fin μ, x m i' • b m := Subtype.ext <| by
      simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hcomp
    rw [hsub, map_sum]; simp [Finsupp.single_apply]
  let e : (wignerIsotypic σ r hirr).toSubmodule ≃ₗ[k] (Fin μ → Fin d → k) :=
    LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)
  refine (Representation.Equiv.mk e.symm (fun g ↦ LinearMap.ext fun x ↦ Subtype.ext ?_)).symm
  have hlhs : σ g (bwd x).1 =
      ∑ m : Fin μ, ∑ i : Fin d, x m i • ∑ l : Fin d, r g l i • wignerOp σ r l i₀ (b m).1 := by
    change σ g (∑ m : Fin μ, ∑ i : Fin d, x m i • wignerOp σ r i i₀ (b m).1) = _
    simp only [map_sum, map_smul, apply_wignerOp]
  have hrhs : (bwd ((Representation.pi fun _ : Fin μ ↦ ofMatrixHom r) g x)).1 =
      ∑ m : Fin μ, ∑ l : Fin d, (∑ i : Fin d, r g l i * x m i) • wignerOp σ r l i₀ (b m).1 := by
    simp [bwd, Matrix.mulVec, dotProduct]
  change (bwd ((Representation.pi fun _ : Fin μ ↦ ofMatrixHom r) g x)).1 = σ g (bwd x).1
  rw [hlhs, hrhs]
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Dimension formula for `wignerIsotypic`: `Module.finrank k (wignerIsotypic σ r hirr)` equals
`d * Module.finrank k (wignerSubspace σ r i₀)`. -/
theorem finrank_wignerIsotypic_eq (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    [FiniteDimensional k V] (i₀ : Fin d) :
    Module.finrank k (wignerIsotypic σ r hirr).toSubmodule =
      d * Module.finrank k (wignerSubspace σ r i₀) := by
  rw [(wignerIsotypicEquivPi σ r hirr i₀).toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi_fintype, mul_comm]

/-- **Complete isotypic decomposition as an equivariant isomorphism** onto a direct sum of
multiplicity powers of the irreducible matrix representations `ofMatrixHom (r α)`. -/
noncomputable def equivDirectSumPiOfMatrixHom (σ : Representation k G V) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ι → ℕ} (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k)
    {φ : k →+* ℂ} (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) [FiniteDimensional k V] :
    σ.Equiv (Representation.directSum fun α : ι ↦
      Representation.pi fun _ : Fin (Module.finrank k (wignerSubspace σ (r α)
        ⟨0, pos_of_isIrreducible_ofMatrixHom (hirr α)⟩)) ↦ ofMatrixHom (r α)) := by
  let hInt := isInternal_wignerIsotypic σ r hirr hpair hsum
  let eLin : (⨁ α : ι, (wignerIsotypic σ (r α) (hirr α)).toSubmodule) ≃ₗ[k] V :=
    LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun α : ι ↦ (wignerIsotypic σ (r α) (hirr α)).toSubmodule) hInt
  let eSum : (Representation.directSum fun α : ι ↦
      (wignerIsotypic σ (r α) (hirr α)).toRepresentation).Equiv σ :=
    Representation.Equiv.mk eLin fun g ↦
      DirectSum.linearMap_ext k fun α ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eLin, Representation.directSum_apply,
          DirectSum.lmap_lof, LinearEquiv.ofBijective_apply, DirectSum.coeLinearMap,
          DirectSum.toModule_lof]
        rfl
  let eIso := fun α : ι ↦ wignerIsotypicEquivPi σ (r α) (hirr α)
    ⟨0, pos_of_isIrreducible_ofMatrixHom (hirr α)⟩
  let M : ι → Type _ := fun α ↦ Fin (Module.finrank k (wignerSubspace σ (r α)
    ⟨0, pos_of_isIrreducible_ofMatrixHom (hirr α)⟩)) → Fin (d α) → k
  let eCongrLin : (⨁ α : ι, (wignerIsotypic σ (r α) (hirr α)).toSubmodule) ≃ₗ[k] (⨁ α : ι, M α) :=
    LinearEquiv.ofLinearMap (DirectSum.lmap fun α ↦ (eIso α).toLinearMap)
      (DirectSum.lmap fun α ↦ (eIso α).symm.toLinearMap)
      (DirectSum.linearMap_ext k fun α ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.id_apply]
        exact congrArg (DirectSum.lof k ι M α) ((eIso α).apply_symm_apply x))
      (DirectSum.linearMap_ext k fun α ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.id_apply]
        exact congrArg (DirectSum.lof k ι _ α) ((eIso α).symm_apply_apply x))
  let eCongr : (Representation.directSum fun α : ι ↦
      (wignerIsotypic σ (r α) (hirr α)).toRepresentation).Equiv
      (Representation.directSum fun α : ι ↦
        Representation.pi fun _ : Fin (Module.finrank k (wignerSubspace σ (r α)
          ⟨0, pos_of_isIrreducible_ofMatrixHom (hirr α)⟩)) ↦ ofMatrixHom (r α)) :=
    Representation.Equiv.mk eCongrLin fun g ↦
      DirectSum.linearMap_ext k fun α ↦ LinearMap.ext fun x ↦ by
        change DirectSum.lmap (fun β ↦ (eIso β).toLinearMap)
            (Representation.directSum _ g (DirectSum.lof k ι _ α x)) =
          Representation.directSum _ g (DirectSum.lmap (fun β ↦ (eIso β).toLinearMap)
            (DirectSum.lof k ι _ α x))
        simp only [Representation.directSum_apply, DirectSum.lmap_lof]
        exact congrArg (DirectSum.lof k ι M α)
          (IntertwiningMap.isIntertwining _ _ (eIso α).toIntertwiningMap g x)
  exact eSum.symm.trans eCongr

/-- Dimension decomposition induced by `PaperLib.Representation.equivDirectSumPiOfMatrixHom`:
`Module.finrank k V = ∑ α : ι, d α * Module.finrank k (wignerSubspace σ (r α) ⟨0, _⟩)`. -/
theorem finrank_eq_sum_mul_finrank_wignerSubspace (σ : Representation k G V) {ι : Type*}
    [Fintype ι] {d : ι → ℕ}
    (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    (hsum : ∑ α : ι, d α ^ 2 = Fintype.card G) [FiniteDimensional k V] :
    Module.finrank k V = ∑ α : ι, d α * Module.finrank k (wignerSubspace σ (r α)
      ⟨0, pos_of_isIrreducible_ofMatrixHom (hirr α)⟩) := by
  classical
  rw [(equivDirectSumPiOfMatrixHom σ r hirr hpair hsum).toLinearEquiv.finrank_eq,
    Module.finrank_directSum]
  simp [Module.finrank_pi_fintype, mul_comm]

/-- **Left regular multiplicity**: in `Representation.leftRegular k G`, every Wigner subspace
`wignerSubspace (leftRegular k G) r i` has dimension `d` (hence the multiplicity of
`ofMatrixHom r` in `leftRegular k G` equals its degree `d`). -/
theorem finrank_wignerSubspace_leftRegular {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) k)
    {φ : k →+* ℂ} (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (i : Fin d) :
    Module.finrank k (wignerSubspace (leftRegular k G) r i) = d := by
  classical
  have hchar0 : CharZero k := charZero_of_ringHom_complex φ
  let hproj := LinearMap.IsIdempotentElem.isProj_range (wignerOp (leftRegular k G) r i i)
    (isIdempotentElem_wignerOp (leftRegular k G) r hirr i)
  have htr1 : LinearMap.trace k k[G] (wignerOp (leftRegular k G) r i i) =
      (Module.finrank k (wignerSubspace (leftRegular k G) r i) : k) := by
    rw [wignerSubspace_def]; exact hproj.trace
  have htr_reg : ∀ g : G, LinearMap.trace k k[G] (leftRegular k G g) =
      if g = 1 then (Fintype.card G : k) else 0 := fun g ↦ by
    let b := MonoidAlgebra.basis G k
    rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    have hdiag : ∀ h : G,
        LinearMap.toMatrix b b (leftRegular k G g) h h = if g = 1 then (1 : k) else 0 := fun h ↦ by
      rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
      rw [show (leftRegular k G g) (MonoidAlgebra.single h (1 : k)) =
          MonoidAlgebra.single (g * h) 1 from Representation.ofMulAction_single g h 1]
      rw [← MonoidAlgebra.basis_apply k (g * h), b.repr_self, Finsupp.single_apply]
      by_cases hg : g = 1
      · subst hg; simp
      · have hne : g * h ≠ h := fun hgh ↦ hg (mul_right_cancel (hgh.trans (one_mul h).symm))
        simp [hg, hne]
    simp only [Matrix.diag_apply, hdiag]
    by_cases hg : g = 1
    · subst hg; simp
    · simp [hg]
  have htr2 : LinearMap.trace k k[G] (wignerOp (leftRegular k G) r i i) = (d : k) := by
    rw [wignerOp_def, wignerAlgElem_def, map_smul, map_sum, LinearMap.map_smul, map_sum,
      Finset.sum_eq_single (1 : G)]
    · rw [Representation.asAlgebraHom_single, LinearMap.map_smul, htr_reg 1, ite_eq_left rfl,
        inv_one, map_one, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, one_mul]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · intro g _ hg
      rw [Representation.asAlgebraHom_single, LinearMap.map_smul, htr_reg g, ite_eq_right hg,
        smul_zero]
    · intro h1; exact absurd (Finset.mem_univ (1 : G)) h1
  exact Nat.cast_injective (htr1.symm.trans htr2)

end DirectSumAndMultiplicity

end PaperLib.Representation
