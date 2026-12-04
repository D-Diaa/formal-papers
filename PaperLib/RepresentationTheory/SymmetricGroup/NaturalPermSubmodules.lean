/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.FullyDeletedModule
public import TauCeti.RepresentationTheory.FunLeft

import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Subrepresentations and Quotients of the Natural Permutation Representation

Over any commutative semiring `k` and `m : ℕ`, the symmetric group `Equiv.Perm (Fin m)` acts
`k`-linearly on `Fin m → k` via `(σ · v) i = v (σ⁻¹ i)`. This is the natural permutation
representation `Equiv.Perm.natPermRep k m`, constructed via `Representation.funLeft` and bridged
to `Equiv.Perm.permActionEquiv` from
`PaperLib.RepresentationTheory.SymmetricGroup.FullyDeletedModule`.

Inside `natPermRep k m`, the diagonal submodule `Equiv.Perm.diagSubmodule k m` and zero-sum
submodule `Equiv.Perm.zeroSumSubmodule k m` lift to subrepresentations `Equiv.Perm.diagSubrep k m`
and `Equiv.Perm.zeroSumSubrep k m`. We establish their bases, the field classification theorem for
all subrepresentations of `natPermRep K m` for every `m : ℕ`, the complementary direct sum
decomposition when `(m : k)` is a unit, the quotient isomorphism
`V / diagSubrep ≃ zeroSumSubrep` when `(m : k)` is a unit versus its non-equivariant linear
isomorphism in general, the fixed-point obstruction to equivariance when `3 ≤ m` and `(m : K) = 0`
over a field `K`, and the universal quotient isomorphism `V / zeroSumSubrep ≃ diagSubrep`.

All results are proved under standard Lean axioms.

## Main definitions

* `Equiv.Perm.natPermRep`: natural permutation representation of `Equiv.Perm (Fin m)` on
  `Fin m → k`.
* `Equiv.Perm.diagSubrep`, `Equiv.Perm.zeroSumSubrep`: diagonal and zero-sum subrepresentations.
* `Equiv.Perm.diagSubrepEquivTrivial`, `Equiv.Perm.diagSubrepBasis`,
  `Equiv.Perm.zeroSumSubrepBasis`: trivial-representation equivalence and explicit bases.
* `Equiv.Perm.quotientDiagSubrepEquivZeroSum`, `Equiv.Perm.quotientDiagSubrepBasis`,
  `Equiv.Perm.quotientDiagSubrepLinearEquivZeroSum`, `Equiv.Perm.quotientZeroSumSubrepBasis`,
  `Equiv.Perm.quotientZeroSumSubrepEquivDiag`: quotient bases and equivalences.

## Main results

* `Equiv.Perm.natPermRep_eq_permActionEquiv`, `Equiv.Perm.natPermRep_single`: action formulas.
* `Equiv.Perm.diagSubrep_le_zeroSumSubrep_iff`: inclusion criterion `diagSubrep ≤ zeroSumSubrep`
  iff `(m : k) = 0`.
* `Equiv.Perm.isCompl_zeroSumSubmodule_diagSubmodule`,
  `Equiv.Perm.isCompl_zeroSumSubrep_diagSubrep`: complementarity when `IsUnit (m : k)`.
* `Equiv.Perm.subrepresentation_eq_of_natPermRep`: complete subrepresentation classification over a
  field `K` for all `m : ℕ`.
* `Equiv.Perm.invariants_quotientDiagSubrep_eq_bot`,
  `Equiv.Perm.not_nonempty_equiv_quotientDiagSubrep_zeroSumSubrep`: invariant triviality and
  non-equivariance obstruction when `3 ≤ m` and `(m : K) = 0`.

## References

* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer-Verlag, New York (2001),
  doi:10.1007/978-1-4757-6804-6, ISBN 978-0-387-95067-9.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  **682**, Springer-Verlag, Berlin (1978), doi:10.1007/bfb0067708.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics
  **129**, Springer-Verlag, New York (2004), doi:10.1007/978-1-4612-0979-9.

## Tags

symmetric group, permutation representation, diagonal submodule, zero-sum submodule
-/

public section

namespace Equiv.Perm

section NaturalPermRep

variable (k : Type*) [CommSemiring k] (m : ℕ)

/-- The natural permutation representation of `Equiv.Perm (Fin m)` on `Fin m → k`, acting by
`(σ · v) i = v (σ⁻¹ i)`. -/
@[expose] def natPermRep : Representation k (Equiv.Perm (Fin m)) (Fin m → k) :=
  (Representation.trivial k (Equiv.Perm (Fin m)) k).funLeft (Fin m)

/-- Definitional expansion of `natPermRep`. -/
theorem natPermRep_def :
    natPermRep k m = (Representation.trivial k (Equiv.Perm (Fin m)) k).funLeft (Fin m) :=
  rfl

/-- Pointwise evaluation of `natPermRep k m`. -/
@[simp]
theorem natPermRep_apply (σ : Equiv.Perm (Fin m)) (v : Fin m → k) (i : Fin m) :
    natPermRep k m σ v i = v (σ⁻¹ i) := by
  rw [natPermRep_def, Representation.funLeft_apply, Representation.trivial_apply]
  rfl

/-- Over any commutative semiring `k`, `natPermRep k m σ` agrees with `permActionEquiv k m σ`
as a linear map. -/
theorem natPermRep_eq_permActionEquiv (σ : Equiv.Perm (Fin m)) :
    natPermRep k m σ = (permActionEquiv k m σ).toLinearMap := by
  apply LinearMap.ext
  intro v
  ext i
  exact (natPermRep_apply k m σ v i).trans (permActionEquiv_apply k m σ v i).symm

/-- Action of `natPermRep k m σ` on a standard basis vector `Pi.single i c`. -/
@[simp]
theorem natPermRep_single (σ : Equiv.Perm (Fin m)) (i : Fin m) (c : k) :
    natPermRep k m σ (Pi.single i c) = Pi.single (σ i) c := by
  rw [natPermRep_eq_permActionEquiv, LinearEquiv.coe_toLinearMap, permActionEquiv_single]

/-- The diagonal (constant-vector) subrepresentation `D(k^m)` of `natPermRep k m`. -/
@[expose] def diagSubrep : Subrepresentation (natPermRep k m) where
  toSubmodule := diagSubmodule k m
  apply_mem_toSubmodule σ v hv := by
    rw [natPermRep_eq_permActionEquiv, LinearEquiv.coe_toLinearMap]
    exact permActionEquiv_mem_diagSubmodule k m σ hv

/-- Definitional expansion of `diagSubrep`. -/
theorem diagSubrep_def :
    (diagSubrep k m).toSubmodule = diagSubmodule k m :=
  rfl

/-- The underlying submodule of `diagSubrep k m` is `diagSubmodule k m`. -/
theorem diagSubrep_toSubmodule_eq_diagSubmodule :
    (diagSubrep k m).toSubmodule = diagSubmodule k m :=
  rfl

/-- Membership characterization for `diagSubrep k m`. -/
theorem mem_diagSubrep_iff {v : Fin m → k} :
    v ∈ diagSubrep k m ↔ ∃ c : k, ∀ i : Fin m, v i = c :=
  mem_diagSubmodule_iff k m

/-- The restricted representation on `diagSubrep k m` is trivial. -/
@[simp]
theorem diagSubrep_toRepresentation_apply (σ : Equiv.Perm (Fin m))
    (v : (diagSubrep k m).toSubmodule) :
    (diagSubrep k m).toRepresentation σ v = v := by
  apply Subtype.ext
  ext i
  obtain ⟨c, hc⟩ := (mem_diagSubrep_iff k m).mp v.2
  change natPermRep k m σ v.1 i = v.1 i
  rw [natPermRep_apply, hc (σ⁻¹ i), hc i]

/-- For `1 ≤ m`, `diagSubrep k m` is isomorphic as an `S_m`-representation to the trivial
one-dimensional representation `Representation.trivial k (Equiv.Perm (Fin m)) k`. -/
@[expose] noncomputable def diagSubrepEquivTrivial (hm : 1 ≤ m) :
    (diagSubrep k m).toRepresentation.Equiv (Representation.trivial k (Equiv.Perm (Fin m)) k) :=
  Representation.Equiv.mk
    { toFun := fun v ↦ v.1 ⟨0, hm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun _ ↦ c, (mem_diagSubrep_iff k m).mpr ⟨c, fun _ ↦ rfl⟩⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        ext i
        obtain ⟨c, hc⟩ := (mem_diagSubrep_iff k m).mp v.2
        have h0 : v.1 ⟨0, hm⟩ = c := hc ⟨0, hm⟩
        exact h0.trans (hc i).symm
      right_inv := fun _ ↦ rfl }
    (fun σ ↦ by
      ext v
      have htriv := diagSubrep_toRepresentation_apply k m σ v
      change ((diagSubrep k m).toRepresentation σ v).1 ⟨0, hm⟩ =
        Representation.trivial k (Equiv.Perm (Fin m)) k σ (v.1 ⟨0, hm⟩)
      rw [htriv, Representation.trivial_apply])

/-- For `1 ≤ m`, `diagSubrep k m` is isomorphic to the trivial representation. -/
theorem diagSubrep_nonempty_equiv_trivial (hm : 1 ≤ m) :
    Nonempty ((diagSubrep k m).toRepresentation.Equiv
      (Representation.trivial k (Equiv.Perm (Fin m)) k)) :=
  ⟨diagSubrepEquivTrivial k m hm⟩

/-- Forward evaluation of `diagSubrepEquivTrivial`. -/
@[simp]
theorem diagSubrepEquivTrivial_apply (hm : 1 ≤ m) (v : (diagSubrep k m).toSubmodule) :
    diagSubrepEquivTrivial k m hm v = v.1 ⟨0, hm⟩ := rfl

/-- Inverse evaluation of `diagSubrepEquivTrivial`. -/
@[simp]
theorem diagSubrepEquivTrivial_symm_apply (hm : 1 ≤ m) (c : k) :
    ((diagSubrepEquivTrivial k m hm).symm c : Fin m → k) = fun _ ↦ c := rfl

/-- For `1 ≤ m`, the constant vector `(1, ..., 1)` forms a 1-element basis of `diagSubrep k m`. -/
noncomputable def diagSubrepBasis (hm : 1 ≤ m) :
    Module.Basis (Fin 1) k (diagSubrep k m).toSubmodule :=
  Module.Basis.ofEquivFun ((diagSubrepEquivTrivial k m hm).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) k k).symm)

/-- Explicit value of the `i`-th basis vector of `diagSubrepBasis k m hm`. -/
@[simp]
theorem diagSubrepBasis_apply (hm : 1 ≤ m) (i : Fin 1) :
    (diagSubrepBasis k m hm i : Fin m → k) = fun _ ↦ 1 := by
  rw [diagSubrepBasis, Module.Basis.coe_ofEquivFun]
  ext j
  rw [Fin.eq_zero i]
  rfl

/-- The zero-sum (reflection) subrepresentation `R(k^m)` of `natPermRep k m`. -/
@[expose] def zeroSumSubrep : Subrepresentation (natPermRep k m) where
  toSubmodule := zeroSumSubmodule k m
  apply_mem_toSubmodule σ v hv := by
    rw [natPermRep_eq_permActionEquiv, LinearEquiv.coe_toLinearMap]
    exact permActionEquiv_mem_zeroSumSubmodule k m σ hv

/-- Definitional expansion of `zeroSumSubrep`. -/
theorem zeroSumSubrep_def :
    (zeroSumSubrep k m).toSubmodule = zeroSumSubmodule k m :=
  rfl

/-- The underlying submodule of `zeroSumSubrep k m` is `zeroSumSubmodule k m`. -/
theorem zeroSumSubrep_toSubmodule_eq_zeroSumSubmodule :
    (zeroSumSubrep k m).toSubmodule = zeroSumSubmodule k m :=
  rfl

/-- Membership characterization for `zeroSumSubrep k m`. -/
@[simp]
theorem mem_zeroSumSubrep_iff {v : Fin m → k} :
    v ∈ zeroSumSubrep k m ↔ ∑ i : Fin m, v i = 0 :=
  mem_zeroSumSubmodule_iff k m

end NaturalPermRep

section ZeroSumBasis

variable (k : Type*) [CommRing k]

private theorem sum_fin_split_last {M : Type*} [AddCommMonoid M] (m : ℕ) (hm : 1 ≤ m)
    (f : Fin m → M) :
    ∑ j : Fin m, f j = f ⟨m - 1, by omega⟩ + ∑ i : Fin (m - 1), f ⟨i.1, by omega⟩ := by
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ lastIdx)]
  congr 1
  symm
  refine Finset.sum_bij (fun (i : Fin (m - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr
      ⟨Fin.ext_iff.not.mpr (by intro h; simp [lastIdx] at h; omega), Finset.mem_univ _⟩
  · intro a₁ _ a₂ _ h
    exact Fin.ext (by simpa using h)
  · intro b hb
    have hbne : b.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
    exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _
    rfl

/-- For `1 ≤ m`, a linear isomorphism `(zeroSumSubrep k m).toSubmodule ≃ₗ[k] (Fin (m - 1) → k)`
projecting onto the first `m - 1` coordinates. -/
private def zeroSumLinearEquivFun (m : ℕ) (hm : 1 ≤ m) :
    (zeroSumSubrep k m).toSubmodule ≃ₗ[k] (Fin (m - 1) → k) where
  toFun v i := v.1 ⟨i.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w :=
    ⟨fun j ↦ if hj : j.1 < m - 1 then w ⟨j.1, hj⟩ else -∑ i : Fin (m - 1), w i, by
      rw [zeroSumSubrep_toSubmodule_eq_zeroSumSubmodule, mem_zeroSumSubmodule_iff,
        sum_fin_split_last m hm]
      have hlast : ¬ (m - 1 < m - 1) := lt_irrefl _
      rw [dite_eq_right hlast]
      have hsum : (∑ i : Fin (m - 1),
          if hj : (⟨i.1, by omega⟩ : Fin m).1 < m - 1 then w ⟨i.1, hj⟩
          else -∑ r : Fin (m - 1), w r) = ∑ i : Fin (m - 1), w i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact dite_eq_left i.isLt
      rw [hsum, neg_add_cancel]⟩
  left_inv v := by
    apply Subtype.ext
    ext j
    have hv := (mem_zeroSumSubrep_iff k m).mp v.2
    rw [sum_fin_split_last m hm] at hv
    change (if hj : j.1 < m - 1 then v.1 ⟨j.1, by omega⟩
      else -∑ i : Fin (m - 1), v.1 ⟨i.1, by omega⟩) = v.1 j
    by_cases hj : j.1 < m - 1
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]
      have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact (eq_neg_of_add_eq_zero_left hv).symm.trans (congrArg v.1 hj_eq.symm)
  right_inv w := by
    ext i
    change (if hj : i.1 < m - 1 then w ⟨i.1, hj⟩ else -∑ r : Fin (m - 1), w r) = w i
    exact dite_eq_left i.isLt

/-- For `1 ≤ m` over any commutative ring `k`, the vectors `e_i - e_{m-1}` (`i < m - 1`) form a
basis of `zeroSumSubrep k m`. -/
noncomputable def zeroSumSubrepBasis (m : ℕ) (hm : 1 ≤ m) :
    Module.Basis (Fin (m - 1)) k (zeroSumSubrep k m).toSubmodule :=
  Module.Basis.ofEquivFun (zeroSumLinearEquivFun k m hm)

/-- Explicit value of the `i`-th basis vector of `zeroSumSubrepBasis k m hm`. -/
@[simp]
theorem zeroSumSubrepBasis_apply (m : ℕ) (hm : 1 ≤ m) (i : Fin (m - 1)) :
    (zeroSumSubrepBasis k m hm i : Fin m → k) =
      (Pi.single ⟨i.1, by omega⟩ (1 : k) : Fin m → k) -
        (Pi.single ⟨m - 1, by omega⟩ (1 : k) : Fin m → k) := by
  rw [zeroSumSubrepBasis, Module.Basis.coe_ofEquivFun]
  ext j
  change (if hj : j.1 < m - 1 then (Pi.single i (1 : k) : Fin (m - 1) → k) ⟨j.1, hj⟩
    else -∑ x : Fin (m - 1), (Pi.single i (1 : k) : Fin (m - 1) → k) x) =
    ((Pi.single ⟨i.1, by omega⟩ (1 : k) : Fin m → k) -
      (Pi.single ⟨m - 1, by omega⟩ (1 : k) : Fin m → k)) j
  rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  by_cases hj : j.1 < m - 1
  · rw [dite_eq_left hj]
    have hlast : j ≠ ⟨m - 1, by omega⟩ := Fin.ext_iff.not.mpr (by intro h; dsimp only at h; omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), sub_zero]
    simp only [Pi.single_apply]
    by_cases hji : j.1 = i.1
    · have hj_eq : j = ⟨i.1, by omega⟩ := Fin.ext hji
      have hj'_eq : (⟨j.1, hj⟩ : Fin (m - 1)) = i := Fin.ext hji
      rw [hj'_eq, hj_eq]
      simp only [↓reduceIte]
    · have hne : (⟨j.1, hj⟩ : Fin (m - 1)) ≠ i := Fin.ext_iff.not.mpr hji
      have hne' : j ≠ ⟨i.1, by omega⟩ :=
        Fin.ext_iff.not.mpr (fun h ↦ hji (by dsimp only at h; exact h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]
  · rw [dite_eq_right hj]
    have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hj_eq]
    have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ :=
      Fin.ext_iff.not.mpr (by intro h; dsimp only at h; omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    simp [Pi.single_apply]

end ZeroSumBasis

section DirectSumAndClassification

/-- Over any commutative semiring `k`, `diagSubrep k m ≤ zeroSumSubrep k m` if and only if
`(m : k) = 0`. -/
theorem diagSubrep_le_zeroSumSubrep_iff {k : Type*} [CommSemiring k] {m : ℕ} :
    diagSubrep k m ≤ zeroSumSubrep k m ↔ (m : k) = 0 := by
  constructor
  · intro hle
    have h1 : (fun _ : Fin m ↦ (1 : k)) ∈ zeroSumSubrep k m :=
      hle ((mem_diagSubrep_iff k m).mpr ⟨1, fun _ ↦ rfl⟩)
    simpa [mem_zeroSumSubrep_iff] using h1
  · intro hm v hv
    obtain ⟨c, hc⟩ := (mem_diagSubrep_iff k m).mp hv
    rw [mem_zeroSumSubrep_iff]
    simp [hc, hm]

variable {k : Type*} [CommRing k] {m : ℕ}

private theorem sub_const_avg_mem_zeroSumSubmodule (u : kˣ) (hu : (u : k) = m)
    (v : Fin m → k) :
    v - (fun _ ↦ ((u⁻¹ : kˣ) : k) * ∑ i : Fin m, v i) ∈ zeroSumSubmodule k m := by
  rw [mem_zeroSumSubmodule_iff]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  have hm_avg : (m : k) * (((u⁻¹ : kˣ) : k) * ∑ i : Fin m, v i) = ∑ i : Fin m, v i := by
    rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [hm_avg, sub_self]

/-- When `(m : k)` is a unit in `k`, `zeroSumSubmodule k m` and `diagSubmodule k m` are
complementary `k`-submodules of `Fin m → k`. -/
theorem isCompl_zeroSumSubmodule_diagSubmodule (hm : IsUnit (m : k)) :
    IsCompl (zeroSumSubmodule k m) (diagSubmodule k m) := by
  obtain ⟨u, hu⟩ := hm
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro v ⟨hvR, hvD⟩
    have hvR' : ∑ i : Fin m, v i = 0 := (mem_zeroSumSubmodule_iff k m).mp hvR
    obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff k m).mp hvD
    have hmc : (m : k) * c = 0 := by simpa [hc] using hvR'
    have hc0 : c = 0 := by
      calc
        c = ((u⁻¹ : kˣ) : k) * ((u : kˣ) * c) := by simp [← mul_assoc]
        _ = ((u⁻¹ : kˣ) : k) * ((m : k) * c) := by rw [hu]
        _ = 0 := by rw [hmc, mul_zero]
    ext i
    exact (hc i).trans hc0
  · rw [eq_top_iff]
    intro v _
    let avg : k := (u⁻¹ : kˣ) * ∑ i : Fin m, v i
    have hR : v - (fun _ ↦ avg) ∈ zeroSumSubmodule k m :=
      sub_const_avg_mem_zeroSumSubmodule u hu v
    have hD : (fun _ : Fin m ↦ avg) ∈ diagSubmodule k m :=
      (mem_diagSubmodule_iff k m).mpr ⟨avg, fun _ ↦ rfl⟩
    exact Submodule.mem_sup.mpr ⟨v - fun _ ↦ avg, hR, fun _ ↦ avg, hD, sub_add_cancel _ _⟩

/-- When `(m : k)` is a unit in `k`, `zeroSumSubrep k m` and `diagSubrep k m` are complementary
subrepresentations of `natPermRep k m`. -/
theorem isCompl_zeroSumSubrep_diagSubrep (hm : IsUnit (m : k)) :
    IsCompl (zeroSumSubrep k m) (diagSubrep k m) :=
  Subrepresentation.isCompl_toSubmodule.mp (isCompl_zeroSumSubmodule_diagSubmodule hm)

end DirectSumAndClassification

section FieldClassification

variable {K : Type*} [Field K] {m : ℕ}

private theorem eq_diag_or_bot_of_le_diag {W : Subrepresentation (natPermRep K m)}
    (hle : W ≤ diagSubrep K m) : W = diagSubrep K m ∨ W = ⊥ := by
  by_cases hbot : W = ⊥
  · exact Or.inr hbot
  · left
    apply le_antisymm hle
    have hsub : W.toSubmodule ≠ ⊥ := fun h ↦
      hbot (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub
    obtain ⟨c, hc⟩ := (mem_diagSubrep_iff K m).mp (hle hvW)
    have hc0 : c ≠ 0 := by
      intro h0
      apply hv0
      ext i
      exact (hc i).trans h0
    intro u hu
    obtain ⟨d, hd⟩ := (mem_diagSubrep_iff K m).mp hu
    have hu_eq : u = (d * c⁻¹) • v := by
      ext i
      simp [hd i, hc i, mul_assoc, inv_mul_cancel₀ hc0]
    rw [hu_eq]
    exact W.toSubmodule.smul_mem (d * c⁻¹) hvW

private theorem eq_zeroSum_or_top_of_zeroSum_le {W : Subrepresentation (natPermRep K m)}
    (hle : zeroSumSubrep K m ≤ W) : W = zeroSumSubrep K m ∨ W = ⊤ := by
  by_cases htop : W = zeroSumSubrep K m
  · exact Or.inl htop
  · right
    rw [eq_top_iff]
    have hlt : (zeroSumSubrep K m).toSubmodule < W.toSubmodule :=
      lt_of_le_of_ne hle (fun h ↦ htop (Subrepresentation.toSubmodule_injective h.symm))
    obtain ⟨v, hvW, hvR⟩ := IsConcreteLE.exists_of_lt hlt
    have hvsum : ∑ i : Fin m, v i ≠ 0 :=
      fun h ↦ hvR ((mem_zeroSumSubrep_iff K m).mpr h)
    intro u _
    let α : K := (∑ i : Fin m, u i) * (∑ i : Fin m, v i)⁻¹
    have hu_sub : u - α • v ∈ zeroSumSubrep K m := by
      rw [mem_zeroSumSubrep_iff]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, α, mul_assoc, inv_mul_cancel₀ hvsum, mul_one, sub_self]
    have hu_eq : u = (u - α • v) + α • v := by
      ext i; simp [sub_add_cancel]
    rw [hu_eq]
    exact W.toSubmodule.add_mem (hle hu_sub) (W.toSubmodule.smul_mem α hvW)

private theorem exists_root_mem_of_not_le_diag {W : Subrepresentation (natPermRep K m)}
    (hleD : ¬ W ≤ diagSubrep K m) :
    1 ≤ m ∧ ∃ i j : Fin m, i ≠ j ∧ Pi.single i (1 : K) - Pi.single j (1 : K) ∈ W := by
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m ≤ 1 := by omega
    apply hleD
    intro v _
    rw [mem_diagSubrep_iff]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · exact ⟨v 0, fun i ↦ by rw [Fin.eq_zero i]⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨v, hvW, hvD⟩ := IsConcreteLE.not_le_iff_exists.mp hleD
  have hpair : ∃ i j : Fin m, v i ≠ v j := by
    by_contra! hall
    exact hvD ((mem_diagSubrep_iff K m).mpr ⟨v ⟨0, hm1⟩, fun i ↦ hall i ⟨0, hm1⟩⟩)
  obtain ⟨i, j, hij⟩ := hpair
  have hij' : i ≠ j := fun h ↦ hij (h ▸ rfl)
  have hdiff_in : v - natPermRep K m (Equiv.swap i j) v ∈ W :=
    W.toSubmodule.sub_mem hvW (W.apply_mem_toSubmodule (Equiv.swap i j) hvW)
  have hdiff_eq : v - natPermRep K m (Equiv.swap i j) v =
      (v i - v j) • (Pi.single i (1 : K) - Pi.single j (1 : K)) := by
    ext l
    simp only [Pi.sub_apply, natPermRep_apply, Equiv.swap_inv, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases hli : l = i
    · subst l
      simp [Equiv.swap_apply_left, hij']
    · by_cases hlj : l = j
      · subst l
        simp [Equiv.swap_apply_right, hli]
      · simp [Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj]
  have hroot_ij : Pi.single i (1 : K) - Pi.single j (1 : K) ∈ W := by
    have h1 := W.toSubmodule.smul_mem (v i - v j)⁻¹ hdiff_in
    rwa [hdiff_eq, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hij), one_smul] at h1
  exact ⟨hm1, i, j, hij', hroot_ij⟩

private theorem zeroSumSubrep_le_of_root_mem {W : Subrepresentation (natPermRep K m)}
    (hm1 : 1 ≤ m) {i j : Fin m} (hij : i ≠ j)
    (hroot_ij : Pi.single i (1 : K) - Pi.single j (1 : K) ∈ W) :
    zeroSumSubrep K m ≤ W := by
  have hroots : ∀ a b : Fin m, Pi.single a (1 : K) - Pi.single b (1 : K) ∈ W := by
    intro a b
    rcases eq_or_ne a b with rfl | hab
    · rw [sub_self]
      exact W.toSubmodule.zero_mem
    · let τ₀ : Equiv.Perm (Fin m) := Equiv.swap i a
      have hτa : τ₀ i = a := Equiv.swap_apply_left i a
      have hτb : τ₀ j ≠ a := fun h ↦ hij (τ₀.injective (h.trans hτa.symm).symm)
      have h_action : natPermRep K m (Equiv.swap (τ₀ j) b * τ₀)
          (Pi.single i (1 : K) - Pi.single j (1 : K)) =
          Pi.single a (1 : K) - Pi.single b (1 : K) := by
        rw [map_sub, natPermRep_single, natPermRep_single]
        simp only [Equiv.Perm.mul_apply, τ₀]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτb.symm hab,
          Equiv.swap_apply_left]
      rw [← h_action]
      exact W.apply_mem_toSubmodule _ hroot_ij
  intro u hu
  have hu_sum : u =
      ∑ a : Fin m, u a • (Pi.single a (1 : K) - Pi.single ⟨0, hm1⟩ (1 : K)) := by
    ext b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
      mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin m, u a * (if b = a then (1 : K) else 0) = u b := by simp
    have h2 : ∑ a : Fin m, u a * (if b = ⟨0, hm1⟩ then (1 : K) else 0) = 0 := by
      rw [← Finset.sum_mul, (mem_zeroSumSubrep_iff K m).mp hu, zero_mul]
    rw [h1, h2, sub_zero]
  rw [hu_sum]
  exact W.toSubmodule.sum_mem fun a _ ↦ W.toSubmodule.smul_mem (u a) (hroots a ⟨0, hm1⟩)

/-- Complete classification of subrepresentations of `natPermRep K m` over any field `K` and any
natural number `m : ℕ`: every subrepresentation equals `diagSubrep K m`, `zeroSumSubrep K m`, `⊥`,
or `⊤`. -/
theorem subrepresentation_eq_of_natPermRep (W : Subrepresentation (natPermRep K m)) :
    W = diagSubrep K m ∨ W = zeroSumSubrep K m ∨ W = ⊥ ∨ W = ⊤ := by
  by_cases hleD : W ≤ diagSubrep K m
  · rcases eq_diag_or_bot_of_le_diag hleD with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨hm1, i, j, hij, hroot_ij⟩ := exists_root_mem_of_not_le_diag hleD
    have hR_le := zeroSumSubrep_le_of_root_mem hm1 hij hroot_ij
    rcases eq_zeroSum_or_top_of_zeroSum_le hR_le with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))

end FieldClassification

section QuotientsUnit

variable {k : Type*} [CommRing k] {m : ℕ}

/-- When `(m : k)` is a unit, the quotient representation `(natPermRep k m) / diagSubrep k m` is
equivariantly isomorphic to `(zeroSumSubrep k m).toRepresentation`. -/
@[expose] noncomputable def quotientDiagSubrepEquivZeroSum (hm : IsUnit (m : k)) :
    ((diagSubrep k m).quotient).Equiv (zeroSumSubrep k m).toRepresentation :=
  let hcompl := isCompl_zeroSumSubmodule_diagSubmodule (k := k) (m := m) hm
  let e : ((Fin m → k) ⧸ (diagSubrep k m).toSubmodule) ≃ₗ[k]
      (zeroSumSubrep k m).toSubmodule :=
    (diagSubrep k m).toSubmodule.quotientEquivOfIsCompl
      (zeroSumSubrep k m).toSubmodule hcompl.symm
  Representation.Equiv.mk e fun σ ↦ by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      apply Subtype.ext
      have hv_sup : v ∈ (zeroSumSubrep k m).toSubmodule ⊔ (diagSubrep k m).toSubmodule := by
        rw [zeroSumSubrep_toSubmodule_eq_zeroSumSubmodule,
          diagSubrep_toSubmodule_eq_diagSubmodule, hcompl.codisjoint.eq_top]
        trivial
      obtain ⟨r, hr, d, hd, hrd⟩ := Submodule.mem_sup.mp hv_sup
      have hv_mk : (Submodule.Quotient.mk v :
          (Fin m → k) ⧸ (diagSubrep k m).toSubmodule) = Submodule.Quotient.mk r := by
        rw [← hrd, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero _).mpr hd, add_zero]
      have he_r : e (Submodule.Quotient.mk r) = ⟨r, hr⟩ :=
        Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl.symm ⟨r, hr⟩
      have he_σr : e (Submodule.Quotient.mk (natPermRep k m σ r)) =
          ⟨natPermRep k m σ r, (zeroSumSubrep k m).apply_mem_toSubmodule σ hr⟩ :=
        Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl.symm
          ⟨natPermRep k m σ r, (zeroSumSubrep k m).apply_mem_toSubmodule σ hr⟩
      change (e (Submodule.Quotient.mk (natPermRep k m σ v)) : Fin m → k) =
        ((zeroSumSubrep k m).toRepresentation σ (e (Submodule.Quotient.mk v)) : Fin m → k)
      conv_lhs =>
        rw [← hrd, map_add, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero _).mpr ((diagSubrep k m).apply_mem_toSubmodule σ hd),
          add_zero]
      rw [hv_mk, he_σr, he_r]
      rfl

/-- Inverse evaluation of `quotientDiagSubrepEquivZeroSum`. -/
@[simp]
theorem quotientDiagSubrepEquivZeroSum_symm_apply (hm : IsUnit (m : k))
    (r : (zeroSumSubrep k m).toSubmodule) :
    (quotientDiagSubrepEquivZeroSum (k := k) (m := m) hm).symm r =
      Submodule.Quotient.mk (r : Fin m → k) :=
  rfl

/-- Forward evaluation of `quotientDiagSubrepEquivZeroSum` on a quotient class. -/
@[simp]
theorem quotientDiagSubrepEquivZeroSum_apply_mk (hm : IsUnit (m : k))
    (v : Fin m → k) (i : Fin m) :
    (quotientDiagSubrepEquivZeroSum (k := k) (m := m) hm
      (Submodule.Quotient.mk v) : Fin m → k) i =
      v i - ((hm.unit⁻¹ : kˣ) : k) * ∑ j : Fin m, v j := by
  let avg : k := ((hm.unit⁻¹ : kˣ) : k) * ∑ j : Fin m, v j
  have hR : v - (fun _ ↦ avg) ∈ (zeroSumSubrep k m).toSubmodule :=
    sub_const_avg_mem_zeroSumSubmodule hm.unit hm.unit_spec v
  have hD : (fun _ : Fin m ↦ avg) ∈ (diagSubrep k m).toSubmodule :=
    (mem_diagSubrep_iff k m).mpr ⟨avg, fun _ ↦ rfl⟩
  have hmk : (Submodule.Quotient.mk v : (Fin m → k) ⧸ (diagSubrep k m).toSubmodule) =
      Submodule.Quotient.mk (v - fun _ ↦ avg) := by
    rw [Submodule.Quotient.eq]
    have hsub : v - (v - fun _ : Fin m ↦ avg) = fun _ ↦ avg := by ext j; simp
    rw [hsub]
    exact hD
  rw [hmk]
  have hcompl : IsCompl (diagSubrep k m).toSubmodule (zeroSumSubrep k m).toSubmodule :=
    (isCompl_zeroSumSubmodule_diagSubmodule (k := k) (m := m) hm).symm
  change (((diagSubrep k m).toSubmodule.quotientEquivOfIsCompl (zeroSumSubrep k m).toSubmodule
    hcompl (Submodule.Quotient.mk (v - fun _ ↦ avg)) : (zeroSumSubrep k m).toSubmodule) :
    Fin m → k) i = _
  rw [Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl ⟨v - fun _ ↦ avg, hR⟩]
  rfl

end QuotientsUnit

section QuotientsGeneral

private def quotientDiagProj (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m) :
    (Fin m → k) →ₗ[k] (Fin (m - 1) → k) where
  toFun v i := v ⟨i.1, by omega⟩ - v ⟨m - 1, by omega⟩
  map_add' u v := by ext i; simp; ring
  map_smul' c v := by ext i; simp; ring

private noncomputable def quotientDiagFunEquiv (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m) :
    ((Fin m → k) ⧸ (diagSubrep k m).toSubmodule) ≃ₗ[k] (Fin (m - 1) → k) :=
  have hker : LinearMap.ker (quotientDiagProj k m hm) = (diagSubrep k m).toSubmodule := by
    ext v
    rw [LinearMap.mem_ker, diagSubrep_toSubmodule_eq_diagSubmodule, mem_diagSubmodule_iff]
    constructor
    · intro hv
      refine ⟨v ⟨m - 1, by omega⟩, fun i ↦ ?_⟩
      by_cases hi : i.1 < m - 1
      · have h0 := congrFun hv ⟨i.1, hi⟩
        exact sub_eq_zero.mp h0
      · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi_eq]
    · rintro ⟨c, hc⟩
      ext i
      simp [quotientDiagProj, hc]
  have hsurj : Function.Surjective (quotientDiagProj k m hm) := fun w ↦
    ⟨fun j ↦ if hj : j.1 < m - 1 then w ⟨j.1, hj⟩ else 0, by
      ext i
      have h1 : (⟨i.1, by omega⟩ : Fin m).1 < m - 1 := i.isLt
      have h2 : ¬ (⟨m - 1, by omega⟩ : Fin m).1 < m - 1 := by dsimp only; omega
      change (if h : (⟨i.1, by omega⟩ : Fin m).1 < m - 1 then w ⟨_, h⟩ else 0) -
        (if h : (⟨m - 1, by omega⟩ : Fin m).1 < m - 1 then w ⟨_, h⟩ else 0) = w i
      rw [dite_eq_left h1, dite_eq_right h2, sub_zero]⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective (quotientDiagProj k m hm) hsurj)

private theorem quotientDiagFunEquiv_apply_mk (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m)
    (v : Fin m → k) (i : Fin (m - 1)) :
    quotientDiagFunEquiv k m hm (Submodule.Quotient.mk v) i =
      v ⟨i.1, by omega⟩ - v ⟨m - 1, by omega⟩ := by
  rw [quotientDiagFunEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact congrFun (LinearMap.quotKerEquivOfSurjective_apply_mk (quotientDiagProj k m hm) _ v) i

/-- For `1 ≤ m` over any commutative ring `k`, the residue classes of `e_0, ..., e_{m-2}` form a
basis of `(Fin m → k) ⧸ (diagSubrep k m).toSubmodule`. -/
noncomputable def quotientDiagSubrepBasis (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m) :
    Module.Basis (Fin (m - 1)) k ((Fin m → k) ⧸ (diagSubrep k m).toSubmodule) :=
  Module.Basis.ofEquivFun (quotientDiagFunEquiv k m hm)

/-- Explicit value of the `i`-th basis vector of `quotientDiagSubrepBasis k m hm`. -/
@[simp]
theorem quotientDiagSubrepBasis_apply (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m)
    (i : Fin (m - 1)) :
    quotientDiagSubrepBasis k m hm i =
      Submodule.Quotient.mk (Pi.single ⟨i.1, by omega⟩ (1 : k)) := by
  rw [quotientDiagSubrepBasis, Module.Basis.coe_ofEquivFun]
  apply (quotientDiagFunEquiv k m hm).injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  symm
  change ((Pi.single ⟨i.1, by omega⟩ (1 : k) : Fin m → k) ⟨j.1, by omega⟩ -
      (Pi.single ⟨i.1, by omega⟩ (1 : k) : Fin m → k) ⟨m - 1, by omega⟩) =
    (Pi.single i (1 : k) : Fin (m - 1) → k) j
  rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
  have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ :=
    Fin.ext_iff.not.mpr (by intro h; dsimp only at h; omega)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_zero]
  by_cases hji : j = i
  · rw [hji]
    simp only [↓reduceIte]
  · have hne' : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ :=
      Fin.ext_iff.not.mpr (fun h ↦ hji (Fin.ext (by dsimp only at h; exact h)))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]

/-- Over any commutative ring `k` and any `m : ℕ`, the quotient `(Fin m → k) ⧸ diagSubrep` is
always isomorphic as a `k`-module to `(zeroSumSubrep k m).toSubmodule`. -/
noncomputable def quotientDiagSubrepLinearEquivZeroSum (k : Type*) [CommRing k] (m : ℕ) :
    ((Fin m → k) ⧸ (diagSubrep k m).toSubmodule) ≃ₗ[k] (zeroSumSubrep k m).toSubmodule :=
  if hm : 1 ≤ m then
    (quotientDiagFunEquiv k m hm).trans (zeroSumLinearEquivFun k m hm).symm
  else
    have hm0 : m = 0 := by omega
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ by
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          have hv : v = 0 := funext fun i ↦ Fin.elim0 (hm0 ▸ i)
          subst hv
          rfl
      right_inv := fun v ↦ by
        apply Subtype.ext
        ext i
        exact Fin.elim0 (hm0 ▸ i) }

/-- Forward evaluation of `quotientDiagSubrepLinearEquivZeroSum` for `1 ≤ m`. -/
@[simp]
theorem quotientDiagSubrepLinearEquivZeroSum_apply_mk (k : Type*) [CommRing k]
    {m : ℕ} (hm : 1 ≤ m) (v : Fin m → k) (i : Fin m) :
    (quotientDiagSubrepLinearEquivZeroSum k m (Submodule.Quotient.mk v) : Fin m → k) i =
      if _ : i.1 < m - 1 then v ⟨i.1, by omega⟩ - v ⟨m - 1, by omega⟩
      else -∑ j : Fin (m - 1), (v ⟨j.1, by omega⟩ - v ⟨m - 1, by omega⟩) := by
  change ((if h : 1 ≤ m then
    (quotientDiagFunEquiv k m h).trans (zeroSumLinearEquivFun k m h).symm else _)
    (Submodule.Quotient.mk v) : Fin m → k) i = _
  rw [dite_eq_left hm]
  rfl

/-- Inverse evaluation of `quotientDiagSubrepLinearEquivZeroSum` for `1 ≤ m`. -/
@[simp]
theorem quotientDiagSubrepLinearEquivZeroSum_symm_apply (k : Type*) [CommRing k]
    {m : ℕ} (hm : 1 ≤ m) (r : (zeroSumSubrep k m).toSubmodule) :
    (quotientDiagSubrepLinearEquivZeroSum k m).symm r =
      Submodule.Quotient.mk
        (fun j : Fin m ↦ if _ : j.1 < m - 1 then r.1 ⟨j.1, by omega⟩ else 0) := by
  change (if h : 1 ≤ m then
    (quotientDiagFunEquiv k m h).trans (zeroSumLinearEquivFun k m h).symm else _).symm r = _
  rw [dite_eq_left hm, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  apply (quotientDiagFunEquiv k m hm).injective
  rw [LinearEquiv.apply_symm_apply]
  ext i
  rw [quotientDiagFunEquiv_apply_mk]
  have h1 : (⟨i.1, by omega⟩ : Fin m).1 < m - 1 := i.isLt
  have h2 : ¬ (⟨m - 1, by omega⟩ : Fin m).1 < m - 1 := by dsimp only; omega
  rw [dite_eq_left h1, dite_eq_right h2, sub_zero]
  rfl

/-- Over any field `K` and any `3 ≤ m`, `(diagSubrep K m).quotient` has no nonzero
`S_m`-invariant vectors. -/
theorem invariants_quotientDiagSubrep_eq_bot {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m) :
    ((diagSubrep K m).quotient).invariants = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    rw [Representation.mem_invariants] at hq
    have hconst : ∀ i : Fin m, v i = v ⟨0, by omega⟩ := by
      have hadj : ∀ i j k_idx : Fin m, i ≠ j → j ≠ k_idx → i ≠ k_idx → v i = v j := by
        intro i j k_idx hij hjk hik
        have hswap := hq (Equiv.swap i j)
        change Submodule.Quotient.mk (natPermRep K m (Equiv.swap i j) v) =
          Submodule.Quotient.mk v at hswap
        rw [Submodule.Quotient.eq] at hswap
        obtain ⟨c, hc⟩ := (mem_diagSubrep_iff K m).mp hswap
        have h_at_k := hc k_idx
        have h_at_i := hc i
        simp only [Pi.sub_apply, natPermRep_apply, Equiv.swap_inv,
          Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, Equiv.swap_apply_left,
          sub_self] at h_at_k h_at_i
        have hc0 : c = 0 := h_at_k.symm
        rw [hc0] at h_at_i
        exact (sub_eq_zero.mp h_at_i).symm
      intro i
      rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
      · rfl
      · have hlt : ({i, ⟨0, by omega⟩} : Finset (Fin m)).card < Fintype.card (Fin m) := by
          rw [Fintype.card_fin]
          exact Finset.card_le_two.trans_lt (by omega)
        obtain ⟨k_idx, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hadj i ⟨0, by omega⟩ k_idx hi0 (Ne.symm hk.2) (Ne.symm hk.1)
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_diagSubrep_iff K m).mpr ⟨v ⟨0, by omega⟩, hconst⟩)

/-- Over any field `K`, if `3 ≤ m` and `(m : K) = 0`, then `(diagSubrep K m).quotient` and
`(zeroSumSubrep K m).toRepresentation` are NOT isomorphic as `S_m`-representations. -/
theorem not_nonempty_equiv_quotientDiagSubrep_zeroSumSubrep {K : Type*} [Field K] {m : ℕ}
    (hm : 3 ≤ m) (hchar : (m : K) = 0) :
    IsEmpty (((diagSubrep K m).quotient).Equiv (zeroSumSubrep K m).toRepresentation) := by
  refine ⟨fun φ ↦ ?_⟩
  let ones : (zeroSumSubrep K m).toSubmodule :=
    ⟨fun _ ↦ (1 : K), (mem_zeroSumSubrep_iff K m).mpr (by simp [hchar])⟩
  have hones_inv : ones ∈ ((zeroSumSubrep K m).toRepresentation).invariants := by
    rw [Representation.mem_invariants]
    intro σ
    apply Subtype.ext
    ext i
    change natPermRep K m σ ones.1 i = ones.1 i
    rw [natPermRep_apply]
  have hpre : φ.symm ones ∈ ((diagSubrep K m).quotient).invariants :=
    (Representation.Equiv.apply_mem_invariants_iff φ.symm).mpr hones_inv
  rw [invariants_quotientDiagSubrep_eq_bot hm, Submodule.mem_bot] at hpre
  have hones0 : ones = 0 := by
    have h := congrArg φ hpre
    rw [Representation.Equiv.apply_symm_apply, map_zero] at h
    exact h
  have h10 : (1 : K) = 0 := congrFun (congrArg Subtype.val hones0) ⟨0, by omega⟩
  exact one_ne_zero h10

private def quotientZeroSumProj (k : Type*) [CommRing k] (m : ℕ) :
    (Fin m → k) →ₗ[k] (Fin 1 → k) where
  toFun v _ := ∑ i : Fin m, v i
  map_add' u v := by ext _; simp [Finset.sum_add_distrib]
  map_smul' c v := by ext _; simp [Finset.mul_sum]

private noncomputable def quotientZeroSumFunEquiv (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m) :
    ((Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule) ≃ₗ[k] (Fin 1 → k) :=
  have hker : LinearMap.ker (quotientZeroSumProj k m) = (zeroSumSubrep k m).toSubmodule := by
    ext v
    rw [LinearMap.mem_ker, zeroSumSubrep_toSubmodule_eq_zeroSumSubmodule, mem_zeroSumSubmodule_iff]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  have hsurj : Function.Surjective (quotientZeroSumProj k m) := fun w ↦
    ⟨Pi.single ⟨0, hm⟩ (w 0), by ext i; rw [Fin.eq_zero i]; simp [quotientZeroSumProj]⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective (quotientZeroSumProj k m) hsurj)

private theorem quotientZeroSumFunEquiv_apply_mk (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m)
    (v : Fin m → k) (j : Fin 1) :
    quotientZeroSumFunEquiv k m hm (Submodule.Quotient.mk v) j = ∑ i : Fin m, v i := by
  rw [quotientZeroSumFunEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact congrFun (LinearMap.quotKerEquivOfSurjective_apply_mk (quotientZeroSumProj k m) _ v) j

/-- For `1 ≤ m` over any commutative ring `k`, `[e_0]` forms a 1-element basis of
`(Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule`. -/
noncomputable def quotientZeroSumSubrepBasis (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m) :
    Module.Basis (Fin 1) k ((Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule) :=
  Module.Basis.ofEquivFun (quotientZeroSumFunEquiv k m hm)

/-- Explicit value of the `i`-th basis vector of `quotientZeroSumSubrepBasis k m hm`. -/
@[simp]
theorem quotientZeroSumSubrepBasis_apply (k : Type*) [CommRing k] (m : ℕ) (hm : 1 ≤ m)
    (i : Fin 1) :
    quotientZeroSumSubrepBasis k m hm i =
      Submodule.Quotient.mk (Pi.single ⟨0, hm⟩ (1 : k)) := by
  rw [quotientZeroSumSubrepBasis, Module.Basis.coe_ofEquivFun]
  apply (quotientZeroSumFunEquiv k m hm).injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  rw [Fin.eq_zero i, Fin.eq_zero j, quotientZeroSumFunEquiv_apply_mk]
  simp

/-- Over any commutative ring `k` and any `m : ℕ`, the quotient representation
`(natPermRep k m) / zeroSumSubrep k m` is always equivariantly isomorphic to
`(diagSubrep k m).toRepresentation`. -/
@[expose] noncomputable def quotientZeroSumSubrepEquivDiag (k : Type*) [CommRing k]
    (m : ℕ) :
    ((zeroSumSubrep k m).quotient).Equiv (diagSubrep k m).toRepresentation :=
  let toDiag : (Fin m → k) →ₗ[k] (diagSubrep k m).toSubmodule :=
    { toFun := fun v ↦ ⟨fun _ ↦ ∑ i : Fin m, v i,
        (mem_diagSubrep_iff k m).mpr ⟨∑ i : Fin m, v i, fun _ ↦ rfl⟩⟩
      map_add' := fun u v ↦
        Subtype.ext (funext fun _ ↦ Finset.sum_add_distrib (s := Finset.univ) (f := u) (g := v))
      map_smul' := fun c v ↦ Subtype.ext (funext fun _ ↦ (Finset.mul_sum Finset.univ v c).symm) }
  let liftToDiag : ((Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule) →ₗ[k]
      (diagSubrep k m).toSubmodule :=
    Submodule.liftQ (zeroSumSubrep k m).toSubmodule toDiag fun v hv ↦ by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      ext _
      exact (mem_zeroSumSubrep_iff k m).mp hv
  let invToQuot (w : (diagSubrep k m).toSubmodule) :
      (Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule :=
    if hm : 1 ≤ m then
      (w.1 ⟨0, hm⟩) • Submodule.Quotient.mk (Pi.single ⟨0, hm⟩ (1 : k))
    else
      0
  let e : ((Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule) ≃ₗ[k]
      (diagSubrep k m).toSubmodule :=
    { toFun := liftToDiag
      map_add' := fun x y ↦ map_add liftToDiag x y
      map_smul' := fun c x ↦ map_smul liftToDiag c x
      invFun := invToQuot
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          by_cases hm : 1 ≤ m
          · change (if h : 1 ≤ m then
              (liftToDiag (Submodule.Quotient.mk v)).1 ⟨0, h⟩ •
                Submodule.Quotient.mk (Pi.single ⟨0, h⟩ (1 : k)) else 0) =
              Submodule.Quotient.mk v
            rw [dite_eq_left hm, Submodule.liftQ_apply, ← Submodule.Quotient.mk_smul,
              Submodule.Quotient.eq]
            rw [zeroSumSubrep_toSubmodule_eq_zeroSumSubmodule, mem_zeroSumSubmodule_iff]
            change ∑ i : Fin m, (((∑ j : Fin m, v j) • Pi.single ⟨0, hm⟩ (1 : k)) i - v i) = 0
            simp [Finset.sum_sub_distrib, smul_eq_mul, ← Finset.mul_sum]
          · have hm0 : m = 0 := by omega
            change (if h : 1 ≤ m then _ else 0) = Submodule.Quotient.mk v
            rw [dite_eq_right hm]
            have hv : v = 0 := funext fun i ↦ Fin.elim0 (hm0 ▸ i)
            subst hv
            rfl
      right_inv := fun w ↦ by
        by_cases hm : 1 ≤ m
        · change liftToDiag (if h : 1 ≤ m then
            (w.1 ⟨0, h⟩) • Submodule.Quotient.mk (Pi.single ⟨0, h⟩ (1 : k)) else 0) = w
          rw [dite_eq_left hm, map_smul, Submodule.liftQ_apply]
          apply Subtype.ext
          ext i
          obtain ⟨c, hc⟩ := (mem_diagSubrep_iff k m).mp w.2
          change w.1 ⟨0, hm⟩ * (∑ j : Fin m, Pi.single ⟨0, hm⟩ (1 : k) j) = w.1 i
          simp [hc ⟨0, hm⟩, hc i]
        · have hm0 : m = 0 := by omega
          change liftToDiag (if h : 1 ≤ m then _ else 0) = w
          rw [dite_eq_right hm, map_zero]
          apply Subtype.ext
          ext i
          exact Fin.elim0 (hm0 ▸ i) }
  Representation.Equiv.mk e fun σ ↦ by
    apply LinearMap.ext
    intro q
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      rw [diagSubrep_toRepresentation_apply]
      apply Subtype.ext
      ext i
      change (liftToDiag ((zeroSumSubrep k m).quotient σ (Submodule.Quotient.mk v))).1 i =
        (liftToDiag (Submodule.Quotient.mk v)).1 i
      have hq : ((zeroSumSubrep k m).quotient σ (Submodule.Quotient.mk v) :
          (Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule) =
          Submodule.Quotient.mk (natPermRep k m σ v) := rfl
      rw [hq, Submodule.liftQ_apply, Submodule.liftQ_apply]
      change ∑ j : Fin m, natPermRep k m σ v j = ∑ j : Fin m, v j
      simp only [natPermRep_apply]
      exact Equiv.sum_comp σ⁻¹ v

/-- Forward evaluation of `quotientZeroSumSubrepEquivDiag` on a quotient class. -/
@[simp]
theorem quotientZeroSumSubrepEquivDiag_apply_mk (k : Type*) [CommRing k] (m : ℕ)
    (v : Fin m → k) (i : Fin m) :
    (quotientZeroSumSubrepEquivDiag k m (Submodule.Quotient.mk v) : Fin m → k) i =
      ∑ j : Fin m, v j :=
  rfl

/-- Inverse evaluation of `quotientZeroSumSubrepEquivDiag` for `1 ≤ m`. -/
@[simp]
theorem quotientZeroSumSubrepEquivDiag_symm_apply (k : Type*) [CommRing k] {m : ℕ}
    (hm : 1 ≤ m) (w : (diagSubrep k m).toSubmodule) :
    (quotientZeroSumSubrepEquivDiag k m).symm w =
      (w.1 ⟨0, hm⟩) • Submodule.Quotient.mk (Pi.single ⟨0, hm⟩ (1 : k)) := by
  change (if h : 1 ≤ m then
    ((w.1 ⟨0, h⟩) • Submodule.Quotient.mk (Pi.single ⟨0, h⟩ (1 : k)) :
      (Fin m → k) ⧸ (zeroSumSubrep k m).toSubmodule)
    else 0) = _
  rw [dite_eq_left hm]

end QuotientsGeneral

end Equiv.Perm
